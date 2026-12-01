"""RTX 4060 native CUDA PTX batched tabu search via ctypes + nvcuda.dll (zero nvcc/nvrtc dependency)."""

from __future__ import annotations

import ctypes
import os
import random
import time
from dataclasses import dataclass
from typing import Any, Dict, List, Optional, Sequence, Tuple

import numpy as np

from ramsey_lab.bitgraph import BitGraph, count_all_cliques
from ramsey_lab.lower_bounds.genome import SearchGenome
from ramsey_lab.lower_bounds.local_search import SearchResult, greedy_init_graph
from ramsey_lab.lower_bounds.projection import project_witness_by_deletion
from ramsey_lab.verifier import verify_witness


def load_cuda_driver() -> ctypes.CDLL:
    """Load the platform CUDA driver shared library (`nvcuda.dll` on Windows, `libcuda.so.1` on Linux)."""
    if os.name == "nt":
        return ctypes.WinDLL("nvcuda.dll")
    return ctypes.CDLL("libcuda.so.1")


def gpu_is_available() -> bool:
    """Return True if the CUDA driver loads and exposes >=1 CUDA device."""
    try:
        cuda = load_cuda_driver()
        if cuda.cuInit(0) != 0:
            return False
        cnt = ctypes.c_int(0)
        if cuda.cuDeviceGetCount(ctypes.byref(cnt)) != 0:
            return False
        return cnt.value > 0
    except (OSError, AttributeError):
        return False


def _emit_ptx_clique_loop(
    prefix: str,
    adj_reg: str,
    mask_reg: str,
    out_reg: str,
    need: int,
    reg_decls: List[str],
) -> str:
    """Emit recursion-free PTX bitmask clique counter for `need` in {0..5}."""
    if need <= 0:
        return f"    mov.u32 {out_reg}, 1;\n"
    if need == 1:
        return f"    popc.b64 {out_reg}, {mask_reg};\n"

    lines = [f"    mov.u32 {out_reg}, 0;\n"]
    # Emit nested loops from lvl=need down to lvl=2 (at lvl=2, inner count is just popc of %nxt)
    src_mask = mask_reg
    for lvl in range(need, 1, -1):
        rem = f"%rem_{prefix}_{lvl}"
        neg = f"%neg_{prefix}_{lvl}"
        lsb = f"%lsb_{prefix}_{lvl}"
        m1 = f"%m1_{prefix}_{lvl}"
        w = f"%w_{prefix}_{lvl}"
        idx = f"%idx_{prefix}_{lvl}"
        off = f"%off_{prefix}_{lvl}"
        ptr = f"%ptr_{prefix}_{lvl}"
        row = f"%row_{prefix}_{lvl}"
        nxt = f"%nxt_{prefix}_{lvl}"
        pc = f"%pc_{prefix}_{lvl}"
        rpc = f"%rpc_{prefix}_{lvl}"
        p_done = f"%p_{prefix}_{lvl}_done"
        p_skip = f"%p_{prefix}_{lvl}_skip"
        reg_decls.extend(
            [
                f"    .reg .u64 {rem}, {neg}, {lsb}, {m1}, {off}, {ptr}, {row}, {nxt};\n",
                f"    .reg .u32 {w}, {idx}, {pc}, {rpc};\n",
                f"    .reg .pred {p_done}, {p_skip};\n",
            ]
        )
        lines.append(f"    mov.u64 {rem}, {src_mask};\n")
        lines.append(f"{prefix}_L{lvl}_loop:\n")
        lines.append(f"    popc.b64 {rpc}, {rem};\n")
        lines.append(f"    setp.lt.u32 {p_done}, {rpc}, {lvl};\n")
        lines.append(f"    @{p_done} bra {prefix}_L{lvl}_end;\n")
        lines.append(f"    sub.u64 {neg}, 0, {rem};\n")
        lines.append(f"    and.b64 {lsb}, {rem}, {neg};\n")
        lines.append(f"    xor.b64 {rem}, {rem}, {lsb};\n")
        lines.append(f"    sub.u64 {m1}, {lsb}, 1;\n")
        lines.append(f"    popc.b64 {w}, {m1};\n")
        lines.append(f"    mad.lo.u32 {idx}, %bid, 64, {w};\n")
        lines.append(f"    mul.wide.u32 {off}, {idx}, 8;\n")
        lines.append(f"    add.u64 {ptr}, {adj_reg}, {off};\n")
        lines.append(f"    ld.global.u64 {row}, [{ptr}];\n")
        lines.append(f"    and.b64 {nxt}, {rem}, {row};\n")
        lines.append(f"    popc.b64 {pc}, {nxt};\n")
        if lvl == 2:
            lines.append(f"    add.u32 {out_reg}, {out_reg}, {pc};\n")
            lines.append(f"    bra {prefix}_L{lvl}_loop;\n")
        else:
            lines.append(f"    setp.lt.u32 {p_skip}, {pc}, {lvl - 1};\n")
            lines.append(f"    @{p_skip} bra {prefix}_L{lvl}_loop;\n")
            src_mask = nxt

    for lvl in range(2, need + 1):
        if lvl > 2:
            lines.append(f"    bra {prefix}_L{lvl}_loop;\n")
        lines.append(f"{prefix}_L{lvl}_end:\n")
    return "".join(lines)


def build_delta_ptx(s: int, t: int) -> bytes:
    """Build PTX kernel evaluating exact (delta_red, delta_blue) for B x E edges."""
    if not (2 <= s <= 7 and 2 <= t <= 7):
        raise ValueError(f"PTX kernel supports 2 <= s, t <= 7, got ({s}, {t})")
    reg_decls: List[str] = [
        "    .reg .u64 %adj_r, %adj_b, %u_arr, %v_arr, %dr_out, %db_out;\n",
        "    .reg .u64 %off_u, %off_v, %ptr_u, %ptr_v, %ru, %rv, %bu, %bv;\n",
        "    .reg .u64 %mask_r, %mask_b, %sh_r, %is_r_b, %out_off;\n",
        "    .reg .u32 %r_tid, %r_ntid, %r_ctax, %bid, %num_e, %u, %v, %cr, %cb;\n",
        "    .reg .u32 %idx_u, %idx_v, %out_idx, %is_r;\n",
        "    .reg .s32 %dr_val, %db_val;\n",
        "    .reg .pred %p_oob, %p_is_red;\n",
    ]
    body_r = _emit_ptx_clique_loop("r", "%adj_r", "%mask_r", "%cr", s - 2, reg_decls)
    body_b = _emit_ptx_clique_loop("b", "%adj_b", "%mask_b", "%cb", t - 2, reg_decls)

    ptx = (
        ".version 7.5\n"
        ".target sm_75\n"
        ".address_size 64\n\n"
        ".visible .entry eval_deltas(\n"
        "    .param .u64 p_adj_r,\n"
        "    .param .u64 p_adj_b,\n"
        "    .param .u64 p_u,\n"
        "    .param .u64 p_v,\n"
        "    .param .u32 p_num_e,\n"
        "    .param .u64 p_dr,\n"
        "    .param .u64 p_db\n"
        ") {\n"
        + "".join(reg_decls)
        + """
    mov.u32 %r_ctax, %ctaid.x;
    mov.u32 %r_ntid, %ntid.x;
    mov.u32 %r_tid, %tid.x;
    mad.lo.u32 %r_tid, %r_ctax, %r_ntid, %r_tid;
    ld.param.u32 %num_e, [p_num_e];
    setp.ge.u32 %p_oob, %r_tid, %num_e;
    @%p_oob bra EXIT;

    mov.u32 %bid, %ctaid.y;
    ld.param.u64 %adj_r, [p_adj_r];
    ld.param.u64 %adj_b, [p_adj_b];
    ld.param.u64 %u_arr, [p_u];
    ld.param.u64 %v_arr, [p_v];
    ld.param.u64 %dr_out, [p_dr];
    ld.param.u64 %db_out, [p_db];
    cvta.to.global.u64 %adj_r, %adj_r;
    cvta.to.global.u64 %adj_b, %adj_b;
    cvta.to.global.u64 %u_arr, %u_arr;
    cvta.to.global.u64 %v_arr, %v_arr;
    cvta.to.global.u64 %dr_out, %dr_out;
    cvta.to.global.u64 %db_out, %db_out;

    mul.wide.u32 %off_u, %r_tid, 4;
    add.u64 %ptr_u, %u_arr, %off_u;
    add.u64 %ptr_v, %v_arr, %off_u;
    ld.global.u32 %u, [%ptr_u];
    ld.global.u32 %v, [%ptr_v];

    mad.lo.u32 %idx_u, %bid, 64, %u;
    mad.lo.u32 %idx_v, %bid, 64, %v;
    mul.wide.u32 %off_u, %idx_u, 8;
    mul.wide.u32 %off_v, %idx_v, 8;

    add.u64 %ptr_u, %adj_r, %off_u;
    add.u64 %ptr_v, %adj_r, %off_v;
    ld.global.u64 %ru, [%ptr_u];
    ld.global.u64 %rv, [%ptr_v];
    and.b64 %mask_r, %ru, %rv;

    add.u64 %ptr_u, %adj_b, %off_u;
    add.u64 %ptr_v, %adj_b, %off_v;
    ld.global.u64 %bu, [%ptr_u];
    ld.global.u64 %bv, [%ptr_v];
    and.b64 %mask_b, %bu, %bv;

    shr.u64 %sh_r, %ru, %v;
    and.b64 %is_r_b, %sh_r, 1;
    cvt.u32.u64 %is_r, %is_r_b;
    setp.ne.u32 %p_is_red, %is_r, 0;
"""
        + body_r
        + body_b
        + """
    @%p_is_red bra EDGE_IS_RED;
    mov.s32 %dr_val, %cr;
    sub.s32 %db_val, 0, %cb;
    bra STORE_OUT;
EDGE_IS_RED:
    sub.s32 %dr_val, 0, %cr;
    mov.s32 %db_val, %cb;
STORE_OUT:
    mad.lo.u32 %out_idx, %bid, %num_e, %r_tid;
    mul.wide.u32 %out_off, %out_idx, 4;
    add.u64 %ptr_u, %dr_out, %out_off;
    add.u64 %ptr_v, %db_out, %out_off;
    st.global.s32 [%ptr_u], %dr_val;
    st.global.s32 [%ptr_v], %db_val;
EXIT:
    ret;
}
"""
    )
    return ptx.encode("ascii")


class PtxBatchEvaluator:
    """Manages an isolated CUDA driver context to batch-evaluate all edge flip deltas on GPU."""

    def __init__(self, s: int, t: int, n: int, batch_size: int) -> None:
        self.s = s
        self.t = t
        self.n = n
        self.batch_size = batch_size
        self.u_list = np.array([u for u in range(n) for v in range(u + 1, n)], dtype=np.uint32)
        self.v_list = np.array([v for u in range(n) for v in range(u + 1, n)], dtype=np.uint32)
        self.num_edges = len(self.u_list)

        self.cuda = load_cuda_driver()
        if self.cuda.cuInit(0) != 0:
            raise RuntimeError("cuInit failed")
        self.dev = ctypes.c_int(0)
        if self.cuda.cuDeviceGet(ctypes.byref(self.dev), 0) != 0:
            raise RuntimeError("cuDeviceGet failed")
        self.ctx = ctypes.c_void_p()
        if self.cuda.cuCtxCreate_v2(ctypes.byref(self.ctx), 0, self.dev) != 0:
            raise RuntimeError("cuCtxCreate_v2 failed")

        self.ptx = build_delta_ptx(s, t)
        self.mod = ctypes.c_void_p()
        if self.cuda.cuModuleLoadData(ctypes.byref(self.mod), self.ptx) != 0:
            self.cuda.cuCtxDestroy_v2(self.ctx)
            raise RuntimeError(f"cuModuleLoadData failed for ({s}, {t})")
        self.fn = ctypes.c_void_p()
        if self.cuda.cuModuleGetFunction(ctypes.byref(self.fn), self.mod, b"eval_deltas") != 0:
            self.cuda.cuModuleUnload(self.mod)
            self.cuda.cuCtxDestroy_v2(self.ctx)
            raise RuntimeError("cuModuleGetFunction failed")

        self.d_adj_r = ctypes.c_uint64(0)
        self.d_adj_b = ctypes.c_uint64(0)
        self.d_u = ctypes.c_uint64(0)
        self.d_v = ctypes.c_uint64(0)
        self.d_dr = ctypes.c_uint64(0)
        self.d_db = ctypes.c_uint64(0)

        adj_bytes = batch_size * 64 * 8
        edge_bytes = self.num_edges * 4
        out_bytes = batch_size * self.num_edges * 4
        for ptr, sz in [
            (self.d_adj_r, adj_bytes),
            (self.d_adj_b, adj_bytes),
            (self.d_u, edge_bytes),
            (self.d_v, edge_bytes),
            (self.d_dr, out_bytes),
            (self.d_db, out_bytes),
        ]:
            if self.cuda.cuMemAlloc_v2(ctypes.byref(ptr), sz) != 0:
                self.close()
                raise RuntimeError("cuMemAlloc_v2 failed")

        self.cuda.cuMemcpyHtoD_v2(self.d_u, self.u_list.ctypes.data_as(ctypes.c_void_p), edge_bytes)
        self.cuda.cuMemcpyHtoD_v2(self.d_v, self.v_list.ctypes.data_as(ctypes.c_void_p), edge_bytes)
        self.h_dr = np.empty((batch_size, self.num_edges), dtype=np.int32)
        self.h_db = np.empty((batch_size, self.num_edges), dtype=np.int32)

    def eval_batch(self, adj_r_mat: np.ndarray, adj_b_mat: np.ndarray) -> Tuple[np.ndarray, np.ndarray]:
        """Evaluate exact (dr, db) arrays of shape (B, E) for all edges of all B graphs."""
        adj_bytes = self.batch_size * 64 * 8
        out_bytes = self.batch_size * self.num_edges * 4
        self.cuda.cuMemcpyHtoD_v2(self.d_adj_r, adj_r_mat.ctypes.data_as(ctypes.c_void_p), adj_bytes)
        self.cuda.cuMemcpyHtoD_v2(self.d_adj_b, adj_b_mat.ctypes.data_as(ctypes.c_void_p), adj_bytes)

        c_num_e = ctypes.c_uint32(self.num_edges)
        args = (ctypes.c_void_p * 7)(
            ctypes.cast(ctypes.pointer(self.d_adj_r), ctypes.c_void_p),
            ctypes.cast(ctypes.pointer(self.d_adj_b), ctypes.c_void_p),
            ctypes.cast(ctypes.pointer(self.d_u), ctypes.c_void_p),
            ctypes.cast(ctypes.pointer(self.d_v), ctypes.c_void_p),
            ctypes.cast(ctypes.pointer(c_num_e), ctypes.c_void_p),
            ctypes.cast(ctypes.pointer(self.d_dr), ctypes.c_void_p),
            ctypes.cast(ctypes.pointer(self.d_db), ctypes.c_void_p),
        )
        gx = (self.num_edges + 127) // 128
        rc = self.cuda.cuLaunchKernel(self.fn, gx, self.batch_size, 1, 128, 1, 1, 0, None, args, None)
        if rc != 0:
            raise RuntimeError(f"cuLaunchKernel failed with {rc}")
        self.cuda.cuCtxSynchronize()
        self.cuda.cuMemcpyDtoH_v2(self.h_dr.ctypes.data_as(ctypes.c_void_p), self.d_dr, out_bytes)
        self.cuda.cuMemcpyDtoH_v2(self.h_db.ctypes.data_as(ctypes.c_void_p), self.d_db, out_bytes)
        return self.h_dr, self.h_db

    def close(self) -> None:
        for ptr in (self.d_adj_r, self.d_adj_b, self.d_u, self.d_v, self.d_dr, self.d_db):
            if ptr.value:
                self.cuda.cuMemFree_v2(ptr)
                ptr.value = 0
        if getattr(self, "mod", None) and self.mod.value:
            self.cuda.cuModuleUnload(self.mod)
            self.mod.value = 0
        if getattr(self, "ctx", None) and self.ctx.value:
            self.cuda.cuCtxDestroy_v2(self.ctx)
            self.ctx.value = 0


def gpu_batched_tabu_search(
    s: int,
    t: int,
    n: int,
    batch_size: int = 64,
    d_min: Optional[int] = None,
    d_max: Optional[int] = None,
    initial_graphs: Optional[Sequence[BitGraph]] = None,
    genome: Optional[SearchGenome] = None,
    max_steps: int = 4000,
    time_limit_s: float = 20.0,
    seed: int = 42,
) -> Tuple[SearchResult, Dict[str, Any]]:
    """Run B parallel all-edge exact-delta tabu walkers on the RTX 4060 GPU."""
    t0 = time.perf_counter()
    genome = genome or SearchGenome()
    rng = random.Random(seed)
    np_rng = np.random.default_rng(seed)

    graphs: List[BitGraph] = []
    for i in range(batch_size):
        if initial_graphs and i < len(initial_graphs):
            g = initial_graphs[i].copy()
        elif initial_graphs and i % 2 == 0:
            # Perturb a random seed graph by 3-8 edge flips for diverse neighborhood exploration
            g = initial_graphs[i % len(initial_graphs)].copy()
            for _ in range(rng.randint(3, 8)):
                a, b = rng.sample(range(n), 2)
                g.flip(a, b)
        else:
            g = greedy_init_graph(n, s, t, d_min, d_max, rng)
        graphs.append(g)

    adj_r_mat = np.zeros((batch_size, 64), dtype=np.uint64)
    adj_b_mat = np.zeros((batch_size, 64), dtype=np.uint64)
    cur_r = np.zeros(batch_size, dtype=np.int64)
    cur_b = np.zeros(batch_size, dtype=np.int64)
    deg = np.zeros((batch_size, n), dtype=np.int32)

    for bi, g in enumerate(graphs):
        for u in range(n):
            adj_r_mat[bi, u] = np.uint64(g.adj_r[u])
            adj_b_mat[bi, u] = np.uint64(g.adj_b[u])
            deg[bi, u] = g.adj_r[u].bit_count()
        cur_r[bi] = count_all_cliques(g.adj_r, n, s)
        cur_b[bi] = count_all_cliques(g.adj_b, n, t)

    best_raw = (cur_r + cur_b).copy()
    global_best_idx = int(np.argmin(best_raw))
    global_best_tot = int(best_raw[global_best_idx])
    global_best_r = int(cur_r[global_best_idx])
    global_best_b = int(cur_b[global_best_idx])
    global_best_graph = graphs[global_best_idx].copy()

    ev = PtxBatchEvaluator(s, t, n, batch_size)
    num_e = ev.num_edges
    u_arr = ev.u_list.astype(np.int32)
    v_arr = ev.v_list.astype(np.int32)
    tabu_until = np.zeros((batch_size, num_e), dtype=np.int32)
    stagnant = np.zeros(batch_size, dtype=np.int32)
    total_edge_evals = 0
    steps_done = 0

    try:
        if global_best_tot == 0:
            ver = verify_witness(global_best_graph, s, t)
            if ver.passed:
                return (
                    SearchResult(True, True, s, t, n, 0, 0, 0, 0, time.perf_counter() - t0, global_best_graph),
                    {"batch_size": batch_size, "edge_evals": 0, "evals_per_s": 0.0},
                )

        # Diversified w_red per walker to explore asymmetric tradeoffs
        w_red_vec = np.linspace(max(0.8, genome.w_red * 0.7), min(3.5, genome.w_red * 1.6), batch_size, dtype=np.float64)[:, None]

        for step in range(1, max_steps + 1):
            if time.perf_counter() - t0 > time_limit_s:
                break
            steps_done = step
            dr, db = ev.eval_batch(adj_r_mat, adj_b_mat)
            total_edge_evals += batch_size * num_e

            # Check if edge (u, v) is currently Red for each (walker, edge)
            row_u_bits = adj_r_mat[:, u_arr]
            is_red = ((row_u_bits >> v_arr[None, :].astype(np.uint64)) & np.uint64(1)).astype(bool)

            nr = cur_r[:, None] + dr.astype(np.int64)
            nb = cur_b[:, None] + db.astype(np.int64)
            raw = nr + nb

            # Degree penalty vectorization
            deg_viol = np.zeros((batch_size, num_e), dtype=np.float64)
            if d_min is not None or d_max is not None:
                du = deg[:, u_arr]
                dv = deg[:, v_arr]
                step_d = np.where(is_red, -1, 1)
                nu = du + step_d
                nv = dv + step_d
                if d_min is not None:
                    deg_viol += np.maximum(0, d_min - nu) + np.maximum(0, d_min - nv)
                if d_max is not None:
                    deg_viol += np.maximum(0, nu - d_max) + np.maximum(0, nv - d_max)

            scores = (
                w_red_vec * nr
                + nb
                + genome.w_deg * deg_viol
                + np_rng.uniform(0.0, 1e-3, size=(batch_size, num_e))
            )

            # Tabu mask with aspiration criterion
            masked_out = (tabu_until > step) & (raw >= best_raw[:, None])
            scores_masked = np.where(masked_out, 1e18, scores)
            chosen_e = np.argmin(scores_masked, axis=1)

            # Apply Elitist Multi-Edge Basin Escape for stagnant walkers
            for bi in range(batch_size):
                if stagnant[bi] >= 120:
                    esc = global_best_graph.copy()
                    for _ in range(rng.randint(4, 7)):
                        a, b = rng.sample(range(n), 2)
                        esc.flip(a, b)
                    for u_idx in range(n):
                        adj_r_mat[bi, u_idx] = np.uint64(esc.adj_r[u_idx])
                        adj_b_mat[bi, u_idx] = np.uint64(esc.adj_b[u_idx])
                        deg[bi, u_idx] = esc.adj_r[u_idx].bit_count()
                    cur_r[bi] = count_all_cliques(esc.adj_r, n, s)
                    cur_b[bi] = count_all_cliques(esc.adj_b, n, t)
                    tot_esc = int(cur_r[bi] + cur_b[bi])
                    best_raw[bi] = tot_esc
                    tabu_until[bi, :] = 0
                    stagnant[bi] = 0
                    if tot_esc < global_best_tot:
                        global_best_tot = tot_esc
                        global_best_r = int(cur_r[bi])
                        global_best_b = int(cur_b[bi])
                        global_best_graph = esc.copy()
                        if global_best_tot == 0:
                            ver = verify_witness(global_best_graph, s, t)
                            if ver.passed:
                                dt = time.perf_counter() - t0
                                return (
                                    SearchResult(True, True, s, t, n, 0, 0, 0, step, dt, global_best_graph),
                                    {
                                        "batch_size": batch_size,
                                        "edge_evals": total_edge_evals,
                                        "evals_per_s": total_edge_evals / max(1e-6, dt),
                                    },
                                )
                    continue

                ei = int(chosen_e[bi])
                u = int(u_arr[ei])
                v = int(v_arr[ei])
                delta_r = int(dr[bi, ei])
                delta_b = int(db[bi, ei])
                was_red = bool(is_red[bi, ei])

                mu = np.uint64(1 << u)
                mv = np.uint64(1 << v)
                adj_r_mat[bi, u] ^= mv
                adj_r_mat[bi, v] ^= mu
                adj_b_mat[bi, u] ^= mv
                adj_b_mat[bi, v] ^= mu

                cur_r[bi] += delta_r
                cur_b[bi] += delta_b
                if was_red:
                    deg[bi, u] -= 1
                    deg[bi, v] -= 1
                else:
                    deg[bi, u] += 1
                    deg[bi, v] += 1

                tabu_until[bi, ei] = step + genome.tabu_base + int(np_rng.integers(0, genome.tabu_jitter + 1))

                tot_bi = int(cur_r[bi] + cur_b[bi])
                if tot_bi < int(best_raw[bi]):
                    best_raw[bi] = tot_bi
                    stagnant[bi] = 0
                else:
                    stagnant[bi] += 1

                if tot_bi < global_best_tot:
                    global_best_tot = tot_bi
                    global_best_r = int(cur_r[bi])
                    global_best_b = int(cur_b[bi])
                    global_best_graph = BitGraph(n, [int(adj_r_mat[bi, k]) for k in range(n)])
                    if global_best_tot == 0:
                        ver = verify_witness(global_best_graph, s, t)
                        if ver.passed:
                            dt = time.perf_counter() - t0
                            return (
                                SearchResult(True, True, s, t, n, 0, 0, 0, step, dt, global_best_graph),
                                {
                                    "batch_size": batch_size,
                                    "edge_evals": total_edge_evals,
                                    "evals_per_s": total_edge_evals / max(1e-6, dt),
                                },
                            )
    finally:
        ev.close()

    dt = time.perf_counter() - t0
    return (
        SearchResult(
            solved=False,
            verified=False,
            s=s,
            t=t,
            n=n,
            min_conflicts=global_best_tot,
            min_red_cliques=global_best_r,
            min_blue_cliques=global_best_b,
            steps_taken=steps_done,
            elapsed_s=dt,
            best_graph=global_best_graph,
        ),
        {
            "batch_size": batch_size,
            "edge_evals": total_edge_evals,
            "evals_per_s": total_edge_evals / max(1e-6, dt),
        },
    )
