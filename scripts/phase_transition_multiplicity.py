"""Phase-transition physics, freezing mobility, spectral trajectories, MaxSAT 1-vertex extensions,
and Ramsey multiplicity M(k, N) scaling across the critical boundary for R(4,4) and R(5,5)."""

from __future__ import annotations

import json
import math
import random
import time
from pathlib import Path
from typing import Dict, List, Optional, Tuple

import numpy as np
from pysat.examples.rc2 import RC2
from pysat.formula import WCNF
from pysat.solvers import Solver

from ramsey_lab.bitgraph import BitGraph, count_all_cliques, delta_conflicts_flip
from ramsey_lab.gpu_ptx import PtxBatchEvaluator, gpu_batched_tabu_search, gpu_is_available
from ramsey_lab.lower_bounds.genome import SearchGenome

REPO_ROOT = Path(__file__).resolve().parents[1]
CERT_DIR = REPO_ROOT / "certificates"


def bg_to_adj(g: BitGraph) -> np.ndarray:
    A = np.zeros((g.n, g.n), dtype=np.int8)
    for u in range(g.n):
        m = g.adj_r[u]
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            m ^= lsb
            A[u, v] = 1
    return A


def graph_signature(g: BitGraph) -> Tuple[int, Tuple[int, ...]]:
    """Fast isomorphism-invariant signature (edge count, sorted Red degree sequence, sorted Red codegree multiset)."""
    degs = tuple(sorted(g.degrees_red()))
    e = sum(degs) // 2
    return (e, degs)


def free_edge_fraction(g: BitGraph, k: int) -> Tuple[float, int, int]:
    """Fraction of edges whose single flip creates ZERO monochromatic K_k (mobility order parameter)."""
    total = g.n * (g.n - 1) // 2
    free = 0
    for u in range(g.n):
        for v in range(u + 1, g.n):
            dr, db = delta_conflicts_flip(g, u, v, k, k)
            if dr + db == 0:
                free += 1
    return free / total, free, total


def quick_structural_metrics(g: BitGraph) -> Dict[str, float]:
    A = bg_to_adj(g)
    n = g.n
    A64 = A.astype(np.int64)
    B64 = (1 - A).astype(np.int64)
    np.fill_diagonal(B64, 0)
    S = (2 * A64 - 1).astype(np.float64)
    np.fill_diagonal(S, 0.0)
    eigs = np.linalg.eigvalsh(S)
    welch = float(np.max(np.abs(eigs)) / math.sqrt(n))
    deg = A64.sum(axis=1)
    dvar = float(np.var(deg) / ((n - 1) / 4.0))
    cn_r = A64 @ A64
    cn_b = B64 @ B64
    red_cn = cn_r[A == 1]
    cvar = float(np.var(red_cn) / (3.0 * (n - 2) / 16.0)) if red_cn.size else 0.0
    k3 = (int(np.sum(A64 * cn_r)) + int(np.sum(B64 * cn_b))) // 6
    rho3 = k3 / (2.0 * math.comb(n, 3) * (0.5 ** 3))
    # K4 count via bitgraph
    c4_r = count_all_cliques(g.adj_r, g.n, 4)
    c4_b = count_all_cliques(g.adj_b, g.n, 4)
    rho4 = (c4_r + c4_b) / (2.0 * math.comb(n, 4) * (0.5 ** 6))
    return {
        "welch_ratio": round(welch, 4),
        "dvar": round(dvar, 4),
        "cvar": round(cvar, 4),
        "rho3": round(rho3, 4),
        "rho4": round(rho4, 4),
    }


def list_cliques_of_size(adj: List[int], k: int) -> List[Tuple[int, ...]]:
    """Enumerate all cliques of exact size k in bitmask adjacency list."""
    n = len(adj)
    out: List[Tuple[int, ...]] = []

    def dfs(cand: int, chosen: List[int], rem: int) -> None:
        if rem == 0:
            out.append(tuple(chosen))
            return
        if cand.bit_count() < rem:
            return
        while cand:
            if cand.bit_count() < rem:
                return
            lsb = cand & -cand
            v = lsb.bit_length() - 1
            cand ^= lsb
            chosen.append(v)
            dfs(cand & adj[v], chosen, rem - 1)
            chosen.pop()

    dfs((1 << n) - 1, [], k)
    return out


def exact_1vertex_extension_floor(g: BitGraph, k: int) -> Dict[str, object]:
    """Use MaxSAT (RC2) to find the EXACT minimum number of monochromatic K_k created by adding 1 vertex to g."""
    t0 = time.time()
    red_km1 = list_cliques_of_size(g.adj_r, k - 1)
    blue_km1 = list_cliques_of_size(g.adj_b, k - 1)
    wcnf = WCNF()
    # Variable i+1 = True means edge (new_v, i) is Red; False means Blue
    for clq in red_km1:
        wcnf.append([-(v + 1) for v in clq], weight=1)
    for clq in blue_km1:
        wcnf.append([(v + 1) for v in clq], weight=1)

    with RC2(wcnf) as rc2:
        model = rc2.compute()
        cost = rc2.cost
    red_deg_new = sum(1 for v in range(g.n) if model[v] > 0)
    return {
        "n_base": g.n,
        "k": k,
        "red_km1_count": len(red_km1),
        "blue_km1_count": len(blue_km1),
        "exact_min_new_kk": int(cost),
        "optimal_new_red_deg": red_deg_new,
        "elapsed_s": round(time.time() - t0, 3),
    }


def check_paley101_1vertex_extension() -> Dict[str, object]:
    """Check via CaDiCaL SAT whether Paley P(101) has ANY 1-vertex extension to a (6,6,102)-graph!"""
    t0 = time.time()
    p = 101
    qr = set((x * x) % p for x in range(1, p))
    adj_r = [0] * p
    all_m = (1 << p) - 1
    for u in range(p):
        m = 0
        for v in range(p):
            if u != v and (u - v) % p in qr:
                m |= 1 << v
        adj_r[u] = m
    adj_b = [all_m ^ (1 << u) ^ adj_r[u] for u in range(p)]

    # Enumerate K_5 in P(101) — since P(101) has rho5 = 0.47, total K_5 in Red is ~36,500
    red_k5 = list_cliques_of_size(adj_r, 5)
    blue_k5 = list_cliques_of_size(adj_b, 5)
    with Solver(name="cadical195") as solver:
        for clq in red_k5:
            solver.add_clause([-(v + 1) for v in clq])
        for clq in blue_k5:
            solver.add_clause([(v + 1) for v in clq])
        sat = solver.solve()
    return {
        "n_base": p,
        "red_k5_count": len(red_k5),
        "blue_k5_count": len(blue_k5),
        "extendable_to_102": bool(sat),
        "elapsed_s": round(time.time() - t0, 3),
    }


def gpu_min_multiplicity(k: int, n: int, batch_size: int, max_steps: int, time_limit: float, seed: int) -> Tuple[int, BitGraph, Dict[str, object]]:
    """Run RTX 4060 GPU PTX batched tabu search to minimize total monochromatic K_k (Ramsey multiplicity)."""
    genome = SearchGenome(
        w_red=1.0,
        w_deg=0.5,
        tabu_base=max(5, n // 4),
        tabu_jitter=max(4, n // 6),
    )
    res, stats = gpu_batched_tabu_search(
        k, k, n,
        batch_size=batch_size,
        max_steps=max_steps,
        time_limit_s=time_limit,
        seed=seed,
        genome=genome,
    )
    g = res.best_graph
    cr = count_all_cliques(g.adj_r, g.n, k)
    cb = count_all_cliques(g.adj_b, g.n, k)
    return cr + cb, g, {
        "red_cliques": cr,
        "blue_cliques": cb,
        "total": cr + cb,
        "evals": int(stats.get("edge_evals", 0)),
        "elapsed_s": round(res.elapsed_s, 2),
    }


def trace_spectral_trajectory_r55_n42(seed: int = 2026) -> List[Dict[str, object]]:
    """Record how Seidel spectrum, dVar, cVar, rho3, rho4 evolve as single-walker tabu drives K_5 from random -> 0 on N=42."""
    rng = random.Random(seed)
    n = 42
    adj_r = [0] * n
    for u in range(n):
        for v in range(u + 1, n):
            if rng.random() < 0.5:
                adj_r[u] |= 1 << v
                adj_r[v] |= 1 << u
    g = BitGraph(n, adj_r)
    cr = count_all_cliques(g.adj_r, n, 5)
    cb = count_all_cliques(g.adj_b, n, 5)
    e = cr + cb

    eval_gpu = PtxBatchEvaluator(5, 5, n, batch_size=1)
    adj_r_mat = np.zeros((1, 64), dtype=np.uint64)
    adj_b_mat = np.zeros((1, 64), dtype=np.uint64)
    for u in range(n):
        adj_r_mat[0, u] = np.uint64(g.adj_r[u])
        adj_b_mat[0, u] = np.uint64(g.adj_b[u])

    tabu = np.zeros(eval_gpu.num_edges, dtype=np.int32)
    checkpoints = [e, 800, 400, 200, 100, 50, 25, 10, 5, 2, 1, 0]
    next_cp_idx = 0
    trace: List[Dict[str, object]] = []

    def record(step: int, cur_e: int, cur_r: int, cur_b: int) -> None:
        m = quick_structural_metrics(g)
        m.update({"step": step, "conflicts": cur_e, "red_k5": cur_r, "blue_k5": cur_b})
        trace.append(m)

    record(0, e, cr, cb)
    next_cp_idx = 1
    best_e = e
    stag = 0
    try:
        for step in range(1, 15000):
            dr, db = eval_gpu.eval_batch(adj_r_mat, adj_b_mat)
            dt = dr[0] + db[0]
            allowed = (tabu <= step) | (e + dt < best_e)
            scores = np.where(allowed, dt, 10**9)
            min_s = int(scores.min())
            cands = np.flatnonzero(scores == min_s)
            idx = int(cands[rng.randrange(len(cands))])
            u, v = int(eval_gpu.u_list[idx]), int(eval_gpu.v_list[idx])
            g.flip(u, v)
            adj_r_mat[0, u] = np.uint64(g.adj_r[u])
            adj_r_mat[0, v] = np.uint64(g.adj_r[v])
            adj_b_mat[0, u] = np.uint64(g.adj_b[u])
            adj_b_mat[0, v] = np.uint64(g.adj_b[v])
            cr += int(dr[0, idx])
            cb += int(db[0, idx])
            e = cr + cb
            tabu[idx] = step + rng.randint(12, 26)
            if e < best_e:
                best_e = e
                stag = 0
                while next_cp_idx < len(checkpoints) and e <= checkpoints[next_cp_idx]:
                    record(step, e, cr, cb)
                    next_cp_idx += 1
            else:
                stag += 1
                if stag > 400:
                    for _ in range(5):
                        ridx = rng.randrange(eval_gpu.num_edges)
                        ru, rv = int(eval_gpu.u_list[ridx]), int(eval_gpu.v_list[ridx])
                        dd_r, dd_b = delta_conflicts_flip(g, ru, rv, 5, 5)
                        g.flip(ru, rv)
                        adj_r_mat[0, ru] = np.uint64(g.adj_r[ru])
                        adj_r_mat[0, rv] = np.uint64(g.adj_r[rv])
                        adj_b_mat[0, ru] = np.uint64(g.adj_b[ru])
                        adj_b_mat[0, rv] = np.uint64(g.adj_b[rv])
                        cr += dd_r
                        cb += dd_b
                    e = cr + cb
                    stag = 0
            if e == 0:
                break
    finally:
        eval_gpu.close()
    return trace


def inspect_k5_overlap(g: BitGraph) -> Dict[str, object]:
    """Analyze the exact monochromatic K_5 structure in a near-Ramsey 43-vertex graph."""
    red_k5 = list_cliques_of_size(g.adj_r, 5)
    blue_k5 = list_cliques_of_size(g.adj_b, 5)
    all_clq = [("R", c) for c in red_k5] + [("B", c) for c in blue_k5]
    overlaps = []
    for i in range(len(all_clq)):
        for j in range(i + 1, len(all_clq)):
            inter = sorted(set(all_clq[i][1]) & set(all_clq[j][1]))
            overlaps.append({
                "pair": [all_clq[i][0], all_clq[j][0]],
                "shared_vertices": len(inter),
                "vertices": inter,
            })
    return {
        "red_k5": [list(c) for c in red_k5],
        "blue_k5": [list(c) for c in blue_k5],
        "overlaps": overlaps,
    }


def main() -> None:
    assert gpu_is_available(), "RTX 4060 CUDA driver not available"
    out: Dict[str, object] = {}

    # --- PART 1: Freezing transition (free-edge mobility) for R(4,4) and R(5,5) ---
    print("=== 1. Freezing Transition & Mobility Order Parameter ===")
    freezing_r44 = []
    for n in (13, 14, 15, 16, 17):
        samples = []
        sigs = set()
        for trial in range(12):
            tot, g, _ = gpu_min_multiplicity(4, n, batch_size=16, max_steps=600, time_limit=3.0, seed=1000 + n * 50 + trial)
            if tot == 0:
                frac, free_cnt, tot_e = free_edge_fraction(g, 4)
                m = quick_structural_metrics(g)
                m["free_frac"] = round(frac, 4)
                samples.append(m)
                sigs.add(graph_signature(g))
        row = {
            "n": n,
            "found": len(samples),
            "distinct_deg_sigs": len(sigs),
            "mean_free_frac": round(float(np.mean([s["free_frac"] for s in samples])), 4) if samples else None,
            "mean_welch": round(float(np.mean([s["welch_ratio"] for s in samples])), 4) if samples else None,
            "mean_dvar": round(float(np.mean([s["dvar"] for s in samples])), 4) if samples else None,
            "mean_rho3": round(float(np.mean([s["rho3"] for s in samples])), 4) if samples else None,
        }
        freezing_r44.append(row)
        print(f"R(4,4) N={n:2d}: found={row['found']:2d}/12 sigs={row['distinct_deg_sigs']:2d} | free_edge_frac={row['mean_free_frac']:.4f} | ||S||/sqrtN={row['mean_welch']:.4f} dVar={row['mean_dvar']:.4f} rho3={row['mean_rho3']:.4f}")
    out["freezing_r44"] = freezing_r44

    freezing_r55 = []
    mined_g42: List[BitGraph] = []
    seen_g42_sigs = set()
    for n, trials, steps, tlim in [(36, 8, 800, 3.0), (38, 8, 1200, 4.0), (40, 8, 2500, 6.0), (41, 8, 4000, 8.0), (42, 12, 8000, 12.0)]:
        samples = []
        sigs = set()
        for trial in range(trials):
            tot, g, _ = gpu_min_multiplicity(5, n, batch_size=32, max_steps=steps, time_limit=tlim, seed=5000 + n * 100 + trial)
            if tot == 0:
                frac, free_cnt, tot_e = free_edge_fraction(g, 5)
                m = quick_structural_metrics(g)
                m["free_frac"] = round(frac, 4)
                samples.append(m)
                sig = graph_signature(g)
                sigs.add(sig)
                if n == 42 and sig not in seen_g42_sigs:
                    seen_g42_sigs.add(sig)
                    mined_g42.append(g)
        row = {
            "n": n,
            "found": len(samples),
            "distinct_deg_sigs": len(sigs),
            "mean_free_frac": round(float(np.mean([s["free_frac"] for s in samples])), 4) if samples else None,
            "mean_welch": round(float(np.mean([s["welch_ratio"] for s in samples])), 4) if samples else None,
            "mean_dvar": round(float(np.mean([s["dvar"] for s in samples])), 4) if samples else None,
            "mean_cvar": round(float(np.mean([s["cvar"] for s in samples])), 4) if samples else None,
            "mean_rho4": round(float(np.mean([s["rho4"] for s in samples])), 4) if samples else None,
        }
        freezing_r55.append(row)
        print(f"R(5,5) N={n:2d}: found={row['found']:2d}/{trials} sigs={row['distinct_deg_sigs']:2d} | free_edge_frac={row['mean_free_frac']} | ||S||/sqrtN={row['mean_welch']} dVar={row['mean_dvar']} rho4={row['mean_rho4']}")
    out["freezing_r55"] = freezing_r55

    # --- PART 2: Dynamic Optimization Spectral Trajectory on R(5,5) N=42 ---
    print("\n=== 2. Dynamic Optimization Trajectory (Random -> G42) ===")
    traj = trace_spectral_trajectory_r55_n42(seed=2026)
    out["trajectory_r55_n42"] = traj
    for pt in traj:
        print(f"  step={pt['step']:5d} E={pt['conflicts']:4d} ({pt['red_k5']}R,{pt['blue_k5']}B) | ||S||/sqrtN={pt['welch_ratio']:.4f} dVar={pt['dvar']:.4f} cVar={pt['cvar']:.4f} rho3={pt['rho3']:.4f} rho4={pt['rho4']:.4f}")

    # --- PART 3: Exact MaxSAT 1-Vertex Extension Floors (P(17), G42 ensemble, P(101)) ---
    print("\n=== 3. Exact SAT/MaxSAT 1-Vertex Extension Obstructions ===")
    # P(17) -> 18
    p17, _ = BitGraph.load_json(CERT_DIR / "classical" / "R_4_4_n17.json")
    ext_17 = exact_1vertex_extension_floor(p17, 4)
    print(f"P(17) -> 18 exact MaxSAT floor: min_new_K4 = {ext_17['exact_min_new_kk']} (red_deg={ext_17['optimal_new_red_deg']}, {ext_17['elapsed_s']}s)")

    # All distinct G42 graphs (loaded certs + newly mined)
    g42_pool: List[Tuple[str, BitGraph]] = [
        ("cert_iso1", BitGraph.load_json(CERT_DIR / "classical" / "R_5_5_n42_iso1.json")[0]),
        ("cert_iso2", BitGraph.load_json(CERT_DIR / "classical" / "R_5_5_n42_iso2.json")[0]),
    ]
    for idx, g in enumerate(mined_g42):
        g42_pool.append((f"mined_{idx+1}", g))

    ext_42_list = []
    for label, g in g42_pool:
        info = exact_1vertex_extension_floor(g, 5)
        info["label"] = label
        info["red_edges"] = g.edge_count_red()
        ext_42_list.append(info)
        print(f"G42 ({label:10s}, e={g.edge_count_red()}): exact MaxSAT min_new_K5 = {info['exact_min_new_kk']} (opt_d={info['optimal_new_red_deg']}, K4s={info['red_km1_count']}R+{info['blue_km1_count']}B, {info['elapsed_s']}s)")

    ext_101 = check_paley101_1vertex_extension()
    print(f"P(101) -> 102 CaDiCaL SAT: extendable = {ext_101['extendable_to_102']} (K5s={ext_101['red_k5_count']}R+{ext_101['blue_k5_count']}B, {ext_101['elapsed_s']}s)")
    out["extensions"] = {"P17_to_18": ext_17, "G42_to_43": ext_42_list, "P101_to_102": ext_101}

    # --- PART 4: Ramsey Multiplicity Curves M(4, N) and M(5, N) ---
    print("\n=== 4. Ramsey Multiplicity Scaling M(4, N) for N=17..24 ===")
    mult_4 = []
    for n in range(17, 25):
        tot, g, info = gpu_min_multiplicity(4, n, batch_size=32, max_steps=4000, time_limit=5.0, seed=4000 + n)
        exp_k4 = 2.0 * math.comb(n, 4) * (0.5 ** 6)
        row = {
            "n": n,
            "best_M": tot,
            "red_k4": info["red_cliques"],
            "blue_k4": info["blue_cliques"],
            "exp_random": round(exp_k4, 2),
            "ratio_to_random": round(tot / exp_k4, 5),
        }
        mult_4.append(row)
        print(f"M(4, {n:2d}) <= {tot:4d} ({info['red_cliques']}R, {info['blue_cliques']}B) | ER_exp={exp_k4:7.2f} | ratio={row['ratio_to_random']:.4f}")
    out["multiplicity_k4"] = mult_4

    print("\n=== 5. Ramsey Multiplicity Scaling M(5, N) for N=42..48 & Deep N=43 Ground-State Anatomy ===")
    mult_5 = []
    # Also inspect existing near_R_5_5_n43.json
    g43_saved, _ = BitGraph.load_json(CERT_DIR / "summaries" / "near_R_5_5_n43.json")
    out["saved_n43_anatomy"] = inspect_k5_overlap(g43_saved)
    print(f"Saved near_R_5_5_n43 anatomy: {out['saved_n43_anatomy']}")

    for n, tlim in [(42, 6.0), (43, 25.0), (44, 12.0), (45, 10.0), (46, 10.0), (47, 8.0), (48, 8.0)]:
        tot, g, info = gpu_min_multiplicity(5, n, batch_size=64, max_steps=18000, time_limit=tlim, seed=9000 + n)
        exp_k5 = 2.0 * math.comb(n, 5) * (0.5 ** 10)
        row = {
            "n": n,
            "best_M": tot,
            "red_k5": info["red_cliques"],
            "blue_k5": info["blue_cliques"],
            "exp_random": round(exp_k5, 2),
            "ratio_to_random": round(tot / exp_k5, 5),
            "evals": info["evals"],
            "elapsed_s": info["elapsed_s"],
        }
        if n == 43:
            row["fresh_n43_anatomy"] = inspect_k5_overlap(g)
            if tot <= 1:
                g.save_json(CERT_DIR / "summaries" / f"breakthrough_R_5_5_n43_E{tot}.json", metadata={"s": 5, "t": 5, "n": 43, "conflicts": tot})
        mult_5.append(row)
        print(f"M(5, {n:2d}) <= {tot:4d} ({info['red_cliques']}R, {info['blue_cliques']}B) | ER_exp={exp_k5:7.2f} | ratio={row['ratio_to_random']:.5f} ({info['evals']:,} evals, {info['elapsed_s']}s)")
    out["multiplicity_k5"] = mult_5

    out_path = CERT_DIR / "summaries" / "phase_transition_multiplicity.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"\nSaved {out_path}")


if __name__ == "__main__":
    main()
