"""RTX 4060 GPU PTX Weighted Breakout Local Search attack on open FrontierMath book Ramsey numbers:
  - Differential parity test (bit-for-bit check of GPU N_BB and cur_E vs CPU exact FFT)
  - Benchmarks: n = 40 (R(B_39, B_40) = 159), n = 58 (R(B_57, B_58) = 231)
  - Open FrontierMath #1: n = 64 (R(B_63, B_64) = 255, v = 127)
  - Open FrontierMath #2: n = 65 (R(B_64, B_65) = 259, v = 129)
"""

from __future__ import annotations

import json
import sys
import time
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
from ramsey_lab.book_gpu_ptx import GpuBwlsEngine, exact_nbb_and_excess  # noqa: E402
from ramsey_lab.books import verify_book_witness_bitset, verify_book_witness_matrix  # noqa: E402


def build_2block_from_AB(A_bits: np.ndarray, B_bits: np.ndarray) -> np.ndarray:
    """Build full 2v x 2v 0/1 adjacency matrix from binary vectors A_bits (sym, A[0]=0) and B_bits."""
    v = len(A_bits)
    idx = (np.arange(v)[None, :] - np.arange(v)[:, None]) % v
    A11 = A_bits[idx].astype(np.int64)
    np.fill_diagonal(A11, 0)
    A22 = (1 - A11).astype(np.int64)
    np.fill_diagonal(A22, 0)
    A12 = B_bits[idx].astype(np.int64)
    A = np.block([[A11, A12], [A12.T, A22]])
    np.fill_diagonal(A, 0)
    return A


def differential_parity_test(cands40: List[Dict[str, Any]]) -> None:
    """Verify bit-for-bit parity of GPU PTX BWLS updates against exact CPU recomputation."""
    v = cands40[0]["v"]
    P = cands40[0]["n"] - 1
    W = 32
    eng = GpuBwlsEngine(v, P, W)
    try:
        caps = [np.array(c["cap_B"], dtype=np.int32) for c in cands40[:4]]
        cand_idx, _ = eng.init_walkers(caps, b_size=P, seed=1234)
        cur_E, best_E, brk = eng.step_chunk(n_steps=80, step0=1)
        B_cur, N_cur, best_B = eng.read_buffers()
        for w in range(W):
            cap = caps[cand_idx[w]]
            assert int(B_cur[w].sum()) == P, f"walker {w} |B|={B_cur[w].sum()} != {P}"
            cpu_N, cpu_E = exact_nbb_and_excess(B_cur[w], cap)
            assert np.array_equal(N_cur[w], cpu_N), f"walker {w} N_BB mismatch!"
            assert int(cur_E[w]) == cpu_E, f"walker {w} cur_E={cur_E[w]} != cpu_E={cpu_E}"
            _, cpu_best_E = exact_nbb_and_excess(best_B[w], cap)
            assert int(best_E[w]) == cpu_best_E, f"walker {w} best_E={best_E[w]} != cpu_best_E={cpu_best_E}"
        print(f"GPU PTX differential parity test: PASSED (32/32 walkers exact after 80 steps; min_E={int(best_E.min())})", flush=True)
    finally:
        eng.close()


def attack_target(
    n: int,
    cands: List[Dict[str, Any]],
    num_walkers: int = 1024,
    chunk_steps: int = 250,
    time_limit_s: float = 60.0,
    seed: int = 42,
) -> Optional[Dict[str, Any]]:
    v = 2 * n - 1
    P = n - 1
    caps = [np.array(c["cap_B"], dtype=np.int32) for c in cands]
    eng = GpuBwlsEngine(v, P, num_walkers)
    t0 = time.perf_counter()
    try:
        cand_idx, _ = eng.init_walkers(caps, b_size=P, seed=seed)
        step0 = 1
        total_steps = 0
        global_best = 10**9
        last_print = t0
        while time.perf_counter() - t0 < time_limit_s:
            cur_E, best_E, brk = eng.step_chunk(n_steps=chunk_steps, step0=step0)
            step0 += chunk_steps
            total_steps += num_walkers * chunk_steps
            mn = int(best_E.min())
            if mn < global_best:
                global_best = mn
                now = time.perf_counter()
                cnt_best = int(np.sum(best_E == mn))
                rate = total_steps / max(1e-6, now - t0)
                print(
                    f"  [n={n} {now-t0:6.1f}s] NEW BEST excess={mn} ({cnt_best} walkers) | "
                    f"cur_min={int(cur_E.min())} | {rate/1e6:.2f}M steps/s",
                    flush=True,
                )
                last_print = now
            elif time.perf_counter() - last_print >= 10.0:
                now = time.perf_counter()
                rate = total_steps / max(1e-6, now - t0)
                print(
                    f"  [n={n} {now-t0:6.1f}s] best={global_best} | cur_min={int(cur_E.min())} "
                    f"| med_cur={int(np.median(cur_E))} | {rate/1e6:.2f}M steps/s",
                    flush=True,
                )
                last_print = now
            if mn <= 0:
                w = int(np.argmin(best_E))
                _, _, best_B = eng.read_buffers()
                ci = int(cand_idx[w])
                A_bits = np.array(cands[ci]["A_bits"], dtype=np.int64)
                B_bits = best_B[w].astype(np.int64)
                # Independent full matrix + bitset verification!
                Adj = build_2block_from_AB(A_bits, B_bits)
                vm = verify_book_witness_matrix(Adj, n - 1, n)
                rows = [sum(int(Adj[u, k]) << k for k in range(2 * v)) for u in range(2 * v)]
                vb = verify_book_witness_bitset(rows, 2 * v, n - 1, n)
                dt = time.perf_counter() - t0
                print(
                    f"  *** SOLVED R(B_{n-1}, B_{n}) = {4*n-1} in {dt:.2f}s (walker {w}, cand {ci})! "
                    f"matrix={vm.passed} bitset={vb.passed} maxcodeg=({vm.max_red_codegree},{vm.max_blue_codegree}) ***",
                    flush=True,
                )
                if vm.passed and vb.passed:
                    return {
                        "n": n, "v": v, "order": 2 * v,
                        "proves": f"R(B_{n-1}, B_{n}) = {4*n-1}",
                        "elapsed_s": dt, "total_walker_steps": total_steps,
                        "phase_a_cand_idx": ci, "phase_a_G": cands[ci]["G"],
                        "max_red_codegree": vm.max_red_codegree, "max_blue_codegree": vm.max_blue_codegree,
                        "matrix_verified": vm.passed, "bitset_verified": vb.passed,
                        "A": [int(i) for i in range(v) if A_bits[i] == 1],
                        "B": [int(i) for i in range(v) if B_bits[i] == 1],
                    }
        dt = time.perf_counter() - t0
        print(f"  [n={n}] Finished budget ({dt:.1f}s): best_excess={global_best} | {total_steps/1e6:.1f}M steps", flush=True)
        return None
    finally:
        eng.close()


def main() -> None:
    data = json.loads((ROOT / "results" / "books" / "phase_a_candidates.json").read_text(encoding="utf-8"))
    differential_parity_test(data["40"])

    out_dir = ROOT / "results" / "books"
    for n, W, chunk, tlim in [
        (40, 512, 200, 10.0),
        (58, 1024, 200, 30.0),
        (64, 1536, 200, 90.0),
        (65, 1536, 200, 90.0),
    ]:
        print(f"\n=== GPU PTX BWLS: n={n} (R(B_{n-1}, B_{n}) = {4*n-1}, v={2*n-1}, W={W}) ===", flush=True)
        res = attack_target(n, data[str(n)], num_walkers=W, chunk_steps=chunk, time_limit_s=tlim, seed=9000 + n)
        if res is not None and n >= 64:
            p = out_dir / f"NEW_R_B{n-1}_B{n}_eq_{4*n-1}.json"
            p.write_text(json.dumps(res, indent=2), encoding="utf-8")
            print(f"  SAVED NEW EXACT RAMSEY NUMBER WITNESS: {p}", flush=True)


if __name__ == "__main__":
    main()
