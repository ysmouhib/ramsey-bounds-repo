"""16-core parallel Phase-A Fourier slack-volume optimizer for R(B_{n-1}, B_n) = 4n - 1."""

from __future__ import annotations

import json
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path
from typing import Any, Dict, List

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
from phase_a_fourier import optimize_phase_a_nm1  # noqa: E402


def _worker(args):
    n, restarts, ils_iters, seed = args
    A_bits, best_G, best_minR, best_R = optimize_phase_a_nm1(n, restarts=restarts, ils_iters=ils_iters, seed=seed)
    return n, best_G, best_minR, int(np.sum(best_R < 0)), A_bits.tolist()


def compute_cap_b(n: int, A_bits: np.ndarray) -> np.ndarray:
    """Compute exact cap_B[1..n-1] for fixed symmetric A on Z_v (v = 2n - 1)."""
    v = 2 * n - 1
    P = n - 1
    even = (n % 2 == 0)
    # Exact N_AA(d) = sum_x A[x] A[(x+d)%v]
    fa = np.fft.rfft(A_bits.astype(np.float64))
    naa = np.rint(np.fft.irfft((fa * fa.conj()).real, n=v)).astype(np.int64)
    # Check exactness by direct sum on d=1
    assert int(np.sum(A_bits * np.roll(A_bits, -1))) == int(naa[1])
    cap = np.empty(P, dtype=np.int64)
    for d in range(1, P + 1):
        if even:
            bound = (n - 2) if A_bits[d] == 1 else (n + 1)
        else:
            bound = (n - 2) if A_bits[d] == 1 else (n - 1)
        cap[d - 1] = bound - naa[d]
    return cap


def main() -> None:
    out_path = ROOT / "results" / "books" / "phase_a_candidates.json"
    out_path.parent.mkdir(parents=True, exist_ok=True)
    # Run 12 workers per target for n = 40, 58, 64, 65
    configs = [
        (40, 2, 120, 4),
        (58, 3, 250, 8),
        (64, 4, 500, 12),
        (65, 4, 500, 12),
    ]
    results: Dict[str, List[Dict[str, Any]]] = {}
    with ProcessPoolExecutor(max_workers=12) as ex:
        for n, restarts, ils_iters, n_workers in configs:
            t0 = time.perf_counter()
            futs = [ex.submit(_worker, (n, restarts, ils_iters, 70000 + n * 100 + w)) for w in range(n_workers)]
            cands = []
            seen = set()
            for f in as_completed(futs):
                _, gval, minR, neg_cnt, ab = f.result()
                key = tuple(ab)
                if key not in seen:
                    seen.add(key)
                    cap = compute_cap_b(n, np.array(ab, dtype=np.int64))
                    cands.append({
                        "n": n, "v": 2 * n - 1, "G": gval, "min_R": minR,
                        "neg_R_cnt": neg_cnt, "min_cap_B": int(cap.min()),
                        "A_bits": ab, "cap_B": cap.tolist(),
                    })
            cands.sort(key=lambda c: -c["G"])
            results[str(n)] = cands[:8]
            dt = time.perf_counter() - t0
            top = cands[0]
            print(
                f"n={n:2d} (v={2*n-1:3d}): best G={top['G']:7.3f} | minR={top['min_R']:6.2f} | "
                f"#(R<0)={top['neg_R_cnt']}/{n-1} | min_capB={top['min_cap_B']} | "
                f"top3 G={[round(c['G'], 2) for c in cands[:3]]} ({dt:.2f}s)",
                flush=True,
            )
    out_path.write_text(json.dumps(results, indent=1), encoding="utf-8")
    print(f"Saved {out_path}", flush=True)


if __name__ == "__main__":
    main()
