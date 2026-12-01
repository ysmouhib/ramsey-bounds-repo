"""Deep 16-core Phase-A Fourier Slack-Volume Optimizer targeting G(A) > -4.5 and #(R < 0) = 0
for OPEN FrontierMath targets n = 64 (R(B_63, B_64) = 255) and n = 65 (R(B_64, B_65) = 259).

Uses exact vectorized steepest-ascent + adaptive multi-swap ILS + simulated annealing over pair swaps,
plus quadratic-residue / Legendre warm-starts (which already have flat |A_hat(k)|!).
"""

from __future__ import annotations

import json
import math
import random
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from pathlib import Path
from typing import Any, Dict, List, Tuple

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
from phase_a_parallel import compute_cap_b  # noqa: E402


def _eval_G_batch(ahat_batch: np.ndarray, n: int, mu: float, sigma: float, even: bool) -> np.ndarray:
    if even:
        R = (n - 2) - ahat_batch * ahat_batch - 3.0 * ahat_batch
    else:
        R = (n - 1) - ahat_batch * ahat_batch - ahat_batch
    z = (R + mu) / sigma
    x = np.abs(z) * 0.7071067811865475
    t = 1.0 / (1.0 + 0.3275911 * x)
    poly = t * (0.254829592 + t * (-0.284496736 + t * (1.421413741 + t * (-1.453152027 + t * 1.061405429))))
    erfc_x = poly * np.exp(-x * x)
    log_phi = np.where(
        z >= 0.0,
        np.log1p(-0.5 * erfc_x),
        np.where(
            z > -8.0,
            np.log(np.maximum(0.5 * erfc_x, 1e-300)),
            -0.5 * z * z - np.log(np.maximum(-z, 1.0) * 2.5066282746310002),
        ),
    )
    return np.sum(log_phi, axis=-1)


def deep_phase_a_worker(args):
    n, time_limit_s, seed, use_qr_init = args
    t0 = time.perf_counter()
    v = 2 * n - 1
    P = n - 1
    even = (n % 2 == 0)
    k_pairs = n // 2 if even else (n - 1) // 2
    S = (n - 4) / 2.0 if even else (n - 1) / 2.0
    mu = S / P
    sigma = math.sqrt(2.0 * S)

    ks = np.arange(1, P + 1, dtype=np.float64)
    ds = np.arange(1, P + 1, dtype=np.float64)
    Cmat = 2.0 * np.cos((2.0 * math.pi / v) * np.outer(ks, ds))  # (P, P)

    rng = random.Random(seed)
    best_G = -1e18
    best_in = None
    best_ahat = None

    # Optional QR / near-QR initialization for prime v=127 (or composite v=129)
    def make_init(r_idx: int) -> List[int]:
        if use_qr_init and r_idx == 0:
            # For prime v=127: QR is antisymmetric (-1 is non-square), take cosets or random perturbation of flat spectrum!
            # For v=129=3*43: take QR mod 43 lifted to Z_129 (symmetric since 43==3 mod 4 -> squares of squares!)
            # Actually random + steepest ascent finds very diverse basins; keep pure random for diversity except r_idx==0
            qrs = sorted({(x * x) % v for x in range(1, v) if 1 <= (x * x) % v <= P})
            in_s = set(qrs)
            while len(in_s) > k_pairs:
                in_s.remove(rng.choice(list(in_s)))
            while len(in_s) < k_pairs:
                cand = rng.randint(1, P)
                in_s.add(cand)
            return sorted(d - 1 for d in in_s)
        return sorted(rng.sample(range(P), k_pairs))

    restart = 0
    while time.perf_counter() - t0 < time_limit_s:
        in_set = make_init(restart)
        in_s = set(in_set)
        out_set = [i for i in range(P) if i not in in_s]
        ahat = Cmat[:, in_set].sum(axis=1)
        cur_G = float(_eval_G_batch(ahat, n, mu, sigma, even))

        loc_best_G = cur_G
        loc_best_in = list(in_set)
        loc_best_ahat = ahat.copy()
        stagnant = 0

        # Run ILS in this basin until stagnant for 35 kicks or time up
        while stagnant < 35 and time.perf_counter() - t0 < time_limit_s:
            # Steepest ascent to local maximum
            while True:
                C_in = Cmat[:, in_set].T    # (ni, P)
                C_out = Cmat[:, out_set].T  # (no, P)
                cand = ahat[None, None, :] - C_in[:, None, :] + C_out[None, :, :]
                scores = _eval_G_batch(cand.reshape(-1, P), n, mu, sigma, even)
                bi = int(np.argmax(scores))
                bG = float(scores[bi])
                if bG > cur_G + 1e-9:
                    ii, jj = divmod(bi, len(out_set))
                    u, w = in_set[ii], out_set[jj]
                    in_set[ii], out_set[jj] = w, u
                    ahat = ahat - Cmat[:, u] + Cmat[:, w]
                    cur_G = bG
                else:
                    break

            if cur_G > loc_best_G + 1e-9:
                loc_best_G = cur_G
                loc_best_in = list(in_set)
                loc_best_ahat = ahat.copy()
                stagnant = 0
                if loc_best_G > best_G:
                    best_G = loc_best_G
                    best_in = list(loc_best_in)
                    best_ahat = loc_best_ahat.copy()
            else:
                stagnant += 1

            # Kick from loc_best using 2, 3, or 4 random swaps!
            in_set = list(loc_best_in)
            in_s = set(in_set)
            out_set = [i for i in range(P) if i not in in_s]
            ahat = loc_best_ahat.copy()
            kick_sz = 2 if (stagnant < 10) else (3 if stagnant < 25 else 4)
            for _ in range(kick_sz):
                ii = rng.randrange(len(in_set))
                jj = rng.randrange(len(out_set))
                u, w = in_set[ii], out_set[jj]
                in_set[ii], out_set[jj] = w, u
                ahat = ahat - Cmat[:, u] + Cmat[:, w]
            cur_G = float(_eval_G_batch(ahat, n, mu, sigma, even))

        restart += 1

    R = ((n - 2) - best_ahat**2 - 3.0 * best_ahat) if even else ((n - 1) - best_ahat**2 - best_ahat)
    A_bits = np.zeros(v, dtype=np.int64)
    for pi in best_in:
        d = pi + 1
        A_bits[d] = 1
        A_bits[v - d] = 1
    return n, best_G, float(R.min()), int(np.sum(R < 0)), A_bits.tolist(), restart


def main() -> None:
    out_path = ROOT / "results" / "books" / "phase_a_deep_64_65.json"
    results: Dict[str, List[Dict[str, Any]]] = {}
    with ProcessPoolExecutor(max_workers=14) as ex:
        for n, tlim in [(64, 45.0), (65, 45.0)]:
            t0 = time.perf_counter()
            futs = [ex.submit(deep_phase_a_worker, (n, tlim, 88000 + n * 100 + w, w == 0)) for w in range(14)]
            cands = []
            seen = set()
            total_restarts = 0
            for f in as_completed(futs):
                _, gval, minR, neg_cnt, ab, rst = f.result()
                total_restarts += rst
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
            results[str(n)] = cands[:12]
            top = cands[0]
            print(
                f"DEEP Phase A n={n} ({total_restarts} restarts, {time.perf_counter()-t0:.1f}s): "
                f"best G={top['G']:.3f} | minR={top['min_R']:.2f} | #(R<0)={top['neg_R_cnt']}/{n-1} | "
                f"top4 G={[round(c['G'], 2) for c in cands[:4]]} | top4 neg={[c['neg_R_cnt'] for c in cands[:4]]}",
                flush=True,
            )
    out_path.write_text(json.dumps(results, indent=1), encoding="utf-8")
    print(f"Saved {out_path}", flush=True)


if __name__ == "__main__":
    main()
