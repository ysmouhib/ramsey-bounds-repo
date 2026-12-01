"""Two-Phase Fourier Slack-Volume (Phase A) + Weighted Breakout Local Search (Phase B)
for R(B_{n-1}, B_n) = 4n - 1 (v = 2n - 1) and R(B_{n-2}, B_n) = 4n - 3 (v = 2n - 2).

Phase A optimizes symmetric A subset Z_v \ {0} to maximize the Fourier slack-volume log-probability
    G(A) = sum_{k=1}^{P} log Phi((R(k) + mu) / sigma)
where for R(B_{n-1}, B_n):
  - n even: |A| = n, |B| = n - 1, R(k) = (n - 2) - A_hat(k)^2 - 3*A_hat(k), S = (n - 4)/2, P = n - 1
  - n odd:  |A| = n - 1, |B| = n - 1, R(k) = (n - 1) - A_hat(k)^2 - A_hat(k), S = (n - 1)/2, P = n - 1
Since B exists only if |B_hat(k)|^2 = R(k) - g_hat(k) >= 0 for all k, making R(k) strongly positive
dramatically shrinks the Phase B search difficulty!
"""

from __future__ import annotations

import json
import math
import random
import time
from pathlib import Path
from typing import List, Tuple

import numpy as np


def _norm_logcdf(z: np.ndarray) -> np.ndarray:
    """Fast accurate approximation of log(Phi(z)) without scipy."""
    # Exact via math.erfc vectorized using np.frompyfunc? Even faster: erfc rational / erf on array
    # Use piecewise accurate formula: for z > -5 use erfc, for z <= -5 use asymptotic -0.5*z^2 - log(-z*sqrt(2*pi))
    out = np.empty_like(z, dtype=np.float64)
    # Vectorized math.erfc via listcomp is fast for length <= 100!
    inv_s2 = 1.0 / math.sqrt(2.0)
    for i, val in enumerate(z):
        if val > -6.0:
            p = 0.5 * math.erfc(-val * inv_s2)
            out[i] = math.log(max(p, 1e-300))
        else:
            # Asymptotic expansion for log Phi(z) as z -> -inf
            out[i] = -0.5 * val * val - math.log(-val * math.sqrt(2.0 * math.pi))
    return out


def optimize_phase_a_nm1(
    n: int,
    restarts: int = 12,
    ils_iters: int = 800,
    seed: int = 42,
) -> Tuple[np.ndarray, float, float, np.ndarray]:
    """Iterated Local Search maximizing Fourier slack-volume G(A) for R(B_{n-1}, B_n)."""
    v = 2 * n - 1
    P = n - 1  # number of pairs {d, v-d}, d = 1..P
    even = (n % 2 == 0)
    k_pairs = n // 2 if even else (n - 1) // 2  # number of pairs in A
    S = (n - 4) / 2.0 if even else (n - 1) / 2.0
    mu = S / P
    sigma = math.sqrt(2.0 * S)

    # Precompute 2*cos(2*pi*k*d/v) for k = 1..P, d = 1..P -> shape (P, P)
    ks = np.arange(1, P + 1, dtype=np.float64)
    ds = np.arange(1, P + 1, dtype=np.float64)
    Cmat = 2.0 * np.cos((2.0 * math.pi / v) * np.outer(ks, ds))  # Cmat[:, d-1] is contribution of pair d to A_hat(k)

    def score_from_ahat(ahat: np.ndarray) -> Tuple[float, float]:
        if even:
            R = (n - 2) - ahat * ahat - 3.0 * ahat
        else:
            R = (n - 1) - ahat * ahat - ahat
        z = (R + mu) / sigma
        # Fast vectorized approximation of log Phi(z) using tanh / sigmoid? Let's use accurate numpy polynomial for erfc or exact!
        # Wait: for fast inner loop over all swaps (k_pairs * (P - k_pairs) ~ 1000 swaps), let's vectorize!
        # Accurate log_Phi(z) in pure numpy:
        # Abramowitz & Stegun 7.1.26 for erfc(|z|/sqrt(2))! Max error < 1.5e-7!
        x = np.abs(z) * 0.7071067811865475
        t = 1.0 / (1.0 + 0.3275911 * x)
        poly = t * (0.254829592 + t * (-0.284496736 + t * (1.421413741 + t * (-1.453152027 + t * 1.061405429))))
        erfc_x = poly * np.exp(-x * x)
        # If z >= 0: Phi(z) = 1 - 0.5*erfc_x; if z < 0: Phi(z) = 0.5*erfc_x (or asymptotic for z < -8)
        log_phi = np.where(
            z >= 0.0,
            np.log1p(-0.5 * erfc_x),
            np.where(z > -8.0, np.log(np.maximum(0.5 * erfc_x, 1e-300)), -0.5 * z * z - np.log(np.maximum(-z, 1.0) * 2.5066282746310002)),
        )
        return float(np.sum(log_phi)), float(np.min(R))

    def eval_batch_ahat(ahat_batch: np.ndarray) -> np.ndarray:
        """ahat_batch: shape (M, P) -> returns scores of shape (M,)."""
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
            np.where(z > -8.0, np.log(np.maximum(0.5 * erfc_x, 1e-300)), -0.5 * z * z - np.log(np.maximum(-z, 1.0) * 2.5066282746310002)),
        )
        return np.sum(log_phi, axis=1)

    rng = random.Random(seed)
    best_G = -1e18
    best_minR = -1e18
    best_in_pairs = None
    best_R = None

    for r in range(restarts):
        in_set = sorted(rng.sample(range(P), k_pairs))
        out_set = [i for i in range(P) if i not in in_set]
        ahat = Cmat[:, in_set].sum(axis=1)
        cur_G, cur_minR = score_from_ahat(ahat)

        # Steepest ascent + 3-swap ILS kick
        loc_best_G = cur_G
        loc_best_in = list(in_set)
        loc_best_ahat = ahat.copy()

        for it in range(ils_iters):
            # Evaluate ALL (k_pairs * (P - k_pairs)) swaps in one vectorized mat op!
            in_arr = np.array(in_set, dtype=np.int64)
            out_arr = np.array(out_set, dtype=np.int64)
            # delta[i, j, :] = Cmat[:, out[j]] - Cmat[:, in[i]] -> shape (ni, no, P)
            # Flattened (ni * no, P)
            C_in = Cmat[:, in_arr].T   # (ni, P)
            C_out = Cmat[:, out_arr].T # (no, P)
            cand_ahat = ahat[None, None, :] - C_in[:, None, :] + C_out[None, :, :]
            scores = eval_batch_ahat(cand_ahat.reshape(-1, P))
            bi = int(np.argmax(scores))
            bG = float(scores[bi])
            if bG > cur_G + 1e-9:
                ii, jj = divmod(bi, len(out_set))
                u = in_set[ii]
                w = out_set[jj]
                in_set[ii] = w
                out_set[jj] = u
                ahat = ahat - Cmat[:, u] + Cmat[:, w]
                cur_G = bG
                if cur_G > loc_best_G:
                    loc_best_G = cur_G
                    loc_best_in = list(in_set)
                    loc_best_ahat = ahat.copy()
            else:
                # Hit local optimum: revert to loc_best and do 3 random swaps (phaseH.c ILS!)
                in_set = list(loc_best_in)
                in_s = set(in_set)
                out_set = [i for i in range(P) if i not in in_s]
                ahat = loc_best_ahat.copy()
                for _ in range(3):
                    ii = rng.randrange(len(in_set))
                    jj = rng.randrange(len(out_set))
                    u, w = in_set[ii], out_set[jj]
                    in_set[ii], out_set[jj] = w, u
                    ahat = ahat - Cmat[:, u] + Cmat[:, w]
                cur_G, _ = score_from_ahat(ahat)

        final_G, final_minR = score_from_ahat(loc_best_ahat)
        if final_G > best_G:
            best_G = final_G
            best_minR = final_minR
            best_in_pairs = list(loc_best_in)
            best_R = ((n - 2) - loc_best_ahat**2 - 3.0 * loc_best_ahat) if even else ((n - 1) - loc_best_ahat**2 - loc_best_ahat)

    A_bits = np.zeros(v, dtype=np.int64)
    for pi in best_in_pairs:
        d = pi + 1
        A_bits[d] = 1
        A_bits[v - d] = 1
    return A_bits, best_G, best_minR, best_R


def main():
    for n in (40, 58, 64, 65):
        t0 = time.perf_counter()
        A_bits, best_G, best_minR, best_R = optimize_phase_a_nm1(n, restarts=6, ils_iters=250, seed=1000 + n)
        dt = time.perf_counter() - t0
        neg_cnt = int(np.sum(best_R < 0))
        print(f"Phase A n={n:2d} (v={2*n-1:3d}): G={best_G:7.3f} | min(R)={best_minR:6.2f} | #(R<0)={neg_cnt}/{n-1} | ({dt:.2f}s)", flush=True)


if __name__ == "__main__":
    main()
