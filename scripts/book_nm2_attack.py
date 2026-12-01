"""Fast 2-block-circulant solver for R(B_{n-2}, B_n) = 4n - 3 (v = 4n - 4 = 2m, m = 2n - 2 even).

Recall Dai & Lin (arXiv:2606.07214, June 2026, Theorem 2) proved:
    R(B_{n-2}, B_n) <= 4n - 3  for ALL n >= 3, n != 6.
For a 2-block-circulant graph on v = 2m vertices (m = 2n - 2 even) with D22 = comp(D11) \ {0}:
  Block 1 Seidel row X: X[0] = 0, X[-d] = X[d] in {-1, +1}. (Note X[m/2] is self-inverse!)
  Block 2 Seidel row -X.
  Cross-block Seidel row Y: Y[k] in {-1, +1}.
  Since X, Y are circulant, XY - YX = 0 identically!
  Check Wesley's n=18 (R(B_16, B_18) >= 69, m=34, |D11|=16, |D12|=16):
    sX = (m - 1) - 2|D11| = 33 - 32 = +1.
    sY = m - 2|D12| = 34 - 32 = +2.
    Block 1 row sum sigma_1 = sX + sY = +3  (Red deg = (67 - 3)/2 = 32)
    Block 2 row sum sigma_2 = sY - sX = +1  (Red deg = (67 - 1)/2 = 33)
  Check LemmaCodegSeidelBound on v = 4n - 4:
    Cross-block (S^2 = 0):
      Red:  (4n - 8 - 2*sY) / 4 = n - 2 - sY/2 <= n - 3  <=>  sY >= 2!
      Blue: (4n - 8 + 2*sY) / 4 = n - 2 + sY/2 <= n - 1  <=>  sY <= 2!
      Hence sY = +2 ALWAYS (|D12| = m/2 - 1 = n - 2)!
    Same-block (shift d != 0, C(d) = (X^2 + Y Y^T)_d):
      sX is odd (since m-1 is odd), so WLOG sX = +1 (|D11| = (m - 2)/2 = n - 2) [sX=-1 swaps B1,B2].
      Then sigma_1 = +3, sigma_2 = +1:
      - If X_d = -1 (Red in B1, Blue in B2):
          B1 Red:  (4n - 8 - 6 + C(d)) / 4 <= n - 3  <=>  C(d) <= +2
          B2 Blue: (4n - 8 + 2 + C(d)) / 4 <= n - 1  <=>  C(d) <= +2
      - If X_d = +1 (Blue in B1, Red in B2):
          B1 Blue: (4n - 8 + 6 + C(d)) / 4 <= n - 1  <=>  C(d) <= -2
          B2 Red:  (4n - 8 - 2 + C(d)) / 4 <= n - 3  <=>  C(d) <= -2
      So cap(d) = -2 * X_d for EVERY d = 1 .. m//2!!
      (Check: X_d = -1 -> cap = +2; X_d = +1 -> cap = -2!)
"""

from __future__ import annotations

import json
import math
import random
import time
from pathlib import Path
from typing import Optional, Tuple

import numpy as np


def build_2block_adj(X: np.ndarray, Y: np.ndarray) -> np.ndarray:
    m = len(X)
    idx = (np.arange(m)[None, :] - np.arange(m)[:, None]) % m
    A11 = (X[idx] == -1).astype(np.int64)
    A22 = (X[idx] == 1).astype(np.int64)
    A12 = (Y[idx] == -1).astype(np.int64)
    A = np.block([[A11, A12], [A12.T, A22]])
    np.fill_diagonal(A, 0)
    return A


def exact_verify_full(X: np.ndarray, Y: np.ndarray, s: int, t: int) -> Tuple[bool, int, int]:
    A = build_2block_adj(X, Y)
    v = A.shape[0]
    assert np.array_equal(A, A.T) and not A.diagonal().any() and np.isin(A, (0, 1)).all()
    B = 1 - A - np.eye(v, dtype=np.int64)
    cr = A @ A
    cb = B @ B
    mr = int(cr[A == 1].max())
    mb = int(cb[B == 1].max())
    return (mr <= s - 1 and mb <= t - 1), mr, mb


def compute_C(X: np.ndarray, Y: np.ndarray) -> np.ndarray:
    fx = np.fft.rfft(X.astype(np.float64))
    fy = np.fft.rfft(Y.astype(np.float64))
    p = (fx * fx.conj()).real + (fy * fy.conj()).real
    return np.rint(np.fft.irfft(p, n=len(X))).astype(np.int64)


def search_nm2(n: int, restarts: int = 20, steps: int = 80000, time_limit_s: float = 20.0, seed: int = 42):
    """Fast incremental SA for R(B_{n-2}, B_n) >= 4n - 3 on v = 4n - 4 = 2m vertices (m = 2n - 2)."""
    t0 = time.perf_counter()
    m = 2 * n - 2
    half = m // 2  # shifts d = 1..half (d=half is self-inverse!)
    rng = random.Random(seed)
    d_arr = np.arange(1, half + 1, dtype=np.int64)

    # Note: X[0] = 0. X[half] in {-1, +1} (single element). Pairs {d, m-d} for d=1..half-1.
    # Total entries in X[1..m-1] is m - 1 = 2*half - 1.
    # We need |D11| = n - 2 = half - 1 entries of -1.
    # If X[half] = +1: need (half-1)/2 pairs of -1 (only possible if half is odd, i.e., n even!).
    # If X[half] = -1: need (half-2)/2 pairs of -1 (only possible if half is even, i.e., n odd!).
    x_mid = 1 if (half % 2 == 1) else -1
    num_neg_pairs = (half - 1) // 2 if x_mid == 1 else (half - 2) // 2
    num_neg_Y = half - 1  # sY = +2

    best_E = 10**18
    best_pair = None

    for r in range(restarts):
        if time.perf_counter() - t0 > time_limit_s:
            break
        X = np.ones(m, dtype=np.int64)
        X[0] = 0
        X[half] = x_mid
        neg_p = rng.sample(range(1, half), num_neg_pairs)
        for d in neg_p:
            X[d] = X[m - d] = -1
        pos_p = [d for d in range(1, half) if X[d] == 1]

        Y = np.ones(m, dtype=np.int64)
        neg_y = rng.sample(range(m), num_neg_Y)
        Y[neg_y] = -1
        pos_y = [k for k in range(m) if Y[k] == 1]

        C_full = compute_C(X, Y)
        C = C_full[1 : half + 1].copy()
        cap = -2 * X[1 : half + 1]
        viol = np.maximum(0, C - cap)
        # Note: d=half has multiplicity 1 in full vector, d=1..half-1 has multiplicity 2; cap violation == 0 iff valid!
        E = int(np.sum(viol * viol) // 4 + np.sum(viol))
        if E < best_E:
            best_E = E
            best_pair = (X.copy(), Y.copy())
        if E == 0:
            return X.copy(), Y.copy(), 0, time.perf_counter() - t0

        T0, T1 = 12.0, 0.08
        for step in range(1, steps + 1):
            if (step & 2047) == 0 and time.perf_counter() - t0 > time_limit_s:
                break
            T = T0 * ((T1 / T0) ** (step / steps))
            if rng.random() < 0.35:
                in_i = rng.randrange(len(neg_p))
                ip_i = rng.randrange(len(pos_p))
                a = neg_p[in_i]
                b = pos_p[ip_i]
                ma, mb = m - a, m - b
                dC = 4 * (X[(a + d_arr) % m] + X[(ma + d_arr) % m] - X[(b + d_arr) % m] - X[(mb + d_arr) % m])
                pts = ((a, 2), (ma, 2), (b, -2), (mb, -2))
                for u, su in pts:
                    for v, sv in pts:
                        diff = (v - u) % m
                        if 1 <= diff <= half:
                            dC[diff - 1] += su * sv
                new_C = C + dC
                old_ca, old_cb = cap[a - 1], cap[b - 1]
                cap[a - 1] = -2  # X[a] becomes +1
                cap[b - 1] = +2  # X[b] becomes -1
                viol = np.maximum(0, new_C - cap)
                new_E = int(np.sum(viol * viol) // 4 + np.sum(viol))
                dE = new_E - E
                if dE <= 0 or rng.random() < math.exp(-dE / T):
                    neg_p[in_i] = b
                    pos_p[ip_i] = a
                    X[a] = X[ma] = 1
                    X[b] = X[mb] = -1
                    C = new_C
                    E = new_E
                    if E < best_E:
                        best_E = E
                        best_pair = (X.copy(), Y.copy())
                    if E == 0:
                        return X.copy(), Y.copy(), 0, time.perf_counter() - t0
                else:
                    cap[a - 1] = old_ca
                    cap[b - 1] = old_cb
            else:
                in_i = rng.randrange(len(neg_y))
                ip_i = rng.randrange(len(pos_y))
                a = neg_y[in_i]
                b = pos_y[ip_i]
                dC = 2 * (Y[(a + d_arr) % m] + Y[(a - d_arr) % m] - Y[(b + d_arr) % m] - Y[(b - d_arr) % m])
                diff1 = (b - a) % m
                diff2 = (a - b) % m
                if 1 <= diff1 <= half:
                    dC[diff1 - 1] -= 4
                if 1 <= diff2 <= half:
                    dC[diff2 - 1] -= 4
                new_C = C + dC
                viol = np.maximum(0, new_C - cap)
                new_E = int(np.sum(viol * viol) // 4 + np.sum(viol))
                dE = new_E - E
                if dE <= 0 or rng.random() < math.exp(-dE / T):
                    neg_y[in_i] = b
                    pos_y[ip_i] = a
                    Y[a] = 1
                    Y[b] = -1
                    C = new_C
                    E = new_E
                    if E < best_E:
                        best_E = E
                        best_pair = (X.copy(), Y.copy())
                    if E == 0:
                        return X.copy(), Y.copy(), 0, time.perf_counter() - t0

    return best_pair[0], best_pair[1], best_E, time.perf_counter() - t0


def main():
    out_dir = Path(__file__).resolve().parent.parent / "results" / "books"
    out_dir.mkdir(parents=True, exist_ok=True)
    # Test sanity on n=10 (R(B8,B10)=37) and n=18 (R(B16,B18)=69), then attack OPEN n=22, 23, 24!
    for n, tlim in [(10, 5.0), (18, 10.0), (22, 20.0), (23, 20.0), (24, 20.0)]:
        X, Y, bestE, dt = search_nm2(n, restarts=30, steps=100000, time_limit_s=tlim, seed=2200 + n)
        if bestE == 0:
            ok, mr, mb = exact_verify_full(X, Y, n - 2, n)
            print(f"SOLVED R(B_{n-2}, B_{n}) = {4*n-3} (v={4*n-4}, m={2*n-2}) in {dt:.2f}s | full_verify={ok} (maxR={mr}<={n-3}, maxB={mb}<={n-1})", flush=True)
            if ok and n >= 22:
                D11 = [int(i) for i in range(1, len(X)) if X[i] == -1]
                D12 = [int(i) for i in range(len(Y)) if Y[i] == -1]
                (out_dir / f"R_B{n-2}_B{n}_eq_{4*n-3}.json").write_text(
                    json.dumps({
                        "s": n - 2, "t": n, "order": 4 * n - 4, "m": 2 * n - 2,
                        "proves": f"R(B_{n-2}, B_{n}) = {4*n-3}",
                        "upper_bound_ref": "Dai & Lin (arXiv:2606.07214, June 2026, Theorem 2)",
                        "D11": D11, "D12": D12, "max_red_codegree": mr, "max_blue_codegree": mb, "verified": ok,
                    }, indent=2),
                    encoding="utf-8",
                )
        else:
            print(f"n={n} (v={4*n-4}): bestE={bestE} ({dt:.2f}s)", flush=True)


if __name__ == "__main__":
    main()
