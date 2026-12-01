"""Fast 1D autocorrelation + subgroup-invariant solver for R(B_{n-1}, B_n) = 4n - 1.

2-block-circulant construction on v = 4n - 2 = 2m vertices (m = 2n - 1 odd):
  Block 1 has symmetric circulant adjacency D11 subset Z_m \ {0} (Seidel matrix X, X_0 = 0, X_{-d} = X_d in {-1, +1}).
  Block 2 has complement adjacency D22 = (Z_m \ {0}) \ D11 (Seidel matrix -X).
  Cross-block has circulant adjacency D12 subset Z_m (Seidel matrix Y, Y_k in {-1, +1}).
  Total Seidel matrix S = [[X, Y], [Y^T, -X]].

Because X, Y are circulant over Z_m (or any abelian group G of order m), XY - YX = 0 identically!
Thus S^2 = [[C, 0], [0, C]] where C = X^2 + Y Y^T is circulant with off-diagonal entries
    C(d) = sum_{k} X_k X_{k+d} + sum_{k} Y_k Y_{k+d}   for d = 1, ..., (m-1)/2.

Exact codegree conditions from LemmaCodegSeidelBound:
  Let sX = sum_{k} X_k = (m - 1) - 2|D11|,  sY = sum_{k} Y_k = m - 2|D12|.
  Row sums of S: sigma_1 = sX + sY (Block 1), sigma_2 = sY - sX (Block 2).
  (1) Cross-block (S^2 = 0):
      Red:  (4n - 6 - 2*sY) / 4 <= n - 2  <=>  sY >= 1.
      Blue: (4n - 6 + 2*sY) / 4 <= n - 1  <=>  sY <= 1.
      Hence sY = 1 ALWAYS (i.e. |D12| = (m - 1)/2 = n - 1)!
  (2) Same-block (shift d != 0):
      If X_d = -1 (Red in B1, Blue in B2):
        B1 Red:  (4n - 6 - 2(sX + 1) + C(d)) / 4 <= n - 2  <=>  C(d) <= 2*sX
        B2 Blue: (4n - 6 + 2(1 - sX) + C(d)) / 4 <= n - 1  <=>  C(d) <= 2*sX
      If X_d = +1 (Blue in B1, Red in B2):
        B1 Blue: (4n - 6 + 2(sX + 1) + C(d)) / 4 <= n - 1  <=>  C(d) <= -2*sX
        B2 Red:  (4n - 6 - 2(1 - sX) + C(d)) / 4 <= n - 2  <=>  C(d) <= -2*sX

Summary:
  * If m == 1 (mod 4) [n odd]:  sX = 0 (|D11| = (m-1)/2), sY = 1 (|D12| = (m-1)/2).
    Condition: C(d) <= 0 for ALL d = 1..(m-1)/2!
  * If m == 3 (mod 4) [n even]: sX = -2 (|D11| = (m+1)/2) OR sX = +2 (|D11| = (m-3)/2), sY = 1.
    For sX = -2: C(d) <= -4 if X_d == -1, and C(d) <= +4 if X_d == +1.
    For sX = +2: C(d) <= +4 if X_d == -1, and C(d) <= -4 if X_d == +1.
    (Note sX = +2 is simply swapping B1 and B2, i.e., negating X, so WLOG sX = -2!)
"""

from __future__ import annotations

import itertools
import json
import math
import random
import sys
import time
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

import numpy as np


def build_2block_adj(X: np.ndarray, Y: np.ndarray) -> np.ndarray:
    """Build full (2m x 2m) 0/1 adjacency matrix from Seidel first rows X (X[0]=0, sym) and Y."""
    m = len(X)
    idx = (np.arange(m)[None, :] - np.arange(m)[:, None]) % m
    A11 = (X[idx] == -1).astype(np.int64)
    A22 = (X[idx] == 1).astype(np.int64)
    A12 = (Y[idx] == -1).astype(np.int64)
    A = np.block([[A11, A12], [A12.T, A22]])
    np.fill_diagonal(A, 0)
    return A


def exact_verify_full(X: np.ndarray, Y: np.ndarray, n: int) -> Tuple[bool, int, int]:
    """Independent full 2m x 2m matrix verification via A^2 and B^2."""
    A = build_2block_adj(X, Y)
    v = 2 * len(X)
    assert v == 4 * n - 2
    assert np.array_equal(A, A.T) and not A.diagonal().any()
    B = 1 - A - np.eye(v, dtype=np.int64)
    cr = A @ A
    cb = B @ B
    max_r = int(cr[A == 1].max())
    max_b = int(cb[B == 1].max())
    return (max_r <= n - 2 and max_b <= n - 1), max_r, max_b


def compute_C(X: np.ndarray, Y: np.ndarray) -> np.ndarray:
    """Exact periodic autocorrelation C(d) = (X^2 + Y Y^T)_d via integer FFT (exact for m <= 1000)."""
    fx = np.fft.rfft(X.astype(np.float64))
    fy = np.fft.rfft(Y.astype(np.float64))
    p = (fx * fx.conj()).real + (fy * fy.conj()).real
    c = np.rint(np.fft.irfft(p, n=len(X))).astype(np.int64)
    return c


def energy_2block(X: np.ndarray, Y: np.ndarray, sX: int) -> Tuple[int, np.ndarray]:
    """Return (violation_energy, C) where violation_energy == 0 iff valid Ramsey (B_{n-1}, B_n) graph."""
    m = len(X)
    half = (m - 1) // 2
    C = compute_C(X, Y)
    c_half = C[1 : half + 1]
    x_half = X[1 : half + 1]
    # cap(d) = -2 * sX * X_d  (check: if sX=-2, X_d=-1 -> cap=-4; X_d=+1 -> cap=+4; if sX=0 -> cap=0!)
    cap = -2 * sX * x_half
    viol = np.maximum(0, c_half - cap)
    # Use L2 + L1 penalty to strongly smooth high peaks
    return int(np.sum(viol * viol) // 16 + np.sum(viol) // 4), C


def multiplier_orbits(m: int, gen: int) -> Tuple[List[List[int]], List[List[int]]]:
    """Return (X_orbits on {1..m-1} closed under negation, Y_orbits on {0..m-1}) under <gen> mod m."""
    subg = []
    cur = 1
    while cur not in subg:
        subg.append(cur)
        cur = (cur * gen) % m
    # X orbits: combine d and -d
    seen_x = set()
    x_orbs = []
    for d in range(1, m):
        if d in seen_x:
            continue
        orb = sorted({(d * h) % m for h in subg} | {((-d) * h) % m for h in subg})
        for v in orb:
            seen_x.add(v)
        x_orbs.append(orb)
    # Y orbits: NOT automatically closed under negation
    seen_y = set()
    y_orbs = []
    for d in range(m):
        if d in seen_y:
            continue
        orb = sorted({(d * h) % m for h in subg})
        for v in orb:
            seen_y.add(v)
        y_orbs.append(orb)
    return x_orbs, y_orbs


def search_orbit_sa(
    n: int,
    gen: int = 1,
    restarts: int = 8,
    steps_per_restart: int = 40000,
    time_limit_s: float = 15.0,
    seed: int = 42,
) -> Optional[Tuple[np.ndarray, np.ndarray, int, float]]:
    """Fast simulated annealing over multiplier-orbit variables (gen=1 is full 2-block-circulant)."""
    t0 = time.perf_counter()
    m = 2 * n - 1
    sX = 0 if (m % 4 == 1) else -2
    target_neg_X = (m - 1 - sX) // 2  # number of -1 entries in X[1..m-1]
    target_neg_Y = (m - 1) // 2       # number of -1 entries in Y[0..m-1] (so sY = +1)

    x_orbs, y_orbs = multiplier_orbits(m, gen)
    # Verify feasibility of exact cardinality in orbit space
    nx_orbs = len(x_orbs)
    ny_orbs = len(y_orbs)
    x_sizes = np.array([len(o) for o in x_orbs], dtype=np.int64)
    y_sizes = np.array([len(o) for o in y_orbs], dtype=np.int64)

    # Precompute orbit indicator masks
    x_masks = [np.array(o, dtype=np.int64) for o in x_orbs]
    y_masks = [np.array(o, dtype=np.int64) for o in y_orbs]

    rng = random.Random(seed)
    half = (m - 1) // 2
    best_overall = 10**18
    best_pair = None

    # Precompute index map for fast O(m) delta when gen == 1 (individual flips)
    use_fast_inc = (gen == 1)
    idx_shifts = np.arange(m, dtype=np.int64)

    for r in range(restarts):
        if time.perf_counter() - t0 > time_limit_s:
            break
        # Initialize X and Y with exact target_neg counts (using greedy subset match for general orbits)
        X = np.ones(m, dtype=np.int64)
        X[0] = 0
        Y = np.ones(m, dtype=np.int64)
        xb = np.ones(nx_orbs, dtype=np.int64)  # +1 or -1 per orbit
        yb = np.ones(ny_orbs, dtype=np.int64)

        # Pick random orbits to set to -1 until sum hits target_neg (works easily when orbit sizes are uniform or small)
        def init_bits(sizes, target_neg):
            # Random DP / greedy to hit exact target_neg
            bits = np.ones(len(sizes), dtype=np.int64)
            order = list(range(len(sizes)))
            # Simple subset-sum DP to guarantee exact sum if feasible
            dp = {0: -1}
            rng.shuffle(order)
            for idx_o in order:
                sz = int(sizes[idx_o])
                for s_val in list(dp.keys()):
                    ns = s_val + sz
                    if ns <= target_neg and ns not in dp:
                        dp[ns] = idx_o
                if target_neg in dp:
                    break
            if target_neg not in dp:
                return None
            cur = target_neg
            while cur > 0:
                idx_o = dp[cur]
                bits[idx_o] = -1
                cur -= int(sizes[idx_o])
            return bits

        xb = init_bits(x_sizes, target_neg_X)
        yb = init_bits(y_sizes, target_neg_Y)
        if xb is None or yb is None:
            return None

        for oi, msk in enumerate(x_masks):
            X[msk] = xb[oi]
        for oi, msk in enumerate(y_masks):
            Y[msk] = yb[oi]

        # Compute exact C and energy
        C = compute_C(X, Y)
        cap = -2 * sX * X[1 : half + 1]
        viol = np.maximum(0, C[1 : half + 1] - cap)
        E = int(np.sum(viol * viol) // 16 + np.sum(viol) // 4)
        if E < best_overall:
            best_overall = E
            best_pair = (X.copy(), Y.copy())
        if E == 0:
            return X.copy(), Y.copy(), 0, time.perf_counter() - t0

        T_start = 8.0
        T_end = 0.08
        # Group equal-size orbits for sum-preserving swap moves!
        x_by_sz: Dict[int, List[int]] = {}
        for oi, sz in enumerate(x_sizes):
            x_by_sz.setdefault(int(sz), []).append(oi)
        y_by_sz: Dict[int, List[int]] = {}
        for oi, sz in enumerate(y_sizes):
            y_by_sz.setdefault(int(sz), []).append(oi)
        valid_x_sz = [sz for sz, lst in x_by_sz.items() if len(lst) >= 2]
        valid_y_sz = [sz for sz, lst in y_by_sz.items() if len(lst) >= 2]

        for step in range(1, steps_per_restart + 1):
            if (step & 1023) == 0 and time.perf_counter() - t0 > time_limit_s:
                break
            frac = step / steps_per_restart
            T = T_start * ((T_end / T_start) ** frac)

            do_x = (rng.random() < 0.35) if (valid_x_sz and valid_y_sz) else bool(valid_x_sz)
            if do_x:
                sz = rng.choice(valid_x_sz)
                pool = x_by_sz[sz]
                neg_list = [o for o in pool if xb[o] == -1]
                pos_list = [o for o in pool if xb[o] == 1]
                if not neg_list or not pos_list:
                    continue
                o_neg = rng.choice(neg_list)
                o_pos = rng.choice(pos_list)
                if use_fast_inc:
                    # o_neg -> +1 (+2 at a, -a), o_pos -> -1 (-2 at b, -b)
                    # Let's update C incrementally!
                    a = int(x_masks[o_neg][0])
                    b = int(x_masks[o_pos][0])
                    # Old X has X[a]=X[-a]=-1, X[b]=X[-b]=+1
                    # Delta X is +2 on {a, m-a} and -2 on {b, m-b}
                    ma, mb = m - a, m - b
                    # Compute dC(d) = sum_k (dX[k] X[k+d] + X[k] dX[k+d] + dX[k] dX[k+d])
                    # Using indices mod m:
                    # X_new = X + dX
                    # Since X is symmetric: (X_new * X_new)[d] - (X * X)[d] = 2 * sum_{k in supp(dX)} dX[k] * X[(k+d)%m] + (dX * dX)[d]
                    # Compute only for d = 1..half!
                    # Let's use pre-sliced shifts!
                    d_arr = idx_shifts[1 : half + 1]
                    dC = (
                        4 * (X[(a + d_arr) % m] + X[(ma + d_arr) % m] - X[(b + d_arr) % m] - X[(mb + d_arr) % m])
                    )
                    # Add self-term (dX * dX)[d] = sum_{u,v in {a,ma,b,mb}, (v-u)%m == d} dX[u]*dX[v]
                    pts = ((a, 2), (ma, 2), (b, -2), (mb, -2))
                    for u, su in pts:
                        for v, sv in pts:
                            diff = (v - u) % m
                            if 1 <= diff <= half:
                                dC[diff - 1] += su * sv
                    new_c = C[1 : half + 1] + dC
                    # Update cap at a and b (indices a-1, b-1 in 0..half-1, remembering a,b <= half)
                    new_cap = cap.copy()
                    new_cap[a - 1] = -2 * sX * 1
                    new_cap[b - 1] = -2 * sX * (-1)
                    viol = np.maximum(0, new_c - new_cap)
                    new_E = int(np.sum(viol * viol) // 16 + np.sum(viol) // 4)
                    dE = new_E - E
                    if dE <= 0 or rng.random() < math.exp(-dE / T):
                        xb[o_neg] = 1
                        xb[o_pos] = -1
                        X[a] = X[ma] = 1
                        X[b] = X[mb] = -1
                        C[1 : half + 1] = new_c
                        cap = new_cap
                        E = new_E
                        if E < best_overall:
                            best_overall = E
                            best_pair = (X.copy(), Y.copy())
                        if E == 0:
                            return X.copy(), Y.copy(), 0, time.perf_counter() - t0
                else:
                    X_new = X.copy()
                    X_new[x_masks[o_neg]] = 1
                    X_new[x_masks[o_pos]] = -1
                    new_E, new_C = energy_2block(X_new, Y, sX)
                    dE = new_E - E
                    if dE <= 0 or rng.random() < math.exp(-dE / T):
                        xb[o_neg] = 1
                        xb[o_pos] = -1
                        X = X_new
                        C = new_C
                        E = new_E
                        if E < best_overall:
                            best_overall = E
                            best_pair = (X.copy(), Y.copy())
                        if E == 0:
                            return X.copy(), Y.copy(), 0, time.perf_counter() - t0
            else:
                sz = rng.choice(valid_y_sz)
                pool = y_by_sz[sz]
                neg_list = [o for o in pool if yb[o] == -1]
                pos_list = [o for o in pool if yb[o] == 1]
                if not neg_list or not pos_list:
                    continue
                o_neg = rng.choice(neg_list)
                o_pos = rng.choice(pos_list)
                if use_fast_inc:
                    a = int(y_masks[o_neg][0])
                    b = int(y_masks[o_pos][0])
                    d_arr = idx_shifts[1 : half + 1]
                    # dY = +2 at a, -2 at b.
                    # (Y_new * Y_new^T)[d] - (Y * Y^T)[d] = 2*(Y[(a+d)%m] + Y[(a-d)%m] - Y[(b+d)%m] - Y[(b-d)%m]) + self_term
                    dC = 2 * (Y[(a + d_arr) % m] + Y[(a - d_arr) % m] - Y[(b + d_arr) % m] - Y[(b - d_arr) % m])
                    diff1 = (b - a) % m
                    diff2 = (a - b) % m
                    if 1 <= diff1 <= half:
                        dC[diff1 - 1] -= 4
                    if 1 <= diff2 <= half:
                        dC[diff2 - 1] -= 4
                    new_c = C[1 : half + 1] + dC
                    viol = np.maximum(0, new_c - cap)
                    new_E = int(np.sum(viol * viol) // 16 + np.sum(viol) // 4)
                    dE = new_E - E
                    if dE <= 0 or rng.random() < math.exp(-dE / T):
                        yb[o_neg] = 1
                        yb[o_pos] = -1
                        Y[a] = 1
                        Y[b] = -1
                        C[1 : half + 1] = new_c
                        E = new_E
                        if E < best_overall:
                            best_overall = E
                            best_pair = (X.copy(), Y.copy())
                        if E == 0:
                            return X.copy(), Y.copy(), 0, time.perf_counter() - t0
                else:
                    Y_new = Y.copy()
                    Y_new[y_masks[o_neg]] = 1
                    Y_new[y_masks[o_pos]] = -1
                    new_E, new_C = energy_2block(X, Y_new, sX)
                    dE = new_E - E
                    if dE <= 0 or rng.random() < math.exp(-dE / T):
                        yb[o_neg] = 1
                        yb[o_pos] = -1
                        Y = Y_new
                        C = new_C
                        E = new_E
                        if E < best_overall:
                            best_overall = E
                            best_pair = (X.copy(), Y.copy())
                        if E == 0:
                            return X.copy(), Y.copy(), 0, time.perf_counter() - t0

    return best_pair[0], best_pair[1], best_overall, time.perf_counter() - t0


def main():
    # 1. Sanity on n=10 (m=19), n=20 (m=39), n=36 (m=71)
    print("=== SANITY CHECKS ===")
    for n in (10, 20, 36):
        res = search_orbit_sa(n, gen=1, restarts=4, steps_per_restart=15000, time_limit_s=5.0, seed=100 + n)
        X, Y, bestE, dt = res
        ok, mr, mb = exact_verify_full(X, Y, n) if bestE == 0 else (False, -1, -1)
        print(f"n={n} (m={2*n-1}): bestE={bestE} ({dt:.2f}s) | full_verify={ok} (maxR={mr}<={n-2}, maxB={mb}<={n-1})", flush=True)

    # 2. Subgroup probes on OPEN n=64 (m=127 prime: subgroups of order 7 (gen=2), 9 (gen=106), 3 (gen=19), and 1)
    print("\n=== OPEN TARGET n=64: R(B_63, B_64) = 255 (m=127) ===")
    for gen, label, tlim in [(2, "H7 (order 7)", 4.0), (106, "H9 (order 9)", 4.0), (19, "H3 (order 3)", 10.0), (1, "Full 2-block", 15.0)]:
        res = search_orbit_sa(64, gen=gen, restarts=6, steps_per_restart=30000, time_limit_s=tlim, seed=6400 + gen)
        if res is None:
            print(f"n=64 {label}: infeasible orbit sizes", flush=True)
            continue
        X, Y, bestE, dt = res
        ok, mr, mb = exact_verify_full(X, Y, 64) if bestE == 0 else (False, -1, -1)
        print(f"n=64 {label}: bestE={bestE} ({dt:.2f}s) | full_verify={ok} (maxR={mr}, maxB={mb})", flush=True)

    # 3. Subgroup probes on OPEN n=65 (m=129=3*43: subgroups of order 7 (gen=4? check!), 3 (gen=4?), and 1)
    print("\n=== OPEN TARGET n=65: R(B_64, B_65) = 259 (m=129) ===")
    # Find generators of order 3 and 7 in Z_129^*
    gens_129 = []
    for g in range(2, 129):
        if math.gcd(g, 129) != 1:
            continue
        ord_g = 1
        c = g % 129
        while c != 1:
            c = (c * g) % 129
            ord_g += 1
        if ord_g in (3, 7) and all(o != ord_g for _, o in gens_129):
            gens_129.append((g, ord_g))
    for gen, ord_g in gens_129:
        res = search_orbit_sa(65, gen=gen, restarts=6, steps_per_restart=30000, time_limit_s=8.0, seed=6500 + gen)
        if res is None:
            print(f"n=65 order {ord_g} (gen={gen}): infeasible orbit sizes", flush=True)
            continue
        X, Y, bestE, dt = res
        ok, mr, mb = exact_verify_full(X, Y, 65) if bestE == 0 else (False, -1, -1)
        print(f"n=65 order {ord_g} (gen={gen}): bestE={bestE} ({dt:.2f}s) | full_verify={ok}", flush=True)
    res = search_orbit_sa(65, gen=1, restarts=6, steps_per_restart=30000, time_limit_s=15.0, seed=6501)
    X, Y, bestE, dt = res
    ok, mr, mb = exact_verify_full(X, Y, 65) if bestE == 0 else (False, -1, -1)
    print(f"n=65 Full 2-block: bestE={bestE} ({dt:.2f}s) | full_verify={ok}", flush=True)


if __name__ == "__main__":
    main()
