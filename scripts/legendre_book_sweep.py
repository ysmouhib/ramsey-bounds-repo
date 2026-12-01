"""Exact PSD-hashing search for symmetric-X Legendre pairs proving R(B_{n-1}, B_n) = 4n - 1
via Theorem ThmDouble (Chung & Wesley 2026, arXiv:2610.36522) on genuinely open cases!

For odd q = n - 1 == 1 (mod 4), let x, y : Z_q -> {-1, +1} satisfy:
  (1) x(-d) = x(d) (X symmetric), x(0) = -1, sum(x) = -1
  (2) sum(y) = +1
  (3) periodic autocorrelation (x*x + y*y)(d) = -2 for all d != 0
      <=> DFT power spectrum |X_hat(k)|^2 + |Y_hat(k)|^2 = 2q + 2 for all k != 0.

Then the explicit (4q+2) x (4q+2) Seidel matrix Sigma from ThmDouble has all row sums = +1
and all off-diagonal entries of Sigma^2 <= 0, hence by Corollary CorMaster gives a Ramsey
(B_{n-1}, B_n; 4n-2) graph proving R(B_{n-1}, B_n) = 4n - 1!

We check EVERY candidate directly by building the full (4n-2) x (4n-2) adjacency matrix A
and verifying max codegree in A <= n-2 and in complement(A) <= n-1 via A^2 and B^2!
"""

from __future__ import annotations

import itertools
import json
import math
import sys
import time
from pathlib import Path
from typing import Dict, List, Optional, Tuple

import numpy as np


def build_thmdouble_adj(x: np.ndarray, y: np.ndarray) -> np.ndarray:
    """Build full (4q+2) x (4q+2) 0/1 adjacency matrix from ThmDouble (lines 870-917 of 2610.36522)."""
    q = len(x)
    idx = (np.arange(q)[None, :] - np.arange(q)[:, None]) % q
    X = x[idx]
    Y = y[idx]
    Iq = np.eye(q, dtype=np.int64)
    T = np.block([[X + Iq, Y], [Y.T, -X - Iq]])
    R = np.block([[-Iq, np.zeros((q, q), dtype=np.int64)], [np.zeros((q, q), dtype=np.int64), Iq]])
    U = np.block([[T, T + R], [T + R, -T]])
    V = np.array([[0, 1], [1, 0]], dtype=np.int64)
    L_pat = np.array([[1, -1], [-1, -1], [1, 1], [-1, 1]], dtype=np.int64)
    L = np.kron(L_pat, np.ones((q, 1), dtype=np.int64))
    Sigma = np.block([[U, L], [L.T, V]])
    # Seidel matrix S = J - I - 2A => A = (J - I - S) // 2
    v = 4 * q + 2
    assert Sigma.shape == (v, v)
    assert np.array_equal(Sigma, Sigma.T)
    assert np.all(np.diag(Sigma) == 0)
    assert np.all(np.isin(Sigma + np.eye(v, dtype=np.int64), (-1, 1)))
    A = (1 - np.eye(v, dtype=np.int64) - Sigma) // 2
    return A


def verify_book_full(A: np.ndarray, s: int, t: int) -> Tuple[bool, int, int]:
    v = A.shape[0]
    assert np.array_equal(A, A.T) and not A.diagonal().any() and np.isin(A, (0, 1)).all()
    B = 1 - A - np.eye(v, dtype=np.int64)
    cr = A @ A
    cb = B @ B
    mr = int(cr[A == 1].max())
    mb = int(cb[B == 1].max())
    return (mr <= s - 1 and mb <= t - 1), mr, mb


def szekeres_test(Q: int) -> None:
    """Sanity check ThmDouble on Szekeres Q == 3 (mod 8), e.g. Q=43 -> q=21, n=22."""
    # Find primitive root mod Q
    g = next(a for a in range(2, Q) if len({pow(a, k, Q) for k in range(1, Q)}) == Q - 1)
    q = (Q - 1) // 2
    sq_gen = (g * g) % Q
    # Legendre symbol mod Q
    def chi(a: int) -> int:
        a %= Q
        if a == 0:
            return 0
        return 1 if pow(a, (Q - 1) // 2, Q) == 1 else -1
    x = np.array([chi(1 + pow(sq_gen, k, Q)) for k in range(q)], dtype=np.int64)
    y = np.array([1 if k == 0 else chi(1 - pow(sq_gen, k, Q)) for k in range(q)], dtype=np.int64)
    A = build_thmdouble_adj(x, y)
    ok, mr, mb = verify_book_full(A, q, q + 1)
    print(f"Sanity Szekeres Q={Q} -> n={q+1} (v={4*q+2}): verified={ok} (maxR={mr}<={q-1}, maxB={mb}<={q})", flush=True)


def subgroup_elements(q: int, gen: int) -> List[int]:
    subg = []
    cur = 1
    while cur not in subg:
        subg.append(cur)
        cur = (cur * gen) % q
    return subg


def find_interesting_subgroups(q: int) -> List[Tuple[int, int]]:
    """Find cyclic subgroups of Z_q^* of order >= 3 (one generator per distinct subgroup)."""
    seen_groups = set()
    out = []
    for g in range(2, q):
        if math.gcd(g, q) != 1:
            continue
        subg = frozenset(subgroup_elements(q, g))
        if len(subg) >= 3 and subg not in seen_groups:
            seen_groups.add(subg)
            out.append((g, len(subg)))
    out.sort(key=lambda t: (-t[1], t[0]))
    return out


def build_orbits(q: int, subg: List[int]) -> Tuple[List[List[int]], List[List[int]], List[List[int]]]:
    """Return:
    - x_orbs: orbits on {1..q-1} under subg U (-subg) [symmetric X]
    - y_skew_orbs: paired half-orbits (O, -O) on {1..q-1} for skew-symmetric Y (if -1 not in subg!)
    - y_gen_orbs: orbits on {0..q-1} under subg [general Y]
    """
    seen = set()
    x_orbs = []
    for d in range(1, q):
        if d in seen:
            continue
        orb = sorted({(d * h) % q for h in subg} | {((-d) * h) % q for h in subg})
        seen.update(orb)
        x_orbs.append(orb)

    seen_y = set()
    y_gen_orbs = []
    for d in range(q):
        if d in seen_y:
            continue
        orb = sorted({(d * h) % q for h in subg})
        seen_y.update(orb)
        y_gen_orbs.append(orb)

    # Skew-symmetric Y possible iff for every d != 0, (-d) not in {d*h : h in subg}
    y_skew_pairs = []
    seen_s = set()
    skew_ok = True
    for d in range(1, q):
        if d in seen_s:
            continue
        o_pos = sorted({(d * h) % q for h in subg})
        o_neg = sorted({((-d) * h) % q for h in subg})
        if set(o_pos) & set(o_neg):
            skew_ok = False
            break
        seen_s.update(o_pos)
        seen_s.update(o_neg)
        y_skew_pairs.append((o_pos, o_neg))
    if not skew_ok:
        y_skew_pairs = []
    return x_orbs, y_skew_pairs, y_gen_orbs


def enum_subset_sum(sizes: List[int], target: int, max_count: int = 500000) -> Optional[List[Tuple[int, ...]]]:
    """Enumerate all index subsets whose sizes sum to target, aborting if count > max_count."""
    # First count via DP to avoid blowing up memory!
    n = len(sizes)
    dp = [0] * (target + 1)
    dp[0] = 1
    for sz in sizes:
        for s in range(target, sz - 1, -1):
            dp[s] += dp[s - sz]
    total = dp[target]
    if total == 0 or total > max_count:
        return None
    # Group identical sizes? No, standard backtracking with suffix sum pruning is instant for <= 500k
    suffix = [0] * (n + 1)
    for i in range(n - 1, -1, -1):
        suffix[i] = suffix[i + 1] + sizes[i]
    res: List[Tuple[int, ...]] = []
    cur: List[int] = []

    def dfs(i: int, rem: int) -> None:
        if rem == 0:
            res.append(tuple(cur))
            return
        if i == n or rem < 0 or rem > suffix[i]:
            return
        # include
        if sizes[i] <= rem:
            cur.append(i)
            dfs(i + 1, rem - sizes[i])
            cur.pop()
        # exclude
        dfs(i + 1, rem)

    dfs(0, target)
    return res


def psd_hash_search(q: int, gen: int, max_enum_x: int = 50000, max_enum_y: int = 400000) -> Optional[Tuple[np.ndarray, np.ndarray, str]]:
    """Exact PSD-hash search for Legendre pairs (x, y) of length q invariant under <gen>."""
    subg = subgroup_elements(q, gen)
    x_orbs, y_skew_pairs, y_gen_orbs = build_orbits(q, subg)
    target_neg_x = (q - 1) // 2  # excluding x[0]=-1, need (q-1)/2 entries of -1 and (q-1)/2 entries of +1 => sum(x) = -1!
    x_sizes = [len(o) for o in x_orbs]
    x_sols = enum_subset_sum(x_sizes, target_neg_x, max_count=max_enum_x)
    if x_sols is None:
        return None

    # Precompute integer-rounded PSD keys for all valid x (filtering PSD <= 2q + 2!)
    target_psd = 2 * q + 2
    # Select representative frequencies (one per dual orbit under <gen> U <-gen>) to make hash keys compact & exact!
    seen_f = set()
    freq_reps = []
    for k in range(1, (q + 1) // 2):
        if k in seen_f:
            continue
        orb = {(k * h) % q for h in subg} | {((-k) * h) % q for h in subg}
        seen_f.update(orb)
        freq_reps.append(k)
    freqs = np.array(freq_reps, dtype=np.int64)
    # Build cos/sin tables: shape (len(freqs), q)
    ang = (2.0 * math.pi / q) * np.outer(freqs, np.arange(q))
    COS = np.cos(ang)
    SIN = np.sin(ang)

    # Orbit sums of cos for X (symmetric => sin part is identically 0!)
    x_orb_cos = np.array([COS[:, o].sum(axis=1) for o in x_orbs])  # (nx, nf)
    base_x_cos = COS.sum(axis=1) - 2.0 * COS[:, 0]  # X = +1 everywhere except X[0] = -1

    # Hash table: rounded needed Y PSD -> x_sol
    SCALE = 10000
    needed_map: Dict[Tuple[int, ...], Tuple[int, ...]] = {}
    # Batch process x_sols
    nx_valid = 0
    for sol in x_sols:
        if sol:
            xhat = base_x_cos - 2.0 * x_orb_cos[list(sol)].sum(axis=0)
        else:
            xhat = base_x_cos
        psd_x = xhat * xhat
        if psd_x.max() > target_psd + 1e-4:
            continue
        nx_valid += 1
        need_y = target_psd - psd_x
        key = tuple(np.rint(need_y * SCALE).astype(np.int64).tolist())
        needed_map[key] = sol

    if not needed_map:
        return None

    # Mode A: Skew-symmetric Y (y[0]=+1, y[-d]=-y[d] => sum(y)=+1 automatically! Real part = 1, imag part varies!)
    if y_skew_pairs and len(y_skew_pairs) <= 20:
        ns = len(y_skew_pairs)
        # For each pair (o_pos, o_neg), setting o_pos=+1, o_neg=-1 contributes +2j*sin(o_pos)
        # Wait: y[0] = +1 -> Re(Y_hat) = 1.0 identically! Im(Y_hat) = sum_p s_p * (-2 * SIN[:, o_pos].sum(1))
        pair_sin = np.array([2.0 * SIN[:, o_pos].sum(axis=1) for o_pos, _ in y_skew_pairs])  # (ns, nf)
        # Vectorized over chunks of 4096 bitmasks!
        total_y = 1 << ns
        for start in range(0, total_y, 4096):
            end = min(total_y, start + 4096)
            masks = np.arange(start, end, dtype=np.int64)
            bits = ((masks[:, None] >> np.arange(ns)) & 1) * 2 - 1  # {-1, +1} of shape (B, ns)
            im = bits.astype(np.float64) @ pair_sin  # (B, nf)
            psd_y = 1.0 + im * im
            keys = np.rint(psd_y * SCALE).astype(np.int64)
            for bi in range(end - start):
                k = tuple(keys[bi].tolist())
                if k in needed_map:
                    # Verify exact integer autocorrelation!
                    x_vec = np.ones(q, dtype=np.int64)
                    x_vec[0] = -1
                    for oi in needed_map[k]:
                        x_vec[x_orbs[oi]] = -1
                    y_vec = np.ones(q, dtype=np.int64)
                    for pi, (o_pos, o_neg) in enumerate(y_skew_pairs):
                        sgn = 1 if ((start + bi) >> pi) & 1 else -1
                        y_vec[o_pos] = sgn
                        y_vec[o_neg] = -sgn
                    # Exact check!
                    A = build_thmdouble_adj(x_vec, y_vec)
                    ok, mr, mb = verify_book_full(A, q, q + 1)
                    if ok:
                        return x_vec, y_vec, f"skew_subg_ord{len(subg)}_gen{gen}"

    # Mode B: General subg-invariant Y with sum(y) = +1 (target_neg_y = (q-1)//2)
    y_sizes = [len(o) for o in y_gen_orbs]
    y_sols = enum_subset_sum(y_sizes, (q - 1) // 2, max_count=max_enum_y)
    if y_sols is not None:
        y_orb_c = np.array([COS[:, o].sum(axis=1) for o in y_gen_orbs])
        y_orb_s = np.array([SIN[:, o].sum(axis=1) for o in y_gen_orbs])
        base_yc = COS.sum(axis=1)
        base_ys = SIN.sum(axis=1)
        # Vectorized chunk evaluation
        ny = len(y_gen_orbs)
        for start in range(0, len(y_sols), 4096):
            chunk = y_sols[start : start + 4096]
            B = len(chunk)
            M = np.zeros((B, ny), dtype=np.float64)
            for bi, sol in enumerate(chunk):
                if sol:
                    M[bi, list(sol)] = 1.0
            re = base_yc[None, :] - 2.0 * (M @ y_orb_c)
            im = base_ys[None, :] - 2.0 * (M @ y_orb_s)
            psd_y = re * re + im * im
            keys = np.rint(psd_y * SCALE).astype(np.int64)
            for bi in range(B):
                k = tuple(keys[bi].tolist())
                if k in needed_map:
                    x_vec = np.ones(q, dtype=np.int64)
                    x_vec[0] = -1
                    for oi in needed_map[k]:
                        x_vec[x_orbs[oi]] = -1
                    y_vec = np.ones(q, dtype=np.int64)
                    for oi in chunk[bi]:
                        y_vec[y_gen_orbs[oi]] = -1
                    A = build_thmdouble_adj(x_vec, y_vec)
                    ok, mr, mb = verify_book_full(A, q, q + 1)
                    if ok:
                        return x_vec, y_vec, f"gen_subg_ord{len(subg)}_gen{gen}"

    return None


def main() -> None:
    szekeres_test(43)  # n = 22
    # All open n == 2 (mod 4) in Table.tex of arXiv:2610.36522 (up to n=200):
    # Check Table.tex: 78, 94, 130, 146, 162, 178!
    open_n_list = [78, 94, 130, 146, 162, 178]
    out_dir = Path(__file__).resolve().parent.parent / "results" / "books"
    out_dir.mkdir(parents=True, exist_ok=True)
    for n in open_n_list:
        q = n - 1
        subgs = find_interesting_subgroups(q)
        print(f"\n=== OPEN n={n} (q={q}, R(B_{n-1},B_{n})={4*n-1}): {len(subgs)} cyclic subgroups ===", flush=True)
        solved = False
        for gen, ord_g in subgs:
            subg = subgroup_elements(q, gen)
            x_orbs, y_skew, y_gen = build_orbits(q, subg)
            x_sols = enum_subset_sum([len(o) for o in x_orbs], (q - 1) // 2, max_count=50000)
            if x_sols is None:
                continue
            y_sols_cnt = 0
            ys = enum_subset_sum([len(o) for o in y_gen], (q - 1) // 2, max_count=400000)
            y_sols_cnt = len(ys) if ys is not None else -1
            print(f"  subg ord={ord_g:2d} (gen={gen:3d}): |X_sols|={len(x_sols)}, skew_bits={len(y_skew)}, |Y_gen|={y_sols_cnt}", flush=True)
            t0 = time.perf_counter()
            res = psd_hash_search(q, gen)
            dt = time.perf_counter() - t0
            if res is not None:
                x_vec, y_vec, tag = res
                A = build_thmdouble_adj(x_vec, y_vec)
                ok, mr, mb = verify_book_full(A, n - 1, n)
                print(f"  *** JACKPOT!! n={n}: R(B_{n-1}, B_{n}) = {4*n-1} SOLVED via {tag} in {dt:.2f}s | verified={ok} (maxR={mr}<={n-2}, maxB={mb}<={n-1}) ***", flush=True)
                (out_dir / f"OPEN_R_B{n-1}_B{n}_eq_{4*n-1}.json").write_text(
                    json.dumps({
                        "n": n, "q": q, "order": 4 * n - 2, "proves": f"R(B_{n-1}, B_{n}) = {4*n-1}",
                        "method": tag, "max_red_codegree": mr, "max_blue_codegree": mb,
                        "verified": ok, "x": x_vec.tolist(), "y": y_vec.tolist(),
                    }, indent=2),
                    encoding="utf-8",
                )
                solved = True
                break
        if not solved:
            print(f"  No cyclic-subgroup Legendre pair found for n={n} within enum limits.", flush=True)


if __name__ == "__main__":
    main()
