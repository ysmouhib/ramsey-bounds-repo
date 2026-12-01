"""Exhaustive Paley, Peisert, GF(p^r) cyclotomic, and F_p high-index cyclotomic sweep for diagonal R(k,k)."""

from __future__ import annotations

import itertools
import json
import math
import time
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

import numpy as np

REPO_ROOT = Path(__file__).resolve().parents[1]
CERT_DIR = REPO_ROOT / "certificates"


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for d in range(2, int(n ** 0.5) + 1):
        if n % d == 0:
            return False
    return True


def primitive_root(p: int) -> int:
    phi = p - 1
    facs = []
    m = phi
    d = 2
    while d * d <= m:
        if m % d == 0:
            facs.append(d)
            while m % d == 0:
                m //= d
        d += 1
    if m > 1:
        facs.append(m)
    for g in range(2, p):
        if all(pow(g, phi // f, p) != 1 for f in facs):
            return g
    raise RuntimeError(f"No primitive root for {p}")


def gaussian_rep(p: int) -> Tuple[int, int]:
    """Return unique (x, y) with p = x^2 + 4*y^2, x == 1 (mod 4), y > 0."""
    for y in range(1, int(math.isqrt(p // 4)) + 1):
        rem = p - 4 * y * y
        r = math.isqrt(rem)
        if r * r == rem:
            x = r if r % 4 == 1 else -r
            return x, y
    raise RuntimeError(f"Failed Gaussian rep for {p}")


def max_clique_exact(adj: Sequence[int], stop_if_ge: Optional[int] = None) -> int:
    """Exact max clique size on bitmask adjacency list with optional early abort if clique >= stop_if_ge."""
    n = len(adj)
    best = [0]
    aborted = [False]

    def dfs(cand: int, depth: int) -> None:
        if aborted[0]:
            return
        if depth > best[0]:
            best[0] = depth
            if stop_if_ge is not None and best[0] >= stop_if_ge:
                aborted[0] = True
                return
        if depth + cand.bit_count() <= best[0]:
            return
        # Greedy color/degree ordering not needed for m <= 120; bit-scan is ultra-fast in Python 3.12+
        while cand:
            if aborted[0] or depth + cand.bit_count() <= best[0]:
                return
            lsb = cand & -cand
            v = lsb.bit_length() - 1
            cand ^= lsb
            dfs(cand & adj[v], depth + 1)

    dfs((1 << n) - 1, 0)
    return best[0]


def cayley_clique_from_orbits(
    n: int,
    conn_set: set[int],
    orbit_reps: Sequence[int],
    sub_fn,
    stop_if_ge: Optional[int] = None,
) -> int:
    """Exact clique number of Cayley graph (G, conn_set) using edge-orbit reduction from 0.

    Since G is vertex-transitive and every edge (0, a) in a coset orbit is equivalent,
    omega(Cay(G, S)) = 2 + max_{a in orbit_reps} omega(N(0) cap N(a)).
    """
    best = 1 if conn_set else 1
    if conn_set:
        best = 2
    for a in orbit_reps:
        cn = [x for x in conn_set if x != a and sub_fn(x, a) in conn_set]
        m = len(cn)
        if stop_if_ge is not None and 2 + m < stop_if_ge and 2 + m <= best:
            continue
        adj = [0] * m
        for i in range(m):
            ui = cn[i]
            mask = 0
            for j in range(i + 1, m):
                if sub_fn(ui, cn[j]) in conn_set:
                    mask |= 1 << j
            adj[i] |= mask
            # Symmetrize
            mm = mask
            while mm:
                lsb = mm & -mm
                jj = lsb.bit_length() - 1
                mm ^= lsb
                adj[jj] |= 1 << i
        need = (stop_if_ge - 2) if stop_if_ge is not None else None
        om = 2 + max_clique_exact(adj, stop_if_ge=need)
        if om > best:
            best = om
            if stop_if_ge is not None and best >= stop_if_ge:
                return best
    return best


def paley_survey(max_p: int = 1300) -> Dict[str, object]:
    """Compute exact omega(P(p)) and Gaussian phase x/sqrt(p) for all primes p == 1 (mod 4) <= max_p."""
    t0 = time.time()
    rows = []
    record_p: Dict[int, int] = {}
    for p in range(5, max_p + 1, 4):
        if not is_prime(p):
            continue
        qr = set((x * x) % p for x in range(1, p))
        om = cayley_clique_from_orbits(p, qr, [1], lambda u, v, p=p: (u - v) % p)
        x, y = gaussian_rep(p)
        # Random-graph first-moment threshold for clique number in G(p, 1/2): 2 log2(p) - 2 log2(log2 p) + 2 log2(e/2) + 1
        lp = math.log2(p)
        rand_om = 2 * lp - 2 * math.log2(max(1.01, lp)) + 2 * math.log2(math.e / 2) + 1
        rows.append({
            "p": p,
            "omega": om,
            "x_gauss": x,
            "phase_x_over_sqrtp": round(x / math.sqrt(p), 4),
            "hanson_petridis_ub": round(math.sqrt(p / 2.0) + 1.0, 2),
            "er_expected_omega": round(rand_om, 2),
            "omega_minus_er": round(om - rand_om, 2),
        })
        record_p[om] = p

    # Compute correlation between (omega - er_expected_omega) and phase_x_over_sqrtp for p >= 50
    big = [r for r in rows if r["p"] >= 50]
    resid = np.array([r["omega_minus_er"] for r in big], dtype=float)
    phase = np.array([r["phase_x_over_sqrtp"] for r in big], dtype=float)
    corr = float(np.corrcoef(resid, phase)[0, 1])
    # Also correlation with |x|/sqrt(p)
    corr_abs = float(np.corrcoef(resid, np.abs(phase))[0, 1])

    print(f"=== Paley Survey p <= {max_p} ({len(rows)} primes, {time.time()-t0:.2f}s) ===")
    print("Max prime per omega:", sorted(record_p.items()))
    print(f"Correlation(omega - E_ER[omega], x/sqrt(p)) for p>=50: r = {corr:+.4f}, with |x|/sqrt(p): r = {corr_abs:+.4f}")
    # Print record-breaking primes where omega is strictly smaller than next smaller prime's max
    best_p_for_w = sorted(record_p.items())
    for w, p in best_p_for_w:
        r = next(row for row in rows if row["p"] == p)
        print(f"  Record omega={w:2d}: P({p:4d}) | x={r['x_gauss']:+4d} (phase={r['phase_x_over_sqrtp']:+.3f}) | ER_exp={r['er_expected_omega']:5.2f} (diff={r['omega_minus_er']:+.2f}) | HP_ub={r['hanson_petridis_ub']:5.2f}")
    return {
        "max_p": max_p,
        "count": len(rows),
        "record_max_p_per_omega": {str(k): v for k, v in best_p_for_w},
        "corr_resid_vs_gauss_phase": round(corr, 4),
        "corr_resid_vs_abs_gauss_phase": round(corr_abs, 4),
        "records_detail": [next(row for row in rows if row["p"] == p) for _, p in best_p_for_w],
        "all_primes": rows,
    }


def self_complementary_coset_subsets(d: int) -> List[Tuple[int, ...]]:
    """Return canonical subsets I of Z_d of size d/2 such that I + r == Z_d \\ I for some shift r (mod d),
    modulo translation and multiplication by units in (Z_d)^*."""
    half = d // 2
    seen = set()
    units = [u for u in range(1, d) if math.gcd(u, d) == 1]
    out = []
    # For small d <= 16, self-complementary subsets satisfy I + r = comp(I) => r must have even order in Z_d
    # Better: pick shift r with d / gcd(d, r) even, then partition Z_d into orbits under +r (each orbit has even length 2L)
    # and in each orbit we MUST alternate membership! Wait: that generates ALL self-complementary subsets in microseconds!
    for r in range(1, d):
        ord_r = d // math.gcd(d, r)
        if ord_r % 2 != 0:
            continue
        # Partition Z_d into cosets of <r>
        visited = [False] * d
        orbits = []
        for start in range(d):
            if not visited[start]:
                orb = []
                cur = start
                while not visited[cur]:
                    visited[cur] = True
                    orb.append(cur)
                    cur = (cur + r) % d
                orbits.append(orb)
        # In each orbit, choosing index 0 in I forces even positions in I and odd in comp(I), or vice versa -> 2^{#orbits} choices!
        num_orbs = len(orbits)
        if num_orbs > 12:
            continue
        for bits in range(1 << num_orbs):
            I_set = set()
            for oi, orb in enumerate(orbits):
                parity = (bits >> oi) & 1
                for idx, val in enumerate(orb):
                    if (idx & 1) == parity:
                        I_set.add(val)
            # Canonicalize under affine maps x -> u*x + b (mod d) (and complement)
            canon = None
            for u in units:
                for b in range(d):
                    cand = tuple(sorted((u * x + b) % d for x in I_set))
                    if canon is None or cand < canon:
                        canon = cand
            if canon not in seen:
                seen.add(canon)
                out.append(canon)
    return sorted(out)


def sweep_fp_cyclotomic(
    p_lo: int,
    p_hi: int,
    target_k: int,
    d_values: Sequence[int] = (4, 6, 8, 10, 12, 14, 16, 18, 20),
) -> Dict[str, object]:
    """Sweep all self-complementary cyclotomic graphs Cay(F_p, U_{i in I} C_i) for primes p in [p_lo, p_hi].

    Checks if ANY has omega < target_k (since self-complementary, alpha == omega, giving R(target_k, target_k) >= p + 1).
    """
    t0 = time.time()
    sc_cache = {d: self_complementary_coset_subsets(d) for d in d_values}
    tested = 0
    hits = []
    best_om_seen = 999
    best_examples = []

    for p in range(p_lo, p_hi + 1):
        if not is_prime(p):
            continue
        g = primitive_root(p)
        # Precompute discrete log / coset index via powers of g
        pow_g = [1] * (p - 1)
        for e in range(1, p - 1):
            pow_g[e] = (pow_g[e - 1] * g) % p

        for d in d_values:
            if (p - 1) % d != 0:
                continue
            # Need -1 in H = <g^d> so every coset is symmetric (-C_i = C_i), i.e., (p-1)/2 divisible by d -> (p-1)/d even
            if ((p - 1) // d) % 2 != 0:
                continue
            # Build cosets C_0 .. C_{d-1}
            cosets = [set() for _ in range(d)]
            for e in range(p - 1):
                cosets[e % d].add(pow_g[e])
            reps = [pow_g[i] for i in range(d)]

            for I in sc_cache[d]:
                # Skip Paley (alternating) if d > 2 and already covered? Keep it once for completeness
                if d > 2 and I == tuple(range(0, d, 2)):
                    continue
                tested += 1
                S = set()
                for i in I:
                    S |= cosets[i]
                # Since self-complementary, omega(G) == alpha(G)!
                # Abort early as soon as omega >= target_k (we only need exact omega if <= target_k)
                om = cayley_clique_from_orbits(p, S, [reps[i] for i in I], lambda u, v, p=p: (u - v) % p, stop_if_ge=target_k)
                if om < best_om_seen:
                    best_om_seen = om
                if om < target_k:
                    print(f"  *** BREAKTHROUGH HIT! R({target_k},{target_k}) >= {p+1}: p={p}, d={d}, I={I}, omega={om} ***")
                    hits.append({"p": p, "d": d, "g": g, "I": list(I), "omega": om})
                elif om == target_k and len(best_examples) < 5:
                    best_examples.append({"p": p, "d": d, "I": list(I), "omega_at_least": om})

    dt = time.time() - t0
    print(f"F_p cyclotomic sweep R({target_k},{target_k}) p in [{p_lo},{p_hi}]: tested={tested} non-Paley SC graphs, hits={len(hits)}, elapsed={dt:.2f}s")
    return {
        "target_k": target_k,
        "p_range": [p_lo, p_hi],
        "d_values": list(d_values),
        "tested_graphs": tested,
        "hits": hits,
        "elapsed_s": round(dt, 2),
    }


def sweep_gf_p2_cyclotomic(primes_p: Sequence[int], target_k_map: Dict[int, int]) -> List[Dict[str, object]]:
    """Sweep Peisert & higher-index self-complementary cyclotomic graphs over GF(p^2) where F_p^* splits!"""
    results = []
    for p in primes_p:
        q = p * p
        target_k = target_k_map[q]
        # Find irreducible quadratic x^2 - a over F_p (pick any non-square a mod p)
        qr_p = set((x * x) % p for x in range(1, p))
        a_ns = next(x for x in range(2, p) if x not in qr_p)

        # Arithmetic in GF(p^2) = F_p[sqrt(a_ns)]: elements (u, v) = u + v*sqrt(a_ns)
        def mul(x: Tuple[int, int], y: Tuple[int, int]) -> Tuple[int, int]:
            return ((x[0] * y[0] + a_ns * x[1] * y[1]) % p, (x[0] * y[1] + x[1] * y[0]) % p)

        def sub(x: Tuple[int, int], y: Tuple[int, int]) -> Tuple[int, int]:
            return ((x[0] - y[0]) % p, (x[1] - y[1]) % p)

        def pow_el(x: Tuple[int, int], e: int) -> Tuple[int, int]:
            res = (1, 0)
            base = x
            while e > 0:
                if e & 1:
                    res = mul(res, base)
                base = mul(base, base)
                e >>= 1
            return res

        # Find generator of GF(p^2)^* (order q - 1)
        phi = q - 1
        facs = []
        m = phi
        dd = 2
        while dd * dd <= m:
            if m % dd == 0:
                facs.append(dd)
                while m % dd == 0:
                    m //= dd
            dd += 1
        if m > 1:
            facs.append(m)

        gen = None
        for u in range(1, p):
            for v in range(1, p):
                cand = (u, v)
                if all(pow_el(cand, phi // f) != (1, 0) for f in facs):
                    gen = cand
                    break
            if gen is not None:
                break
        assert gen is not None

        pow_g = [(1, 0)] * phi
        for e in range(1, phi):
            pow_g[e] = mul(pow_g[e - 1], gen)

        tested = 0
        hits = []
        best_om = 999
        best_cfg = None
        for d in (4, 6, 8, 10, 12, 16):
            if phi % d != 0 or (phi // d) % 2 != 0:
                continue
            # Skip if F_p^* (index p+1) lies purely inside H_d (i.e. d divides p+1) -> would make F_p a clique!
            # Wait: actually check even if d divides p+1 if 0 is NOT in I? No, self-complementary has either 0 in I or 0 in comp(I),
            # so if d | (p+1), either Red or Blue contains the entire K_p subfield! Thus d NOT dividing (p+1) is NECESSARY!
            if (p + 1) % d == 0:
                continue
            cosets = [set() for _ in range(d)]
            for e in range(phi):
                cosets[e % d].add(pow_g[e])
            reps = [pow_g[i] for i in range(d)]

            for I in self_complementary_coset_subsets(d):
                if I == tuple(range(0, d, 2)):
                    continue  # Paley P(p^2) always has K_p
                tested += 1
                S = set()
                for i in I:
                    S |= cosets[i]
                # Exact clique number (abort at target_k + 2 so we also see near-misses!)
                om = cayley_clique_from_orbits(q, S, [reps[i] for i in I], sub, stop_if_ge=target_k + 2)
                if om < best_om:
                    best_om = om
                    best_cfg = (d, list(I))
                if om < target_k:
                    print(f"  *** GF({p}^2={q}) BREAKTHROUGH! R({target_k},{target_k}) >= {q+1}: d={d}, I={I}, omega={om} ***")
                    hits.append({"q": q, "p": p, "d": d, "I": list(I), "omega": om})

        print(f"GF({p}^2 = {q:3d}) target R({target_k},{target_k}): tested={tested:3d} SC cyclotomic graphs | best omega={best_om} (cfg={best_cfg}) | hits={len(hits)}")
        results.append({
            "q": q,
            "p": p,
            "target_k": target_k,
            "tested": tested,
            "best_omega": best_om,
            "best_cfg": best_cfg,
            "hits": hits,
        })
    return results


def main() -> None:
    out: Dict[str, object] = {}

    # 1. Exact Paley survey up to p <= 1300
    out["paley_survey"] = paley_survey(1300)

    # 2. GF(p^2) non-Paley (Peisert & higher cyclotomic) sweep where subfield F_p splits!
    print("\n=== GF(p^2) Peisert & Higher-Index Self-Complementary Cyclotomic Sweep ===")
    out["gf_p2_sweep"] = sweep_gf_p2_cyclotomic(
        primes_p=[11, 13, 17, 19],
        target_k_map={121: 6, 169: 7, 289: 8, 361: 8},
    )

    # 3. Exhaustive F_p self-complementary cyclotomic sweeps at the exact open frontiers!
    print("\n=== F_p Non-Paley Self-Complementary Cyclotomic Frontier Sweeps ===")
    out["fp_r66"] = sweep_fp_cyclotomic(103, 180, target_k=6, d_values=(4, 6, 8, 10, 12, 14, 16, 18, 20))
    out["fp_r77"] = sweep_fp_cyclotomic(205, 270, target_k=7, d_values=(4, 6, 8, 10, 12, 14, 16))
    out["fp_r88"] = sweep_fp_cyclotomic(283, 460, target_k=8, d_values=(4, 6, 8, 10, 12, 14, 16))

    out_path = CERT_DIR / "summaries" / "cyclotomic_paley_sweep.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"\nSaved {out_path}")


if __name__ == "__main__":
    main()
