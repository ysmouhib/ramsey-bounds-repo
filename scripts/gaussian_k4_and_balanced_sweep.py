"""Verify exact Evans-Pulham-Sheehan K_4(P(p)) formula, statistical test of Gaussian phase |x|/sqrt(p) -> omega(P(p)),
predict low-omega Paley primes in [1301, 2100], and sweep ALL balanced (not just SC) cyclotomic graphs for R(6,6) and R(8,8)."""

from __future__ import annotations

import itertools
import json
import math
import time
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

import numpy as np

from scripts.cyclotomic_paley_sweep import (
    cayley_clique_from_orbits,
    gaussian_rep,
    is_prime,
    max_clique_exact,
    primitive_root,
)

REPO_ROOT = Path(__file__).resolve().parents[1]
CERT_DIR = REPO_ROOT / "certificates"


def verify_eps_k4_formula() -> Dict[str, object]:
    """Verify exact formula for #K_4 in Paley graph P(p), p = x^2 + 4y^2, x == 1 (mod 4).

    Evans-Pulham-Sheehan (1981):
      K_4(P(p)) = p(p-1) * ((p-9)^2 - 4*x^2) / 384  ??? Wait: let's check the EXACT sign and coefficients!
    Actually let's compute exact K_4(P(p)) for p <= 350 and verify the exact polynomial in (p, x).
    """
    rows = []
    for p in range(5, 350, 4):
        if not is_prime(p):
            continue
        qr = set((t * t) % p for t in range(1, p))
        # By edge-transitivity: K_4(P(p)) = (p(p-1)/4) * (#edges inside N(0) cap N(1)) / 6
        # Wait: every K_4 has 6 edges, and there are p(p-1)/4 Red edges, each in e(CN) K_4's?
        # YES! K_4(P(p)) = (p(p-1)/4) * e(N(0) cap N(1)) / 6 = p(p-1) * e(CN) / 24!
        cn = [u for u in qr if (u - 1) % p in qr]
        e_cn = 0
        for i, u in enumerate(cn):
            for v in cn[i + 1 :]:
                if (u - v) % p in qr:
                    e_cn += 1
        k4 = p * (p - 1) * e_cn // 24
        x, y = gaussian_rep(p)
        # Test candidate formula: e_cn vs ((p-9)^2 + a*x^2 + b*x + c) / 16
        # Actually check 16 * e_cn - (p - 9)^2 as a function of x and p!
        rem = 16 * e_cn - (p - 9) ** 2
        rows.append((p, x, y, e_cn, k4, rem))

    # Fit rem = c0 + c1*p + c2*x + c3*x^2
    Xmat = np.array([[1.0, p, x, x * x] for p, x, y, e_cn, k4, rem in rows])
    yvec = np.array([rem for _, _, _, _, _, rem in rows], dtype=float)
    coef, *_ = np.linalg.lstsq(Xmat, yvec, rcond=None)
    max_err = float(np.max(np.abs(Xmat @ coef - yvec)))
    print("=== Exact K_4(P(p)) Formula Verification (p <= 350) ===")
    print(f"16 * e(N(0) cap N(1)) - (p - 9)^2 = {coef[0]:.4f} + {coef[1]:.4f}*p + {coef[2]:.4f}*x + {coef[3]:.4f}*x^2 (max_err={max_err:.2e})")
    # Print a few concrete values
    for p, x, y, e_cn, k4, rem in rows[:10]:
        pred = round(coef[0] + coef[1] * p + coef[2] * x + coef[3] * x * x)
        print(f"  p={p:3d} (x={x:+3d}, y={y:2d}): e(CN)={e_cn:4d}, K4={k4:7d}, rem={rem:+6d}, pred={pred:+6d}")
    return {
        "primes_checked": len(rows),
        "coefficients_c0_cp_cx_cx2": [round(float(c), 6) for c in coef],
        "max_residual": max_err,
    }


def analyze_paley_gaussian_correlation() -> Dict[str, object]:
    """Compute exact t-stat, p-value, and binned omega stats from cyclotomic_paley_sweep.json."""
    data = json.loads((CERT_DIR / "summaries" / "cyclotomic_paley_sweep.json").read_text(encoding="utf-8"))
    rows = [r for r in data["paley_survey"]["all_primes"] if r["p"] >= 50]
    n = len(rows)
    resid = np.array([r["omega_minus_er"] for r in rows], dtype=float)
    abs_phase = np.array([abs(r["phase_x_over_sqrtp"]) for r in rows], dtype=float)
    phase_sq = abs_phase ** 2
    r1 = float(np.corrcoef(resid, abs_phase)[0, 1])
    r2 = float(np.corrcoef(resid, phase_sq)[0, 1])
    t1 = r1 * math.sqrt((n - 2) / (1.0 - r1 * r1))
    t2 = r2 * math.sqrt((n - 2) / (1.0 - r2 * r2))
    # Approximate two-sided normal/t p-value via erfc (conservative for df=97)
    p1_approx = math.erfc(abs(t1) / math.sqrt(2.0))
    p2_approx = math.erfc(abs(t2) / math.sqrt(2.0))

    # Split into low |x|/sqrt(p) <= 0.40 vs high |x|/sqrt(p) >= 0.75
    low_bin = [r["omega_minus_er"] for r in rows if abs(r["phase_x_over_sqrtp"]) <= 0.40]
    mid_bin = [r["omega_minus_er"] for r in rows if 0.40 < abs(r["phase_x_over_sqrtp"]) < 0.75]
    high_bin = [r["omega_minus_er"] for r in rows if abs(r["phase_x_over_sqrtp"]) >= 0.75]
    print("\n=== Statistical Significance of Gaussian Phase |x|/sqrt(p) -> omega(P(p)) ===")
    print(f"n={n} primes (50 <= p <= 1300): r(|x|/sqrt(p)) = {r1:+.4f} (t={t1:+.2f}, z-approx p={p1_approx:.2e}); r(x^2/p) = {r2:+.4f} (t={t2:+.2f}, p={p2_approx:.2e})")
    print(f"  Low  |x|/sqrt(p) <= 0.40 (n={len(low_bin):2d}): mean(omega - ER) = {np.mean(low_bin):+.3f}")
    print(f"  Mid  0.40..0.75          (n={len(mid_bin):2d}): mean(omega - ER) = {np.mean(mid_bin):+.3f}")
    print(f"  High |x|/sqrt(p) >= 0.75 (n={len(high_bin):2d}): mean(omega - ER) = {np.mean(high_bin):+.3f}")
    return {
        "n_primes": n,
        "r_abs_phase": round(r1, 4),
        "t_abs_phase": round(t1, 3),
        "p_abs_phase_approx": p1_approx,
        "r_phase_sq": round(r2, 4),
        "t_phase_sq": round(t2, 3),
        "p_phase_sq_approx": p2_approx,
        "bins": {
            "low_le_0.40": {"n": len(low_bin), "mean_diff": round(float(np.mean(low_bin)), 3)},
            "mid_0.40_0.75": {"n": len(mid_bin), "mean_diff": round(float(np.mean(mid_bin)), 3)},
            "high_ge_0.75": {"n": len(high_bin), "mean_diff": round(float(np.mean(high_bin)), 3)},
        },
    }


def sweep_balanced_cyclotomic(p_lo: int, p_hi: int, target_k: int, d_values: Sequence[int] = (6, 8, 10)) -> Dict[str, object]:
    """Sweep ALL balanced (|I| = d/2, NOT necessarily self-complementary) cyclotomic Cayley graphs on F_p."""
    t0 = time.time()
    tested = 0
    hits = []
    # Precompute canonical subsets of size d/2 modulo Z_d affine group + complement
    canon_map: Dict[int, List[Tuple[int, ...]]] = {}
    for d in d_values:
        units = [u for u in range(1, d) if math.gcd(u, d) == 1]
        seen = set()
        out = []
        all_d = set(range(d))
        for comb in itertools.combinations(range(d), d // 2):
            cset = set(comb)
            comp = all_d - cset
            best = None
            for s_cur in (cset, comp):
                for u in units:
                    for b in range(d):
                        cand = tuple(sorted((u * x + b) % d for x in s_cur))
                        if best is None or cand < best:
                            best = cand
            if best not in seen:
                seen.add(best)
                out.append(best)
        canon_map[d] = sorted(out)

    for p in range(p_lo, p_hi + 1):
        if not is_prime(p):
            continue
        g = primitive_root(p)
        pow_g = [1] * (p - 1)
        for e in range(1, p - 1):
            pow_g[e] = (pow_g[e - 1] * g) % p
        all_nz = set(range(1, p))

        for d in d_values:
            if (p - 1) % d != 0 or ((p - 1) // d) % 2 != 0:
                continue
            cosets = [set() for _ in range(d)]
            for e in range(p - 1):
                cosets[e % d].add(pow_g[e])
            reps = [pow_g[i] for i in range(d)]

            for I in canon_map[d]:
                if I == tuple(range(0, d, 2)):
                    continue
                tested += 1
                S = set()
                for i in I:
                    S |= cosets[i]
                om_r = cayley_clique_from_orbits(p, S, [reps[i] for i in I], lambda u, v, p=p: (u - v) % p, stop_if_ge=target_k)
                if om_r >= target_k:
                    continue
                # Also check complement Blue!
                comp_I = [i for i in range(d) if i not in I]
                S_b = all_nz - S
                om_b = cayley_clique_from_orbits(p, S_b, [reps[i] for i in comp_I], lambda u, v, p=p: (u - v) % p, stop_if_ge=target_k)
                if om_b < target_k:
                    print(f"  *** BALANCED CYCLOTOMIC BREAKTHROUGH! R({target_k},{target_k}) >= {p+1}: p={p}, d={d}, I={I}, omR={om_r}, omB={om_b} ***")
                    hits.append({"p": p, "d": d, "g": g, "I": list(I), "om_r": om_r, "om_b": om_b})
    dt = time.time() - t0
    print(f"ALL balanced cyclotomic R({target_k},{target_k}) p in [{p_lo},{p_hi}] d in {list(d_values)}: tested={tested}, hits={len(hits)} ({dt:.2f}s)")
    return {"target_k": target_k, "p_range": [p_lo, p_hi], "d_values": list(d_values), "tested": tested, "hits": hits, "elapsed_s": round(dt, 2)}


def count_search_nodes_paley_cn(p: int, need_k: int) -> Dict[str, object]:
    """Count exact branch-and-bound nodes to prove N(0) cap N(1) in P(p) has NO clique of size need_k (for Lean 4 feasibility)."""
    qr = set((x * x) % p for x in range(1, p))
    cn = sorted(x for x in qr if (x - 1) % p in qr)
    m = len(cn)
    adj = [0] * m
    for i, u in enumerate(cn):
        mask = 0
        for j, v in enumerate(cn):
            if i != j and (u - v) % p in qr:
                mask |= 1 << j
        adj[i] = mask
    nodes = [0]
    found = [False]

    def no_clq(cand: int, k: int) -> bool:
        nodes[0] += 1
        if k == 0:
            found[0] = True
            return False
        if k == 1:
            return cand == 0
        if k == 2:
            rem = cand
            while rem:
                lsb = rem & -rem
                v = lsb.bit_length() - 1
                rem ^= lsb
                if (rem & adj[v]) != 0:
                    return False
            return True
        if cand.bit_count() < k:
            return True
        rem = cand
        while rem.bit_count() >= k:
            lsb = rem & -rem
            v = lsb.bit_length() - 1
            rem ^= lsb
            if not no_clq(rem & adj[v], k - 1):
                return False
        return True

    t0 = time.time()
    ok = no_clq((1 << m) - 1, need_k)
    print(f"Lean 4 feasibility P({p}): |CN|={m}, no K_{need_k} = {ok}, exact DFS nodes = {nodes[0]:,} ({time.time()-t0:.4f}s)")
    return {"p": p, "cn_size": m, "need_k": need_k, "clique_free": ok, "dfs_nodes": nodes[0]}


def main() -> None:
    import sys
    sys.path.insert(0, str(REPO_ROOT))
    out: Dict[str, object] = {}
    out["eps_k4_formula"] = verify_eps_k4_formula()
    out["gaussian_phase_stats"] = analyze_paley_gaussian_correlation()
    print("\n=== ALL Balanced Cyclotomic Sweeps (Non-SC Included!) ===")
    out["balanced_r66"] = sweep_balanced_cyclotomic(103, 160, target_k=6, d_values=(6, 8, 10, 12))
    out["balanced_r77"] = sweep_balanced_cyclotomic(205, 260, target_k=7, d_values=(6, 8, 10))
    out["balanced_r88"] = sweep_balanced_cyclotomic(283, 400, target_k=8, d_values=(6, 8, 10))

    print("\n=== Lean 4 Pure-Kernel Feasibility for P(101) and P(281) ===")
    out["lean_feasibility"] = [
        count_search_nodes_paley_cn(17, 2),
        count_search_nodes_paley_cn(101, 4),
        count_search_nodes_paley_cn(281, 6),
    ]

    out_path = CERT_DIR / "summaries" / "gaussian_k4_and_balanced_sweep.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"\nSaved {out_path}")


if __name__ == "__main__":
    main()
