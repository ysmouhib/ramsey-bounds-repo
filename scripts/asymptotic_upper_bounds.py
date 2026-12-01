"""Quantitative growth-rate anatomy and asymptotic/finite-k upper-bound mechanics for diagonal Ramsey numbers R(k,k)."""

from __future__ import annotations

import json
import math
from pathlib import Path
from typing import Dict, List, Tuple

import numpy as np

REPO_ROOT = Path(__file__).resolve().parents[1]
CERT_DIR = REPO_ROOT / "certificates"


# Official DS1 Rev #18 (April 2026) diagonal Ramsey bounds R(k, k) for k = 3..12
DS1_DIAGONAL: Dict[int, Tuple[int, int, str]] = {
    3: (6, 6, "P(5) / exact"),
    4: (18, 18, "P(17) / exact"),
    5: (43, 46, "Exoo 1989 / Angeltveit-McKay 2024"),
    6: (102, 160, "Kalbfleisch 1966 P(101) / Angeltveit-McKay 2023"),
    7: (205, 540, "Mathon 1987 T(P(101)) / DS1 Rev #18"),
    8: (282, 1518, "Burling-Reyner 1972 P(281) / DS1 Rev #18"),
    9: (565, 4956, "Mathon 1987 T(P(281)) / DS1 Rev #18"),
    10: (798, 23556, "Mathon 1987 P(797) / DS1 Rev #18"),
    11: (1597, 86862, "Mathon 1987 T(P(797)) / ES recursion"),
    12: (1638, 326452, "DS1 / ES recursion"),
}


def exact_first_moment_lb(k: int) -> int:
    """Largest N + 1 such that 2 * C(N, k) * 2^{-C(k,2)} < 1 (Erdos 1947 exact finite-N first moment)."""
    ck2 = k * (k - 1) // 2
    # Binary search N where 2 * C(N, k) < 2^ck2
    lo, hi = k, int(2 ** (k / 2 + 4)) + 100
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if 2 * math.comb(mid, k) < (1 << ck2):
            lo = mid
        else:
            hi = mid - 1
    return lo + 1


def exact_alteration_lb(k: int) -> int:
    """Best finite-N Erdos alteration bound: max_N (N - floor(2 * C(N, k) * 2^{-C(k,2)})) + 1."""
    ck2 = k * (k - 1) // 2
    denom = 1 << ck2
    # Peak occurs near E[X] ~ N/k; scan around first-moment N
    n0 = exact_first_moment_lb(k)
    best = n0
    # Log-spaced / fine scan from n0 to 6*n0
    lo, hi = n0, max(n0 + 50, int(n0 * 5))
    # Unimodal function f(N) = N - floor(2*C(N,k)/2^ck2): golden/ternary search
    while hi - lo > 6:
        m1 = lo + (hi - lo) // 3
        m2 = hi - (hi - lo) // 3
        f1 = m1 - (2 * math.comb(m1, k)) // denom
        f2 = m2 - (2 * math.comb(m2, k)) // denom
        if f1 < f2:
            lo = m1
        else:
            hi = m2
    for n in range(lo, hi + 1):
        val = n - (2 * math.comb(n, k)) // denom
        if val + 1 > best:
            best = val + 1
    return best


def exact_lll_lb(k: int) -> int:
    """Exact finite-N symmetric Lovasz Local Lemma lower bound (Spencer 1975):
    e * p * (D + 1) <= 1 where p = 2^{1 - C(k,2)} and D = C(N, k) - C(N-k, k) - k * C(N-k, k-1) - 1
    (number of other k-subsets sharing >= 2 vertices with a fixed k-subset).
    """
    ck2 = k * (k - 1) // 2
    denom = 1 << (ck2 - 1)  # 1 / p
    e_val = math.e

    def ok(n: int) -> bool:
        if n < 2 * k:
            total_k = math.comb(n, k)
            disj = math.comb(n - k, k) if n >= 2 * k else 0
            share1 = k * math.comb(n - k, k - 1) if n - k >= k - 1 else 0
            D = total_k - disj - share1 - 1
        else:
            D = math.comb(n, k) - math.comb(n - k, k) - k * math.comb(n - k, k - 1) - 1
        return e_val * (D + 1) <= denom

    lo, hi = k, int(2 ** (k / 2 + 5)) + 200
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if ok(mid):
            lo = mid
        else:
            hi = mid - 1
    return lo + 1


def erdos_szekeres_ub(k: int) -> int:
    return math.comb(2 * k - 2, k - 1)


def gnnw_exponential_base_analysis() -> Dict[str, object]:
    """Analyze the Gupta-Ndiaye-Norin-Wei (2024) / CGMS (2023) density-boost tradeoff.

    In the Book Algorithm, starting at density p = 1/2:
    - Classical Erdos-Szekeres (no boost, alpha=0) gives log2(R(k,k))/k <= 2.0000 (base 4.0000).
    - If a monochromatic book step at density p forces either:
        (a) a Red-book continuation preserving Red density >= p - alpha (shrinking set by p^t), OR
        (b) a Blue density boost to >= 1 - p + alpha (shrinking Blue clique need faster via the skewed entropy H(p - alpha)),
      we compare the effective base 4 * 2^{-Delta(alpha)} against:
        - CGMS (2023): base <= 4 - 2^{-7} = 3.9921875 (log2 = 1.99718)
        - GNNW (2024): base <= 3.7992 (log2 = 1.92570)
        - Ideal zero-loss density-boost ceiling if negative book-boost eps = 0.0435 (as measured in P(101))
          persisted at all scales: skewed ES base = p^{-1} (1-p)^{-1}? No, at skewed density q = 0.5 + eps,
          the balanced ES recursion gives (q^q (1-q)^{1-q})^{-2}? Specifically if one color has density 0.5+eps
          at every step, R_skew <= 2^{2 H_2(0.5 - eps)}? No: minimizing p^{-x} (1-p)^{-(1-x)} gives base
          1/(q(1-q))? Wait: in an asymmetric tree where each step chooses p = 1/2 + eps for the FAVORED color,
          you only need k steps in one color OR k in the other:
          - If EVERY vertex had density 0.5 + eps in ONE color, you'd get (0.5+eps)^{-k} = (2/(1+2eps))^k!
          - Here we compute exact crossover k* where GNNW 3.7992^k beats Erdos-Szekeres C(2k-2, k-1).
    """
    gnnw_base = 3.7992
    cgms_base = 4.0 - 2.0 ** (-7)
    crossovers = []
    k_star_gnnw = None
    k_star_cgms = None
    for k in range(3, 500):
        es = erdos_szekeres_ub(k)
        gnnw_pure = gnnw_base ** k
        cgms_pure = cgms_base ** k
        if k_star_gnnw is None and gnnw_pure < es:
            k_star_gnnw = k
        if k_star_cgms is None and cgms_pure < es:
            k_star_cgms = k
        if k in (5, 6, 8, 10, 15, 20, 30, 50, 75, 100, 200):
            crossovers.append({
                "k": k,
                "log2_ES_per_k": round(math.log2(es) / k, 5),
                "log2_GNNW_per_k": round(math.log2(gnnw_base), 5),
                "ratio_GNNW_over_ES": round(gnnw_pure / es, 4) if es > 0 else None,
            })

    # Compute exact finite-k effective bases from DS1 Rev #18 bounds
    ds1_table = []
    for k in range(3, 13):
        lb, ub, src = DS1_DIAGONAL[k]
        es = erdos_szekeres_ub(k)
        fm = exact_first_moment_lb(k)
        alt = exact_alteration_lb(k)
        lll = exact_lll_lb(k)
        prev_lb = DS1_DIAGONAL[k - 1][0] if k > 3 else None
        ds1_table.append({
            "k": k,
            "lb": lb,
            "ub": ub,
            "es_ub": es,
            "ub_over_es": round(ub / es, 4),
            "ub_over_lb_gap": round(ub / lb, 3),
            "lb_ratio_step": round(lb / prev_lb, 3) if prev_lb else None,
            "lb_root_k": round(lb ** (1.0 / k), 4),
            "ub_root_k": round(ub ** (1.0 / k), 4),
            "es_root_k": round(es ** (1.0 / k), 4),
            "exact_1st_moment_lb": fm,
            "exact_alteration_lb": alt,
            "exact_lll_lb": lll,
            "paley_gain_over_lll": round(lb / lll, 2),
            "source": src,
        })

    # Measure empirical multi-step Book-Algorithm shrinkage on real extremal graphs P(17), G42, P(101), P(281)!
    # Greedy book recursion: start with V; at each step pick the edge (u,v) of color c maximizing |N_c(u) cap N_c(v)|
    # (reducing remaining clique target by 2 while shrinking V -> N_c(u) cap N_c(v)), vs single-vertex ES step (reducing by 1).
    # Measure effective per-clique-vertex shrinkage factor: |N_c(u) cap N_c(v)|^{1/2} / |V|^{1/2}? No, (|CN| / |V|)^{1/2}!
    # In random G(N, 1/2), 1 vertex shrinks by 1/2; 2 vertices (book) shrink by 1/4 => per-vertex factor = (1/4)^{1/2} = 0.500.
    # If |CN| > N/4 (positive boost) or if Red density in CN drops to 0.5 - eps so Blue degree in CN is (0.5 + eps)|CN|,
    # measure the exact 2-step (Red book + Blue max-degree inside Red book) combined shrinkage factor vs 1/8 = 0.125!
    from scripts.diagonal_anatomy import build_paley_adj, build_paley_taylor_adj, build_random_er, load_cert_adj

    rng = np.random.default_rng(777)
    book_step_tests = []
    test_graphs = [
        ("P(17)", build_paley_adj(17)),
        ("G42_iso1", load_cert_adj(CERT_DIR / "classical" / "R_5_5_n42_iso1.json")),
        ("P(101)", build_paley_adj(101)),
        ("T(P(101))", build_paley_taylor_adj(101)),
        ("P(281)", build_paley_adj(281)),
        ("ER(101)", build_random_er(101, rng)),
        ("ER(281)", build_random_er(281, rng)),
    ]
    for name, A in test_graphs:
        n = A.shape[0]
        A64 = A.astype(np.int64)
        B64 = (1 - A).astype(np.int64)
        np.fill_diagonal(B64, 0)
        # Step 1: pick best Red edge (u, v) maximizing |CN_R(u,v)|
        cn_r = A64 @ A64
        cn_r_masked = np.where(A == 1, cn_r, -1)
        flat_idx = int(np.argmax(cn_r_masked))
        u, v = divmod(flat_idx, n)
        cn = np.flatnonzero((A[u] == 1) & (A[v] == 1))
        m1 = len(cn)
        # Step 2: inside CN, check max Blue degree and max Red degree!
        sub_r = A[np.ix_(cn, cn)]
        sub_b = B64[np.ix_(cn, cn)]
        max_b_in_cn = int(sub_b.sum(axis=1).max()) if m1 > 0 else 0
        max_r_in_cn = int(sub_r.sum(axis=1).max()) if m1 > 0 else 0
        mean_b_dens = float(sub_b.sum() / (m1 * (m1 - 1))) if m1 > 1 else 0.0
        # Compare 3-vertex shrinkage (u, v Red + w Blue inside CN) against neutral 1/8 = 0.125
        three_step_frac = max_b_in_cn / n
        book_step_tests.append({
            "name": name,
            "n": n,
            "max_red_book_size": m1,
            "book_frac_vs_0.25": round(m1 / n, 4),
            "blue_density_inside_red_book": round(mean_b_dens, 4),
            "blue_boost_above_0.5": round(mean_b_dens - 0.5, 4),
            "max_blue_deg_in_book": max_b_in_cn,
            "max_red_deg_in_book": max_r_in_cn,
            "three_step_frac_vs_0.125": round(three_step_frac, 4),
            "effective_base_3step": round((1.0 / three_step_frac) ** (1.0 / 3.0), 4) if three_step_frac > 0 else None,
        })

    return {
        "crossover_gnnw_beats_pure_ES_k": k_star_gnnw,
        "crossover_cgms_beats_pure_ES_k": k_star_cgms,
        "asymptotic_crossovers": crossovers,
        "ds1_growth_table": ds1_table,
        "book_step_empirical": book_step_tests,
    }


def main() -> None:
    import sys
    sys.path.insert(0, str(REPO_ROOT))
    res = gnnw_exponential_base_analysis()
    print("=== Diagonal Ramsey Growth-Rate Anatomy (k = 3..12) ===")
    print(f"{'k':>2s} | {'LB':>5s} {'UB':>6s} {'ES_UB':>7s} | {'UB/LB':>6s} {'LB_step':>7s} | {'LB^(1/k)':>8s} {'UB^(1/k)':>8s} | {'1stMom':>6s} {'Alt':>5s} {'LLL':>5s} | {'LB/LLL':>6s}")
    for r in res["ds1_growth_table"]:
        step_s = f"{r['lb_ratio_step']:.2f}x" if r["lb_ratio_step"] else "   -  "
        print(
            f"{r['k']:2d} | {r['lb']:5d} {r['ub']:6d} {r['es_ub']:7d} | {r['ub_over_lb_gap']:6.2f} {step_s:>7s} | "
            f"{r['lb_root_k']:8.4f} {r['ub_root_k']:8.4f} | {r['exact_1st_moment_lb']:6d} {r['exact_alteration_lb']:5d} {r['exact_lll_lb']:5d} | {r['paley_gain_over_lll']:5.2f}x"
        )
    print(f"\nPure GNNW (3.7992^k) beats pure ES C(2k-2,k-1) starting at k* = {res['crossover_gnnw_beats_pure_ES_k']} (CGMS at k* = {res['crossover_cgms_beats_pure_ES_k']})")

    print("\n=== Empirical Book-Algorithm Blue Density Boost Inside Red Books ===")
    for b in res["book_step_empirical"]:
        print(
            f"{b['name']:10s} N={b['n']:3d} | max_book={b['max_red_book_size']:2d} ({b['book_frac_vs_0.25']:.4f}) | "
            f"Blue_dens_in_book={b['blue_density_inside_red_book']:.4f} (boost={b['blue_boost_above_0.5']:+.4f}) | "
            f"3-step_frac={b['three_step_frac_vs_0.125']:.4f} (neutral 0.125, eff_step_factor={b['effective_base_3step']})"
        )

    out_path = CERT_DIR / "summaries" / "asymptotic_upper_bounds.json"
    out_path.write_text(json.dumps(res, indent=2), encoding="utf-8")
    print(f"\nSaved {out_path}")


if __name__ == "__main__":
    main()
