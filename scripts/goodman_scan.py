"""Scan R(B_m, B_n) for orders N where the Goodman/codegree counting argument either
(a) gives an outright contradiction, or (b) forces equality, i.e. a strongly regular graph
srg(N, k, m-1, mu) whose feasibility we then test (integral eigenvalue multiplicities,
Krein conditions, absolute bound, conference-graph rule).

For a 2-coloring of K_N (red graph G with degrees d_x) with no red B_m and no blue B_n:
    3T <= (m-1) e,  3T' <= (n-1) e',  T + T' = C(N,3) - (1/2) sum_x d_x (N-1-d_x)  (Goodman)
which rearranges to  sum_x g(d_x) >= RHS  with
    g(d) = 3 d (N-1-d) + (m-n) d,   RHS = 6 C(N,3) - 2 (n-1) C(N,2).
"""

from __future__ import annotations

import json
from fractions import Fraction
from math import comb, isqrt
from pathlib import Path


def g(d, N, m, n):
    return 3 * d * (N - 1 - d) + (m - n) * d


def _sum_two_squares(v):
    for a in range(isqrt(v) + 1):
        b2 = v - a * a
        if isqrt(b2) ** 2 == b2:
            return True
    return False


def srg_feasible(v, k, lam, mu):
    """Standard necessary conditions. Returns (feasible, reason)."""
    if not (0 < k < v - 1) or lam < 0 or mu < 0 or lam > k - 1 or mu > k:
        return False, "parameter range"
    if k * (k - lam - 1) != (v - k - 1) * mu:
        return False, "k(k-lam-1) != (v-k-1)mu"
    if mu == 0:
        return True, "disjoint cliques (imprimitive)"
    D = (lam - mu) ** 2 + 4 * (k - mu)
    s = isqrt(D)
    if s * s != D:
        if v % 4 == 1 and k == (v - 1) // 2 and lam == (v - 5) // 4 and mu == (v - 1) // 4:
            if _sum_two_squares(v):
                return True, "conference graph parameters"
            return False, "conference parameters but v not a sum of two squares"
        return False, "irrational eigenvalues but not conference parameters"
    r = Fraction(lam - mu + s, 2)
    t = Fraction(lam - mu - s, 2)
    den = (k + r * t) * (r - t)
    if den == 0:
        return False, "degenerate"
    f = Fraction(-k * (t + 1) * (k - t)) / den
    gm = Fraction(k * (r + 1) * (k - r)) / den
    if f.denominator != 1 or gm.denominator != 1 or f <= 0 or gm <= 0:
        return False, f"non-integral multiplicities f={f}, g={gm}"
    f, gm = int(f), int(gm)
    # Krein conditions (r > 0 > t): (r+1)(k+r+2rt) <= (k+r)(t+1)^2 and (t+1)(k+t+2rt) <= (k+t)(r+1)^2
    k1 = (r + 1) * (k + r + 2 * r * t) - (k + r) * (t + 1) ** 2
    k2 = (t + 1) * (k + t + 2 * r * t) - (k + t) * (r + 1) ** 2
    if k1 > 0 or k2 > 0:
        return False, "Krein condition"
    if v > f * (f + 3) // 2 or v > gm * (gm + 3) // 2:
        return False, "absolute bound"
    return True, f"eigenvalues {r},{t} multiplicities {f},{gm}"


def analyse(m, n, N):
    rhs = 6 * comb(N, 3) - 2 * (n - 1) * comb(N, 2)
    vals = [(g(d, N, m, n), d) for d in range(N)]
    best = max(v for v, _ in vals)
    arg = [d for v, d in vals if v == best]
    total = N * best
    if total < rhs:
        return {"status": "CONTRADICTION", "slack": total - rhs}
    if total > rhs:
        return {"status": "slack", "slack": total - rhs, "argmax": arg}
    out = {"status": "EQUALITY", "slack": 0, "argmax": arg}
    if len(arg) == 1:
        k = arg[0]
        lam = m - 1
        mu = (n - 1) - (N - 2) + 2 * k
        ok, why = srg_feasible(N, k, lam, mu)
        out.update({"srg": [N, k, lam, mu], "srg_feasible": ok, "why": why})
    else:
        out.update({"srg": None, "srg_feasible": None, "why": "degree tie"})
    return out


def counting_upper_bound(m, n):
    N = 3
    while analyse(m, n, N)["status"] != "CONTRADICTION":
        N += 1
    return N


def main():
    rows = []
    for m in range(2, 26):
        for n in range(m, 31):
            ub = counting_upper_bound(m, n)
            prev = analyse(m, n, ub - 1)
            rec = {"m": m, "n": n, "counting_UB": ub, "at_UB_minus_1": prev}
            if prev["status"] == "EQUALITY" and prev.get("srg_feasible") is False:
                rec["improved_UB"] = ub - 1
            rows.append(rec)
    out = Path(__file__).resolve().parent.parent / "results" / "books" / "goodman_scan.json"
    out.write_text(json.dumps(rows, indent=1, default=str), encoding="utf-8")
    print("Equality at N = UB-1 forces an INFEASIBLE srg  =>  R <= UB-1:")
    for r in rows:
        if "improved_UB" in r:
            p = r["at_UB_minus_1"]
            print(f"  R(B{r['m']},B{r['n']}) <= {r['improved_UB']}   srg{tuple(p['srg'])}: {p['why']}")
    print("\nEquality at N = UB-1 with a FEASIBLE srg  =>  R = UB iff that srg exists:")
    for r in rows:
        p = r["at_UB_minus_1"]
        if p["status"] == "EQUALITY" and p.get("srg_feasible"):
            print(f"  R(B{r['m']},B{r['n']}) <= {r['counting_UB']}   srg{tuple(p['srg'])}: {p['why']}")


if __name__ == "__main__":
    main()
