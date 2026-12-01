"""Exact-arithmetic certificate for R(B_11, B_11) = 46.

Lower bound: the 45-vertex Mathon graph in results/books/B11_B11_n45.json is re-verified here
from its stored adjacency rows by two independent checkers.

Upper bound (Rousseau-Sheehan 1978 via Goodman 1959), checked in exact integer arithmetic:
in any red/blue coloring of K_N with red degrees d_v, the number of monochromatic triangles is
    T = C(N,3) - (1/2) * sum_v d_v (N-1-d_v)          (exact identity)
      >= C(N,3) - (N/2) * floor((N-1)/2) * ceil((N-1)/2).
If there is no monochromatic B_n, every edge lies in at most n-1 monochromatic triangles of its
own color, so 3T <= (n-1) * C(N,2).  For n = 11, N = 46 these are incompatible.
The exact identity is additionally brute-force tested on random colorings.
"""

from __future__ import annotations

import json
import random
import sys
from math import comb
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))
from ramsey_lab.books import srg_parameters, verify_book_witness_bitset, verify_book_witness_matrix  # noqa: E402


def goodman_min_mono(N: int) -> int:
    lo, hi = (N - 1) // 2, (N - 1) - (N - 1) // 2
    twice = comb(N, 3) * 2 - N * lo * hi
    return -(-twice // 2)  # ceil


def max_mono_without_books(N: int, n: int) -> int:
    return ((n - 1) * comb(N, 2)) // 3


def brute_identity_check(trials: int = 200, seed: int = 7) -> bool:
    rng = random.Random(seed)
    for _ in range(trials):
        N = rng.randint(3, 12)
        a = np.zeros((N, N), dtype=int)
        for u in range(N):
            for v in range(u + 1, N):
                a[u, v] = a[v, u] = rng.randint(0, 1)
        mono = 0
        for x in range(N):
            for y in range(x + 1, N):
                for z in range(y + 1, N):
                    s = a[x, y] + a[x, z] + a[y, z]
                    mono += s in (0, 3)
        d = a.sum(axis=1)
        twice = 2 * comb(N, 3) - int(sum(int(dv) * (N - 1 - int(dv)) for dv in d))
        if twice % 2 or twice // 2 != mono or mono < goodman_min_mono(N):
            return False
    return True


def main() -> int:
    ok = True
    print("Goodman identity brute-force check (200 random colorings):", brute_identity_check())
    ok &= brute_identity_check()

    n = 11
    for N in (45, 46):
        lo = goodman_min_mono(N)
        hi = max_mono_without_books(N, n)
        verdict = "CONTRADICTION -> every coloring of K_%d has a mono B_%d" % (N, n) if lo > hi else "feasible (equality case)" if lo == hi else "feasible"
        print(f"N={N}: Goodman T >= {lo};  no mono B_{n} forces T <= {hi}  =>  {verdict}")
    ok &= goodman_min_mono(46) > max_mono_without_books(46, 11)
    ok &= goodman_min_mono(45) == max_mono_without_books(45, 11)

    data = json.loads((ROOT / "certificates" / "books" / "B11_B11_n45.json").read_text(encoding="utf-8"))
    rows_s = data["adjacency_rows"]
    A = np.array([[int(c) for c in r] for r in rows_s], dtype=np.int64)
    v1 = verify_book_witness_matrix(A, 11, 11)
    v2 = verify_book_witness_bitset([int(r[::-1], 2) for r in rows_s], 45, 11, 11)
    prm = srg_parameters(A)
    print("Lower-bound witness: n=45, srg =", prm, "| matrix:", v1.passed, f"(max codeg R={v1.max_red_codegree}, B={v1.max_blue_codegree})", "| bitset:", v2.passed)
    ok &= v1.passed and v2.passed and prm == (45, 22, 10, 11)
    print("CERTIFICATE:", "R(B_11, B_11) = 46 VERIFIED" if ok else "FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
