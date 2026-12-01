import sys
from math import comb
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from goodman_scan import analyse, g  # noqa: E402

CASES = [(4, 7, 22, 23), (4, 8, 27, 28), (5, 7, 25, 26), (7, 11, 37, 38), (5, 8, 28, 28)]
for m, n, lo, hi in CASES:
    print(f"R(B{m},B{n})  DS1 range [{lo},{hi}]")
    for N in range(lo - 1, hi + 1):
        a = analyse(m, n, N)
        rhs = 6 * comb(N, 3) - 2 * (n - 1) * comb(N, 2)
        top = sorted(((g(d, N, m, n), d) for d in range(N)), reverse=True)[:4]
        print(f"   N={N}: {a['status']:13s} slack={a['slack']:6d}  top g(d)={top}  need avg >= {rhs / N:.3f}")
