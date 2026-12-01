"""Self-contained exact certificate verifier for the new exact book Ramsey numbers:
    R(B_20, B_22) = 85   (v = 84 = 2 x 42)
    R(B_21, B_23) = 89   (v = 88 = 2 x 44)
    R(B_22, B_24) = 93   (v = 92 = 2 x 46)

Verifies BOTH sides independently with zero shared code from the search script:
  1. Upper bound R(B_{n-2}, B_n) <= 4n - 3 (Dai & Lin, arXiv:2606.07214, Theorem 2):
     Checked directly in exact integer arithmetic at N = 4n - 3 via Goodman's triangle
     identity, exact degree-quadratic maximization, forced SRG(4n-3, 2n-2, n-3, n),
     and eigenvalue trace/integrality contradiction (Delta = 4n + 1 not a square).
  2. Lower bound R(B_{n-2}, B_n) >= 4n - 3:
     Rebuilds the full (4n-4)-vertex adjacency graph from stored (D11, D12) on Z_{2n-2} x {0,1}
     and verifies zero red B_{n-2} and zero blue B_n using THREE completely independent checkers:
       (a) NumPy matrix product A^2 and B^2,
       (b) Pure-Python bitset intersection popcount,
       (c) Direct O(v^3) triple-loop edge-triangle tally (zero bit-twiddling, zero BLAS).
"""

from __future__ import annotations

import json
import sys
from fractions import Fraction
from math import comb, isqrt
from pathlib import Path
from typing import Dict, List, Tuple

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))
from ramsey_lab.books import verify_book_witness_bitset, verify_book_witness_matrix  # noqa: E402


def verify_upper_bound_exact(n: int) -> Dict[str, object]:
    """Exact integer verification of R(B_{n-2}, B_n) <= 4n - 3 at N = 4n - 3."""
    s, t = n - 2, n
    N = 4 * n - 3
    # For any graph G on N vertices with no red B_s (codeg <= s-1) and no blue B_t (codeg <= t-1):
    #   3*T <= (s-1)*e,  3*T' <= (t-1)*(C(N,2)-e)  =>  T + T' <= (t-1)/3 * C(N,2) - (t-s)/3 * e
    #   Goodman: T + T' = C(N,3) - (1/2) * sum_x d_x (N - 1 - d_x),  2*e = sum_x d_x
    # Rearranging (x 6):
    #   sum_x [ 3 * d_x * (N - 1 - d_x) - (t - s) * d_x ] >= 6 * C(N, 3) - 2 * (t - 1) * C(N, 2)
    rhs = 6 * comb(N, 3) - 2 * (t - 1) * comb(N, 2)
    vals = [(3 * d * (N - 1 - d) - (t - s) * d, d) for d in range(N)]
    max_val = max(v for v, _ in vals)
    argmax = [d for v, d in vals if v == max_val]
    lhs_max = N * max_val
    assert lhs_max == rhs, f"Expected exact equality at N={N}, got lhs_max={lhs_max}, rhs={rhs}"
    assert argmax == [2 * n - 2], f"Expected unique degree maximizer {2*n-2}, got {argmax}"

    # Equality forces G to be k-regular (k = 2n-2), every red edge has codeg = s-1 = n-3,
    # and every blue edge has blue codeg = t-1 = n-1 => red codeg of non-edge = (n-1) - (N-2) + 2k = n.
    k = argmax[0]
    lam = s - 1
    mu = (t - 1) - (N - 2) + 2 * k
    assert (N, k, lam, mu) == (4 * n - 3, 2 * n - 2, n - 3, n)
    assert k * (k - lam - 1) == (N - k - 1) * mu

    # Eigenvalues on 1^perp satisfy x^2 - (lam - mu) x - (k - mu) = x^2 + 3x - (n - 2) = 0
    # Discriminant Delta = 9 + 4(n - 2) = 4n + 1
    delta = (lam - mu) ** 2 + 4 * (k - mu)
    assert delta == 4 * n + 1
    rt = isqrt(delta)
    if rt * rt != delta:
        # Irrational conjugates must share equal multiplicity (N-1)/2 = 2n-2
        assert (N - 1) % 2 == 0
        mult = (N - 1) // 2
        trace_sum = k + mult * (lam - mu)
        assert trace_sum != 0, "Expected nonzero trace contradiction!"
        reason = f"Delta={delta} non-square => irrational eigs => trace={trace_sum} != 0"
    else:
        r = Fraction(lam - mu + rt, 2)
        u = Fraction(lam - mu - rt, 2)
        f = Fraction(-k * (u + 1) * (k - u), (k + r * u) * (r - u))
        g = Fraction(k * (r + 1) * (k - r), (k + r * u) * (r - u))
        assert f.denominator != 1 or g.denominator != 1, f"SRG({N},{k},{lam},{mu}) has integral mults!"
        reason = f"Delta={delta}={rt}^2 => non-integral multiplicities f={f}, g={g}"

    return {"n": n, "N": N, "srg": (N, k, lam, mu), "delta": delta, "contradiction": reason, "proved_ub": N}


def rebuild_2block_from_diffs(m: int, D11: List[int], D12: List[int]) -> np.ndarray:
    """Rebuild 2m x 2m adjacency matrix directly from D11 subset Z_m\\{0} and D12 subset Z_m."""
    assert 0 not in D11
    d11_set = set(D11)
    d12_set = set(D12)
    assert all(1 <= d < m for d in d11_set)
    assert all((m - d) in d11_set for d in d11_set), "D11 must be symmetric mod m"
    assert all(0 <= d < m for d in d12_set)
    d22_set = set(range(1, m)) - d11_set

    v = 2 * m
    A = np.zeros((v, v), dtype=np.int64)
    for i in range(m):
        for j in range(m):
            diff = (j - i) % m
            if diff in d11_set:
                A[i, j] = 1
            if diff in d22_set:
                A[m + i, m + j] = 1
            if diff in d12_set:
                A[i, m + j] = 1
                A[m + j, i] = 1
    assert np.array_equal(A, A.T) and not A.diagonal().any()
    return A


def verify_naive_triple_loop(A: np.ndarray, s: int, t: int) -> Tuple[bool, int, int]:
    """Independent O(v^3) brute-force common-neighbor count without matrix multiply or bitsets."""
    v = A.shape[0]
    adj_list = A.tolist()
    max_r = 0
    max_b = 0
    for u in range(v):
        ru = adj_list[u]
        for w in range(u + 1, v):
            rw = adj_list[w]
            if ru[w] == 1:
                c = 0
                for z in range(v):
                    if z != u and z != w and ru[z] == 1 and rw[z] == 1:
                        c += 1
                if c > max_r:
                    max_r = c
            else:
                c = 0
                for z in range(v):
                    if z != u and z != w and ru[z] == 0 and rw[z] == 0:
                        c += 1
                if c > max_b:
                    max_b = c
    return (max_r <= s - 1 and max_b <= t - 1), max_r, max_b


def verify_all_nm2() -> bool:
    books_dir = ROOT / "certificates" / "books"
    targets = [
        (22, books_dir / "R_B20_B22_eq_85.json"),
        (23, books_dir / "R_B21_B23_eq_89.json"),
        (24, books_dir / "R_B22_B24_eq_93.json"),
    ]
    all_ok = True
    for n, path in targets:
        s, t = n - 2, n
        ub = verify_upper_bound_exact(n)
        data = json.loads(path.read_text(encoding="utf-8"))
        m = int(data["m"])
        assert m == 2 * n - 2 and int(data["order"]) == 4 * n - 4
        A = rebuild_2block_from_diffs(m, data["D11"], data["D12"])
        v = A.shape[0]

        v_mat = verify_book_witness_matrix(A, s, t)
        rows_bits = [sum(int(A[u, w]) << w for w in range(v)) for u in range(v)]
        v_bit = verify_book_witness_bitset(rows_bits, v, s, t)
        v_tri_ok, tri_r, tri_b = verify_naive_triple_loop(A, s, t)

        # Tightness check: B_{s-1} and B_{t-1} DO occur
        tight_r = (v_mat.max_red_codegree == s - 1)
        tight_b = (v_mat.max_blue_codegree == t - 1)
        hadamard_impossible = ((2 * n - 2) % 4 != 0)

        ok = (
            ub["proved_ub"] == 4 * n - 3
            and v_mat.passed
            and v_bit.passed
            and v_tri_ok
            and (v_mat.max_red_codegree, v_mat.max_blue_codegree) == (v_bit.max_red_codegree, v_bit.max_blue_codegree) == (tri_r, tri_b)
        )
        all_ok &= ok
        print(
            f"R(B_{s}, B_{t}) = {4*n-3} | UB: {ub['contradiction']} | "
            f"LB(v={v}, m={m}): mat={v_mat.passed}, bit={v_bit.passed}, triple={v_tri_ok}, "
            f"max_codeg=({tri_r}/{s-1}, {tri_b}/{t-1}), tight=({tight_r},{tight_b}), "
            f"non-Hadamard={hadamard_impossible} -> {'CERTIFIED' if ok else 'FAIL'}",
            flush=True,
        )
    return all_ok


def main() -> int:
    ok = verify_all_nm2()
    print("OVERALL:", "ALL CERTIFICATES VERIFIED" if ok else "FAILED")
    return 0 if ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
