#!/usr/bin/env python3
"""Master independent certificate verifier for `ramsey-bounds-repo`.

Verifies EVERY certificate stored under `certificates/`:
  1. 3 new exact book Ramsey certificates (`R(B_20, B_22) = 85`, `R(B_21, B_23) = 89`, `R(B_22, B_24) = 93`):
       - Exact integer upper bound (Goodman equality -> SRG -> irrational eigenvalues -> nonzero trace)
       - 3 completely independent lower-bound checkers (NumPy A^2, bitset popcount, O(v^3) triple-loop)
  2. 1 re-verified exact diagonal book Ramsey certificate (`R(B_11, B_11) = 46`):
       - Exact integer Goodman upper bound (`3542 > 3450`)
       - Mathon `srg(45, 22, 10, 11)` lower-bound witness (matrix + bitset + graph6 round-trip)
  3. 17 classical Ramsey certificates (`certificates/classical/R_*.json`):
       - Dual independent verification (exact recursive bitmask + CaDiCaL SAT clique check)
       - Explicit non-isomorphism check for `R(5, 5) >= 43` (`iso1` vs `iso2`)
  4. 6 nearly classical `R(K_4 - e, K_t)` certificates (`certificates/nearly_classical/J4_*.json`):
       - Dual independent verification (`verify_j4_witness`: bitmask + CaDiCaL SAT)
"""

from __future__ import annotations

import json
import re
import sys
import time
from math import comb
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "src"))
sys.path.insert(0, str(ROOT / "scripts"))

from certify_new_book_ramsey import (  # noqa: E402
    rebuild_2block_from_diffs,
    verify_naive_triple_loop,
    verify_upper_bound_exact,
)
from ramsey_lab.bitgraph import BitGraph  # noqa: E402
from ramsey_lab.books import (  # noqa: E402
    graph6_to_adj,
    srg_parameters,
    verify_book_witness_bitset,
    verify_book_witness_matrix,
)
from ramsey_lab.j_ramsey import verify_j4_witness  # noqa: E402
from ramsey_lab.lower_bounds.projection import invariant_fingerprint  # noqa: E402
from ramsey_lab.verifier import verify_witness  # noqa: E402


def verify_books() -> tuple[int, int]:
    books_dir = ROOT / "certificates" / "books"
    passed = 0
    total = 0

    print("=== [1/3] EXACT BOOK RAMSEY CERTIFICATES (4) ===", flush=True)
    for n, fname in [
        (22, "R_B20_B22_eq_85.json"),
        (23, "R_B21_B23_eq_89.json"),
        (24, "R_B22_B24_eq_93.json"),
    ]:
        total += 1
        s, t = n - 2, n
        path = books_dir / fname
        ub = verify_upper_bound_exact(n)
        data = json.loads(path.read_text(encoding="utf-8"))
        m = int(data["m"])
        A = rebuild_2block_from_diffs(m, data["D11"], data["D12"])
        v = A.shape[0]
        v_mat = verify_book_witness_matrix(A, s, t)
        rows_bits = [sum(int(A[u, w]) << w for w in range(v)) for u in range(v)]
        v_bit = verify_book_witness_bitset(rows_bits, v, s, t)
        v_tri_ok, tri_r, tri_b = verify_naive_triple_loop(A, s, t)
        ok = (
            ub["proved_ub"] == 4 * n - 3
            and v_mat.passed
            and v_bit.passed
            and v_tri_ok
            and (v_mat.max_red_codegree, v_mat.max_blue_codegree) == (s - 1, t - 1)
            and (v_bit.max_red_codegree, v_bit.max_blue_codegree) == (s - 1, t - 1)
            and (tri_r, tri_b) == (s - 1, t - 1)
        )
        if ok:
            passed += 1
        print(
            f"  [{'PASS' if ok else 'FAIL'}] {fname:24s} | R(B_{s}, B_{t}) = {4*n-3} | "
            f"v={v}, m={m} | 3-way LB=({tri_r}/{s-1}, {tri_b}/{t-1}) | UB: {ub['contradiction']}",
            flush=True,
        )

    # B11_B11_n45
    total += 1
    b11_path = books_dir / "B11_B11_n45.json"
    b11 = json.loads(b11_path.read_text(encoding="utf-8"))
    A45 = np.array([[int(c) for c in r] for r in b11["adjacency_rows"]], dtype=np.int64)
    g6_ok = np.array_equal(graph6_to_adj(b11["graph6"]), A45)
    srg_ok = srg_parameters(A45) == (45, 22, 10, 11)
    v1 = verify_book_witness_matrix(A45, 11, 11)
    v2 = verify_book_witness_bitset([int(r[::-1], 2) for r in b11["adjacency_rows"]], 45, 11, 11)
    v3_ok, tri_r, tri_b = verify_naive_triple_loop(A45, 11, 11)
    goodman46 = -(-(2 * comb(46, 3) - 46 * 22 * 23) // 2)
    cap46 = (10 * comb(46, 2)) // 3
    ub46_ok = goodman46 > cap46
    ok45 = g6_ok and srg_ok and v1.passed and v2.passed and v3_ok and ub46_ok
    if ok45:
        passed += 1
    print(
        f"  [{'PASS' if ok45 else 'FAIL'}] {'B11_B11_n45.json':24s} | R(B_11, B_11) = 46 | "
        f"srg(45,22,10,11) | 3-way LB=({tri_r}/10, {tri_b}/10) | UB: Goodman {goodman46} > {cap46}",
        flush=True,
    )
    return passed, total


def verify_classical() -> tuple[int, int]:
    cls_dir = ROOT / "certificates" / "classical"
    files = sorted(cls_dir.glob("R_*.json"))
    passed = 0
    total = 0
    fps_42 = {}

    print(f"\n=== [2/3] CLASSICAL RAMSEY CERTIFICATES ({len(files)}) ===", flush=True)
    for path in files:
        total += 1
        m = re.match(r"R_(\d+)_(\d+)_n(\d+)", path.name)
        assert m is not None, f"Unexpected filename: {path.name}"
        s, t, n_expected = int(m.group(1)), int(m.group(2)), int(m.group(3))
        g, _meta = BitGraph.load_json(path)
        assert g.n == n_expected
        res = verify_witness(g, s, t)
        ok = res.passed and res.bitmask_ok and res.sat_ok
        if ok:
            passed += 1
        if path.name in ("R_5_5_n42_iso1.json", "R_5_5_n42_iso2.json"):
            fps_42[path.name] = invariant_fingerprint(g)
        print(
            f"  [{'PASS' if ok else 'FAIL'}] {path.name:24s} | R({s},{t}) >= {g.n + 1:2d} | "
            f"E_R={g.edge_count_red():3d} | bitmask={res.bitmask_ok} sat={res.sat_ok}",
            flush=True,
        )
    if len(fps_42) == 2:
        distinct = fps_42["R_5_5_n42_iso1.json"] != fps_42["R_5_5_n42_iso2.json"]
        print(f"  [INFO] R(5,5) n=42 iso1 vs iso2 non-isomorphic fingerprint check: {distinct}", flush=True)
        assert distinct, "iso1 and iso2 should be non-isomorphic!"
    return passed, total


def verify_nearly_classical() -> tuple[int, int]:
    nc_dir = ROOT / "certificates" / "nearly_classical"
    files = sorted(nc_dir.glob("J4_K*.json"))
    passed = 0
    total = 0

    print(f"\n=== [3/3] NEARLY CLASSICAL R(K_4 - e, K_t) CERTIFICATES ({len(files)}) ===", flush=True)
    for path in files:
        total += 1
        m = re.match(r"J4_K(\d+)_n(\d+)", path.name)
        assert m is not None, f"Unexpected filename: {path.name}"
        t, n_expected = int(m.group(1)), int(m.group(2))
        g, _meta = BitGraph.load_json(path)
        assert g.n == n_expected
        res = verify_j4_witness(g, t=t)
        ok = res.passed and res.bitmask_ok and res.sat_ok
        if ok:
            passed += 1
        print(
            f"  [{'PASS' if ok else 'FAIL'}] {path.name:24s} | R(K_4-e, K_{t}) >= {g.n + 1:2d} | "
            f"E_R={g.edge_count_red():3d} | bitmask={res.bitmask_ok} sat={res.sat_ok}",
            flush=True,
        )
    return passed, total


def main() -> int:
    t0 = time.perf_counter()
    p1, t1 = verify_books()
    p2, t2 = verify_classical()
    p3, t3 = verify_nearly_classical()
    tot_p, tot_n = p1 + p2 + p3, t1 + t2 + t3
    dt = time.perf_counter() - t0
    print(f"\nSUMMARY: {tot_p}/{tot_n} certificates verified in {dt:.2f}s.", flush=True)
    return 0 if tot_p == tot_n else 1


if __name__ == "__main__":
    raise SystemExit(main())
