"""Find a 45-vertex (B11, B11)-Ramsey coloring via symmetric SAT, in parallel over symmetry shapes."""

from __future__ import annotations

import json
import sys
import time
from concurrent.futures import ProcessPoolExecutor, as_completed, wait, FIRST_COMPLETED
from pathlib import Path

import numpy as np

from ramsey_lab.books import (
    adj_to_graph6,
    solve_book_block_cayley,
    srg_parameters,
    verify_book_witness_bitset,
    verify_book_witness_matrix,
)

OUT = Path(__file__).resolve().parent.parent / "results" / "books"


def run_shape(args):
    s, t, blocks, moduli, degree = args
    res = solve_book_block_cayley(s, t, blocks, tuple(moduli), degree=degree)
    adj = res.adj.tolist() if res.adj is not None else None
    return {
        "s": s, "t": t, "blocks": blocks, "group": list(moduli), "n": res.n, "degree": degree,
        "status": res.status, "elapsed_s": res.elapsed_s, "vars": res.num_vars, "clauses": res.num_clauses, "adj": adj,
    }


def sanity() -> None:
    # Known critical cases: R(B4,B4)=17 (Paley 17), R(B2,B5)=16, R(B8,B8)=33 (Wesley 2-block Z16)
    for s, t, blocks, mod, deg in [(4, 4, 1, (17,), None), (2, 5, 1, (15,), None), (2, 5, 3, (5,), None), (8, 8, 2, (16,), None)]:
        r = run_shape((s, t, blocks, mod, deg))
        msg = f"sanity R(B{s},B{t}) n={r['n']} {blocks}x{mod}: {r['status']} ({r['elapsed_s']:.2f}s)"
        if r["adj"] is not None:
            a = np.array(r["adj"])
            v1 = verify_book_witness_matrix(a, s, t)
            rows = [int("".join(str(int(x)) for x in a[u][::-1]), 2) for u in range(len(a))]
            v2 = verify_book_witness_bitset(rows, len(a), s, t)
            msg += f" | matrix={v1.passed} bitset={v2.passed} maxcodeg=({v1.max_red_codegree},{v1.max_blue_codegree})"
        print(msg, flush=True)
    # Must be UNSAT: n = 17 for R(B4,B4)=17 in 1x17 circulant
    r = run_shape((4, 4, 1, (18,), None))
    print(f"sanity R(B4,B4) n=18 1x18 (must be UNSAT: R(B4,B4)=18 so every 18-vertex coloring has a mono B4): {r['status']}", flush=True)


def main() -> None:
    OUT.mkdir(parents=True, exist_ok=True)
    if "--sanity" in sys.argv:
        sanity()
        return
    shapes = [
        (11, 11, 5, (9,), 22),
        (11, 11, 5, (3, 3), 22),
        (11, 11, 9, (5,), 22),
        (11, 11, 3, (15,), 22),
        (11, 11, 15, (3,), 22),
        (11, 11, 1, (3, 15), 22),
        (11, 11, 1, (45,), 22),
        (11, 11, 5, (9,), None),
        (11, 11, 5, (3, 3), None),
        (11, 11, 9, (5,), None),
    ]
    t0 = time.perf_counter()
    found = None
    log = []
    with ProcessPoolExecutor(max_workers=len(shapes)) as ex:
        futs = {ex.submit(run_shape, sh): sh for sh in shapes}
        for fut in as_completed(futs):
            r = fut.result()
            log.append({k: v for k, v in r.items() if k != "adj"})
            print(f"[{time.perf_counter()-t0:7.1f}s] {r['blocks']}x{r['group']} deg={r['degree']}: {r['status']} "
                  f"({r['elapsed_s']:.1f}s, {r['vars']} vars, {r['clauses']} clauses)", flush=True)
            if r["status"] == "SAT" and found is None:
                found = r
                a = np.array(r["adj"])
                v1 = verify_book_witness_matrix(a, 11, 11)
                print("  matrix verify:", v1, flush=True)
                print("  srg parameters:", srg_parameters(a), flush=True)
                g6 = adj_to_graph6(a)
                (OUT / "B11_B11_n45.json").write_text(json.dumps({
                    "s": 11, "t": 11, "n": 45, "graph6": g6, "symmetry": {"blocks": r["blocks"], "group": r["group"]},
                    "max_red_codegree": v1.max_red_codegree, "max_blue_codegree": v1.max_blue_codegree,
                    "srg": srg_parameters(a), "adjacency": r["adj"],
                }, indent=1), encoding="utf-8")
                print("  graph6:", g6, flush=True)
                break
        for f in futs:
            f.cancel()
    (OUT / "B11_search_log.json").write_text(json.dumps(log, indent=1), encoding="utf-8")
    import os
    os._exit(0)  # do not wait on still-running solver processes


if __name__ == "__main__":
    main()
