"""Fast symmetric search for SRG(45,22,10,11) = (B11,B11)-coloring on 45 vertices.

Symmetry assumed: 5 blocks indexed by F_9 = F_3[i] (i^2 = -1), invariant under F_9 translations
and under multiplication by the square i (vertex (k, g) -> (k, i*g)).
"""

from __future__ import annotations

import json
import sys
import time
from pathlib import Path

import numpy as np

from ramsey_lab.books import adj_to_graph6, solve_book_block_cayley, srg_parameters, verify_book_witness_matrix

OUT = Path(__file__).resolve().parent.parent / "results" / "books"
MUL_I = [[0, 2], [1, 0]]  # (a, b) = a + b i  ->  i(a + b i) = -b + a i
MUL_NEG = [[2, 0], [0, 2]]

variants = {
    "i": [MUL_I],
    "neg": [MUL_NEG],
}
name = sys.argv[1] if len(sys.argv) > 1 else "i"
OUT.mkdir(parents=True, exist_ok=True)
t0 = time.perf_counter()
res = solve_book_block_cayley(11, 11, 5, (3, 3), degree=22, multipliers=variants[name])
print(f"5x(3,3) multipliers={name}: {res.status} in {res.elapsed_s:.2f}s ({res.num_vars} vars, {res.num_clauses} clauses)", flush=True)
if res.status == "SAT":
    a = res.adj
    v = verify_book_witness_matrix(a, 11, 11)
    print("verify:", v, flush=True)
    print("srg:", srg_parameters(a), flush=True)
    g6 = adj_to_graph6(a)
    print("graph6:", g6, flush=True)
    (OUT / "B11_B11_n45.json").write_text(json.dumps({
        "s": 11, "t": 11, "n": 45, "graph6": g6,
        "symmetry": {"blocks": 5, "group": "F_9 = F_3[i] translations", "multiplier": name},
        "max_red_codegree": v.max_red_codegree, "max_blue_codegree": v.max_blue_codegree,
        "srg": srg_parameters(a), "adjacency": a.tolist(),
    }, indent=1), encoding="utf-8")
