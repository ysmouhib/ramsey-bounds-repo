"""Pure-numpy port of Mathon's pseudo-cyclic SRG construction (as implemented in SageMath's
MathonPseudocyclicStronglyRegularGraph, following Seidel–Taylor 1981) for t = 1:
p = 4t+1 = 5, q = 4t-1 = 3, giving a graph on p*q^2 = 45 vertices that should be srg(45,22,10,11).

Every candidate is checked independently (SRG parameters + book-free verification); nothing is
assumed from the construction itself.
"""

from __future__ import annotations

import itertools
import json
import sys
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
from ramsey_lab.books import (  # noqa: E402
    adj_to_graph6,
    graph6_to_adj,
    srg_parameters,
    verify_book_witness_bitset,
    verify_book_witness_matrix,
)

t = 1
p = 4 * t + 1  # 5
q = 4 * t - 1  # 3  (prime, so GF(q) = Z_q)
SQUARES = {(x * x) % q for x in range(q)}  # includes 0, as Sage's is_square() does
g = 2  # primitive element of GF(3)


def build(a_order, G_edges):
    a = list(a_order)  # ordering of GF(3) elements: [x, -x, 0]
    idx = {v: k for k, v in enumerate(a)}
    P = [np.array([[1 if a[j] == (a[i] + b) % q else 0 for j in range(q)] for i in range(q)], dtype=np.int64) for b in a]
    F = sum(P[idx[pow(g, 2 * i, q)]] for i in range(1, 2 * t))
    E = np.array([[0 if ((a[j] - a[0]) % q) in SQUARES else 1 for j in range(q)] for i in range(q)], dtype=np.int64)
    I = np.eye(q, dtype=np.int64)
    J = np.ones((q, q), dtype=np.int64)

    def B(m):
        blocks = [[None] * q for _ in range(q)]
        for i in range(q):
            for j in range(q):
                if m == 0:
                    if i == j:
                        blk = 0 * I
                    elif ((a[j] - a[i]) % q) in SQUARES:
                        blk = I + F
                    else:
                        blk = J - F
                elif m < 2 * t:
                    blk = F @ P[idx[(pow(g, 2 * m, q) * (a[i] + a[j])) % q]]
                else:  # m == 2t
                    blk = E @ P[i]
                blocks[i][j] = blk
        return np.block(blocks)

    row0 = list(range(2 * t + 1)) + list(range(-2 * t, 0))  # [0, 1, 2, -2, -1]
    L = np.array([[row0[(j - i) % p] for j in range(p)] for i in range(p)])
    Jb = np.ones((q * q, q * q), dtype=np.int64)
    Bs = {m: B(m) for m in range(2 * t + 1)}
    big = [[None] * p for _ in range(p)]
    for i in range(p):
        for j in range(p):
            if i == j:
                big[i][j] = Bs[0]
                continue
            lij = int(L[i, j])
            has = frozenset((i, j)) in G_edges
            if lij > 0:
                big[i][j] = Bs[lij] if has else Jb - Bs[lij]
            else:
                big[i][j] = Bs[-lij].T if has else Jb - Bs[-lij].T
    return np.block(big)


def c5_labellings():
    seen = set()
    for perm in itertools.permutations(range(5)):
        edges = frozenset(frozenset((perm[k], perm[(k + 1) % 5])) for k in range(5))
        if edges not in seen:
            seen.add(edges)
            yield edges


def main():
    out_dir = ROOT / "results" / "books"
    out_dir.mkdir(parents=True, exist_ok=True)
    found = None
    tried = 0
    for a_order in ([1, 2, 0], [2, 1, 0]):
        for G_edges in c5_labellings():
            tried += 1
            A = build(a_order, G_edges)
            sym = np.array_equal(A, A.T) and not A.diagonal().any() and np.isin(A, (0, 1)).all()
            if not sym:
                continue
            prm = srg_parameters(A)
            if prm == (45, 22, 10, 11):
                found = (a_order, sorted(tuple(sorted(e)) for e in G_edges), A)
                break
        if found:
            break
    print(f"candidates tried: {tried}")
    if not found:
        print("NO srg(45,22,10,11) produced")
        return 1
    a_order, edges, A = found
    print("a ordering:", a_order, "| C5 edges:", edges)
    print("SRG parameters:", srg_parameters(A))
    v1 = verify_book_witness_matrix(A, 11, 11)
    rows = [sum(int(A[u, v]) << v for v in range(45)) for u in range(45)]
    v2 = verify_book_witness_bitset(rows, 45, 11, 11)
    print("matrix verifier:", v1)
    print("bitset verifier:", v2)
    # Must contain B10 in some color (sanity: it's tight), and must NOT contain B11 in either color
    v3 = verify_book_witness_matrix(A, 10, 10)
    print("sanity (B10,B10)-free? (expected False):", v3.passed)
    g6 = adj_to_graph6(A)
    assert np.array_equal(graph6_to_adj(g6), A)
    eig = np.linalg.eigvalsh(A.astype(float))
    print("graph6:", g6)
    print("distinct eigenvalues (rounded):", sorted(set(np.round(eig, 6).tolist())))
    (out_dir / "B11_B11_n45.json").write_text(
        json.dumps(
            {
                "claim": "2-coloring of K_45 with no monochromatic B_11 (red = edges, blue = non-edges)",
                "s": 11, "t": 11, "n": 45, "graph6": g6,
                "construction": "Mathon (1978) pseudo-cyclic SRG, t=1 (p=5, q=3), numpy port of SageMath MathonPseudocyclicStronglyRegularGraph",
                "construction_params": {"a_order": a_order, "C5_edges": edges, "L_first_row": [0, 1, 2, -2, -1]},
                "srg_parameters": list(srg_parameters(A)),
                "max_red_codegree": v1.max_red_codegree, "max_blue_codegree": v1.max_blue_codegree,
                "matrix_verifier_passed": v1.passed, "bitset_verifier_passed": v2.passed,
                "adjacency_rows": ["".join(str(int(x)) for x in A[u]) for u in range(45)],
            },
            indent=1,
        ),
        encoding="utf-8",
    )
    print("saved", out_dir / "B11_B11_n45.json")
    return 0 if (v1.passed and v2.passed and not v3.passed) else 2


if __name__ == "__main__":
    raise SystemExit(main())
