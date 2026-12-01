"""Overshoot hitting-set vertex projection and spectral isomorphism invariants."""

from __future__ import annotations

from itertools import combinations
from typing import Any, Dict, List, Sequence, Tuple

import numpy as np

from ramsey_lab.bitgraph import BitGraph, count_all_cliques, find_cliques
from ramsey_lab.verifier import verify_witness


def _induced_subgraph(graph: BitGraph, drop_vertices: Sequence[int]) -> BitGraph:
    """Return induced BitGraph on V \\ drop_vertices."""
    drop_set = set(drop_vertices)
    keep = [v for v in range(graph.n) if v not in drop_set]
    m = len(keep)
    mat = [[0] * m for _ in range(m)]
    for i, u in enumerate(keep):
        for j in range(i + 1, m):
            v = keep[j]
            if graph.has_red_edge(u, v):
                mat[i][j] = 1
                mat[j][i] = 1
    return BitGraph.from_matrix(mat)


def project_witness_by_deletion(
    graph: BitGraph,
    s: int,
    t: int,
    max_drop: int = 2,
) -> List[Tuple[Tuple[int, ...], BitGraph]]:
    """Find all vertex subsets of size 1..max_drop hitting all Red K_s & Blue K_t cliques, and verify."""
    rc = find_cliques(graph.adj_r, graph.n, s)
    bc = find_cliques(graph.adj_b, graph.n, t)
    all_cliques = rc + bc

    results: List[Tuple[Tuple[int, ...], BitGraph]] = []
    if not all_cliques:
        return results

    # Restrict candidate deletion vertices to those participating in at least 1 clique
    active_union = 0
    for cm in all_cliques:
        active_union |= cm
    cand_verts = [v for v in range(graph.n) if (active_union >> v) & 1]

    for k in range(1, min(max_drop, len(cand_verts)) + 1):
        for drop_tup in combinations(cand_verts, k):
            drop_mask = 0
            for v in drop_tup:
                drop_mask |= 1 << v
            if all(cm & drop_mask for cm in all_cliques):
                sub = _induced_subgraph(graph, drop_tup)
                ver = verify_witness(sub, s, t)
                if ver.passed:
                    results.append((drop_tup, sub))
        # If 1-vertex drops already succeeded, return minimal-drop projections first
        if results and k == 1:
            break

    return results


def best_reduced_subgraph(graph: BitGraph, s: int, t: int) -> BitGraph:
    """Delete the single vertex appearing in the most violated Red K_s + Blue K_t cliques."""
    rc = find_cliques(graph.adj_r, graph.n, s, limit=500)
    bc = find_cliques(graph.adj_b, graph.n, t, limit=500)
    all_cliques = rc + bc
    if not all_cliques:
        return _induced_subgraph(graph, [graph.n - 1])

    counts = [0] * graph.n
    for cm in all_cliques:
        mm = cm
        while mm:
            lsb = mm & -mm
            counts[lsb.bit_length() - 1] += 1
            mm ^= lsb
    best_v = max(range(graph.n), key=lambda v: counts[v])
    return _induced_subgraph(graph, [best_v])


def invariant_fingerprint(graph: BitGraph) -> Tuple[Any, ...]:
    """Compute isomorphism-invariant signature (degree sequence, neighbor degrees, K_3 counts, spectrum)."""
    n = graph.n
    degs = graph.degrees_red()
    deg_seq = tuple(sorted(degs))
    nbr_sigs = tuple(
        sorted(
            (degs[v], tuple(sorted(degs[u] for u in range(n) if graph.has_red_edge(v, u))))
            for v in range(n)
        )
    )
    t_r = count_all_cliques(graph.adj_r, n, 3)
    t_b = count_all_cliques(graph.adj_b, n, 3)
    mat = np.array(graph.to_matrix(), dtype=np.float64)
    eigvals = tuple(round(float(x), 6) for x in np.linalg.eigvalsh(mat))
    return (n, deg_seq, nbr_sigs, t_r, t_b, eigvals)
