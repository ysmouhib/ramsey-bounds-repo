"""Zero-shared-state dual independent verifier for (s, t, n) Ramsey witnesses."""

from __future__ import annotations

import time
from dataclasses import dataclass
from itertools import combinations
from typing import List, Optional, Sequence, Union

from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Cadical195

from ramsey_lab.bitgraph import BitGraph


@dataclass
class VerificationResult:
    passed: bool
    n: int
    s: int
    t: int
    red_cliques_found: int
    blue_cliques_found: int
    bitmask_ok: bool
    sat_ok: bool
    sat_red_witness: Optional[List[int]]
    sat_blue_witness: Optional[List[int]]
    elapsed_s: float
    error: Optional[str] = None


def _matrix_from_input(graph_or_matrix: Union[BitGraph, Sequence[Sequence[int]]]) -> List[List[int]]:
    if isinstance(graph_or_matrix, BitGraph):
        return graph_or_matrix.to_matrix()
    return [[int(x) for x in row] for row in graph_or_matrix]


def _standalone_bitmask_check(mat: List[List[int]], s: int, t: int) -> tuple[bool, int, int, Optional[str]]:
    """Independent bit-parallel clique check built straight from adjacency matrix."""
    n = len(mat)
    for i in range(n):
        if len(mat[i]) != n:
            return False, -1, -1, f"Non-square adjacency matrix at row {i}"
        if mat[i][i] != 0:
            return False, -1, -1, f"Non-zero diagonal at ({i}, {i})"
        for j in range(i + 1, n):
            if mat[i][j] not in (0, 1) or mat[i][j] != mat[j][i]:
                return False, -1, -1, f"Asymmetric or invalid entry at ({i}, {j})"

    adj_r = [0] * n
    adj_b = [0] * n
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            if mat[i][j] == 1:
                adj_r[i] |= 1 << j
            else:
                adj_b[i] |= 1 << j

    def count_k(adj: List[int], k: int) -> int:
        if k <= 0:
            return 1
        if k > n:
            return 0
        cnt = 0

        def rec(cand: int, need: int) -> None:
            nonlocal cnt
            if need == 1:
                cnt += cand.bit_count()
                return
            if cand.bit_count() < need:
                return
            while cand:
                lsb = cand & -cand
                v = lsb.bit_length() - 1
                cand ^= lsb
                nxt = cand & adj[v]
                if nxt.bit_count() >= need - 1:
                    rec(nxt, need - 1)
                if cand.bit_count() < need - 1:
                    break

        rec((1 << n) - 1, k)
        return cnt

    red_k = count_k(adj_r, s)
    blue_k = count_k(adj_b, t)
    return (red_k == 0 and blue_k == 0), red_k, blue_k, None


def _sat_clique_oracle(mat: List[List[int]], k: int, target_color: int) -> Optional[List[int]]:
    """Use Cadical195 to decide if fixed graph has a k-clique in `target_color` (1=Red, 0=Blue)."""
    n = len(mat)
    if k <= 0:
        return []
    if k > n:
        return None
    vp = IDPool()
    x = [vp.id(f"v_{i}") for i in range(n)]
    clauses: List[List[int]] = []
    for u, v in combinations(range(n), 2):
        if mat[u][v] != target_color:
            clauses.append([-x[u], -x[v]])
    clauses.extend(CardEnc.atleast(lits=x, bound=k, vpool=vp, encoding=EncType.totalizer).clauses)
    with Cadical195(bootstrap_with=clauses) as solver:
        if not solver.solve():
            return None
        model = set(lit for lit in solver.get_model() if lit > 0)
        return [i for i in range(n) if x[i] in model]


def verify_witness(
    graph_or_matrix: Union[BitGraph, Sequence[Sequence[int]]],
    s: int,
    t: int,
) -> VerificationResult:
    """Independently verify that graph has zero Red K_s and zero Blue K_t via two separate oracles."""
    t0 = time.perf_counter()
    mat = _matrix_from_input(graph_or_matrix)
    n = len(mat)

    bitmask_ok, red_cnt, blue_cnt, err = _standalone_bitmask_check(mat, s, t)
    if err is not None:
        return VerificationResult(
            passed=False,
            n=n,
            s=s,
            t=t,
            red_cliques_found=-1,
            blue_cliques_found=-1,
            bitmask_ok=False,
            sat_ok=False,
            sat_red_witness=None,
            sat_blue_witness=None,
            elapsed_s=time.perf_counter() - t0,
            error=err,
        )

    sat_red = _sat_clique_oracle(mat, s, target_color=1)
    sat_blue = _sat_clique_oracle(mat, t, target_color=0)
    sat_ok = (sat_red is None) and (sat_blue is None)

    if bitmask_ok != sat_ok:
        return VerificationResult(
            passed=False,
            n=n,
            s=s,
            t=t,
            red_cliques_found=red_cnt,
            blue_cliques_found=blue_cnt,
            bitmask_ok=bitmask_ok,
            sat_ok=sat_ok,
            sat_red_witness=sat_red,
            sat_blue_witness=sat_blue,
            elapsed_s=time.perf_counter() - t0,
            error="CRITICAL: Bitmask oracle and SAT oracle disagreed!",
        )

    return VerificationResult(
        passed=bitmask_ok and sat_ok,
        n=n,
        s=s,
        t=t,
        red_cliques_found=red_cnt,
        blue_cliques_found=blue_cnt,
        bitmask_ok=bitmask_ok,
        sat_ok=sat_ok,
        sat_red_witness=sat_red,
        sat_blue_witness=sat_blue,
        elapsed_s=time.perf_counter() - t0,
        error=None,
    )
