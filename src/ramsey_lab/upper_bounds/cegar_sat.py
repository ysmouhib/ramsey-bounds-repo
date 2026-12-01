"""Polycirculant (b-block circulant) incremental CEGAR-SAT prover using Cadical195."""

from __future__ import annotations

import random
import time
from concurrent.futures import ProcessPoolExecutor
from dataclasses import dataclass
from itertools import combinations
from typing import Any, Dict, List, Optional, Sequence

from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Cadical195

from ramsey_lab.bitgraph import BitGraph, find_cliques
from ramsey_lab.verifier import verify_witness


@dataclass
class CegarResult:
    status: str  # 'SAT', 'UNSAT', 'BUDGET_EXCEEDED'
    s: int
    t: int
    b: int
    m: int
    n: int
    iterations: int
    clauses_added: int
    elapsed_s: float
    witness: Optional[BitGraph] = None
    verified: bool = False


def build_polycirculant_map(b: int, m: int, vp: IDPool) -> List[List[int]]:
    """Build n x n symmetric orbit-variable lookup table for b x m polycirculant graphs."""
    n = b * m
    edge_to_var = [[0] * n for _ in range(n)]
    for bi in range(b):
        for d in range(1, m // 2 + 1):
            v = vp.id()
            for x in range(m):
                u, w = bi * m + x, bi * m + (x + d) % m
                edge_to_var[u][w] = edge_to_var[w][u] = v
    for bi in range(b):
        for bj in range(bi + 1, b):
            for d in range(m):
                v = vp.id()
                for x in range(m):
                    u, w = bi * m + x, bj * m + (x + d) % m
                    edge_to_var[u][w] = edge_to_var[w][u] = v
    return edge_to_var


def _is_prime(n: int) -> bool:
    if n < 2:
        return False
    for d in range(2, int(n**0.5) + 1):
        if n % d == 0:
            return False
    return True


def solve_polycirculant_cegar(
    s: int,
    t: int,
    b: int,
    m: int,
    d_min: Optional[int] = None,
    d_max: Optional[int] = None,
    max_iters: int = 5000,
    time_limit_s: float = 15.0,
    batch_size: int = 30,
    seed: int = 42,
    symmetry_break: bool = True,
) -> CegarResult:
    """Solve or certify UNSAT in the b x m polycirculant symmetry subspace."""
    t0 = time.perf_counter()
    n = b * m
    rng = random.Random(seed)
    vp = IDPool()
    edge_to_var = build_polycirculant_map(b, m, vp)

    clauses: List[List[int]] = []
    clauses_added = 0

    # WLOG symmetry breaking
    if symmetry_break:
        if b >= 2:
            # Cross-block shift anchoring: if block bj has any Red edge to vertex 0, shift puts one at (0, bj*m)
            for bj in range(1, b):
                v0 = edge_to_var[0][bj * m]
                for d in range(1, m):
                    clauses.append([-edge_to_var[0][bj * m + d], v0])
        elif b == 1 and _is_prime(m) and d_min is not None and d_min >= 1:
            # Prime-order cyclic scaling automorphism maps any unit difference d to 1
            clauses.append([edge_to_var[0][1]])

    # Pre-encode Red K_s orbit clauses upfront when s <= 4 (anchor first vertex of each block)
    if s <= 4:
        cls_set = set()
        for bi in range(b):
            anchor = bi * m
            for rest in combinations(range(anchor + 1, n), s - 1):
                vs = (anchor,) + rest
                lits = tuple(
                    sorted(set(-edge_to_var[vs[i]][vs[j]] for i in range(s) for j in range(i + 1, s)))
                )
                cls_set.add(lits)
        clauses.extend(list(c) for c in cls_set)
        clauses_added += len(cls_set)

    # Exact degree bounds using proxy auxiliary variables so CardEnc never receives duplicate literals
    if d_min is not None or d_max is not None:
        for bi in range(b):
            u = bi * m
            clean_lits: List[int] = []
            for w in range(n):
                if w == u:
                    continue
                lit = edge_to_var[u][w]
                aux = vp.id()
                clauses.append([-aux, lit])
                clauses.append([aux, -lit])
                clean_lits.append(aux)
            if d_min is not None and d_min > 0:
                clauses.extend(
                    CardEnc.atleast(lits=clean_lits, bound=d_min, vpool=vp, encoding=EncType.totalizer).clauses
                )
            if d_max is not None and d_max < n - 1:
                clauses.extend(
                    CardEnc.atmost(lits=clean_lits, bound=d_max, vpool=vp, encoding=EncType.totalizer).clauses
                )

    if not clauses:
        clauses.append([1, -1])

    all_verts = list(range(n))
    with Cadical195(bootstrap_with=clauses) as solver:
        for it in range(1, max_iters + 1):
            if time.perf_counter() - t0 > time_limit_s:
                return CegarResult(
                    status="BUDGET_EXCEEDED",
                    s=s,
                    t=t,
                    b=b,
                    m=m,
                    n=n,
                    iterations=it - 1,
                    clauses_added=clauses_added,
                    elapsed_s=time.perf_counter() - t0,
                )
            if not solver.solve():
                return CegarResult(
                    status="UNSAT",
                    s=s,
                    t=t,
                    b=b,
                    m=m,
                    n=n,
                    iterations=it,
                    clauses_added=clauses_added,
                    elapsed_s=time.perf_counter() - t0,
                )

            model = set(lit for lit in solver.get_model() if lit > 0)
            adj_r = [0] * n
            for u in range(n):
                for w in range(u + 1, n):
                    if edge_to_var[u][w] in model:
                        adj_r[u] |= 1 << w
                        adj_r[w] |= 1 << u
            graph = BitGraph(n, adj_r)

            # Rotate/shuffle vertex order each iteration for diverse clique blocking clauses
            order = list(all_verts)
            rng.shuffle(order)

            added_this_iter = 0
            if s > 4:
                red_cliques = find_cliques(graph.adj_r, n, s, limit=batch_size, vertex_order=order)
                if red_cliques:
                    seen_cl = set()
                    for cm in red_cliques:
                        vs = [i for i in range(n) if (cm >> i) & 1]
                        cl = tuple(
                            sorted(
                                set(-edge_to_var[vs[i]][vs[j]] for i in range(s) for j in range(i + 1, s))
                            )
                        )
                        if cl not in seen_cl:
                            seen_cl.add(cl)
                            solver.add_clause(list(cl))
                            added_this_iter += 1
                    clauses_added += added_this_iter
                    continue

            blue_cliques = find_cliques(graph.adj_b, n, t, limit=batch_size, vertex_order=order)
            if blue_cliques:
                seen_cl = set()
                for cm in blue_cliques:
                    vs = [i for i in range(n) if (cm >> i) & 1]
                    cl = tuple(
                        sorted(set(edge_to_var[vs[i]][vs[j]] for i in range(t) for j in range(i + 1, t)))
                    )
                    if cl not in seen_cl:
                        seen_cl.add(cl)
                        solver.add_clause(list(cl))
                        added_this_iter += 1
                clauses_added += added_this_iter
                continue

            # Candidate has zero Red K_s and zero Blue K_t: verify independently!
            ver = verify_witness(graph, s, t)
            if ver.passed:
                return CegarResult(
                    status="SAT",
                    s=s,
                    t=t,
                    b=b,
                    m=m,
                    n=n,
                    iterations=it,
                    clauses_added=clauses_added,
                    elapsed_s=time.perf_counter() - t0,
                    witness=graph,
                    verified=True,
                )

    return CegarResult(
        status="BUDGET_EXCEEDED",
        s=s,
        t=t,
        b=b,
        m=m,
        n=n,
        iterations=max_iters,
        clauses_added=clauses_added,
        elapsed_s=time.perf_counter() - t0,
    )


def _cegar_worker(spec: Dict[str, Any]) -> Dict[str, Any]:
    """Top-level picklable worker for parallel CEGAR-SAT classification."""
    res = solve_polycirculant_cegar(
        s=int(spec["s"]),
        t=int(spec["t"]),
        b=int(spec["b"]),
        m=int(spec["m"]),
        d_min=spec.get("d_min"),
        d_max=spec.get("d_max"),
        max_iters=int(spec.get("max_iters", 25000)),
        time_limit_s=float(spec.get("time_limit_s", 20.0)),
        batch_size=int(spec.get("batch_size", 35)),
        seed=int(spec.get("seed", 42)),
        symmetry_break=bool(spec.get("symmetry_break", True)),
    )
    return {
        "status": res.status,
        "s": res.s,
        "t": res.t,
        "b": res.b,
        "m": res.m,
        "n": res.n,
        "iterations": res.iterations,
        "clauses_added": res.clauses_added,
        "elapsed_s": res.elapsed_s,
        "verified": res.verified,
        "witness_dict": res.witness.to_dict() if res.witness is not None else None,
    }


def run_parallel_cegar_suite(
    specs: Sequence[Dict[str, Any]],
    workers: int = 10,
) -> List[CegarResult]:
    """Evaluate a batch of polycirculant CEGAR-SAT specs in parallel."""
    out: List[CegarResult] = []
    with ProcessPoolExecutor(max_workers=workers) as ex:
        for res in ex.map(_cegar_worker, specs):
            w = BitGraph.from_dict(res["witness_dict"]) if res["witness_dict"] is not None else None
            out.append(
                CegarResult(
                    status=res["status"],
                    s=res["s"],
                    t=res["t"],
                    b=res["b"],
                    m=res["m"],
                    n=res["n"],
                    iterations=res["iterations"],
                    clauses_added=res["clauses_added"],
                    elapsed_s=res["elapsed_s"],
                    witness=w,
                    verified=bool(res["verified"]),
                )
            )
    return out

