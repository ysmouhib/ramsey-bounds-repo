"""Generalized nearly-classical Ramsey engine for R(K_4 - e, K_t) = R(J_4, K_t)."""

from __future__ import annotations

import random
import time
from dataclasses import dataclass
from itertools import combinations
from typing import Dict, List, Optional, Sequence, Set, Tuple

from pysat.card import CardEnc, EncType
from pysat.formula import IDPool
from pysat.solvers import Cadical195

from ramsey_lab.bitgraph import BitGraph, count_all_cliques, find_cliques
from ramsey_lab.lower_bounds.local_search import SearchResult
from ramsey_lab.upper_bounds.cegar_sat import CegarResult, build_polycirculant_map
from ramsey_lab.verifier import VerificationResult

# Exact values and known bounds for R(J_4, K_t) from DS1 Section 3 (Wesley 2026)
J4_BOUNDS: Dict[int, Tuple[int, int]] = {
    3: (7, 7),
    4: (11, 11),
    5: (16, 16),
    6: (21, 21),
    7: (28, 28),
    8: (36, 42),
    9: (43, 56),
}


def find_red_j4_subsets(
    graph: BitGraph, limit: Optional[int] = None, vertex_order: Optional[Sequence[int]] = None
) -> List[int]:
    """Return bitmasks of 4-vertex subsets having >= 5 Red edges (containing Red K_4 - e)."""
    n = graph.n
    seen: Set[int] = set()
    out: List[int] = []
    order = list(vertex_order) if vertex_order is not None else list(range(n))
    for u in order:
        ru = graph.adj_r[u]
        for v in order:
            if v <= u or not ((ru >> v) & 1):
                continue
            common = ru & graph.adj_r[v]
            if common.bit_count() < 2:
                continue
            ws = [w for w in range(n) if (common >> w) & 1]
            for i in range(len(ws)):
                w1 = ws[i]
                for j in range(i + 1, len(ws)):
                    w2 = ws[j]
                    mask = (1 << u) | (1 << v) | (1 << w1) | (1 << w2)
                    if mask not in seen:
                        seen.add(mask)
                        out.append(mask)
                        if limit is not None and len(out) >= limit:
                            return out
    return out


def count_red_j4(graph: BitGraph) -> int:
    """Count exact number of 4-vertex subsets containing a Red K_4 - e."""
    return len(find_red_j4_subsets(graph))


def _j4_subsets_containing_edge(graph: BitGraph, u: int, v: int) -> int:
    """Count how many 4-subsets {u, v, w1, w2} are Red J_4-containing under current coloring."""
    n = graph.n
    cand_mask = (graph.adj_r[u] | graph.adj_r[v]) & ~((1 << u) | (1 << v))
    cand_ws = [w for w in range(n) if (cand_mask >> w) & 1]
    cnt = 0
    uv_red = 1 if graph.has_red_edge(u, v) else 0
    for i in range(len(cand_ws)):
        w1 = cand_ws[i]
        r_u1 = 1 if graph.has_red_edge(u, w1) else 0
        r_v1 = 1 if graph.has_red_edge(v, w1) else 0
        if r_u1 + r_v1 == 0:
            continue
        for j in range(i + 1, len(cand_ws)):
            w2 = cand_ws[j]
            edges = (
                uv_red
                + r_u1
                + r_v1
                + (1 if graph.has_red_edge(u, w2) else 0)
                + (1 if graph.has_red_edge(v, w2) else 0)
                + (1 if graph.has_red_edge(w1, w2) else 0)
            )
            if edges >= 5:
                cnt += 1
    return cnt


def delta_j4_flip(graph: BitGraph, u: int, v: int, t: int) -> Tuple[int, int]:
    """Return exact (delta_red_J4, delta_blue_Kt) on flipping edge (u, v)."""
    from ramsey_lab.bitgraph import count_cliques_in_mask

    before_j4 = _j4_subsets_containing_edge(graph, u, v)
    graph.flip(u, v)
    after_j4 = _j4_subsets_containing_edge(graph, u, v)
    graph.flip(u, v)

    c_b = count_cliques_in_mask(graph.adj_b, graph.adj_b[u] & graph.adj_b[v], t - 2)
    db = c_b if graph.has_red_edge(u, v) else -c_b
    return (after_j4 - before_j4, db)


def verify_j4_witness(graph: BitGraph, t: int) -> VerificationResult:
    """Zero-shared-state dual verifier for R(K_4 - e, K_t): bit-parallel + Cadical195 SAT oracle."""
    t0 = time.perf_counter()
    n = graph.n
    mat = graph.to_matrix()

    # Check 1: standalone matrix rebuild + bit-parallel J_4 and K_t counts
    j4_cnt = 0
    for u, v, w1, w2 in combinations(range(n), 4):
        ec = mat[u][v] + mat[u][w1] + mat[u][w2] + mat[v][w1] + mat[v][w2] + mat[w1][w2]
        if ec >= 5:
            j4_cnt += 1
    blue_cnt = count_all_cliques(graph.adj_b, n, t)
    bitmask_ok = (j4_cnt == 0) and (blue_cnt == 0)

    # Check 2: Independent Cadical195 SAT oracles for Red J_4 and Blue K_t
    vp = IDPool()
    x = [vp.id(f"x_{i}") for i in range(n)]
    cls_j4: List[List[int]] = []
    cls_j4.extend(CardEnc.equals(lits=x, bound=4, vpool=vp, encoding=EncType.totalizer).clauses)
    edge_vars: List[int] = []
    for u, v in combinations(range(n), 2):
        if mat[u][v] == 1:
            y = vp.id()
            cls_j4.append([-y, x[u]])
            cls_j4.append([-y, x[v]])
            cls_j4.append([y, -x[u], -x[v]])
            edge_vars.append(y)
    if len(edge_vars) < 5:
        sat_red = None
    else:
        cls_j4.extend(CardEnc.atleast(lits=edge_vars, bound=5, vpool=vp, encoding=EncType.totalizer).clauses)
        with Cadical195(bootstrap_with=cls_j4) as s_r:
            if s_r.solve():
                mset = set(lit for lit in s_r.get_model() if lit > 0)
                sat_red = [i for i in range(n) if x[i] in mset]
            else:
                sat_red = None

    vp_b = IDPool()
    xb = [vp_b.id(f"xb_{i}") for i in range(n)]
    cls_b: List[List[int]] = []
    for u, v in combinations(range(n), 2):
        if mat[u][v] != 0:
            cls_b.append([-xb[u], -xb[v]])
    cls_b.extend(CardEnc.atleast(lits=xb, bound=t, vpool=vp_b, encoding=EncType.totalizer).clauses)
    with Cadical195(bootstrap_with=cls_b) as s_b:
        if s_b.solve():
            mset = set(lit for lit in s_b.get_model() if lit > 0)
            sat_blue = [i for i in range(n) if xb[i] in mset]
        else:
            sat_blue = None

    sat_ok = (sat_red is None) and (sat_blue is None)
    err = "CRITICAL: J4 bitmask and SAT oracle disagreed!" if bitmask_ok != sat_ok else None
    return VerificationResult(
        passed=bitmask_ok and sat_ok,
        n=n,
        s=4,
        t=t,
        red_cliques_found=j4_cnt,
        blue_cliques_found=blue_cnt,
        bitmask_ok=bitmask_ok,
        sat_ok=sat_ok,
        sat_red_witness=sat_red,
        sat_blue_witness=sat_blue,
        elapsed_s=time.perf_counter() - t0,
        error=err,
    )


def solve_j4_polycirculant_cegar(
    t: int,
    b: int,
    m: int,
    max_iters: int = 12000,
    time_limit_s: float = 12.0,
    batch_size: int = 30,
    seed: int = 42,
    symmetry_break: bool = True,
) -> CegarResult:
    """Solve or certify UNSAT for R(K_4 - e, K_t) in b x m polycirculant space."""
    t0 = time.perf_counter()
    n = b * m
    rng = random.Random(seed)
    vp = IDPool()
    edge_to_var = build_polycirculant_map(b, m, vp)

    clauses: List[List[int]] = []
    clauses_added = 0
    if symmetry_break and b >= 2:
        for bj in range(1, b):
            v0 = edge_to_var[0][bj * m]
            for d in range(1, m):
                clauses.append([-edge_to_var[0][bj * m + d], v0])
    if n <= 38:
        cls_set: Set[Tuple[int, ...]] = set()
        for bi in range(b):
            anchor = bi * m
            for rest in combinations(range(anchor + 1, n), 3):
                vs = (anchor,) + rest
                six_edges = [(vs[i], vs[j]) for i in range(4) for j in range(i + 1, 4)]
                for five_es in combinations(six_edges, 5):
                    cls_set.add(tuple(sorted(set(-edge_to_var[a][c] for a, c in five_es))))
        clauses.extend(list(c) for c in cls_set)
        clauses_added += len(cls_set)
    if not clauses:
        clauses.append([1, -1])

    all_verts = list(range(n))
    with Cadical195(bootstrap_with=clauses) as solver:
        for it in range(1, max_iters + 1):
            if time.perf_counter() - t0 > time_limit_s:
                return CegarResult("BUDGET_EXCEEDED", 4, t, b, m, n, it - 1, clauses_added, time.perf_counter() - t0)
            if not solver.solve():
                return CegarResult("UNSAT", 4, t, b, m, n, it, clauses_added, time.perf_counter() - t0)

            model = set(lit for lit in solver.get_model() if lit > 0)
            adj_r = [0] * n
            for u in range(n):
                for w in range(u + 1, n):
                    if edge_to_var[u][w] in model:
                        adj_r[u] |= 1 << w
                        adj_r[w] |= 1 << u
            g = BitGraph(n, adj_r)

            order = list(all_verts)
            rng.shuffle(order)

            j4_masks = find_red_j4_subsets(g, limit=batch_size, vertex_order=order)
            if j4_masks:
                seen_cl = set()
                for cm in j4_masks:
                    vs = [i for i in range(n) if (cm >> i) & 1]
                    red_es = [(vs[i], vs[j]) for i in range(4) for j in range(i + 1, 4) if g.has_red_edge(vs[i], vs[j])]
                    for five_es in combinations(red_es, 5):
                        cl = tuple(sorted(set(-edge_to_var[a][c] for a, c in five_es)))
                        if cl not in seen_cl:
                            seen_cl.add(cl)
                            solver.add_clause(list(cl))
                            clauses_added += 1
                continue

            blue_cliques = find_cliques(g.adj_b, n, t, limit=batch_size, vertex_order=order)
            if blue_cliques:
                seen_cl = set()
                for cm in blue_cliques:
                    vs = [i for i in range(n) if (cm >> i) & 1]
                    cl = tuple(sorted(set(edge_to_var[vs[i]][vs[j]] for i in range(t) for j in range(i + 1, t))))
                    if cl not in seen_cl:
                        seen_cl.add(cl)
                        solver.add_clause(list(cl))
                        clauses_added += 1
                continue

            ver = verify_j4_witness(g, t)
            if ver.passed:
                return CegarResult("SAT", 4, t, b, m, n, it, clauses_added, time.perf_counter() - t0, g, True)

    return CegarResult("BUDGET_EXCEEDED", 4, t, b, m, n, max_iters, clauses_added, time.perf_counter() - t0)


def j4_tabu_search(
    t: int,
    n: int,
    initial_graph: Optional[BitGraph] = None,
    max_steps: int = 5000,
    time_limit_s: float = 10.0,
    seed: int = 42,
) -> SearchResult:
    """Tabu search for R(K_4 - e, K_t)-free 2-colorings using exact delta_j4_flip."""
    t0 = time.perf_counter()
    rng = random.Random(seed)
    if initial_graph is not None:
        g = initial_graph.copy()
    else:
        g = BitGraph(n)
        pairs = [(u, v) for u in range(n) for v in range(u + 1, n)]
        rng.shuffle(pairs)
        for u, v in pairs:
            if (g.adj_r[u] & g.adj_r[v]).bit_count() == 0 and rng.random() < 0.45:
                g.set_red(u, v)

    cur_r = count_red_j4(g)
    cur_b = count_all_cliques(g.adj_b, n, t)
    best_r, best_b = cur_r, cur_b
    best_g = g.copy()

    if cur_r + cur_b == 0:
        ver = verify_j4_witness(g, t)
        if ver.passed:
            return SearchResult(True, True, 4, t, n, 0, 0, 0, 0, time.perf_counter() - t0, best_g)

    tabu_until: Dict[Tuple[int, int], int] = {}
    stagnant = 0
    steps = 0

    for step in range(1, max_steps + 1):
        if time.perf_counter() - t0 > time_limit_s:
            break
        steps = step
        order = list(range(n))
        rng.shuffle(order)
        j4_list = find_red_j4_subsets(g, limit=30, vertex_order=order) if cur_r > 0 else []
        b_list = find_cliques(g.adj_b, n, t, limit=30, vertex_order=order) if cur_b > 0 else []

        hits: Dict[Tuple[int, int], int] = {}
        for cm in j4_list:
            vs = [i for i in range(n) if (cm >> i) & 1]
            for u, v in combinations(vs, 2):
                if g.has_red_edge(u, v):
                    e = (u, v) if u < v else (v, u)
                    hits[e] = hits.get(e, 0) + 1
        for cm in b_list:
            vs = [i for i in range(n) if (cm >> i) & 1]
            for u, v in combinations(vs, 2):
                e = (u, v) if u < v else (v, u)
                hits[e] = hits.get(e, 0) + 1

        cands = list(hits.keys())
        if not cands:
            break
        if len(cands) > 64:
            cands.sort(key=lambda e: hits[e], reverse=True)
            cands = cands[:32] + rng.sample(cands[32:], min(32, len(cands) - 32))

        if stagnant >= 180:
            stagnant = 0
            u, v = rng.choice(cands)
            dr, db = delta_j4_flip(g, u, v, t)
            g.flip(u, v)
            cur_r += dr
            cur_b += db
            tabu_until[(u, v)] = step + 8
            continue

        best_mv = None
        best_sc = float("inf")
        best_fb = None
        best_fb_sc = float("inf")
        for u, v in cands:
            dr, db = delta_j4_flip(g, u, v, t)
            nr, nb = cur_r + dr, cur_b + db
            sc = 1.6 * nr + nb - 0.15 * (hits[(u, v)] - 1)
            if sc < best_fb_sc:
                best_fb_sc = sc
                best_fb = (u, v, dr, db)
            if tabu_until.get((u, v), 0) > step and (nr + nb) >= (best_r + best_b):
                continue
            if sc < best_sc:
                best_sc = sc
                best_mv = (u, v, dr, db)

        chosen = best_mv if best_mv is not None else best_fb
        if chosen is None:
            continue
        u, v, dr, db = chosen
        g.flip(u, v)
        cur_r += dr
        cur_b += db
        tabu_until[(u, v)] = step + 8 + rng.randint(0, 5)

        if cur_r + cur_b < best_r + best_b:
            best_r, best_b = cur_r, cur_b
            best_g = g.copy()
            stagnant = 0
            if best_r + best_b == 0:
                ver = verify_j4_witness(best_g, t)
                if ver.passed:
                    return SearchResult(True, True, 4, t, n, 0, 0, 0, step, time.perf_counter() - t0, best_g)
        else:
            stagnant += 1

    return SearchResult(False, False, 4, t, n, best_r + best_b, best_r, best_b, steps, time.perf_counter() - t0, best_g)
