"""Large-Neighborhood Search via incremental CEGAR-SAT (Cadical195) for near-witness endgame repair."""

from __future__ import annotations

import random
import time
from itertools import combinations
from typing import List, Set, Tuple

from pysat.formula import IDPool
from pysat.solvers import Cadical195

from ramsey_lab.bitgraph import BitGraph, count_all_cliques, find_cliques
from ramsey_lab.lower_bounds.local_search import SearchResult
from ramsey_lab.verifier import verify_witness


def lns_cegar_repair(
    graph: BitGraph,
    s: int,
    t: int,
    free_budget: int = 130,
    trials: int = 12,
    time_limit_s: float = 8.0,
    seed: int = 42,
) -> SearchResult:
    """Freeze all but <=free_budget conflict-bridge edges and solve via deep Cadical195 CEGAR."""
    t0 = time.perf_counter()
    n = graph.n
    rng = random.Random(seed)
    init_r = count_all_cliques(graph.adj_r, n, s)
    init_b = count_all_cliques(graph.adj_b, n, t)

    if init_r + init_b == 0:
        ver = verify_witness(graph, s, t)
        if ver.passed:
            return SearchResult(
                solved=True,
                verified=True,
                s=s,
                t=t,
                n=n,
                min_conflicts=0,
                min_red_cliques=0,
                min_blue_cliques=0,
                steps_taken=0,
                elapsed_s=time.perf_counter() - t0,
                best_graph=graph.copy(),
            )

    red_cliques = find_cliques(graph.adj_r, n, s, limit=40) if init_r > 0 else []
    blue_cliques = find_cliques(graph.adj_b, n, t, limit=40) if init_b > 0 else []
    hot_verts: Set[int] = set()
    clique_edges: List[Tuple[int, int]] = []
    seen_ce: Set[Tuple[int, int]] = set()
    for cm in red_cliques + blue_cliques:
        vs = [i for i in range(n) if (cm >> i) & 1]
        hot_verts.update(vs)
        for u, v in combinations(vs, 2):
            if (u, v) not in seen_ce:
                seen_ce.add((u, v))
                clique_edges.append((u, v))

    if not hot_verts:
        hot_verts = set(range(n))

    # Separate Red vs Blue incident bridge edges around hot vertices so Red chords can slide
    inc_red: List[Tuple[int, int]] = []
    inc_blue: List[Tuple[int, int]] = []
    seen_inc = set(seen_ce)
    for u in hot_verts:
        for w in range(n):
            if u == w:
                continue
            e = (u, w) if u < w else (w, u)
            if e in seen_inc:
                continue
            seen_inc.add(e)
            if graph.has_red_edge(e[0], e[1]):
                inc_red.append(e)
            else:
                inc_blue.append(e)

    all_verts = list(range(n))
    total_iters = 0

    for trial_idx in range(trials):
        if time.perf_counter() - t0 > time_limit_s:
            break

        # Vary patch budget across trials (tight fast patches vs wider multi-edge slides)
        cur_budget = free_budget if trial_idx % 2 == 0 else max(75, int(free_budget * 0.72))
        free_edges: Set[Tuple[int, int]] = set()
        ce_copy = list(clique_edges)
        rng.shuffle(ce_copy)
        max_ce = min(len(ce_copy), max(35, int(cur_budget * 0.65)))
        free_edges.update(ce_copy[:max_ce])

        ir_copy = list(inc_red)
        ib_copy = list(inc_blue)
        rng.shuffle(ir_copy)
        rng.shuffle(ib_copy)
        for e in ir_copy:
            if len(free_edges) >= cur_budget:
                break
            free_edges.add(e)
        for e in ib_copy:
            if len(free_edges) >= cur_budget:
                break
            free_edges.add(e)

        vp = IDPool()
        evar = {e: vp.id() for e in free_edges}
        clauses: List[List[int]] = []

        if s <= 4:
            pot_adj_r = list(graph.adj_r)
            for u, v in free_edges:
                pot_adj_r[u] |= 1 << v
                pot_adj_r[v] |= 1 << u
            pot_red = find_cliques(pot_adj_r, n, s)
            impossible = False
            for cm in pot_red:
                vs = [i for i in range(n) if (cm >> i) & 1]
                f_lits = [
                    -evar[(vs[i], vs[j])]
                    for i in range(s)
                    for j in range(i + 1, s)
                    if (vs[i], vs[j]) in evar
                ]
                if not f_lits:
                    impossible = True
                    break
                clauses.append(f_lits)
            if impossible:
                continue

        if not clauses:
            clauses.append([1, -1])

        rem_global = time_limit_s - (time.perf_counter() - t0)
        per_trial_limit = min(2.5, max(0.15, rem_global))
        trial_start = time.perf_counter()

        with Cadical195(bootstrap_with=clauses) as solver:
            for _it in range(3500):
                if time.perf_counter() - trial_start > per_trial_limit:
                    break
                total_iters += 1
                if not solver.solve():
                    break
                mset = set(x for x in solver.get_model() if x > 0)
                cand = graph.copy()
                for (u, v), vid in evar.items():
                    if vid in mset:
                        cand.set_red(u, v)
                    else:
                        cand.set_blue(u, v)

                order = list(all_verts)
                rng.shuffle(order)

                if s > 4:
                    r_cl = find_cliques(cand.adj_r, n, s, limit=25, vertex_order=order)
                    if r_cl:
                        abort_trial = False
                        for cm in r_cl:
                            vs = [i for i in range(n) if (cm >> i) & 1]
                            f_lits = [
                                -evar[(vs[i], vs[j])]
                                for i in range(s)
                                for j in range(i + 1, s)
                                if (vs[i], vs[j]) in evar
                            ]
                            if not f_lits:
                                abort_trial = True
                                break
                            solver.add_clause(f_lits)
                        if abort_trial:
                            break
                        continue

                b_cl = find_cliques(cand.adj_b, n, t, limit=25, vertex_order=order)
                if b_cl:
                    abort_trial = False
                    for cm in b_cl:
                        vs = [i for i in range(n) if (cm >> i) & 1]
                        f_lits = [
                            evar[(vs[i], vs[j])]
                            for i in range(t)
                            for j in range(i + 1, t)
                            if (vs[i], vs[j]) in evar
                        ]
                        if not f_lits:
                            abort_trial = True
                            break
                        solver.add_clause(f_lits)
                    if abort_trial:
                        break
                    continue

                ver = verify_witness(cand, s, t)
                if ver.passed:
                    return SearchResult(
                        solved=True,
                        verified=True,
                        s=s,
                        t=t,
                        n=n,
                        min_conflicts=0,
                        min_red_cliques=0,
                        min_blue_cliques=0,
                        steps_taken=total_iters,
                        elapsed_s=time.perf_counter() - t0,
                        best_graph=cand,
                    )

    return SearchResult(
        solved=False,
        verified=False,
        s=s,
        t=t,
        n=n,
        min_conflicts=init_r + init_b,
        min_red_cliques=init_r,
        min_blue_cliques=init_b,
        steps_taken=total_iters,
        elapsed_s=time.perf_counter() - t0,
        best_graph=graph.copy(),
    )
