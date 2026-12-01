"""Local-search operators: anchor polycirculant search, capped conflict repair, triangle-free Kempe swap, and seed extension."""

from __future__ import annotations

import math
import random
import time
from dataclasses import dataclass
from itertools import combinations
from typing import Dict, List, Optional, Sequence, Tuple

from ramsey_lab.bitgraph import (
    BitGraph,
    count_all_cliques,
    count_cliques_in_mask,
    delta_conflicts_flip,
    find_cliques,
)
from ramsey_lab.lower_bounds.genome import SearchGenome
from ramsey_lab.verifier import verify_witness


@dataclass
class SearchResult:
    solved: bool
    verified: bool
    s: int
    t: int
    n: int
    min_conflicts: int
    min_red_cliques: int
    min_blue_cliques: int
    steps_taken: int
    elapsed_s: float
    best_graph: BitGraph


def _degree_violation(deg: Sequence[int], d_min: Optional[int], d_max: Optional[int]) -> int:
    viol = 0
    for d in deg:
        if d_min is not None and d < d_min:
            viol += d_min - d
        elif d_max is not None and d > d_max:
            viol += d - d_max
    return viol


def _degree_delta_on_flip(
    d_u: int,
    d_v: int,
    currently_red: bool,
    d_min: Optional[int],
    d_max: Optional[int],
) -> int:
    def single_viol(d: int) -> int:
        if d_min is not None and d < d_min:
            return d_min - d
        if d_max is not None and d > d_max:
            return d - d_max
        return 0

    step = -1 if currently_red else 1
    return (single_viol(d_u + step) - single_viol(d_u)) + (single_viol(d_v + step) - single_viol(d_v))


def greedy_init_graph(
    n: int,
    s: int,
    t: int,
    d_min: Optional[int] = None,
    d_max: Optional[int] = None,
    rng: Optional[random.Random] = None,
) -> BitGraph:
    """Construct a randomized degree-balanced starting BitGraph avoiding Red K_s where cheap."""
    rng = rng or random.Random(0)
    target_d = (
        (d_min + d_max) // 2
        if (d_min is not None and d_max is not None)
        else (d_min if d_min is not None else (d_max if d_max is not None else max(1, n // 3)))
    )
    target_d = max(1, min(n - 1, target_d))
    graph = BitGraph(n)
    pairs = [(u, v) for u in range(n) for v in range(u + 1, n)]
    rng.shuffle(pairs)
    deg = [0] * n
    for u, v in pairs:
        if deg[u] >= target_d or deg[v] >= target_d:
            continue
        if s == 3 and (graph.adj_r[u] & graph.adj_r[v]):
            continue
        if s > 3 and count_cliques_in_mask(graph.adj_r, graph.adj_r[u] & graph.adj_r[v], s - 2) > 0:
            continue
        graph.set_red(u, v)
        deg[u] += 1
        deg[v] += 1
    return graph


def _polycirculant_orbits(b: int, m: int) -> List[List[Tuple[int, int]]]:
    orbits: List[List[Tuple[int, int]]] = []
    for bi in range(b):
        for d in range(1, m // 2 + 1):
            seen = set()
            orb: List[Tuple[int, int]] = []
            for x in range(m):
                u, w = bi * m + x, bi * m + (x + d) % m
                edge = (min(u, w), max(u, w))
                if edge not in seen:
                    seen.add(edge)
                    orb.append(edge)
            orbits.append(orb)
    for bi in range(b):
        for bj in range(bi + 1, b):
            for d in range(m):
                orb = []
                for x in range(m):
                    u, w = bi * m + x, bj * m + (x + d) % m
                    orb.append((min(u, w), max(u, w)))
                orbits.append(orb)
    return orbits


def polycirculant_anchor_counts(
    graph: BitGraph,
    b: int,
    m: int,
    s: int,
    t: int,
    cap_r: Optional[int] = None,
    cap_b: Optional[int] = None,
) -> Tuple[int, int]:
    """Count anchor-vertex monochromatic cliques over Z_m block shifts.

    Invariant: returns (0, 0) iff `graph` has zero Red K_s and zero Blue K_t globally.
    """
    n = b * m
    all_m = (1 << n) - 1
    red_tot = 0
    blue_tot = 0
    for b0 in range(b):
        v0 = b0 * m
        ge_mask = all_m ^ ((1 << (b0 * m)) - 1) ^ (1 << v0)
        rem_r = None if cap_r is None else max(0, cap_r - red_tot)
        rem_b = None if cap_b is None else max(0, cap_b - blue_tot)
        if rem_r is None or rem_r > 0:
            red_tot += count_cliques_in_mask(graph.adj_r, graph.adj_r[v0] & ge_mask, s - 1, cap=rem_r)
        if rem_b is None or rem_b > 0:
            blue_tot += count_cliques_in_mask(graph.adj_b, graph.adj_b[v0] & ge_mask, t - 1, cap=rem_b)
    return red_tot, blue_tot


def polycirculant_tabu_search(
    s: int,
    t: int,
    b: int,
    m: int,
    d_min: Optional[int] = None,
    d_max: Optional[int] = None,
    genome: Optional[SearchGenome] = None,
    max_steps: int = 1200,
    time_limit_s: float = 5.0,
    seed: int = 42,
) -> SearchResult:
    """Anchor-compressed multi-restart tabu/SA search over b x m polycirculant orbit flips."""
    t0 = time.perf_counter()
    genome = genome or SearchGenome()
    rng = random.Random(seed)
    n = b * m
    orbits = _polycirculant_orbits(b, m)
    best_global_r = 10**9
    best_global_b = 10**9
    best_global_graph = BitGraph(n)
    total_steps = 0

    target_d = (
        (d_min + d_max) // 2
        if (d_min is not None and d_max is not None)
        else max(1, n // 3)
    )

    restart_idx = 0
    while time.perf_counter() - t0 < time_limit_s and total_steps < max_steps:
        restart_idx += 1
        graph = BitGraph(n)
        orb_order = list(range(len(orbits)))
        rng.shuffle(orb_order)
        for oi in orb_order:
            orb = orbits[oi]
            # Respect d_max on initial greedy fill
            if d_max is not None:
                would_exceed = False
                for bi in range(b):
                    a = bi * m
                    inc = sum(1 for u, v in orb if u == a or v == a)
                    if inc and graph.adj_r[a].bit_count() + inc > d_max:
                        would_exceed = True
                        break
                if would_exceed:
                    continue
            if s == 3:
                for u, v in orb:
                    graph.set_red(u, v)
                if any(count_cliques_in_mask(graph.adj_r, graph.adj_r[bi * m], 2, cap=1) > 0 for bi in range(b)):
                    for u, v in orb:
                        graph.set_blue(u, v)
            else:
                if graph.adj_r[0].bit_count() < target_d and rng.random() < 0.65:
                    for u, v in orb:
                        graph.set_red(u, v)

        cur_r, cur_b = polycirculant_anchor_counts(graph, b, m, s, t)
        if cur_r + cur_b == 0:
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
                    steps_taken=total_steps,
                    elapsed_s=time.perf_counter() - t0,
                    best_graph=graph,
                )

        if cur_r + cur_b < best_global_r + best_global_b:
            best_global_r, best_global_b = cur_r, cur_b
            best_global_graph = graph.copy()

        tabu_until = [0] * len(orbits)
        steps_in_restart = min(450, max_steps - total_steps)
        temp = 1.5
        best_local = cur_r + cur_b
        stagnant = 0

        for step in range(1, steps_in_restart + 1):
            if time.perf_counter() - t0 > time_limit_s:
                break
            total_steps += 1
            sample_size = min(len(orbits), 28)
            cand_idxs = rng.sample(range(len(orbits)), sample_size)
            best_move = None
            best_score = float("inf")
            best_fallback = None
            best_fb_score = float("inf")
            cap_b = max(30, cur_b + 30)

            for o_idx in cand_idxs:
                for u, v in orbits[o_idx]:
                    graph.flip(u, v)
                nr, nb = polycirculant_anchor_counts(graph, b, m, s, t, cap_b=cap_b)
                deg_viol = 0
                for bi in range(b):
                    da = graph.adj_r[bi * m].bit_count()
                    if d_min is not None and da < d_min:
                        deg_viol += d_min - da
                    elif d_max is not None and da > d_max:
                        deg_viol += da - d_max
                for u, v in orbits[o_idx]:
                    graph.flip(u, v)

                raw = nr + nb
                sc = genome.w_red * nr + nb + genome.w_deg * deg_viol
                if sc < best_fb_score:
                    best_fb_score = sc
                    best_fallback = o_idx
                if tabu_until[o_idx] > step and raw >= best_local:
                    continue
                if sc < best_score:
                    best_score = sc
                    best_move = (o_idx, sc)

            chosen_idx = best_move[0] if best_move is not None else best_fallback
            if chosen_idx is None:
                continue

            # Accept move (tabu always moves, or SA occasional uphill when close)
            cur_score = genome.w_red * cur_r + cur_b
            if best_move is not None and best_move[1] > cur_score and stagnant < 30 and temp > 0.05:
                delta_sc = best_move[1] - cur_score
                if rng.random() > math.exp(-delta_sc / temp):
                    # Try random small perturbation occasionally
                    chosen_idx = rng.randrange(len(orbits))

            for u, v in orbits[chosen_idx]:
                graph.flip(u, v)
            cur_r, cur_b = polycirculant_anchor_counts(graph, b, m, s, t)
            tabu_until[chosen_idx] = step + max(3, genome.tabu_base // 2) + rng.randint(0, 4)
            temp *= 0.992

            if cur_r + cur_b < best_local:
                best_local = cur_r + cur_b
                stagnant = 0
            else:
                stagnant += 1

            if cur_r + cur_b < best_global_r + best_global_b:
                best_global_r, best_global_b = cur_r, cur_b
                best_global_graph = graph.copy()
                if cur_r + cur_b == 0:
                    ver = verify_witness(best_global_graph, s, t)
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
                            steps_taken=total_steps,
                            elapsed_s=time.perf_counter() - t0,
                            best_graph=best_global_graph,
                        )
            if stagnant >= 120:
                break

    # Compute exact global counts for reporting on the best polycirculant graph
    exact_r = count_all_cliques(best_global_graph.adj_r, n, s)
    exact_b = count_all_cliques(best_global_graph.adj_b, n, t)
    return SearchResult(
        solved=False,
        verified=False,
        s=s,
        t=t,
        n=n,
        min_conflicts=exact_r + exact_b,
        min_red_cliques=exact_r,
        min_blue_cliques=exact_b,
        steps_taken=total_steps,
        elapsed_s=time.perf_counter() - t0,
        best_graph=best_global_graph,
    )


def conflict_repair_tabu_search(
    s: int,
    t: int,
    n: int,
    initial_graph: Optional[BitGraph] = None,
    d_min: Optional[int] = None,
    d_max: Optional[int] = None,
    genome: Optional[SearchGenome] = None,
    max_steps: int = 3000,
    time_limit_s: float = 10.0,
    seed: int = 42,
) -> SearchResult:
    """Unconstrained BitGraph tabu search with capped candidate screening and exact delta updates."""
    t0 = time.perf_counter()
    genome = genome or SearchGenome()
    rng = random.Random(seed)
    graph = initial_graph.copy() if initial_graph is not None else greedy_init_graph(n, s, t, d_min, d_max, rng)

    cur_r = count_all_cliques(graph.adj_r, n, s)
    cur_b = count_all_cliques(graph.adj_b, n, t)
    deg = graph.degrees_red()
    best_r, best_b = cur_r, cur_b
    best_graph = graph.copy()

    if cur_r + cur_b == 0:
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
                best_graph=best_graph,
            )

    tabu_until: Dict[Tuple[int, int], int] = {}
    steps_since_best = 0
    steps = 0
    all_verts = list(range(n))

    for step in range(1, max_steps + 1):
        if time.perf_counter() - t0 > time_limit_s:
            break
        steps = step

        order = list(all_verts)
        rng.shuffle(order)
        red_sample = find_cliques(graph.adj_r, n, s, limit=32, vertex_order=order) if cur_r > 0 else []
        blue_sample = find_cliques(graph.adj_b, n, t, limit=32, vertex_order=order) if cur_b > 0 else []

        edge_hits: Dict[Tuple[int, int], int] = {}
        active_cliques: List[Tuple[int, List[int]]] = []
        for cm in red_sample:
            vs = [i for i in range(n) if (cm >> i) & 1]
            active_cliques.append((1, vs))
            for u, v in combinations(vs, 2):
                edge = (u, v) if u < v else (v, u)
                edge_hits[edge] = edge_hits.get(edge, 0) + 1
        for cm in blue_sample:
            vs = [i for i in range(n) if (cm >> i) & 1]
            active_cliques.append((0, vs))
            for u, v in combinations(vs, 2):
                edge = (u, v) if u < v else (v, u)
                edge_hits[edge] = edge_hits.get(edge, 0) + 1

        candidates = list(edge_hits.keys())
        if not candidates:
            cur_r = count_all_cliques(graph.adj_r, n, s)
            cur_b = count_all_cliques(graph.adj_b, n, t)
            if cur_r + cur_b == 0:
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
                        steps_taken=step,
                        elapsed_s=time.perf_counter() - t0,
                        best_graph=graph.copy(),
                    )
            break

        if len(candidates) > genome.candidate_sample_size:
            candidates.sort(key=lambda e: edge_hits[e], reverse=True)
            top_half = genome.candidate_sample_size // 2
            rest = candidates[top_half:]
            candidates = candidates[:top_half] + rng.sample(
                rest, min(len(rest), genome.candidate_sample_size - top_half)
            )

        do_prep = False
        if steps_since_best >= genome.plateau_patience:
            do_prep = True
            steps_since_best = 0
        elif 1 <= (cur_r + cur_b) <= 6 and rng.random() < genome.prep_move_prob:
            do_prep = True

        if do_prep and active_cliques:
            _, c_vs = rng.choice(active_cliques)
            pivot = rng.choice(c_vs)
            peers = [w for w in range(n) if w != pivot]
            rng.shuffle(peers)
            moves_done = 0
            for w in peers:
                edge = (pivot, w) if pivot < w else (w, pivot)
                if tabu_until.get(edge, 0) > step and moves_done == 0:
                    continue
                dr, db = delta_conflicts_flip(graph, edge[0], edge[1], s, t)
                is_red = graph.flip(edge[0], edge[1])
                cur_r += dr
                cur_b += db
                if is_red:
                    deg[edge[0]] += 1
                    deg[edge[1]] += 1
                else:
                    deg[edge[0]] -= 1
                    deg[edge[1]] -= 1
                tabu_until[edge] = step + genome.tabu_base + rng.randint(0, genome.tabu_jitter)
                moves_done += 1
                if moves_done >= 2:
                    break
            if cur_r + cur_b < best_r + best_b:
                best_r, best_b = cur_r, cur_b
                best_graph = graph.copy()
                if best_r + best_b == 0:
                    ver = verify_witness(best_graph, s, t)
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
                            steps_taken=step,
                            elapsed_s=time.perf_counter() - t0,
                            best_graph=best_graph,
                        )
            continue

        cur_deg_viol = _degree_violation(deg, d_min, d_max)
        best_move: Optional[Tuple[int, int]] = None
        best_score = float("inf")
        best_fallback: Optional[Tuple[int, int]] = None
        best_fallback_score = float("inf")
        # Directional early-abort caps (only applied to the color gaining cliques on a flip)
        cap_r_screen = max(25, (best_r + best_b) + 20)
        cap_b_screen = max(25, (best_r + best_b) + 20)

        for u, v in candidates:
            dr, db = delta_conflicts_flip(
                graph, u, v, s, t, cap_r=cap_r_screen, cap_b=cap_b_screen
            )
            nr, nb = cur_r + dr, cur_b + db
            raw = nr + nb
            dd = _degree_delta_on_flip(deg[u], deg[v], graph.has_red_edge(u, v), d_min, d_max)
            hits = edge_hits.get((u, v), 1)
            score = (
                genome.w_red * nr
                + nb
                + genome.w_deg * (cur_deg_viol + dd)
                - genome.w_edge_conc * (hits - 1)
            )
            if score < best_fallback_score:
                best_fallback_score = score
                best_fallback = (u, v)
            is_tabu = tabu_until.get((u, v), 0) > step
            if is_tabu and raw >= best_r + best_b:
                continue
            if score < best_score:
                best_score = score
                best_move = (u, v)

        chosen_edge = best_move if best_move is not None else best_fallback
        if chosen_edge is None:
            continue
        u, v = chosen_edge
        # ALWAYS compute exact uncapped deltas on the single committed move
        dr, db = delta_conflicts_flip(graph, u, v, s, t)
        now_red = graph.flip(u, v)
        cur_r += dr
        cur_b += db
        if now_red:
            deg[u] += 1
            deg[v] += 1
        else:
            deg[u] -= 1
            deg[v] -= 1
        tabu_until[(u, v)] = step + genome.tabu_base + rng.randint(0, genome.tabu_jitter)

        if cur_r + cur_b < best_r + best_b:
            best_r, best_b = cur_r, cur_b
            best_graph = graph.copy()
            steps_since_best = 0
            if best_r + best_b == 0:
                ver = verify_witness(best_graph, s, t)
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
                        steps_taken=step,
                        elapsed_s=time.perf_counter() - t0,
                        best_graph=best_graph,
                    )
        else:
            steps_since_best += 1

    return SearchResult(
        solved=False,
        verified=False,
        s=s,
        t=t,
        n=n,
        min_conflicts=best_r + best_b,
        min_red_cliques=best_r,
        min_blue_cliques=best_b,
        steps_taken=steps,
        elapsed_s=time.perf_counter() - t0,
        best_graph=best_graph,
    )


def _strip_red_triangles(graph: BitGraph, rng: random.Random) -> None:
    """Flip Red edges inside triangles to Blue until graph is strictly triangle-free."""
    n = graph.n
    while True:
        tris = find_cliques(graph.adj_r, n, 3, limit=64)
        if not tris:
            break
        hits: Dict[Tuple[int, int], int] = {}
        for cm in tris:
            vs = [i for i in range(n) if (cm >> i) & 1]
            for u, v in combinations(vs, 2):
                e = (u, v) if u < v else (v, u)
                hits[e] = hits.get(e, 0) + 1
        best_edge = max(hits, key=lambda e: (hits[e], rng.random()))
        graph.set_blue(best_edge[0], best_edge[1])


def triangle_free_swap_search(
    t: int,
    n: int,
    initial_graph: Optional[BitGraph] = None,
    d_min: Optional[int] = None,
    d_max: Optional[int] = None,
    genome: Optional[SearchGenome] = None,
    max_steps: int = 4000,
    time_limit_s: float = 10.0,
    seed: int = 42,
) -> SearchResult:
    """Strict triangle-free (Red K_3 == 0 invariant) Kempe-swap search for R(3, t)."""
    t0 = time.perf_counter()
    s = 3
    genome = genome or SearchGenome()
    rng = random.Random(seed)
    graph = initial_graph.copy() if initial_graph is not None else greedy_init_graph(n, s, t, d_min, d_max, rng)
    _strip_red_triangles(graph, rng)

    cur_b = count_all_cliques(graph.adj_b, n, t)
    deg = graph.degrees_red()
    best_b = cur_b
    best_graph = graph.copy()

    if cur_b == 0:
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
                best_graph=best_graph,
            )

    tabu_until: Dict[Tuple[int, int], int] = {}
    steps_since_best = 0
    steps = 0
    all_verts = list(range(n))

    for step in range(1, max_steps + 1):
        if time.perf_counter() - t0 > time_limit_s:
            break
        steps = step

        order = list(all_verts)
        rng.shuffle(order)
        blue_sample = find_cliques(graph.adj_b, n, t, limit=32, vertex_order=order)
        if not blue_sample:
            cur_b = count_all_cliques(graph.adj_b, n, t)
            if cur_b == 0:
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
                        steps_taken=step,
                        elapsed_s=time.perf_counter() - t0,
                        best_graph=graph.copy(),
                    )
            break

        edge_hits: Dict[Tuple[int, int], int] = {}
        for cm in blue_sample:
            vs = [i for i in range(n) if (cm >> i) & 1]
            for u, v in combinations(vs, 2):
                e = (u, v) if u < v else (v, u)
                edge_hits[e] = edge_hits.get(e, 0) + 1

        candidates = list(edge_hits.keys())
        if len(candidates) > genome.candidate_sample_size:
            candidates.sort(key=lambda e: edge_hits[e], reverse=True)
            top_half = genome.candidate_sample_size // 2
            rest = candidates[top_half:]
            candidates = candidates[:top_half] + rng.sample(
                rest, min(len(rest), genome.candidate_sample_size - top_half)
            )

        # Plateau kick: perform a random 1-for-1 Kempe swap or triangle-free Red edge drop
        if steps_since_best >= genome.plateau_patience:
            steps_since_best = 0
            rng.shuffle(candidates)
            kicked = False
            for u, v in candidates:
                common = graph.adj_r[u] & graph.adj_r[v]
                if common.bit_count() == 1:
                    w = common.bit_length() - 1
                    rem = (u, w) if rng.random() < 0.5 else (v, w)
                    rem_e = (min(rem[0], rem[1]), max(rem[0], rem[1]))
                    _, db1 = delta_conflicts_flip(graph, rem_e[0], rem_e[1], s, t)
                    graph.set_blue(rem_e[0], rem_e[1])
                    if (graph.adj_r[u] & graph.adj_r[v]) == 0:
                        _, db2 = delta_conflicts_flip(graph, u, v, s, t)
                        graph.set_red(u, v)
                        cur_b += db1 + db2
                        deg[rem_e[0]] -= 1
                        deg[rem_e[1]] -= 1
                        deg[u] += 1
                        deg[v] += 1
                        tabu_until[(u, v)] = step + genome.tabu_base
                        tabu_until[rem_e] = step + genome.tabu_base
                        kicked = True
                        break
                    else:
                        graph.set_red(rem_e[0], rem_e[1])
            if not kicked and candidates:
                # Drop 1 Red edge from a vertex in a Blue K_t (never creates triangles)
                red_edges = graph.red_edges()
                if red_edges:
                    ru, rv = rng.choice(red_edges)
                    _, db = delta_conflicts_flip(graph, ru, rv, s, t)
                    graph.set_blue(ru, rv)
                    cur_b += db
                    deg[ru] -= 1
                    deg[rv] -= 1
            continue

        cur_deg_viol = _degree_violation(deg, d_min, d_max)
        best_move: Optional[Tuple[Tuple[int, int], Tuple[Tuple[int, int], ...]]] = None
        best_score = float("inf")
        best_fallback: Optional[Tuple[Tuple[int, int], Tuple[Tuple[int, int], ...]]] = None
        best_fb_score = float("inf")

        for u, v in candidates:
            common = graph.adj_r[u] & graph.adj_r[v]
            k_com = common.bit_count()
            if k_com > 2:
                continue

            hits = edge_hits.get((u, v), 1)
            if k_com == 0:
                # Direct triangle-free Red addition
                _, db = delta_conflicts_flip(graph, u, v, s, t)
                nb = cur_b + db
                dd = _degree_delta_on_flip(deg[u], deg[v], False, d_min, d_max)
                sc = nb + genome.w_deg * (cur_deg_viol + dd) - genome.w_edge_conc * (hits - 1)
                mv = ((u, v), ())
                if sc < best_fb_score:
                    best_fb_score = sc
                    best_fallback = mv
                if tabu_until.get((u, v), 0) <= step or nb < best_b:
                    if sc < best_score:
                        best_score = sc
                        best_move = mv
            else:
                # Enumerate 1-for-1 (k_com=1) or 2-for-1 (k_com=2) Kempe swaps preserving Red K_3 == 0
                ws = [i for i in range(n) if (common >> i) & 1]
                swap_options: List[Tuple[Tuple[int, int], ...]] = []
                if k_com == 1:
                    w0 = ws[0]
                    swap_options = [((min(u, w0), max(u, w0)),), ((min(v, w0), max(v, w0)),)]
                else:
                    w0, w1 = ws[0], ws[1]
                    swap_options = [
                        ((min(u, w0), max(u, w0)), (min(u, w1), max(u, w1))),
                        ((min(v, w0), max(v, w0)), (min(v, w1), max(v, w1))),
                        ((min(u, w0), max(u, w0)), (min(v, w1), max(v, w1))),
                        ((min(v, w0), max(v, w0)), (min(u, w1), max(u, w1))),
                    ]

                for rem_edges in swap_options:
                    net_db = 0
                    reverted = False
                    for ru, rv in rem_edges:
                        if not graph.has_red_edge(ru, rv):
                            reverted = True
                            break
                        _, db1 = delta_conflicts_flip(graph, ru, rv, s, t, cap_b=max(40, cur_b + 30))
                        graph.set_blue(ru, rv)
                        net_db += db1
                    if not reverted and (graph.adj_r[u] & graph.adj_r[v]) == 0:
                        _, db2 = delta_conflicts_flip(graph, u, v, s, t)
                        net_db += db2
                        nb = cur_b + net_db
                        # Exact new deg viol
                        for ru, rv in rem_edges:
                            deg[ru] -= 1
                            deg[rv] -= 1
                        deg[u] += 1
                        deg[v] += 1
                        new_dv = _degree_violation(deg, d_min, d_max)
                        deg[u] -= 1
                        deg[v] -= 1
                        for ru, rv in rem_edges:
                            deg[ru] += 1
                            deg[rv] += 1
                        sc = nb + genome.w_deg * new_dv - genome.w_edge_conc * (hits - 1)
                        mv = ((u, v), rem_edges)
                        if sc < best_fb_score:
                            best_fb_score = sc
                            best_fallback = mv
                        is_tabu = tabu_until.get((u, v), 0) > step or any(
                            tabu_until.get(re, 0) > step for re in rem_edges
                        )
                        if not is_tabu or nb < best_b:
                            if sc < best_score:
                                best_score = sc
                                best_move = mv
                    # Revert temporary removals in reverse
                    for ru, rv in reversed(rem_edges):
                        graph.set_red(ru, rv)

        chosen = best_move if best_move is not None else best_fallback
        if chosen is None:
            continue
        (u, v), rem_edges = chosen
        net_db = 0
        for ru, rv in rem_edges:
            _, db1 = delta_conflicts_flip(graph, ru, rv, s, t)
            graph.set_blue(ru, rv)
            deg[ru] -= 1
            deg[rv] -= 1
            net_db += db1
            tabu_until[(ru, rv)] = step + genome.tabu_base + rng.randint(0, genome.tabu_jitter)
        # Ironclad check: Red K_3 == 0 invariant before adding (u, v)
        if (graph.adj_r[u] & graph.adj_r[v]) != 0:
            for ru, rv in rem_edges:
                graph.set_red(ru, rv)
                deg[ru] += 1
                deg[rv] += 1
            continue
        _, db2 = delta_conflicts_flip(graph, u, v, s, t)
        graph.set_red(u, v)
        deg[u] += 1
        deg[v] += 1
        net_db += db2
        cur_b += net_db
        tabu_until[(u, v)] = step + genome.tabu_base + rng.randint(0, genome.tabu_jitter)

        if cur_b < best_b:
            best_b = cur_b
            best_graph = graph.copy()
            steps_since_best = 0
            if best_b == 0:
                ver = verify_witness(best_graph, s, t)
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
                        steps_taken=step,
                        elapsed_s=time.perf_counter() - t0,
                        best_graph=best_graph,
                    )
        else:
            steps_since_best += 1

    return SearchResult(
        solved=False,
        verified=False,
        s=s,
        t=t,
        n=n,
        min_conflicts=best_b,
        min_red_cliques=0,
        min_blue_cliques=best_b,
        steps_taken=steps,
        elapsed_s=time.perf_counter() - t0,
        best_graph=best_graph,
    )


def seed_extension_attack(
    base_witness: BitGraph,
    s: int,
    t: int,
    d_min: Optional[int] = None,
    d_max: Optional[int] = None,
    genome: Optional[SearchGenome] = None,
    max_steps: int = 4000,
    time_limit_s: float = 12.0,
    seed: int = 42,
    prefer_swap: bool = True,
) -> SearchResult:
    """Append 1 new vertex onto verified (s, t, n-1) witness, warm-start its star, then unfreeze."""
    t0 = time.perf_counter()
    genome = genome or SearchGenome()
    rng = random.Random(seed)
    n_old = base_witness.n
    n_new = n_old + 1
    new_v = n_old

    adj_r = list(base_witness.adj_r) + [0]
    ext = BitGraph(n_new, adj_r)

    target_d = (
        (d_min + d_max) // 2
        if (d_min is not None and d_max is not None)
        else max(1, min(n_old, int(round(sum(base_witness.degrees_red()) / max(1, n_old)))))
    )

    peers = list(range(n_old))
    rng.shuffle(peers)
    chosen = 0
    for u in peers:
        if chosen >= target_d:
            break
        if s == 3 and (ext.adj_r[new_v] & ext.adj_r[u]):
            continue
        if s > 3 and count_cliques_in_mask(ext.adj_r, ext.adj_r[new_v] & ext.adj_r[u], s - 2) > 0:
            continue
        ext.set_red(new_v, u)
        chosen += 1

    cur_r = count_all_cliques(ext.adj_r, n_new, s)
    cur_b = count_all_cliques(ext.adj_b, n_new, t)
    for _ in range(min(80, n_old * 2)):
        best_u = None
        best_val = genome.w_red * cur_r + cur_b
        for u in rng.sample(peers, min(len(peers), 24)):
            dr, db = delta_conflicts_flip(
                ext, u, new_v, s, t, cap_r=max(30, cur_r + 30), cap_b=max(30, cur_b + 30)
            )
            val = genome.w_red * (cur_r + dr) + (cur_b + db)
            if val < best_val:
                best_val = val
                best_u = u
        if best_u is None:
            break
        dr, db = delta_conflicts_flip(ext, best_u, new_v, s, t)
        ext.flip(best_u, new_v)
        cur_r += dr
        cur_b += db

    rem_time = max(0.5, time_limit_s - (time.perf_counter() - t0))
    if s == 3 and prefer_swap:
        return triangle_free_swap_search(
            t=t,
            n=n_new,
            initial_graph=ext,
            d_min=d_min,
            d_max=d_max,
            genome=genome,
            max_steps=max_steps,
            time_limit_s=rem_time,
            seed=seed + 1,
        )
    return conflict_repair_tabu_search(
        s=s,
        t=t,
        n=n_new,
        initial_graph=ext,
        d_min=d_min,
        d_max=d_max,
        genome=genome,
        max_steps=max_steps,
        time_limit_s=rem_time,
        seed=seed + 1,
    )
