"""Exact integer Degree-Triangle-Goodman polytope prover using Z3."""

from __future__ import annotations

import math
import time
from dataclasses import dataclass
from typing import Dict, List, Optional, Tuple

import z3

from ramsey_lab.registry import EXTREMAL_EDGES, get_edge_bounds, get_ramsey_bounds, update_extremal_edges
from ramsey_lab.upper_bounds.gluing import build_catalog_and_prove_r36


@dataclass
class PolytopeAnalysis:
    s: int
    t: int
    n: int
    feasible: bool
    d_min: Optional[int]
    d_max: Optional[int]
    feasible_degrees: List[int]
    e_r_min: Optional[int]
    e_r_max: Optional[int]
    t_r_min: Optional[int]
    t_r_max: Optional[int]
    elapsed_s: float
    proof_summary: str


def _build_polytope_constraints(
    s: int,
    t: int,
    n: int,
    d_lo: int,
    d_hi: int,
    active_lo: int,
    active_hi: int,
) -> tuple[z3.Solver, dict[int, z3.ArithRef], z3.ArithRef, z3.ArithRef, z3.ArithRef]:
    solver = z3.Solver()
    degs = list(range(d_lo, d_hi + 1))
    n_vars = {d: z3.Int(f"n_{d}") for d in degs}
    E_R = z3.Int("E_R")
    T_R = z3.Int("T_R")
    T_B = z3.Int("T_B")
    sum_e_NB = z3.Int("sum_e_NB")

    for d in degs:
        solver.add(n_vars[d] >= 0)
        if d < active_lo or d > active_hi:
            solver.add(n_vars[d] == 0)

    solver.add(E_R >= 0, T_R >= 0, T_B >= 0, sum_e_NB >= 0)
    solver.add(z3.Sum([n_vars[d] for d in degs]) == n)
    solver.add(2 * E_R == z3.Sum([d * n_vars[d] for d in degs]))

    # Global edge bounds for (s, t, n) if known (without assuming n >= R_ub(s,t))
    e_glob_min = (n * active_lo + 1) // 2
    e_glob_max = (n * active_hi) // 2
    if s == 3:
        e_glob_max = min(e_glob_max, (n * n) // 4)
        solver.add(T_R == 0)
    if t == 3:
        e_glob_min = max(e_glob_min, n * (n - 1) // 2 - (n * n) // 4)
        solver.add(T_B == 0)
    solver.add(E_R >= e_glob_min, E_R <= e_glob_max)

    # Goodman's exact identity
    total_triples = math.comb(n, 3)
    solver.add(
        2 * (T_R + T_B)
        == 2 * total_triples - z3.Sum([d * (n - 1 - d) * n_vars[d] for d in degs])
    )

    # Neighborhood extremal edge constraints
    er_lo: dict[int, int] = {}
    er_hi: dict[int, int] = {}
    eb_lo: dict[int, int] = {}
    eb_hi: dict[int, int] = {}

    for d in degs:
        lo_r, hi_r = get_edge_bounds(s - 1, t, d)
        lo_b, hi_b = get_edge_bounds(s, t - 1, n - 1 - d)
        if lo_r > hi_r or lo_b > hi_b:
            solver.add(n_vars[d] == 0)
            er_lo[d], er_hi[d] = 0, 0
            eb_lo[d], eb_hi[d] = 0, 0
        else:
            er_lo[d], er_hi[d] = lo_r, hi_r
            eb_lo[d], eb_hi[d] = lo_b, hi_b

    solver.add(z3.Sum([er_lo[d] * n_vars[d] for d in degs]) <= 3 * T_R)
    solver.add(3 * T_R <= z3.Sum([er_hi[d] * n_vars[d] for d in degs]))

    solver.add(z3.Sum([eb_lo[d] * n_vars[d] for d in degs]) <= sum_e_NB)
    solver.add(sum_e_NB <= z3.Sum([eb_hi[d] * n_vars[d] for d in degs]))

    solver.add(
        3 * T_B == z3.Sum([math.comb(n - 1 - d, 2) * n_vars[d] for d in degs]) - sum_e_NB
    )

    # Universal Degree-Triangle identity: n * E_R - sum(d^2 * n_d) == sum_e_NB - 3 * T_R
    solver.add(n * E_R - z3.Sum([(d * d) * n_vars[d] for d in degs]) == sum_e_NB - 3 * T_R)

    # Grinstead-Roberts exact decomposition around any vertex v of degree d when s == 3
    if s == 3:
        for d in degs:
            if eb_lo[d] <= eb_hi[d]:
                solver.add(
                    z3.Implies(
                        n_vars[d] >= 1,
                        z3.And(
                            E_R >= d * active_lo + eb_lo[d],
                            E_R <= d * active_hi + eb_hi[d],
                        ),
                    )
                )

    return solver, n_vars, E_R, T_R, T_B


def analyze_degree_polytope(s: int, t: int, n: int, tighten_degrees: bool = True) -> PolytopeAnalysis:
    """Solve exact integer Degree-Triangle-Goodman polytope for (s, t, n)."""
    t0 = time.perf_counter()
    _, ub_s1_t = get_ramsey_bounds(s - 1, t)
    _, ub_s_t1 = get_ramsey_bounds(s, t - 1)
    d_lo = max(0, n - ub_s_t1)
    d_hi = min(n - 1, ub_s1_t - 1)

    if d_lo > d_hi:
        return PolytopeAnalysis(
            s=s,
            t=t,
            n=n,
            feasible=False,
            d_min=None,
            d_max=None,
            feasible_degrees=[],
            e_r_min=None,
            e_r_max=None,
            t_r_min=None,
            t_r_max=None,
            elapsed_s=time.perf_counter() - t0,
            proof_summary=f"Immediate neighborhood bound: d_lo={d_lo} > d_hi={d_hi}",
        )

    active_lo, active_hi = d_lo, d_hi
    feasible_degrees: List[int] = []

    # Iteratively prune impossible degrees (fixed-point tightening)
    while True:
        solver, n_vars, E_R, T_R, T_B = _build_polytope_constraints(
            s, t, n, d_lo, d_hi, active_lo, active_hi
        )
        if solver.check() != z3.sat:
            return PolytopeAnalysis(
                s=s,
                t=t,
                n=n,
                feasible=False,
                d_min=None,
                d_max=None,
                feasible_degrees=[],
                e_r_min=None,
                e_r_max=None,
                t_r_min=None,
                t_r_max=None,
                elapsed_s=time.perf_counter() - t0,
                proof_summary=(
                    f"Exact Z3 integer polytope UNSAT on [{active_lo}, {active_hi}] "
                    f"=> R({s},{t}) <= {n}"
                ),
            )
        if not tighten_degrees:
            feasible_degrees = list(range(active_lo, active_hi + 1))
            break
        cur_feas: List[int] = []
        for d in range(active_lo, active_hi + 1):
            solver.push()
            solver.add(n_vars[d] >= 1)
            if solver.check() == z3.sat:
                cur_feas.append(d)
            solver.pop()
        if not cur_feas:
            return PolytopeAnalysis(
                s=s,
                t=t,
                n=n,
                feasible=False,
                d_min=None,
                d_max=None,
                feasible_degrees=[],
                e_r_min=None,
                e_r_max=None,
                t_r_min=None,
                t_r_max=None,
                elapsed_s=time.perf_counter() - t0,
                proof_summary=f"No degree d in [{active_lo},{active_hi}] admits n_d >= 1 => R({s},{t}) <= {n}",
            )
        new_lo, new_hi = min(cur_feas), max(cur_feas)
        feasible_degrees = cur_feas
        if new_lo == active_lo and new_hi == active_hi:
            break
        active_lo, active_hi = new_lo, new_hi

    # Compute exact min/max of E_R and T_R using Z3 Optimize
    opt = z3.Optimize()
    solver_final, n_vars, E_R, T_R, _ = _build_polytope_constraints(
        s, t, n, d_lo, d_hi, active_lo, active_hi
    )
    for c in solver_final.assertions():
        opt.add(c)
    for d in range(active_lo, active_hi + 1):
        if d not in feasible_degrees:
            opt.add(n_vars[d] == 0)

    def _bound_var(expr: z3.ArithRef, minimize: bool) -> int:
        opt.push()
        h = opt.minimize(expr) if minimize else opt.maximize(expr)
        assert opt.check() == z3.sat
        val = opt.model().eval(expr, model_completion=True).as_long()
        opt.pop()
        return val

    e_r_min = _bound_var(E_R, True)
    e_r_max = _bound_var(E_R, False)
    t_r_min = 0 if s == 3 else _bound_var(T_R, True)
    t_r_max = 0 if s == 3 else _bound_var(T_R, False)

    return PolytopeAnalysis(
        s=s,
        t=t,
        n=n,
        feasible=True,
        d_min=min(feasible_degrees),
        d_max=max(feasible_degrees),
        feasible_degrees=feasible_degrees,
        e_r_min=e_r_min,
        e_r_max=e_r_max,
        t_r_min=t_r_min,
        t_r_max=t_r_max,
        elapsed_s=time.perf_counter() - t0,
        proof_summary=(
            f"Feasible: d in {feasible_degrees}, E_R in [{e_r_min}, {e_r_max}], "
            f"T_R in [{t_r_min}, {t_r_max}]"
        ),
    )


def bootstrap_extremal_table() -> Dict[Tuple[int, int, int], Tuple[int, int]]:
    """Bottom-up tighten EXTREMAL_EDGES across (3,6..10) and (4,4..5) using gluing + Z3 LP."""
    build_catalog_and_prove_r36(find_17_witness=False)
    updated: Dict[Tuple[int, int, int], Tuple[int, int]] = {}
    for s, t in [(3, 6), (3, 7), (3, 8), (3, 9), (3, 10), (4, 4), (4, 5)]:
        _, ub = get_ramsey_bounds(s, t)
        for n in range(1, ub):
            lp = analyze_degree_polytope(s, t, n, tighten_degrees=True)
            if lp.feasible and lp.e_r_min is not None and lp.e_r_max is not None:
                old = EXTREMAL_EDGES.get((s, t, n), (0, n * (n - 1) // 2))
                new_bounds = (max(old[0], lp.e_r_min), min(old[1], lp.e_r_max))
                update_extremal_edges(s, t, n, new_bounds[0], new_bounds[1])
                updated[(s, t, n)] = new_bounds
    return updated


def prove_standalone_lp_upper_bound(s: int, t: int, start_n: int, max_n: int) -> Optional[int]:
    """Find smallest n in [start_n, max_n] where Z3 Degree-LP alone proves R(s,t) <= n."""
    for n in range(start_n, max_n + 1):
        lp = analyze_degree_polytope(s, t, n, tighten_degrees=True)
        if not lp.feasible:
            return n
    return None

