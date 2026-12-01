"""Command-line interface for ramsey-bounds-lab."""

from __future__ import annotations

import argparse
import json
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

from rich.console import Console
from rich.table import Table

from ramsey_lab.autoreview import review_cycle_1, review_cycle_2, review_cycle_3, review_cycle_4
from ramsey_lab.bitgraph import BitGraph, count_all_cliques
from ramsey_lab.gpu_ptx import gpu_batched_tabu_search, gpu_is_available
from ramsey_lab.j_ramsey import (
    J4_BOUNDS,
    count_red_j4,
    j4_tabu_search,
    solve_j4_polycirculant_cegar,
    verify_j4_witness,
)
from ramsey_lab.lower_bounds.evolution import run_evolution
from ramsey_lab.lower_bounds.genome import SearchGenome
from ramsey_lab.lower_bounds.lns_sat import lns_cegar_repair
from ramsey_lab.lower_bounds.local_search import (
    conflict_repair_tabu_search,
    polycirculant_tabu_search,
    seed_extension_attack,
)
from ramsey_lab.lower_bounds.parallel_campaign import run_parallel_target_attack
from ramsey_lab.lower_bounds.projection import invariant_fingerprint, project_witness_by_deletion
from ramsey_lab.paper import generate_pdf_report
from ramsey_lab.registry import FLAGSHIP_OPEN_TARGETS, get_ramsey_bounds
from ramsey_lab.upper_bounds.cegar_sat import run_parallel_cegar_suite, solve_polycirculant_cegar
from ramsey_lab.upper_bounds.degree_lp import (
    analyze_degree_polytope,
    bootstrap_extremal_table,
    prove_standalone_lp_upper_bound,
)
from ramsey_lab.upper_bounds.gluing import build_catalog_and_prove_r36
from ramsey_lab.verifier import verify_witness

PROJECT_ROOT = Path(__file__).resolve().parent.parent
RESULTS_DIR = PROJECT_ROOT / "results"
WITNESSES_DIR = RESULTS_DIR / "witnesses"
console = Console()


def _save_verified_witness(graph: BitGraph, s: int, t: int, source: str) -> Path:
    WITNESSES_DIR.mkdir(parents=True, exist_ok=True)
    path = WITNESSES_DIR / f"R_{s}_{t}_n{graph.n}.json"
    graph.save_json(
        path,
        metadata={
            "s": s,
            "t": t,
            "n": graph.n,
            "proves_lower_bound": graph.n + 1,
            "source": source,
            "verified": True,
        },
    )
    return path


def _recover_witness(
    s: int,
    t: int,
    n: int,
    genome: SearchGenome,
    poly_shapes: List[Tuple[int, int]],
    time_limit_s: float = 8.0,
) -> Optional[Tuple[BitGraph, str]]:
    lp = analyze_degree_polytope(s, t, n)
    d_min, d_max = lp.d_min, lp.d_max
    for b, m in poly_shapes:
        if b * m != n:
            continue
        ceg = solve_polycirculant_cegar(
            s, t, b, m, d_min=d_min, d_max=d_max, max_iters=2500, time_limit_s=min(5.0, time_limit_s)
        )
        if ceg.status == "SAT" and ceg.witness is not None and ceg.verified:
            return ceg.witness, f"cegar_sat_{b}x{m}"
        poly = polycirculant_tabu_search(
            s, t, b, m, d_min=d_min, d_max=d_max, genome=genome, max_steps=1200, time_limit_s=2.5
        )
        if poly.solved and poly.verified:
            return poly.best_graph, f"poly_tabu_{b}x{m}"

    rep = conflict_repair_tabu_search(
        s, t, n, d_min=d_min, d_max=d_max, genome=genome, max_steps=3000, time_limit_s=time_limit_s
    )
    if rep.solved and rep.verified:
        return rep.best_graph, "conflict_repair_tabu"
    return None


def cmd_benchmark() -> int:
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    genome = SearchGenome()

    # 1. Upper-bound proofs
    ub_table = Table(title="Upper-Bound Benchmark Proofs")
    ub_table.add_column("Target")
    ub_table.add_column("Engine")
    ub_table.add_column("Proved UB")
    ub_table.add_column("Time (s)", justify="right")
    ub_table.add_column("Summary")

    ub_results: List[Dict[str, Any]] = []
    for s, t, n in [(3, 3, 6), (3, 4, 9), (3, 5, 14), (4, 4, 18)]:
        lp = analyze_degree_polytope(s, t, n)
        status = f"<= {n}" if not lp.feasible else "FEASIBLE"
        ub_table.add_row(f"R({s},{t})", "degree_lp (Z3)", status, f"{lp.elapsed_s:.3f}", lp.proof_summary)
        ub_results.append(
            {
                "s": s,
                "t": t,
                "n": n,
                "engine": "degree_lp",
                "proved_ub": n if not lp.feasible else None,
                "feasible": lp.feasible,
                "elapsed_s": lp.elapsed_s,
                "summary": lp.proof_summary,
            }
        )

    gluing_rep = build_catalog_and_prove_r36(find_17_witness=True)
    ub_table.add_row(
        "R(3,6)",
        "gluing (bitmask)",
        f"<= {gluing_rep.r36_proved_upper_bound}",
        f"{gluing_rep.elapsed_s:.3f}",
        f"catalog={gluing_rep.counts}",
    )
    ub_results.append(
        {
            "s": 3,
            "t": 6,
            "n": 18,
            "engine": "gluing",
            "proved_ub": gluing_rep.r36_proved_upper_bound,
            "counts": gluing_rep.counts,
            "elapsed_s": gluing_rep.elapsed_s,
        }
    )
    console.print(ub_table)

    # 2. Lower-bound witness recovery
    lb_targets: List[Tuple[int, int, int, List[Tuple[int, int]]]] = [
        (3, 3, 5, [(1, 5)]),
        (3, 4, 8, [(1, 8), (2, 4)]),
        (3, 5, 13, [(1, 13)]),
        (3, 6, 17, [(1, 17)]),
        (4, 4, 17, [(1, 17)]),
        (3, 7, 22, [(2, 11), (1, 22)]),
        (4, 5, 24, [(1, 24), (2, 12)]),
        (3, 9, 35, [(1, 35), (5, 7)]),
        (3, 11, 45, [(1, 45), (3, 15)]),
        (5, 5, 41, [(1, 41)]),
    ]

    lb_table = Table(title="Lower-Bound Witness Recovery & Dual Verification")
    lb_table.add_column("Target")
    lb_table.add_column("n")
    lb_table.add_column("Proved LB")
    lb_table.add_column("Method")
    lb_table.add_column("Dual Verified")
    lb_table.add_column("Witness File")

    lb_results: List[Dict[str, Any]] = []
    for s, t, n, shapes in lb_targets:
        if (s, t, n) == (3, 6, 17) and gluing_rep.sample_r36_17_witness is not None:
            g = gluing_rep.sample_r36_17_witness
            ver = verify_witness(g, s, t)
            if ver.passed:
                wpath = _save_verified_witness(g, s, t, "gluing_catalog")
                lb_table.add_row(f"R({s},{t})", str(n), f">= {n+1}", "gluing_catalog", "PASS", wpath.name)
                lb_results.append(
                    {"s": s, "t": t, "n": n, "proved_lb": n + 1, "method": "gluing_catalog", "verified": True, "file": str(wpath)}
                )
                continue

        rec = _recover_witness(s, t, n, genome, shapes, time_limit_s=10.0)
        if rec is not None:
            g, method = rec
            wpath = _save_verified_witness(g, s, t, method)
            lb_table.add_row(f"R({s},{t})", str(n), f">= {n+1}", method, "PASS", wpath.name)
            lb_results.append(
                {"s": s, "t": t, "n": n, "proved_lb": n + 1, "method": method, "verified": True, "file": str(wpath)}
            )
        else:
            lb_table.add_row(f"R({s},{t})", str(n), "NOT FOUND", "-", "FAIL", "-")
            lb_results.append(
                {"s": s, "t": t, "n": n, "proved_lb": None, "method": None, "verified": False, "file": None}
            )

    console.print(lb_table)
    summary_path = RESULTS_DIR / "benchmark_summary.json"
    summary_path.write_text(
        json.dumps({"upper_bounds": ub_results, "lower_bounds": lb_results}, indent=2),
        encoding="utf-8",
    )
    console.print(f"[green]Saved benchmark summary to {summary_path}[/green]")
    return 0


def cmd_evolve() -> int:
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    rep = run_evolution(mu=4, lam=6, generations=4, seed=2026)

    genome_path = RESULTS_DIR / "evolved_genome.json"
    rep.champion_genome.save_json(genome_path)
    log_path = RESULTS_DIR / "evolution_log.json"
    log_path.write_text(
        json.dumps(
            {
                "baseline_genome": rep.baseline_genome.to_dict(),
                "champion_genome": rep.champion_genome.to_dict(),
                "baseline_train_fitness": list(rep.baseline_fitness),
                "champion_train_fitness": list(rep.champion_fitness),
                "held_out_baseline_fitness": list(rep.held_out_baseline),
                "held_out_champion_fitness": list(rep.held_out_champion),
                "history": rep.generation_history,
                "elapsed_s": rep.elapsed_s,
            },
            indent=2,
        ),
        encoding="utf-8",
    )

    table = Table(title="Evolutionary Strategy Optimization Results")
    table.add_column("Metric")
    table.add_column("Baseline")
    table.add_column("Evolved Champion")
    table.add_row("Train Fitness (solved, -res, -steps)", str(rep.baseline_fitness), str(rep.champion_fitness))
    table.add_row("Held-Out Fitness", str(rep.held_out_baseline), str(rep.held_out_champion))
    table.add_row("Elapsed (s)", "-", f"{rep.elapsed_s:.2f}")
    console.print(table)
    console.print(f"[green]Champion genome saved to {genome_path}[/green]")
    return 0


def cmd_attack() -> int:
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    genome_path = RESULTS_DIR / "evolved_genome.json"
    genome = SearchGenome.load_json(genome_path) if genome_path.exists() else SearchGenome()

    lp_rows: List[Dict[str, Any]] = []
    cegar_rows: List[Dict[str, Any]] = []
    lb_rows: List[Dict[str, Any]] = []

    # 1. Degree-LP structural profiling across all 4 flagship open intervals
    lp_table = Table(title="Frontier Degree-Polytope Structural Bounds")
    lp_table.add_column("Target")
    lp_table.add_column("n")
    lp_table.add_column("Feasible")
    lp_table.add_column("Degree Range")
    lp_table.add_column("Edge Range E_R")

    lp_cache: Dict[Tuple[int, int, int], Any] = {}
    for s, t in FLAGSHIP_OPEN_TARGETS:
        lb, ub = get_ramsey_bounds(s, t)
        for n in range(lb, ub + 1):
            lp = analyze_degree_polytope(s, t, n)
            lp_cache[(s, t, n)] = lp
            lp_table.add_row(
                f"R({s},{t}) in [{lb},{ub}]",
                str(n),
                str(lp.feasible),
                f"[{lp.d_min}, {lp.d_max}]" if lp.feasible else "-",
                f"[{lp.e_r_min}, {lp.e_r_max}]" if lp.feasible else "-",
            )
            lp_rows.append(
                {
                    "s": s,
                    "t": t,
                    "n": n,
                    "feasible": lp.feasible,
                    "d_min": lp.d_min,
                    "d_max": lp.d_max,
                    "e_r_min": lp.e_r_min,
                    "e_r_max": lp.e_r_max,
                    "elapsed_s": lp.elapsed_s,
                }
            )
    console.print(lp_table)

    # 2. Symmetry-subspace UNSAT certificates & constructive search via CEGAR-SAT
    cegar_specs: List[Tuple[int, int, int, int, float]] = [
        (3, 10, 1, 40, 8.0),
        (3, 10, 2, 20, 10.0),
        (3, 10, 1, 41, 6.0),
        (3, 11, 1, 47, 8.0),
        (4, 6, 1, 35, 8.0),
        (4, 6, 1, 36, 8.0),
        (4, 6, 2, 18, 8.0),
        (5, 5, 1, 42, 8.0),
        (5, 5, 1, 43, 8.0),
        (5, 5, 2, 21, 8.0),
    ]
    cegar_table = Table(title="Polycirculant Symmetry-Subspace Certificates (CEGAR-SAT)")
    cegar_table.add_column("Target")
    cegar_table.add_column("Symmetry (b x m = n)")
    cegar_table.add_column("Status")
    cegar_table.add_column("Iters")
    cegar_table.add_column("Time (s)")

    for s, t, b, m, tlim in cegar_specs:
        n = b * m
        lp = lp_cache.get((s, t, n)) or analyze_degree_polytope(s, t, n)
        res = solve_polycirculant_cegar(
            s, t, b, m, d_min=lp.d_min, d_max=lp.d_max, max_iters=6000, time_limit_s=tlim
        )
        cegar_table.add_row(
            f"R({s},{t})", f"{b}x{m} = {n}", res.status, str(res.iterations), f"{res.elapsed_s:.3f}"
        )
        cegar_rows.append(
            {
                "s": s,
                "t": t,
                "b": b,
                "m": m,
                "n": n,
                "status": res.status,
                "iterations": res.iterations,
                "clauses_added": res.clauses_added,
                "elapsed_s": res.elapsed_s,
                "verified": res.verified,
            }
        )
        if res.status == "SAT" and res.witness is not None and res.verified:
            _save_verified_witness(res.witness, s, t, f"frontier_cegar_{b}x{m}")
    console.print(cegar_table)

    # 3. Lower-bound base recovery + seed extension at open targets
    attack_specs: List[Tuple[int, int, int, int, List[Tuple[int, int]]]] = [
        (3, 10, 38, 40, [(2, 19), (1, 38)]),
        (3, 11, 45, 47, [(1, 45), (3, 15)]),
        (4, 6, 33, 36, [(3, 11), (1, 33)]),
        (5, 5, 41, 43, [(1, 41)]),
    ]
    lb_table = Table(title="Lower-Bound Seed-Extension & Conflict-Repair Frontier Results")
    lb_table.add_column("Target")
    lb_table.add_column("Order n")
    lb_table.add_column("Status")
    lb_table.add_column("Min Conflicts (R, B)")
    lb_table.add_column("Time (s)")

    for s, t, base_n, target_max_n, shapes in attack_specs:
        # Ensure we have a verified base witness at base_n (or load existing)
        base_file = WITNESSES_DIR / f"R_{s}_{t}_n{base_n}.json"
        if base_file.exists():
            cur_graph, _ = BitGraph.load_json(base_file)
            ver = verify_witness(cur_graph, s, t)
            if not ver.passed:
                cur_graph = None
        else:
            rec = _recover_witness(s, t, base_n, genome, shapes, time_limit_s=10.0)
            cur_graph = rec[0] if rec is not None else None
            if cur_graph is not None:
                _save_verified_witness(cur_graph, s, t, rec[1])

        if cur_graph is not None:
            lb_table.add_row(f"R({s},{t})", str(base_n), "VERIFIED BASE", "0 (0, 0)", "-")
            lb_rows.append(
                {
                    "s": s,
                    "t": t,
                    "n": base_n,
                    "solved": True,
                    "verified": True,
                    "min_conflicts": 0,
                    "min_red": 0,
                    "min_blue": 0,
                    "elapsed_s": 0.0,
                }
            )
        else:
            lb_table.add_row(f"R({s},{t})", str(base_n), "BASE MISSING", "-", "-")

        for cur_n in range(base_n + 1, target_max_n + 1):
            lp = lp_cache.get((s, t, cur_n)) or analyze_degree_polytope(s, t, cur_n)
            if cur_graph is not None:
                res = seed_extension_attack(
                    cur_graph,
                    s,
                    t,
                    d_min=lp.d_min,
                    d_max=lp.d_max,
                    genome=genome,
                    max_steps=4500,
                    time_limit_s=8.0,
                    seed=1000 + cur_n,
                )
            else:
                res = conflict_repair_tabu_search(
                    s,
                    t,
                    cur_n,
                    d_min=lp.d_min,
                    d_max=lp.d_max,
                    genome=genome,
                    max_steps=4500,
                    time_limit_s=8.0,
                    seed=1000 + cur_n,
                )

            if res.solved and res.verified:
                _save_verified_witness(res.best_graph, s, t, "seed_extension_evolved")
                cur_graph = res.best_graph
                status_str = "SOLVED + VERIFIED"
            else:
                near_path = WITNESSES_DIR / f"near_R_{s}_{t}_n{cur_n}.json"
                res.best_graph.save_json(
                    near_path,
                    metadata={
                        "s": s,
                        "t": t,
                        "n": cur_n,
                        "min_conflicts": res.min_conflicts,
                        "min_red_cliques": res.min_red_cliques,
                        "min_blue_cliques": res.min_blue_cliques,
                        "verified": False,
                    },
                )
                cur_graph = res.best_graph
                status_str = "NEAR-WITNESS"

            lb_table.add_row(
                f"R({s},{t})",
                str(cur_n),
                status_str,
                f"{res.min_conflicts} ({res.min_red_cliques}, {res.min_blue_cliques})",
                f"{res.elapsed_s:.2f}",
            )
            lb_rows.append(
                {
                    "s": s,
                    "t": t,
                    "n": cur_n,
                    "solved": res.solved,
                    "verified": res.verified,
                    "min_conflicts": res.min_conflicts,
                    "min_red": res.min_red_cliques,
                    "min_blue": res.min_blue_cliques,
                    "steps_taken": res.steps_taken,
                    "elapsed_s": res.elapsed_s,
                }
            )

    console.print(lb_table)
    out_path = RESULTS_DIR / "frontier_attack_summary.json"
    out_path.write_text(
        json.dumps(
            {
                "genome": genome.to_dict(),
                "degree_lp": lp_rows,
                "cegar_sat": cegar_rows,
                "lower_bound_search": lb_rows,
            },
            indent=2,
        ),
        encoding="utf-8",
    )
    console.print(f"[green]Saved frontier attack summary to {out_path}[/green]")
    return 0


def cmd_campaign() -> int:
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    WITNESSES_DIR.mkdir(parents=True, exist_ok=True)
    genome_path = RESULTS_DIR / "evolved_genome.json"
    genome = SearchGenome.load_json(genome_path) if genome_path.exists() else SearchGenome()

    # 1. Bottom-up Z3 extremal-edge bootstrap + standalone LP upper bounds
    boot = bootstrap_extremal_table()
    lp_table = Table(title="Phase 2 Bootstrapped Z3 Degree-Polytope Bounds")
    lp_table.add_column("Target")
    lp_table.add_column("Standalone LP UB")
    lp_table.add_column("Frontier E_R at LB")

    boot_rows: List[Dict[str, Any]] = []
    for (s, t, start_n, max_n) in [(3, 6, 18, 21), (3, 7, 23, 27), (3, 8, 28, 33), (3, 9, 36, 40), (3, 10, 40, 47), (3, 11, 47, 54), (4, 5, 25, 32), (4, 6, 36, 42), (5, 5, 43, 49)]:
        ub = prove_standalone_lp_upper_bound(s, t, start_n, max_n)
        lb_ref, _ = get_ramsey_bounds(s, t)
        lp_lb = analyze_degree_polytope(s, t, lb_ref)
        er_str = f"[{lp_lb.e_r_min}, {lp_lb.e_r_max}] (d in {lp_lb.d_min}..{lp_lb.d_max})" if lp_lb.feasible else "INFEASIBLE"
        lp_table.add_row(f"R({s},{t})", f"<= {ub}" if ub else f"> {max_n}", er_str)
        boot_rows.append({"s": s, "t": t, "standalone_lp_ub": ub, "lb_n": lb_ref, "e_r_min": lp_lb.e_r_min, "e_r_max": lp_lb.e_r_max})
    console.print(lp_table)

    # 2. Expanded multi-block polycirculant CEGAR-SAT checks (15s budget)
    cegar_specs = [
        (5, 5, 2, 21, 15.0),
        (3, 10, 4, 10, 10.0),
        (4, 6, 3, 12, 12.0),
    ]
    cegar_table = Table(title="Phase 2 Multi-Block Polycirculant CEGAR-SAT")
    cegar_table.add_column("Target")
    cegar_table.add_column("Symmetry")
    cegar_table.add_column("Status")
    cegar_table.add_column("Iters")
    cegar_table.add_column("Time (s)")

    cegar_rows: List[Dict[str, Any]] = []
    for s, t, b, m, tlim in cegar_specs:
        n = b * m
        lp = analyze_degree_polytope(s, t, n)
        res = solve_polycirculant_cegar(s, t, b, m, d_min=lp.d_min, d_max=lp.d_max, max_iters=12000, time_limit_s=tlim)
        cegar_table.add_row(f"R({s},{t})", f"{b}x{m}={n}", res.status, str(res.iterations), f"{res.elapsed_s:.3f}")
        cegar_rows.append({"s": s, "t": t, "b": b, "m": m, "n": n, "status": res.status, "iterations": res.iterations, "elapsed_s": res.elapsed_s})
        if res.status == "SAT" and res.witness is not None and res.verified:
            _save_verified_witness(res.witness, s, t, f"campaign_cegar_{b}x{m}")
    console.print(cegar_table)

    # 3. 12-worker Parallel Portfolio across the 4 flagship open intervals
    campaign_ladder: List[Tuple[int, int, int, List[Tuple[int, int]]]] = [
        (3, 10, 39, [(3, 13)]),
        (3, 10, 40, [(4, 10), (5, 8)]),
        (3, 11, 46, [(2, 23)]),
        (3, 11, 47, [(1, 47)]),
        (4, 6, 34, [(2, 17)]),
        (4, 6, 35, [(5, 7), (7, 5)]),
        (4, 6, 36, [(3, 12), (4, 9), (6, 6)]),
        (5, 5, 42, [(2, 21), (3, 14), (6, 7)]),
        (5, 5, 43, [(1, 43)]),
    ]

    camp_table = Table(title="Phase 2 12-Worker Parallel Portfolio Frontier Results")
    camp_table.add_column("Target")
    camp_table.add_column("Order n")
    camp_table.add_column("Status")
    camp_table.add_column("Min Conflicts (R, B)")
    camp_table.add_column("Winner Mode")
    camp_table.add_column("Time (s)")

    camp_rows: List[Dict[str, Any]] = []
    for s, t, n, shapes in campaign_ladder:
        w_file = WITNESSES_DIR / f"R_{s}_{t}_n{n}.json"
        if w_file.exists():
            existing_g, _ = BitGraph.load_json(w_file)
            if verify_witness(existing_g, s, t).passed:
                camp_table.add_row(f"R({s},{t})", str(n), "ALREADY VERIFIED", "0 (0, 0)", "cached", "0.00")
                camp_rows.append({"s": s, "t": t, "n": n, "solved": True, "verified": True, "min_conflicts": 0, "min_red": 0, "min_blue": 0, "mode": "cached", "elapsed_s": 0.0})
                continue

        base_file = WITNESSES_DIR / f"R_{s}_{t}_n{n-1}.json"
        base_g: Optional[BitGraph] = None
        if base_file.exists():
            bg, _ = BitGraph.load_json(base_file)
            if verify_witness(bg, s, t).passed:
                base_g = bg

        near_file = WITNESSES_DIR / f"near_R_{s}_{t}_n{n}.json"
        near_g: Optional[BitGraph] = None
        prev_near_conf: Optional[int] = None
        if near_file.exists():
            ng, nmeta = BitGraph.load_json(near_file)
            near_g = ng
            prev_near_conf = int(nmeta.get("min_conflicts", 10**9))

        lp = analyze_degree_polytope(s, t, n)
        res, mode = run_parallel_target_attack(
            s=s,
            t=t,
            n=n,
            d_min=lp.d_min,
            d_max=lp.d_max,
            poly_shapes=shapes,
            base_witness=base_g,
            near_witness=near_g,
            genome=genome,
            workers=12,
            time_limit_s=15.0,
            seed_base=9000 + n * 100 + s * 10 + t,
        )

        if res.solved and res.verified:
            _save_verified_witness(res.best_graph, s, t, f"campaign_{mode}")
            status_str = "SOLVED + VERIFIED"
        else:
            status_str = "NEAR-WITNESS"
            if prev_near_conf is None or res.min_conflicts <= prev_near_conf:
                res.best_graph.save_json(
                    near_file,
                    metadata={
                        "s": s,
                        "t": t,
                        "n": n,
                        "min_conflicts": res.min_conflicts,
                        "min_red_cliques": res.min_red_cliques,
                        "min_blue_cliques": res.min_blue_cliques,
                        "verified": False,
                        "mode": mode,
                    },
                )

        camp_table.add_row(
            f"R({s},{t})",
            str(n),
            status_str,
            f"{res.min_conflicts} ({res.min_red_cliques}, {res.min_blue_cliques})",
            mode,
            f"{res.elapsed_s:.2f}",
        )
        camp_rows.append(
            {
                "s": s,
                "t": t,
                "n": n,
                "solved": res.solved,
                "verified": res.verified,
                "min_conflicts": res.min_conflicts,
                "min_red": res.min_red_cliques,
                "min_blue": res.min_blue_cliques,
                "mode": mode,
                "steps_taken": res.steps_taken,
                "elapsed_s": res.elapsed_s,
            }
        )

    console.print(camp_table)
    out_path = RESULTS_DIR / "campaign_summary.json"
    out_path.write_text(
        json.dumps(
            {
                "bootstrapped_entries": len(boot),
                "standalone_lp_bounds": boot_rows,
                "cegar_sat": cegar_rows,
                "parallel_frontier": camp_rows,
            },
            indent=2,
        ),
        encoding="utf-8",
    )
    console.print(f"[green]Saved campaign summary to {out_path}[/green]")
    return 0


def cmd_push() -> int:
    """Phase 3 deep push: overshoot hitting-set projection, parallel CEGAR theorem suite, and 12-worker attack."""
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    WITNESSES_DIR.mkdir(parents=True, exist_ok=True)
    genome_path = RESULTS_DIR / "evolved_genome.json"
    genome = SearchGenome.load_json(genome_path) if genome_path.exists() else SearchGenome()

    boot = bootstrap_extremal_table()

    # Step A: Harvest overshoot hitting-set projections on all existing near_R_*.json files
    proj_harvest: List[Dict[str, Any]] = []
    for near_path in sorted(WITNESSES_DIR.glob("near_R_*.json")):
        ng, nmeta = BitGraph.load_json(near_path)
        ns, nt = int(nmeta["s"]), int(nmeta["t"])
        projs = project_witness_by_deletion(ng, ns, nt, max_drop=2)
        if projs:
            # Group by target n and invariant fingerprint to identify distinct non-isomorphic witnesses
            unique_fps = {}
            for drop_tup, sub_g in projs:
                fp = invariant_fingerprint(sub_g)
                if fp not in unique_fps:
                    unique_fps[fp] = (drop_tup, sub_g)
            # Save primary witness if none or update
            first_drop, first_g = projs[0]
            out_w = WITNESSES_DIR / f"R_{ns}_{nt}_n{first_g.n}.json"
            first_g.save_json(
                out_w,
                metadata={
                    "s": ns,
                    "t": nt,
                    "n": first_g.n,
                    "proves_lower_bound": first_g.n + 1,
                    "source": f"overshoot_projection_from_n{ng.n}_drop_{list(first_drop)}",
                    "verified": True,
                },
            )
            for idx, (fp, (dtup, sg)) in enumerate(unique_fps.items(), start=1):
                iso_path = WITNESSES_DIR / f"R_{ns}_{nt}_n{sg.n}_iso{idx}.json"
                sg.save_json(
                    iso_path,
                    metadata={
                        "s": ns,
                        "t": nt,
                        "n": sg.n,
                        "proves_lower_bound": sg.n + 1,
                        "source": f"overshoot_projection_from_n{ng.n}_drop_{list(dtup)}",
                        "isomorphism_class": idx,
                        "red_edges_count": sg.edge_count_red(),
                        "verified": True,
                    },
                )
            proj_harvest.append(
                {
                    "source_file": near_path.name,
                    "s": ns,
                    "t": nt,
                    "from_n": ng.n,
                    "to_n": first_g.n,
                    "total_projections": len(projs),
                    "non_isomorphic_classes": len(unique_fps),
                    "drop_sets": [list(d) for d, _ in projs],
                }
            )
            console.print(
                f"[bold green]HARVESTED R({ns},{nt}) >= {first_g.n+1} (n={first_g.n}) from {near_path.name}: "
                f"{len(projs)} verified projections ({len(unique_fps)} non-isomorphic)[/bold green]"
            )

    # Step B: 10-worker Parallel Polycirculant CEGAR-SAT Theorem Suite (26 decompositions)
    raw_cegar_specs = [
        (3, 10, 1, 39, 15.0),
        (3, 10, 1, 40, 15.0),
        (3, 10, 2, 20, 20.0),
        (3, 10, 4, 10, 20.0),
        (3, 10, 5, 8, 20.0),
        (3, 10, 1, 41, 15.0),
        (3, 11, 1, 46, 15.0),
        (3, 11, 1, 47, 15.0),
        (3, 11, 1, 48, 15.0),
        (3, 11, 2, 24, 20.0),
        (3, 12, 1, 51, 15.0),
        (3, 12, 1, 52, 20.0),
        (3, 12, 2, 26, 20.0),
        (3, 12, 1, 53, 15.0),
        (4, 6, 1, 34, 15.0),
        (4, 6, 1, 35, 15.0),
        (4, 6, 1, 36, 15.0),
        (4, 6, 2, 18, 15.0),
        (4, 6, 3, 12, 20.0),
        (4, 6, 4, 9, 20.0),
        (4, 6, 1, 37, 15.0),
        (5, 5, 1, 42, 15.0),
        (5, 5, 2, 21, 20.0),
        (5, 5, 3, 14, 20.0),
        (5, 5, 1, 43, 15.0),
        (5, 5, 1, 44, 15.0),
    ]
    cegar_payloads = []
    for s, t, b, m, tlim in raw_cegar_specs:
        lp = analyze_degree_polytope(s, t, b * m)
        cegar_payloads.append(
            {
                "s": s,
                "t": t,
                "b": b,
                "m": m,
                "d_min": lp.d_min,
                "d_max": lp.d_max,
                "max_iters": 25000,
                "time_limit_s": tlim,
            }
        )
    cegar_results = run_parallel_cegar_suite(cegar_payloads, workers=10)
    cegar_table = Table(title="Phase 3 Complete Polycirculant CEGAR-SAT Classification (10 Workers)")
    cegar_table.add_column("Target")
    cegar_table.add_column("Symmetry")
    cegar_table.add_column("Status")
    cegar_table.add_column("Iters")
    cegar_table.add_column("Clauses")
    cegar_table.add_column("Time (s)")

    cegar_rows: List[Dict[str, Any]] = []
    for res in cegar_results:
        cegar_table.add_row(
            f"R({res.s},{res.t})",
            f"{res.b}x{res.m}={res.n}",
            res.status,
            str(res.iterations),
            str(res.clauses_added),
            f"{res.elapsed_s:.3f}",
        )
        cegar_rows.append(
            {
                "s": res.s,
                "t": res.t,
                "b": res.b,
                "m": res.m,
                "n": res.n,
                "status": res.status,
                "iterations": res.iterations,
                "clauses_added": res.clauses_added,
                "elapsed_s": res.elapsed_s,
                "verified": res.verified,
            }
        )
        if res.status == "SAT" and res.witness is not None and res.verified:
            _save_verified_witness(res.witness, res.s, res.t, f"phase3_cegar_{res.b}x{res.m}")
    console.print(cegar_table)

    # Step C: 12-worker Phase 3 Push across R(3,10), R(3,11), R(3,12), R(4,6), R(5,5)
    push_ladder: List[Tuple[int, int, int, List[Tuple[int, int]]]] = [
        (3, 10, 39, [(3, 13)]),
        (3, 10, 40, [(4, 10), (5, 8)]),
        (3, 11, 46, [(2, 23)]),
        (3, 11, 47, [(1, 47)]),
        (3, 12, 52, [(2, 26), (4, 13)]),
        (3, 12, 53, [(1, 53)]),
        (4, 6, 34, [(2, 17)]),
        (4, 6, 35, [(5, 7), (7, 5)]),
        (4, 6, 36, [(3, 12), (4, 9), (6, 6)]),
        (5, 5, 43, [(1, 43)]),
    ]
    push_table = Table(title="Phase 3 Deep Frontier Push (12 Workers + Overshoot Projection)")
    push_table.add_column("Target")
    push_table.add_column("Order n")
    push_table.add_column("Status")
    push_table.add_column("Exact Best (R, B)")
    push_table.add_column("Mode")
    push_table.add_column("Time (s)")

    push_rows: List[Dict[str, Any]] = []
    for s, t, n, shapes in push_ladder:
        w_file = WITNESSES_DIR / f"R_{s}_{t}_n{n}.json"
        if w_file.exists():
            eg, _ = BitGraph.load_json(w_file)
            if verify_witness(eg, s, t).passed:
                push_table.add_row(f"R({s},{t})", str(n), "VERIFIED WITNESS", "0 (0, 0)", "cached_verified", "0.00")
                push_rows.append(
                    {"s": s, "t": t, "n": n, "solved": True, "verified": True, "min_conflicts": 0, "min_red": 0, "min_blue": 0, "mode": "cached_verified", "elapsed_s": 0.0}
                )
                continue

        base_file = WITNESSES_DIR / f"R_{s}_{t}_n{n-1}.json"
        base_g: Optional[BitGraph] = None
        if base_file.exists():
            bg, _ = BitGraph.load_json(base_file)
            if verify_witness(bg, s, t).passed:
                base_g = bg

        near_file = WITNESSES_DIR / f"near_R_{s}_{t}_n{n}.json"
        near_g: Optional[BitGraph] = None
        prev_best_conf: Optional[int] = None
        prev_best_rb: Optional[Tuple[int, int]] = None
        if near_file.exists():
            ng, _ = BitGraph.load_json(near_file)
            pr = count_all_cliques(ng.adj_r, n, s)
            pb = count_all_cliques(ng.adj_b, n, t)
            near_g = ng
            prev_best_conf = pr + pb
            prev_best_rb = (pr, pb)

        lp = analyze_degree_polytope(s, t, n)
        res, mode = run_parallel_target_attack(
            s=s,
            t=t,
            n=n,
            d_min=lp.d_min,
            d_max=lp.d_max,
            poly_shapes=shapes,
            base_witness=base_g,
            near_witness=near_g,
            genome=genome,
            workers=12,
            time_limit_s=18.0,
            seed_base=14000 + n * 100 + s * 10 + t,
            enable_overshoot=True,
        )

        # Recompute exact ground-truth conflicts for zero ambiguity
        exact_r = count_all_cliques(res.best_graph.adj_r, n, s)
        exact_b = count_all_cliques(res.best_graph.adj_b, n, t)
        exact_tot = exact_r + exact_b

        if res.solved and res.verified:
            _save_verified_witness(res.best_graph, s, t, f"phase3_{mode}")
            status_str = "SOLVED + VERIFIED"
            report_tot, report_r, report_b, report_mode = 0, 0, 0, mode
        else:
            # Never regress saved best near-witness
            if prev_best_conf is not None and prev_best_conf < exact_tot:
                assert prev_best_rb is not None
                report_tot = prev_best_conf
                report_r, report_b = prev_best_rb
                report_mode = "preserved_prev_best"
            else:
                report_tot, report_r, report_b, report_mode = exact_tot, exact_r, exact_b, mode
                res.best_graph.save_json(
                    near_file,
                    metadata={
                        "s": s,
                        "t": t,
                        "n": n,
                        "min_conflicts": exact_tot,
                        "min_red_cliques": exact_r,
                        "min_blue_cliques": exact_b,
                        "verified": False,
                        "mode": mode,
                    },
                )
                # Check if newly found near-witness projects cleanly to (n-1)
                new_projs = project_witness_by_deletion(res.best_graph, s, t, max_drop=1)
                if new_projs:
                    dtup, sub_g = new_projs[0]
                    sub_path = WITNESSES_DIR / f"R_{s}_{t}_n{sub_g.n}.json"
                    if not sub_path.exists():
                        sub_g.save_json(
                            sub_path,
                            metadata={
                                "s": s,
                                "t": t,
                                "n": sub_g.n,
                                "proves_lower_bound": sub_g.n + 1,
                                "source": f"phase3_proj_from_n{n}_drop_{list(dtup)}",
                                "verified": True,
                            },
                        )
                        console.print(
                            f"[bold green]NEW PROJECTION: R({s},{t}) >= {sub_g.n+1} (n={sub_g.n}) from n={n}![/bold green]"
                        )
            status_str = "NEAR-WITNESS"

        push_table.add_row(
            f"R({s},{t})",
            str(n),
            status_str,
            f"{report_tot} ({report_r}, {report_b})",
            report_mode,
            f"{res.elapsed_s:.2f}",
        )
        push_rows.append(
            {
                "s": s,
                "t": t,
                "n": n,
                "solved": res.solved,
                "verified": res.verified,
                "min_conflicts": report_tot,
                "min_red": report_r,
                "min_blue": report_b,
                "mode": report_mode,
                "elapsed_s": res.elapsed_s,
            }
        )

    console.print(push_table)
    out_path = RESULTS_DIR / "phase3_push_summary.json"
    out_path.write_text(
        json.dumps(
            {
                "bootstrapped_entries": len(boot),
                "projected_harvests": proj_harvest,
                "cegar_suite": cegar_rows,
                "push_frontier": push_rows,
            },
            indent=2,
        ),
        encoding="utf-8",
    )
    console.print(f"[green]Saved Phase 3 push summary to {out_path}[/green]")
    return 0


def cmd_autoresearch() -> int:
    """Autonomous 3-cycle Review-Improve-Verify research campaign."""
    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    WITNESSES_DIR.mkdir(parents=True, exist_ok=True)
    genome_path = RESULTS_DIR / "evolved_genome.json"
    genome = SearchGenome.load_json(genome_path) if genome_path.exists() else SearchGenome()
    bootstrap_extremal_table()

    # =========================================================================
    # CYCLE 1: RTX 4060 PTX Batched GPU Tabu Search
    # =========================================================================
    console.print("[bold cyan]=== CYCLE 1: RTX 4060 PTX Batched GPU Tabu ===[/bold cyan]")
    gpu_runs: List[Dict[str, Any]] = []
    cycle1_witnesses: List[str] = []
    if gpu_is_available():
        gpu_targets = [(4, 6, 34), (4, 6, 35), (4, 6, 36), (5, 5, 42), (5, 5, 43), (4, 7, 47), (4, 7, 48)]
        for s, t, n in gpu_targets:
            lp = analyze_degree_polytope(s, t, n)
            seeds: List[BitGraph] = []
            near_p = WITNESSES_DIR / f"near_R_{s}_{t}_n{n}.json"
            if near_p.exists():
                ng, _ = BitGraph.load_json(near_p)
                seeds.append(ng)
            for iso_p in sorted(WITNESSES_DIR.glob(f"R_{s}_{t}_n{n}*.json")):
                wg, _ = BitGraph.load_json(iso_p)
                seeds.append(wg)

            res, stats = gpu_batched_tabu_search(
                s=s,
                t=t,
                n=n,
                batch_size=64,
                d_min=lp.d_min,
                d_max=lp.d_max,
                initial_graphs=seeds if seeds else None,
                genome=genome,
                max_steps=3000,
                time_limit_s=12.0,
                seed=20000 + n * 10 + s,
            )
            exact_r = count_all_cliques(res.best_graph.adj_r, n, s)
            exact_b = count_all_cliques(res.best_graph.adj_b, n, t)
            exact_tot = exact_r + exact_b

            # Preserve best near-witness or save new witness
            if res.solved and res.verified:
                wp = _save_verified_witness(res.best_graph, s, t, "cycle1_gpu_ptx")
                cycle1_witnesses.append(wp.name)
            else:
                prev_tot = None
                if near_p.exists():
                    prev_g, _ = BitGraph.load_json(near_p)
                    prev_tot = count_all_cliques(prev_g.adj_r, n, s) + count_all_cliques(prev_g.adj_b, n, t)
                if prev_tot is None or exact_tot <= prev_tot:
                    res.best_graph.save_json(
                        near_p,
                        metadata={
                            "s": s,
                            "t": t,
                            "n": n,
                            "min_conflicts": exact_tot,
                            "min_red_cliques": exact_r,
                            "min_blue_cliques": exact_b,
                            "verified": False,
                            "mode": "cycle1_gpu_ptx",
                        },
                    )
                # Check projections
                for dtup, sg in project_witness_by_deletion(res.best_graph, s, t, max_drop=1):
                    fp = invariant_fingerprint(sg)
                    existing_fps = {
                        invariant_fingerprint(BitGraph.load_json(ep)[0])
                        for ep in WITNESSES_DIR.glob(f"R_{s}_{t}_n{sg.n}*.json")
                    }
                    if fp not in existing_fps:
                        next_idx = len(existing_fps) + 1
                        new_p = WITNESSES_DIR / f"R_{s}_{t}_n{sg.n}_iso{next_idx}.json"
                        sg.save_json(
                            new_p,
                            metadata={
                                "s": s,
                                "t": t,
                                "n": sg.n,
                                "proves_lower_bound": sg.n + 1,
                                "source": f"cycle1_gpu_proj_from_n{n}_drop_{list(dtup)}",
                                "isomorphism_class": next_idx,
                                "verified": True,
                            },
                        )
                        cycle1_witnesses.append(new_p.name)

            gpu_runs.append(
                {
                    "s": s,
                    "t": t,
                    "n": n,
                    "solved": res.solved,
                    "min_conflicts": exact_tot,
                    "min_red": exact_r,
                    "min_blue": exact_b,
                    "steps": res.steps_taken,
                    "elapsed_s": res.elapsed_s,
                    "edge_evals": stats["edge_evals"],
                    "evals_per_s": stats["evals_per_s"],
                }
            )
            console.print(
                f"  GPU R({s},{t}) n={n}: best={exact_tot} ({exact_r},{exact_b}) | "
                f"{stats['evals_per_s']/1e6:.2f}M evals/s | {res.elapsed_s:.2f}s"
            )
    cycle1_data = {"gpu_runs": gpu_runs, "new_verified_witnesses": cycle1_witnesses}
    rev1 = review_cycle_1(cycle1_data)
    console.print("[yellow]Review 1:[/yellow]", rev1["findings"])

    # =========================================================================
    # CYCLE 2: Symmetry-Broken CEGAR-SAT & Deep LNS Endgame Repair
    # =========================================================================
    console.print("[bold cyan]=== CYCLE 2: Symmetry-Broken CEGAR-SAT & Deep LNS ===[/bold cyan]")
    sym_specs_raw = [
        (3, 10, 3, 13, 20.0),
        (3, 10, 2, 20, 15.0),
        (3, 10, 4, 10, 20.0),
        (3, 10, 5, 8, 20.0),
        (3, 11, 2, 23, 20.0),
        (3, 11, 2, 24, 20.0),
        (3, 12, 2, 26, 20.0),
        (3, 12, 4, 13, 20.0),
        (4, 6, 2, 17, 20.0),
        (4, 6, 5, 7, 20.0),
        (4, 6, 3, 12, 20.0),
        (4, 6, 4, 9, 20.0),
        (5, 5, 2, 21, 20.0),
        (5, 5, 3, 14, 20.0),
    ]
    cegar_payloads = []
    for s, t, b, m, tlim in sym_specs_raw:
        lp = analyze_degree_polytope(s, t, b * m)
        cegar_payloads.append(
            {
                "s": s,
                "t": t,
                "b": b,
                "m": m,
                "d_min": lp.d_min,
                "d_max": lp.d_max,
                "max_iters": 30000,
                "time_limit_s": tlim,
                "symmetry_break": True,
            }
        )
    cegar_out = run_parallel_cegar_suite(cegar_payloads, workers=10)
    cegar_c2: List[Dict[str, Any]] = []
    for res in cegar_out:
        cegar_c2.append(
            {
                "s": res.s,
                "t": res.t,
                "b": res.b,
                "m": res.m,
                "n": res.n,
                "status": res.status,
                "iterations": res.iterations,
                "clauses_added": res.clauses_added,
                "elapsed_s": res.elapsed_s,
                "verified": res.verified,
            }
        )
        if res.status == "SAT" and res.witness is not None and res.verified:
            _save_verified_witness(res.witness, res.s, res.t, f"cycle2_sym_cegar_{res.b}x{res.m}")
        console.print(f"  Sym-CEGAR R({res.s},{res.t}) {res.b}x{res.m}={res.n}: {res.status} ({res.iterations} iters, {res.elapsed_s:.2f}s)")

    lns_portfolio_rows: List[Dict[str, Any]] = []
    for s, t, n, shapes in [(3, 10, 39, [(3, 13)]), (3, 10, 40, [(4, 10), (5, 8)]), (3, 11, 46, [(2, 23)]), (4, 6, 34, [(2, 17)])]:
        near_p = WITNESSES_DIR / f"near_R_{s}_{t}_n{n}.json"
        if near_p.exists():
            ng, _ = BitGraph.load_json(near_p)
            lns_res = lns_cegar_repair(ng, s=s, t=t, free_budget=140, trials=12, time_limit_s=10.0, seed=31000 + n)
            if lns_res.solved and lns_res.verified:
                _save_verified_witness(lns_res.best_graph, s, t, "cycle2_deep_lns")
                lns_portfolio_rows.append({"s": s, "t": t, "n": n, "solved": True, "min_conflicts": 0, "mode": "deep_lns", "elapsed_s": lns_res.elapsed_s})
                console.print(f"  Deep LNS SOLVED R({s},{t}) n={n}!!")
                continue
        # Otherwise run 12-worker parallel portfolio for 14s
        base_p = WITNESSES_DIR / f"R_{s}_{t}_n{n-1}.json"
        bg = BitGraph.load_json(base_p)[0] if base_p.exists() else None
        ng = BitGraph.load_json(near_p)[0] if near_p.exists() else None
        lp = analyze_degree_polytope(s, t, n)
        pres, pmode = run_parallel_target_attack(
            s, t, n, lp.d_min, lp.d_max, shapes, bg, ng, genome, workers=12, time_limit_s=14.0, seed_base=32000 + n
        )
        er = count_all_cliques(pres.best_graph.adj_r, n, s)
        eb = count_all_cliques(pres.best_graph.adj_b, n, t)
        etot = er + eb
        if pres.solved and pres.verified:
            _save_verified_witness(pres.best_graph, s, t, f"cycle2_{pmode}")
        else:
            prev_tot = None
            if near_p.exists():
                pg, _ = BitGraph.load_json(near_p)
                prev_tot = count_all_cliques(pg.adj_r, n, s) + count_all_cliques(pg.adj_b, n, t)
            if prev_tot is None or etot <= prev_tot:
                pres.best_graph.save_json(
                    near_p,
                    metadata={"s": s, "t": t, "n": n, "min_conflicts": etot, "min_red_cliques": er, "min_blue_cliques": eb, "verified": False, "mode": f"cycle2_{pmode}"},
                )
        lns_portfolio_rows.append({"s": s, "t": t, "n": n, "solved": pres.solved, "min_conflicts": etot, "min_red": er, "min_blue": eb, "mode": pmode, "elapsed_s": pres.elapsed_s})
        console.print(f"  Portfolio R({s},{t}) n={n}: best={etot} ({er},{eb}) via {pmode} ({pres.elapsed_s:.2f}s)")

    cycle2_data = {"cegar_suite": cegar_c2, "lns_and_portfolio": lns_portfolio_rows}
    rev2 = review_cycle_2(cycle2_data)
    console.print("[yellow]Review 2:[/yellow]", rev2["findings"])

    # =========================================================================
    # CYCLE 3: Nearly Classical R(K_4 - e, K_t) = R(J_4, K_t) Dual Engine
    # =========================================================================
    console.print("[bold cyan]=== CYCLE 3: Nearly Classical R(K_4 - e, K_t) Engine ===[/bold cyan]")
    j4_bench_rows: List[Dict[str, Any]] = []
    for t_val, n_val, shapes in [(3, 6, [(1, 6)]), (4, 10, [(2, 5)]), (5, 15, [(3, 5)]), (6, 20, [(2, 10)]), (7, 27, [(3, 9)])]:
        solved_g: Optional[BitGraph] = None
        method = ""
        for b, m in shapes:
            cres = solve_j4_polycirculant_cegar(t_val, b, m, max_iters=6000, time_limit_s=6.0)
            if cres.status == "SAT" and cres.witness is not None and cres.verified:
                solved_g = cres.witness
                method = f"j4_cegar_{b}x{m}"
                break
        if solved_g is None:
            tres = j4_tabu_search(t_val, n_val, max_steps=6000, time_limit_s=8.0, seed=400 + t_val)
            if tres.solved and tres.verified:
                solved_g = tres.best_graph
                method = "j4_tabu"
        verified_flag = False
        if solved_g is not None:
            ver = verify_j4_witness(solved_g, t_val)
            verified_flag = ver.passed
            if verified_flag:
                jpath = WITNESSES_DIR / f"J4_K{t_val}_n{n_val}.json"
                solved_g.save_json(
                    jpath,
                    metadata={"graph_H": "K4-e", "t": t_val, "n": n_val, "proves_lower_bound": n_val + 1, "source": method, "verified": True},
                )
        j4_bench_rows.append({"t": t_val, "n": n_val, "ds1_bounds": list(J4_BOUNDS[t_val]), "verified": verified_flag, "method": method})
        console.print(f"  Benchmark R(J4, K{t_val}) n={n_val}: verified={verified_flag} ({method})")

    j4_frontier_rows: List[Dict[str, Any]] = []
    for t_val, b, m, tlim in [(8, 1, 35, 6.0), (8, 5, 7, 10.0), (8, 1, 36, 6.0), (8, 2, 18, 10.0), (8, 3, 12, 10.0), (8, 4, 9, 10.0), (8, 1, 37, 6.0), (9, 1, 43, 6.0), (9, 1, 44, 6.0)]:
        cres = solve_j4_polycirculant_cegar(t_val, b, m, max_iters=10000, time_limit_s=tlim)
        if cres.status == "SAT" and cres.witness is not None and cres.verified:
            jpath = WITNESSES_DIR / f"J4_K{t_val}_n{b*m}.json"
            cres.witness.save_json(
                jpath,
                metadata={"graph_H": "K4-e", "t": t_val, "n": b * m, "proves_lower_bound": b * m + 1, "source": f"j4_cegar_{b}x{m}", "verified": True},
            )
        j4_frontier_rows.append(
            {"t": t_val, "b": b, "m": m, "n": b * m, "status": cres.status, "iterations": cres.iterations, "elapsed_s": cres.elapsed_s, "solved": cres.status == "SAT", "verified": cres.verified}
        )
        console.print(f"  Frontier J4-CEGAR R(J4, K{t_val}) {b}x{m}={b*m}: {cres.status} ({cres.iterations} iters, {cres.elapsed_s:.2f}s)")

    # Unconstrained tabu probe on R(J4, K8) n=35 and n=36
    for t_val, n_val in [(8, 35), (8, 36)]:
        tres = j4_tabu_search(t_val, n_val, max_steps=8000, time_limit_s=10.0, seed=5000 + n_val)
        er = count_red_j4(tres.best_graph)
        eb = count_all_cliques(tres.best_graph.adj_b, n_val, t_val)
        if tres.solved and tres.verified:
            jpath = WITNESSES_DIR / f"J4_K{t_val}_n{n_val}.json"
            tres.best_graph.save_json(jpath, metadata={"graph_H": "K4-e", "t": t_val, "n": n_val, "proves_lower_bound": n_val + 1, "source": "j4_tabu", "verified": True})
        else:
            near_jp = WITNESSES_DIR / f"near_J4_K{t_val}_n{n_val}.json"
            tres.best_graph.save_json(near_jp, metadata={"graph_H": "K4-e", "t": t_val, "n": n_val, "min_conflicts": er + eb, "min_red_j4": er, "min_blue": eb, "verified": False})
        j4_frontier_rows.append({"t": t_val, "b": 0, "m": n_val, "n": n_val, "status": "SAT" if tres.solved else "NEAR", "min_conflicts": er + eb, "min_red_j4": er, "min_blue": eb, "elapsed_s": tres.elapsed_s, "solved": tres.solved, "verified": tres.verified})
        console.print(f"  Frontier J4-Tabu R(J4, K{t_val}) n={n_val}: solved={tres.solved} conflicts={er+eb} ({er} J4, {eb} B)")

    cycle3_data = {"j4_benchmarks": j4_bench_rows, "j4_frontier": j4_frontier_rows}
    rev3 = review_cycle_3(cycle3_data)
    console.print("[yellow]Review 3:[/yellow]", rev3["findings"])

    reviews = [rev1, rev2, rev3]
    (RESULTS_DIR / "cycle_reviews.json").write_text(json.dumps(reviews, indent=2), encoding="utf-8")
    (RESULTS_DIR / "autoresearch_summary.json").write_text(
        json.dumps({"cycle1": cycle1_data, "cycle2": cycle2_data, "cycle3": cycle3_data}, indent=2),
        encoding="utf-8",
    )
    console.print("[green]Saved autoresearch_summary.json and cycle_reviews.json[/green]")
    return 0


def cmd_cycle4() -> int:
    """Cycle 4: GPU elitist multi-edge basin escape on R(4,6) and pre-encoded R(J_4, K_8) CEGAR."""
    import random as _py_random

    RESULTS_DIR.mkdir(parents=True, exist_ok=True)
    WITNESSES_DIR.mkdir(parents=True, exist_ok=True)
    genome_path = RESULTS_DIR / "evolved_genome.json"
    genome = SearchGenome.load_json(genome_path) if genome_path.exists() else SearchGenome()

    console.print("[bold cyan]=== CYCLE 4A: GPU PTX Elitist Multi-Edge Basin Escape on R(4,6) ===[/bold cyan]")
    gpu_escape_runs: List[Dict[str, Any]] = []
    cycle4_witnesses: List[str] = []
    if gpu_is_available():
        for s, t, n in [(4, 6, 34), (4, 6, 35), (4, 6, 36)]:
            lp = analyze_degree_polytope(s, t, n)
            seeds: List[BitGraph] = []
            near_p = WITNESSES_DIR / f"near_R_{s}_{t}_n{n}.json"
            if near_p.exists():
                ng, _ = BitGraph.load_json(near_p)
                seeds.append(ng)
            for iso_p in sorted(WITNESSES_DIR.glob(f"R_{s}_{t}_n{n}*.json")):
                wg, _ = BitGraph.load_json(iso_p)
                seeds.append(wg)

            res, stats = gpu_batched_tabu_search(
                s=s,
                t=t,
                n=n,
                batch_size=64,
                d_min=lp.d_min,
                d_max=lp.d_max,
                initial_graphs=seeds if seeds else None,
                genome=genome,
                max_steps=6500,
                time_limit_s=18.0,
                seed=40000 + n * 10 + s,
            )
            exact_r = count_all_cliques(res.best_graph.adj_r, n, s)
            exact_b = count_all_cliques(res.best_graph.adj_b, n, t)
            exact_tot = exact_r + exact_b

            if res.solved and res.verified:
                wp = _save_verified_witness(res.best_graph, s, t, "cycle4_gpu_escape")
                cycle4_witnesses.append(wp.name)
            else:
                prev_tot = None
                if near_p.exists():
                    prev_g, _ = BitGraph.load_json(near_p)
                    prev_tot = count_all_cliques(prev_g.adj_r, n, s) + count_all_cliques(prev_g.adj_b, n, t)
                if prev_tot is None or exact_tot <= prev_tot:
                    res.best_graph.save_json(
                        near_p,
                        metadata={
                            "s": s,
                            "t": t,
                            "n": n,
                            "min_conflicts": exact_tot,
                            "min_red_cliques": exact_r,
                            "min_blue_cliques": exact_b,
                            "verified": False,
                            "mode": "cycle4_gpu_escape",
                        },
                    )
                for dtup, sg in project_witness_by_deletion(res.best_graph, s, t, max_drop=1):
                    fp = invariant_fingerprint(sg)
                    existing_fps = {
                        invariant_fingerprint(BitGraph.load_json(ep)[0])
                        for ep in WITNESSES_DIR.glob(f"R_{s}_{t}_n{sg.n}*.json")
                    }
                    if fp not in existing_fps:
                        next_idx = len(existing_fps) + 1
                        new_p = WITNESSES_DIR / f"R_{s}_{t}_n{sg.n}_iso{next_idx}.json"
                        sg.save_json(
                            new_p,
                            metadata={
                                "s": s,
                                "t": t,
                                "n": sg.n,
                                "proves_lower_bound": sg.n + 1,
                                "source": f"cycle4_gpu_proj_from_n{n}_drop_{list(dtup)}",
                                "isomorphism_class": next_idx,
                                "verified": True,
                            },
                        )
                        cycle4_witnesses.append(new_p.name)

            gpu_escape_runs.append(
                {
                    "s": s,
                    "t": t,
                    "n": n,
                    "solved": res.solved,
                    "min_conflicts": exact_tot,
                    "min_red": exact_r,
                    "min_blue": exact_b,
                    "steps": res.steps_taken,
                    "elapsed_s": res.elapsed_s,
                    "edge_evals": stats["edge_evals"],
                    "evals_per_s": stats["evals_per_s"],
                }
            )
            console.print(
                f"  Cycle 4 GPU R({s},{t}) n={n}: best={exact_tot} ({exact_r}R,{exact_b}B) "
                f"| {stats['evals_per_s']/1e6:.2f}M evals/s ({res.elapsed_s:.2f}s)"
            )
    else:
        console.print("[red]CUDA GPU unavailable; skipping Cycle 4A.[/red]")

    console.print("[bold cyan]=== CYCLE 4B: Pre-Encoded R(J_4, K_8) Polycirculant CEGAR ===[/bold cyan]")
    j4_k8_rows: List[Dict[str, Any]] = []
    for t_val, b, m, tlim in [(8, 5, 7, 16.0), (8, 7, 5, 16.0), (8, 3, 12, 16.0), (8, 4, 9, 16.0), (8, 6, 6, 16.0)]:
        cres = solve_j4_polycirculant_cegar(t_val, b, m, max_iters=12000, time_limit_s=tlim)
        if cres.status == "SAT" and cres.witness is not None and cres.verified:
            jpath = WITNESSES_DIR / f"J4_K{t_val}_n{b*m}.json"
            cres.witness.save_json(
                jpath,
                metadata={
                    "graph_H": "K4-e",
                    "t": t_val,
                    "n": b * m,
                    "proves_lower_bound": b * m + 1,
                    "source": f"cycle4_j4_cegar_{b}x{m}",
                    "verified": True,
                },
            )
            cycle4_witnesses.append(jpath.name)
        j4_k8_rows.append(
            {
                "t": t_val,
                "b": b,
                "m": m,
                "n": b * m,
                "status": cres.status,
                "iterations": cres.iterations,
                "elapsed_s": cres.elapsed_s,
                "solved": cres.status == "SAT",
                "verified": cres.verified,
            }
        )
        console.print(f"  Pre-encoded R(J4, K{t_val}) {b}x{m}={b*m}: {cres.status} ({cres.iterations} iters, {cres.elapsed_s:.2f}s)")

    # If n=35 solved (or warm-start from near_J4_K8_n36), run seed-extension j4_tabu_search at n=36
    j35_path = WITNESSES_DIR / "J4_K8_n35.json"
    j36_path = WITNESSES_DIR / "J4_K8_n36.json"
    near_j36 = WITNESSES_DIR / "near_J4_K8_n36.json"
    if not j36_path.exists():
        seed36: Optional[BitGraph] = None
        seed_mode = "cold"
        if j35_path.exists():
            g35, _ = BitGraph.load_json(j35_path)
            seed36 = BitGraph(36, [g35.adj_r[u] for u in range(35)] + [0])
            prng = _py_random.Random(4036)
            verts35 = list(range(35))
            prng.shuffle(verts35)
            for u in verts35:
                if (seed36.adj_r[35] & seed36.adj_r[u]).bit_count() == 0 and prng.random() < 0.35:
                    seed36.set_red(35, u)
            seed_mode = "seed_ext_n35"
        elif near_j36.exists():
            seed36, _ = BitGraph.load_json(near_j36)
            seed_mode = "warm_near_n36"

        tres = j4_tabu_search(8, 36, initial_graph=seed36, max_steps=10000, time_limit_s=12.0, seed=4036)
        er = count_red_j4(tres.best_graph)
        eb = count_all_cliques(tres.best_graph.adj_b, 36, 8)
        if tres.solved and tres.verified:
            tres.best_graph.save_json(
                j36_path,
                metadata={"graph_H": "K4-e", "t": 8, "n": 36, "proves_lower_bound": 37, "source": f"cycle4_j4_tabu_{seed_mode}", "verified": True},
            )
            cycle4_witnesses.append(j36_path.name)
        else:
            prev_j = None
            if near_j36.exists():
                pg, _ = BitGraph.load_json(near_j36)
                prev_j = count_red_j4(pg) + count_all_cliques(pg.adj_b, 36, 8)
            if prev_j is None or (er + eb) <= prev_j:
                tres.best_graph.save_json(
                    near_j36,
                    metadata={"graph_H": "K4-e", "t": 8, "n": 36, "min_conflicts": er + eb, "min_red_j4": er, "min_blue": eb, "verified": False, "mode": f"cycle4_{seed_mode}"},
                )
        j4_k8_rows.append(
            {
                "t": 8,
                "b": 0,
                "m": 36,
                "n": 36,
                "status": "SAT" if tres.solved else "NEAR",
                "min_conflicts": er + eb,
                "min_red_j4": er,
                "min_blue": eb,
                "elapsed_s": tres.elapsed_s,
                "solved": tres.solved,
                "verified": tres.verified,
                "seed_mode": seed_mode,
            }
        )
        console.print(f"  Cycle 4 J4-Tabu R(J4, K8) n=36 ({seed_mode}): solved={tres.solved} conflicts={er+eb} ({er} J4, {eb} B)")

    cycle4_data = {
        "gpu_escape_runs": gpu_escape_runs,
        "j4_k8_attacks": j4_k8_rows,
        "new_verified_witnesses": cycle4_witnesses,
    }
    rev4 = review_cycle_4(cycle4_data)
    console.print("[yellow]Review 4:[/yellow]", rev4["findings"])

    summary_path = RESULTS_DIR / "autoresearch_summary.json"
    summary = json.loads(summary_path.read_text(encoding="utf-8")) if summary_path.exists() else {}
    summary["cycle4"] = cycle4_data
    summary_path.write_text(json.dumps(summary, indent=2), encoding="utf-8")

    reviews_path = RESULTS_DIR / "cycle_reviews.json"
    reviews = json.loads(reviews_path.read_text(encoding="utf-8")) if reviews_path.exists() else []
    reviews = [r for r in reviews if r.get("cycle") != 4]
    reviews.append(rev4)
    reviews_path.write_text(json.dumps(reviews, indent=2), encoding="utf-8")
    console.print("[green]Updated autoresearch_summary.json and cycle_reviews.json with Cycle 4.[/green]")
    return 0


def cmd_verify(witness_path: str, s: Optional[int], t: Optional[int]) -> int:
    graph, meta = BitGraph.load_json(witness_path)
    rs = s if s is not None else int(meta["s"])
    rt = t if t is not None else int(meta["t"])
    res = verify_witness(graph, rs, rt)
    color = "green" if res.passed else "red"
    console.print(
        f"[{color}]Verify {witness_path}: R({rs},{rt}) n={res.n} | "
        f"passed={res.passed} | bitmask_ok={res.bitmask_ok} (R={res.red_cliques_found}, B={res.blue_cliques_found}) | "
        f"sat_ok={res.sat_ok} | {res.elapsed_s:.4f}s[/{color}]"
    )
    return 0 if res.passed else 1


def main(argv: Optional[List[str]] = None) -> int:
    parser = argparse.ArgumentParser(prog="ramsey-lab", description="Dual-sided small Ramsey bounds testbed")
    sub = parser.add_subparsers(dest="command", required=True)
    sub.add_parser("benchmark", help="Run upper-bound and lower-bound classical benchmark ladder")
    sub.add_parser("evolve", help="Evolve SearchGenome hyperparameters on benchmark tasks")
    sub.add_parser("attack", help="Run dual-sided frontier attack on R(3,10), R(3,11), R(4,6), R(5,5)")
    sub.add_parser("campaign", help="Run Phase 2 multi-core portfolio + LNS-SAT + Z3 bootstrap campaign")
    sub.add_parser("push", help="Run Phase 3 overshoot projection, parallel CEGAR suite, and deep frontier push")
    sub.add_parser("autoresearch", help="Run 3-cycle Review-Improve-Verify research campaign (GPU + Sym-CEGAR + J4)")
    sub.add_parser("cycle4", help="Run Cycle 4 GPU elitist basin escape + pre-encoded R(J4, K8) CEGAR")
    sub.add_parser("paper", help="Generate offline academic PDF report from verified JSON results")
    vp = sub.add_parser("verify", help="Independently verify a witness JSON file")
    vp.add_argument("witness", help="Path to witness JSON")
    vp.add_argument("--s", type=int, default=None, help="Red clique size s")
    vp.add_argument("--t", type=int, default=None, help="Blue clique size t")

    args = parser.parse_args(argv)
    if args.command == "benchmark":
        return cmd_benchmark()
    if args.command == "evolve":
        return cmd_evolve()
    if args.command == "attack":
        return cmd_attack()
    if args.command == "campaign":
        return cmd_campaign()
    if args.command == "push":
        return cmd_push()
    if args.command == "autoresearch":
        return cmd_autoresearch()
    if args.command == "cycle4":
        return cmd_cycle4()
    if args.command == "paper":
        pdf_path = generate_pdf_report()
        console.print(f"[green]Generated PDF report: {pdf_path}[/green]")
        return 0
    if args.command == "verify":
        return cmd_verify(args.witness, args.s, args.t)
    return 2


if __name__ == "__main__":
    raise SystemExit(main())
