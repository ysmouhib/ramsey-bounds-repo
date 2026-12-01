"""Multi-core parallel portfolio orchestrator (Windows spawn-safe top-level workers)."""

from __future__ import annotations

import time
from concurrent.futures import ProcessPoolExecutor, as_completed
from typing import Any, Dict, List, Optional, Sequence, Tuple

from ramsey_lab.bitgraph import BitGraph
from ramsey_lab.lower_bounds.genome import SearchGenome
from ramsey_lab.lower_bounds.lns_sat import lns_cegar_repair
from ramsey_lab.lower_bounds.local_search import (
    SearchResult,
    conflict_repair_tabu_search,
    polycirculant_tabu_search,
    seed_extension_attack,
    triangle_free_swap_search,
)
from ramsey_lab.lower_bounds.projection import (
    best_reduced_subgraph,
    project_witness_by_deletion,
)


def _worker_poly_release(task: Dict[str, Any]) -> Dict[str, Any]:
    """Top-level picklable worker: polycirculant search -> unconstrained release -> LNS-SAT."""
    s = int(task["s"])
    t = int(task["t"])
    n = int(task["n"])
    b = int(task["b"])
    m = int(task["m"])
    d_min = task["d_min"]
    d_max = task["d_max"]
    tlim = float(task["time_limit_s"])
    seed = int(task["seed"])
    use_swap = bool(task.get("use_swap", s == 3))
    genome = SearchGenome.from_dict(task["genome"])

    t0 = time.perf_counter()
    poly_res = polycirculant_tabu_search(
        s=s,
        t=t,
        b=b,
        m=m,
        d_min=d_min,
        d_max=d_max,
        genome=genome,
        max_steps=3500,
        time_limit_s=tlim * 0.35,
        seed=seed,
    )
    if poly_res.solved and poly_res.verified:
        return {
            "solved": True,
            "verified": True,
            "min_conflicts": 0,
            "min_red": 0,
            "min_blue": 0,
            "steps_taken": poly_res.steps_taken,
            "elapsed_s": time.perf_counter() - t0,
            "graph_dict": poly_res.best_graph.to_dict(),
            "mode": f"poly_{b}x{m}",
        }

    rem_repair = max(0.5, tlim * 0.50)
    if s == 3 and use_swap:
        rep_res = triangle_free_swap_search(
            t=t,
            n=n,
            initial_graph=poly_res.best_graph,
            d_min=d_min,
            d_max=d_max,
            genome=genome,
            max_steps=14000,
            time_limit_s=rem_repair,
            seed=seed + 101,
        )
        mode_tag = f"poly_swap_{b}x{m}"
    else:
        rep_res = conflict_repair_tabu_search(
            s=s,
            t=t,
            n=n,
            initial_graph=poly_res.best_graph,
            d_min=d_min,
            d_max=d_max,
            genome=genome,
            max_steps=14000,
            time_limit_s=rem_repair,
            seed=seed + 101,
        )
        mode_tag = f"poly_relax_{b}x{m}"

    best_res = rep_res
    if not best_res.solved and 1 <= best_res.min_conflicts <= 32:
        rem_lns = max(0.3, tlim - (time.perf_counter() - t0))
        lns_res = lns_cegar_repair(
            best_res.best_graph,
            s=s,
            t=t,
            free_budget=150,
            trials=10,
            time_limit_s=rem_lns,
            seed=seed + 202,
        )
        if lns_res.solved and lns_res.verified:
            best_res = lns_res

    return {
        "solved": best_res.solved,
        "verified": best_res.verified,
        "min_conflicts": best_res.min_conflicts,
        "min_red": best_res.min_red_cliques,
        "min_blue": best_res.min_blue_cliques,
        "steps_taken": poly_res.steps_taken + best_res.steps_taken,
        "elapsed_s": time.perf_counter() - t0,
        "graph_dict": best_res.best_graph.to_dict(),
        "mode": mode_tag,
    }


def _worker_seed_ext(task: Dict[str, Any]) -> Dict[str, Any]:
    """Top-level picklable worker: seed extension from (n-1) witness -> LNS-SAT endgame."""
    s = int(task["s"])
    t = int(task["t"])
    d_min = task["d_min"]
    d_max = task["d_max"]
    tlim = float(task["time_limit_s"])
    seed = int(task["seed"])
    use_swap = bool(task.get("use_swap", s == 3))
    genome = SearchGenome.from_dict(task["genome"])
    base_graph = BitGraph.from_dict(task["base_graph"])

    t0 = time.perf_counter()
    res = seed_extension_attack(
        base_witness=base_graph,
        s=s,
        t=t,
        d_min=d_min,
        d_max=d_max,
        genome=genome,
        max_steps=14000,
        time_limit_s=tlim * 0.82,
        seed=seed,
        prefer_swap=use_swap,
    )
    if not res.solved and 1 <= res.min_conflicts <= 32:
        rem_lns = max(0.3, tlim - (time.perf_counter() - t0))
        lns_res = lns_cegar_repair(
            res.best_graph,
            s=s,
            t=t,
            free_budget=150,
            trials=10,
            time_limit_s=rem_lns,
            seed=seed + 303,
        )
        if lns_res.solved and lns_res.verified:
            res = lns_res

    return {
        "solved": res.solved,
        "verified": res.verified,
        "min_conflicts": res.min_conflicts,
        "min_red": res.min_red_cliques,
        "min_blue": res.min_blue_cliques,
        "steps_taken": res.steps_taken,
        "elapsed_s": time.perf_counter() - t0,
        "graph_dict": res.best_graph.to_dict(),
        "mode": "seed_ext_swap" if (s == 3 and use_swap) else "seed_ext_relax",
    }


def _worker_near_repair(task: Dict[str, Any]) -> Dict[str, Any]:
    """Top-level picklable worker: continue from an existing near-witness -> LNS-SAT."""
    s = int(task["s"])
    t = int(task["t"])
    n = int(task["n"])
    d_min = task["d_min"]
    d_max = task["d_max"]
    tlim = float(task["time_limit_s"])
    seed = int(task["seed"])
    use_swap = bool(task.get("use_swap", s == 3))
    genome = SearchGenome.from_dict(task["genome"])
    near_graph = BitGraph.from_dict(task["near_graph"])

    t0 = time.perf_counter()
    if s == 3 and use_swap:
        res = triangle_free_swap_search(
            t=t,
            n=n,
            initial_graph=near_graph,
            d_min=d_min,
            d_max=d_max,
            genome=genome,
            max_steps=16000,
            time_limit_s=tlim * 0.80,
            seed=seed,
        )
        mode_tag = "near_swap"
    else:
        res = conflict_repair_tabu_search(
            s=s,
            t=t,
            n=n,
            initial_graph=near_graph,
            d_min=d_min,
            d_max=d_max,
            genome=genome,
            max_steps=16000,
            time_limit_s=tlim * 0.80,
            seed=seed,
        )
        mode_tag = "near_relax"

    if not res.solved and 1 <= res.min_conflicts <= 32:
        rem_lns = max(0.3, tlim - (time.perf_counter() - t0))
        lns_res = lns_cegar_repair(
            res.best_graph,
            s=s,
            t=t,
            free_budget=160,
            trials=12,
            time_limit_s=rem_lns,
            seed=seed + 404,
        )
        if lns_res.solved and lns_res.verified:
            res = lns_res

    return {
        "solved": res.solved,
        "verified": res.verified,
        "min_conflicts": res.min_conflicts,
        "min_red": res.min_red_cliques,
        "min_blue": res.min_blue_cliques,
        "steps_taken": res.steps_taken,
        "elapsed_s": time.perf_counter() - t0,
        "graph_dict": res.best_graph.to_dict(),
        "mode": mode_tag,
    }


def _worker_overshoot_project(task: Dict[str, Any]) -> Dict[str, Any]:
    """Top-level picklable worker: search on (n+1) circulant -> project down to n."""
    s = int(task["s"])
    t = int(task["t"])
    n = int(task["n"])
    n_plus = n + 1
    d_min = task["d_min"]
    d_max = task["d_max"]
    tlim = float(task["time_limit_s"])
    seed = int(task["seed"])
    genome = SearchGenome.from_dict(task["genome"])

    t0 = time.perf_counter()
    poly_res = polycirculant_tabu_search(
        s=s,
        t=t,
        b=1,
        m=n_plus,
        d_min=d_min,
        d_max=(d_max + 1) if d_max is not None else None,
        genome=genome,
        max_steps=3000,
        time_limit_s=tlim * 0.40,
        seed=seed,
    )
    over_rep = conflict_repair_tabu_search(
        s=s,
        t=t,
        n=n_plus,
        initial_graph=poly_res.best_graph,
        d_min=d_min,
        d_max=(d_max + 1) if d_max is not None else None,
        genome=genome,
        max_steps=6000,
        time_limit_s=tlim * 0.25,
        seed=seed + 55,
    )
    projs = project_witness_by_deletion(over_rep.best_graph, s, t, max_drop=1)
    if projs:
        _, sub_g = projs[0]
        return {
            "solved": True,
            "verified": True,
            "min_conflicts": 0,
            "min_red": 0,
            "min_blue": 0,
            "steps_taken": poly_res.steps_taken + over_rep.steps_taken,
            "elapsed_s": time.perf_counter() - t0,
            "graph_dict": sub_g.to_dict(),
            "mode": f"overshoot_1x{n_plus}",
        }

    reduced = best_reduced_subgraph(over_rep.best_graph, s, t)
    rem_t = max(0.3, tlim - (time.perf_counter() - t0))
    fin = conflict_repair_tabu_search(
        s=s,
        t=t,
        n=n,
        initial_graph=reduced,
        d_min=d_min,
        d_max=d_max,
        genome=genome,
        max_steps=8000,
        time_limit_s=rem_t * 0.75,
        seed=seed + 77,
    )
    if not fin.solved and 1 <= fin.min_conflicts <= 32:
        rem_lns = max(0.2, tlim - (time.perf_counter() - t0))
        lns = lns_cegar_repair(fin.best_graph, s=s, t=t, free_budget=150, trials=8, time_limit_s=rem_lns, seed=seed + 88)
        if lns.solved and lns.verified:
            fin = lns

    return {
        "solved": fin.solved,
        "verified": fin.verified,
        "min_conflicts": fin.min_conflicts,
        "min_red": fin.min_red_cliques,
        "min_blue": fin.min_blue_cliques,
        "steps_taken": poly_res.steps_taken + over_rep.steps_taken + fin.steps_taken,
        "elapsed_s": time.perf_counter() - t0,
        "graph_dict": fin.best_graph.to_dict(),
        "mode": f"overshoot_drop_{n_plus}",
    }


def run_parallel_target_attack(
    s: int,
    t: int,
    n: int,
    d_min: Optional[int],
    d_max: Optional[int],
    poly_shapes: Sequence[Tuple[int, int]],
    base_witness: Optional[BitGraph],
    near_witness: Optional[BitGraph],
    genome: SearchGenome,
    workers: int = 12,
    time_limit_s: float = 18.0,
    seed_base: int = 7000,
    enable_overshoot: bool = True,
) -> Tuple[SearchResult, str]:
    """Run a multi-core portfolio across poly-release, seed-ext, near-repair, and overshoot."""
    t0 = time.perf_counter()
    balanced_genome = SearchGenome(
        w_red=2.8 if s == 3 else genome.w_red,
        w_deg=1.2,
        w_edge_conc=0.25,
        tabu_base=genome.tabu_base,
        tabu_jitter=genome.tabu_jitter,
        prep_move_prob=0.15,
        plateau_patience=140,
        poly_warmup_frac=genome.poly_warmup_frac,
        candidate_sample_size=max(72, genome.candidate_sample_size),
    )

    shapes = [sh for sh in poly_shapes if sh[0] * sh[1] == n]
    if not shapes:
        shapes = [(1, n)]

    tasks: List[Tuple[Any, Dict[str, Any]]] = []
    for wid in range(workers):
        seed = seed_base + wid * 41
        use_swap = (wid % 2 == 0) if s == 3 else False
        g_dict = (genome if (use_swap or s > 3) else balanced_genome).to_dict()

        if enable_overshoot and wid in (workers - 2, workers - 1):
            tasks.append(
                (
                    _worker_overshoot_project,
                    {
                        "s": s,
                        "t": t,
                        "n": n,
                        "d_min": d_min,
                        "d_max": d_max,
                        "time_limit_s": time_limit_s,
                        "seed": seed,
                        "genome": balanced_genome.to_dict(),
                    },
                )
            )
        elif near_witness is not None and wid % 3 == 0:
            tasks.append(
                (
                    _worker_near_repair,
                    {
                        "s": s,
                        "t": t,
                        "n": n,
                        "d_min": d_min,
                        "d_max": d_max,
                        "time_limit_s": time_limit_s,
                        "seed": seed,
                        "use_swap": use_swap,
                        "genome": g_dict,
                        "near_graph": near_witness.to_dict(),
                    },
                )
            )
        elif base_witness is not None and wid % 3 == 1:
            tasks.append(
                (
                    _worker_seed_ext,
                    {
                        "s": s,
                        "t": t,
                        "d_min": d_min,
                        "d_max": d_max,
                        "time_limit_s": time_limit_s,
                        "seed": seed,
                        "use_swap": use_swap,
                        "genome": g_dict,
                        "base_graph": base_witness.to_dict(),
                    },
                )
            )
        else:
            b, m = shapes[wid % len(shapes)]
            tasks.append(
                (
                    _worker_poly_release,
                    {
                        "s": s,
                        "t": t,
                        "n": n,
                        "b": b,
                        "m": m,
                        "d_min": d_min,
                        "d_max": d_max,
                        "time_limit_s": time_limit_s,
                        "seed": seed,
                        "use_swap": use_swap,
                        "genome": g_dict,
                    },
                )
            )

    best_out: Optional[Dict[str, Any]] = None
    with ProcessPoolExecutor(max_workers=workers) as ex:
        futs = [ex.submit(fn, arg) for fn, arg in tasks]
        for fut in as_completed(futs):
            out = fut.result()
            if out["solved"] and out["verified"]:
                best_out = out
                for rem in futs:
                    rem.cancel()
                break
            if best_out is None or out["min_conflicts"] < best_out["min_conflicts"]:
                best_out = out

    assert best_out is not None
    res = SearchResult(
        solved=bool(best_out["solved"]),
        verified=bool(best_out["verified"]),
        s=s,
        t=t,
        n=n,
        min_conflicts=int(best_out["min_conflicts"]),
        min_red_cliques=int(best_out["min_red"]),
        min_blue_cliques=int(best_out["min_blue"]),
        steps_taken=int(best_out["steps_taken"]),
        elapsed_s=time.perf_counter() - t0,
        best_graph=BitGraph.from_dict(best_out["graph_dict"]),
    )
    return res, str(best_out["mode"])
