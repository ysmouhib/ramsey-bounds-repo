"""(mu + lambda) evolutionary meta-optimizer for SearchGenome hyperparameters."""

from __future__ import annotations

import random
import time
from dataclasses import dataclass
from typing import Any, Dict, List, Tuple

from ramsey_lab.lower_bounds.genome import SearchGenome
from ramsey_lab.lower_bounds.local_search import (
    conflict_repair_tabu_search,
    polycirculant_tabu_search,
)
from ramsey_lab.upper_bounds.degree_lp import analyze_degree_polytope


@dataclass
class EvolutionReport:
    baseline_genome: SearchGenome
    champion_genome: SearchGenome
    baseline_fitness: Tuple[int, int, float]
    champion_fitness: Tuple[int, int, float]
    held_out_baseline: Tuple[int, int, float]
    held_out_champion: Tuple[int, int, float]
    generation_history: List[Dict[str, Any]]
    elapsed_s: float


def _evaluate_genome(
    genome: SearchGenome,
    tasks: List[Tuple[int, int, int, int, int]],
    seeds: Tuple[int, ...],
) -> Tuple[int, int, float]:
    """Evaluate genome across (s, t, n, d_min, d_max) tasks and seeds.

    Returns fitness tuple: (solved_count, -total_residual_conflicts, -mean_steps_on_solved).
    """
    solved = 0
    total_residual = 0
    solved_steps: List[int] = []

    for s, t, n, d_min, d_max in tasks:
        for seed in seeds:
            if s == 3 and n >= 20:
                warm_steps = int(round(800 * genome.poly_warmup_frac))
                poly = polycirculant_tabu_search(
                    s, t, 1, n, d_min=d_min, d_max=d_max, genome=genome, max_steps=max(40, warm_steps), time_limit_s=0.4, seed=seed
                )
                if poly.solved:
                    solved += 1
                    solved_steps.append(poly.steps_taken)
                    continue
                res = conflict_repair_tabu_search(
                    s, t, n, initial_graph=poly.best_graph, d_min=d_min, d_max=d_max, genome=genome, max_steps=700, time_limit_s=0.6, seed=seed + 100
                )
            else:
                res = conflict_repair_tabu_search(
                    s, t, n, d_min=d_min, d_max=d_max, genome=genome, max_steps=700, time_limit_s=0.5, seed=seed
                )
            if res.solved:
                solved += 1
                solved_steps.append(res.steps_taken)
            else:
                total_residual += res.min_conflicts

    mean_steps = sum(solved_steps) / len(solved_steps) if solved_steps else 9999.0
    return (solved, -total_residual, -mean_steps)


def run_evolution(
    mu: int = 4,
    lam: int = 6,
    generations: int = 4,
    seed: int = 2026,
) -> EvolutionReport:
    """Evolve SearchGenome using (mu + lambda) selection with baseline preservation."""
    t0 = time.perf_counter()
    rng = random.Random(seed)

    raw_targets = [(3, 6, 17), (4, 4, 17), (3, 7, 22), (4, 5, 24)]
    tasks: List[Tuple[int, int, int, int, int]] = []
    for s, t, n in raw_targets:
        lp = analyze_degree_polytope(s, t, n)
        d_min = lp.d_min if lp.d_min is not None else 0
        d_max = lp.d_max if lp.d_max is not None else n - 1
        tasks.append((s, t, n, d_min, d_max))

    train_seeds = (11, 22, 33)
    held_out_seeds = (101, 202, 303)

    baseline = SearchGenome()
    pop: List[SearchGenome] = [baseline] + [baseline.mutate(rng, sigma=0.35) for _ in range(mu - 1)]
    scored = [( _evaluate_genome(g, tasks, train_seeds), g ) for g in pop]
    scored.sort(key=lambda x: x[0], reverse=True)
    baseline_fitness = next(f for f, g in scored if g == baseline)

    history: List[Dict[str, Any]] = [
        {
            "generation": 0,
            "best_fitness": list(scored[0][0]),
            "baseline_fitness": list(baseline_fitness),
            "best_genome": scored[0][1].to_dict(),
        }
    ]

    for gen in range(1, generations + 1):
        parents = [g for _, g in scored[:mu]]
        offspring: List[SearchGenome] = []
        for idx in range(lam):
            p1 = parents[idx % len(parents)]
            if len(parents) >= 2 and rng.random() < 0.5:
                p2 = rng.choice(parents)
                child = p1.crossover(p2, rng).mutate(rng, sigma=0.25)
            else:
                child = p1.mutate(rng, sigma=0.25)
            offspring.append(child)

        cand_scored = list(scored[:mu])
        for child in offspring:
            cand_scored.append((_evaluate_genome(child, tasks, train_seeds), child))
        cand_scored.sort(key=lambda x: x[0], reverse=True)
        scored = cand_scored[:mu]

        history.append(
            {
                "generation": gen,
                "best_fitness": list(scored[0][0]),
                "best_genome": scored[0][1].to_dict(),
            }
        )

    champion = scored[0][1]
    champion_fitness = scored[0][0]
    held_out_base = _evaluate_genome(baseline, tasks, held_out_seeds)
    held_out_champ = _evaluate_genome(champion, tasks, held_out_seeds)

    return EvolutionReport(
        baseline_genome=baseline,
        champion_genome=champion,
        baseline_fitness=baseline_fitness,
        champion_fitness=champion_fitness,
        held_out_baseline=held_out_base,
        held_out_champion=held_out_champ,
        generation_history=history,
        elapsed_s=time.perf_counter() - t0,
    )
