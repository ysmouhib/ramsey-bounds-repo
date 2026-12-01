"""Crystalline-basin R(5,5) freezing curve, true M(5, N) multiplicity scaling (N=42..48),
M(4, 18) exact push, and G42/G43 crystal vs glassy-trap comparison."""

from __future__ import annotations

import json
import math
import random
import time
from pathlib import Path
from typing import Dict, List, Tuple

import numpy as np
from pysat.examples.rc2 import RC2
from pysat.formula import WCNF

from ramsey_lab.bitgraph import BitGraph, count_all_cliques, delta_conflicts_flip
from ramsey_lab.gpu_ptx import gpu_batched_tabu_search
from ramsey_lab.lower_bounds.genome import SearchGenome
from scripts.phase_transition_multiplicity import (
    exact_1vertex_extension_floor,
    free_edge_fraction,
    inspect_k5_overlap,
    list_cliques_of_size,
    quick_structural_metrics,
)

REPO_ROOT = Path(__file__).resolve().parents[1]
CERT_DIR = REPO_ROOT / "certificates"


def extend_graph_by_maxsat(g: BitGraph, k: int) -> Tuple[BitGraph, int]:
    """Attach 1 new vertex to g with the EXACT optimal edge assignment minimizing new monochromatic K_k."""
    red_km1 = list_cliques_of_size(g.adj_r, k - 1)
    blue_km1 = list_cliques_of_size(g.adj_b, k - 1)
    wcnf = WCNF()
    for clq in red_km1:
        wcnf.append([-(v + 1) for v in clq], weight=1)
    for clq in blue_km1:
        wcnf.append([(v + 1) for v in clq], weight=1)
    with RC2(wcnf) as rc2:
        model = rc2.compute()
        cost = int(rc2.cost)
    n_new = g.n + 1
    adj_r = list(g.adj_r) + [0]
    new_v = g.n
    for v in range(g.n):
        if model[v] > 0:
            adj_r[new_v] |= 1 << v
            adj_r[v] |= 1 << new_v
    return BitGraph(n_new, adj_r), cost


def fast_greedy_extend(g: BitGraph, k: int, rng: random.Random) -> BitGraph:
    """Attach 1 new vertex via 1-flip local search minimizing new monochromatic K_k (0.01s!)."""
    red_km1 = list_cliques_of_size(g.adj_r, k - 1)
    blue_km1 = list_cliques_of_size(g.adj_b, k - 1)
    n = g.n
    # Start with balanced random bitmask for new vertex
    best_mask = 0
    best_cost = 10**9
    for _ in range(12):
        mask = 0
        for v in rng.sample(range(n), n // 2):
            mask |= 1 << v
        # Fast hill climb over single bit flips
        def eval_mask(m: int) -> int:
            c = 0
            for clq in red_km1:
                if all((m >> v) & 1 for v in clq):
                    c += 1
            for clq in blue_km1:
                if all(((m >> v) & 1) == 0 for v in clq):
                    c += 1
            return c
        cost = eval_mask(mask)
        improved = True
        while improved:
            improved = False
            for v in range(n):
                nm = mask ^ (1 << v)
                nc = eval_mask(nm)
                if nc < cost:
                    mask, cost = nm, nc
                    improved = True
        if cost < best_cost:
            best_cost = cost
            best_mask = mask
    adj_r = list(g.adj_r) + [best_mask]
    nv = n
    for v in range(n):
        if (best_mask >> v) & 1:
            adj_r[v] |= 1 << nv
    return BitGraph(n + 1, adj_r)


def induce_sub(g: BitGraph, keep: List[int]) -> BitGraph:
    m = len(keep)
    adj_r = [0] * m
    for i, u in enumerate(keep):
        mask = 0
        for j, v in enumerate(keep):
            if i != j and ((g.adj_r[u] >> v) & 1):
                mask |= 1 << j
        adj_r[i] = mask
    return BitGraph(m, adj_r)


def main() -> None:
    rng = random.Random(20261127)
    out: Dict[str, object] = {}

    # 1. Freezing mobility of R(5,5) across N = 36, 38, 40, 41, 42 inside the crystalline basin!
    print("=== 1. R(5,5) Crystalline-Basin Freezing Transition (N = 36..42) ===")
    g42_1, _ = BitGraph.load_json(CERT_DIR / "classical" / "R_5_5_n42_iso1.json")
    g42_2, _ = BitGraph.load_json(CERT_DIR / "classical" / "R_5_5_n42_iso2.json")
    g41, _ = BitGraph.load_json(CERT_DIR / "classical" / "R_5_5_n41.json")
    g43_e2, _ = BitGraph.load_json(CERT_DIR / "summaries" / "near_R_5_5_n43.json")

    r55_freeze = []
    for n in (36, 38, 40, 41, 42):
        if n == 42:
            pool = [g42_1, g42_2]
            # Also generate distinct (5,5,42) graphs by deleting each of the 4 shared vertices {9,10,14,15} from g43_e2!
            for drop_v in (9, 10, 14, 15):
                keep = [v for v in range(43) if v != drop_v]
                sub = induce_sub(g43_e2, keep)
                assert count_all_cliques(sub.adj_r, 42, 5) == 0 and count_all_cliques(sub.adj_b, 42, 5) == 0
                pool.append(sub)
        elif n == 41:
            pool = [g41] + [induce_sub(g42_1, sorted(rng.sample(range(42), 41))) for _ in range(7)]
        else:
            # Sample induced subgraphs and also run 100-flip zero-conflict random walk to thermalize inside (5,5,n) space!
            pool = []
            for trial in range(8):
                sub = induce_sub(g42_1, sorted(rng.sample(range(42), n)))
                # Thermalize by taking up to 60 random conflict-free single flips
                for _ in range(120):
                    u, v = rng.sample(range(n), 2)
                    dr, db = delta_conflicts_flip(sub, u, v, 5, 5)
                    if dr + db == 0:
                        sub.flip(u, v)
                pool.append(sub)
        fracs, welchs, dvars, cvars, rho4s = [], [], [], [], []
        for g in pool:
            frac, _, _ = free_edge_fraction(g, 5)
            m = quick_structural_metrics(g)
            fracs.append(frac)
            welchs.append(m["welch_ratio"])
            dvars.append(m["dvar"])
            cvars.append(m["cvar"])
            rho4s.append(m["rho4"])
        row = {
            "n": n,
            "samples": len(pool),
            "mean_free_frac": round(float(np.mean(fracs)), 4),
            "min_free_frac": round(float(np.min(fracs)), 4),
            "max_free_frac": round(float(np.max(fracs)), 4),
            "mean_welch": round(float(np.mean(welchs)), 4),
            "mean_dvar": round(float(np.mean(dvars)), 4),
            "mean_cvar": round(float(np.mean(cvars)), 4),
            "mean_rho4": round(float(np.mean(rho4s)), 4),
        }
        r55_freeze.append(row)
        print(
            f"R(5,5) N={n:2d} (n={len(pool)}): free_edge_frac={row['mean_free_frac']:.4f} "
            f"[{row['min_free_frac']:.4f}, {row['max_free_frac']:.4f}] | "
            f"||S||/sqrtN={row['mean_welch']:.4f} dVar={row['mean_dvar']:.4f} cVar={row['mean_cvar']:.4f} rho4={row['mean_rho4']:.4f}"
        )
    out["r55_crystalline_freezing"] = r55_freeze

    # 2. Exact MaxSAT 1-vertex extension floors for ALL 4 distinct vertex-deletions of g43_e2
    print("\n=== 2. Exact MaxSAT 1-Vertex Extension Floor Across Distinct G42 Projections ===")
    ext_rows = []
    for drop_v in (9, 10, 14, 15):
        sub = induce_sub(g43_e2, [v for v in range(43) if v != drop_v])
        info = exact_1vertex_extension_floor(sub, 5)
        info["source"] = f"g43_drop_{drop_v}"
        info["red_edges"] = sub.edge_count_red()
        ext_rows.append(info)
        print(f"  g43_drop_{drop_v:2d} (e={sub.edge_count_red()}): exact MaxSAT min_new_K5 = {info['exact_min_new_kk']} (opt_d={info['optimal_new_red_deg']}, {info['elapsed_s']}s)")
    out["g42_projection_extensions"] = ext_rows

    # 3. True Crystalline-Seeded Ramsey Multiplicity Curve M(5, N) for N = 43..48!
    print("\n=== 3. Crystalline-Seeded Ramsey Multiplicity M(5, N) for N = 43..48 ===")
    crystal_mult5 = []
    # Seed chain: build optimal seeds inductively from g43_e2 -> 44 -> 45 -> 46 -> 47 -> 48!
    cur_best = g43_e2.copy()
    for n, tlim in [(43, 20.0), (44, 15.0), (45, 12.0), (46, 12.0), (47, 10.0), (48, 10.0)]:
        if n == 43:
            seed_graphs = [g43_e2.copy()]
            # Also include MaxSAT optimal extensions of g42_1 and g42_2
            g43_ms1, _ = extend_graph_by_maxsat(g42_1, 5)
            g43_ms2, _ = extend_graph_by_maxsat(g42_2, 5)
            seed_graphs.extend([g43_ms1, g43_ms2])
        else:
            # Fast local-search optimal vertex attachment (0.05s) for N >= 44!
            seed_graphs = [fast_greedy_extend(cur_best, 5, rng) for _ in range(8)]

        genome = SearchGenome(w_red=1.0, w_deg=0.4, tabu_base=10, tabu_jitter=6)
        res, stats = gpu_batched_tabu_search(
            5, 5, n,
            batch_size=64,
            initial_graphs=seed_graphs,
            genome=genome,
            max_steps=15000,
            time_limit_s=tlim,
            seed=20260 + n,
        )
        cur_best = res.best_graph
        cr = count_all_cliques(cur_best.adj_r, n, 5)
        cb = count_all_cliques(cur_best.adj_b, n, 5)
        tot = cr + cb
        exp_k5 = 2.0 * math.comb(n, 5) * (0.5 ** 10)
        m = quick_structural_metrics(cur_best)
        row = {
            "n": n,
            "crystal_M_ub": tot,
            "red_k5": cr,
            "blue_k5": cb,
            "exp_random": round(exp_k5, 2),
            "ratio_to_random": round(tot / exp_k5, 5),
            "welch_ratio": m["welch_ratio"],
            "dvar": m["dvar"],
            "cvar": m["cvar"],
            "rho4": m["rho4"],
            "edge_evals": int(stats.get("edge_evals", 0)),
            "elapsed_s": round(res.elapsed_s, 2),
        }
        if n == 43:
            row["anatomy"] = inspect_k5_overlap(cur_best)
            if tot < 2:
                cur_best.save_json(CERT_DIR / "summaries" / f"new_R_5_5_n43_E{tot}.json", metadata={"s": 5, "t": 5, "n": 43, "conflicts": tot})
        crystal_mult5.append(row)
        print(
            f"M_crystal(5, {n:2d}) <= {tot:4d} ({cr}R, {cb}B) | ER_exp={exp_k5:7.2f} | "
            f"ratio={row['ratio_to_random']:.5f} | ||S||/sqrtN={m['welch_ratio']:.4f} "
            f"cVar={m['cvar']:.4f} rho4={m['rho4']:.4f} ({row['edge_evals']:,} evals)"
        )
    out["crystal_multiplicity_k5"] = crystal_mult5

    # 4. Also check tighter M(4, 18) with longer GPU search (known exact M(4,18) = 5? Let's test!)
    print("\n=== 4. Tightening M(4, 18) Upper Bound on RTX 4060 ===")
    best_m4_18 = 999
    best_g18 = None
    for s_idx in range(4):
        genome4 = SearchGenome(w_red=1.0, w_deg=0.2, tabu_base=6, tabu_jitter=4)
        res4, stats4 = gpu_batched_tabu_search(
            4, 4, 18, batch_size=64, genome=genome4, max_steps=12000, time_limit_s=8.0, seed=4180 + s_idx
        )
        tot4 = res4.min_conflicts
        if tot4 < best_m4_18:
            best_m4_18 = tot4
            best_g18 = res4.best_graph
    cr18 = count_all_cliques(best_g18.adj_r, 18, 4)
    cb18 = count_all_cliques(best_g18.adj_b, 18, 4)
    m18 = quick_structural_metrics(best_g18)
    print(f"M(4, 18) <= {best_m4_18} ({cr18}R, {cb18}B) | ||S||/sqrtN={m18['welch_ratio']:.4f} dVar={m18['dvar']:.4f} rho3={m18['rho3']:.4f}")
    out["tight_M_4_18"] = {"best_M": best_m4_18, "red_k4": cr18, "blue_k4": cb18, "metrics": m18}

    out_path = CERT_DIR / "summaries" / "r55_crystal_phase.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"\nSaved {out_path}")


if __name__ == "__main__":
    main()
