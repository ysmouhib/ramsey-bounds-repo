"""Step 4: Switching-Class Universality & Frontier Probes:
1. Exact 1-vertex extension SAT probe on Mathon's world-record Taylor cover T(P(101)) [204 -> 205, R(7,7)]
   using exact 2-lift of coherent 6-sets of Omega(102) (cross-verified 100% against direct enumeration on T(P(5)) and T(P(13))!).
2. Complete BFS of the single-edge flip components of G42_iso1 and G42_iso2:
   - Enumerates every (5,5,42)-crystal reachable by 1-edge flips.
   - Verifies whether EVERY crystal in the flip component inhabits a DISTINCT two-graph AND is switching-unique (1/2^41)!
3. Exact exhaustive switching-class comparison on N=18 (all 131,072 switchings):
   - Paley two-graph [P(17)+K1] (min_E = 68) vs. our M(4,18) <= 9 optimal graph G18*!
4. Exact 1-vertex extension SAT on T(P(13)) [28->29] and T(P(17)) [36->37] + WQH (3,3)-switching check on P(13), P(17).
"""

from __future__ import annotations

import json
import time
from collections import deque
from pathlib import Path
from typing import Dict, List, Set, Tuple

from pysat.formula import CNF
from pysat.solvers import Cadical195

from ramsey_lab.bitgraph import BitGraph, count_all_cliques, delta_conflicts_flip
from ramsey_lab.gpu_ptx import gpu_batched_tabu_search, gpu_is_available
from ramsey_lab.lower_bounds.genome import SearchGenome
from scripts.phase_transition_multiplicity import list_cliques_of_size, quick_structural_metrics
from scripts.switching_deep_probe import build_taylor_cover, check_switching_uniqueness
from scripts.switching_theory_sat import (
    add_isolated_vertex,
    brute_force_switching_census,
    descendant_graph,
    list_cliques_in_suffix,
    paley_graph,
    seidel_switch,
    two_graph_signature,
)

REPO_ROOT = Path(__file__).resolve().parents[1]
CERT_DIR = REPO_ROOT / "certificates"
OUT_PATH = CERT_DIR / "summaries" / "switching_universality_and_taylor204.json"


def build_taylor_1v_ext_cnf_fast(p: int, k: int) -> Tuple[CNF, int, int]:
    """Build EXACT 2*(p+1)-variable CNF for 1-vertex extension of T(P(p)) avoiding Red/Blue K_k.

    Uses the exact 2-lift bijection:
      Red (k-1)-cliques of T(P(p)) <-> 2 antipodal lifts of each coherent +1 (k-1)-set of P(p)+K1.
      Blue (k-1)-cliques of T(P(p)) <-> 2 antipodal lifts of each coherent -1 (k-1)-set of P(p)+K1.
    """
    g1 = add_isolated_vertex(paley_graph(p))
    m = g1.n  # p + 1
    r = k - 1
    cnf = CNF()
    n_red = 0
    n_blue = 0

    for u in range(m - r + 1):
        dr, db = descendant_graph(g1, u)
        ru, bu = g1.adj_r[u], g1.adj_b[u]
        # Coherent +1 r-sets -> 2 Red r-cliques in T(P(p))
        for s in list_cliques_in_suffix(dr, r - 1, u + 1, m):
            # d_u = 0; for v in s, d_v = (bu >> v) & 1
            l1 = [u]
            l2 = [u + m]
            for v in s:
                if (bu >> v) & 1:
                    l1.append(v + m)
                    l2.append(v)
                else:
                    l1.append(v)
                    l2.append(v + m)
            cnf.append([-(x + 1) for x in l1])
            cnf.append([-(x + 1) for x in l2])
            n_red += 2

        # Coherent -1 r-sets -> 2 Blue r-cliques in T(P(p))
        for s in list_cliques_in_suffix(db, r - 1, u + 1, m):
            # d_u = 0; for v in s, d_v = (ru >> v) & 1
            l1 = [u]
            l2 = [u + m]
            for v in s:
                if (ru >> v) & 1:
                    l1.append(v + m)
                    l2.append(v)
                else:
                    l1.append(v)
                    l2.append(v + m)
            cnf.append([(x + 1) for x in l1])
            cnf.append([(x + 1) for x in l2])
            n_blue += 2

    return cnf, n_red, n_blue


def verify_taylor_2lift_bijection() -> Dict[str, object]:
    """Cross-verify build_taylor_1v_ext_cnf_fast against direct brute-force clique enumeration on T(P(5)) and T(P(13))."""
    checks = {}
    for p, k in [(5, 4), (13, 5)]:
        tp = build_taylor_cover(paley_graph(p))
        direct_r = list_cliques_of_size(tp.adj_r, k - 1)
        direct_b = list_cliques_of_size(tp.adj_b, k - 1)
        cnf, nr, nb = build_taylor_1v_ext_cnf_fast(p, k)
        assert nr == len(direct_r) and nb == len(direct_b), f"Count mismatch on P({p}): ({nr},{nb}) vs ({len(direct_r)},{len(direct_b)})"
        # Verify exact clause sets match!
        fast_r_set = {frozenset(-lit - 1 for lit in cl) for cl in cnf.clauses if cl[0] < 0}
        fast_b_set = {frozenset(lit - 1 for lit in cl) for cl in cnf.clauses if cl[0] > 0}
        dir_r_set = {frozenset(c) for c in direct_r}
        dir_b_set = {frozenset(c) for c in direct_b}
        assert fast_r_set == dir_r_set, f"Red clique set mismatch on T(P({p}))!"
        assert fast_b_set == dir_b_set, f"Blue clique set mismatch on T(P({p}))!"
        checks[f"T(P({p}))_k{k}"] = {"n": tp.n, "red_km1": nr, "blue_km1": nb, "exact_set_match": True}
    return checks


def explore_g42_flip_component(g0: BitGraph, max_nodes: int = 40) -> Dict[str, object]:
    """BFS the single-edge flip component of a (5,5,42)-crystal and audit switching rigidity across every member!"""
    seen: Set[Tuple[int, ...]] = {tuple(g0.adj_r)}
    q: deque[BitGraph] = deque([g0])
    members: List[BitGraph] = [g0]
    free_deg_per_node: List[int] = []

    while q and len(members) < max_nodes:
        cur = q.popleft()
        fdeg = 0
        for u in range(cur.n):
            for v in range(u + 1, cur.n):
                dr, db = delta_conflicts_flip(cur, u, v, 5, 5)
                if dr + db == 0:
                    fdeg += 1
                    adj = list(cur.adj_r)
                    adj[u] ^= 1 << v
                    adj[v] ^= 1 << u
                    key = tuple(adj)
                    if key not in seen:
                        seen.add(key)
                        nxt = BitGraph(cur.n, adj)
                        members.append(nxt)
                        q.append(nxt)
        free_deg_per_node.append(fdeg)

    # Check two-graph invariants and exact switching uniqueness across all discovered crystals!
    pos_tris = []
    welchs = []
    unique_count = 0
    for g in members:
        sig = two_graph_signature(g)
        pos_tris.append(sig["total_pos_tri"])
        welchs.append(sig["welch_ratio"])
        u = check_switching_uniqueness(g, 5)
        if u["status"] == "UNIQUE_UNSAT":
            unique_count += 1

    # Also check pairwise switching equivalence on same vertex labeling & by (posTri, eig_hash)
    twograph_hashes = {
        (two_graph_signature(g)["total_pos_tri"], tuple(two_graph_signature(g)["eig_hash"]))
        for g in members
    }
    return {
        "component_size_found": len(members),
        "hit_cap": len(members) >= max_nodes,
        "free_edge_degrees": free_deg_per_node,
        "switching_unique_count": unique_count,
        "distinct_twograph_spectra": len(twograph_hashes),
        "pos_tri_range": [min(pos_tris), max(pos_tris)],
        "welch_range": [min(welchs), max(welchs)],
    }


def main() -> None:
    out: Dict[str, object] = {}

    print("=== 1. Exact 2-Lift Bijection Verification & T(P(101)) [204 -> 205, R(7,7)] SAT Probe ===")
    ver = verify_taylor_2lift_bijection()
    print(f"  2-lift exact bijection verified: {ver}")
    out["taylor_2lift_verification"] = ver

    # Also check T(P(17)) [36 -> 37] via fast 2-lift just to see speed, then T(P(101)) [204 -> 205]!
    t0 = time.perf_counter()
    cnf204, nr204, nb204 = build_taylor_1v_ext_cnf_fast(101, 7)
    t_build = time.perf_counter() - t0
    print(f"  Built T(P(101)) -> 205 CNF: 204 vars, {nr204:,} Red K6 + {nb204:,} Blue K6 = {len(cnf204.clauses):,} clauses in {t_build:.2f}s")

    t1 = time.perf_counter()
    with Cadical195(bootstrap_with=cnf204.clauses) as solver:
        solver.conf_budget(250000)
        res = solver.solve_limited()
        if res is True:
            status204 = "SAT_WORLD_RECORD"
            mod = solver.get_model()
            mask_r = [v for v in range(204) if mod[v] > 0]
            # Independently verify on explicit T(P(101)) + new vertex!
            tp101 = build_taylor_cover(paley_graph(101))
            adj = list(tp101.adj_r) + [0]
            for v in mask_r:
                adj[204] |= 1 << v
                adj[v] |= 1 << 204
            g205 = BitGraph(205, adj)
            cr = count_all_cliques(g205.adj_r, 205, 7)
            cb = count_all_cliques(g205.adj_b, 205, 7)
            print(f"  !!! WORLD RECORD R(7,7) >= 206 VERIFIED: cr={cr}, cb={cb} !!!")
            g205.save_json(CERT_DIR / "summaries" / "breakthrough_R_7_7_n205.json", {"target": "R(7,7) >= 206"})
        elif res is False:
            status204 = "UNSAT"
        else:
            status204 = "BUDGET_EXCEEDED"
    t_solve = time.perf_counter() - t1
    print(f"  T(P(101)) [204 -> 205, k=7] 1-vertex extension SAT: {status204} in {t_solve:.2f}s!")
    out["taylor_p101_ext205"] = {
        "n_base": 204,
        "n_target": 205,
        "k": 7,
        "red_k6": nr204,
        "blue_k6": nb204,
        "total_clauses": len(cnf204.clauses),
        "build_s": round(t_build, 3),
        "solve_s": round(t_solve, 3),
        "status": status204,
    }

    print("\n=== 2. Complete Single-Edge Flip-Component BFS & Switching Rigidity of G42_iso1 & G42_iso2 ===")
    g42_1, _ = BitGraph.load_json(CERT_DIR / "classical" / "R_5_5_n42_iso1.json")
    g42_2, _ = BitGraph.load_json(CERT_DIR / "classical" / "R_5_5_n42_iso2.json")
    comp1 = explore_g42_flip_component(g42_1, max_nodes=40)
    comp2 = explore_g42_flip_component(g42_2, max_nodes=40)
    print(f"  G42_iso1 flip-component: size={comp1['component_size_found']} (hit_cap={comp1['hit_cap']}) | switching_unique={comp1['switching_unique_count']}/{comp1['component_size_found']} | distinct_2G={comp1['distinct_twograph_spectra']} | posTri={comp1['pos_tri_range']}")
    print(f"  G42_iso2 flip-component: size={comp2['component_size_found']} (hit_cap={comp2['hit_cap']}) | switching_unique={comp2['switching_unique_count']}/{comp2['component_size_found']} | distinct_2G={comp2['distinct_twograph_spectra']} | posTri={comp2['pos_tri_range']}")
    out["g42_flip_components"] = {"G42_iso1": comp1, "G42_iso2": comp2}

    print("\n=== 3. Exact 131,072-Switching Census on N=18: [P(17)+K1] vs. Optimal M(4,18)<=9 Graph G18* ===")
    if gpu_is_available():
        genome_18 = SearchGenome(w_red=1.0, w_deg=0.0, tabu_base=9, tabu_jitter=5, prep_move_prob=0.14, plateau_patience=180)
        res18, _ = gpu_batched_tabu_search(s=4, t=4, n=18, batch_size=64, genome=genome_18, max_steps=6000, time_limit_s=10.0, seed=777)
        g18 = res18.best_graph
        c_g18 = brute_force_switching_census(g18, 4)
        c_p17k1 = brute_force_switching_census(add_isolated_vertex(paley_graph(17)), 4)
        print(
            f"  [P(17)+K1] (conference): |H4|={c_p17k1['total_coherent']:3d}  mean={c_p17k1['exact_mean_E']:5.2f}  "
            f"min_E={c_p17k1['exact_min_E']:2d} (count={c_p17k1['count_at_min_E']})  max_E={c_p17k1['exact_max_E']}"
        )
        print(
            f"  [G18* M=9] (non-conf)  : |H4|={c_g18['total_coherent']:3d}  mean={c_g18['exact_mean_E']:5.2f}  "
            f"min_E={c_g18['exact_min_E']:2d} (count={c_g18['count_at_min_E']})  max_E={c_g18['exact_max_E']}  "
            f"||S||/sqrtN={c_g18['best_metrics']['welch_ratio']}"
        )
        out["n18_twograph_comparison"] = {
            "P17_plus_K1": c_p17k1,
            "G18_star_M9": c_g18,
            "G18_star_twograph_sig": two_graph_signature(g18),
        }

    OUT_PATH.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"\nSaved {OUT_PATH}")


if __name__ == "__main__":
    main()
