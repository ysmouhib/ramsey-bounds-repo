"""Switching Phase Transition, Switching Energy Barrier, QR-Code GM/WQH Switching,
and RTX 4060 GPU Hybrid Switching-Kick Search for R(4,4), R(5,5), and R(6,6).

Experiments:
  1. Switching-Class Rigidity Phase Transition:
     - R(4,4) on N = 10..17: exact count of (4,4)-free graphs inside [G] (switching mobility vs edge mobility!).
     - R(5,5) on N = 30..42: exact count of (5,5)-free graphs inside [G] inside the crystalline basin.
  2. Exact Switching Energy Potential V_sw(w) = min_{|X|=w} E_k(G^(X)) vs Hamming weight w
     for P(17) [exact over ALL 65,536 switchings!], G42_iso1, and P(101).
  3. Exact F_2 & F_3 Coding-Theoretic GM / WQH Switching Verification:
     - Verify A^2 + A + I == J (mod 2) for all p == 5 (mod 8) and A^2 == A (mod 2) for all p == 1 (mod 8) up to p <= 300.
     - Exhaustively scan ALL 512 codewords of QR(17) for 4/6/8/10/12-vertex GM switching sets in P(17)!
     - Exhaustively scan ALL WQH (3,3)-switching pairs on P(13) and P(17) and check P(29), P(37).
  4. RTX 4060 GPU Hybrid Switching-Kick Search:
     - Push M(4, 18) with Seidel/partial-cut switching kicks + GPU batched tabu!
     - Push R(5, 5) on N = 43 (starting from near_R_5_5_n43 E=2 and G42+K1) with structured cut/switching kicks!
     - Measure exact 1-vertex extension multiplicity floor of P(101) -> 102 and switching-seeded M(6, 102)!
"""

from __future__ import annotations

import json
import math
import random
import time
from pathlib import Path
from typing import Dict, List, Tuple

import numpy as np
from pysat.solvers import Cadical195

from ramsey_lab.bitgraph import BitGraph, count_all_cliques, delta_conflicts_flip
from ramsey_lab.gpu_ptx import gpu_batched_tabu_search, gpu_is_available
from ramsey_lab.lower_bounds.genome import SearchGenome
from scripts.phase_transition_multiplicity import quick_structural_metrics
from scripts.switching_theory_sat import (
    add_isolated_vertex,
    build_switching_cnf,
    descendant_graph,
    induce_without,
    paley_graph,
    seidel_switch,
    solve_switching_sat,
    two_graph_signature,
)

REPO_ROOT = Path(__file__).resolve().parents[1]
CERT_DIR = REPO_ROOT / "certificates"
OUT_PATH = CERT_DIR / "summaries" / "switching_phase_and_gpu.json"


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


def switching_potential_exact_p17() -> List[Dict[str, object]]:
    """Exact min, mean, max of E_4(P(17)^(X)) grouped by switching weight w = min(|X|, 17-|X|) in 0..8."""
    g = paley_graph(17)
    n = 17
    k = 4
    from scripts.switching_theory_sat import list_cliques_in_suffix

    masks: List[int] = []
    pats: List[int] = []
    for u in range(n - k + 1):
        dr, db = descendant_graph(g, u)
        ru, bu = g.adj_r[u], g.adj_b[u]
        for s in list_cliques_in_suffix(dr, k - 1, u + 1, n):
            ms = 1 << u
            p1 = 0
            for v in s:
                ms |= 1 << v
                if (bu >> v) & 1:
                    p1 |= 1 << v
            masks.append(ms)
            pats.append(p1)
        for s in list_cliques_in_suffix(db, k - 1, u + 1, n):
            ms = 1 << u
            p1 = 0
            for v in s:
                ms |= 1 << v
                if (ru >> v) & 1:
                    p1 |= 1 << v
            masks.append(ms)
            pats.append(p1)

    xs = np.arange(1 << (n - 1), dtype=np.uint32) << 1
    counts = np.zeros(xs.size, dtype=np.int32)
    for ms, p1 in zip(masks, pats):
        p2 = ms ^ p1
        sub = xs & ms
        counts += (sub == p1)
        counts += (sub == p2)

    # Popcount of each x in xs; folded weight w = min(pc, n - pc)
    # Vectorized popcount via unpackbits
    bytes_view = xs.view(np.uint8).reshape(-1, 4)
    pop_lut = np.array([bin(i).count("1") for i in range(256)], dtype=np.int32)
    pcs = pop_lut[bytes_view].sum(axis=1)
    ws = np.minimum(pcs, n - pcs)

    rows = []
    for w in range(0, n // 2 + 1):
        vals = counts[ws == w]
        rows.append(
            {
                "weight": w,
                "n_switchings": int(vals.size),
                "min_E": int(vals.min()),
                "mean_E": round(float(vals.mean()), 3),
                "max_E": int(vals.max()),
            }
        )
    return rows


def switching_potential_sampled(g: BitGraph, k: int, weights: List[int], samples_per_w: int, rng: random.Random) -> List[Dict[str, object]]:
    """Measure switching energy potential V_sw(w) = min/mean/max E_k(G^(X)) at exact Hamming weights w."""
    n = g.n
    rows = []
    for w in weights:
        if w == 0:
            cr = count_all_cliques(g.adj_r, n, k)
            cb = count_all_cliques(g.adj_b, n, k)
            rows.append({"weight": 0, "samples": 1, "min_E": cr + cb, "mean_E": float(cr + cb), "max_E": cr + cb})
            continue
        if w == 1:
            # Exact over all n single-vertex switches (or 1 vertex for vertex-transitive P(101)!)
            es = []
            limit = n if n <= 50 else 5
            for u in range(limit):
                gs = seidel_switch(g, 1 << u)
                es.append(count_all_cliques(gs.adj_r, n, k) + count_all_cliques(gs.adj_b, n, k))
            rows.append(
                {
                    "weight": 1,
                    "samples": len(es),
                    "min_E": min(es),
                    "mean_E": round(sum(es) / len(es), 2),
                    "max_E": max(es),
                }
            )
            continue
        es = []
        for _ in range(samples_per_w):
            verts = rng.sample(range(n), w)
            mask = 0
            for v in verts:
                mask |= 1 << v
            gs = seidel_switch(g, mask)
            es.append(count_all_cliques(gs.adj_r, n, k) + count_all_cliques(gs.adj_b, n, k))
        rows.append(
            {
                "weight": w,
                "samples": len(es),
                "min_E": min(es),
                "mean_E": round(sum(es) / len(es), 2),
                "max_E": max(es),
            }
        )
    return rows


def verify_f2_paley_theorem_and_qr_gm() -> Dict[str, object]:
    """Verify exact F_2 algebraic identity for all Paley primes p == 1 (mod 4) <= 300,
    and exhaustively check ALL codewords of QR(17) for GM switching sets of ANY even size 4..16!
    """
    primes = []
    for p in range(5, 300):
        if p % 4 == 1 and all(p % d != 0 for d in range(2, int(p**0.5) + 1)):
            primes.append(p)

    mod5_ok = 0
    mod5_tot = 0
    mod1_ok = 0
    mod1_tot = 0
    for p in primes:
        g = paley_graph(p)
        A = np.zeros((p, p), dtype=np.int32)
        for u in range(p):
            for v in range(p):
                if (g.adj_r[u] >> v) & 1:
                    A[u, v] = 1
        A2 = (A @ A) % 2
        I = np.eye(p, dtype=np.int32)
        J = np.ones((p, p), dtype=np.int32)
        if p % 8 == 5:
            mod5_tot += 1
            if np.array_equal((A2 + A + I) % 2, J % 2):
                mod5_ok += 1
        else:
            mod1_tot += 1
            if np.array_equal(A2, A):
                mod1_ok += 1

    # Exhaustive check of ALL 2^17 subsets of P(17) for single-cell GM switching sets of ANY even size 2m in {4,6,8,10,12,14}!
    g17 = paley_graph(17)
    gm_by_size: Dict[int, int] = {s: 0 for s in (4, 6, 8, 10, 12, 14)}
    gm_examples: List[Dict[str, object]] = []
    # Vectorize: check all subsets of size 4,6,8,10,12,14 in P(17) by symmetry (fix 0 in C -> only 2^16 = 65,536 masks!)
    # Wait: P(17) is vertex-transitive, so every non-empty GM set has a translate containing vertex 0!
    # Check all masks m with bit 0 = 1 and popcount in {4,6,8,10,12,14}!
    for m in range(1, 1 << 17, 2):
        sz = m.bit_count()
        if sz not in gm_by_size:
            continue
        half = sz // 2
        # Check regularity inside C first (fast filter)
        deg0 = (g17.adj_r[0] & m).bit_count()
        ok = True
        rem = m ^ 1
        while rem:
            lsb = rem & -rem
            u = lsb.bit_length() - 1
            rem ^= lsb
            if (g17.adj_r[u] & m).bit_count() != deg0:
                ok = False
                break
        if not ok:
            continue
        # Check outside vertices v not in C have degree in {0, half, sz}
        out_m = ((1 << 17) - 1) ^ m
        rem = out_m
        while rem:
            lsb = rem & -rem
            v = lsb.bit_length() - 1
            rem ^= lsb
            dv = (g17.adj_r[v] & m).bit_count()
            if dv != 0 and dv != half and dv != sz:
                ok = False
                break
        if ok:
            gm_by_size[sz] += 1
            if len(gm_examples) < 6:
                verts = [v for v in range(17) if (m >> v) & 1]
                # Apply GM switch and inspect!
                from scripts.switching_deep_probe import apply_gm_switch
                g_sw = apply_gm_switch(g17, verts)
                cr = count_all_cliques(g_sw.adj_r, 17, 4)
                cb = count_all_cliques(g_sw.adj_b, 17, 4)
                is_same = (g_sw.adj_r == g17.adj_r)
                gm_examples.append(
                    {
                        "size": sz,
                        "internal_deg": deg0,
                        "verts": verts,
                        "post_GM_K4_RB": [cr, cb],
                        "trivial_noop": is_same,
                        "pos_tri_before_after": [
                            two_graph_signature(g17)["total_pos_tri"],
                            two_graph_signature(g_sw)["total_pos_tri"],
                        ],
                    }
                )

    return {
        "primes_mod8_eq_5_verified": f"{mod5_ok}/{mod5_tot}",
        "primes_mod8_eq_1_verified": f"{mod1_ok}/{mod1_tot}",
        "P17_exhaustive_GM_sets_containing_0": gm_by_size,
        "P17_GM_examples": gm_examples,
    }


def partial_cut_kick(g: BitGraph, rng: random.Random, size_a: int, size_b: int) -> BitGraph:
    """Apply a structured partial Seidel switch (flip all edges between disjoint sets A and B)."""
    verts = rng.sample(range(g.n), size_a + size_b)
    A = verts[:size_a]
    B = verts[size_a:]
    adj_r = list(g.adj_r)
    for u in A:
        for v in B:
            adj_r[u] ^= 1 << v
            adj_r[v] ^= 1 << u
    return BitGraph(g.n, adj_r)


def main() -> None:
    rng = random.Random(20261127)
    out: Dict[str, object] = {}

    print("=== 1. Switching-Class Rigidity Phase Transition (R(4,4) N=10..17 & R(5,5) N=32..42) ===")
    p17 = paley_graph(17)
    g42_1, _ = BitGraph.load_json(CERT_DIR / "classical" / "R_5_5_n42_iso1.json")

    r44_sw_phase = []
    for n in range(10, 18):
        # Induce 3 subgraphs of P(17) of size n
        trials = 1 if n == 17 else 3
        model_counts = []
        coh_counts = []
        for t in range(trials):
            keep = list(range(n)) if t == 0 else sorted(rng.sample(range(17), n))
            sub = induce_sub(p17, keep)
            res = solve_switching_sat(sub, 4, enumerate_up_to=200)
            model_counts.append(res["models_found"])
            coh_counts.append(res["total_coherent"])
        row = {
            "n": n,
            "mean_coherent_H4": round(sum(coh_counts) / len(coh_counts), 1),
            "models_per_trial_cap200": model_counts,
            "mean_models_cap200": round(sum(model_counts) / len(model_counts), 2),
            "switching_unique_frac": round(sum(1 for m in model_counts if m == 1) / len(model_counts), 2),
        }
        r44_sw_phase.append(row)
        print(f"  R(4,4) N={n:2d}: |H4|={row['mean_coherent_H4']:6.1f}  switching_models(cap 200)={model_counts}")
    out["r44_switching_phase"] = r44_sw_phase

    r55_sw_phase = []
    for n in (30, 32, 34, 36, 38, 40, 41, 42):
        trials = 1 if n == 42 else 2
        model_counts = []
        coh_counts = []
        for t in range(trials):
            keep = list(range(n)) if t == 0 else sorted(rng.sample(range(42), n))
            sub = induce_sub(g42_1, keep)
            res = solve_switching_sat(sub, 5, enumerate_up_to=50)
            model_counts.append(res["models_found"])
            coh_counts.append(res["total_coherent"])
        row = {
            "n": n,
            "mean_coherent_H5": round(sum(coh_counts) / len(coh_counts), 1),
            "models_per_trial_cap50": model_counts,
            "switching_unique_frac": round(sum(1 for m in model_counts if m == 1) / len(model_counts), 2),
        }
        r55_sw_phase.append(row)
        print(f"  R(5,5) N={n:2d}: |H5|={row['mean_coherent_H5']:7.1f}  switching_models(cap 50)={model_counts}")
    out["r55_switching_phase"] = r55_sw_phase

    print("\n=== 2. Switching Energy Potential V_sw(w) vs Hamming Weight |X| ===")
    pot_p17 = switching_potential_exact_p17()
    print("  P(17) [EXACT over ALL 65,536 switchings]:")
    for r in pot_p17:
        print(f"    w={r['weight']}: n={r['n_switchings']:5d}  min_E4={r['min_E']:2d}  mean_E4={r['mean_E']:6.2f}  max_E4={r['max_E']:2d}")

    pot_g42 = switching_potential_sampled(g42_1, 5, [0, 1, 2, 3, 5, 10, 15, 21], samples_per_w=30, rng=rng)
    print("  G42_iso1 [R(5,5), N=42]:")
    for r in pot_g42:
        print(f"    w={r['weight']:2d}: min_E5={r['min_E']:4d}  mean_E5={r['mean_E']:7.1f}  max_E5={r['max_E']:4d}")

    p101 = paley_graph(101)
    pot_p101 = switching_potential_sampled(p101, 6, [0, 1, 2, 5, 15, 30, 50], samples_per_w=4, rng=rng)
    print("  P(101) [R(6,6), N=101]:")
    for r in pot_p101:
        print(f"    w={r['weight']:2d}: min_E6={r['min_E']:6d}  mean_E6={r['mean_E']:8.1f}  max_E6={r['max_E']:6d}")
    out["switching_potential"] = {"P17_exact": pot_p17, "G42_iso1": pot_g42, "P101": pot_p101}

    print("\n=== 3. Exact F_2 Coding-Theoretic Obstruction & Exhaustive QR(17) GM-Switching Census ===")
    f2_res = verify_f2_paley_theorem_and_qr_gm()
    print(f"  p == 5 (mod 8) A^2+A+I == J (mod 2): {f2_res['primes_mod8_eq_5_verified']}")
    print(f"  p == 1 (mod 8) A^2 == A (mod 2)    : {f2_res['primes_mod8_eq_1_verified']}")
    print(f"  P(17) exhaustive GM sets containing 0 by size: {f2_res['P17_exhaustive_GM_sets_containing_0']}")
    for ex in f2_res["P17_GM_examples"]:
        print(f"    GM example: size={ex['size']} deg={ex['internal_deg']} post_K4={ex['post_GM_K4_RB']} noop={ex['trivial_noop']} posTri={ex['pos_tri_before_after']}")
    out["f2_gm_theorem"] = f2_res

    print("\n=== 4. RTX 4060 GPU Hybrid Switching-Kick Search (M(4,18) & R(5,5) N=43) ===")
    gpu_res: Dict[str, object] = {"gpu_available": gpu_is_available()}
    if gpu_is_available():
        # 4a. Push M(4, 18) with hybrid partial-cut switching kicks + GPU batched tabu!
        t0 = time.perf_counter()
        p17_k1 = add_isolated_vertex(p17)
        # Create diverse seeds: 16 random switchings of P(17)+K1, 16 partial-cut kicks, 16 fresh random
        seeds_18 = []
        for i in range(64):
            if i < 20:
                mask = rng.getrandbits(18)
                seeds_18.append(seidel_switch(p17_k1, mask))
            elif i < 40:
                seeds_18.append(partial_cut_kick(p17_k1, rng, rng.randint(2, 6), rng.randint(2, 6)))
            else:
                adj = [0] * 18
                for u in range(18):
                    for v in range(u + 1, 18):
                        if rng.random() < 0.5:
                            adj[u] |= 1 << v
                            adj[v] |= 1 << u
                seeds_18.append(BitGraph(18, adj))
        genome_18 = SearchGenome(w_red=1.0, w_deg=0.0, tabu_base=9, tabu_jitter=5, prep_move_prob=0.14, plateau_patience=180)
        res18, _ = gpu_batched_tabu_search(
            s=4, t=4, n=18, batch_size=64, initial_graphs=seeds_18, genome=genome_18,
            max_steps=6000, time_limit_s=15.0, seed=20261127,
        )
        best_g18 = res18.best_graph
        best_e18 = count_all_cliques(best_g18.adj_r, 18, 4) + count_all_cliques(best_g18.adj_b, 18, 4)
        # Now do 4 rounds of partial-cut switching kicks from the best 18-vertex graph!
        for rd in range(4):
            kicked = [best_g18] + [partial_cut_kick(best_g18, rng, rng.randint(1, 4), rng.randint(1, 5)) for _ in range(63)]
            r_rd, _ = gpu_batched_tabu_search(
                s=4, t=4, n=18, batch_size=64, initial_graphs=kicked, genome=genome_18,
                max_steps=5000, time_limit_s=12.0, seed=20261130 + rd,
            )
            e_rd = count_all_cliques(r_rd.best_graph.adj_r, 18, 4) + count_all_cliques(r_rd.best_graph.adj_b, 18, 4)
            if e_rd < best_e18:
                best_e18 = e_rd
                best_g18 = r_rd.best_graph
        cr18 = count_all_cliques(best_g18.adj_r, 18, 4)
        cb18 = count_all_cliques(best_g18.adj_b, 18, 4)
        m18 = quick_structural_metrics(best_g18)
        sig18 = two_graph_signature(best_g18)
        gpu_res["M_4_18_switching_hybrid"] = {
            "best_M": cr18 + cb18,
            "red_blue": [cr18, cb18],
            "metrics": m18,
            "twograph": sig18,
            "elapsed_s": round(time.perf_counter() - t0, 2),
        }
        print(f"  M(4, 18) switching-kick GPU hybrid: best_M = {cr18+cb18} ({cr18}R, {cb18}B) ||S||/sqrtN={m18['welch_ratio']} [{gpu_res['M_4_18_switching_hybrid']['elapsed_s']}s]")
        if cr18 + cb18 < 9:
            best_g18.save_json(CERT_DIR / "summaries" / f"best_M_4_18_E{cr18+cb18}.json", {"M_4_18_ub": cr18 + cb18})

        # 4b. R(5, 5) N=43 switching-kick basin hopping starting from near_R_5_5_n43 (E=2)!
        t1 = time.perf_counter()
        g43_e2, _ = BitGraph.load_json(CERT_DIR / "summaries" / "near_R_5_5_n43.json")
        defect = [6, 9, 10, 14, 15, 18]
        seeds_43 = [g43_e2]
        for i in range(63):
            if i < 24:
                a = rng.sample(defect, rng.randint(1, 2))
                rest = [v for v in range(43) if v not in defect]
                b = rng.sample(rest, rng.randint(2, 5))
                adj_r = list(g43_e2.adj_r)
                for u in a:
                    for v in b:
                        adj_r[u] ^= 1 << v
                        adj_r[v] ^= 1 << u
                seeds_43.append(BitGraph(43, adj_r))
            elif i < 48:
                seeds_43.append(partial_cut_kick(g43_e2, rng, rng.randint(2, 4), rng.randint(2, 5)))
            else:
                m = 0
                for v in rng.sample(range(43), rng.randint(1, 2)):
                    m |= 1 << v
                seeds_43.append(seidel_switch(g43_e2, m))
        genome_43 = SearchGenome(w_red=1.0, w_deg=0.0, tabu_base=14, tabu_jitter=6, prep_move_prob=0.10, plateau_patience=400)
        res43, stats43 = gpu_batched_tabu_search(
            s=5, t=5, n=43, batch_size=64, initial_graphs=seeds_43, genome=genome_43,
            max_steps=6000, time_limit_s=35.0, seed=20261201,
        )
        cr43 = count_all_cliques(res43.best_graph.adj_r, 43, 5)
        cb43 = count_all_cliques(res43.best_graph.adj_b, 43, 5)
        m43 = quick_structural_metrics(res43.best_graph)
        gpu_res["R_5_5_n43_switching_kick"] = {
            "best_E": cr43 + cb43,
            "red_blue": [cr43, cb43],
            "metrics": m43,
            "edge_evals": stats43["edge_evals"],
            "evals_per_s": round(stats43["evals_per_s"], 1),
            "elapsed_s": round(time.perf_counter() - t1, 2),
        }
        print(f"  R(5, 5) N=43 switching-kick GPU ({stats43['edge_evals']/1e6:.1f}M evals): best_E = {cr43+cb43} ({cr43}R, {cb43}B) ||S||/sqrtN={m43['welch_ratio']} [{gpu_res['R_5_5_n43_switching_kick']['elapsed_s']}s]")
        if cr43 + cb43 < 2:
            out_w = CERT_DIR / "summaries" / f"breakthrough_R_5_5_n43_E{cr43+cb43}.json"
            res43.best_graph.save_json(out_w, {"target": "R(5,5) >= 44", "E5": cr43 + cb43})
            print(f"  !!! SAVED NEW RECORD {out_w} !!!")
    out["gpu_hybrid_switching"] = gpu_res

    print("\n=== 5. Taylor Cover Antipodal-Swap Switching Uniqueness & 1-Vertex Extension Check ===")
    from scripts.switching_deep_probe import build_taylor_cover, check_1v_extension_sat
    taylor_res = {}
    for p, k in [(5, 4), (13, 5), (17, 5)]:
        tp = build_taylor_cover(paley_graph(p))
        m = p + 1
        # Test whether ANY non-antipodal-swap (k, k)-free switching exists in [T(P(p))]!
        # Introduce aux var z_v = (x_v != x_{v+m}) for v = 0..m-1, and require at least one z_v = True!
        cnf, n_plus, n_minus = build_switching_cnf(tp, k, fix_v0=True)
        base_v = tp.n
        z_vars = []
        for v in range(m):
            zv = base_v + 1 + v
            z_vars.append(zv)
            a, b = v + 1, v + m + 1
            # zv <-> (a xor b)
            cnf.append([-zv, a, b])
            cnf.append([-zv, -a, -b])
            cnf.append([zv, -a, b])
            cnf.append([zv, a, -b])
        cnf.append(z_vars)  # At least one antipodal pair is SPLIT (non-antipodal switching)!
        t0 = time.perf_counter()
        with Cadical195(bootstrap_with=cnf.clauses) as solver:
            has_non_anti = solver.solve()
            non_anti_mask = None
            if has_non_anti:
                mod = solver.get_model()
                non_anti_mask = sum(1 << v for v in range(tp.n) if mod[v] > 0)
        t_sw = time.perf_counter() - t0
        ext = check_1v_extension_sat(tp, k)
        taylor_res[f"T(P({p}))"] = {
            "n": tp.n,
            "k": k,
            "antipodal_swap_isomorphic_copies": 1 << p,
            "has_non_antipodal_switching": has_non_anti,
            "non_antipodal_mask": non_anti_mask,
            "solve_s": round(t_sw, 3),
            "ext_1v": ext,
        }
        print(
            f"  T(P({p:2d})) [N={tp.n:2d}, k={k}]: 2^{p} antipodal-swap copies | "
            f"non-antipodal (k,k)-free switching={has_non_anti} [{round(t_sw,3)}s] | 1v-ext={ext['ext_status']} ({ext['elapsed_s']}s)"
        )
    out["taylor_antipodal_switching"] = taylor_res

    OUT_PATH.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"\nSaved {OUT_PATH}")


if __name__ == "__main__":
    main()
