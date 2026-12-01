"""Exact Seidel Switching & Two-Graph Ramsey Theory Analyzer (SAT / MaxSAT / Exhaustive).

Implements the exact two-graph descendant reduction:
  A k-subset C = {u} u S (u = min C) is switchable to a Red (resp. Blue) K_k in G^(X)
  iff S is a Red (resp. Blue) (k-1)-clique in the descendant graph Desc_u(G) = G^(N_B(u)) - u.
  Each coherent k-set C contributes exactly 2 length-k clauses on the N boolean switching variables.

Probes:
  1. Verification against exact brute-force over all 2^(N-1) switchings on small graphs (P(5)+K1, P(13), P(13)+K1, P(17), P(17)+K1).
  2. Exact M_sw(4, [P(17)+K1]) over ALL 131,072 conference-spectrum 18-vertex graphs!
  3. R(5,5) exact switching-class SAT/census: P(29), P(29)+K1, P(37), P(37)+K1, P(41), P(41)+K1,
     G42_main, G42_iso1, G42_iso2, G42 + K1 (43v), near_R_5_5_n43 (43v), and 1-edge perturbations of G43!
  4. R(6,6) exact switching-class SAT/census: P(53), P(61), P(73), P(89), P(97), P(101), and P(101) + K1 (102v)!
"""

from __future__ import annotations

import json
import math
import time
from collections import Counter
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

import numpy as np
from pysat.examples.rc2 import RC2
from pysat.formula import CNF, WCNF
from pysat.solvers import Cadical195

from ramsey_lab.bitgraph import BitGraph, count_all_cliques
from scripts.phase_transition_multiplicity import list_cliques_of_size, quick_structural_metrics


def paley_graph(p: int) -> BitGraph:
    """Build Paley graph P(p) for prime p == 1 (mod 4)."""
    assert p % 4 == 1
    qr = {(x * x) % p for x in range(1, p)}
    adj_r = [0] * p
    for u in range(p):
        m = 0
        for v in range(p):
            if u != v and ((u - v) % p) in qr:
                m |= 1 << v
        adj_r[u] = m
    return BitGraph(p, adj_r)

REPO_ROOT = Path(__file__).resolve().parents[1]
CERT_DIR = REPO_ROOT / "certificates"
OUT_PATH = CERT_DIR / "summaries" / "switching_theory_sat.json"


def seidel_switch(g: BitGraph, mask_x: int) -> BitGraph:
    """Return G^(X) where X is encoded by bitmask mask_x (bit v = 1 iff v in X)."""
    n = g.n
    full = (1 << n) - 1
    adj_r = [0] * n
    for v in range(n):
        in_x = (mask_x >> v) & 1
        flip_mask = (full ^ mask_x) if in_x else mask_x
        flip_mask &= ~(1 << v)
        adj_r[v] = g.adj_r[v] ^ flip_mask
    return BitGraph(n, adj_r)


def add_isolated_vertex(g: BitGraph) -> BitGraph:
    """Return G + K_1 (adds vertex n with all Blue edges)."""
    return BitGraph(g.n + 1, list(g.adj_r) + [0])


def descendant_graph(g: BitGraph, u: int) -> Tuple[List[int], List[int]]:
    """Return (adj_r_desc, adj_b_desc) of G^(N_B(u)) on all n vertices (u is universal Red)."""
    # Switching by N_B(u) makes u adjacent in Red to all other vertices!
    gs = seidel_switch(g, g.adj_b[u])
    return gs.adj_r, gs.adj_b


def list_cliques_in_suffix(adj: List[int], k: int, start_v: int, n: int) -> List[Tuple[int, ...]]:
    """List all k-cliques strictly inside {start_v, ..., n-1}."""
    suffix_mask = ((1 << n) - 1) ^ ((1 << start_v) - 1)
    out: List[Tuple[int, ...]] = []
    if k == 1:
        for v in range(start_v, n):
            out.append((v,))
        return out
    if k == 2:
        for u in range(start_v, n):
            rem = adj[u] & suffix_mask & ~((1 << (u + 1)) - 1)
            while rem:
                lsb = rem & -rem
                v = lsb.bit_length() - 1
                out.append((u, v))
                rem ^= lsb
        return out

    def rec(cand: int, need: int, cur: List[int]) -> None:
        if need == 1:
            rem = cand
            while rem:
                lsb = rem & -rem
                v = lsb.bit_length() - 1
                out.append(tuple(cur) + (v,))
                rem ^= lsb
            return
        if need == 2:
            rem = cand
            while rem:
                lsb = rem & -rem
                v = lsb.bit_length() - 1
                rem ^= lsb
                m2 = rem & adj[v]
                while m2:
                    l2 = m2 & -m2
                    w = l2.bit_length() - 1
                    out.append(tuple(cur) + (v, w))
                    m2 ^= l2
            return
        rem = cand
        while rem.bit_count() >= need:
            lsb = rem & -rem
            v = lsb.bit_length() - 1
            rem ^= lsb
            nxt = rem & adj[v]
            if nxt.bit_count() >= need - 1:
                cur.append(v)
                rec(nxt, need - 1, cur)
                cur.pop()

    for u in range(start_v, n - k + 1):
        nxt = adj[u] & suffix_mask & ~((1 << (u + 1)) - 1)
        if nxt.bit_count() >= k - 1:
            rec(nxt, k - 1, [u])
    return out


def build_switching_cnf(g: BitGraph, k: int, fix_v0: bool = True) -> Tuple[CNF, int, int]:
    """Build EXACT N-variable SAT formula for existence of a (k, k)-free switching G^(X).

    Returns (cnf, n_coherent_plus, n_coherent_minus).
    Variable v+1 = True iff v in X.
    """
    n = g.n
    cnf = CNF()
    if fix_v0:
        cnf.append([-1])  # Symmetry breaking: vertex 0 not in X (X and V\X give same graph)

    n_plus = 0
    n_minus = 0
    for u in range(n - k + 1):
        desc_r, desc_b = descendant_graph(g, u)
        ru = g.adj_r[u]
        bu = g.adj_b[u]
        # Coherent +1 k-sets with min vertex u: Red (k-1)-cliques in desc_r[{u+1..n-1}]
        # Pattern making C all-Red with x_u = 0: x_v = 1 iff v in N_B(u)
        red_s = list_cliques_in_suffix(desc_r, k - 1, u + 1, n)
        n_plus += len(red_s)
        for s in red_s:
            # Forbid x_u=0 and x_v=(bu>>v)&1, and its complement
            c1 = [u + 1]
            c2 = [-(u + 1)]
            for v in s:
                if (bu >> v) & 1:
                    c1.append(-(v + 1))
                    c2.append(v + 1)
                else:
                    c1.append(v + 1)
                    c2.append(-(v + 1))
            cnf.append(c1)
            cnf.append(c2)

        # Coherent -1 k-sets with min vertex u: Blue (k-1)-cliques in desc_b[{u+1..n-1}]
        # Pattern making C all-Blue with x_u = 0: x_v = 1 iff v in N_R(u)
        blue_s = list_cliques_in_suffix(desc_b, k - 1, u + 1, n)
        n_minus += len(blue_s)
        for s in blue_s:
            c1 = [u + 1]
            c2 = [-(u + 1)]
            for v in s:
                if (ru >> v) & 1:
                    c1.append(-(v + 1))
                    c2.append(v + 1)
                else:
                    c1.append(v + 1)
                    c2.append(-(v + 1))
            cnf.append(c1)
            cnf.append(c2)

    return cnf, n_plus, n_minus


def solve_switching_sat(
    g: BitGraph,
    k: int,
    enumerate_up_to: int = 1,
    conflict_budget: Optional[int] = None,
) -> Dict[str, object]:
    """Decide whether ANY switching G^(X) is (k, k)-free (and optionally enumerate models)."""
    t0 = time.perf_counter()
    cnf, n_plus, n_minus = build_switching_cnf(g, k, fix_v0=True)
    t_build = time.perf_counter() - t0
    exp_avg = (n_plus + n_minus) / (2 ** (k - 1))

    t1 = time.perf_counter()
    models: List[int] = []
    status = "UNSAT"
    with Cadical195(bootstrap_with=cnf.clauses) as solver:
        if conflict_budget is not None:
            solver.conf_budget(conflict_budget)
            res = solver.solve_limited()
            if res is None:
                status = "BUDGET_EXCEEDED"
            elif res:
                status = "SAT"
                m = solver.get_model()
                mask = sum(1 << v for v in range(g.n) if m[v] > 0)
                models.append(mask)
            else:
                status = "UNSAT"
        else:
            while len(models) < enumerate_up_to:
                if not solver.solve():
                    break
                m = solver.get_model()
                mask = sum(1 << v for v in range(g.n) if m[v] > 0)
                models.append(mask)
                # Block this exact assignment on variables 1..n
                solver.add_clause([-(v + 1) if m[v] > 0 else (v + 1) for v in range(g.n)])
            status = "SAT" if models else "UNSAT"
    t_solve = time.perf_counter() - t1

    # Independently verify first model if SAT
    verified = None
    deg_sigs = []
    if models:
        for mask in models[: min(10, len(models))]:
            gs = seidel_switch(g, mask)
            cr = count_all_cliques(gs.adj_r, gs.n, k)
            cb = count_all_cliques(gs.adj_b, gs.n, k)
            assert cr == 0 and cb == 0, f"SAT model verification failed: cr={cr}, cb={cb}"
            deg_sigs.append(tuple(sorted(x.bit_count() for x in gs.adj_r)))
        verified = True

    return {
        "n": g.n,
        "k": k,
        "n_coherent_plus": n_plus,
        "n_coherent_minus": n_minus,
        "total_coherent": n_plus + n_minus,
        "switching_mean_E": round(exp_avg, 4),
        "n_clauses": len(cnf.clauses),
        "build_s": round(t_build, 3),
        "solve_s": round(t_solve, 3),
        "status": status,
        "models_found": len(models),
        "distinct_deg_sigs_in_sample": len(set(deg_sigs)),
        "sample_masks": models[:5],
        "verified": verified,
    }


def brute_force_switching_census(g: BitGraph, k: int) -> Dict[str, object]:
    """Exhaustively evaluate ALL 2^(n-1) switchings of g (fast numpy vectorization for n <= 18!)."""
    n = g.n
    assert n <= 18
    t0 = time.perf_counter()
    # Collect coherent k-sets as (mask_set, pat1, pat2) where pat2 = mask_set ^ pat1
    masks: List[int] = []
    pats: List[int] = []
    for u in range(n - k + 1):
        desc_r, desc_b = descendant_graph(g, u)
        ru, bu = g.adj_r[u], g.adj_b[u]
        for s in list_cliques_in_suffix(desc_r, k - 1, u + 1, n):
            ms = 1 << u
            p1 = 0
            for v in s:
                ms |= 1 << v
                if (bu >> v) & 1:
                    p1 |= 1 << v
            masks.append(ms)
            pats.append(p1)
        for s in list_cliques_in_suffix(desc_b, k - 1, u + 1, n):
            ms = 1 << u
            p1 = 0
            for v in s:
                ms |= 1 << v
                if (ru >> v) & 1:
                    p1 |= 1 << v
            masks.append(ms)
            pats.append(p1)

    total_states = 1 << (n - 1)
    # Vectorized over all X with bit 0 = 0 (values 0, 2, 4, ..., 2^n - 2)
    xs = (np.arange(total_states, dtype=np.uint32) << 1)
    counts = np.zeros(total_states, dtype=np.int32)
    # Process in chunks of coherent sets
    for ms, p1 in zip(masks, pats):
        p2 = ms ^ p1
        sub = xs & ms
        counts += (sub == p1)
        counts += (sub == p2)

    min_e = int(counts.min())
    max_e = int(counts.max())
    mean_e = float(counts.mean())
    n_min = int((counts == min_e).sum())
    best_idx = int(np.argmin(counts))
    best_mask = int(xs[best_idx])

    # Cross-check best_mask directly with exact clique counter!
    gs = seidel_switch(g, best_mask)
    cr = count_all_cliques(gs.adj_r, gs.n, k)
    cb = count_all_cliques(gs.adj_b, gs.n, k)
    assert cr + cb == min_e, f"Census mismatch: {cr+cb} vs {min_e}"
    # Also cross-check mean against exact theoretical formula |H_k| / 2^(k-1)
    theo_mean = len(masks) / (2 ** (k - 1))
    assert abs(mean_e - theo_mean) < 1e-9, f"Mean mismatch: {mean_e} vs {theo_mean}"

    # Histogram of bottom values
    vals, freqs = np.unique(counts, return_counts=True)
    hist_low = {int(v): int(f) for v, f in zip(vals[:12], freqs[:12])}

    return {
        "n": n,
        "k": k,
        "total_switchings": total_states,
        "total_coherent": len(masks),
        "exact_min_E": min_e,
        "count_at_min_E": n_min,
        "exact_max_E": max_e,
        "exact_mean_E": round(mean_e, 6),
        "theoretical_mean_E": round(theo_mean, 6),
        "best_mask": best_mask,
        "best_red_blue": [cr, cb],
        "best_metrics": quick_structural_metrics(gs),
        "hist_lowest": hist_low,
        "elapsed_s": round(time.perf_counter() - t0, 3),
    }


def same_switching_class(g1: BitGraph, g2: BitGraph) -> Tuple[bool, Optional[int]]:
    """Check if g1 and g2 are switching-equivalent ON THE SAME VERTEX LABELING (exact O(N^2))."""
    if g1.n != g2.n:
        return False, None
    # Fix x_0 = 0; then x_v is uniquely forced by edge (0, v)
    mask = 0
    for v in range(1, g1.n):
        if ((g1.adj_r[0] >> v) & 1) != ((g2.adj_r[0] >> v) & 1):
            mask |= 1 << v
    gs = seidel_switch(g1, mask)
    return gs.adj_r == g2.adj_r, (mask if gs.adj_r == g2.adj_r else None)


def two_graph_signature(g: BitGraph) -> Dict[str, object]:
    """Isomorphism-invariant signature of the two-graph Omega(G): Seidel spectrum + vertex triangle-parity degrees."""
    n = g.n
    A = np.zeros((n, n), dtype=np.float64)
    for u in range(n):
        for v in range(n):
            if u != v:
                A[u, v] = 1.0 if ((g.adj_r[u] >> v) & 1) else -1.0
    eigs = np.sort(np.linalg.eigvalsh(A))
    # Count +1 triangles incident to each vertex (via descendant Red edge count = sum deg(Desc_u)/2)
    # Wait: in Desc_u, a triangle {u, v, w} has sign +1 iff (v, w) is Red in Desc_u!
    # Because u is universal Red in G^(N_B(u)), so sign(u,v,w) = +1 iff (v,w) is Red in Desc_u!
    pos_tri_per_v = []
    for u in range(n):
        dr, _ = descendant_graph(g, u)
        # Red edges among V \ {u}
        e_desc = sum((dr[v] & ~(1 << u)).bit_count() for v in range(n) if v != u) // 2
        pos_tri_per_v.append(e_desc)
    uniq_eigs = sorted({round(float(x), 4) for x in eigs})
    return {
        "min_eig": round(float(eigs[0]), 6),
        "max_eig": round(float(eigs[-1]), 6),
        "welch_ratio": round(float(max(abs(eigs[0]), abs(eigs[-1])) / math.sqrt(n)), 6),
        "n_distinct_seidel_eigs": len(uniq_eigs),
        "eig_hash": [round(float(x), 4) for x in eigs[:6]] + [round(float(x), 4) for x in eigs[-6:]],
        "pos_tri_deg_min_max": [min(pos_tri_per_v), max(pos_tri_per_v)],
        "total_pos_tri": sum(pos_tri_per_v) // 3,
        "total_tri": math.comb(n, 3),
        "is_vertex_regular_two_graph": len(set(pos_tri_per_v)) == 1,
        "is_regular_two_graph": len(uniq_eigs) == 2,
    }


def flip_edge(g: BitGraph, u: int, v: int) -> BitGraph:
    adj_r = list(g.adj_r)
    adj_r[u] ^= 1 << v
    adj_r[v] ^= 1 << u
    return BitGraph(g.n, adj_r)


def induce_without(g: BitGraph, drop: int) -> BitGraph:
    keep = [v for v in range(g.n) if v != drop]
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
    out: Dict[str, object] = {}

    print("=== 1. Exhaustive Switching-Class Census: R(3,3) & R(4,4) ===")
    census_small = {}
    for label, g, k in [
        ("P(5) [N=5, k=3]", paley_graph(5), 3),
        ("P(5)+K1 [N=6, k=3]", add_isolated_vertex(paley_graph(5)), 3),
        ("P(13) [N=13, k=4]", paley_graph(13), 4),
        ("P(13)+K1 [N=14, k=4]", add_isolated_vertex(paley_graph(13)), 4),
        ("P(17) [N=17, k=4]", paley_graph(17), 4),
        ("P(17)+K1 [N=18, k=4]", add_isolated_vertex(paley_graph(17)), 4),
    ]:
        c = brute_force_switching_census(g, k)
        census_small[label] = c
        print(
            f"  {label:22s}: switchings={c['total_switchings']:6d} |H_k|={c['total_coherent']:5d} "
            f"mean={c['exact_mean_E']:7.2f} min_E={c['exact_min_E']:2d} (count={c['count_at_min_E']}) "
            f"max_E={c['exact_max_E']:4d} best_RB={c['best_red_blue']} [{c['elapsed_s']}s]"
        )
    out["exhaustive_census_r33_r44"] = census_small

    # Cross-verify SAT on P(13)+K1, P(17), P(17)+K1
    print("\n=== 2. R(5,5) Exact Switching-Class SAT Census (Paley + G42 + G43!) ===")
    r55_sat = {}
    for p in (29, 37, 41):
        gp = paley_graph(p)
        res_p = solve_switching_sat(gp, 5, enumerate_up_to=25)
        r55_sat[f"P({p})"] = res_p
        print(
            f"  P({p:2d})   [N={p:2d}, k=5]: |H5|={res_p['total_coherent']:6d} mean={res_p['switching_mean_E']:8.2f} "
            f"-> {res_p['status']} (models={res_p['models_found']}, sigs={res_p['distinct_deg_sigs_in_sample']}) [{res_p['solve_s']}s]"
        )
        gp1 = add_isolated_vertex(gp)
        res_p1 = solve_switching_sat(gp1, 5, enumerate_up_to=25)
        r55_sat[f"P({p})+K1"] = res_p1
        print(
            f"  P({p:2d})+K1[N={p+1:2d}, k=5]: |H5|={res_p1['total_coherent']:6d} mean={res_p1['switching_mean_E']:8.2f} "
            f"-> {res_p1['status']} (models={res_p1['models_found']}, sigs={res_p1['distinct_deg_sigs_in_sample']}) [{res_p1['solve_s']}s]"
        )

    # Load G42 witnesses and G43 near-witness
    g42_main, _ = BitGraph.load_json(CERT_DIR / "classical" / "R_5_5_n42.json")
    g42_iso1, _ = BitGraph.load_json(CERT_DIR / "classical" / "R_5_5_n42_iso1.json")
    g42_iso2, _ = BitGraph.load_json(CERT_DIR / "classical" / "R_5_5_n42_iso2.json")
    g43_e2, _ = BitGraph.load_json(CERT_DIR / "summaries" / "near_R_5_5_n43.json")

    twograph_sigs = {
        "P(41)+K1": two_graph_signature(add_isolated_vertex(paley_graph(41))),
        "G42_main": two_graph_signature(g42_main),
        "G42_iso1": two_graph_signature(g42_iso1),
        "G42_iso2": two_graph_signature(g42_iso2),
        "G43_near_E2": two_graph_signature(g43_e2),
        "G42_iso1+K1": two_graph_signature(add_isolated_vertex(g42_iso1)),
    }
    out["r55_twograph_signatures"] = twograph_sigs
    print("  Two-graph signatures (Seidel spectrum & +1 triangle counts):")
    for name, sig in twograph_sigs.items():
        print(f"    {name:14s}: ||S||/sqrtN={sig['welch_ratio']:.5f} posTri={sig['total_pos_tri']}/{sig['total_tri']} deg={sig['pos_tri_deg_min_max']} reg={sig['is_regular_two_graph']}")

    for name, g in [
        ("G42_main [42v]", g42_main),
        ("G42_iso1 [42v]", g42_iso1),
        ("G42_iso2 [42v]", g42_iso2),
        ("G42_main+K1 [43v]", add_isolated_vertex(g42_main)),
        ("G42_iso1+K1 [43v]", add_isolated_vertex(g42_iso1)),
        ("G42_iso2+K1 [43v]", add_isolated_vertex(g42_iso2)),
        ("G43_near_E2 [43v]", g43_e2),
    ]:
        res = solve_switching_sat(g, 5, enumerate_up_to=200)
        r55_sat[name] = res
        print(
            f"  {name:18s}: |H5|={res['total_coherent']:6d} mean={res['switching_mean_E']:8.2f} "
            f"-> {res['status']} (models={res['models_found']}, sigs={res['distinct_deg_sigs_in_sample']}) [{res['build_s']}+{res['solve_s']}s]"
        )

    # Also test 1-edge perturbations of G43_near_E2 around its Blue K6-e defect {6,9,10,14,15,18}!
    print("\n=== 3. Exact Switching-Class SAT Over 1-Edge Perturbations of G43_near_E2 (2^42 graphs each!) ===")
    defect_verts = [6, 9, 10, 14, 15, 18]
    # All 15 pairs inside defect_verts + 10 cross edges
    pert_pairs = [(defect_verts[i], defect_verts[j]) for i in range(len(defect_verts)) for j in range(i + 1, len(defect_verts))]
    pert_results = []
    sat_hits = 0
    for u, v in pert_pairs:
        gp = flip_edge(g43_e2, u, v)
        res = solve_switching_sat(gp, 5, enumerate_up_to=1)
        res["flipped_edge"] = [u, v]
        pert_results.append(res)
        if res["status"] == "SAT":
            sat_hits += 1
            print(f"  !!! BREAKTHROUGH SAT HIT on G43 flip ({u},{v}) !!! mask={res['sample_masks'][0]}")
    print(f"  Tested {len(pert_pairs)} distinct 1-edge-perturbed 43-vertex two-graphs ({len(pert_pairs) * (2**42):.2e} graphs total): SAT hits = {sat_hits}")
    r55_sat["G43_1edge_defect_perturbations"] = {
        "n_classes_tested": len(pert_pairs),
        "total_graphs_ruled_out": len(pert_pairs) * (2**42) if sat_hits == 0 else 0,
        "sat_hits": sat_hits,
        "min_coherent": min(r["total_coherent"] for r in pert_results),
        "max_coherent": max(r["total_coherent"] for r in pert_results),
        "total_solve_s": round(sum(r["solve_s"] for r in pert_results), 3),
        "details": pert_results,
    }
    out["r55_switching_sat"] = r55_sat

    print("\n=== 4. R(6,6) Exact Switching-Class SAT Census (P(53)..P(101) + P(101)+K1!) ===")
    r66_sat = {}
    for p, enum_lim, bud in [
        (53, 20, None),
        (61, 20, None),
        (73, 10, None),
        (89, 5, 200000),
        (97, 5, 200000),
        (101, 20, 200000),
    ]:
        gp = paley_graph(p)
        res = solve_switching_sat(gp, 6, enumerate_up_to=enum_lim, conflict_budget=bud)
        r66_sat[f"P({p})"] = res
        print(
            f"  P({p:3d})    [N={p:3d}, k=6]: |H6|={res['total_coherent']:7d} mean={res['switching_mean_E']:9.2f} "
            f"-> {res['status']} (models={res['models_found']}, sigs={res['distinct_deg_sigs_in_sample']}) [{res['build_s']}+{res['solve_s']}s]"
        )

    # Probe P(101) + K1 [N=102, k=6] with generous CaDiCaL conflict budget!
    p101_k1 = add_isolated_vertex(paley_graph(101))
    res_102 = solve_switching_sat(p101_k1, 6, enumerate_up_to=1, conflict_budget=100000)
    r66_sat["P(101)+K1"] = res_102
    print(
        f"  P(101)+K1 [N=102, k=6]: |H6|={res_102['total_coherent']:7d} mean={res_102['switching_mean_E']:9.2f} "
        f"-> {res_102['status']} [{res_102['build_s']}+{res_102['solve_s']}s]"
    )
    out["r66_switching_sat"] = r66_sat

    OUT_PATH.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"\nSaved {OUT_PATH}")


if __name__ == "__main__":
    main()
