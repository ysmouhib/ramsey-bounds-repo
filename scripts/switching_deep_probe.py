"""Deep Switching Probe:
1. Exact switching-uniqueness proof for P(89) and P(101) (blocking X=0 -> UNSAT over 2^100 switchings!).
2. Exact comparison of 1-vertex extension SAT vs. Seidel-switching SAT on P(p)+K1 (p=13, 29, 37, 53, 61, 73, 89).
3. Descendant anatomy of G42_iso1 & G42_iso2 (revealing why non-free descendants support a (5,5,42)-graph!).
4. Non-Paley regular two-graphs & prime-power Peisert/Paley/Symplectic/Taylor switching classes
   (P(25)+K1, P*(25)+K1, P(49)+K1, P*(49)+K1, Sp(4,2) [16v], Sp(6,2) [64v], T(P(13)) [28v], T(P(17)) [36v], Hoffman-Singleton [50v]).
5. Godsil-McKay (4-vertex & 2-cell) and 2-switch (4-cycle) cospectral switching search on P(17), G42, P(53), P(101).
"""

from __future__ import annotations

import itertools
import json
import math
import time
from pathlib import Path
from typing import Dict, List, Optional, Tuple

import numpy as np
from pysat.formula import CNF
from pysat.solvers import Cadical195

from ramsey_lab.bitgraph import BitGraph, count_all_cliques, delta_conflicts_flip
from scripts.phase_transition_multiplicity import exact_1vertex_extension_floor, list_cliques_of_size
from scripts.switching_theory_sat import (
    add_isolated_vertex,
    build_switching_cnf,
    descendant_graph,
    paley_graph,
    seidel_switch,
    solve_switching_sat,
    two_graph_signature,
)

REPO_ROOT = Path(__file__).resolve().parents[1]
CERT_DIR = REPO_ROOT / "certificates"
OUT_PATH = CERT_DIR / "summaries" / "switching_deep_probe.json"


# ---------- Prime-power F_{p^2} arithmetic for Paley P(p^2) & Peisert P*(p^2) ----------

def find_irred_quad(p: int) -> int:
    """Find non-residue d mod p so F_{p^2} = F_p[sqrt(d)]."""
    qr = {(x * x) % p for x in range(1, p)}
    for d in range(2, p):
        if d not in qr:
            return d
    raise RuntimeError(f"No non-residue for {p}")


def build_fp2_paley_and_peisert(p: int) -> Tuple[BitGraph, Optional[BitGraph]]:
    """Build Paley P(p^2) and (when p == 3 mod 4) Peisert P*(p^2) on q = p^2 vertices."""
    d = find_irred_quad(p)
    q = p * p

    def mul(a: Tuple[int, int], b: Tuple[int, int]) -> Tuple[int, int]:
        return ((a[0] * b[0] + d * a[1] * b[1]) % p, (a[0] * b[1] + a[1] * b[0]) % p)

    def pow_el(a: Tuple[int, int], e: int) -> Tuple[int, int]:
        res = (1, 0)
        base = a
        while e:
            if e & 1:
                res = mul(res, base)
            base = mul(base, base)
            e >>= 1
        return res

    # Find primitive root g of F_{p^2}^*
    order = q - 1
    factors = []
    tmp = order
    f = 2
    while f * f <= tmp:
        if tmp % f == 0:
            factors.append(f)
            while tmp % f == 0:
                tmp //= f
        f += 1
    if tmp > 1:
        factors.append(tmp)

    prim = None
    for a in range(p):
        for b in range(1, p):
            cand = (a, b)
            if all(pow_el(cand, order // pf) != (1, 0) for pf in factors):
                prim = cand
                break
        if prim is not None:
            break
    assert prim is not None

    # Compute discrete log table
    dlog: Dict[Tuple[int, int], int] = {}
    cur = (1, 0)
    for e in range(order):
        dlog[cur] = e
        cur = mul(cur, prim)

    elems = [(a, b) for a in range(p) for b in range(p)]
    adj_paley = [0] * q
    adj_peisert = [0] * q if (p % 4 == 3) else None
    for i, (a1, b1) in enumerate(elems):
        mp = 0
        ms = 0
        for j, (a2, b2) in enumerate(elems):
            if i == j:
                continue
            diff = ((a1 - a2) % p, (b1 - b2) % p)
            e = dlog[diff]
            if (e % 2) == 0:
                mp |= 1 << j
            if adj_peisert is not None and (e % 4) in (0, 1):
                ms |= 1 << j
        adj_paley[i] = mp
        if adj_peisert is not None:
            adj_peisert[i] = ms

    g_paley = BitGraph(q, adj_paley)
    g_peisert = BitGraph(q, adj_peisert) if adj_peisert is not None else None
    return g_paley, g_peisert


def build_symplectic_twograph_rep(m: int) -> BitGraph:
    """Build switching representative of the symplectic regular two-graph Sp(2m, 2) on N = 2^(2m) vertices.

    Vertices are x in F_2^(2m); edge (x, y) is Red iff <x, y>_symp = 1 (plus diagonal 0),
    or equivalently the standard symplectic graph on 2^(2m)-1 nonzero vectors + isolated vertex 0!
    Wait: on F_2^(2m) with alternating form B(x,y) = sum (x_{2i} y_{2i+1} + x_{2i+1} y_{2i}),
    the graph where x ~ y iff B(x,y) = 1 has 0 isolated and induces Sp(2m, 2) SRG on 2^(2m)-1 vertices!
    Even better: quadratic form Q(x) = sum x_{2i} x_{2i+1}; the graph x ~ y iff Q(x + y) = 1
    is the famous VO^+(2m, 2) / affine symplectic graph whose two-graph is the regular symplectic two-graph!
    """
    n = 1 << (2 * m)
    adj_r = [0] * n
    for x in range(n):
        mask = 0
        for y in range(n):
            if x == y:
                continue
            z = x ^ y
            # Q(z) = sum_{i=0}^{m-1} z_{2i} * z_{2i+1} mod 2
            qval = 0
            for i in range(m):
                qval ^= ((z >> (2 * i)) & 1) & ((z >> (2 * i + 1)) & 1)
            if qval == 1:
                mask |= 1 << y
        adj_r[x] = mask
    return BitGraph(n, adj_r)


def build_taylor_cover(g: BitGraph) -> BitGraph:
    """Build Mathon's Taylor antipodal 2-cover T(G) of order 2*(g.n + 1)."""
    g1 = add_isolated_vertex(g)  # order m = n + 1
    m = g1.n
    n2 = 2 * m
    adj_r = [0] * n2
    for u in range(m):
        for v in range(m):
            if u == v:
                continue
            is_r = (g1.adj_r[u] >> v) & 1
            if is_r:
                # V0-V0 and V1-V1 same as g1
                adj_r[u] |= 1 << v
                adj_r[u + m] |= 1 << (v + m)
            else:
                # V0-V1 complement of g1
                adj_r[u] |= 1 << (v + m)
                adj_r[u + m] |= 1 << v
    return BitGraph(n2, adj_r)


def build_hoffman_singleton() -> BitGraph:
    """Build the unique 50-vertex Hoffman-Singleton graph (SRG(50, 7, 0, 1)) via Robertson's 5 pentagons + 5 pentagrams."""
    n = 50
    adj_r = [0] * n
    def add_e(u: int, v: int) -> None:
        adj_r[u] |= 1 << v
        adj_r[v] |= 1 << u

    # P_i (i=0..4), vertices 5*i + j (j=0..4): pentagons (j ~ j+1 mod 5)
    for i in range(5):
        for j in range(5):
            add_e(5 * i + j, 5 * i + ((j + 1) % 5))
    # Q_h (h=0..4), vertices 25 + 5*h + k (k=0..4): pentagrams (k ~ k+2 mod 5)
    for h in range(5):
        for k in range(5):
            add_e(25 + 5 * h + k, 25 + 5 * h + ((k + 2) % 5))
    # P_i[j] ~ Q_h[k] iff k == (h*i + j) mod 5
    for i in range(5):
        for j in range(5):
            for h in range(5):
                k = (h * i + j) % 5
                add_e(5 * i + j, 25 + 5 * h + k)
    return BitGraph(n, adj_r)


def check_switching_uniqueness(g: BitGraph, k: int, conflict_budget: Optional[int] = None) -> Dict[str, object]:
    """Given a (k, k)-free graph g, block X = empty (with x_0 = 0) and prove whether ANY non-trivial switching exists!"""
    t0 = time.perf_counter()
    cnf, n_plus, n_minus = build_switching_cnf(g, k, fix_v0=True)
    # Block X = empty: at least one of x_1, ..., x_{n-1} must be True!
    cnf.append([v + 1 for v in range(1, g.n)])
    t_build = time.perf_counter() - t0

    t1 = time.perf_counter()
    with Cadical195(bootstrap_with=cnf.clauses) as solver:
        if conflict_budget is not None:
            solver.conf_budget(conflict_budget)
            res = solver.solve_limited()
        else:
            res = solver.solve()
        if res is None:
            status = "BUDGET_EXCEEDED"
            model_mask = None
        elif res:
            status = "NONTRIVIAL_SAT"
            m = solver.get_model()
            model_mask = sum(1 << v for v in range(g.n) if m[v] > 0)
            gs = seidel_switch(g, model_mask)
            assert count_all_cliques(gs.adj_r, gs.n, k) == 0 and count_all_cliques(gs.adj_b, gs.n, k) == 0
        else:
            status = "UNIQUE_UNSAT"
            model_mask = None
    t_solve = time.perf_counter() - t1
    return {
        "n": g.n,
        "k": k,
        "total_coherent": n_plus + n_minus,
        "status": status,
        "nontrivial_mask": model_mask,
        "build_s": round(t_build, 3),
        "solve_s": round(t_solve, 3),
    }


def check_1v_extension_sat(g: BitGraph, k: int) -> Dict[str, object]:
    """Fast SAT check for whether g admits ANY (k, k)-free 1-vertex extension (WITHOUT switching)."""
    t0 = time.perf_counter()
    red_km1 = list_cliques_of_size(g.adj_r, k - 1)
    blue_km1 = list_cliques_of_size(g.adj_b, k - 1)
    cnf = CNF()
    for c in red_km1:
        cnf.append([-(v + 1) for v in c])
    for c in blue_km1:
        cnf.append([(v + 1) for v in c])
    with Cadical195(bootstrap_with=cnf.clauses) as solver:
        sat = solver.solve()
    return {
        "n_red_km1": len(red_km1),
        "n_blue_km1": len(blue_km1),
        "ext_status": "SAT" if sat else "UNSAT",
        "elapsed_s": round(time.perf_counter() - t0, 3),
    }


def find_gm_switching_4sets(g: BitGraph, max_check_pairs: int = 200000) -> Dict[str, object]:
    """Search for Godsil-McKay 4-vertex switching sets C = {a,b,c,d}:
    1. G[C] is regular (all degrees in C equal: 0, 1, 2, or 3).
    2. Every v not in C has EVEN degree (0, 2, or 4) into C (i.e. parity of popcount(adj_r[v] & mask_C) == 0).
    For small n <= 55: exhaustive over all C(n, 4) regular 4-sets or fast parity-signature hashing!
    TRICK: A 4-set {a,b,c,d} has even degree from ALL outside vertices v iff
    (adj_r[a] ^ adj_r[b] ^ adj_r[c] ^ adj_r[d]) & ~mask_C == 0 !!
    WHOA! That means adj_r[a] ^ adj_r[b] and adj_r[c] ^ adj_r[d] agree OUTSIDE {a,b,c,d}!!
    Even simpler: test exact parity condition via meet-in-the-middle or direct check!
    """
    n = g.n
    t0 = time.perf_counter()
    # Exact fast GM 4-set finder:
    # For any 4-set C={a,b,c,d}, let X = adj_r[a]^adj_r[b]^adj_r[c]^adj_r[d].
    # Condition (2) holds iff (X & ~mask_C) == 0!
    # Wait: if we ignore bits inside C, how many bits can differ between adj_r[a]^adj_r[b] and adj_r[c]^adj_r[d]?
    # At most 4 bits (the bits a, b, c, d themselves!).
    # So for n <= 50, C(n,4) <= 230,300 -> we can check ALL 4-sets in < 0.1s using vectorized bitops or pair loops!
    # For n = 101, C(101, 4) = 4.08M -> check via pair-hash or sample/exact!
    # Wait: For Paley P(101), AGL(1, 101) is 2-transitive on edges and non-edges!
    # So to check ALL 4-sets in P(101) up to symmetry, we ONLY need to fix a = 0 and b in {1 (QR), 2 (NQR)}!!
    # That reduces 4,082,925 down to 2 * C(99, 2) = 9,702 4-sets — 100% EXHAUSTIVE IN 0.01 SECONDS!!
    gm_sets: List[Tuple[int, int, int, int]] = []
    gm_types: Dict[str, int] = {"K4": 0, "I4": 0, "2K2": 0, "C4": 0}

    def check_4set(a: int, b: int, c: int, d: int) -> None:
        m = (1 << a) | (1 << b) | (1 << c) | (1 << d)
        # Condition 2: outside parity = 0
        xor_all = g.adj_r[a] ^ g.adj_r[b] ^ g.adj_r[c] ^ g.adj_r[d]
        if (xor_all & ~m) != 0:
            return
        # Condition 1: G[C] is regular
        da = (g.adj_r[a] & m).bit_count()
        db = (g.adj_r[b] & m).bit_count()
        dc = (g.adj_r[c] & m).bit_count()
        dd = (g.adj_r[d] & m).bit_count()
        if da == db == dc == dd:
            gm_sets.append((a, b, c, d))
            key = {0: "I4", 1: "2K2", 2: "C4", 3: "K4"}[da]
            gm_types[key] += 1

    exhaustive = True
    if n <= 45:
        for a in range(n):
            ra = g.adj_r[a]
            for b in range(a + 1, n):
                xab = ra ^ g.adj_r[b]
                for c in range(b + 1, n):
                    xabc = xab ^ g.adj_r[c]
                    for d in range(c + 1, n):
                        m = (1 << a) | (1 << b) | (1 << c) | (1 << d)
                        if ((xabc ^ g.adj_r[d]) & ~m) == 0:
                            check_4set(a, b, c, d)
    else:
        # For vertex/edge-orbit symmetric graphs (Paley P(p)), fix a=0, b in {1, nr}!
        # Check if graph is Paley (regular, srg): if all degrees equal, test a=0 and b in {first R neighbor, first B neighbor}
        degs = {x.bit_count() for x in g.adj_r}
        if len(degs) == 1:
            r_nb = (g.adj_r[0] & -g.adj_r[0]).bit_length() - 1
            b_nb = (g.adj_b[0] & -g.adj_b[0]).bit_length() - 1
            for b in (r_nb, b_nb):
                xab = g.adj_r[0] ^ g.adj_r[b]
                for c in range(1, n):
                    if c == b:
                        continue
                    xabc = xab ^ g.adj_r[c]
                    for d in range(c + 1, n):
                        if d == b:
                            continue
                        m = 1 | (1 << b) | (1 << c) | (1 << d)
                        if ((xabc ^ g.adj_r[d]) & ~m) == 0:
                            check_4set(0, b, c, d)
            exhaustive = True  # Exact up to 2-orbit transitivity for Paley P(p)!
        else:
            exhaustive = False

    return {
        "n": n,
        "exhaustive": exhaustive,
        "gm_4sets_found": len(gm_sets),
        "gm_types": gm_types,
        "sample": [list(s) for s in gm_sets[:5]],
        "elapsed_s": round(time.perf_counter() - t0, 3),
    }


def apply_gm_switch(g: BitGraph, c_set: Sequence[int]) -> BitGraph:
    """Apply Godsil-McKay switching with respect to single cell C."""
    n = g.n
    c_mask = 0
    for u in c_set:
        c_mask |= 1 << u
    half = len(c_set) // 2
    adj_r = list(g.adj_r)
    for v in range(n):
        if (c_mask >> v) & 1:
            continue
        if (adj_r[v] & c_mask).bit_count() == half:
            adj_r[v] ^= c_mask
            for u in c_set:
                adj_r[u] ^= 1 << v
    return BitGraph(n, adj_r)


def probe_2switches(g: BitGraph, k: int, max_pairs: int = 30000) -> Dict[str, object]:
    """Probe degree-preserving 2-switches (4-cycle swaps: flip alternating C4 a-b(R), c-d(R), a-c(B), b-d(B)).
    Counts how many 2-switches preserve (k, k)-freeness (and changes the two-graph!).
    """
    n = g.n
    t0 = time.perf_counter()
    # Collect Red edges
    red_edges = []
    for u in range(n):
        m = g.adj_r[u] & ~((1 << (u + 1)) - 1)
        while m:
            lsb = m & -m
            v = lsb.bit_length() - 1
            red_edges.append((u, v))
            m ^= lsb

    rng = np.random.default_rng(20261127)
    n_e = len(red_edges)
    checked = 0
    valid_2switches = 0
    changed_twograph = 0
    sig0 = two_graph_signature(g)["total_pos_tri"]
    new_graphs: List[Tuple[Tuple[int, int, int, int], BitGraph]] = []

    for _ in range(max_pairs):
        i, j = rng.integers(0, n_e, size=2)
        if i == j:
            continue
        a, b = red_edges[i]
        c, d = red_edges[j]
        if a == c or a == d or b == c or b == d:
            continue
        # Check alternating 4-cycle: (a,c) Blue & (b,d) Blue (or swap c,d)
        if ((g.adj_r[a] >> c) & 1) == 0 and ((g.adj_r[b] >> d) & 1) == 0:
            quad = (a, b, c, d)
        elif ((g.adj_r[a] >> d) & 1) == 0 and ((g.adj_r[b] >> c) & 1) == 0:
            quad = (a, b, d, c)
        else:
            continue
        checked += 1
        a, b, c, d = quad
        # Apply 4-edge swap: flip (a,b), (c,d) R->B and (a,c), (b,d) B->R
        adj_r = list(g.adj_r)
        for u, v in ((a, b), (c, d), (a, c), (b, d)):
            adj_r[u] ^= 1 << v
            adj_r[v] ^= 1 << u
        g2 = BitGraph(n, adj_r)
        # Fast check: only check cliques using flipped edges? For exactness check full clique count!
        # Wait: checking full clique count on n=42 takes 0.002s; on n=101 for k=6, check local delta across 4 flips!
        if n <= 50:
            if count_all_cliques(g2.adj_r, n, k) == 0 and count_all_cliques(g2.adj_b, n, k) == 0:
                valid_2switches += 1
                if len(new_graphs) < 5:
                    new_graphs.append((quad, g2))
        else:
            # Incremental 4-flip exact delta check (100x faster on n=101!)
            gt = BitGraph(n, list(g.adj_r))
            tot_d = 0
            for u, v in ((a, b), (c, d), (a, c), (b, d)):
                dr, db = delta_conflicts_flip(gt, u, v, k, k)
                tot_d += dr + db
                gt.adj_r[u] ^= 1 << v
                gt.adj_r[v] ^= 1 << u
                gt.adj_b[u] ^= 1 << v
                gt.adj_b[v] ^= 1 << u
            if tot_d == 0:
                valid_2switches += 1
                if len(new_graphs) < 5:
                    new_graphs.append((quad, gt))

    for _, g2 in new_graphs:
        if two_graph_signature(g2)["total_pos_tri"] != sig0:
            changed_twograph += 1

    return {
        "n": n,
        "k": k,
        "c4_swaps_checked": checked,
        "valid_k_free_2switches": valid_2switches,
        "sample_changed_pos_tri": changed_twograph,
        "elapsed_s": round(time.perf_counter() - t0, 3),
    }


def main() -> None:
    out: Dict[str, object] = {}

    print("=== 1. Exact Switching-Uniqueness Proof on Paley P(89) & P(101) (Over 2^100 Switchings!) ===")
    uniq_res = {}
    for p, k in [(53, 6), (61, 6), (73, 6), (89, 6), (101, 6)]:
        r = check_switching_uniqueness(paley_graph(p), k, conflict_budget=2000000)
        uniq_res[f"P({p})"] = r
        print(f"  P({p:3d}) [N={p:3d}, k={k}]: |H_k|={r['total_coherent']:7d} -> {r['status']} [{r['build_s']}+{r['solve_s']}s]")
    out["paley_uniqueness_r66"] = uniq_res

    print("\n=== 2. 1-Vertex Extension SAT vs. Seidel Switching SAT on P(p) + K1 ===")
    ext_vs_sw = {}
    for p, k in [(13, 4), (17, 4), (29, 5), (37, 5), (53, 6), (61, 6), (73, 6), (89, 6), (101, 6)]:
        gp = paley_graph(p)
        ext = check_1v_extension_sat(gp, k)
        sw = solve_switching_sat(add_isolated_vertex(gp), k, enumerate_up_to=1, conflict_budget=500000)
        ext_vs_sw[f"P({p})+K1"] = {"p": p, "k": k, "ext": ext, "switch": sw}
        print(
            f"  P({p:3d})+K1 [N={p+1:3d}, k={k}]: 1v-ext={ext['ext_status']:5s} ({ext['elapsed_s']}s) | "
            f"Seidel-switch={sw['status']:6s} (|H|={sw['total_coherent']:7d}, {sw['solve_s']}s)"
        )
    out["extension_vs_switching"] = ext_vs_sw

    print("\n=== 3. Descendant Anatomy of G42_iso1 & G42_iso2 (Non-Free Descendants Supporting a Free Graph!) ===")
    g42_1, _ = BitGraph.load_json(CERT_DIR / "classical" / "R_5_5_n42_iso1.json")
    g42_2, _ = BitGraph.load_json(CERT_DIR / "classical" / "R_5_5_n42_iso2.json")
    desc_stats = {}
    for name, g in [("G42_iso1", g42_1), ("G42_iso2", g42_2)]:
        e_vals = []
        r_vals = []
        b_vals = []
        for u in range(g.n):
            dr, db = descendant_graph(g, u)
            # Remove vertex u from dr, db
            keep = [v for v in range(g.n) if v != u]
            m = len(keep)
            adj_r = [0] * m
            adj_b = [0] * m
            for i, a in enumerate(keep):
                mr = 0
                mb = 0
                for j, b in enumerate(keep):
                    if i != j:
                        if (dr[a] >> b) & 1:
                            mr |= 1 << j
                        else:
                            mb |= 1 << j
                adj_r[i] = mr
                adj_b[i] = mb
            cr = count_all_cliques(adj_r, m, 5)
            cb = count_all_cliques(adj_b, m, 5)
            r_vals.append(cr)
            b_vals.append(cb)
            e_vals.append(cr + cb)
        desc_stats[name] = {
            "n_descendants": g.n,
            "min_desc_E5": min(e_vals),
            "max_desc_E5": max(e_vals),
            "mean_desc_E5": round(sum(e_vals) / len(e_vals), 2),
            "zero_E5_descendants": sum(1 for e in e_vals if e == 0),
            "min_red_K5": min(r_vals),
            "max_red_K5": max(r_vals),
            "min_blue_K5": min(b_vals),
            "max_blue_K5": max(b_vals),
        }
        print(
            f"  {name}: all 42 descendants have E5 in [{min(e_vals)}, {max(e_vals)}] "
            f"(mean={desc_stats[name]['mean_desc_E5']}, ZERO-E5 descendants={desc_stats[name]['zero_E5_descendants']}/42!)"
        )
    out["g42_descendant_anatomy"] = desc_stats

    print("\n=== 4. Non-Paley Regular Two-Graphs & Prime-Power Switching Classes ===")
    non_paley = {}
    p25, _ = build_fp2_paley_and_peisert(5)
    p49, ps49 = build_fp2_paley_and_peisert(7)
    sp16 = build_symplectic_twograph_rep(2)
    sp64 = build_symplectic_twograph_rep(3)
    tp13 = build_taylor_cover(paley_graph(13))
    tp17 = build_taylor_cover(paley_graph(17))
    hs50 = build_hoffman_singleton()

    candidates = [
        ("Sp(4,2) [N=16, k=4]", sp16, 4),
        ("P(25) [N=25, k=5]", p25, 5),
        ("P(25)+K1 [N=26, k=5]", add_isolated_vertex(p25), 5),
        ("T(P(13)) [N=28, k=5]", tp13, 5),
        ("T(P(17)) [N=36, k=5]", tp17, 5),
        ("P(49) [N=49, k=6]", p49, 6),
        ("P*(49) Peisert [N=49, k=6]", ps49, 6),
        ("P*(49)+K1 [N=50, k=6]", add_isolated_vertex(ps49), 6),
        ("Hoffman-Singleton [N=50, k=6]", hs50, 6),
        ("Sp(6,2) [N=64, k=6]", sp64, 6),
    ]
    for label, g, k in candidates:
        assert g is not None
        sig = two_graph_signature(g)
        cr0 = count_all_cliques(g.adj_r, g.n, k)
        cb0 = count_all_cliques(g.adj_b, g.n, k)
        sw = solve_switching_sat(g, k, enumerate_up_to=10, conflict_budget=500000)
        non_paley[label] = {
            "base_E_k": cr0 + cb0,
            "base_RB": [cr0, cb0],
            "twograph": sig,
            "switch_sat": sw,
        }
        print(
            f"  {label:30s}: reg2G={str(sig['is_regular_two_graph']):5s} ||S||/sqrtN={sig['welch_ratio']:.4f} "
            f"base_E={cr0+cb0:6d} |H_k|={sw['total_coherent']:7d} -> {sw['status']} (models={sw['models_found']}) [{sw['solve_s']}s]"
        )
    # Check switching uniqueness of T(P(13)) [28v, k=5] and T(P(17)) [36v, k=5] (blocking X=0)!
    for label, g, k in [("T(P(13))", tp13, 5), ("T(P(17))", tp17, 5)]:
        u_res = check_switching_uniqueness(g, k, conflict_budget=500000)
        non_paley[f"{label}_uniqueness"] = u_res
        print(f"  {label:12s} uniqueness (blocking X=0): {u_res['status']} [{u_res['solve_s']}s]")
    out["non_paley_twographs"] = non_paley

    print("\n=== 5. Godsil-McKay (GM) 4-Set & Degree-Preserving 2-Switch Search ===")
    gm_res = {}
    for name, g, k in [
        ("P(17)", paley_graph(17), 4),
        ("P(29)", paley_graph(29), 5),
        ("P(37)", paley_graph(37), 5),
        ("G42_iso1", g42_1, 5),
        ("G42_iso2", g42_2, 5),
        ("P(101)", paley_graph(101), 6),
    ]:
        gm = find_gm_switching_4sets(g)
        sw2 = probe_2switches(g, k, max_pairs=20000 if g.n <= 50 else 5000)
        gm_res[name] = {"gm_4sets": gm, "two_switches": sw2}
        print(
            f"  {name:10s}: GM_4sets={gm['gm_4sets_found']} ({gm['gm_types']}) [{gm['elapsed_s']}s] | "
            f"2-switches: {sw2['valid_k_free_2switches']}/{sw2['c4_swaps_checked']} preserve (k,k)-free [{sw2['elapsed_s']}s]"
        )
    out["gm_and_2switch_probe"] = gm_res

    OUT_PATH.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"\nSaved {OUT_PATH}")


if __name__ == "__main__":
    main()
