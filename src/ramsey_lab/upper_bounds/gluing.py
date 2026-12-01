"""McKay-Radziszowski bottom-up canonical bitmask subgraph gluing prover."""

from __future__ import annotations

import time
from dataclasses import dataclass
from itertools import combinations
from typing import Dict, List, Sequence

from ramsey_lab.bitgraph import BitGraph, find_cliques
from ramsey_lab.registry import update_extremal_edges


@dataclass
class GluingReport:
    counts: Dict[str, int]
    r36_proved_upper_bound: int
    r36_17_witness_count: int
    sample_r36_17_witness: BitGraph | None
    elapsed_s: float


def blue_cliques(adj_r: Sequence[int], n: int, k: int) -> List[int]:
    """Return bitmasks of all Blue k-cliques (i.e., Red independent sets of size k)."""
    if k == 0:
        return [0]
    if k > n or k < 0:
        return []
    all_m = (1 << n) - 1
    adj_b = [all_m ^ (1 << i) ^ adj_r[i] for i in range(n)]
    return find_cliques(adj_b, n, k)


def wl_canon(adj: Sequence[int], n: int) -> int:
    """Individualization-refinement canonical bitstring integer for isomorphism deduplication."""
    colors = [adj[i].bit_count() for i in range(n)]

    def refine(cols: List[int]) -> List[int]:
        while True:
            sigs = [
                (cols[i], tuple(sorted(cols[j] for j in range(n) if (adj[i] >> j) & 1)))
                for i in range(n)
            ]
            uniq = {s: idx for idx, s in enumerate(sorted(set(sigs)))}
            new_cols = [uniq[s] for s in sigs]
            if len(set(new_cols)) == len(set(cols)):
                return new_cols
            cols = new_cols

    best: int | None = None

    def search(cols: List[int]) -> None:
        nonlocal best
        cols = refine(cols)
        buckets: Dict[int, List[int]] = {}
        for v, c in enumerate(cols):
            buckets.setdefault(c, []).append(v)
        if len(buckets) == n:
            order = [buckets[c][0] for c in sorted(buckets)]
            code = 0
            for a in range(n):
                row = adj[order[a]]
                for b in range(a + 1, n):
                    code = (code << 1) | ((row >> order[b]) & 1)
            if best is None or code < best:
                best = code
            return
        tc = min((c for c, vs in buckets.items() if len(vs) > 1), key=lambda c: (len(buckets[c]), c))
        for v in buckets[tc]:
            search([c * 2 + (1 if u == v else 0) for u, c in enumerate(cols)])

    search(colors)
    assert best is not None
    return best


def glue_triangle_free(
    h_list: Sequence[Sequence[int]],
    n_h: int,
    t: int,
    d0: int,
    d_min: int,
    d_max: int,
    max_out: int | None = None,
) -> List[List[int]]:
    """Glue star (vertex 0 + Red independent set of size d0) onto canonical (3, t-1, n_h)-graphs."""
    n_g = n_h + d0 + 1
    found: Dict[int, List[int]] = {}
    for adj_h in h_list:
        if max_out is not None and len(found) >= max_out:
            break
        deg_h = [adj_h[v].bit_count() for v in range(n_h)]
        need_lo = [max(0, d_min - deg_h[v]) for v in range(n_h)]
        need_hi = [d_max - deg_h[v] for v in range(n_h)]
        if any(hi < lo or hi < 0 for lo, hi in zip(need_lo, need_hi)):
            continue

        cands: List[int] = []
        for sz in range(max(0, d_min - 1), d_max):
            cands.extend(blue_cliques(adj_h, n_h, sz))

        f_cliques = {k: blue_cliques(adj_h, n_h, t - k) for k in range(1, min(d0, t) + 1)}
        f1 = f_cliques.get(1, [])
        cands = [s for s in cands if all(s & q for q in f1)]
        m = len(cands)
        if not m and d0 > 0:
            continue

        f2 = f_cliques.get(2, [])
        compat = [0] * m
        for i in range(m):
            si = cands[i]
            mask = 0
            for j in range(i, m):
                u = si | cands[j]
                if all(u & q for q in f2):
                    mask |= 1 << j
            compat[i] = mask

        counts = [0] * n_h
        chosen: List[int] = []

        def bt(depth: int, avail: int) -> None:
            if max_out is not None and len(found) >= max_out:
                return
            rem = d0 - depth
            for v in range(n_h):
                if counts[v] > need_hi[v] or counts[v] + rem < need_lo[v]:
                    return
            if depth == d0:
                adj_g = [0] * n_g
                for i in range(1, d0 + 1):
                    adj_g[0] |= 1 << i
                    adj_g[i] |= 1
                    s_mask = chosen[i - 1]
                    for v in range(n_h):
                        if (s_mask >> v) & 1:
                            adj_g[i] |= 1 << (d0 + 1 + v)
                            adj_g[d0 + 1 + v] |= 1 << i
                for v in range(n_h):
                    row = adj_h[v]
                    for w in range(v + 1, n_h):
                        if (row >> w) & 1:
                            adj_g[d0 + 1 + v] |= 1 << (d0 + 1 + w)
                            adj_g[d0 + 1 + w] |= 1 << (d0 + 1 + v)
                kc = wl_canon(adj_g, n_g)
                if kc not in found:
                    found[kc] = adj_g
                return

            mm = avail
            while mm:
                if max_out is not None and len(found) >= max_out:
                    return
                lsb = mm & -mm
                idx = lsb.bit_length() - 1
                mm ^= lsb
                s_mask = cands[idx]
                ok = True
                for k in range(3, depth + 2):
                    fk = f_cliques.get(k, [])
                    if not fk:
                        continue
                    for ps in combinations(chosen, k - 1):
                        u = s_mask
                        for p in ps:
                            u |= p
                        if not all(u & q for q in fk):
                            ok = False
                            break
                    if not ok:
                        break
                if ok:
                    for v in range(n_h):
                        if (s_mask >> v) & 1:
                            counts[v] += 1
                    chosen.append(s_mask)
                    nxt_avail = avail & compat[idx] & ~((1 << idx) - 1)
                    bt(depth + 1, nxt_avail)
                    chosen.pop()
                    for v in range(n_h):
                        if (s_mask >> v) & 1:
                            counts[v] -= 1

        bt(0, (1 << m) - 1)
    return list(found.values())


def _enum_3_3(n: int) -> List[List[int]]:
    res: Dict[int, List[int]] = {}
    edges = list(combinations(range(n), 2))
    for mask in range(1 << len(edges)):
        adj = [0] * n
        for idx, (u, v) in enumerate(edges):
            if (mask >> idx) & 1:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
        if any(adj[u] & adj[v] for u, v in edges if (adj[u] >> v) & 1):
            continue
        if blue_cliques(adj, n, 3):
            continue
        res[wl_canon(adj, n)] = adj
    return list(res.values())


def _dedup(graphs: Sequence[Sequence[int]], n: int) -> List[List[int]]:
    out: Dict[int, List[int]] = {}
    for g in graphs:
        out[wl_canon(g, n)] = list(g)
    return list(out.values())


def build_catalog_and_prove_r36(find_17_witness: bool = True) -> GluingReport:
    """Run exact bottom-up canonical gluing from (3,3) up to proving R(3,6) <= 18."""
    t0 = time.perf_counter()
    g33 = {n: _enum_3_3(n) for n in (3, 4, 5)}

    g34_8 = _dedup(
        glue_triangle_free(g33[5], 5, 4, 2, 2, 3) + glue_triangle_free(g33[4], 4, 4, 3, 3, 3),
        8,
    )
    g34_7 = _dedup(
        glue_triangle_free(g33[5], 5, 4, 1, 1, 3)
        + glue_triangle_free(g33[4], 4, 4, 2, 2, 3)
        + glue_triangle_free(g33[3], 3, 4, 3, 3, 3),
        7,
    )

    g35_13 = glue_triangle_free(g34_8, 8, 5, 4, 4, 4)
    g35_12_d3 = _dedup(
        glue_triangle_free(g34_8, 8, 5, 3, 3, 4) + glue_triangle_free(g34_7, 7, 5, 4, 4, 4),
        12,
    )
    g35_12_20 = [g for g in g35_12_d3 if sum(x.bit_count() for x in g) // 2 == 20]

    # Update verified exact edge bounds from catalog
    if g34_8:
        edges_348 = [sum(x.bit_count() for x in g) // 2 for g in g34_8]
        update_extremal_edges(3, 4, 8, min(edges_348), max(edges_348))
    if g35_13:
        edges_3513 = [sum(x.bit_count() for x in g) // 2 for g in g35_13]
        update_extremal_edges(3, 5, 13, min(edges_3513), max(edges_3513))

    # Prove R(3,6) <= 18:
    # Any (3,6,18)-graph has degrees in [18-14, 6-1] = [4, 5].
    # Case d0 = 4 => H is in (3,5,13); Case d0 = 5 => min_deg=5 => sum deg=90 => H in (3,5,12) has 45 - 5 - 20 = 20 edges & deg_H >= 3!
    g36_18_d4 = glue_triangle_free(g35_13, 13, 6, 4, 4, 5)
    g36_18_d5 = glue_triangle_free(g35_12_20, 12, 6, 5, 5, 5)

    g36_17_list: List[List[int]] = []
    if find_17_witness:
        g36_17_list = glue_triangle_free(g35_12_d3, 12, 6, 4, 3, 5, max_out=8)
        if not g36_17_list:
            g36_17_list = glue_triangle_free(g35_13, 13, 6, 3, 3, 5, max_out=8)

    sample_witness = BitGraph(17, g36_17_list[0]) if g36_17_list else None
    counts = {
        "(3,4,7)": len(g34_7),
        "(3,4,8)": len(g34_8),
        "(3,5,13)": len(g35_13),
        "(3,5,12)_d>=3": len(g35_12_d3),
        "(3,5,12)_e=20": len(g35_12_20),
        "(3,6,18)_d0=4": len(g36_18_d4),
        "(3,6,18)_d0=5": len(g36_18_d5),
    }
    proved = 18 if (len(g36_18_d4) == 0 and len(g36_18_d5) == 0) else 999
    return GluingReport(
        counts=counts,
        r36_proved_upper_bound=proved,
        r36_17_witness_count=len(g36_17_list),
        sample_r36_17_witness=sample_witness,
        elapsed_s=time.perf_counter() - t0,
    )
