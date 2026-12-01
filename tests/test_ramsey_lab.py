"""Unit and property-based tests for ramsey-bounds-lab."""

from __future__ import annotations

import random

from hypothesis import given, settings
from hypothesis import strategies as st

from ramsey_lab.bitgraph import (
    BitGraph,
    count_all_cliques,
    count_cliques_in_mask,
    delta_conflicts_flip,
    goodman_check,
)
from ramsey_lab.gpu_ptx import PtxBatchEvaluator, gpu_is_available
from ramsey_lab.j_ramsey import (
    count_red_j4,
    delta_j4_flip,
    solve_j4_polycirculant_cegar,
    verify_j4_witness,
)
from ramsey_lab.lower_bounds.lns_sat import lns_cegar_repair
from ramsey_lab.lower_bounds.local_search import (
    polycirculant_anchor_counts,
    triangle_free_swap_search,
)
from ramsey_lab.lower_bounds.projection import invariant_fingerprint, project_witness_by_deletion
from ramsey_lab.upper_bounds.cegar_sat import solve_polycirculant_cegar
from ramsey_lab.upper_bounds.degree_lp import analyze_degree_polytope, bootstrap_extremal_table
from ramsey_lab.upper_bounds.gluing import build_catalog_and_prove_r36
from ramsey_lab.verifier import verify_witness


def _paley_17() -> BitGraph:
    qr = {(x * x) % 17 for x in range(1, 17)}
    edges = [(i, j) for i in range(17) for j in range(i + 1, 17) if (j - i) in qr]
    return BitGraph.from_edges(17, edges)


def _c5() -> BitGraph:
    return BitGraph.from_edges(5, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 0)])


@settings(max_examples=120, deadline=None)
@given(
    n=st.integers(min_value=8, max_value=24),
    pair=st.sampled_from([(3, 4), (3, 6), (4, 4), (4, 5), (5, 5)]),
    seed=st.integers(min_value=0, max_value=100000),
    p_red=st.floats(min_value=0.15, max_value=0.75),
)
def test_delta_conflicts_flip_exact(n: int, pair: tuple[int, int], seed: int, p_red: float) -> None:
    s, t = pair
    rng = random.Random(seed)
    edges = [(u, v) for u in range(n) for v in range(u + 1, n) if rng.random() < p_red]
    g = BitGraph.from_edges(n, edges)
    u, v = rng.sample(range(n), 2)

    before_r = count_all_cliques(g.adj_r, n, s)
    before_b = count_all_cliques(g.adj_b, n, t)
    dr, db = delta_conflicts_flip(g, u, v, s, t)

    g.flip(u, v)
    after_r = count_all_cliques(g.adj_r, n, s)
    after_b = count_all_cliques(g.adj_b, n, t)

    assert dr == after_r - before_r
    assert db == after_b - before_b


def test_algebraic_identities_exact() -> None:
    graphs = [_c5(), _paley_17()]
    rng = random.Random(1234)
    for idx in range(20):
        n = 10 + (idx % 10)
        edges = [(u, v) for u in range(n) for v in range(u + 1, n) if rng.random() < 0.4]
        graphs.append(BitGraph.from_edges(n, edges))

    for g in graphs:
        direct_tri, goodman_tri = goodman_check(g)
        assert direct_tri == goodman_tri

        # Universal Degree-Triangle identity: n * E_R - sum(d^2) == sum(e_R(N_B(v))) - 3 * T_R
        n = g.n
        degs = g.degrees_red()
        e_r = g.edge_count_red()
        t_r = count_all_cliques(g.adj_r, n, 3)
        sum_e_nb = 0
        for v in range(n):
            nb_mask = g.adj_b[v]
            # count Red edges inside nb_mask
            rem = nb_mask
            while rem:
                lsb = rem & -rem
                u = lsb.bit_length() - 1
                rem ^= lsb
                sum_e_nb += (g.adj_r[u] & rem).bit_count()
        assert n * e_r - sum(d * d for d in degs) == sum_e_nb - 3 * t_r


def test_dual_verifier_positive_and_negative() -> None:
    c5 = _c5()
    res_c5 = verify_witness(c5, 3, 3)
    assert res_c5.passed and res_c5.bitmask_ok and res_c5.sat_ok

    p17 = _paley_17()
    res_p17 = verify_witness(p17, 4, 4)
    assert res_p17.passed and res_p17.bitmask_ok and res_p17.sat_ok

    # Plant Red K_4 inside Paley-17
    bad_red = p17.copy()
    for u in range(4):
        for v in range(u + 1, 4):
            bad_red.set_red(u, v)
    res_bad_r = verify_witness(bad_red, 4, 4)
    assert not res_bad_r.passed
    assert not res_bad_r.bitmask_ok
    assert not res_bad_r.sat_ok
    assert res_bad_r.sat_red_witness is not None

    # Plant Blue K_4 inside Paley-17
    bad_blue = p17.copy()
    for u in range(4):
        for v in range(u + 1, 4):
            bad_blue.set_blue(u, v)
    res_bad_b = verify_witness(bad_blue, 4, 4)
    assert not res_bad_b.passed
    assert not res_bad_b.bitmask_ok
    assert not res_bad_b.sat_ok
    assert res_bad_b.sat_blue_witness is not None


def test_graph6_and_json_roundtrip(tmp_path) -> None:
    p17 = _paley_17()
    g6 = p17.to_graph6()
    decoded = BitGraph.from_graph6(g6)
    assert decoded.adj_r == p17.adj_r

    out_file = tmp_path / "paley17.json"
    p17.save_json(out_file, metadata={"s": 4, "t": 4})
    loaded, meta = BitGraph.load_json(out_file)
    assert loaded.adj_r == p17.adj_r
    assert meta["s"] == 4


def test_exact_upper_bound_proofs_and_frontier_feasibility() -> None:
    for s, t, n in [(3, 3, 6), (3, 4, 9), (3, 5, 14), (4, 4, 18)]:
        lp = analyze_degree_polytope(s, t, n)
        assert not lp.feasible, f"Expected R({s},{t}) <= {n} UNSAT, got {lp}"

    # Sanity check: known satisfiable frontier orders MUST remain feasible
    for s, t, n in [(3, 10, 39), (3, 11, 46), (4, 6, 35), (5, 5, 42)]:
        lp = analyze_degree_polytope(s, t, n)
        assert lp.feasible, f"Unsound polytope UNSAT on known satisfiable ({s},{t},{n})!"

    rep = build_catalog_and_prove_r36(find_17_witness=True)
    assert rep.counts["(3,4,8)"] == 3
    assert rep.counts["(3,5,13)"] == 1
    assert rep.r36_proved_upper_bound == 18
    assert rep.sample_r36_17_witness is not None
    assert verify_witness(rep.sample_r36_17_witness, 3, 6).passed


def test_cegar_sat_soundness() -> None:
    res_sat = solve_polycirculant_cegar(4, 4, 1, 17, max_iters=500, time_limit_s=5.0)
    assert res_sat.status == "SAT"
    assert res_sat.verified
    assert res_sat.witness is not None
    assert verify_witness(res_sat.witness, 4, 4).passed

    lp40 = analyze_degree_polytope(3, 10, 40)
    res_unsat = solve_polycirculant_cegar(
        3, 10, 1, 40, d_min=lp40.d_min, d_max=lp40.d_max, max_iters=2000, time_limit_s=5.0
    )
    assert res_unsat.status == "UNSAT"


def test_capped_clique_count_invariants() -> None:
    rng = random.Random(77)
    for k in (1, 2, 3, 4, 5):
        g = BitGraph.from_edges(16, [(u, v) for u in range(16) for v in range(u + 1, 16) if rng.random() < 0.55])
        mask = (1 << 16) - 1
        exact = count_cliques_in_mask(g.adj_r, mask, k)
        for cap in (1, 3, 10, 50):
            capped = count_cliques_in_mask(g.adj_r, mask, k, cap=cap)
            if exact <= cap:
                assert capped == exact
            else:
                assert capped >= cap


def test_polycirculant_anchor_counts_zero_equivalence() -> None:
    p17 = _paley_17()
    assert polycirculant_anchor_counts(p17, 1, 17, 4, 4) == (0, 0)
    res22 = solve_polycirculant_cegar(3, 7, 2, 11, max_iters=500, time_limit_s=5.0)
    assert res22.status == "SAT" and res22.witness is not None
    assert polycirculant_anchor_counts(res22.witness, 2, 11, 3, 7) == (0, 0)
    # Perturb 1 orbit -> anchor count > 0 iff global count > 0
    bad = res22.witness.copy()
    for x in range(11):
        bad.flip(x, (x + 1) % 11)
    ar, ab = polycirculant_anchor_counts(bad, 2, 11, 3, 7)
    gr = count_all_cliques(bad.adj_r, 22, 3)
    gb = count_all_cliques(bad.adj_b, 22, 7)
    assert (ar + ab > 0) == (gr + gb > 0)


def test_triangle_free_swap_search_solves_and_preserves_invariant() -> None:
    res = triangle_free_swap_search(t=6, n=17, d_min=3, d_max=5, max_steps=3000, time_limit_s=5.0, seed=19)
    assert count_all_cliques(res.best_graph.adj_r, 17, 3) == 0
    assert res.solved and res.verified
    assert verify_witness(res.best_graph, 3, 6).passed


def test_lns_cegar_repair_fixes_perturbed_paley17() -> None:
    bad = _paley_17()
    # Flip 3 edges to introduce conflicts
    bad.flip(0, 1)
    bad.flip(2, 5)
    bad.flip(7, 11)
    assert count_all_cliques(bad.adj_r, 17, 4) + count_all_cliques(bad.adj_b, 17, 4) > 0
    repaired = lns_cegar_repair(bad, s=4, t=4, free_budget=80, trials=6, time_limit_s=3.0, seed=5)
    assert repaired.solved and repaired.verified
    assert verify_witness(repaired.best_graph, 4, 4).passed


def test_bootstrap_extremal_table_tightens_and_remains_sound() -> None:
    bootstrap_extremal_table()
    for s, t, n in [(3, 10, 39), (3, 11, 46), (4, 6, 35), (5, 5, 42)]:
        lp = analyze_degree_polytope(s, t, n)
        assert lp.feasible, f"Bootstrapped polytope became falsely UNSAT on ({s},{t},{n})!"
    lp40 = analyze_degree_polytope(3, 10, 40)
    assert lp40.feasible and lp40.e_r_min is not None and lp40.e_r_min >= 148


def test_directional_delta_capping_preserves_destroyed_cliques() -> None:
    rng = random.Random(314)
    g = BitGraph.from_edges(18, [(u, v) for u in range(18) for v in range(u + 1, 18) if rng.random() < 0.45])
    for u in range(18):
        for v in range(u + 1, 18):
            exact_dr, exact_db = delta_conflicts_flip(g, u, v, 3, 6)
            cap_dr, cap_db = delta_conflicts_flip(g, u, v, 3, 6, cap_r=2, cap_b=2)
            if g.has_red_edge(u, v):
                assert cap_dr == exact_dr  # Red destroyed count MUST remain exact!
            else:
                assert cap_db == exact_db  # Blue destroyed count MUST remain exact!


def test_overshoot_projection_recovers_verified_witness() -> None:
    # Construct a 1-conflict 18-vertex (4,4) graph by appending vertex 17 onto Paley-17 with a Red K4
    p17 = _paley_17()
    adj_r = list(p17.adj_r) + [0]
    g18 = BitGraph(18, adj_r)
    # Connect vertex 17 in Red to a Red K3 inside Paley-17 (say find one, or make 0,1,2 Red and connect 17 to 0,1,2 -> 1+ Red K4)
    # Simpler: perturb Paley-17 -> add vertex 17 all-Blue? No, if vertex 17 is Blue to a Blue K3, creates Blue K4s containing 17!
    # Every Blue K4 contains vertex 17, so dropping vertex 17 MUST recover Paley-17!
    for u in range(17):
        if u % 2 == 0:
            g18.set_red(17, u)
    projs = project_witness_by_deletion(g18, 4, 4, max_drop=1)
    assert projs, "Expected deletion of vertex 17 to project to verified (4,4,17) witness!"
    assert any(dtup == (17,) for dtup, _ in projs)
    for _, sg in projs:
        assert verify_witness(sg, 4, 4).passed
        assert invariant_fingerprint(sg) == invariant_fingerprint(p17)


def test_gpu_ptx_matches_cpu_exact() -> None:
    if not gpu_is_available():
        return
    import numpy as np

    rng = random.Random(909)
    for (s, t, n) in [(3, 4, 14), (4, 4, 18), (4, 5, 22), (4, 6, 26), (5, 5, 26), (4, 7, 28)]:
        batch = 6
        graphs = [
            BitGraph.from_edges(n, [(u, v) for u in range(n) for v in range(u + 1, n) if rng.random() < 0.45])
            for _ in range(batch)
        ]
        adj_r = np.zeros((batch, 64), dtype=np.uint64)
        adj_b = np.zeros((batch, 64), dtype=np.uint64)
        for bi, g in enumerate(graphs):
            for u in range(n):
                adj_r[bi, u] = np.uint64(g.adj_r[u])
                adj_b[bi, u] = np.uint64(g.adj_b[u])

        ev = PtxBatchEvaluator(s, t, n, batch)
        try:
            gpu_dr, gpu_db = ev.eval_batch(adj_r, adj_b)
            for bi, g in enumerate(graphs):
                for ei in range(ev.num_edges):
                    u = int(ev.u_list[ei])
                    v = int(ev.v_list[ei])
                    cpu_dr, cpu_db = delta_conflicts_flip(g, u, v, s, t)
                    assert int(gpu_dr[bi, ei]) == cpu_dr, f"dr mismatch ({s},{t}) n={n} e=({u},{v})"
                    assert int(gpu_db[bi, ei]) == cpu_db, f"db mismatch ({s},{t}) n={n} e=({u},{v})"
        finally:
            ev.close()


def test_symmetry_broken_cegar_preserves_sat_witnesses() -> None:
    for (s, t, b, m, dmin, dmax) in [(4, 4, 1, 17, 8, 8), (3, 7, 2, 11, 5, 6), (5, 5, 1, 41, 20, 20)]:
        res = solve_polycirculant_cegar(
            s, t, b, m, d_min=dmin, d_max=dmax, max_iters=1500, time_limit_s=5.0, symmetry_break=True
        )
        assert res.status == "SAT" and res.verified and res.witness is not None
        assert verify_witness(res.witness, s, t).passed


def test_j4_ramsey_delta_and_dual_verifier() -> None:
    rng = random.Random(515)
    g = BitGraph.from_edges(12, [(u, v) for u in range(12) for v in range(u + 1, 12) if rng.random() < 0.45])
    for u, v in [(0, 1), (2, 7), (4, 9), (5, 11)]:
        before_j4 = count_red_j4(g)
        before_b = count_all_cliques(g.adj_b, 12, 4)
        dj, db = delta_j4_flip(g, u, v, t=4)
        g.flip(u, v)
        assert dj == count_red_j4(g) - before_j4
        assert db == count_all_cliques(g.adj_b, 12, 4) - before_b

    # Positive test: recover J_4-free K_4-free on n=10 (R(J_4, K_4) = 11) via 2x5 bicirculant (1x10 is UNSAT)
    res10_u = solve_j4_polycirculant_cegar(t=4, b=1, m=10, max_iters=500, time_limit_s=5.0)
    assert res10_u.status == "UNSAT"
    res10 = solve_j4_polycirculant_cegar(t=4, b=2, m=5, max_iters=500, time_limit_s=5.0)
    assert res10.status == "SAT" and res10.witness is not None
    ver_ok = verify_j4_witness(res10.witness, t=4)
    assert ver_ok.passed and ver_ok.bitmask_ok and ver_ok.sat_ok

    # Negative test: plant a Red K_4 - e (5 edges on 0,1,2,3)
    bad = res10.witness.copy()
    for a, b in [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3)]:
        bad.set_red(a, b)
    ver_bad = verify_j4_witness(bad, t=4)
    assert not ver_bad.passed and not ver_bad.bitmask_ok and not ver_bad.sat_ok





def test_book_ramsey_b11_b11_equals_46():
    """R(B_11, B_11) = 46: verified 45-vertex Mathon witness + exact Goodman upper bound at N = 46."""
    import json
    from math import comb
    from pathlib import Path

    import numpy as np

    from ramsey_lab.books import (
        graph6_to_adj,
        solve_book_block_cayley,
        srg_parameters,
        verify_book_witness_bitset,
        verify_book_witness_matrix,
    )

    data = json.loads((Path(__file__).resolve().parent.parent / "certificates" / "books" / "B11_B11_n45.json").read_text(encoding="utf-8"))
    A = np.array([[int(c) for c in r] for r in data["adjacency_rows"]], dtype=np.int64)
    assert np.array_equal(graph6_to_adj(data["graph6"]), A)
    assert srg_parameters(A) == (45, 22, 10, 11)
    v1 = verify_book_witness_matrix(A, 11, 11)
    v2 = verify_book_witness_bitset([int(r[::-1], 2) for r in data["adjacency_rows"]], 45, 11, 11)
    assert v1.passed and v2.passed and (v1.max_red_codegree, v1.max_blue_codegree) == (10, 10)
    assert not verify_book_witness_matrix(A, 10, 10).passed  # tight: B_10 does occur

    def goodman(N):
        lo, hi = (N - 1) // 2, (N - 1) - (N - 1) // 2
        return -(-(2 * comb(N, 3) - N * lo * hi) // 2)

    assert goodman(46) > (10 * comb(46, 2)) // 3  # every 2-coloring of K_46 has a mono B_11
    assert goodman(45) == (10 * comb(45, 2)) // 3  # equality case at 45 (forces srg(45,22,10,11))

    # Book SAT encoder sanity: Paley(17) witness for R(B4,B4) >= 18, and n = 18 circulant is UNSAT.
    r17 = solve_book_block_cayley(4, 4, 1, (17,))
    assert r17.status == "SAT" and verify_book_witness_matrix(r17.adj, 4, 4).passed
    assert solve_book_block_cayley(4, 4, 1, (18,)).status == "UNSAT"


def test_new_exact_book_ramsey_nm2():
    """Verify new exact values R(B_20, B_22)=85, R(B_21, B_23)=89, R(B_22, B_24)=93 (both bounds)."""
    import json
    from math import comb, isqrt
    from pathlib import Path

    import numpy as np

    from ramsey_lab.books import verify_book_witness_bitset, verify_book_witness_matrix

    books_dir = Path(__file__).resolve().parent.parent / "certificates" / "books"
    for n, fname in [
        (22, "R_B20_B22_eq_85.json"),
        (23, "R_B21_B23_eq_89.json"),
        (24, "R_B22_B24_eq_93.json"),
    ]:
        s, t, N = n - 2, n, 4 * n - 3
        # Exact upper bound R(B_{n-2}, B_n) <= 4n - 3 (Goodman equality -> infeasible SRG)
        rhs = 6 * comb(N, 3) - 2 * (t - 1) * comb(N, 2)
        vals = [(3 * d * (N - 1 - d) - 2 * d, d) for d in range(N)]
        mx = max(v for v, _ in vals)
        assert N * mx == rhs
        assert [d for v, d in vals if v == mx] == [2 * n - 2]
        delta = 4 * n + 1
        assert isqrt(delta) ** 2 != delta  # irrational eigenvalues -> nonzero trace contradiction

        # Lower bound witness verification (matrix + bitset)
        data = json.loads((books_dir / fname).read_text(encoding="utf-8"))
        m = int(data["m"])
        assert m == 2 * n - 2 and int(data["order"]) == 4 * n - 4
        d11 = set(data["D11"])
        d12 = set(data["D12"])
        assert 0 not in d11 and all((m - d) in d11 for d in d11)
        d22 = set(range(1, m)) - d11
        v = 2 * m
        A = np.zeros((v, v), dtype=np.int64)
        for i in range(m):
            for j in range(m):
                df = (j - i) % m
                if df in d11:
                    A[i, j] = 1
                if df in d22:
                    A[m + i, m + j] = 1
                if df in d12:
                    A[i, m + j] = A[m + j, i] = 1
        v_mat = verify_book_witness_matrix(A, s, t)
        rows_bits = [sum(int(A[u, w]) << w for w in range(v)) for u in range(v)]
        v_bit = verify_book_witness_bitset(rows_bits, v, s, t)
        assert v_mat.passed and v_bit.passed
        assert (v_mat.max_red_codegree, v_mat.max_blue_codegree) == (s - 1, t - 1)
        assert (v_bit.max_red_codegree, v_bit.max_blue_codegree) == (s - 1, t - 1)


def test_gpu_bwls_ptx_parity():
    """Verify native CUDA PTX BWLS kernel matches exact CPU autocorrelation & excess bit-for-bit."""
    from ramsey_lab.gpu_ptx import gpu_is_available

    if not gpu_is_available():
        return
    import json
    from pathlib import Path

    import numpy as np

    from ramsey_lab.book_gpu_ptx import GpuBwlsEngine, exact_nbb_and_excess

    cands = json.loads(
        (Path(__file__).resolve().parent.parent / "certificates" / "summaries" / "phase_a_candidates.json").read_text(
            encoding="utf-8"
        )
    )["40"]
    v, P, W = cands[0]["v"], cands[0]["n"] - 1, 16
    caps = [np.array(c["cap_B"], dtype=np.int32) for c in cands[:2]]
    eng = GpuBwlsEngine(v, P, W)
    try:
        cidx, _ = eng.init_walkers(caps, b_size=P, seed=77)
        cur_E, best_E, _ = eng.step_chunk(n_steps=40, step0=1)
        B_cur, N_cur, best_B = eng.read_buffers()
        for w in range(W):
            cap = caps[cidx[w]]
            cpu_N, cpu_E = exact_nbb_and_excess(B_cur[w], cap)
            assert int(B_cur[w].sum()) == P
            assert np.array_equal(N_cur[w], cpu_N)
            assert int(cur_E[w]) == cpu_E
            _, cpu_best_E = exact_nbb_and_excess(best_B[w], cap)
            assert int(best_E[w]) == cpu_best_E
    finally:
        eng.close()


def test_paley_eps_k4_identity_and_taylor_doubling():
    """Verify Evans-Pulham-Sheehan exact K_4 identity and Mathon Paley-Taylor doubling T(P(p))."""
    import sys
    from pathlib import Path

    repo_root = Path(__file__).resolve().parent.parent
    if str(repo_root) not in sys.path:
        sys.path.insert(0, str(repo_root))

    from scripts.cyclotomic_paley_sweep import gaussian_rep, is_prime
    from scripts.diagonal_anatomy import build_paley_taylor_adj, verify_taylor_cliques

    # 1. Exact EPS identity 64 * e(N(0) cap N(1)) == (p-9)^2 - 16*y^2 == (p-9)^2 - 4p + 4x^2
    for p in range(5, 200, 4):
        if not is_prime(p):
            continue
        qr = set((t * t) % p for t in range(1, p))
        cn = [u for u in qr if (u - 1) % p in qr]
        e_cn = sum(1 for i, u in enumerate(cn) for v in cn[i + 1 :] if (u - v) % p in qr)
        x, y = gaussian_rep(p)
        assert 64 * e_cn == (p - 9) ** 2 - 16 * y * y
        assert 64 * e_cn == (p - 9) ** 2 - 4 * p + 4 * x * x

    # 2. Mathon Paley-Taylor double covers T(P(5)), T(P(17)), T(P(101))
    for p, expected_om in [(5, 3), (17, 4), (101, 6)]:
        T = build_paley_taylor_adj(p)
        assert T.shape == (2 * (p + 1), 2 * (p + 1))
        om, al = verify_taylor_cliques(p, T)
        assert om == expected_om and al == expected_om


def test_seidel_switching_invariants_and_f2_gm_obstruction():
    """Verify Seidel group action, triangle-parity invariance, switching mean identity,
    Taylor 2-lift bijection, P(17) switching uniqueness, and F_2 Paley GM dichotomy."""
    import sys
    from pathlib import Path
    import numpy as np

    repo_root = Path(__file__).resolve().parent.parent
    if str(repo_root) not in sys.path:
        sys.path.insert(0, str(repo_root))

    from scripts.switching_theory_sat import (
        add_isolated_vertex,
        brute_force_switching_census,
        paley_graph,
        seidel_switch,
        two_graph_signature,
    )
    from scripts.switching_universality_and_taylor204 import verify_taylor_2lift_bijection

    # 1. Group action, involution, and triangle-parity invariance on P(13)
    g13 = paley_graph(13)
    sig0 = two_graph_signature(g13)
    m1, m2 = 0b1011001010110, 0b0110110011001
    g_s1 = seidel_switch(g13, m1)
    assert seidel_switch(g_s1, m1).adj_r == g13.adj_r
    assert seidel_switch(g_s1, m2).adj_r == seidel_switch(g13, m1 ^ m2).adj_r
    assert seidel_switch(g13, ((1 << 13) - 1) ^ m1).adj_r == g_s1.adj_r
    sig1 = two_graph_signature(g_s1)
    assert sig1["total_pos_tri"] == sig0["total_pos_tri"]
    assert abs(sig1["welch_ratio"] - sig0["welch_ratio"]) < 1e-5

    # 2. Exact exhaustive switching-class mean identity & switching singularity on P(13) & P(5)+K1
    c5 = brute_force_switching_census(add_isolated_vertex(paley_graph(5)), 3)
    assert c5["exact_min_E"] == 5 and c5["exact_max_E"] == 5 and c5["count_at_min_E"] == 32
    c13 = brute_force_switching_census(g13, 4)
    assert c13["exact_min_E"] == 0 and c13["count_at_min_E"] == 1
    assert abs(c13["exact_mean_E"] - c13["total_coherent"] / 8.0) < 1e-9

    # 3. Exact Taylor 2-lift clique bijection on T(P(5)) and T(P(13))
    ver = verify_taylor_2lift_bijection()
    assert ver["T(P(5))_k4"]["exact_set_match"] and ver["T(P(13))_k5"]["exact_set_match"]

    # 4. Exact F_2 Paley mod-8 dichotomy (A^2+A+I == J for p==5 mod 8; A^2 == A for p==1 mod 8)
    for p in (5, 13, 17, 29, 37, 41):
        gp = paley_graph(p)
        A = np.array([[(gp.adj_r[u] >> v) & 1 for v in range(p)] for u in range(p)], dtype=np.int32)
        A2 = (A @ A) % 2
        if p % 8 == 5:
            assert np.array_equal((A2 + A + np.eye(p, dtype=np.int32)) % 2, np.ones((p, p), dtype=np.int32))
        else:
            assert np.array_equal(A2, A)


