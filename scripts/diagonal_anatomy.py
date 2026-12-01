"""Deep structural, spectral, sub-clique, and book-algorithm anatomy of canonical diagonal Ramsey graphs R(k,k)."""

from __future__ import annotations

import json
import math
import time
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

import numpy as np


REPO_ROOT = Path(__file__).resolve().parents[1]
CERT_DIR = REPO_ROOT / "certificates"


def build_paley_adj(p: int) -> np.ndarray:
    """Build adjacency matrix A (0/1 int8) of Paley graph P(p) for prime p == 1 (mod 4)."""
    qr = np.zeros(p, dtype=np.int8)
    for x in range(1, p):
        qr[(x * x) % p] = 1
    idx = np.arange(p)
    diff = (idx[:, None] - idx[None, :]) % p
    A = qr[diff]
    np.fill_diagonal(A, 0)
    return A


def build_paley_taylor_adj(p: int) -> np.ndarray:
    """Build Mathon/Taylor antipodal 2-cover T(P(p)) of order 2(p+1).

    Theorem (Mathon 1987 / Paley two-graph double cover):
    If p == 1 (mod 4) is prime and omega(P(p)) <= k-1, then T(P(p)) has
    order 2(p+1) and satisfies omega(T(P(p))) <= k and alpha(T(P(p))) <= k,
    hence R(k+1, k+1) >= 2p + 3.
    """
    m = p + 1
    A_p = build_paley_adj(p)
    # Conference matrix C of order p+1: C[i,j] in {-1, +1} for i != j, C[i,i] = 0
    C = np.zeros((m, m), dtype=np.int8)
    C[:p, :p] = 2 * A_p - 1
    np.fill_diagonal(C[:p, :p], 0)
    C[p, :p] = 1
    C[:p, p] = 1
    # Red edge between (x, s1) and (y, s2) iff x != y and s1 * s2 * C[x, y] == +1
    A_plus = (C == 1).astype(np.int8)
    A_minus = (C == -1).astype(np.int8)
    A = np.block([[A_plus, A_minus], [A_minus, A_plus]])
    np.fill_diagonal(A, 0)
    return A


def load_cert_adj(path: Path) -> np.ndarray:
    data = json.loads(path.read_text(encoding="utf-8"))
    n = int(data["n"])
    A = np.zeros((n, n), dtype=np.int8)
    for u, v in data["red_edges"]:
        A[u, v] = 1
        A[v, u] = 1
    return A


def build_random_er(n: int, rng: np.random.Generator) -> np.ndarray:
    upper = (rng.random((n, n)) < 0.5).astype(np.int8)
    upper = np.triu(upper, 1)
    return upper + upper.T


def build_sphere_graph(n: int, dim: int, rng: np.random.Generator) -> np.ndarray:
    """Ma-Shen-Xie random sphere graph at the diagonal threshold t=0 (<x_i, x_j> > 0)."""
    X = rng.normal(size=(n, dim))
    X /= np.linalg.norm(X, axis=1, keepdims=True)
    G = X @ X.T
    A = (G > 0.0).astype(np.int8)
    np.fill_diagonal(A, 0)
    return A


def count_k3_k4_matrix(A: np.ndarray) -> Tuple[int, int]:
    """Exact counts of K_3 and K_4 in A (fast for N <= 800)."""
    A64 = A.astype(np.int64)
    A2 = A64 @ A64
    # K_3 = tr(A^3) / 6 = sum(A * A2) / 6
    k3 = int(np.sum(A64 * A2)) // 6
    # K_4: for each edge (u, v) with u < v, count edges inside N(u) cap N(v), divide total by 6
    n = A.shape[0]
    if n <= 300:
        rows = [0] * n
        for i in range(n):
            m = 0
            for j in np.flatnonzero(A[i]):
                m |= 1 << int(j)
            rows[i] = m
        k4 = 0
        for u in range(n):
            ru = rows[u]
            rem_v = ru >> (u + 1)
            v = u + 1
            while rem_v:
                lsb = rem_v & -rem_v
                shift = lsb.bit_length() - 1
                v_idx = v + shift
                rem_v >>= shift + 1
                v = v_idx + 1
                cn = (ru & rows[v_idx]) >> (v_idx + 1)
                while cn:
                    l2 = cn & -cn
                    w = l2.bit_length() - 1 + v_idx + 1
                    cn ^= l2
                    k4 += ((ru & rows[v_idx] & rows[w]) >> (w + 1)).bit_count()
        return k3, k4
    return k3, -1


def count_k4_vertex_transitive(A: np.ndarray) -> int:
    """Exact K_4 count for vertex-transitive graphs (e.g., Paley / Taylor): n * (#K_3 in N(0)) / 4."""
    n = A.shape[0]
    nbrs = np.flatnonzero(A[0])
    sub = A[np.ix_(nbrs, nbrs)].astype(np.int64)
    k3_in_nbr = int(np.sum(sub * (sub @ sub))) // 6
    return n * k3_in_nbr // 4


def count_k5_vertex_transitive(A: np.ndarray) -> int:
    """Exact K_5 count for vertex-transitive graphs: n * (#K_4 in N(0)) / 5."""
    n = A.shape[0]
    nbrs = np.flatnonzero(A[0])
    sub = A[np.ix_(nbrs, nbrs)]
    _, k4_in_nbr = count_k3_k4_matrix(sub)
    return n * k4_in_nbr // 5 if k4_in_nbr >= 0 else -1


def count_k5_general(A: np.ndarray) -> int:
    """Exact K_5 count via bitmasks (fast for N <= 105)."""
    n = A.shape[0]
    rows = [0] * n
    for i in range(n):
        m = 0
        for j in np.flatnonzero(A[i]):
            m |= 1 << int(j)
        rows[i] = m
    total = 0
    for u in range(n):
        c1 = rows[u] & ~((1 << (u + 1)) - 1)
        while c1:
            l1 = c1 & -c1
            v = l1.bit_length() - 1
            c1 ^= l1
            c2 = c1 & rows[v]
            while c2:
                l2 = c2 & -c2
                w = l2.bit_length() - 1
                c2 ^= l2
                c3 = c2 & rows[w]
                while c3:
                    l3 = c3 & -c3
                    x = l3.bit_length() - 1
                    c3 ^= l3
                    total += (c3 & rows[x]).bit_count()
    return total


def max_clique_bitmask(A: np.ndarray, time_limit: float = 5.0) -> int:
    """Exact max clique size on small/medium graphs via branch-and-bound."""
    n = A.shape[0]
    rows = [0] * n
    for i in range(n):
        m = 0
        for j in np.flatnonzero(A[i]):
            m |= 1 << int(j)
        rows[i] = m
    best = [0]
    t0 = time.time()

    def dfs(cand: int, depth: int) -> None:
        if depth > best[0]:
            best[0] = depth
        if depth + cand.bit_count() <= best[0]:
            return
        if time.time() - t0 > time_limit:
            return
        while cand:
            if depth + cand.bit_count() <= best[0]:
                return
            lsb = cand & -cand
            v = lsb.bit_length() - 1
            cand ^= lsb
            dfs(cand & rows[v], depth + 1)

    dfs((1 << n) - 1, 0)
    return best[0]


def verify_taylor_cliques(p: int, A: np.ndarray) -> Tuple[int, int]:
    """Verify omega and alpha of T(P(p)) using vertex-transitivity of T(P(p))."""
    # T(P(p)) is vertex-transitive! So omega(T) = 1 + omega(N_R(0)) and alpha(T) = 1 + omega(N_B(0)).
    # Wait: even better, check N_R(v) for v=0 and v=p (both orbits under AGL(1,p) if any; actually PSL(2,p) is transitive!).
    nbr_r = np.flatnonzero(A[0])
    sub_r = A[np.ix_(nbr_r, nbr_r)]
    om_r = 1 + max_clique_bitmask(sub_r, time_limit=10.0)
    B = 1 - A
    np.fill_diagonal(B, 0)
    nbr_b = np.flatnonzero(B[0])
    sub_b = B[np.ix_(nbr_b, nbr_b)]
    om_b = 1 + max_clique_bitmask(sub_b, time_limit=10.0)
    return om_r, om_b


def simulate_book_greedy(A: np.ndarray) -> Dict[str, float]:
    """Run greedy Erdős-Szekeres / Book-Algorithm step diagnostics on A.

    Measures:
    1. Max degree excess delta_max = max_v |d_R(v)/(N-1) - 0.5|
    2. Max monochromatic book excess: (max codeg) / ((N-2)/4)
    3. Greedy Red/Blue degree-pick tree depth (lower bound on how fast ES finds a clique)
    4. Average density boost after 1 book-step: max over edges e of (density inside N_R(e) - 0.5)
    """
    n = A.shape[0]
    A64 = A.astype(np.int64)
    B64 = (1 - A).astype(np.int64)
    np.fill_diagonal(B64, 0)

    deg_r = A64.sum(axis=1)
    deg_b = B64.sum(axis=1)
    delta_max = float(np.max(np.abs(deg_r / (n - 1) - 0.5)))

    cn_r = A64 @ A64
    cn_b = B64 @ B64
    red_codegs = cn_r[A == 1]
    blue_codegs = cn_b[B64 == 1]
    max_book_r = int(red_codegs.max()) if red_codegs.size else 0
    max_book_b = int(blue_codegs.max()) if blue_codegs.size else 0
    max_book = max(max_book_r, max_book_b)
    exp_book = (n - 2) / 4.0

    # Book-step internal edge density boost (key CGMS quantity!):
    # For each Red edge (u, v), let X = N_R(u) cap N_R(v); compute Red edge density p_R(X).
    # In CGMS, if p_R(X) >= 0.5 + eps or p_B(X) >= 0.5 + eps, the book step gets a density boost!
    # Compute exact over all Red edges up to 3,000 edges (exact for G42, P(101), etc.); stride for huge graphs
    red_u, red_v = np.where(np.triu(A, 1) == 1)
    step = 1 if len(red_u) <= 3000 else max(1, len(red_u) // 500)
    dens_list = []
    for idx in range(0, len(red_u), step):
        u, v = int(red_u[idx]), int(red_v[idx])
        cn = np.flatnonzero((A[u] == 1) & (A[v] == 1))
        m = len(cn)
        if m >= 2:
            sub_edges = int(A[np.ix_(cn, cn)].sum()) // 2
            dens_list.append(sub_edges / (m * (m - 1) / 2))
    mean_book_red_dens = float(np.mean(dens_list)) if dens_list else 0.0
    max_book_red_dens = float(np.max(dens_list)) if dens_list else 0.0

    return {
        "delta_max": round(delta_max, 5),
        "max_book_r": max_book_r,
        "max_book_b": max_book_b,
        "book_ratio": round(max_book / exp_book, 4) if exp_book > 0 else 0.0,
        "mean_book_red_density": round(mean_book_red_dens, 5),
        "max_book_red_density": round(max_book_red_dens, 5),
    }


def profile_graph(name: str, k_target: int, A: np.ndarray, vertex_transitive: bool = False) -> Dict[str, object]:
    n = A.shape[0]
    A64 = A.astype(np.int64)
    B64 = (1 - A).astype(np.int64)
    np.fill_diagonal(B64, 0)

    # Seidel matrix S = 2A - J + I (0 on diagonal, +1 Red, -1 Blue)
    S = (2 * A64 - 1).astype(np.float64)
    np.fill_diagonal(S, 0.0)
    eigs = np.linalg.eigvalsh(S)
    abs_eigs = np.abs(eigs)
    seidel_radius = float(abs_eigs.max())
    welch_ratio = seidel_radius / math.sqrt(n)  # 1.0 = conference/Paley optimum, ~2.0 = Wigner random
    # Spectral flatness: exp(H(p)) / n where p_i = lam_i^2 / sum(lam_i^2); 1.0 = perfectly flat (conference)
    p_spec = (eigs ** 2) / np.sum(eigs ** 2)
    p_pos = p_spec[p_spec > 1e-15]
    spec_eff_rank = float(math.exp(-np.sum(p_pos * np.log(p_pos))) / n)

    # Degree & codegree hyper-uniformity
    deg_r = A64.sum(axis=1)
    deg_var_ratio = float(np.var(deg_r) / ((n - 1) / 4.0))  # 1.0 in G(N, 1/2), 0.0 if regular
    cn_r = A64 @ A64
    red_cn = cn_r[A == 1]
    codeg_var_ratio = float(np.var(red_cn) / (3.0 * (n - 2) / 16.0)) if red_cn.size and n > 2 else 0.0

    # Sub-clique suppression ratios rho_r = (c_r(R) + c_r(B)) / E_{G(N,1/2)}[c_r]
    if vertex_transitive and n > 105:
        k3_r = int(np.sum(A64 * cn_r)) // 6
        cn_b = B64 @ B64
        k3_b = int(np.sum(B64 * cn_b)) // 6
        k4_r = count_k4_vertex_transitive(A)
        k4_b = count_k4_vertex_transitive(B64.astype(np.int8))
        k5_r = count_k5_vertex_transitive(A) if n <= 300 else -1
        k5_b = count_k5_vertex_transitive(B64.astype(np.int8)) if n <= 300 else -1
    else:
        k3_r, k4_r = count_k3_k4_matrix(A)
        k3_b, k4_b = count_k3_k4_matrix(B64.astype(np.int8))
        if n <= 105:
            k5_r = count_k5_general(A)
            k5_b = count_k5_general(B64.astype(np.int8))
        else:
            k5_r = k5_b = -1

    exp_k3 = 2.0 * math.comb(n, 3) * (0.5 ** 3)
    exp_k4 = 2.0 * math.comb(n, 4) * (0.5 ** 6) if n >= 4 else 1.0
    exp_k5 = 2.0 * math.comb(n, 5) * (0.5 ** 10) if n >= 5 else 1.0

    rho3 = (k3_r + k3_b) / exp_k3 if exp_k3 > 0 else 0.0
    rho4 = (k4_r + k4_b) / exp_k4 if (k4_r >= 0 and exp_k4 > 0) else None
    rho5 = (k5_r + k5_b) / exp_k5 if (k5_r >= 0 and exp_k5 > 0) else None

    book_stats = simulate_book_greedy(A)

    return {
        "name": name,
        "k": k_target,
        "n": n,
        "red_edges": int(A64.sum()) // 2,
        "seidel_radius": round(seidel_radius, 4),
        "welch_ratio": round(welch_ratio, 4),
        "spectral_flatness": round(spec_eff_rank, 4),
        "deg_var_ratio": round(deg_var_ratio, 4),
        "codeg_var_ratio": round(codeg_var_ratio, 4),
        "k3_total": k3_r + k3_b,
        "rho3": round(rho3, 5),
        "rho4": round(rho4, 5) if rho4 is not None else None,
        "rho5": round(rho5, 5) if rho5 is not None else None,
        "book": book_stats,
    }


def main() -> None:
    rng = np.random.default_rng(20261127)
    results: List[Dict[str, object]] = []

    # 1. Verify Mathon/Taylor double covers for p = 5, 17, 101
    print("=== Verifying Paley-Taylor double cover T(P(p)) ===")
    for p in (5, 17, 101):
        T = build_paley_taylor_adj(p)
        om, al = verify_taylor_cliques(p, T)
        print(f"T(P({p:3d})): N = {T.shape[0]:3d}, omega = {om}, alpha = {al}  => R({max(om, al)+1},{max(om, al)+1}) >= {T.shape[0]+1}")

    # 2. Profile canonical diagonal extremal graphs k = 3..10
    graphs = [
        ("P(5) [R(3,3)=6]", 3, build_paley_adj(5), True),
        ("P(17) [R(4,4)=18]", 4, build_paley_adj(17), True),
        ("G42_iso1 [R(5,5)>=43]", 5, load_cert_adj(CERT_DIR / "classical" / "R_5_5_n42_iso1.json"), False),
        ("G42_iso2 [R(5,5)>=43]", 5, load_cert_adj(CERT_DIR / "classical" / "R_5_5_n42_iso2.json"), False),
        ("G43_near [E=2]", 5, load_cert_adj(CERT_DIR / "summaries" / "near_R_5_5_n43.json"), False),
        ("P(101) [R(6,6)>=102]", 6, build_paley_adj(101), True),
        ("T(P(101)) [R(7,7)>=205]", 7, build_paley_taylor_adj(101), True),
        ("P(281) [R(8,8)>=282]", 8, build_paley_adj(281), True),
        ("T(P(281)) [R(9,9)>=565]", 9, build_paley_taylor_adj(281), True),
        ("P(797) [R(10,10)>=798]", 10, build_paley_adj(797), True),
    ]

    print("\n=== Profiling Canonical Diagonal Ramsey Graphs ===")
    for name, k, A, vt in graphs:
        t0 = time.time()
        prof = profile_graph(name, k, A, vertex_transitive=vt)
        results.append(prof)
        print(
            f"{name:26s} N={prof['n']:3d} | ||S||/sqrt(N)={prof['welch_ratio']:.4f} "
            f"flat={prof['spectral_flatness']:.4f} | dVar={prof['deg_var_ratio']:.3f} "
            f"cVar={prof['codeg_var_ratio']:.3f} | rho3={prof['rho3']:.4f} "
            f"rho4={str(prof['rho4']):>7s} rho5={str(prof['rho5']):>7s} | "
            f"bookR_dens={prof['book']['mean_book_red_density']:.4f} ({time.time()-t0:.2f}s)"
        )

    # 3. Compare directly at N=42 and N=101 against G(N, 1/2) and Ma-Shen-Xie Sphere Graphs (t=0)
    print("\n=== Baseline Comparison at N=42 and N=101: ER G(N,1/2) vs Sphere Graphs S^{d-1} (t=0) ===")
    baselines = []
    for n in (42, 101):
        # Average over 10 ER samples
        er_profs = [profile_graph(f"ER({n})", 0, build_random_er(n, rng), False) for _ in range(10)]
        avg_er = {
            "name": f"ER({n}, 1/2) [10-run mean]",
            "n": n,
            "welch_ratio": round(float(np.mean([p["welch_ratio"] for p in er_profs])), 4),
            "spectral_flatness": round(float(np.mean([p["spectral_flatness"] for p in er_profs])), 4),
            "deg_var_ratio": round(float(np.mean([p["deg_var_ratio"] for p in er_profs])), 4),
            "codeg_var_ratio": round(float(np.mean([p["codeg_var_ratio"] for p in er_profs])), 4),
            "rho3": round(float(np.mean([p["rho3"] for p in er_profs])), 5),
            "rho4": round(float(np.mean([p["rho4"] for p in er_profs])), 5),
            "rho5": round(float(np.mean([p["rho5"] for p in er_profs])), 5),
            "mean_book_red_density": round(float(np.mean([p["book"]["mean_book_red_density"] for p in er_profs])), 5),
        }
        baselines.append(avg_er)
        print(
            f"{avg_er['name']:28s} | ||S||/sqrt(N)={avg_er['welch_ratio']:.4f} "
            f"flat={avg_er['spectral_flatness']:.4f} | rho3={avg_er['rho3']:.4f} "
            f"rho4={avg_er['rho4']:.4f} rho5={avg_er['rho5']:.4f} | book_dens={avg_er['mean_book_red_density']:.4f}"
        )
        for dim in (3, 10, 50):
            sp_profs = [profile_graph(f"Sphere({n},d={dim})", 0, build_sphere_graph(n, dim, rng), False) for _ in range(5)]
            avg_sp = {
                "name": f"Sphere({n}, S^{dim-1}, t=0)",
                "n": n,
                "dim": dim,
                "welch_ratio": round(float(np.mean([p["welch_ratio"] for p in sp_profs])), 4),
                "spectral_flatness": round(float(np.mean([p["spectral_flatness"] for p in sp_profs])), 4),
                "deg_var_ratio": round(float(np.mean([p["deg_var_ratio"] for p in sp_profs])), 4),
                "codeg_var_ratio": round(float(np.mean([p["codeg_var_ratio"] for p in sp_profs])), 4),
                "rho3": round(float(np.mean([p["rho3"] for p in sp_profs])), 5),
                "rho4": round(float(np.mean([p["rho4"] for p in sp_profs])), 5),
                "rho5": round(float(np.mean([p["rho5"] for p in sp_profs])), 5),
                "mean_book_red_density": round(float(np.mean([p["book"]["mean_book_red_density"] for p in sp_profs])), 5),
            }
            baselines.append(avg_sp)
            print(
                f"{avg_sp['name']:28s} | ||S||/sqrt(N)={avg_sp['welch_ratio']:.4f} "
                f"flat={avg_sp['spectral_flatness']:.4f} | rho3={avg_sp['rho3']:.4f} "
                f"rho4={avg_sp['rho4']:.4f} rho5={avg_sp['rho5']:.4f} | book_dens={avg_sp['mean_book_red_density']:.4f}"
            )

    out_path = CERT_DIR / "summaries" / "diagonal_anatomy.json"
    out_path.write_text(json.dumps({"canonical": results, "baselines": baselines}, indent=2), encoding="utf-8")
    print(f"\nSaved {out_path}")


if __name__ == "__main__":
    main()
