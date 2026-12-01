"""Book Ramsey numbers R(B_s, B_t): exact verifiers and symmetric SAT witness search.

The book B_k = K_2 + \\bar{K}_k consists of k triangles sharing one edge (the spine).
A graph G contains B_k iff some edge uv of G has at least k common neighbours.
Hence a 2-coloring of K_n has no red B_s and no blue B_t iff
    * every red edge uv has red codegree  |N_R(u) & N_R(v)| <= s - 1, and
    * every blue edge uv has blue codegree |N_B(u) & N_B(v)| <= t - 1.
"""

from __future__ import annotations

import itertools
import time
from dataclasses import dataclass
from typing import Dict, List, Optional, Sequence, Tuple

import numpy as np
from pysat.card import CardEnc, EncType, ITotalizer
from pysat.formula import IDPool
from pysat.solvers import Cadical195


# ---------------------------------------------------------------------------
# Independent exact verifiers (no shared code with the SAT encoder)
# ---------------------------------------------------------------------------


@dataclass
class BookVerification:
    n: int
    s: int
    t: int
    max_red_codegree: int
    max_blue_codegree: int
    red_books: int
    blue_books: int
    passed: bool


def verify_book_witness_matrix(adj: np.ndarray, s: int, t: int) -> BookVerification:
    """Matrix-based check: A^2 gives all codegrees at once."""
    a = np.asarray(adj, dtype=np.int64)
    n = a.shape[0]
    if a.shape != (n, n) or not np.array_equal(a, a.T) or np.any(np.diag(a) != 0) or not np.isin(a, (0, 1)).all():
        raise ValueError("adjacency matrix must be symmetric 0/1 with zero diagonal")
    b = 1 - a - np.eye(n, dtype=np.int64)
    cr = a @ a
    cb = b @ b
    red_mask = a == 1
    blue_mask = b == 1
    max_r = int(cr[red_mask].max()) if red_mask.any() else 0
    max_b = int(cb[blue_mask].max()) if blue_mask.any() else 0
    red_books = int(((cr >= s) & red_mask).sum() // 2)
    blue_books = int(((cb >= t) & blue_mask).sum() // 2)
    return BookVerification(n, s, t, max_r, max_b, red_books, blue_books, red_books == 0 and blue_books == 0)


def verify_book_witness_bitset(rows: Sequence[int], n: int, s: int, t: int) -> BookVerification:
    """Pure-integer bitset check, independent of numpy."""
    full = (1 << n) - 1
    red = list(rows)
    for u in range(n):
        if (red[u] >> u) & 1:
            raise ValueError("loop at vertex %d" % u)
        for v in range(n):
            if ((red[u] >> v) & 1) != ((red[v] >> u) & 1):
                raise ValueError("asymmetric adjacency")
    blue = [(full ^ red[u]) & ~(1 << u) for u in range(n)]
    max_r = max_b = 0
    rb = bb = 0
    for u in range(n):
        for v in range(u + 1, n):
            if (red[u] >> v) & 1:
                c = bin(red[u] & red[v]).count("1")
                max_r = max(max_r, c)
                rb += c >= s
            else:
                c = bin(blue[u] & blue[v]).count("1")
                max_b = max(max_b, c)
                bb += c >= t
    return BookVerification(n, s, t, max_r, max_b, rb, bb, rb == 0 and bb == 0)


def srg_parameters(adj: np.ndarray) -> Optional[Tuple[int, int, int, int]]:
    """Return (v, k, lambda, mu) if the graph is strongly regular, else None."""
    a = np.asarray(adj, dtype=np.int64)
    n = a.shape[0]
    deg = a.sum(axis=1)
    if len(set(deg.tolist())) != 1:
        return None
    a2 = a @ a
    off = ~np.eye(n, dtype=bool)
    lam = set(a2[(a == 1) & off].tolist())
    mu = set(a2[(a == 0) & off].tolist())
    if len(lam) > 1 or len(mu) > 1:
        return None
    return n, int(deg[0]), (lam.pop() if lam else 0), (mu.pop() if mu else 0)


def adj_to_graph6(adj: np.ndarray) -> str:
    a = np.asarray(adj, dtype=np.int64)
    n = a.shape[0]
    if n > 62:
        raise ValueError("graph6 short form supports n <= 62")
    bits = [int(a[i, j]) for j in range(1, n) for i in range(j)]
    while len(bits) % 6:
        bits.append(0)
    out = [chr(n + 63)]
    for k in range(0, len(bits), 6):
        val = 0
        for bit in bits[k : k + 6]:
            val = (val << 1) | bit
        out.append(chr(val + 63))
    return "".join(out)


def graph6_to_adj(g6: str) -> np.ndarray:
    g6 = g6.strip()
    n = ord(g6[0]) - 63
    bits: List[int] = []
    for ch in g6[1:]:
        val = ord(ch) - 63
        bits.extend((val >> (5 - k)) & 1 for k in range(6))
    a = np.zeros((n, n), dtype=np.int64)
    idx = 0
    for j in range(1, n):
        for i in range(j):
            a[i, j] = a[j, i] = bits[idx]
            idx += 1
    return a


# ---------------------------------------------------------------------------
# Symmetric SAT search: block-Cayley graphs over an abelian group
# ---------------------------------------------------------------------------


@dataclass
class BookSatResult:
    status: str  # "SAT" | "UNSAT" | "UNKNOWN"
    s: int
    t: int
    blocks: int
    group: Tuple[int, ...]
    n: int
    elapsed_s: float
    num_vars: int
    num_clauses: int
    adj: Optional[np.ndarray] = None


def _group_elements(moduli: Tuple[int, ...]) -> List[Tuple[int, ...]]:
    return list(itertools.product(*[range(m) for m in moduli]))


def solve_book_block_cayley(
    s: int,
    t: int,
    blocks: int,
    moduli: Tuple[int, ...],
    degree: Optional[int] = None,
    time_limit_s: float = 600.0,
    multipliers: Optional[Sequence[Sequence[Sequence[int]]]] = None,
    fixed: int = 0,
) -> BookSatResult:
    """Search for a 2-coloring of K_n (n = blocks * |G|) with no red B_s and no blue B_t.

    Vertices are (i, g) with i in [blocks], g in G = Z_{m1} x ... x Z_{mr}.  The coloring is
    assumed invariant under translation by G, so the color of (i,g)(j,h) depends only on
    (i, j, h - g).  Constraints are imposed for pairs whose first vertex is (i, 0); by
    G-invariance this covers every pair.  If ``degree`` is given, every vertex is forced to
    have red degree exactly ``degree`` (an optional search restriction; any model found is
    still verified independently against the unrestricted Ramsey condition).
    """
    t0 = time.perf_counter()
    elems = _group_elements(moduli)
    m = len(elems)
    nb = blocks * m
    n = fixed + nb  # vertices 0..fixed-1 are fixed points of the symmetry group
    eidx = {g: k for k, g in enumerate(elems)}

    def sub(h: Tuple[int, ...], g: Tuple[int, ...]) -> Tuple[int, ...]:
        return tuple((x - y) % mod for x, y, mod in zip(h, g, moduli))

    def neg(g: Tuple[int, ...]) -> Tuple[int, ...]:
        return tuple((-x) % mod for x, mod in zip(g, moduli))

    zero = tuple(0 for _ in moduli)
    pool = IDPool()

    # Orbit variables: key (i, j, d) with canonical form so that (i,j,d) ~ (j,i,-d).
    def okey(i: int, j: int, d: Tuple[int, ...]) -> Tuple[int, int, Tuple[int, ...]]:
        if i < j:
            return (i, j, d)
        if i > j:
            return (j, i, neg(d))
        nd = neg(d)
        return (i, i, min(d, nd))

    def var(u: int, v: int) -> int:
        if u < fixed and v < fixed:
            return pool.id(("f", min(u, v), max(u, v)))
        if u < fixed or v < fixed:
            fu, bv = (u, v) if u < fixed else (v, u)
            return pool.id(("fb", fu, (bv - fixed) // m))
        i, gu = divmod(u - fixed, m)
        j, gv = divmod(v - fixed, m)
        d = sub(elems[gv], elems[gu])
        return pool.id(("x",) + okey(i, j, d))

    clauses: List[List[int]] = []
    # Optional extra symmetry: integer matrices M acting on G (requires all moduli equal) such that
    # (i, g) -> (i, M g) is an automorphism; this ties x(i, j, d) = x(i, j, M d).
    if multipliers:
        if len(set(moduli)) != 1:
            raise ValueError("multipliers require a homogeneous group Z_p^r")
        pmod = moduli[0]
        for mat in multipliers:
            for i in range(blocks):
                for j in range(i, blocks):
                    for d in elems:
                        if i == j and d == zero:
                            continue
                        md = tuple(sum(mat[r][c] * d[c] for c in range(len(d))) % pmod for r in range(len(d)))
                        a = pool.id(("x",) + okey(i, j, d))
                        b = pool.id(("x",) + okey(i, j, md))
                        if a != b:
                            clauses.append([-a, b])
                            clauses.append([a, -b])
    # Touch all orbit variables (forbid loops implicitly: never create (i,i,0)).
    reps = list(range(fixed)) + [fixed + i * m + eidx[zero] for i in range(blocks)]
    totalizers: List[ITotalizer] = []
    for u in reps:
        for v in range(n):
            if v == u:
                continue
            xuv = var(u, v)
            red_terms: List[int] = []
            blue_terms: List[int] = []
            for w in range(n):
                if w == u or w == v:
                    continue
                a = var(u, w)
                b = var(v, w)
                r = pool.id(("r", u, v, w))
                q = pool.id(("b", u, v, w))
                clauses.append([-a, -b, r])  # both red -> r
                clauses.append([a, b, q])  # both blue -> q
                red_terms.append(r)
                blue_terms.append(q)
            # red edge -> red codegree <= s-1 ; blue edge -> blue codegree <= t-1
            tr = ITotalizer(lits=red_terms, ubound=s, top_id=pool.top)
            pool.top = max(pool.top, tr.top_id)
            clauses.extend(tr.cnf.clauses)
            clauses.append([-xuv, -tr.rhs[s - 1]])
            tb = ITotalizer(lits=blue_terms, ubound=t, top_id=pool.top)
            pool.top = max(pool.top, tb.top_id)
            clauses.extend(tb.cnf.clauses)
            clauses.append([xuv, -tb.rhs[t - 1]])
            totalizers.extend([tr, tb])
        if degree is not None:
            row = [var(u, v) for v in range(n) if v != u]
            enc = CardEnc.equals(lits=row, bound=degree, top_id=pool.top, encoding=EncType.seqcounter)
            pool.top = max(pool.top, enc.nv)
            clauses.extend(enc.clauses)

    num_vars = pool.top
    status = "UNKNOWN"
    adj = None
    with Cadical195(bootstrap_with=clauses) as solver:
        # Cadical has no native time limit in pysat; rely on caller-level timeouts.
        ok = solver.solve()
        if ok:
            model = set(l for l in solver.get_model() if l > 0)
            adj = np.zeros((n, n), dtype=np.int64)
            for u in range(n):
                for v in range(u + 1, n):
                    if var(u, v) in model:
                        adj[u, v] = adj[v, u] = 1
            status = "SAT"
        else:
            status = "UNSAT"
    for tz in totalizers:
        tz.delete()
    return BookSatResult(status, s, t, blocks, tuple(moduli), n, time.perf_counter() - t0, num_vars, len(clauses), adj)
