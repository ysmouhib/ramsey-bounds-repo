#!/usr/bin/env python3
"""100% pure-Python-stdlib zero-float verifier for ramsey-bounds-repo (27 witnesses, SHA-256 manifest, & switching/Gaussian identities)."""
from __future__ import annotations

import hashlib
import json
import math
import time
from fractions import Fraction
from pathlib import Path

HERE = Path(__file__).resolve().parent
CERT = HERE / "certificates"


def load_adj_bitmasks(path: Path) -> tuple[int, list[int], dict]:
    """Load any witness JSON into symmetric loopless integer bitmask rows (zero numpy)."""
    data = json.loads(path.read_text(encoding="utf-8"))
    if "D11" in data and "D12" in data:
        m = int(data["m"])
        D11 = set(data["D11"])
        D22 = set(range(1, m)) - D11
        D12 = set(data["D12"])
        n = 2 * m
        adj = [0] * n
        for i in range(m):
            for j in range(m):
                if i != j:
                    if (j - i) % m in D11:
                        adj[i] |= 1 << j
                    if (j - i) % m in D22:
                        adj[m + i] |= 1 << (m + j)
                if (j - i) % m in D12:
                    adj[i] |= 1 << (m + j)
                    adj[m + j] |= 1 << i
        return n, adj, data
    if "adjacency_rows" in data:
        rows = data["adjacency_rows"]
        n = len(rows)
        adj = [0] * n
        for u, r in enumerate(rows):
            mask = 0
            for v, ch in enumerate(r):
                if ch == "1":
                    mask |= 1 << v
            adj[u] = mask
        return n, adj, data
    if "adj_r" in data:
        adj = [int(x) for x in data["adj_r"]]
        return len(adj), adj, data
    if "adj_hex" in data:
        adj = [int(hx, 16) for hx in data["adj_hex"]]
        return len(adj), adj, data
    if "red_edges" in data or "edges" in data:
        n = int(data["n"])
        adj = [0] * n
        for u, v in data.get("red_edges", data.get("edges", [])):
            adj[u] |= 1 << v
            adj[v] |= 1 << u
        return n, adj, data
    raise ValueError(f"Unrecognized witness JSON format in {path}")


def assert_symmetric_loopless(n: int, adj: list[int], label: str) -> None:
    assert len(adj) == n
    for u in range(n):
        assert ((adj[u] >> u) & 1) == 0, f"Self-loop in {label} at {u}"
        for v in range(u + 1, n):
            assert ((adj[u] >> v) & 1) == ((adj[v] >> u) & 1), f"Asymmetric edge in {label} ({u},{v})"


def complement_masks(n: int, adj: list[int]) -> list[int]:
    full = (1 << n) - 1
    return [(full ^ adj[u]) & ~(1 << u) for u in range(n)]


def has_clique(n: int, adj: list[int], k: int) -> bool:
    def dfs(cand: int, need: int) -> bool:
        if need == 0:
            return True
        if need == 1:
            return cand != 0
        rem = cand
        while rem.bit_count() >= need:
            lsb = rem & -rem
            v = lsb.bit_length() - 1
            rem ^= lsb
            if dfs(rem & adj[v], need - 1):
                return True
        return False

    return dfs((1 << n) - 1, k)


def max_book_size(n: int, adj: list[int]) -> int:
    mx = 0
    for u in range(n):
        au = adj[u]
        rem = au >> (u + 1)
        v = u + 1
        while rem:
            if rem & 1:
                cn = (au & adj[v]).bit_count()
                if cn > mx:
                    mx = cn
            rem >>= 1
            v += 1
    return mx


def main() -> None:
    t0 = time.perf_counter()

    # 1. Verify SHA-256 manifest
    man = json.loads((CERT / "manifest.json").read_text(encoding="utf-8"))
    assert man["file_count"] == len(man["files"])
    for rel, info in man["files"].items():
        b = (HERE / rel).read_bytes()
        assert len(b) == info["bytes"], f"Size mismatch: {rel}"
        assert hashlib.sha256(b).hexdigest() == info["sha256"], f"SHA mismatch: {rel}"
    print(f"[PASS 1/6] SHA-256 certificates/manifest.json verified ({man['file_count']} files)")

    # 2. Verify all 4 exact book-Ramsey witnesses + non-square Delta = 4n+1 in {89, 93, 97}
    for fname, s_req, t_req, n_exp in [
        ("R_B20_B22_eq_85.json", 20, 22, 84),
        ("R_B21_B23_eq_89.json", 21, 23, 88),
        ("R_B22_B24_eq_93.json", 22, 24, 92),
        ("B11_B11_n45.json", 11, 11, 45),
    ]:
        n, adj, _ = load_adj_bitmasks(CERT / "books" / fname)
        assert n == n_exp
        assert_symmetric_loopless(n, adj, fname)
        badj = complement_masks(n, adj)
        mr, mb = max_book_size(n, adj), max_book_size(n, badj)
        assert mr < s_req and mb < t_req, f"Book failure in {fname}: {mr}, {mb}"
        if s_req + 2 == t_req:
            delta = 4 * t_req + 1
            sq = math.isqrt(delta)
            assert sq * sq != delta
    print("[PASS 2/6] All 4 exact book-Ramsey witnesses (85, 89, 93, 46) & non-square discriminants verified")

    # 3. Verify all 17 classical & 6 J4-Ramsey witnesses
    cl_cnt = 0
    for p in sorted((CERT / "classical").glob("*.json")):
        n, adj, _ = load_adj_bitmasks(p)
        assert_symmetric_loopless(n, adj, p.name)
        parts = p.stem.split("_")
        s, t = int(parts[1]), int(parts[2])
        badj = complement_masks(n, adj)
        assert not has_clique(n, adj, s) and not has_clique(n, badj, t), f"Failed {p.name}"
        cl_cnt += 1
    assert cl_cnt == 17

    nc_cnt = 0
    for p in sorted((CERT / "nearly_classical").glob("*.json")):
        n, adj, _ = load_adj_bitmasks(p)
        assert_symmetric_loopless(n, adj, p.name)
        t = int(p.stem.split("_")[1][1:])
        badj = complement_masks(n, adj)
        assert max_book_size(n, adj) < 2 and not has_clique(n, badj, t), f"Failed {p.name}"
        nc_cnt += 1
    assert nc_cnt == 6
    print(f"[PASS 3/6] All {cl_cnt}/17 classical & {nc_cnt}/6 J4-Ramsey witnesses independently verified")

    # 4. Verify G42_iso1 vs G42_iso2 non-isomorphism (434 vs 433 edges) and exact rational book boost!
    n1, a1, _ = load_adj_bitmasks(CERT / "classical" / "R_5_5_n42_iso1.json")
    n2, a2, _ = load_adj_bitmasks(CERT / "classical" / "R_5_5_n42_iso2.json")
    e1 = sum(x.bit_count() for x in a1) // 2
    e2 = sum(x.bit_count() for x in a2) // 2
    assert e1 == 434 and e2 == 433 and e1 != e2
    boosts: list[Fraction] = []
    for u in range(n1):
        for v in range(u + 1, n1):
            if (a1[u] >> v) & 1:
                cn_mask = a1[u] & a1[v]
                cn = [w for w in range(n1) if (cn_mask >> w) & 1]
                m = len(cn)
                if m >= 2:
                    er = sum(1 for i, x in enumerate(cn) for y in cn[i + 1 :] if (a1[x] >> y) & 1)
                    boosts.append(Fraction(1, 2) - Fraction(er, m * (m - 1) // 2))
    assert len(boosts) == 434
    mean_boost = sum(boosts, Fraction(0)) / len(boosts)
    max_boost = max(boosts)
    assert Fraction(851, 10000) < mean_boost < Fraction(853, 10000) and max_boost == Fraction(1, 6)
    print(f"[PASS 4/6] G42 non-isomorphism (434 vs 433 edges) & exact Fraction book boost ({mean_boost} ~ +0.0852, max {max_boost}) verified")

    # 5. Exact Fraction check of EPS 64*e(CN)=(p-9)^2-16y^2 & delta_book(P(p))=(4p-18-2x^2)/((p-5)(p-9)) for all 78 primes 17<=p<1000
    def is_prime(q: int) -> bool:
        return q >= 2 and all(q % d != 0 for d in range(2, math.isqrt(q) + 1))

    def gauss_xy(p: int) -> tuple[int, int]:
        for y in range(1, math.isqrt(p // 4) + 1):
            rem = p - 4 * y * y
            x = math.isqrt(rem)
            if x * x == rem:
                return (x if x % 4 == 1 else -x), y
        raise ValueError(p)

    primes_checked = 0
    for p in range(17, 1000, 4):
        if not is_prime(p):
            continue
        qr = {(t * t) % p for t in range(1, p)}
        cn = [u for u in qr if (u - 1) % p in qr]
        m = len(cn)
        assert m == (p - 5) // 4
        e_cn = sum(1 for i, u in enumerate(cn) for v in cn[i + 1 :] if (u - v) % p in qr)
        x, y = gauss_xy(p)
        assert 64 * e_cn == (p - 9) ** 2 - 16 * y * y == (p - 9) ** 2 - 4 * p + 4 * x * x
        actual = Fraction(1, 2) - Fraction(e_cn, m * (m - 1) // 2)
        formula = Fraction(4 * p - 18 - 2 * x * x, (p - 5) * (p - 9))
        assert actual == formula, f"Formula mismatch at p={p}"
        primes_checked += 1
    assert primes_checked == 78
    print(f"[PASS 5/6] Exact Gaussian-integer EPS & delta_book Fraction identities verified on all {primes_checked}/78 primes (17 <= p < 1000)")

    # 6. Exhaustive 2^11 = 2,048 Seidel switchings of T(P(5)) [12v]: exactly 32/32 antipodal (4,4)-free
    p5_qr = {1, 4}
    # Build Taylor cover T(P(5)) on 12 vertices: 0..5 (layer 0, 5=apex) and 6..11 (layer 1, 11=apex)
    n_t = 12
    t_adj = [0] * n_t
    # P(5)+K1 on 0..5: edges inside 0..4 iff diff in p5_qr; apex 5 isolated in layer 0
    p5_plus = [0] * 6
    for u in range(5):
        for v in range(5):
            if u != v and (u - v) % 5 in p5_qr:
                p5_plus[u] |= 1 << v
    for u in range(6):
        for v in range(6):
            if u == v:
                continue
            e = (p5_plus[u] >> v) & 1
            for a in (0, 1):
                for b in (0, 1):
                    if e ^ a ^ b:
                        t_adj[6 * a + u] |= 1 << (6 * b + v)
    free_cnt = 0
    anti_cnt = 0
    for mask in range(0, 1 << 12, 2):  # fix x_0 = 0
        sw = [0] * 12
        for u in range(12):
            bu = (mask >> u) & 1
            row = 0
            for v in range(12):
                if u != v:
                    if (((t_adj[u] >> v) & 1) ^ bu ^ ((mask >> v) & 1)):
                        row |= 1 << v
            sw[u] = row
        bsw = complement_masks(12, sw)
        if not has_clique(12, sw, 4) and not has_clique(12, bsw, 4):
            free_cnt += 1
            if all(((mask >> v) & 1) == ((mask >> (v + 6)) & 1) for v in range(6)):
                anti_cnt += 1
    assert free_cnt == 32 and anti_cnt == 32
    print(f"[PASS 6/6] Exhaustive T(P(5)) switching census: {free_cnt}/2048 (4,4)-free, {anti_cnt}/{free_cnt} antipodal")
    print(f"ALL ZERO-FLOAT PURE-STDLIB CHECKS PASSED (EXIT 0) IN {time.perf_counter()-t0:.2f}s")


if __name__ == "__main__":
    main()
