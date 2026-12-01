"""Bit-parallel 2-colored complete graph representation and exact clique/delta engines."""

from __future__ import annotations

import json
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any, Iterable, List, Optional, Sequence, Tuple


@dataclass
class BitGraph:
    """Two-coloring of K_n represented via Red adjacency bitmasks (0 <= u < n)."""

    n: int
    adj_r: List[int] = field(default_factory=list)
    adj_b: List[int] = field(init=False, repr=False)
    all_mask: int = field(init=False, repr=False)

    def __post_init__(self) -> None:
        self.all_mask = (1 << self.n) - 1
        if not self.adj_r:
            self.adj_r = [0] * self.n
        elif len(self.adj_r) != self.n:
            raise ValueError(f"Expected {self.n} adjacency rows, got {len(self.adj_r)}")
        else:
            self.adj_r = [int(m) & self.all_mask & ~(1 << i) for i, m in enumerate(self.adj_r)]
        self.adj_b = [self.all_mask ^ (1 << i) ^ self.adj_r[i] for i in range(self.n)]

    def copy(self) -> "BitGraph":
        return BitGraph(self.n, list(self.adj_r))

    def has_red_edge(self, u: int, v: int) -> bool:
        return bool((self.adj_r[u] >> v) & 1)

    def set_red(self, u: int, v: int) -> None:
        if u == v:
            return
        mu, mv = 1 << u, 1 << v
        self.adj_r[u] |= mv
        self.adj_r[v] |= mu
        self.adj_b[u] &= ~mv
        self.adj_b[v] &= ~mu

    def set_blue(self, u: int, v: int) -> None:
        if u == v:
            return
        mu, mv = 1 << u, 1 << v
        self.adj_r[u] &= ~mv
        self.adj_r[v] &= ~mu
        self.adj_b[u] |= mv
        self.adj_b[v] |= mu

    def flip(self, u: int, v: int) -> bool:
        """Toggle edge (u, v) between Red and Blue. Returns True if now Red."""
        if u == v:
            raise ValueError("Cannot flip self-loop")
        mu, mv = 1 << u, 1 << v
        self.adj_r[u] ^= mv
        self.adj_r[v] ^= mu
        self.adj_b[u] ^= mv
        self.adj_b[v] ^= mu
        return bool((self.adj_r[u] >> v) & 1)

    def degrees_red(self) -> List[int]:
        return [row.bit_count() for row in self.adj_r]

    def edge_count_red(self) -> int:
        return sum(row.bit_count() for row in self.adj_r) // 2

    def red_edges(self) -> List[Tuple[int, int]]:
        edges: List[Tuple[int, int]] = []
        for u in range(self.n):
            row = self.adj_r[u] >> (u + 1)
            v = u + 1
            while row:
                if row & 1:
                    edges.append((u, v))
                row >>= 1
                v += 1
        return edges

    def to_matrix(self) -> List[List[int]]:
        mat = [[0] * self.n for _ in range(self.n)]
        for u in range(self.n):
            row = self.adj_r[u]
            for v in range(u + 1, self.n):
                if (row >> v) & 1:
                    mat[u][v] = 1
                    mat[v][u] = 1
        return mat

    @classmethod
    def from_matrix(cls, matrix: Sequence[Sequence[int]]) -> "BitGraph":
        n = len(matrix)
        adj_r = [0] * n
        for i in range(n):
            for j in range(i + 1, n):
                if matrix[i][j]:
                    adj_r[i] |= 1 << j
                    adj_r[j] |= 1 << i
        return cls(n, adj_r)

    @classmethod
    def from_edges(cls, n: int, red_edges: Iterable[Tuple[int, int]]) -> "BitGraph":
        adj_r = [0] * n
        for u, v in red_edges:
            if u != v:
                adj_r[u] |= 1 << v
                adj_r[v] |= 1 << u
        return cls(n, adj_r)

    def to_graph6(self) -> str:
        """Encode Red graph in standard graph6 format."""
        n = self.n
        out: List[int] = []
        if n <= 62:
            out.append(n + 63)
        elif n <= 258047:
            out.append(126)
            out.extend([(n >> 12) + 63, ((n >> 6) & 63) + 63, (n & 63) + 63])
        else:
            raise ValueError(f"n={n} too large for graph6")
        bits: List[int] = []
        for j in range(1, n):
            for i in range(j):
                bits.append((self.adj_r[i] >> j) & 1)
        while len(bits) % 6 != 0:
            bits.append(0)
        for k in range(0, len(bits), 6):
            val = 0
            for b in bits[k : k + 6]:
                val = (val << 1) | b
            out.append(val + 63)
        return bytes(out).decode("ascii")

    @classmethod
    def from_graph6(cls, g6: str) -> "BitGraph":
        """Decode graph6 string into BitGraph."""
        data = [ord(c) for c in g6.strip()]
        idx = 0
        if data[0] < 126:
            n = data[0] - 63
            idx = 1
        else:
            n = ((data[1] - 63) << 12) | ((data[2] - 63) << 6) | (data[3] - 63)
            idx = 4
        adj_r = [0] * n
        bit_stream: List[int] = []
        for byte in data[idx:]:
            val = byte - 63
            for shift in range(5, -1, -1):
                bit_stream.append((val >> shift) & 1)
        pos = 0
        for j in range(1, n):
            for i in range(j):
                if bit_stream[pos]:
                    adj_r[i] |= 1 << j
                    adj_r[j] |= 1 << i
                pos += 1
        return cls(n, adj_r)

    def to_dict(self, metadata: Optional[dict[str, Any]] = None) -> dict[str, Any]:
        payload: dict[str, Any] = {
            "n": self.n,
            "red_edges": [[u, v] for u, v in self.red_edges()],
            "adj_r_hex": [hex(m) for m in self.adj_r],
            "graph6": self.to_graph6(),
            "red_edge_count": self.edge_count_red(),
            "red_degrees": self.degrees_red(),
        }
        if metadata:
            payload["metadata"] = metadata
        return payload

    @classmethod
    def from_dict(cls, data: dict[str, Any]) -> "BitGraph":
        n = int(data["n"])
        if "adj_r_hex" in data:
            return cls(n, [int(x, 16) for x in data["adj_r_hex"]])
        if "red_edges" in data:
            return cls.from_edges(n, ((int(u), int(v)) for u, v in data["red_edges"]))
        if "graph6" in data:
            return cls.from_graph6(data["graph6"])
        raise ValueError("Witness dict missing adj_r_hex, red_edges, and graph6")

    def save_json(self, path: str | Path, metadata: Optional[dict[str, Any]] = None) -> Path:
        p = Path(path)
        p.parent.mkdir(parents=True, exist_ok=True)
        p.write_text(json.dumps(self.to_dict(metadata=metadata), indent=2), encoding="utf-8")
        return p

    @classmethod
    def load_json(cls, path: str | Path) -> Tuple["BitGraph", dict[str, Any]]:
        data = json.loads(Path(path).read_text(encoding="utf-8"))
        return cls.from_dict(data), dict(data.get("metadata", {}))


def find_cliques(
    adj: Sequence[int],
    n: int,
    k: int,
    limit: Optional[int] = None,
    vertex_order: Optional[Sequence[int]] = None,
) -> List[int]:
    """Return bitmasks of up to `limit` k-cliques in adjacency list `adj`."""
    if k == 0:
        return [0]
    if k > n or k < 0:
        return []
    out: List[int] = []
    if vertex_order is None:
        all_m = (1 << n) - 1

        def rec(cand: int, chosen: int, need: int) -> None:
            if limit is not None and len(out) >= limit:
                return
            if need == 0:
                out.append(chosen)
                return
            if cand.bit_count() < need:
                return
            while cand:
                lsb = cand & -cand
                v = lsb.bit_length() - 1
                cand ^= lsb
                rec(cand & adj[v], chosen | lsb, need - 1)
                if cand.bit_count() < need - 1 or (limit is not None and len(out) >= limit):
                    break

        rec(all_m, 0, k)
        return out

    order = list(vertex_order)

    def rec_ordered(idx_start: int, allowed_mask: int, chosen: int, need: int) -> None:
        if limit is not None and len(out) >= limit:
            return
        if need == 0:
            out.append(chosen)
            return
        if allowed_mask.bit_count() < need:
            return
        for pos in range(idx_start, len(order)):
            v = order[pos]
            bit = 1 << v
            if not (allowed_mask & bit):
                continue
            allowed_mask ^= bit
            rec_ordered(pos + 1, allowed_mask & adj[v], chosen | bit, need - 1)
            if allowed_mask.bit_count() < need - 1 or (limit is not None and len(out) >= limit):
                break

    rec_ordered(0, (1 << n) - 1, 0, k)
    return out


def count_cliques_in_mask(
    adj: Sequence[int], mask: int, k: int, cap: Optional[int] = None
) -> int:
    """Count exact number of k-cliques induced inside vertex bitmask `mask` (or abort at `cap`)."""
    if k < 0:
        return 0
    if k == 0:
        return 1
    pop = mask.bit_count()
    if pop < k:
        return 0
    if k == 1:
        return pop if cap is None else min(pop, cap)
    if k == 2:
        total = 0
        rem = mask
        while rem:
            lsb = rem & -rem
            u = lsb.bit_length() - 1
            rem ^= lsb
            total += (adj[u] & rem).bit_count()
            if cap is not None and total >= cap:
                return total
        return total
    if k == 3:
        total = 0
        rem = mask
        while rem:
            lsb = rem & -rem
            u = lsb.bit_length() - 1
            rem ^= lsb
            cand_v = adj[u] & rem
            while cand_v:
                lsb_v = cand_v & -cand_v
                v = lsb_v.bit_length() - 1
                cand_v ^= lsb_v
                total += (adj[u] & adj[v] & cand_v).bit_count()
                if cap is not None and total >= cap:
                    return total
        return total

    total = 0

    def rec(cand: int, need: int) -> None:
        nonlocal total
        if cap is not None and total >= cap:
            return
        if need == 1:
            total += cand.bit_count()
            return
        if need == 2:
            rem = cand
            while rem:
                lsb = rem & -rem
                u = lsb.bit_length() - 1
                rem ^= lsb
                total += (adj[u] & rem).bit_count()
                if cap is not None and total >= cap:
                    return
            return
        if cand.bit_count() < need:
            return
        while cand:
            if cap is not None and total >= cap:
                return
            lsb = cand & -cand
            v = lsb.bit_length() - 1
            cand ^= lsb
            nxt = cand & adj[v]
            if nxt.bit_count() >= need - 1:
                rec(nxt, need - 1)
            if cand.bit_count() < need - 1:
                break

    rec(mask, k)
    return total


def count_all_cliques(adj: Sequence[int], n: int, k: int, cap: Optional[int] = None) -> int:
    """Count all k-cliques in adjacency list `adj` (or abort at `cap`)."""
    return count_cliques_in_mask(adj, (1 << n) - 1, k, cap=cap)


def delta_conflicts_flip(
    graph: BitGraph,
    u: int,
    v: int,
    s: int,
    t: int,
    cap_r: Optional[int] = None,
    cap_b: Optional[int] = None,
) -> Tuple[int, int]:
    """Return (delta_red_Ks, delta_blue_Kt) if edge (u, v) is flipped.

    Optional caps apply ONLY to the color that gains cliques on the flip
    (cap_b when flipping Red -> Blue; cap_r when flipping Blue -> Red) so
    clique-destroying improvements are never truncated.
    """
    is_red = bool((graph.adj_r[u] >> v) & 1)
    c_r = count_cliques_in_mask(
        graph.adj_r, graph.adj_r[u] & graph.adj_r[v], s - 2, cap=None if is_red else cap_r
    )
    c_b = count_cliques_in_mask(
        graph.adj_b, graph.adj_b[u] & graph.adj_b[v], t - 2, cap=cap_b if is_red else None
    )
    if is_red:
        return (-c_r, c_b)
    return (c_r, -c_b)


def goodman_check(graph: BitGraph) -> Tuple[int, int]:
    """Return (direct_T_R + T_B, goodman_formula_T_R + T_B) for validation."""
    n = graph.n
    t_r = count_all_cliques(graph.adj_r, n, 3)
    t_b = count_all_cliques(graph.adj_b, n, 3)
    total_triples = n * (n - 1) * (n - 2) // 6
    bichrom = sum(d * (n - 1 - d) for d in graph.degrees_red()) // 2
    return (t_r + t_b, total_triples - bichrom)
