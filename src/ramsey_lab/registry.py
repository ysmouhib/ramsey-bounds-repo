"""Canonical Ramsey bounds registry (Radziszowski DS1 Rev. #18, April 2026) and sound extremal edge bounds."""

from __future__ import annotations

from functools import lru_cache
from typing import Dict, Tuple

# Classical two-color Ramsey numbers R(s, t) -> (lower_bound, upper_bound) for 3 <= s <= t.
# Sources: Radziszowski Dynamic Survey DS1 (Rev. #18, April 2026), Angeltveit & McKay,
# Nagda/Raghavan/Thakurta (2026), Cremer (2026).
CLASSICAL_BOUNDS: Dict[Tuple[int, int], Tuple[int, int]] = {
    # Exact small classical values
    (3, 3): (6, 6),
    (3, 4): (9, 9),
    (3, 5): (14, 14),
    (3, 6): (18, 18),
    (3, 7): (23, 23),
    (3, 8): (28, 28),
    (3, 9): (36, 36),
    (4, 4): (18, 18),
    (4, 5): (25, 25),
    # Open classical off-diagonal & diagonal values (DS1 Rev. #18 + 2026 updates)
    (3, 10): (40, 41),
    (3, 11): (47, 50),
    (3, 12): (53, 59),
    (3, 13): (61, 68),
    (4, 6): (36, 40),
    (4, 7): (49, 58),
    (4, 8): (59, 80),
    (5, 5): (43, 46),
    (5, 6): (58, 85),
    (6, 6): (102, 160),
    (6, 8): (135, 316),
}

# Exact verified extremal edge counts (e_min, e_max) for (s, t, n) Ramsey graphs.
# Only exact, mathematically verified values belong here so degree_lp never gives a false UNSAT.
EXTREMAL_EDGES: Dict[Tuple[int, int, int], Tuple[int, int]] = {
    # (3, 3, n)
    (3, 3, 1): (0, 0),
    (3, 3, 2): (0, 1),
    (3, 3, 3): (1, 2),
    (3, 3, 4): (2, 4),
    (3, 3, 5): (5, 5),
    # (3, 4, n)
    (3, 4, 1): (0, 0),
    (3, 4, 2): (0, 1),
    (3, 4, 3): (0, 2),
    (3, 4, 4): (1, 4),
    (3, 4, 5): (2, 6),
    (3, 4, 6): (3, 9),
    (3, 4, 7): (6, 12),
    (3, 4, 8): (10, 12),
    # (3, 5, n)
    (3, 5, 9): (8, 18),
    (3, 5, 10): (10, 21),
    (3, 5, 11): (15, 24),
    (3, 5, 12): (18, 24),
    (3, 5, 13): (26, 26),
}

FLAGSHIP_OPEN_TARGETS: Tuple[Tuple[int, int], ...] = (
    (3, 10),
    (3, 11),
    (4, 6),
    (5, 5),
)


@lru_cache(maxsize=None)
def get_ramsey_bounds(s: int, t: int) -> Tuple[int, int]:
    """Return (lower_bound, upper_bound) for R(s, t) with sound recursive fallback."""
    if s <= 0 or t <= 0:
        raise ValueError(f"Ramsey parameters must be positive, got ({s}, {t})")
    if s == 1 or t == 1:
        return (1, 1)
    if s == 2:
        return (t, t)
    if t == 2:
        return (s, s)
    key = (min(s, t), max(s, t))
    if key in CLASSICAL_BOUNDS:
        return CLASSICAL_BOUNDS[key]
    lb1, ub1 = get_ramsey_bounds(s - 1, t)
    lb2, ub2 = get_ramsey_bounds(s, t - 1)
    # Sound Erdős-Szekeres upper bound: R(s,t) <= R(s-1,t) + R(s,t-1), minus 1 if both even
    ub = ub1 + ub2 - (1 if (ub1 % 2 == 0 and ub2 % 2 == 0) else 0)
    lb = max(lb1, lb2)
    return (lb, ub)


def update_extremal_edges(s: int, t: int, n: int, e_min: int, e_max: int) -> None:
    """Register a tighter verified (e_min, e_max) interval into EXTREMAL_EDGES."""
    EXTREMAL_EDGES[(s, t, n)] = (e_min, e_max)


def get_edge_bounds(s: int, t: int, n: int) -> Tuple[int, int]:
    """Return mathematically sound (e_min, e_max) for Red edges in any (s, t, n)-graph.

    Returns (1, 0) (infeasible) whenever n >= R_ub(s, t).
    """
    if n < 0:
        return (1, 0)
    if n == 0:
        return (0, 0)
    _, r_ub = get_ramsey_bounds(s, t)
    if n >= r_ub:
        return (1, 0)
    if s == 2:
        return (0, 0) if n < t else (1, 0)
    if t == 2:
        total = n * (n - 1) // 2
        return (total, total) if n < s else (1, 0)

    total = n * (n - 1) // 2
    # Sound recursive degree bounds:
    # For every vertex v, d_R(v) <= R_ub(s-1, t) - 1 and n - 1 - d_R(v) <= R_ub(s, t-1) - 1
    _, ub_s1_t = get_ramsey_bounds(s - 1, t)
    _, ub_s_t1 = get_ramsey_bounds(s, t - 1)
    d_lo = max(0, n - ub_s_t1)
    d_hi = min(n - 1, ub_s1_t - 1)
    if d_lo > d_hi:
        return (1, 0)

    e_min = (n * d_lo + 1) // 2
    e_max = (n * d_hi) // 2

    # Mantel / Turán bound for triangle-free graphs
    if s == 3:
        e_max = min(e_max, (n * n) // 4)
    if t == 3:
        e_min = max(e_min, total - (n * n) // 4)

    if (s, t, n) in EXTREMAL_EDGES:
        tab_min, tab_max = EXTREMAL_EDGES[(s, t, n)]
        e_min = max(e_min, tab_min)
        e_max = min(e_max, tab_max)
    elif (t, s, n) in EXTREMAL_EDGES:
        tab_min, tab_max = EXTREMAL_EDGES[(t, s, n)]
        e_min = max(e_min, total - tab_max)
        e_max = min(e_max, total - tab_min)

    return (e_min, e_max)
