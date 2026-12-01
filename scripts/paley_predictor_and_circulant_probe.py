"""Exact EPS K_4(P(p)) theorem verification, out-of-sample Gaussian-phase prediction on p in [1301, 2000],
and circulant / Paley-perturbation search probes at R(6,6) N=102,103 and R(8,8) N=282,283."""

from __future__ import annotations

import json
import math
import random
import time
from pathlib import Path
from typing import Dict, List, Tuple

import numpy as np

from scripts.cyclotomic_paley_sweep import (
    cayley_clique_from_orbits,
    gaussian_rep,
    is_prime,
    max_clique_exact,
)

REPO_ROOT = Path(__file__).resolve().parents[1]
CERT_DIR = REPO_ROOT / "certificates"


def verify_exact_eps_identity(max_p: int = 1000) -> Dict[str, object]:
    """Verify exact identity 64 * e(N(0) cap N(1)) == (p - 9)^2 - 16*y^2 == (p - 9)^2 - 4*p + 4*x^2
    for ALL primes p == 1 (mod 4) <= max_p."""
    checked = 0
    mismatches = 0
    samples = []
    for p in range(5, max_p + 1, 4):
        if not is_prime(p):
            continue
        qr = set((t * t) % p for t in range(1, p))
        cn = [u for u in qr if (u - 1) % p in qr]
        e_cn = 0
        for i, u in enumerate(cn):
            for v in cn[i + 1 :]:
                if (u - v) % p in qr:
                    e_cn += 1
        x, y = gaussian_rep(p)
        lhs = 64 * e_cn
        rhs = (p - 9) ** 2 - 16 * y * y
        rhs2 = (p - 9) ** 2 - 4 * p + 4 * x * x
        if lhs != rhs or lhs != rhs2:
            mismatches += 1
        checked += 1
        if p in (5, 17, 37, 101, 281, 797):
            m = (p - 5) // 4
            dens_r = e_cn / (m * (m - 1) / 2) if m > 1 else 0.0
            samples.append({
                "p": p, "x": x, "y": y, "cn_size": m, "e_cn": e_cn,
                "k4_total": p * (p - 1) * e_cn // 24,
                "red_dens_in_book": round(dens_r, 5),
                "blue_boost_in_book": round(0.5 - dens_r, 5),
            })
    print(f"=== Exact Identity 64*e(CN) = (p-9)^2 - 16y^2 = (p-9)^2 - 4p + 4x^2: {checked} primes <= {max_p}, mismatches = {mismatches} ===")
    for s in samples:
        print(f"  P({s['p']:3d}): x={s['x']:+3d}, y={s['y']:2d}, |CN|={s['cn_size']:3d}, e(CN)={s['e_cn']:5d}, K4={s['k4_total']:10d}, Blue_boost={s['blue_boost_in_book']:+.5f}")
    return {"checked": checked, "mismatches": mismatches, "samples": samples}


def out_of_sample_gaussian_predictor(p_lo: int = 1301, p_hi: int = 1900) -> Dict[str, object]:
    """Out-of-sample test of the Gaussian phase predictor on unseen primes p in [1301, 1900].

    Compare low-|x|/sqrt(p) <= 0.25 primes vs high-|x|/sqrt(p) >= 0.90 primes!
    """
    t0 = time.time()
    low_cands = []
    high_cands = []
    for p in range(p_lo, p_hi + 1):
        if p % 4 == 1 and is_prime(p):
            x, y = gaussian_rep(p)
            ph = abs(x) / math.sqrt(p)
            if ph <= 0.25:
                low_cands.append((p, x, y, ph))
            elif ph >= 0.90:
                high_cands.append((p, x, y, ph))

    def eval_list(cands: List[Tuple[int, int, int, float]], cap: int = 8) -> List[Dict[str, object]]:
        res = []
        for p, x, y, ph in cands[:cap]:
            qr = set((t * t) % p for t in range(1, p))
            om = cayley_clique_from_orbits(p, qr, [1], lambda u, v, p=p: (u - v) % p)
            lp = math.log2(p)
            er_om = 2 * lp - 2 * math.log2(lp) + 2 * math.log2(math.e / 2) + 1
            res.append({"p": p, "x": x, "abs_phase": round(ph, 4), "omega": om, "er_exp": round(er_om, 2), "diff": round(om - er_om, 2)})
        return res

    low_res = eval_list(low_cands, cap=8)
    high_res = eval_list(high_cands, cap=8)
    low_mean = float(np.mean([r["diff"] for r in low_res]))
    high_mean = float(np.mean([r["diff"] for r in high_res]))
    print(f"\n=== Out-of-Sample Gaussian Phase Test (p in [{p_lo}, {p_hi}], {time.time()-t0:.2f}s) ===")
    print(f"LOW  |x|/sqrt(p) <= 0.25 ({len(low_res)} primes): mean(omega - ER) = {low_mean:+.3f}")
    for r in low_res:
        print(f"  P({r['p']:4d}) x={r['x']:+3d} (|x|/sqrtp={r['abs_phase']:.3f}): omega={r['omega']:2d} (ER={r['er_exp']:.2f}, diff={r['diff']:+.2f})")
    print(f"HIGH |x|/sqrt(p) >= 0.90 ({len(high_res)} primes): mean(omega - ER) = {high_mean:+.3f}")
    for r in high_res:
        print(f"  P({r['p']:4d}) x={r['x']:+3d} (|x|/sqrtp={r['abs_phase']:.3f}): omega={r['omega']:2d} (ER={r['er_exp']:.2f}, diff={r['diff']:+.2f})")
    return {
        "p_range": [p_lo, p_hi],
        "low_phase": low_res,
        "high_phase": high_res,
        "low_mean_diff": round(low_mean, 3),
        "high_mean_diff": round(high_mean, 3),
        "gap": round(high_mean - low_mean, 3),
    }


def circulant_sa_probe(n: int, k: int, steps: int = 800, restarts: int = 4, seed: int = 42) -> Dict[str, object]:
    """Fast simulated annealing over symmetric circulant graphs on Z_n counting exact K_k through vertex 0!

    In a circulant on Z_n with symmetric difference set D (|D| ~ n/2), every K_k has a translate containing 0,
    so the graph is (k, k)-Ramsey-free iff N_R(0) has NO K_{k-1} and N_B(0) has NO K_{k-1}!
    """
    t0 = time.time()
    rng = random.Random(seed)
    half = n // 2
    pairs = list(range(1, half + 1))

    def count_k_through_0(D_bits: List[int], color_is_red: bool, cap: int = 2000) -> int:
        verts = [d for d in range(1, n) if (D_bits[min(d, n - d)] == (1 if color_is_red else 0))]
        m = len(verts)
        adj = [0] * m
        for i in range(m):
            ui = verts[i]
            mask = 0
            for j in range(i + 1, m):
                diff = abs(ui - verts[j])
                dd = min(diff, n - diff)
                if D_bits[dd] == (1 if color_is_red else 0):
                    mask |= 1 << j
            adj[i] |= mask
            mm = mask
            while mm:
                lsb = mm & -mm
                jj = lsb.bit_length() - 1
                mm ^= lsb
                adj[jj] |= 1 << i
        # Count (k-1)-cliques in adj (capped)
        need = k - 1
        cnt = [0]

        def dfs(cand: int, rem: int) -> None:
            if cnt[0] >= cap:
                return
            if rem == 1:
                cnt[0] += cand.bit_count()
                return
            if rem == 2:
                c = cand
                while c:
                    lsb = c & -c
                    v = lsb.bit_length() - 1
                    c ^= lsb
                    cnt[0] += (c & adj[v]).bit_count()
                    if cnt[0] >= cap:
                        return
                return
            if cand.bit_count() < rem:
                return
            while cand:
                if cnt[0] >= cap or cand.bit_count() < rem:
                    return
                lsb = cand & -cand
                v = lsb.bit_length() - 1
                cand ^= lsb
                nxt = cand & adj[v]
                if nxt.bit_count() >= rem - 1:
                    dfs(nxt, rem - 1)

        dfs((1 << m) - 1, need)
        return cnt[0]

    best_e = 10**9
    best_pair = (0, 0)
    best_D = None

    for r in range(restarts):
        D = [0] * (half + 1)
        # Seed restart 0 with QR mod n if n is prime, else balanced random
        if r == 0 and is_prime(n) and n % 4 == 1:
            qr = set((x * x) % n for x in range(1, n))
            for d in pairs:
                D[d] = 1 if d in qr else 0
        else:
            chosen = set(rng.sample(pairs, len(pairs) // 2))
            for d in pairs:
                D[d] = 1 if d in chosen else 0
        cr = count_k_through_0(D, True)
        cb = count_k_through_0(D, False)
        cur = cr + cb
        if cur < best_e:
            best_e = cur
            best_pair = (cr, cb)
            best_D = [d for d in pairs if D[d] == 1]

        for step in range(steps):
            if best_e == 0:
                break
            temp = max(0.3, 15.0 * (1.0 - step / steps))
            # Flip 1 or swap 2 distances to keep degree near n/2
            if rng.random() < 0.7:
                ones = [d for d in pairs if D[d] == 1]
                zeros = [d for d in pairs if D[d] == 0]
                if not ones or not zeros:
                    continue
                a = rng.choice(ones)
                b = rng.choice(zeros)
                D[a] = 0
                D[b] = 1
                nr = count_k_through_0(D, True, cap=min(2000, cur + 50))
                nb = count_k_through_0(D, False, cap=min(2000, cur + 50 - nr))
                nxt = nr + nb
                if nxt <= cur or rng.random() < math.exp((cur - nxt) / temp):
                    cur, cr, cb = nxt, nr, nb
                    if cur < best_e:
                        best_e = cur
                        best_pair = (cr, cb)
                        best_D = [d for d in pairs if D[d] == 1]
                else:
                    D[a] = 1
                    D[b] = 0
            else:
                a = rng.choice(pairs)
                D[a] ^= 1
                nr = count_k_through_0(D, True, cap=min(2000, cur + 50))
                nb = count_k_through_0(D, False, cap=min(2000, cur + 50 - nr))
                nxt = nr + nb
                if nxt <= cur or rng.random() < math.exp((cur - nxt) / temp):
                    cur, cr, cb = nxt, nr, nb
                    if cur < best_e:
                        best_e = cur
                        best_pair = (cr, cb)
                        best_D = [d for d in pairs if D[d] == 1]
                else:
                    D[a] ^= 1

    dt = time.time() - t0
    print(f"Circulant SA R({k},{k}) N={n}: best_cliques_thru_0 = {best_e} ({best_pair[0]}R, {best_pair[1]}B) in {dt:.2f}s")
    return {"k": k, "n": n, "best_thru_0": best_e, "red": best_pair[0], "blue": best_pair[1], "elapsed_s": round(dt, 2), "best_D": best_D if best_e == 0 else None}


def main() -> None:
    import sys
    sys.path.insert(0, str(REPO_ROOT))
    out: Dict[str, object] = {}
    out["exact_eps_identity"] = verify_exact_eps_identity(1000)
    out["out_of_sample_predictor"] = out_of_sample_gaussian_predictor(1301, 1900)
    print("\n=== Circulant SA Frontier Probes at R(6,6) N=101,102,103 ===")
    out["circulant_probes"] = [
        circulant_sa_probe(101, 6, steps=200, restarts=2, seed=101),
        circulant_sa_probe(102, 6, steps=1200, restarts=6, seed=102),
        circulant_sa_probe(103, 6, steps=1200, restarts=6, seed=103),
    ]
    out_path = CERT_DIR / "summaries" / "paley_predictor_and_circulant_probe.json"
    out_path.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"\nSaved {out_path}")


if __name__ == "__main__":
    main()
