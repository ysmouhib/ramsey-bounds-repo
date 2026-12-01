"""Ultra-fast vectorized 1024-walker Parallel Simulated Annealing + Steepest-Ascent Polish
for Phase A of R(B_{n-1}, B_n) = 4n - 1 (targeting G(A) > -4.5 and #(R < 0) = 0!)."""

from __future__ import annotations

import json
import math
import sys
import time
from pathlib import Path
from typing import Any, Dict, List

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
from phase_a_parallel import compute_cap_b  # noqa: E402


def eval_G_and_minR(ahat: np.ndarray, n: int, mu: float, sigma: float, even: bool):
    """ahat: (W, P) -> (G: (W,), minR: (W,), neg_cnt: (W,))."""
    if even:
        R = (n - 2) - ahat * ahat - 3.0 * ahat
    else:
        R = (n - 1) - ahat * ahat - ahat
    z = (R + mu) / sigma
    x = np.abs(z) * 0.7071067811865475
    t = 1.0 / (1.0 + 0.3275911 * x)
    poly = t * (0.254829592 + t * (-0.284496736 + t * (1.421413741 + t * (-1.453152027 + t * 1.061405429))))
    erfc_x = poly * np.exp(-x * x)
    log_phi = np.where(
        z >= 0.0,
        np.log1p(-0.5 * erfc_x),
        np.where(
            z > -8.0,
            np.log(np.maximum(0.5 * erfc_x, 1e-300)),
            -0.5 * z * z - np.log(np.maximum(-z, 1.0) * 2.5066282746310002),
        ),
    )
    return np.sum(log_phi, axis=1), np.min(R, axis=1), np.sum(R < 0.0, axis=1)


def fast_phase_a_sa(n: int, W: int = 1024, steps: int = 12000, seed: int = 42) -> List[Dict[str, Any]]:
    t0 = time.perf_counter()
    v = 2 * n - 1
    P = n - 1
    even = (n % 2 == 0)
    k_in = n // 2 if even else (n - 1) // 2
    k_out = P - k_in
    S = (n - 4) / 2.0 if even else (n - 1) / 2.0
    mu = S / P
    sigma = math.sqrt(2.0 * S)

    ks = np.arange(1, P + 1, dtype=np.float64)
    ds = np.arange(1, P + 1, dtype=np.float64)
    Cmat = 2.0 * np.cos((2.0 * math.pi / v) * np.outer(ds, ks))  # (P_pairs, P_freqs) row d is pair d+1!

    rng = np.random.default_rng(seed)
    # Initialize W random permutations split into in_idx (W, k_in) and out_idx (W, k_out)
    in_idx = np.empty((W, k_in), dtype=np.int32)
    out_idx = np.empty((W, k_out), dtype=np.int32)
    for w in range(W):
        perm = rng.permutation(P)
        in_idx[w] = perm[:k_in]
        out_idx[w] = perm[k_in:]

    ahat = np.sum(Cmat[in_idx], axis=1)  # (W, P)
    cur_G, cur_minR, cur_neg = eval_G_and_minR(ahat, n, mu, sigma, even)
    best_G = cur_G.copy()
    best_in = in_idx.copy()

    w_arange = np.arange(W)
    # Diversified temperatures per walker (log-spaced cooling schedules!)
    T0 = np.geomspace(1.5, 4.0, W)
    T1 = np.geomspace(0.015, 0.08, W)

    for st in range(1, steps + 1):
        frac = st / steps
        T = T0 * ((T1 / T0) ** frac)
        ii = rng.integers(0, k_in, size=W)
        jj = rng.integers(0, k_out, size=W)
        u = in_idx[w_arange, ii]
        w_pair = out_idx[w_arange, jj]
        cand_ahat = ahat - Cmat[u] + Cmat[w_pair]
        cand_G, _, _ = eval_G_and_minR(cand_ahat, n, mu, sigma, even)
        dG = cand_G - cur_G
        # Maximize G: accept if dG >= 0 or rand < exp(dG / T)
        acc = (dG >= 0.0) | (rng.random(W) < np.exp(np.clip(dG / T, -40.0, 0.0)))
        if np.any(acc):
            aw = w_arange[acc]
            in_idx[aw, ii[acc]] = w_pair[acc]
            out_idx[aw, jj[acc]] = u[acc]
            ahat[aw] = cand_ahat[acc]
            cur_G[aw] = cand_G[acc]
            imp = acc & (cur_G > best_G)
            if np.any(imp):
                best_G[imp] = cur_G[imp]
                best_in[imp] = in_idx[imp]

    # Steepest-ascent polish on top 24 walkers!
    top_ws = np.argsort(-best_G)[:24]
    cands: List[Dict[str, Any]] = []
    seen = set()
    for w in top_ws:
        in_s = sorted(int(x) for x in best_in[w])
        in_set = set(in_s)
        out_s = [i for i in range(P) if i not in in_set]
        ah = Cmat[in_s].sum(axis=0)
        g_cur = float(eval_G_and_minR(ah[None, :], n, mu, sigma, even)[0][0])
        while True:
            cand = ah[None, None, :] - Cmat[in_s][:, None, :] + Cmat[out_s][None, :, :]
            sc, _, _ = eval_G_and_minR(cand.reshape(-1, P), n, mu, sigma, even)
            bi = int(np.argmax(sc))
            if float(sc[bi]) > g_cur + 1e-9:
                i0, j0 = divmod(bi, len(out_s))
                u0, w0 = in_s[i0], out_s[j0]
                in_s[i0], out_s[j0] = w0, u0
                ah = ah - Cmat[u0] + Cmat[w0]
                g_cur = float(sc[bi])
            else:
                break
        key = tuple(sorted(in_s))
        if key in seen:
            continue
        seen.add(key)
        g_fin, minR_fin, neg_fin = eval_G_and_minR(ah[None, :], n, mu, sigma, even)
        A_bits = np.zeros(v, dtype=np.int64)
        for pi in in_s:
            d = pi + 1
            A_bits[d] = 1
            A_bits[v - d] = 1
        cap = compute_cap_b(n, A_bits)
        cands.append({
            "n": n, "v": v, "G": float(g_fin[0]), "min_R": float(minR_fin[0]),
            "neg_R_cnt": int(neg_fin[0]), "min_cap_B": int(cap.min()),
            "A_bits": A_bits.tolist(), "cap_B": cap.tolist(),
        })
    cands.sort(key=lambda c: (-c["G"], -c["min_R"]))
    dt = time.perf_counter() - t0
    top = cands[0]
    print(
        f"SA Phase A n={n:2d} (W={W}, {steps} steps = {W*steps/1e6:.1f}M swaps in {dt:.1f}s): "
        f"best G={top['G']:.3f} | minR={top['min_R']:.2f} | #(R<0)={top['neg_R_cnt']}/{P} | "
        f"top5 G={[round(c['G'],2) for c in cands[:5]]} | top5 minR={[round(c['min_R'],1) for c in cands[:5]]}",
        flush=True,
    )
    return cands[:16]


def main() -> None:
    out_path = ROOT / "results" / "books" / "phase_a_elite.json"
    res: Dict[str, Any] = {}
    for n, W, steps in [(58, 1024, 6000), (64, 1536, 10000), (65, 1536, 10000)]:
        res[str(n)] = fast_phase_a_sa(n, W=W, steps=steps, seed=99000 + n)
    out_path.write_text(json.dumps(res, indent=1), encoding="utf-8")
    print(f"Saved {out_path}", flush=True)


if __name__ == "__main__":
    main()
