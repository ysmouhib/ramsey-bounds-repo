"""Valley-preserving PAWS/Breakout GPU PTX attack on OPEN FrontierMath n = 64 and n = 65."""

from __future__ import annotations

import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "scripts"))
from gpu_book_frontier import attack_target  # noqa: E402


def main() -> None:
    out_dir = ROOT / "results" / "books"
    d1 = json.loads((out_dir / "phase_a_candidates.json").read_text(encoding="utf-8"))
    d2 = json.loads((out_dir / "phase_a_deep_64_65.json").read_text(encoding="utf-8"))
    p3 = out_dir / "phase_a_elite.json"
    d3 = json.loads(p3.read_text(encoding="utf-8")) if p3.exists() else {}

    for n in (64, 65):
        pool = list(d1.get(str(n), [])) + list(d2.get(str(n), [])) + list(d3.get(str(n), []))
        # Deduplicate and take top 6 by G + top 2 by lowest neg_R_cnt
        seen = set()
        uniq = []
        for c in sorted(pool, key=lambda x: (-x["G"], x["neg_R_cnt"])):
            k = tuple(c["A_bits"])
            if k not in seen:
                seen.add(k)
                uniq.append(c)
        top = uniq[:6]
        by_neg = sorted(uniq[6:], key=lambda x: (x["neg_R_cnt"], -x["G"]))
        top.extend(by_neg[:2])
        gs = [round(c["G"], 2) for c in top[:4]]
        negs = [c["neg_R_cnt"] for c in top[:4]]
        print(f"\n=== PAWS GPU PTX ATTACK n={n} (R(B_{n-1}, B_{n}) = {4*n-1}) top4 G={gs} neg={negs} ===", flush=True)
        res = attack_target(n, top, num_walkers=2048, chunk_steps=250, time_limit_s=90.0, seed=7700 + n)
        if res is not None:
            p = out_dir / f"NEW_R_B{n-1}_B{n}_eq_{4*n-1}.json"
            p.write_text(json.dumps(res, indent=2), encoding="utf-8")
            print(f"*** JACKPOT! SAVED {p} ***", flush=True)


if __name__ == "__main__":
    main()
