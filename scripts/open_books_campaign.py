"""Lower-bound campaign for genuinely open book Ramsey numbers (DS1 Rev. #18, Table IXa):

    R(B4, B7)  in [22, 23]  -> a 22-vertex (B4,B7)-coloring would give R(B4,B7)  = 23
    R(B7, B11) in [37, 38]  -> a 37-vertex (B7,B11)-coloring would give R(B7,B11) = 38

Each symmetry shape runs in its own process with a hard wall-clock timeout.  Any SAT model is
re-verified by two independent checkers before it is saved.
"""

from __future__ import annotations

import json
import multiprocessing as mp
import os
import sys
import time
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))
from ramsey_lab.books import adj_to_graph6, solve_book_block_cayley, srg_parameters, verify_book_witness_bitset, verify_book_witness_matrix  # noqa: E402

OUT = ROOT / "results" / "books"


def worker(job, q):
    s, t, fixed, blocks, moduli = job
    try:
        r = solve_book_block_cayley(s, t, blocks, tuple(moduli), fixed=fixed)
        q.put((job, r.status, r.elapsed_s, r.num_vars, r.adj.tolist() if r.adj is not None else None))
    except Exception as exc:  # pragma: no cover
        q.put((job, f"ERROR {exc!r}", 0.0, 0, None))


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    timeout = float(sys.argv[1]) if len(sys.argv) > 1 else 1800.0
    par = int(sys.argv[2]) if len(sys.argv) > 2 else 10
    jobs = [
        # R(B4,B7) on 22 vertices
        (4, 7, 0, 1, (22,)), (4, 7, 0, 2, (11,)), (4, 7, 0, 11, (2,)),
        (4, 7, 1, 1, (21,)), (4, 7, 1, 3, (7,)), (4, 7, 1, 7, (3,)),
        (4, 7, 2, 1, (20,)), (4, 7, 2, 2, (10,)), (4, 7, 2, 4, (5,)), (4, 7, 2, 5, (4,)), (4, 7, 2, 4, (5,)),
        # R(B7,B11) on 37 vertices (circulant impossible: forces srg(37,18,6,11))
        (7, 11, 1, 2, (18,)), (7, 11, 1, 3, (12,)), (7, 11, 1, 4, (9,)), (7, 11, 1, 6, (6,)),
        (7, 11, 1, 9, (4,)), (7, 11, 1, 12, (3,)), (7, 11, 1, 4, (3, 3)), (7, 11, 1, 9, (2, 2)),
    ]
    jobs = list(dict.fromkeys(jobs))
    q = mp.Queue()
    running = {}
    pending = list(jobs)
    log = []
    t0 = time.time()
    while pending or running:
        while pending and len(running) < par:
            job = pending.pop(0)
            p = mp.Process(target=worker, args=(job, q), daemon=True)
            p.start()
            running[job] = (p, time.time())
        try:
            job, status, el, nv, adj = q.get(timeout=2.0)
            p, _ = running.pop(job)
            p.join(timeout=5)
            rec = {"s": job[0], "t": job[1], "fixed": job[2], "blocks": job[3], "group": list(job[4]), "n": job[2] + job[3] * int(np.prod(job[4])), "status": status, "elapsed_s": round(el, 2), "vars": nv}
            line = f"[{time.time()-t0:7.0f}s] R(B{job[0]},B{job[1]}) n={rec['n']} shape {job[2]}+{job[3]}x{job[4]}: {status} ({el:.1f}s)"
            if adj is not None:
                A = np.array(adj, dtype=np.int64)
                v1 = verify_book_witness_matrix(A, job[0], job[1])
                v2 = verify_book_witness_bitset([sum(int(A[u, w]) << w for w in range(len(A))) for u in range(len(A))], len(A), job[0], job[1])
                rec.update({"matrix_ok": v1.passed, "bitset_ok": v2.passed, "graph6": adj_to_graph6(A), "srg": srg_parameters(A), "degrees": sorted(set(A.sum(1).tolist()))})
                line += f" | VERIFIED matrix={v1.passed} bitset={v2.passed} maxcodeg=({v1.max_red_codegree},{v1.max_blue_codegree})"
                if v1.passed and v2.passed:
                    (OUT / f"B{job[0]}_B{job[1]}_n{rec['n']}.json").write_text(json.dumps({**rec, "adjacency_rows": ["".join(map(str, r)) for r in adj]}, indent=1), encoding="utf-8")
                    line += "  *** NEW WITNESS SAVED ***"
            print(line, flush=True)
            log.append(rec)
        except Exception:
            pass
        now = time.time()
        for job, (p, st) in list(running.items()):
            if now - st > timeout:
                p.kill()
                running.pop(job)
                n = job[2] + job[3] * int(np.prod(job[4]))
                print(f"[{now-t0:7.0f}s] R(B{job[0]},B{job[1]}) n={n} shape {job[2]}+{job[3]}x{job[4]}: TIMEOUT ({timeout:.0f}s)", flush=True)
                log.append({"s": job[0], "t": job[1], "fixed": job[2], "blocks": job[3], "group": list(job[4]), "n": n, "status": "TIMEOUT", "elapsed_s": timeout})
        (OUT / "open_books_campaign_log.json").write_text(json.dumps(log, indent=1), encoding="utf-8")
    print("campaign finished", flush=True)
    os._exit(0)


if __name__ == "__main__":
    main()
