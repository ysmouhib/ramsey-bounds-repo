"""Automated cycle-to-cycle self-critique and adaptive tuning rules for autoresearch."""

from __future__ import annotations

from typing import Any, Dict, List


def review_cycle_1(cycle1_data: Dict[str, Any]) -> Dict[str, Any]:
    """Audit Cycle 1 GPU PTX throughput, conflict drops, and K42 projection yields."""
    runs = cycle1_data.get("gpu_runs", [])
    total_evals = sum(r.get("edge_evals", 0) for r in runs)
    total_time = sum(r.get("elapsed_s", 0.0) for r in runs)
    throughput = total_evals / max(1e-6, total_time)
    best_r46 = min((r["min_conflicts"] for r in runs if (r["s"], r["t"], r["n"]) == (4, 6, 35)), default=999)
    new_witnesses = cycle1_data.get("new_verified_witnesses", [])

    findings: List[str] = [
        f"RTX 4060 PTX batch engine achieved {throughput / 1e6:.2f}M edge-delta evaluations/sec across {len(runs)} targets.",
        f"Harvested {len(new_witnesses)} verified witnesses/isomorphism classes during Cycle 1.",
    ]
    adaptations: List[str] = [
        "Cycle 2 switches to isolated 10-worker CPU ProcessPoolExecutor after releasing CUDA context.",
        "Enable WLOG cross-block shift anchoring in CEGAR-SAT to accelerate 2-block and 3-block UNSAT proofs.",
        "Lift LNS-CEGAR-SAT patch time budget (0.5s -> 2.5s) and iteration cap (300 -> 3500) for low-conflict s=3 graphs.",
    ]
    if best_r46 <= 20:
        findings.append(f"GPU PTX sharpened R(4,6) n=35 down to {best_r46} conflicts.")
    return {
        "cycle": 1,
        "name": "GPU PTX Batched Tabu",
        "throughput_evals_per_sec": throughput,
        "findings": findings,
        "adaptations_for_next_cycle": adaptations,
    }


def review_cycle_2(cycle2_data: Dict[str, Any]) -> Dict[str, Any]:
    """Audit Cycle 2 symmetry-broken CEGAR-SAT proofs and LNS endgame repairs."""
    cegar = cycle2_data.get("cegar_suite", [])
    unsat_cnt = sum(1 for r in cegar if r["status"] == "UNSAT")
    sat_cnt = sum(1 for r in cegar if r["status"] == "SAT")
    lb_runs = cycle2_data.get("lns_and_portfolio", [])
    solved_lb = [r for r in lb_runs if r.get("solved")]

    findings = [
        f"Symmetry-broken CEGAR-SAT certified {unsat_cnt}/{len(cegar)} UNSAT and {sat_cnt} SAT polycirculant classifications.",
        f"LNS + portfolio solved {len(solved_lb)}/{len(lb_runs)} open classical lower-bound probes.",
    ]
    adaptations = [
        "Cycle 3 expands coverage beyond K_s to nearly classical R(K_4 - e, K_t) = R(J_4, K_t) in DS1 Section 3.",
        "Enforce independent dual verification (bit-parallel + Cadical195 J_4 SAT oracle) on every J_4 witness.",
    ]
    return {
        "cycle": 2,
        "name": "Symmetry-Broken CEGAR-SAT & Deep LNS Repair",
        "unsat_proved": unsat_cnt,
        "sat_found": sat_cnt,
        "findings": findings,
        "adaptations_for_next_cycle": adaptations,
    }


def review_cycle_3(cycle3_data: Dict[str, Any]) -> Dict[str, Any]:
    """Audit Cycle 3 generalized R(J_4, K_t) benchmark & frontier discoveries."""
    bench = cycle3_data.get("j4_benchmarks", [])
    frontier = cycle3_data.get("j4_frontier", [])
    verified_bench = sum(1 for r in bench if r.get("verified"))
    unsat_frontier = sum(1 for r in frontier if r.get("status") == "UNSAT")
    solved_frontier = [r for r in frontier if r.get("solved") and r.get("verified")]

    findings = [
        f"Recovered and dual-verified {verified_bench}/{len(bench)} exact DS1 R(J_4, K_t) witnesses (t=3..7, up to R(J_4, K_7)=28).",
        f"Frontier R(J_4, K_8..K_9): {unsat_frontier} polycirculant UNSAT certificates, {len(solved_frontier)} frontier witnesses solved.",
    ]
    return {
        "cycle": 3,
        "name": "Nearly Classical R(K_4 - e, K_t) Dual Engine",
        "verified_benchmarks": verified_bench,
        "unsat_certificates": unsat_frontier,
        "findings": findings,
        "adaptations_for_next_cycle": [
            "Upgrade GPU PTX stagnation escape from 1-edge flip to elitist multi-edge basin escape (global_best + 4-7 flips).",
            "Pre-encode Red J_4 orbit clauses in j_ramsey.py for n<=38 to unlock deeper R(J_4, K_8) polycirculant blocks.",
        ],
    }


def review_cycle_4(cycle4_data: Dict[str, Any]) -> Dict[str, Any]:
    """Audit Cycle 4 GPU elitist basin-escape runs and pre-encoded R(J_4, K_8) polycirculant attacks."""
    gpu_runs = cycle4_data.get("gpu_escape_runs", [])
    total_evals = sum(r.get("edge_evals", 0) for r in gpu_runs)
    total_time = sum(r.get("elapsed_s", 0.0) for r in gpu_runs)
    throughput = total_evals / max(1e-6, total_time) if gpu_runs else 0.0
    j4_runs = cycle4_data.get("j4_k8_attacks", [])
    unsat_cnt = sum(1 for r in j4_runs if r.get("status") == "UNSAT")
    sat_cnt = sum(1 for r in j4_runs if r.get("solved") and r.get("verified"))

    best_summary = ", ".join(
        f"n={r['n']}:{r['min_conflicts']}({r['min_red']},{r['min_blue']})" for r in gpu_runs
    )
    findings = [
        f"Cycle 4 GPU elitist basin escape ran at {throughput / 1e6:.2f}M edge-evals/s on R(4,6) [{best_summary}].",
        f"Pre-encoded R(J_4, K_8) polycirculant CEGAR + seed-extension yielded {unsat_cnt} UNSAT theorems and {sat_cnt} SAT witnesses across {len(j4_runs)} probes.",
    ]
    return {
        "cycle": 4,
        "name": "Elitist GPU Basin Escape & Pre-Encoded R(J_4, K_8)",
        "throughput_evals_per_sec": throughput,
        "j4_k8_unsat": unsat_cnt,
        "j4_k8_sat": sat_cnt,
        "findings": findings,
        "adaptations_for_next_cycle": [
            "Integrate Cycle 4 findings into 3-page publication PDF and verify every witness and unit test.",
        ],
    }
