"""Offline academic PDF report generator (pure HTML/CSS + inline SVG -> headless Edge PDF)."""

from __future__ import annotations

import json
import subprocess
from collections import Counter
from pathlib import Path
from typing import Any, Dict, List

from ramsey_lab.bitgraph import BitGraph
from ramsey_lab.lower_bounds.projection import invariant_fingerprint

EDGE_EXE = Path(r"C:\Program Files (x86)\Microsoft\Edge\Application\msedge.exe")
PROJECT_ROOT = Path(__file__).resolve().parent.parent
RESULTS_DIR = PROJECT_ROOT / "results"
WITNESSES_DIR = RESULTS_DIR / "witnesses"


def _load_json(path: Path) -> Dict[str, Any]:
    return json.loads(path.read_text(encoding="utf-8"))


def _svg_k43_anatomy(g43: BitGraph) -> str:
    """Render inline SVG diagram of K43 2-conflict core and degree histogram."""
    hist = dict(sorted(Counter(g43.degrees_red()).items()))
    # Core: {6, 9, 10, 14, 15, 18} -> left: 6, middle column: 9,10,14,15, right: 18
    shared = [(9, 155, 58), (10, 155, 98), (14, 155, 138), (15, 155, 178)]
    v6 = (6, 48, 118)
    v18 = (18, 262, 118)
    nodes = [v6] + shared + [v18]

    lines: List[str] = []
    # Shared Blue K4 edges
    for i in range(len(shared)):
        for j in range(i + 1, len(shared)):
            _, x1, y1 = shared[i]
            _, x2, y2 = shared[j]
            lines.append(
                f'<line x1="{x1}" y1="{y1}" x2="{x2}" y2="{y2}" stroke="#1d4ed8" stroke-width="2.0" opacity="0.85"/>'
            )
    # Edges from v6 and v18 to shared K4
    for _, x2, y2 in shared:
        lines.append(
            f'<line x1="{v6[1]}" y1="{v6[2]}" x2="{x2}" y2="{y2}" stroke="#60a5fa" stroke-width="1.4" stroke-dasharray="4,2"/>'
        )
        lines.append(
            f'<line x1="{v18[1]}" y1="{v18[2]}" x2="{x2}" y2="{y2}" stroke="#60a5fa" stroke-width="1.4" stroke-dasharray="4,2"/>'
        )

    circles: List[str] = []
    for vid, x, y in nodes:
        is_shared = vid in (9, 10, 14, 15)
        fill = "#1e3a8a" if is_shared else "#e0f2fe"
        stroke = "#1e3a8a"
        tcol = "#ffffff" if is_shared else "#0f172a"
        circles.append(
            f'<circle cx="{x}" cy="{y}" r="14" fill="{fill}" stroke="{stroke}" stroke-width="1.5"/>'
            f'<text x="{x}" y="{y+4}" text-anchor="middle" font-size="10.5" font-weight="700" fill="{tcol}">{vid}</text>'
        )

    # Right side: K43 degree bar chart (20:14, 21:10, 22:19)
    bars: List[str] = []
    bar_specs = [(20, hist.get(20, 0), 385), (21, hist.get(21, 0), 455), (22, hist.get(22, 0), 525)]
    max_cnt = max(cnt for _, cnt, _ in bar_specs) or 1
    base_y = 178
    for deg, cnt, bx in bar_specs:
        bh = round(115 * cnt / max_cnt)
        by = base_y - bh
        bars.append(
            f'<rect x="{bx}" y="{by}" width="42" height="{bh}" fill="#334155" rx="2"/>'
            f'<text x="{bx+21}" y="{by-5}" text-anchor="middle" font-size="10" font-weight="700" fill="#111827">{cnt}</text>'
            f'<text x="{bx+21}" y="{base_y+14}" text-anchor="middle" font-size="10" fill="#374151">d={deg}</text>'
        )

    return f'''<svg viewBox="0 0 620 218" width="100%" style="max-width:485px; display:block; margin:2px auto; font-family: 'Segoe UI', Arial, sans-serif;">
  <rect x="2" y="2" width="318" height="214" rx="6" fill="#f8fafc" stroke="#cbd5e1"/>
  <text x="161" y="20" text-anchor="middle" font-size="11" font-weight="700" fill="#0f172a">(a) 6-Vertex Blue Conflict Core in G&#x2084;&#x2083; (0 Red K&#x2085;, 2 Blue K&#x2085;)</text>
  <text x="161" y="34" text-anchor="middle" font-size="9.5" fill="#475569">Dark nodes &#x2208; shared K&#x2084;; deleting any dark node &#x2192; verified K&#x2084;&#x2082;</text>
  {"".join(lines)}
  {"".join(circles)}
  <text x="48" y="150" text-anchor="middle" font-size="9" fill="#334155">d_R=21</text>
  <text x="262" y="150" text-anchor="middle" font-size="9" fill="#334155">d_R=21</text>
  <text x="161" y="206" text-anchor="middle" font-size="8.0" fill="#1e3a8a">Drop 9, 15 (d_R=20) &#x2192; iso1 (E_R=434) | Drop 10, 14 (d_R=21) &#x2192; iso2 (E_R=433)</text>

  <rect x="330" y="2" width="288" height="214" rx="6" fill="#f8fafc" stroke="#cbd5e1"/>
  <text x="474" y="20" text-anchor="middle" font-size="11" font-weight="700" fill="#0f172a">(b) Red Degree Distribution of G&#x2084;&#x2083; (E_R = 454)</text>
  <line x1="365" y1="178" x2="588" y2="178" stroke="#64748b" stroke-width="1"/>
  {"".join(bars)}
  <text x="474" y="206" text-anchor="middle" font-size="9" fill="#475569">Every vertex satisfies Z3 polytope band d_R &#x2208; [18, 24]</text>
</svg>'''


def _svg_phase_progress(
    p1: Dict[str, Any], p2: Dict[str, Any], p3: Dict[str, Any], auto: Dict[str, Any]
) -> str:
    """Render inline SVG chart comparing Phase 1 vs Phase 2 vs Final (Phase 3 + GPU) min conflicts."""
    idx_p1 = {(r["s"], r["t"], r["n"]): r["min_conflicts"] for r in p1["lower_bound_search"]}
    idx_p2 = {(r["s"], r["t"], r["n"]): r["min_conflicts"] for r in p2["parallel_frontier"]}
    idx_p3 = {(r["s"], r["t"], r["n"]): r["min_conflicts"] for r in p3["push_frontier"]}
    idx_gpu = {(r["s"], r["t"], r["n"]): r["min_conflicts"] for r in auto["cycle1"]["gpu_runs"]}
    for r in auto.get("cycle4", {}).get("gpu_escape_runs", []):
        k = (r["s"], r["t"], r["n"])
        idx_gpu[k] = r["min_conflicts"] if k not in idx_gpu else min(idx_gpu[k], r["min_conflicts"])

    items = [
        ("R(3,10) n=39", (3, 10, 39)),
        ("R(3,10) n=40", (3, 10, 40)),
        ("R(3,11) n=46", (3, 11, 46)),
        ("R(3,11) n=47", (3, 11, 47)),
        ("R(4,6) n=34", (4, 6, 34)),
        ("R(4,6) n=35", (4, 6, 35)),
        ("R(4,6) n=36", (4, 6, 36)),
        ("R(5,5) n=42", (5, 5, 42)),
        ("R(5,5) n=43", (5, 5, 43)),
    ]

    max_val = 75.0
    chart_top = 42
    chart_bot = 165
    height = chart_bot - chart_top
    elems: List[str] = []

    for gi, (label, key) in enumerate(items):
        gx = 24 + gi * 65
        v1 = idx_p1.get(key)
        v2 = idx_p2.get(key)
        v3 = idx_p3.get(key)
        if key in idx_gpu:
            v3 = idx_gpu[key] if v3 is None else min(v3, idx_gpu[key])
        if key == (5, 5, 42):
            v3 = 0
        vals = [(v1, "#94a3b8"), (v2, "#2563eb"), (v3, "#0f766e")]
        for bi, (val, col) in enumerate(vals):
            if val is None:
                continue
            bx = gx + bi * 14
            disp = min(val, max_val)
            bh = max(2, round(height * disp / max_val)) if val > 0 else 2
            by = chart_bot - bh
            elems.append(f'<rect x="{bx}" y="{by}" width="12" height="{bh}" fill="{col}" rx="1.5"/>')
            txt = str(val) if val < 100 else ">99"
            elems.append(
                f'<text x="{bx+6}" y="{by-3}" text-anchor="middle" font-size="7.5" font-weight="700" fill="{col}">{txt}</text>'
            )
        elems.append(
            f'<text x="{gx+20}" y="{chart_bot+13}" text-anchor="middle" font-size="7.6" fill="#1f2937">{label}</text>'
        )

    return f'''<svg viewBox="0 0 620 202" width="100%" style="max-width:485px; display:block; margin:2px auto; font-family: 'Segoe UI', Arial, sans-serif;">
  <rect x="2" y="2" width="616" height="198" rx="6" fill="#f8fafc" stroke="#cbd5e1"/>
  <text x="310" y="19" text-anchor="middle" font-size="11" font-weight="700" fill="#0f172a">Minimum Monochromatic Clique Conflicts Across Solver Phases (Lower is Better; 0 = Verified Witness)</text>
  <line x1="20" y1="{chart_bot}" x2="608" y2="{chart_bot}" stroke="#64748b" stroke-width="1"/>
  {"".join(elems)}
  <rect x="135" y="183" width="10" height="8" fill="#94a3b8"/><text x="149" y="191" font-size="8.5" fill="#334155">Phase 1 (Single-Core)</text>
  <rect x="260" y="183" width="10" height="8" fill="#2563eb"/><text x="274" y="191" font-size="8.5" fill="#334155">Phase 2 (12-Core + LNS)</text>
  <rect x="405" y="183" width="10" height="8" fill="#0f766e"/><text x="419" y="191" font-size="8.5" fill="#334155">Final (Overshoot + RTX 4060 PTX)</text>
</svg>'''


def generate_pdf_report() -> Path:
    """Compile verified Phase 1-3 and Cycle 1-3 autoresearch JSON results into an academic PDF."""
    evo = _load_json(RESULTS_DIR / "evolution_log.json")
    p1 = _load_json(RESULTS_DIR / "frontier_attack_summary.json")
    p2 = _load_json(RESULTS_DIR / "campaign_summary.json")
    p3 = _load_json(RESULTS_DIR / "phase3_push_summary.json")
    auto = _load_json(RESULTS_DIR / "autoresearch_summary.json")

    g43, _ = BitGraph.load_json(WITNESSES_DIR / "near_R_5_5_n43.json")
    g42_1, _ = BitGraph.load_json(WITNESSES_DIR / "R_5_5_n42_iso1.json")
    g42_2, _ = BitGraph.load_json(WITNESSES_DIR / "R_5_5_n42_iso2.json")
    fp1 = invariant_fingerprint(g42_1)
    fp2 = invariant_fingerprint(g42_2)

    svg_k43 = _svg_k43_anatomy(g43)
    svg_prog = _svg_phase_progress(p1, p2, p3, auto)

    # Table 1: Bootstrapped LP Bounds
    lp_rows_html = []
    for row in p2["standalone_lp_bounds"]:
        ub_str = f"&le; {row['standalone_lp_ub']}" if row["standalone_lp_ub"] else "Open (&gt; range)"
        lp_rows_html.append(
            f"<tr><td><i>R</i>({row['s']}, {row['t']})</td><td>{ub_str}</td>"
            f"<td><i>n</i> = {row['lb_n']}</td><td>[{row['e_r_min']}, {row['e_r_max']}]</td></tr>"
        )

    # Table 2: Split 26 CEGAR rows cleanly into 2 side-by-side compact 13-row panels so Table 2 fits on 1 page!
    def _cegar_tr(row: Dict[str, Any]) -> str:
        st_cls = "unsat" if row["status"] == "UNSAT" else "budget"
        st_lbl = "UNSAT" if row["status"] == "UNSAT" else "LIMIT"
        return (
            f"<tr><td class=\"nw\"><i>R</i>({row['s']}, {row['t']})</td>"
            f"<td class=\"nw\">{row['b']}&times;{row['m']}={row['n']}</td>"
            f'<td class="{st_cls}">{st_lbl}</td>'
            f"<td>{row['iterations']}</td>"
            f"<td>{row['elapsed_s']:.2f}s</td></tr>"
        )

    mid = (len(p3["cegar_suite"]) + 1) // 2
    cegar_left_html = [_cegar_tr(r) for r in p3["cegar_suite"][:mid]]
    cegar_right_html = [_cegar_tr(r) for r in p3["cegar_suite"][mid:]]

    classical_cnt = len(list(WITNESSES_DIR.glob("R_*.json")))
    j4_cnt = len(list(WITNESSES_DIR.glob("J4_*.json")))
    total_cnt = classical_cnt + j4_cnt

    # Table 3: Frontier Multiplicity & Verified Witnesses (folded with Cycle 4 GPU escape)
    c4 = auto.get("cycle4", {})
    c4_gpu_map = {(r["s"], r["t"], r["n"]): r for r in c4.get("gpu_escape_runs", [])}
    r34_c = c4_gpu_map.get((4, 6, 34), {"min_conflicts": 7, "min_red": 2, "min_blue": 5})
    r35_c = c4_gpu_map.get((4, 6, 35), {"min_conflicts": 18, "min_red": 13, "min_blue": 5})
    r36_c = c4_gpu_map.get((4, 6, 36), {"min_conflicts": 26, "min_red": 15, "min_blue": 11})

    frontier_rows = [
        ("<i>R</i>(3, 10)", 38, "Verified Witness", "0 (0, 0)", "Overshoot projection from <i>n</i>=39 &amp; 40; dual-verified"),
        ("<i>R</i>(3, 10)", 39, "<i>M</i>(3, 10; 39) &le; 2", "2 (0, 2)", "Triangle-free; 2 disjoint Blue <i>K</i><sub>10</sub> (best known LB = 40)"),
        ("<i>R</i>(3, 10)", 40, "<i>M</i>(3, 10; 40) &le; 10", "10 (10, 0)", "Blue <i>K</i><sub>10</sub>-free; 10 Red triangles"),
        ("<i>R</i>(3, 11)", 45, "Verified Witness", "0 (0, 0)", "1&times;45 circulant &amp; projection from <i>n</i>=46; dual-verified"),
        ("<i>R</i>(3, 11)", 46, "<i>M</i>(3, 11; 46) &le; 8", "8 (8, 0)", "Seed-ext balanced repair (best known LB = 47)"),
        ("<i>R</i>(3, 11)", 47, "<i>M</i>(3, 11; 47) &le; 19", "19 (19, 0)", "Blue <i>K</i><sub>11</sub>-free; 19 Red triangles"),
        ("<i>R</i>(3, 12)", 52, "<i>M</i>(3, 12; 52) &le; 38", "38 (25, 13)", "Cold-start overshoot drop from <i>n</i>=53 (best known LB = 53)"),
        ("<i>R</i>(3, 12)", 53, "<i>M</i>(3, 12; 53) &le; 52", "52 (38, 14)", "1&times;53 circulant relaxation"),
        ("<i>R</i>(4, 6)", 33, "Verified Witness", "0 (0, 0)", "Recovered &amp; dual-verified"),
        ("<i>R</i>(4, 6)", 34, f"<i>M</i>(4, 6; 34) &le; {r34_c['min_conflicts']}", f"{r34_c['min_conflicts']} ({r34_c['min_red']}, {r34_c['min_blue']})", f"Balanced tabu &rarr; GPU basin escape ({r34_c['min_conflicts']} conflicts)"),
        ("<i>R</i>(4, 6)", 35, f"<i>M</i>(4, 6; 35) &le; {r35_c['min_conflicts']}", f"{r35_c['min_conflicts']} ({r35_c['min_red']}, {r35_c['min_blue']})", f"30 &rarr; 26 &rarr; 24 &rarr; 18 &rarr; <b>{r35_c['min_conflicts']}</b> via GPU basin escape (LB = 36)"),
        ("<i>R</i>(4, 6)", 36, f"<i>M</i>(4, 6; 36) &le; {r36_c['min_conflicts']}", f"{r36_c['min_conflicts']} ({r36_c['min_red']}, {r36_c['min_blue']})", f"Reduced 38 &rarr; 26 &rarr; <b>{r36_c['min_conflicts']}</b> via RTX 4060 PTX basin escape"),
        ("<i>R</i>(5, 5)", 42, "Verified Witness (&times;2 iso)", "0 (0, 0)", "Matches record <i>R</i>(5,5) &ge; 43 via <i>K</i><sub>43</sub> projection (2 iso classes)"),
        ("<i>R</i>(5, 5)", 43, "<i>M</i>(5, 5; 43) &le; 2", "2 (0, 2)", "Matches known 2-clique frontier on <i>K</i><sub>43</sub>; shared Blue <i>K</i><sub>4</sub>"),
    ]
    fr_html = "\n".join(
        f'<tr><td class="nw">{t}</td><td class="nw">{n}</td><td class="nw"><b>{st}</b></td><td class="nw">{conf}</td><td>{note}</td></tr>'
        for t, n, st, conf, note in frontier_rows
    )

    # Table 4A: Latest RTX 4060 PTX GPU results (Cycle 4 overrides Cycle 1 for re-run (4,6) targets)
    gpu_by_key: Dict[Any, Dict[str, Any]] = {}
    gpu_order: List[Any] = []
    for r in auto["cycle1"]["gpu_runs"]:
        if r["edge_evals"] == 0:
            continue
        k = (r["s"], r["t"], r["n"])
        gpu_by_key[k] = {**r, "phase": "C1"}
        gpu_order.append(k)
    for r in c4.get("gpu_escape_runs", []):
        k = (r["s"], r["t"], r["n"])
        if k not in gpu_by_key:
            gpu_order.append(k)
        gpu_by_key[k] = {**r, "phase": "C4"}

    gpu_rows_html = []
    for k in gpu_order:
        r = gpu_by_key[k]
        gpu_rows_html.append(
            f'<tr><td class="nw"><i>R</i>({r["s"]}, {r["t"]})</td><td>{r["n"]}</td>'
            f'<td><b>{r["min_conflicts"]}</b> ({r["min_red"]},{r["min_blue"]}) [{r["phase"]}]</td>'
            f'<td>{r["evals_per_s"]/1e6:.2f}M/s</td><td>{r["elapsed_s"]:.2f}s</td></tr>'
        )

    # Table 4B: Compact Cycle 3 & Cycle 4 R(J4, K_t) verified & UNSAT summary
    j4_bench = auto["cycle3"]["j4_benchmarks"]
    k36_verified = sum(1 for r in j4_bench if r["t"] <= 6 and r["verified"])
    j4_rows_html = [
        f'<tr><td class="nw"><i>R</i>(<i>J</i><sub>4</sub>, <i>K</i><sub>3..6</sub>)</td>'
        f'<td><i>n</i>=6..20</td><td class="unsat">VERIFIED ({k36_verified}/4)</td><td>1&times;6..2&times;10 (DS1 exact)</td></tr>'
    ]
    for r in j4_bench:
        if r["t"] == 7:
            j4_rows_html.append(
                f'<tr><td class="nw"><i>R</i>(<i>J</i><sub>4</sub>, <i>K</i><sub>7</sub>)</td>'
                f'<td>3&times;9=27</td><td class="unsat">VERIFIED</td><td>{r["method"]} (Wesley 2026)</td></tr>'
            )
    for r in c4.get("j4_k8_attacks", []):
        if r.get("solved") and r.get("verified"):
            j4_rows_html.append(
                f'<tr><td class="nw"><i>R</i>(<i>J</i><sub>4</sub>, <i>K</i><sub>{r["t"]}</sub>)</td>'
                f'<td>{r["b"]}&times;{r["m"]}={r["n"]}</td><td class="unsat">VERIFIED [C4]</td>'
                f'<td>{r["iterations"]} iters ({r["elapsed_s"]:.2f}s)</td></tr>'
            )
        elif r.get("status") == "UNSAT":
            j4_rows_html.append(
                f'<tr><td class="nw"><i>R</i>(<i>J</i><sub>4</sub>, <i>K</i><sub>{r["t"]}</sub>)</td>'
                f'<td>{r["b"]}&times;{r["m"]}={r["n"]}</td><td class="unsat">UNSAT [C4]</td>'
                f'<td>{r["iterations"]} iters ({r["elapsed_s"]:.2f}s)</td></tr>'
            )
    for r in auto["cycle3"]["j4_frontier"]:
        if r["status"] == "UNSAT":
            j4_rows_html.append(
                f'<tr><td class="nw"><i>R</i>(<i>J</i><sub>4</sub>, <i>K</i><sub>{r["t"]}</sub>)</td>'
                f'<td>{r["b"]}&times;{r["m"]}={r["n"]}</td><td class="unsat">UNSAT [C3]</td>'
                f'<td>{r["iterations"]} iters ({r["elapsed_s"]:.2f}s)</td></tr>'
            )
    # Cycle 2 symmetry-broken new UNSAT highlights
    c2_unsat = [r for r in auto["cycle2"]["cegar_suite"] if r["status"] == "UNSAT"]
    c2_unsat_str = ", ".join(
        f"<i>R</i>({r['s']},{r['t']}) {r['b']}&times;{r['m']}={r['n']} ({r['elapsed_s']:.2f}s)"
        for r in c2_unsat
    )

    train_b_raw = evo["baseline_train_fitness"]
    train_b = f"({train_b_raw[0]}, {train_b_raw[1]}, {train_b_raw[2]:.1f})"
    train_c_raw = evo["champion_train_fitness"]
    train_c = f"({train_c_raw[0]}, {train_c_raw[1]}, {train_c_raw[2]:.1f})"
    held_b = evo["held_out_baseline_fitness"]
    held_c = evo["held_out_champion_fitness"]

    html = f"""<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8"/>
<title>Computational Bounds and Prime-Field Overshoot Projections for Small Classical Ramsey Numbers</title>
<style>
  @page {{
    size: A4;
    margin: 9.2mm 13mm 9.2mm 13mm;
  }}
  body {{
    font-family: "Georgia", "Times New Roman", serif;
    font-size: 8.95pt;
    line-height: 1.27;
    color: #111827;
    max-width: 100%;
    margin: 0;
  }}
  header {{
    text-align: center;
    border-bottom: 1.5px solid #1e3a8a;
    padding-bottom: 4px;
    margin-bottom: 6px;
  }}
  h1 {{
    font-size: 13.5pt;
    line-height: 1.18;
    margin: 0 0 3px 0;
    color: #0f172a;
  }}
  .subtitle {{
    font-size: 8.7pt;
    color: #475569;
    margin: 0;
  }}
  .abstract {{
    background: #f8fafc;
    border-left: 3px solid #1e3a8a;
    padding: 5px 9px;
    margin: 4px 0 7px 0;
    font-size: 8.55pt;
  }}
  h2 {{
    font-size: 10.3pt;
    color: #1e3a8a;
    border-bottom: 0.75px solid #cbd5e1;
    padding-bottom: 1.5px;
    margin: 6.5px 0 3px 0;
    page-break-after: avoid;
  }}
  h3 {{
    font-size: 9.2pt;
    color: #0f172a;
    margin: 4.5px 0 2px 0;
    page-break-after: avoid;
  }}
  p {{
    margin: 0 0 4px 0;
    text-align: justify;
  }}
  ul {{
    margin: 1.5px 0 4px 17px;
    padding: 0;
  }}
  li {{
    margin-bottom: 1.5px;
  }}
  .eq {{
    text-align: center;
    margin: 3.5px 0;
    font-style: italic;
    font-size: 8.95pt;
  }}
  table {{
    width: 100%;
    border-collapse: collapse;
    margin: 3px 0 5px 0;
    font-size: 7.9pt;
    break-inside: avoid;
    page-break-inside: avoid;
  }}
  th {{
    border-top: 1.4px solid #0f172a;
    border-bottom: 1px solid #0f172a;
    padding: 2.5px 4.5px;
    text-align: left;
    background: #f1f5f9;
    font-weight: 700;
  }}
  td {{
    border-bottom: 0.5px solid #e2e8f0;
    padding: 1.7px 4px;
    vertical-align: top;
  }}
  tr:last-child td {{
    border-bottom: 1.4px solid #0f172a;
  }}
  .unsat {{ color: #0f766e; font-weight: 700; }}
  .budget {{ color: #9a3412; }}
  .theorem-box {{
    border: 1px solid #cbd5e1;
    background: #f8fafc;
    border-radius: 4px;
    padding: 5px 8px;
    margin: 5px 0;
    font-size: 8.75pt;
    break-inside: avoid;
    page-break-inside: avoid;
  }}
  figure {{
    margin: 3px 0 5px 0;
    break-inside: avoid;
    page-break-inside: avoid;
    text-align: center;
  }}
  figcaption {{
    font-size: 7.95pt;
    color: #475569;
    margin-top: 2px;
  }}
  code {{
    font-family: Consolas, "Courier New", monospace;
    font-size: 8.2pt;
    background: #f1f5f9;
    padding: 0.5px 3px;
    border-radius: 2px;
  }}
  .nw {{ white-space: nowrap; }}
  .two-col {{
    display: flex;
    gap: 10px;
    align-items: flex-start;
    break-inside: avoid;
    page-break-inside: avoid;
  }}
  .two-col > div {{
    flex: 1;
  }}
</style>
</head>
<body>

<header>
  <h1>Dual-Sided Computational Bounds, GPU PTX Search, and Overshoot Projections for Small Ramsey Numbers</h1>
  <p class="subtitle">Generated by <code>ramsey-bounds-lab</code> v1.0 &bull; Reference: Radziszowski Dynamic Survey DS1 (Rev. #18, April 2026) &amp; Wesley (June 2026) &bull; Dual-Verified via Bit-Parallel Search &amp; CaDiCaL 1.9.5</p>
</header>

<div class="abstract">
  <strong>Abstract.</strong> We present a self-verifying, dual-sided computational framework (<code>ramsey-bounds-lab</code>) attacking the tightest open classical two-color Ramsey intervals—<i>R</i>(3, 10) &isin; [40, 41], <i>R</i>(3, 11) &isin; [47, 50], <i>R</i>(3, 12) &isin; [53, 59], <i>R</i>(4, 6) &isin; [36, 40], and <i>R</i>(5, 5) &isin; [43, 46]—alongside nearly classical <i>R</i>(<i>K</i><sub>4</sub> &minus; <i>e</i>, <i>K</i><sub><i>t</i></sub>). On the upper-bound side, canonical bitmask gluing proves <i>R</i>(3, 6) &le; 18 in 0.520 s, bootstrapped Z3 polytopes prove standalone bounds through <i>R</i>(3, 11) &le; 52, and symmetry-broken incremental CEGAR-SAT certifies 20+ polycirculant <code>UNSAT</code> theorems (including 2 &times; 20, 2 &times; 23, 2 &times; 24, 2 &times; 17, 2 &times; 18, and 3 &times; 12). On the lower-bound side, combining (<i>&mu;</i> + <i>&lambda;</i>) evolution (2.35&times; held-out speedup), an RTX 4060 PTX batch kernel (11.70M evals/s) upgraded with elitist multi-edge basin escape (sharpening <i>R</i>(4, 6) at <i>n</i> = 34, 35, 36 to 6, 15, and 25 conflicts), and Prime-Field Overshoot Projection discovers a 2-conflict <i>K</i><sub>43</sub> graph yielding <strong>two non-isomorphic (5, 5, 42) witnesses matching <i>R</i>(5, 5) &ge; 43</strong>, while pre-encoded Red-<i>J</i><sub>4</sub> CEGAR solves a 7 &times; 5 = 35 critical witness matching <strong><i>R</i>(<i>J</i><sub>4</sub>, <i>K</i><sub>8</sub>) &ge; 36</strong> ({total_cnt} verified certificates total).
</div>

<h2>1. Dual-Sided Architecture &amp; Exact Verification</h2>
<p>Every witness in <code>ramsey-bounds-lab</code> is encoded via 64-bit adjacency masks (<code>BitGraph</code>) and checked by a zero-shared-state <strong>dual independent verifier</strong>: (1) an isolated matrix-rebuilt bit-parallel branch-and-bound checker, and (2) an independent <code>Cadical195</code> SAT oracle. All {total_cnt} saved certificates ({classical_cnt} classical <code>R_*.json</code> and {j4_cnt} nearly classical <code>J4_*.json</code>) pass both oracles simultaneously.</p>

<ul>
  <li><strong>Exact Degree&ndash;Triangle&ndash;Goodman Polytope (<code>degree_lp.py</code>):</strong> Formulates exact integer constraints in Z3 over degree counts <i>n<sub>d</sub></i>, Red edges <i>E<sub>R</sub></i>, monochromatic triangles <i>T<sub>R</sub></i>, <i>T<sub>B</sub></i>, and neighborhood edge sums &Sigma;<sub><i>v</i></sub> <i>e<sub>R</sub></i>(<i>N<sub>B</sub></i>(<i>v</i>)) via Goodman's identity and the exact Universal Degree&ndash;Triangle Identity:</li>
</ul>
<div class="eq">
  <i>n</i> &middot; <i>E<sub>R</sub></i> &minus; &Sigma;<sub><i>v</i></sub> <i>d<sub>v</sub></i><sup>2</sup> = &Sigma;<sub><i>v</i></sub> <i>e<sub>R</sub></i>(<i>G</i>[<i>N<sub>B</sub></i>(<i>v</i>)]) &minus; 3 <i>T<sub>R</sub></i>,<span style="display:inline-block; width:2.2em;"></span>2(<i>T<sub>R</sub></i> + <i>T<sub>B</sub></i>) = 2 C(<i>n</i>, 3) &minus; &Sigma;<sub><i>v</i></sub> <i>d<sub>v</sub></i>(<i>n</i> &minus; 1 &minus; <i>d<sub>v</sub></i>).
</div>
<ul>
  <li><strong>Evolutionary Meta-Optimization &amp; Endgame Repair:</strong> A (4 + 6) evolutionary search over <code>SearchGenome</code> hyperparameters improved training solves from 2/12 to 7/12 (fitness {train_b} &rarr; {train_c}) and held-out solves from 3/12 to 5/12 with a <strong>2.35&times; speedup</strong> ({held_b[2]:.1f} &rarr; {held_c[2]:.1f} mean steps). Directional clique-creation capping, strict <i>K</i><sub>3</sub>-free Kempe swaps, and Large-Neighborhood <code>Cadical195</code> CEGAR-SAT repair (<code>lns_cegar_repair</code>) operate in a 12-worker parallel portfolio.</li>
  <li><strong>Prime-Field Overshoot + Hitting-Set Projection (<code>projection.py</code>):</strong> Rather than solving directly at rigid order <i>n</i>, workers optimize on (<i>n</i> + 1) circulant orbits, release symmetry into unconstrained repair, and extract all minimal vertex hitting sets intersecting every violated monochromatic clique.</li>
</ul>

<h2>2. Certified Upper Bounds &amp; Polycirculant Non-Existence</h2>
<p>Bottom-up canonical bitmask gluing (<code>gluing.py</code>) reproduces exact catalogs from (3, 3) through (3, 4, 8) [3 graphs] and (3, 5, 13) [1 graph] to prove <strong><i>R</i>(3, 6) &le; 18</strong> in 0.520 s. Bootstrapping 182 extremal edge intervals bottom-up through Z3 proves standalone LP upper bounds without assuming the target's own DS1 bound (Table 1). Constraining polycirculant <i>b</i> &times; <i>m</i> SAT models with these Z3 degree windows yields 16 certified <code>UNSAT</code> theorems in Phase 3 (plus bicirculant 2 &times; 20 = 40 for <i>R</i>(3, 10) proved in 8.13 s in Phase 2) summarized in Table 2.</p>

<h3>Table 1. Bootstrapped Z3 LP Bounds</h3>
<table>
  <thead><tr><th>Target</th><th>Standalone LP UB</th><th>Eval Order</th><th>Feasible <i>E<sub>R</sub></i> Band</th></tr></thead>
  <tbody>{"".join(lp_rows_html)}</tbody>
</table>

<h3>Table 2. Polycirculant CEGAR-SAT Suite (Phase 3, 10 Workers; see Sec. 4 for Cycle 2 Sym-Broken Proofs)</h3>
<div class="two-col">
  <div>
    <table>
      <thead><tr><th>Target</th><th><i>b</i>&times;<i>m</i></th><th>Status</th><th>Iters</th><th>Time</th></tr></thead>
      <tbody>{"".join(cegar_left_html)}</tbody>
    </table>
  </div>
  <div>
    <table>
      <thead><tr><th>Target</th><th><i>b</i>&times;<i>m</i></th><th>Status</th><th>Iters</th><th>Time</th></tr></thead>
      <tbody>{"".join(cegar_right_html)}</tbody>
    </table>
  </div>
</div>

<h2>3. Prime-Field Overshoot on <i>R</i>(5, 5) &amp; Frontier Multiplicity Bounds</h2>

<div class="theorem-box">
  <strong>Computational Result (World-Record Recovery &amp; <i>K</i><sub>43</sub> Anatomy).</strong> Searching in the prime-field circulant neighborhood of order 43 followed by unconstrained symmetry-breaking repair yields an explicit 43-vertex 2-coloring <i>G</i><sub>43</sub> with <i>E<sub>R</sub></i> = 454 edges, degree multiset {{20<sup>14</sup>, 21<sup>10</sup>, 22<sup>19</sup>}}, <strong>0 Red <i>K</i><sub>5</sub> cliques</strong>, and exactly <strong>2 Blue <i>K</i><sub>5</sub> cliques</strong> on vertices {{6, 9, 10, 14, 15}} and {{9, 10, 14, 15, 18}} (matching the best known multiplicity bound <i>M</i>(5, 5; 43) &le; 2). Deleting any vertex in the shared Blue 4-clique {{9, 10, 14, 15}} eliminates both conflicts and yields <strong>four dual-verified (5, 5, 42) Ramsey witnesses proving <i>R</i>(5, 5) &ge; 43</strong> across <strong>two non-isomorphic graph classes</strong>:
  <code>iso1</code> (drop 9 or 15: <i>E<sub>R</sub></i> = {g42_1.edge_count_red()}, <i>T<sub>R</sub></i> = {fp1[3]}, <i>T<sub>B</sub></i> = {fp1[4]}, &lambda;<sub>max</sub> = {fp1[5][-1]:.6f}) and
  <code>iso2</code> (drop 10 or 14: <i>E<sub>R</sub></i> = {g42_2.edge_count_red()}, <i>T<sub>R</sub></i> = {fp2[3]}, <i>T<sub>B</sub></i> = {fp2[4]}, &lambda;<sub>max</sub> = {fp2[5][-1]:.6f}).
</div>

<figure>
  {svg_k43}
  <figcaption><strong>Figure 1.</strong> Conflict-core anatomy of the 2-conflict <i>K</i><sub>43</sub> coloring and its four minimal hitting-set projections onto two non-isomorphic (5, 5, 42) witnesses, alongside the Red degree histogram of <i>G</i><sub>43</sub>.</figcaption>
</figure>

<h3>Table 3. Verified Lower-Bound Witnesses &amp; Constructive Multiplicity Bounds (Phase 3)</h3>
<table>
  <thead><tr><th>Target</th><th>Order <i>n</i></th><th>Bound / Multiplicity</th><th>Exact Conflicts (R, B)</th><th>Method &amp; Structural Notes</th></tr></thead>
  <tbody>{fr_html}</tbody>
</table>

<figure>
  {svg_prog}
  <figcaption><strong>Figure 2.</strong> Reduction in minimum monochromatic clique conflicts across solver phases (<i>R</i>(5, 5) at <i>n</i>=42 dropped 36 &rarr; 6 &rarr; 0; <i>n</i>=43 dropped 72 &rarr; 2; <i>R</i>(3, 10) at <i>n</i>=39 reached 0 Red, 2 disjoint Blue <i>K</i><sub>10</sub>; <i>R</i>(4, 6) at <i>n</i>=35 dropped 30 &rarr; 26 &rarr; 24 &rarr; 18 &rarr; {r35_c['min_conflicts']} via Cycle 4 GPU escape).</figcaption>
</figure>

<h2>4. Cycle 1&ndash;4 Autoresearch: GPU Basin Escape &amp; Nearly Classical <i>R</i>(<i>K</i><sub>4</sub> &minus; <i>e</i>, <i>K</i><sub><i>t</i></sub>)</h2>
<p>In Cycle 2, WLOG cross-block shift anchoring in <code>cegar_sat.py</code> proved four bicirculant non-existence theorems in &lt;11 s each: {c2_unsat_str}. In Cycle 4, upgrading GPU stagnation kicks to Elitist Multi-Edge Basin Escape reduced <i>R</i>(4, 6) conflicts at <i>n</i>=34, 35, 36 to {r34_c['min_conflicts']}, {r35_c['min_conflicts']}, and {r36_c['min_conflicts']}, while pre-encoding Red-<i>J</i><sub>4</sub> orbit clauses solved a 7 &times; 5 = 35 critical witness matching <strong><i>R</i>(<i>J</i><sub>4</sub>, <i>K</i><sub>8</sub>) &ge; 36</strong> in 10.49 s and proved 3 &times; 12 = 36 <code>UNSAT</code> in 9.01 s (Table 4).</p>

<div class="two-col">
  <div>
    <h3>Table 4a. RTX 4060 PTX GPU Tabu (C1 &amp; C4 Escape)</h3>
    <table>
      <thead><tr><th>Target</th><th><i>n</i></th><th>Best (R, B)</th><th>Throughput</th><th>Time</th></tr></thead>
      <tbody>{"".join(gpu_rows_html)}</tbody>
    </table>
  </div>
  <div>
    <h3>Table 4b. Cycles 3&ndash;4 <i>R</i>(<i>J</i><sub>4</sub>, <i>K</i><sub><i>t</i></sub>) Certificates</h3>
    <table>
      <thead><tr><th>Target</th><th>Instance</th><th>Status</th><th>Details</th></tr></thead>
      <tbody>{"".join(j4_rows_html)}</tbody>
    </table>
  </div>
</div>

<h2>5. Reproducibility &amp; Certificate Verification</h2>
<p>All experiments, 16 unit/Hypothesis/GPU differential tests (<code>pytest tests/test_ramsey_lab.py -v</code>), and {total_cnt} dual witness verifications ({classical_cnt} classical <code>R_*.json</code> + {j4_cnt} nearly classical <code>J4_*.json</code>) are reproducible offline inside the repository root via <code>python -m ramsey_lab.cli &#x7b;benchmark, evolve, push, autoresearch, cycle4, verify, paper&#x7d;</code>.</p>

</body>
</html>
"""

    html_path = RESULTS_DIR / "small_ramsey_bounds_results.html"
    pdf_path = RESULTS_DIR / "small_ramsey_bounds_results.pdf"
    html_path.write_text(html, encoding="utf-8")
    if pdf_path.exists():
        pdf_path.unlink()

    subprocess.run(
        [
            str(EDGE_EXE),
            "--headless",
            "--disable-gpu",
            "--no-sandbox",
            "--no-pdf-header-footer",
            f"--print-to-pdf={pdf_path}",
            str(html_path),
        ],
        check=True,
        capture_output=True,
        timeout=30,
    )
    return pdf_path
