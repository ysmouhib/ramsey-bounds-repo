#!/usr/bin/env python3
"""Exhaustive static and kernel-level Lean 4.35.0 axiom auditor for RamseyProofs."""
from __future__ import annotations

import argparse
from pathlib import Path
import re
import shutil
import subprocess

LEAN_DIR = Path(__file__).resolve().parent

FORBIDDEN = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("@[extern]", re.compile(r"@\[[^\]]*\bextern\b")),
    ("@[csimp]", re.compile(r"@\[[^\]]*\bcsimp\b")),
    ("@[implemented_by]", re.compile(r"@\[[^\]]*\bimplemented_by\b")),
    ("unsafe", re.compile(r"\bunsafe\b")),
    ("axiom", re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?axiom\b")),
]
THM_DECL_RE = re.compile(r"(?m)^(?:(?:private|protected|noncomputable)\s+)*(theorem|lemma)\s+([^\s:(]+)")


def strip_lean_comments_and_strings(text: str) -> str:
    out: list[str] = []
    i, n, depth, in_line, in_str = 0, len(text), 0, False, False
    while i < n:
        ch = text[i]
        nxt = text[i + 1] if i + 1 < n else ""
        if in_line:
            if ch == "\n":
                in_line = False
                out.append("\n")
            else:
                out.append(" ")
            i += 1
            continue
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                out.extend((" ", " "))
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                out.extend((" ", " "))
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue
        if in_str:
            if ch == "\\" and i + 1 < n:
                out.extend((" ", "\n" if nxt == "\n" else " "))
                i += 2
                continue
            if ch == '"':
                in_str = False
            out.append("\n" if ch == "\n" else " ")
            i += 1
            continue
        if ch == "-" and nxt == "-":
            in_line = True
            out.extend((" ", " "))
            i += 2
            continue
        if ch == "/" and nxt == "-":
            depth = 1
            out.extend((" ", " "))
            i += 2
            continue
        if ch == '"':
            in_str = True
            out.append(" ")
            i += 1
            continue
        out.append(ch)
        i += 1
    return "".join(out)


def audit_static() -> tuple[int, int]:
    root_lean = strip_lean_comments_and_strings((LEAN_DIR / "RamseyProofs.lean").read_text(encoding="utf-8"))
    mods = re.findall(r"(?m)^\s*import\s+(RamseyProofs\.[A-Za-z0-9_.']+)\s*$", root_lean)
    assert len(mods) == 10, f"Expected 10 RamseyProofs modules, found {len(mods)}"
    thm_cnt = 0
    for mod in mods:
        p = LEAN_DIR / Path(*mod.split(".")).with_suffix(".lean")
        cleaned = strip_lean_comments_and_strings(p.read_text(encoding="utf-8"))
        for label, pat in FORBIDDEN:
            m = pat.search(cleaned)
            if m:
                ln = cleaned[: m.start()].count("\n") + 1
                raise AssertionError(f"Forbidden token `{label}` in {p.relative_to(LEAN_DIR)}:{ln}")
        thm_cnt += len(THM_DECL_RE.findall(cleaned))
    return len(mods), thm_cnt


def audit_kernel(skip_build: bool) -> dict[str, int]:
    if shutil.which("lake") is None:
        raise RuntimeError("`lake` executable not found on PATH.")
    if not skip_build:
        subprocess.run(["lake", "build"], cwd=LEAN_DIR, check=True)
    chk = subprocess.run(["lake", "env", "lean", "CheckAxioms.lean"], cwd=LEAN_DIR, text=True, capture_output=True, check=True)
    expected_ax = (LEAN_DIR / "AXIOMS.txt").read_text(encoding="utf-8").strip()
    assert chk.stdout.strip() == expected_ax, f"CheckAxioms.lean output drifted from AXIOMS.txt:\n{chk.stdout}"

    metaprog = """import Lean
import RamseyProofs

open Lean in
#eval show Elab.Command.CommandElabM Unit from do
  let env ← getEnv
  let allowed : List Name := [`propext, `Classical.choice, `Quot.sound]
  let mut totalThms : Nat := 0
  let mut constructive : Nat := 0
  let mut standard : Nat := 0
  let mut bad : List String := []
  for (name, cinfo) in env.constants.toList do
    let s := name.toString
    let inCore := s.startsWith "RamseyProofs." || s.startsWith "_private.RamseyProofs."
    if inCore && !cinfo.isUnsafe then
      match cinfo with
      | .thmInfo _ =>
        if !(name.isInternal && !s.startsWith "_private.RamseyProofs.") then
          totalThms := totalThms + 1
          let axs ← collectAxioms name
          if axs.isEmpty then
            constructive := constructive + 1
          else
            standard := standard + 1
          for ax in axs do
            if !allowed.contains ax then
              bad := s!"{name}: [{String.intercalate ", " (axs.toList.map toString)}]" :: bad
      | _ => pure ()
  IO.println s!"COLLECT_AXIOMS_SUMMARY total={totalThms} constructive={constructive} standard={standard} bad={bad.length}"
  if !bad.isEmpty then
    throwError "Forbidden axioms in RamseyProofs"
"""
    proc = subprocess.run(["lake", "env", "lean", "--stdin"], input=metaprog, text=True, capture_output=True, cwd=LEAN_DIR, check=True)
    out = proc.stdout + "\n" + proc.stderr
    m = re.search(r"COLLECT_AXIOMS_SUMMARY\s+total=(\d+)\s+constructive=(\d+)\s+standard=(\d+)\s+bad=(\d+)", out)
    if not m:
        raise RuntimeError(f"Missing summary:\n{out}")
    res = {"total": int(m.group(1)), "constructive": int(m.group(2)), "standard": int(m.group(3)), "bad": int(m.group(4))}
    assert res["bad"] == 0 and res["total"] > 0
    return res


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--static-only", action="store_true")
    ap.add_argument("--skip-build", action="store_true")
    args = ap.parse_args()
    n_mods, n_thms = audit_static()
    print(f"[OK] Static Lean lint: {n_mods} Init-only modules, {n_thms} source theorems — ZERO sorry/admit/native_decide/extern/csimp/unsafe/axiom.")
    if args.static_only:
        return
    res = audit_kernel(skip_build=args.skip_build)
    print(f"[OK] Kernel Lean.collectAxioms & AXIOMS.txt parity: {res['total']} `.thmInfo` decls ({res['constructive']} `[]`, {res['standard']} standard, 0 forbidden).")


if __name__ == "__main__":
    main()
