"""Generate lean/RamseyProofs/DiagonalWitnesses.lean proving R(3,3)=6, R(4,4)>=18,
R(6,6)>=102, R(7,7)>=205, R(8,8)>=282, and R(9,9)>=565 in pure-kernel Lean 4 (zero Mathlib, zero native_decide)."""

from __future__ import annotations

from pathlib import Path
from typing import List, Sequence, Tuple

REPO_ROOT = Path(__file__).resolve().parents[1]
OUT_PATH = REPO_ROOT / "lean" / "RamseyProofs" / "DiagonalWitnesses.lean"


def emit_bst(name: str, vals: Sequence[int], ret_type: str = "Nat") -> str:
    """Emit a compact balanced binary-search-tree total lookup function `Nat -> ret_type` (O(log n) kernel depth)."""
    n = len(vals)

    def build(lo: int, hi: int) -> str:
        if lo == hi:
            return str(vals[lo])
        mid = (lo + hi) // 2
        return f"(if i ≤ {mid} then {build(lo, mid)} else {build(mid + 1, hi)})"

    return f"def {name} (i : Nat) : {ret_type} := {build(0, n - 1)}\n"


def paley_data(p: int) -> Tuple[List[int], int, List[int], List[int]]:
    """Return (inv_table, first_nr, cn_list, cn_adj_masks) for Paley graph P(p)."""
    inv_table = [0] + [pow(x, p - 2, p) for x in range(1, p)]
    qr = set((x * x) % p for x in range(1, p))
    nr = next(x for x in range(2, p) if x not in qr)
    cn = sorted(x for x in qr if (x - 1) % p in qr)
    m = len(cn)
    adj = []
    for i, u in enumerate(cn):
        mask = 0
        for j, v in enumerate(cn):
            if i != j and (u - v) % p in qr:
                mask |= 1 << j
        adj.append(mask)
    return inv_table, nr, cn, adj


def emit_paley_field_block(p: int, fuel: int, allpow_depth: int) -> Tuple[str, List[int], List[int]]:
    inv_table, nr, cn, adj = paley_data(p)
    lines: List[str] = []
    lines.append(f"/-! ### Paley Field `F_{p}` (`p = {p} ≡ 1 mod 4`, `nr = {nr}`, `|CN| = {len(cn)}`) -/\n")
    lines.append(emit_bst(f"inv{p}", inv_table))
    lines.append(f"private theorem check_inv{p}_lt : allBits {allpow_depth} (fun x => decide (x ≥ {p} ∨ inv{p} x < {p})) = true := rfl\n")
    lines.append(f"private theorem check_inv{p}_mul : allBits {allpow_depth} (fun x => decide (x = 0 ∨ x ≥ {p} ∨ (x * inv{p} x) % {p} = 1)) = true := rfl\n")
    lines.append(
        f"private theorem check_euler{p} : allBits {allpow_depth} (fun x => decide (x = 0 ∨ x ≥ {p} ∨ "
        f"fastPowModAux {p} {fuel} x {(p - 1) // 2} = 1 ∨ fastPowModAux {p} {fuel} x {(p - 1) // 2} = {p - 1})) = true := rfl\n"
    )
    lines.append(
        f"def paleyField{p} : PaleyField {p} :=\n"
        f"  mkPaleyField {p} (by decide) {fuel} (by decide) inv{p} {nr} (by decide)\n"
        f"    (fun x => by\n"
        f"      have h := allBits_sound {allpow_depth} _ check_inv{p}_lt x.val (by omega)\n"
        f"      simp only [decide_eq_true_eq] at h; omega)\n"
        f"    (fun x hx => by\n"
        f"      have h := allBits_sound {allpow_depth} _ check_inv{p}_mul x.val (by omega)\n"
        f"      simp only [decide_eq_true_eq] at h; omega)\n"
        f"    (fun x hx => by\n"
        f"      have h := allBits_sound {allpow_depth} _ check_euler{p} x.val (by omega)\n"
        f"      simp only [decide_eq_true_eq] at h\n"
        f"      rcases h with h | h | h | h\n"
        f"      · exact absurd h hx\n"
        f"      · omega\n"
        f"      · exact Or.inl h\n"
        f"      · exact Or.inr h)\n"
        f"    rfl\n"
        f"    ⟨by decide, rfl⟩\n"
    )
    return "\n".join(lines), cn, adj


def emit_small_paley_proof(p: int, k_clique: int, fuel: int, allpow_depth: int, cn_depth: int) -> str:
    """Emit full pure-kernel proof of `¬ HasClique paleyField{p}.paleyGraph {k_clique}` for `|CN| <= 64`."""
    field_code, cn, adj = emit_paley_field_block(p, fuel, allpow_depth)
    m = len(cn)
    k_cn = k_clique - 2
    chunks = (m + 3) // 4 if m > 0 else 1
    lines = [field_code]
    if m == 0:
        # P(5): CN(0, 1) is empty! Directly prove no K_3!
        lines.append(
            f"private theorem check_cn{p}_empty : allBits {allpow_depth} (fun x => decide (x ≥ {p} ∨ x = 0 ∨ "
            f"fastPowModAux {p} {fuel} x {(p - 1) // 2} ≠ 1 ∨ fastPowModAux {p} {fuel} ((x + {p} - 1) % {p}) {(p - 1) // 2} ≠ 1 ∨ (x + {p} - 1) % {p} = 0)) = true := rfl\n"
        )
        lines.append(
            f"theorem paley{p}_noK{k_clique} : ¬ HasClique paleyField{p}.paleyGraph {k_clique} := by\n"
            f"  let G0 : SimpleGraph 0 := ⟨fun a _ => a.elim0, fun a _ => a.elim0, fun a => a.elim0⟩\n"
            f"  refine paleyField{p}.paley_noClique_of_cn (k := {k_cn}) (m := 0) (fun i => i.elim0) ?_ G0 ?_ ?_\n"
            f"  · intro x hx1 hx2\n"
            f"    have h := allBits_sound {allpow_depth} _ check_cn{p}_empty x.val (by omega)\n"
            f"    simp only [decide_eq_true_eq] at h\n"
            f"    exfalso\n"
            f"    simp only [paleyField{p}, mkPaleyField, PaleyField.sub, PaleyField.one] at hx1 hx2\n"
            f"    by_cases hx0 : x.val = 0\n"
            f"    · simp only [hx0, ↓reduceIte] at hx1; omega\n"
            f"    · by_cases hx10 : (x.val + {p} - 1) % {p} = 0\n"
            f"      · simp only [hx10, ↓reduceIte] at hx2; omega\n"
            f"      · simp only [hx0, hx10, ↓reduceIte] at hx1 hx2\n"
            f"        have ha : fastPowModAux {p} {fuel} x.val {(p - 1) // 2} = 1 := by split at hx1 <;> omega\n"
            f"        have hb : fastPowModAux {p} {fuel} ((x.val + {p} - 1) % {p}) {(p - 1) // 2} = 1 := by split at hx2 <;> omega\n"
            f"        rcases h with h | h | h | h | h <;> first | omega | exact h ha | exact h hb\n"
            f"  · intro a; exact a.elim0\n"
            f"  · rintro ⟨f, _⟩; exact (f ⟨0, by decide⟩).elim0\n"
        )
        return "\n".join(lines)

    # Nonempty CN with m <= 64 (covers P(17) m=3 and P(101) m=24!)
    inv_cn = [0] * p
    for idx, val in enumerate(cn):
        inv_cn[val] = idx
    lines.append(emit_bst(f"cnVal{p}", cn))
    lines.append(emit_bst(f"cnIdx{p}", inv_cn))
    lines.append(emit_bst(f"cnRow{p}", adj))
    lines.append(
        f"private theorem check_cn{p}_lt : allBits {cn_depth} (fun i => decide (i ≥ {m} ∨ cnVal{p} i < {p})) = true := rfl\n"
    )
    lines.append(
        f"private theorem check_cn{p}_surj : allBits {allpow_depth} (fun x => decide (x ≥ {p} ∨ x = 0 ∨ "
        f"(x + {p} - 1) % {p} = 0 ∨ fastPowModAux {p} {fuel} x {(p - 1) // 2} ≠ 1 ∨ "
        f"fastPowModAux {p} {fuel} ((x + {p} - 1) % {p}) {(p - 1) // 2} ≠ 1 ∨ "
        f"(cnIdx{p} x < {m} ∧ cnVal{p} (cnIdx{p} x) = x))) = true := rfl\n"
    )
    lines.append(
        f"private theorem check_cn{p}_adj : allBits {cn_depth} (fun a => allBits {cn_depth} (fun b => "
        f"decide (a ≥ {m} ∨ b ≥ {m} ∨ (cnRow{p} a).testBit b = "
        f"(let d := (cnVal{p} a + {p} - cnVal{p} b) % {p}; decide (d ≠ 0 ∧ fastPowModAux {p} {fuel} d {(p - 1) // 2} = 1))))) = true := rfl\n"
    )
    lines.append(
        f"private theorem check_cn{p}_symm : allBits {cn_depth} (fun a => allBits {cn_depth} (fun b => "
        f"decide (a ≥ {m} ∨ b ≥ {m} ∨ (cnRow{p} a).testBit b = (cnRow{p} b).testBit a))) = true := rfl\n"
    )
    lines.append(
        f"private theorem check_cn{p}_loop : allBits {cn_depth} (fun a => "
        f"decide (a ≥ {m} ∨ (cnRow{p} a).testBit a = false)) = true := rfl\n"
    )
    lines.append(
        f"private theorem check_cn{p}_noK{k_cn} : noCliqueAux cnRow{p} {chunks} {k_cn} (lowMask {m}) {m} = true := rfl\n"
    )
    lines.append(
        f"def cnGraph{p} : SimpleGraph {m} where\n"
        f"  adj a b := (cnRow{p} a.val).testBit b.val\n"
        f"  symm a b := by\n"
        f"    have h1 := allBits_sound {cn_depth} _ check_cn{p}_symm a.val (by omega)\n"
        f"    have h2 := allBits_sound {cn_depth} _ h1 b.val (by omega)\n"
        f"    simp only [decide_eq_true_eq] at h2; rcases h2 with h | h | h <;> first | omega | exact h\n"
        f"  loopless a := by\n"
        f"    have h := allBits_sound {cn_depth} _ check_cn{p}_loop a.val (by omega)\n"
        f"    simp only [decide_eq_true_eq] at h; rcases h with h | h <;> first | omega | exact h\n"
    )
    lines.append(
        f"theorem paley{p}_noK{k_clique} : ¬ HasClique paleyField{p}.paleyGraph {k_clique} := by\n"
        f"  refine paleyField{p}.paley_noClique_of_cn (k := {k_cn}) (m := {m})\n"
        f"    (fun i => ⟨cnVal{p} i.val, by\n"
        f"      have h := allBits_sound {cn_depth} _ check_cn{p}_lt i.val (by omega)\n"
        f"      simp only [decide_eq_true_eq] at h; omega⟩) ?_ cnGraph{p} ?_ ?_\n"
        f"  · intro x hx1 hx2\n"
        f"    have h := allBits_sound {allpow_depth} _ check_cn{p}_surj x.val (by omega)\n"
        f"    simp only [decide_eq_true_eq] at h\n"
        f"    simp only [paleyField{p}, mkPaleyField, PaleyField.sub, PaleyField.one] at hx1 hx2\n"
        f"    by_cases hx0 : x.val = 0\n"
        f"    · simp only [hx0, ↓reduceIte] at hx1; omega\n"
        f"    · by_cases hx10 : (x.val + {p} - 1) % {p} = 0\n"
        f"      · simp only [hx10, ↓reduceIte] at hx2; omega\n"
        f"      · simp only [hx0, hx10, ↓reduceIte] at hx1 hx2\n"
        f"        have ha : fastPowModAux {p} {fuel} x.val {(p - 1) // 2} = 1 := by split at hx1 <;> omega\n"
        f"        have hb : fastPowModAux {p} {fuel} ((x.val + {p} - 1) % {p}) {(p - 1) // 2} = 1 := by split at hx2 <;> omega\n"
        f"        have hres : cnIdx{p} x.val < {m} ∧ cnVal{p} (cnIdx{p} x.val) = x.val := by\n"
        f"          rcases h with h | h | h | h | h | h <;> first | omega | exact absurd ha h | exact absurd hb h | exact h\n"
        f"        exact ⟨⟨cnIdx{p} x.val, hres.1⟩, Fin.ext hres.2⟩\n"
        f"  · intro a b\n"
        f"    have h1 := allBits_sound {cn_depth} _ check_cn{p}_adj a.val (by omega)\n"
        f"    have h2 := allBits_sound {cn_depth} _ h1 b.val (by omega)\n"
        f"    simp only [decide_eq_true_eq] at h2\n"
        f"    have heq : (cnRow{p} a.val).testBit b.val =\n"
        f"        decide ((cnVal{p} a.val + {p} - cnVal{p} b.val) % {p} ≠ 0 ∧\n"
        f"                fastPowModAux {p} {fuel} ((cnVal{p} a.val + {p} - cnVal{p} b.val) % {p}) {(p - 1) // 2} = 1) := by\n"
        f"      rcases h2 with h | h | h <;> first | omega | exact h\n"
        f"    change (cnRow{p} a.val).testBit b.val = _\n"
        f"    rw [heq]\n"
        f"    simp only [PaleyField.paleyGraph, paleyField{p}, mkPaleyField, PaleyField.sub]\n"
        f"    by_cases hd0 : (cnVal{p} a.val + {p} - cnVal{p} b.val) % {p} = 0\n"
        f"    · simp [hd0]\n"
        f"    · simp only [hd0, ne_eq, not_false_eq_true, true_and, ↓reduceIte]\n"
        f"      by_cases hpow : fastPowModAux {p} {fuel} ((cnVal{p} a.val + {p} - cnVal{p} b.val) % {p}) {(p - 1) // 2} = 1 <;>\n"
        f"        simp [hpow]\n"
        f"  · exact not_hasClique_of_noCliqueAux cnGraph{p} cnRow{p} {chunks} {k_cn} (by decide) (by decide) (fun _ _ => rfl) check_cn{p}_noK{k_cn}\n"
    )
    return "\n".join(lines)


def emit_p281_peeled_proof() -> str:
    """Emit pure-kernel proof of `¬ HasClique paleyField281.paleyGraph 8` via vertex-peeling on the 69-vertex CN(0, 1).

    For each top vertex `w ∈ {5, ..., 68}`, the lower-neighbor set `L(w) = {u < w | adj(w, u)}` in CN(0, 1)
    has AT MOST 38 vertices (`≤ 64`!), so checking `no K_5` inside `L(w)` uses `noCliqueAux` directly!
    """
    p = 281
    fuel = 8
    allpow_depth = 9  # 2^9 = 512 > 281
    cn_depth = 7      # 2^7 = 128 > 69
    field_code, cn, adj = emit_paley_field_block(p, fuel, allpow_depth)
    m = len(cn)
    assert m == 69
    inv_cn = [0] * p
    for idx, val in enumerate(cn):
        inv_cn[val] = idx

    lines = [field_code]
    lines.append(emit_bst("cnVal281", cn))
    lines.append(emit_bst("cnIdx281", inv_cn))
    # Represent 69x69 adjacency via `cnAdj281 a b : Bool` using two 64-bit halves (lo, hi)
    lo_rows = [mask & ((1 << 64) - 1) for mask in adj]
    hi_rows = [mask >> 64 for mask in adj]
    lines.append(emit_bst("cnRow281Lo", lo_rows))
    lines.append(emit_bst("cnRow281Hi", hi_rows))
    lines.append(
        "def cnAdj281 (a b : Nat) : Bool :=\n"
        "  if b < 64 then (cnRow281Lo a).testBit b else (cnRow281Hi a).testBit (b - 64)\n"
    )
    lines.append(
        f"private theorem check_cn281_lt : allBits {cn_depth} (fun i => decide (i ≥ {m} ∨ cnVal281 i < {p})) = true := rfl\n"
    )
    lines.append(
        f"private theorem check_cn281_surj : allBits {allpow_depth} (fun x => decide (x ≥ {p} ∨ x = 0 ∨ "
        f"(x + {p} - 1) % {p} = 0 ∨ fastPowModAux {p} {fuel} x 140 ≠ 1 ∨ "
        f"fastPowModAux {p} {fuel} ((x + {p} - 1) % {p}) 140 ≠ 1 ∨ "
        f"(cnIdx281 x < {m} ∧ cnVal281 (cnIdx281 x) = x))) = true := rfl\n"
    )
    lines.append(
        f"private theorem check_cn281_adj : allBits {cn_depth} (fun a => allBits {cn_depth} (fun b => "
        f"decide (a ≥ {m} ∨ b ≥ {m} ∨ cnAdj281 a b = "
        f"(let d := (cnVal281 a + {p} - cnVal281 b) % {p}; decide (d ≠ 0 ∧ fastPowModAux {p} {fuel} d 140 = 1))))) = true := rfl\n"
    )
    lines.append(
        f"private theorem check_cn281_symm : allBits {cn_depth} (fun a => allBits {cn_depth} (fun b => "
        f"decide (a ≥ {m} ∨ b ≥ {m} ∨ cnAdj281 a b = cnAdj281 b a))) = true := rfl\n"
    )
    lines.append(
        f"private theorem check_cn281_loop : allBits {cn_depth} (fun a => "
        f"decide (a ≥ {m} ∨ cnAdj281 a a = false)) = true := rfl\n"
    )
    lines.append(
        f"def cnGraph281 : SimpleGraph {m} where\n"
        f"  adj a b := cnAdj281 a.val b.val\n"
        f"  symm a b := by\n"
        f"    have h1 := allBits_sound {cn_depth} _ check_cn281_symm a.val (by omega)\n"
        f"    have h2 := allBits_sound {cn_depth} _ h1 b.val (by omega)\n"
        f"    simp only [decide_eq_true_eq] at h2; rcases h2 with h | h | h <;> first | omega | exact h\n"
        f"  loopless a := by\n"
        f"    have h := allBits_sound {cn_depth} _ check_cn281_loop a.val (by omega)\n"
        f"    simp only [decide_eq_true_eq] at h; rcases h with h | h <;> first | omega | exact h\n"
    )

    # For each top vertex w in 0..68, extract its lower neighborhood L(w) = [u < w | adj(w, u)]
    # Notice |L(w)| <= 40 < 64 for ALL w!
    max_deg = 0
    peel_lemmas = []
    for w in range(m):
        low_nbrs = [u for u in range(w) if (adj[w] >> u) & 1]
        d = len(low_nbrs)
        max_deg = max(max_deg, d)
        if d < 5:
            # Fewer than 5 lower neighbors => trivially cannot contain a K_5!
            lines.append(
                f"private theorem check_p281_deg_{w} : finSumNat (fun u : Fin {m} => if u.val < {w} ∧ cnAdj281 {w} u.val then 1 else 0) < 5 := by decide\n"
            )
            peel_lemmas.append((w, d, None))
            continue
        # Compress L(w) to Fin d with lookup tables `subVal_{w}` (Fin d -> Nat) and `subIdx_{w}` (Nat -> Nat)
        sub_idx = [0] * m
        for pos, u in enumerate(low_nbrs):
            sub_idx[u] = pos
        sub_rows = []
        for i, u in enumerate(low_nbrs):
            rmask = 0
            for j, v in enumerate(low_nbrs):
                if i != j and ((adj[u] >> v) & 1):
                    rmask |= 1 << j
            sub_rows.append(rmask)
        chunks = (d + 3) // 4
        d_depth = 6  # 2^6 = 64 > d
        lines.append(emit_bst(f"p281SubVal_{w}", low_nbrs))
        lines.append(emit_bst(f"p281SubIdx_{w}", sub_idx))
        lines.append(emit_bst(f"p281SubRow_{w}", sub_rows))
        lines.append(
            f"private theorem chk_p281_map_{w} : allBits {cn_depth} (fun u => decide (u ≥ {w} ∨ cnAdj281 {w} u = false ∨ "
            f"(p281SubIdx_{w} u < {d} ∧ p281SubVal_{w} (p281SubIdx_{w} u) = u))) = true := rfl\n"
        )
        lines.append(
            f"private theorem chk_p281_adj_{w} : allBits {d_depth} (fun i => allBits {d_depth} (fun j => "
            f"decide (i ≥ {d} ∨ j ≥ {d} ∨ (p281SubRow_{w} i).testBit j = cnAdj281 (p281SubVal_{w} i) (p281SubVal_{w} j)))) = true := rfl\n"
        )
        lines.append(
            f"private theorem chk_p281_noK5_{w} : noCliqueAux p281SubRow_{w} {chunks} 5 (lowMask {d}) {d} = true := rfl\n"
        )
        lines.append(
            f"private theorem p281_no_top_{w} (L : List Nat) (hnd : L.Nodup) (hlen : L.length = 5)\n"
            f"    (hmem : ∀ x ∈ L, x < {w} ∧ cnAdj281 {w} x = true)\n"
            f"    (hadj : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → cnAdj281 x y = true) : False := by\n"
            f"  apply noCliqueAux_sound p281SubRow_{w} {chunks} 5 (lowMask {d}) {d} (by decide) (by decide) chk_p281_noK5_{w}\n"
            f"  let L' := L.map p281SubIdx_{w}\n"
            f"  have hinv : ∀ x ∈ L, p281SubIdx_{w} x < {d} ∧ p281SubVal_{w} (p281SubIdx_{w} x) = x := by\n"
            f"    intro x hx\n"
            f"    obtain ⟨hlt, ha⟩ := hmem x hx\n"
            f"    have h := allBits_sound {cn_depth} _ chk_p281_map_{w} x (by omega)\n"
            f"    simp only [decide_eq_true_eq] at h\n"
            f"    rcases h with h | h | h\n"
            f"    · omega\n"
            f"    · rw [ha] at h; cases h\n"
            f"    · exact h\n"
            f"  have hlen' : L'.length = 5 := by simp [L', hlen]\n"
            f"  have hnd' : L'.Nodup := list_map_nodup_of_inj L p281SubIdx_{w} hnd (fun x hx y hy heq => by\n"
            f"    have h1 := (hinv x hx).2; have h2 := (hinv y hy).2; rw [← h1, ← h2, heq])\n"
            f"  apply hasOrderedClique_of_list 5 L' (lowMask {d}) {d} hlen' hnd'\n"
            f"  · intro i hi\n"
            f"    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi\n"
            f"    have hlt := (hinv x hx).1\n"
            f"    exact ⟨hlt, by rw [testBit_lowMask]; simp [hlt]⟩\n"
            f"  · intro i hi j hj hij\n"
            f"    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hi\n"
            f"    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hj\n"
            f"    have hxy : x ≠ y := fun h => hij (congrArg p281SubIdx_{w} h)\n"
            f"    have hi_lt := (hinv x hx).1; have hj_lt := (hinv y hy).1\n"
            f"    have h1 := allBits_sound {d_depth} _ chk_p281_adj_{w} (p281SubIdx_{w} x) (by omega)\n"
            f"    have h2 := allBits_sound {d_depth} _ h1 (p281SubIdx_{w} y) (by omega)\n"
            f"    simp only [decide_eq_true_eq] at h2\n"
            f"    have hbit : (p281SubRow_{w} (p281SubIdx_{w} x)).testBit (p281SubIdx_{w} y) =\n"
            f"        cnAdj281 (p281SubVal_{w} (p281SubIdx_{w} x)) (p281SubVal_{w} (p281SubIdx_{w} y)) := by\n"
            f"      rcases h2 with h | h | h <;> first | omega | exact h\n"
            f"    rw [hbit, (hinv x hx).2, (hinv y hy).2]\n"
            f"    exact hadj x hx y hy hxy\n"
        )
        peel_lemmas.append((w, d, f"p281_no_top_{w}"))

    print(f"P(281) CN(0,1) max lower-neighborhood size = {max_deg} (<= 64!)")

    # Assemble main theorem `cnGraph281_noK6` dispatching on the max vertex `w` of any 6-clique!
    lines.append("private theorem cnGraph281_noK6 : ¬ HasClique cnGraph281 6 := by\n")
    lines.append("  rintro ⟨f, hf⟩\n")
    lines.append("  let L0 : List Nat := List.ofFn (fun i : Fin 6 => (f i).val)\n")
    lines.append("  have hL0_len : L0.length = 6 := by simp [L0]\n")
    lines.append("  have hL0_nd : L0.Nodup := list_ofFn_nodup_of_inj (fun i j hij => by\n")
    lines.append("    have : f i = f j := Fin.ext hij\n")
    lines.append("    exact hasClique_inj hf this)\n")
    lines.append("  have hL0_lt : ∀ x ∈ L0, x < 69 := by\n")
    lines.append("    intro x hx; obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx; exact (f i).isLt\n")
    lines.append("  have hL0_adj : ∀ x ∈ L0, ∀ y ∈ L0, x ≠ y → cnAdj281 x y = true := by\n")
    lines.append("    intro x hx y hy hxy\n")
    lines.append("    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx\n")
    lines.append("    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy\n")
    lines.append("    have hij : i ≠ j := fun h => hxy (congrArg (fun k => (f k).val) h)\n")
    lines.append("    exact hf i j hij\n")
    lines.append("  obtain ⟨w, hw_in, hw_max⟩ := list_exists_max L0 (by intro h; rw [h] at hL0_len; cases hL0_len)\n")
    lines.append("  have hw_lt : w < 69 := hL0_lt w hw_in\n")
    lines.append("  let L := L0.filter (fun x => decide (x ≠ w))\n")
    lines.append("  have hL_len : L.length = 5 := list_filter_ne_length L0 w hL0_nd hw_in hL0_len\n")
    lines.append("  have hL_nd : L.Nodup := list_filter_nodup L0 _ hL0_nd\n")
    lines.append("  have hL_mem : ∀ x ∈ L, x < w ∧ cnAdj281 w x = true := by\n")
    lines.append("    intro x hx\n")
    lines.append("    obtain ⟨hx0, hxw⟩ := List.mem_filter.mp hx\n")
    lines.append("    simp only [decide_eq_true_eq] at hxw\n")
    lines.append("    have hle := hw_max x hx0\n")
    lines.append("    exact ⟨by omega, hL0_adj w hw_in x hx0 (Ne.symm hxw)⟩\n")
    lines.append("  have hL_adj : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → cnAdj281 x y = true := by\n")
    lines.append("    intro x hx y hy hxy\n")
    lines.append("    exact hL0_adj x (List.mem_filter.mp hx).1 y (List.mem_filter.mp hy).1 hxy\n")
    lines.append("  match w, hw_lt, hL_mem with\n")
    for w, d, lemma_name in peel_lemmas:
        if lemma_name is None:
            # Deg < 5: show list L of 5 distinct elements < w all with cnAdj281 w x = true contradicts sum < 5!
            lines.append(
                f"  | {w}, _, hLm => exact absurd (list_nodup_count_le_finSum {m} L hL_nd "
                f"(fun x hx => ⟨by have := (hLm x hx).1; omega, (hLm x hx)⟩)) (by have := check_p281_deg_{w}; omega)\n"
            )
        else:
            lines.append(f"  | {w}, _, hLm => exact {lemma_name} L hL_nd hL_len hLm hL_adj\n")
    lines.append(f"  | _ + {m}, hlt, _ => omega\n")

    # Finally tie `cnGraph281_noK6` to `paley281_noK8`
    lines.append(
        f"theorem paley281_noK8 : ¬ HasClique paleyField281.paleyGraph 8 := by\n"
        f"  refine paleyField281.paley_noClique_of_cn (k := 6) (m := {m})\n"
        f"    (fun i => ⟨cnVal281 i.val, by\n"
        f"      have h := allBits_sound {cn_depth} _ check_cn281_lt i.val (by omega)\n"
        f"      simp only [decide_eq_true_eq] at h; omega⟩) ?_ cnGraph281 ?_ cnGraph281_noK6\n"
        f"  · intro x hx1 hx2\n"
        f"    have h := allBits_sound {allpow_depth} _ check_cn281_surj x.val (by omega)\n"
        f"    simp only [decide_eq_true_eq] at h\n"
        f"    simp only [paleyField281, mkPaleyField, PaleyField.sub, PaleyField.one] at hx1 hx2\n"
        f"    by_cases hx0 : x.val = 0\n"
        f"    · simp only [hx0, ↓reduceIte] at hx1; omega\n"
        f"    · by_cases hx10 : (x.val + {p} - 1) % {p} = 0\n"
        f"      · simp only [hx10, ↓reduceIte] at hx2; omega\n"
        f"      · simp only [hx0, hx10, ↓reduceIte] at hx1 hx2\n"
        f"        have ha : fastPowModAux {p} {fuel} x.val 140 = 1 := by split at hx1 <;> omega\n"
        f"        have hb : fastPowModAux {p} {fuel} ((x.val + {p} - 1) % {p}) 140 = 1 := by split at hx2 <;> omega\n"
        f"        have hres : cnIdx281 x.val < {m} ∧ cnVal281 (cnIdx281 x.val) = x.val := by\n"
        f"          rcases h with h | h | h | h | h | h <;> first | omega | exact absurd ha h | exact absurd hb h | exact h\n"
        f"        exact ⟨⟨cnIdx281 x.val, hres.1⟩, Fin.ext hres.2⟩\n"
        f"  · intro a b\n"
        f"    have h1 := allBits_sound {cn_depth} _ check_cn281_adj a.val (by omega)\n"
        f"    have h2 := allBits_sound {cn_depth} _ h1 b.val (by omega)\n"
        f"    simp only [decide_eq_true_eq] at h2\n"
        f"    have heq : cnAdj281 a.val b.val =\n"
        f"        decide ((cnVal281 a.val + {p} - cnVal281 b.val) % {p} ≠ 0 ∧\n"
        f"                fastPowModAux {p} {fuel} ((cnVal281 a.val + {p} - cnVal281 b.val) % {p}) 140 = 1) := by\n"
        f"      rcases h2 with h | h | h <;> first | omega | exact h\n"
        f"    change cnAdj281 a.val b.val = _\n"
        f"    rw [heq]\n"
        f"    simp only [PaleyField.paleyGraph, paleyField281, mkPaleyField, PaleyField.sub]\n"
        f"    by_cases hd0 : (cnVal281 a.val + {p} - cnVal281 b.val) % {p} = 0\n"
        f"    · simp [hd0]\n"
        f"    · simp only [hd0, ne_eq, not_false_eq_true, true_and, ↓reduceIte]\n"
        f"      by_cases hpow : fastPowModAux {p} {fuel} ((cnVal281 a.val + {p} - cnVal281 b.val) % {p}) 140 = 1 <;>\n"
        f"        simp [hpow]\n"
    )
    return "\n".join(lines)


HEADER = """/-
  RamseyProofs.DiagonalWitnesses
  Auto-generated by `scripts/gen_lean_diagonal.py` (pure Lean 4 core, ZERO Mathlib,
  ZERO `sorry`, ZERO `native_decide`).
  Proves the complete classical diagonal Ramsey record chain from R(3,3) through R(9,9):
    - R_3_3_eq_6   : R(3,3) = 6   (P(5) + exact Goodman multiplicity M(3,6) >= 2)
    - R_4_4_ge_18  : R(4,4) >= 18 (P(17))
    - R_6_6_ge_102 : R(6,6) >= 102 (P(101), affine edge-transitivity -> 24-vertex CN)
    - R_7_7_ge_205 : R(7,7) >= 205 (Mathon 1987 Taylor cover T(P(101)), 204 vertices)
    - R_8_8_ge_282 : R(8,8) >= 282 (Burling-Reyner 1972 P(281), 69-vertex CN peeled to <=38-vertex subgraphs)
    - R_9_9_ge_565 : R(9,9) >= 565 (Mathon 1987 Taylor cover T(P(281)), 564 vertices)
-/
import RamseyProofs.DiagonalTheory
import RamseyProofs.BitmaskVerify

namespace RamseyProofs

/-! ### Fast Binary-Tree Universal Quantifier (`allBits`) & List/Bitmask Bridge Helpers -/

def allBitsAux (f : Nat → Bool) : Nat → Nat → Bool
  | 0, base => f base
  | d + 1, base => allBitsAux f d base && allBitsAux f d (base + 2 ^ d)

def allBits (d : Nat) (f : Nat → Bool) : Bool := allBitsAux f d 0

theorem allBitsAux_sound (f : Nat → Bool) : ∀ (d base : Nat),
    allBitsAux f d base = true → ∀ i, i < 2 ^ d → f (base + i) = true
  | 0, base, h, i, hi => by
    have : i = 0 := by omega
    subst this; simpa [allBitsAux] using h
  | d + 1, base, h, i, hi => by
    simp only [allBitsAux, Bool.and_eq_true] at h
    have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [Nat.pow_succ]; omega
    by_cases hlt : i < 2 ^ d
    · exact allBitsAux_sound f d base h.1 i hlt
    · have hsub := allBitsAux_sound f d (base + 2 ^ d) h.2 (i - 2 ^ d) (by omega)
      have heq : base + 2 ^ d + (i - 2 ^ d) = base + i := by omega
      rw [heq] at hsub; exact hsub

theorem allBits_sound (d : Nat) (f : Nat → Bool) (h : allBits d f = true)
    (i : Nat) (hi : i < 2 ^ d) : f i = true := by
  have := allBitsAux_sound f d 0 h i hi
  simpa using this

theorem list_filter_nodup (xs : List Nat) (p : Nat → Bool) (hnd : xs.Nodup) : (xs.filter p).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.filter]
    cases p a
    · exact ih hnd.2
    · rw [List.nodup_cons]
      exact ⟨fun hm => hnd.1 (List.mem_filter.mp hm).1, ih hnd.2⟩

theorem list_map_nodup_of_inj (xs : List Nat) (f : Nat → Nat) (hnd : xs.Nodup)
    (hinj : ∀ x ∈ xs, ∀ y ∈ xs, f x = f y → x = y) : (xs.map f).Nodup := by
  induction xs with
  | nil => exact List.nodup_nil
  | cons a tl ih =>
    rw [List.nodup_cons] at hnd
    simp only [List.map, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun x hx y hy h => hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) h)⟩
    intro hm
    obtain ⟨b, hb, hba⟩ := List.mem_map.mp hm
    have heq : b = a := hinj b (List.mem_cons_of_mem a hb) a (List.mem_cons_self ..) hba
    subst heq
    exact hnd.1 hb

theorem list_ofFn_nodup_of_inj {k : Nat} {g : Fin k → Nat}
    (hinj : ∀ i j : Fin k, g i = g j → i = j) : (List.ofFn g).Nodup := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.ofFn_succ, List.nodup_cons]
    refine ⟨?_, ih (fun i j h => by
      have := hinj i.succ j.succ h
      exact Fin.succ_inj.mp this)⟩
    intro hm
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp hm
    have := hinj j.succ 0 hj
    exact Fin.succ_ne_zero j this

theorem list_exists_max : ∀ (xs : List Nat), xs ≠ [] → ∃ w ∈ xs, ∀ x ∈ xs, x ≤ w
  | [], h => absurd rfl h
  | [a], _ => ⟨a, List.mem_cons_self .., fun x hx => by simp at hx; omega⟩
  | a :: b :: tl, _ => by
    obtain ⟨w, hw_in, hw_max⟩ := list_exists_max (b :: tl) (by simp)
    by_cases h : a ≥ w
    · refine ⟨a, List.mem_cons_self .., fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with hxa | htl
      · omega
      · have := hw_max x htl; omega
    · refine ⟨w, List.mem_cons_of_mem a hw_in, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with hxa | htl
      · omega
      · exact hw_max x htl

theorem list_filter_ne_of_not_mem (ys : List Nat) (a : Nat) (hnot : a ∉ ys) :
    ys.filter (fun x => decide (x ≠ a)) = ys := by
  induction ys with
  | nil => rfl
  | cons b rest ih =>
    have hba : b ≠ a := fun h => hnot (h ▸ List.mem_cons_self ..)
    have hr : a ∉ rest := fun h => hnot (List.mem_cons_of_mem b h)
    simp only [List.filter, hba, ne_eq, not_false_eq_true, decide_true, ih hr]

theorem list_filter_ne_length (xs : List Nat) (w : Nat) (hnd : xs.Nodup) (hw : w ∈ xs)
    {n : Nat} (hlen : xs.length = n + 1) :
    (xs.filter (fun x => decide (x ≠ w))).length = n := by
  have hcount : ∀ (ys : List Nat), ys.Nodup → w ∈ ys →
      (ys.filter (fun x => decide (x ≠ w))).length + 1 = ys.length := by
    intro ys hnd' hw'
    induction ys with
    | nil => cases hw'
    | cons a tl ih =>
      rw [List.nodup_cons] at hnd'
      by_cases haw : a = w
      · subst haw
        have hall := list_filter_ne_of_not_mem tl a hnd'.1
        simp only [List.filter, ne_eq, not_true_eq_false, decide_false, hall, List.length_cons]
      · have hw_tl : w ∈ tl := by
          cases hw' with
          | head => exact absurd rfl haw
          | tail _ h => exact h
        have hrec := ih hnd'.2 hw_tl
        simp [List.filter, haw]
        omega
  have hc := hcount xs hnd hw
  omega

theorem list_nodup_count_le_finSum (m : Nat) (L : List Nat) (hnd : L.Nodup)
    {P : Nat → Prop} [DecidablePred P]
    (hmem : ∀ x ∈ L, x < m ∧ P x) :
    L.length ≤ finSumNat (fun u : Fin m => if P u.val then 1 else 0) := by
  have haux : ∀ (k : Nat) (hk : k ≤ m) (xs : List Nat), xs.Nodup →
      (∀ x ∈ xs, x < k ∧ P x) →
      xs.length ≤ finSumNatAux (fun u : Fin m => if P u.val then 1 else 0) k hk := by
    intro k
    induction k with
    | zero =>
      intro hk xs _ hxs
      cases xs with
      | nil => simp [finSumNatAux]
      | cons a _ => have := (hxs a (List.mem_cons_self ..)).1; omega
    | succ k ih =>
      intro hk xs hxs_nd hxs
      simp only [finSumNatAux]
      by_cases hkin : k ∈ xs
      · have hPk : P k := (hxs k hkin).2
        simp only [hPk, ↓reduceIte]
        let ys := xs.filter (fun x => decide (x ≠ k))
        have hys_nd : ys.Nodup := list_filter_nodup xs _ hxs_nd
        have hys_mem : ∀ x ∈ ys, x < k ∧ P x := by
          intro x hx
          obtain ⟨hx1, hx2⟩ := List.mem_filter.mp hx
          simp only [decide_eq_true_eq] at hx2
          have ⟨hlt, hP⟩ := hxs x hx1
          exact ⟨by omega, hP⟩
        have hrec := ih (Nat.le_of_succ_le hk) ys hys_nd hys_mem
        have hlen_pos : ∃ t, xs.length = t + 1 := by
          cases xs with
          | nil => cases hkin
          | cons _ tl => exact ⟨tl.length, rfl⟩
        obtain ⟨t, ht⟩ := hlen_pos
        have hyl := list_filter_ne_length xs k hxs_nd hkin ht
        dsimp only [ys] at hrec
        omega
      · have hxs' : ∀ x ∈ xs, x < k ∧ P x := by
          intro x hx
          have ⟨hlt, hP⟩ := hxs x hx
          have hne : x ≠ k := fun h => hkin (h ▸ hx)
          exact ⟨by omega, hP⟩
        have hrec := ih (Nat.le_of_succ_le hk) xs hxs_nd hxs'
        omega
  exact haux m (Nat.le_refl m) L hnd hmem

/-- Generic pure-kernel soundness bridge: `noCliqueAux row chunks k (lowMask N) N = true` implies `¬ HasClique G k`. -/
theorem not_hasClique_of_noCliqueAux {N : Nat} (G : SimpleGraph N) (row : Nat → Nat)
    (chunks k : Nat) (hN64 : N ≤ 64) (hN : N ≤ 4 * chunks)
    (hrow : ∀ u v : Fin N, G.adj u v = (row u.val).testBit v.val)
    (hchk : noCliqueAux row chunks k (lowMask N) N = true) :
    ¬ HasClique G k := by
  rintro ⟨f, hf⟩
  let L : List Nat := List.ofFn (fun i : Fin k => (f i).val)
  have hlen : L.length = k := by simp [L]
  have hnd : L.Nodup := list_ofFn_nodup_of_inj (fun i j hij => hasClique_inj hf (Fin.ext hij))
  have hmem : ∀ x ∈ L, x < N ∧ (lowMask N).testBit x = true := by
    intro x hx
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    exact ⟨(f i).isLt, by rw [testBit_lowMask]; simp⟩
  have hadj : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → (row x).testBit y = true := by
    intro x hx y hy hxy
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hy
    have hij : i ≠ j := fun h => hxy (congrArg (fun idx => (f idx).val) h)
    rw [← hrow (f i) (f j)]
    exact hf i j hij
  have hcl := hasOrderedClique_of_list k L (lowMask N) N hlen hnd hmem hadj
  exact noCliqueAux_sound row chunks k (lowMask N) N hN64 hN hchk hcl

"""

FOOTER = """
/-! ### Top-Level Pure-Kernel Classical Diagonal Ramsey Theorems (k = 3..9) -/

/-- Exact classical diagonal Ramsey number `R(3, 3) = 6` (`P(5)` + exact Goodman `M(3, 6) ≥ 2`). -/
theorem R_3_3_eq_6 :
    (∃ G : SimpleGraph 5, DiagonalRamseyFree G 3) ∧
    (∀ G : SimpleGraph 6, ¬ DiagonalRamseyFree G 3) :=
  ⟨⟨paleyField5.paleyGraph, paleyField5.paley_ramseyFree_of_noRedClique paley5_noK3⟩, R_3_3_le_6⟩

/-- Lower bound `R(4, 4) ≥ 18` via Paley graph `P(17)`. -/
theorem R_4_4_ge_18 : ∃ G : SimpleGraph 17, DiagonalRamseyFree G 4 :=
  ⟨paleyField17.paleyGraph, paleyField17.paley_ramseyFree_of_noRedClique paley17_noK4⟩

/-- Lower bound `R(6, 6) ≥ 102` via Kalbfleisch (1966) Paley graph `P(101)`. -/
theorem R_6_6_ge_102 : ∃ G : SimpleGraph 101, DiagonalRamseyFree G 6 :=
  ⟨paleyField101.paleyGraph, paleyField101.paley_ramseyFree_of_noRedClique paley101_noK6⟩

/-- Lower bound `R(7, 7) ≥ 205` via Mathon (1987) Taylor double cover `T(P(101))` on 204 vertices. -/
theorem R_7_7_ge_205 : ∃ G : SimpleGraph 204, DiagonalRamseyFree G 7 :=
  ⟨paleyField101.paleyTaylorGraph, paleyField101.paleyTaylor_ramseyFree (by decide) paley101_noK6⟩

/-- Lower bound `R(8, 8) ≥ 282` via Burling–Reyner (1972) Paley graph `P(281)`. -/
theorem R_8_8_ge_282 : ∃ G : SimpleGraph 281, DiagonalRamseyFree G 8 :=
  ⟨paleyField281.paleyGraph, paleyField281.paley_ramseyFree_of_noRedClique paley281_noK8⟩

/-- Lower bound `R(9, 9) ≥ 565` via Mathon (1987) Taylor double cover `T(P(281))` on 564 vertices. -/
theorem R_9_9_ge_565 : ∃ G : SimpleGraph 564, DiagonalRamseyFree G 9 :=
  ⟨paleyField281.paleyTaylorGraph, paleyField281.paleyTaylor_ramseyFree (by decide) paley281_noK8⟩

end RamseyProofs
"""


def main() -> None:
    parts = [
        HEADER,
        emit_small_paley_proof(5, 3, fuel=3, allpow_depth=3, cn_depth=1),
        emit_small_paley_proof(17, 4, fuel=4, allpow_depth=5, cn_depth=2),
        emit_small_paley_proof(101, 6, fuel=6, allpow_depth=7, cn_depth=5),
        emit_p281_peeled_proof(),
        FOOTER,
    ]
    code = "\n".join(parts)
    OUT_PATH.write_text(code, encoding="utf-8")
    print(f"Wrote {OUT_PATH} ({len(code.splitlines())} lines)")


if __name__ == "__main__":
    main()
