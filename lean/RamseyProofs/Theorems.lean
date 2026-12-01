/-
  RamseyProofs.Theorems
  Top-level summary theorems combining pure-Lean upper bounds (`Goodman`, `SRGSpectral`)
  and pure-kernel verified witness lower bounds (`BookWitnesses`, `ClassicalWitnesses`).
-/
import RamseyProofs.SRGSpectral
import RamseyProofs.BookWitnesses
import RamseyProofs.ClassicalWitnesses

namespace RamseyProofs

/-- **NEW EXACT BOOK RAMSEY NUMBER #1**: `R(B_20, B_22) = 85` (`n = 22`, non-Hadamard order `m = 42`). -/
theorem R_B20_B22_eq_85 :
    (∃ G : SimpleGraph 84, BookRamseyFree G 20 22) ∧
    (∀ G : SimpleGraph 85, ¬ BookRamseyFree G 20 22) :=
  ⟨R_B20_B22_ge_85, R_B20_B22_le_85⟩

/-- **NEW EXACT BOOK RAMSEY NUMBER #2**: `R(B_21, B_23) = 89` (`n = 23`, `m = 44`). -/
theorem R_B21_B23_eq_89 :
    (∃ G : SimpleGraph 88, BookRamseyFree G 21 23) ∧
    (∀ G : SimpleGraph 89, ¬ BookRamseyFree G 21 23) :=
  ⟨R_B21_B23_ge_89, R_B21_B23_le_89⟩

/-- **NEW EXACT BOOK RAMSEY NUMBER #3**: `R(B_22, B_24) = 93` (`n = 24`, non-Hadamard order `m = 46`). -/
theorem R_B22_B24_eq_93 :
    (∃ G : SimpleGraph 92, BookRamseyFree G 22 24) ∧
    (∀ G : SimpleGraph 93, ¬ BookRamseyFree G 22 24) :=
  ⟨R_B22_B24_ge_93, R_B22_B24_le_93⟩

/-- **RE-VERIFIED EXACT DIAGONAL BOOK RAMSEY NUMBER**: `R(B_11, B_11) = 46` (Mathon `srg(45, 22, 10, 11)` + Goodman). -/
theorem R_B11_B11_eq_46 :
    (∃ G : SimpleGraph 45, BookRamseyFree G 11 11) ∧
    (∀ G : SimpleGraph 46, ¬ BookRamseyFree G 11 11) :=
  ⟨R_B11_B11_ge_46, R_B11_B11_le_46⟩

end RamseyProofs
