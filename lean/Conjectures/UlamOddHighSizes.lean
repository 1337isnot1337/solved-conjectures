import Conjectures.UlamOddHighGap

/-! Identify every possible proper size from the closure rule and the minimum number of generators. -/

namespace Ulam.Odd.High
open Finset Filter
open scoped Classical
noncomputable section

variable {P : Type} [Fintype P] [DecidableEq P] {d : ℕ} {X : Finset ℕ}
  {cl : Finset P → Finset P}

theorem Rules.sizes_eq (h : Rules d X cl) (hd : 2 ≤ d) (size : Fintype.card P = 2*d+1) :
    X = range d := by
  obtain ⟨S,b⟩ := h.basis
  refine (eq_of_subset_of_card_le ?_ (by rw [card_range]; exact h.small)).symm
  exact fun _ hi => b.available hd size (mem_range.mp hi)

end
end Ulam.Odd.High
