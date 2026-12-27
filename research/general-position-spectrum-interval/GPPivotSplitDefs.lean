import GPPivotOrderDefs

/-! # The vertices remaining after a prefix of pivots -/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} {U : Arcs V} {N T : Finset V} {p : V → ℕ} {m : ℕ} {x y : V}

noncomputable def remaining (N : Finset V) (p : V → ℕ) (m : ℕ) (T : Finset V) : Finset V := by
  classical
  exact T.filter fun x => ¬ Past N p m x

@[simp] theorem mem_remaining : x ∈ remaining N p m T ↔ x ∈ T ∧ ¬ Past N p m x := by
  classical
  exact mem_filter

theorem Agree.seen (a : Agree U N p m x y) : Seen U N p m x ↔ Seen U N p m y := by
  constructor
  · rintro ⟨u, hu, ux⟩
    exact ⟨u, hu, (a u hu).mp ux⟩
  · rintro ⟨u, hu, uy⟩
    exact ⟨u, hu, (a u hu).mpr uy⟩

end GPInterval.Rank.Pair.Top
