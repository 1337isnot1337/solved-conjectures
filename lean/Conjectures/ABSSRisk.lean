import Conjectures.ABSSRound

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] {P : V → V → ℝ} {E F : Cell V → Prop}

theorem risk_pair (P : V → V → ℝ) (E F : Cell V → Prop) :
    risk P (fun a => E a ∨ F a) + risk P (fun a => E a ∧ F a) = risk P E + risk P F := by
  simp only [risk,← sum_add_distrib]
  refine sum_congr rfl fun z _ => sum_congr rfl fun i _ => ?_
  by_cases h : E (z,i) <;> by_cases k : F (z,i) <;> simp [h,k]

theorem risk_empty (P : V → V → ℝ) {E : Cell V → Prop} (h : ∀ a, ¬ E a) :
    risk P E = 0 := by simp [risk,h]

theorem risk_mono (hp : ∀ x i, 0 ≤ P x i) (h : ∀ a, E a → F a) :
    risk P E ≤ risk P F := by
  refine sum_le_sum fun z _ => sum_le_sum fun i _ => ?_
  by_cases e : E (z,i)
  · simp [e,h _ e]
  by_cases f : F (z,i) <;> simp [e,f,hp]

namespace Matrix

variable [DecidableEq V] {G : Board V} {S : State G} {m : ℝ}
    (M : Matrix S m P)
include M

theorem risk_union (E F : Cell V → Prop) :
    risk P (fun a => E a ∨ F a) ≤ risk P E + risk P F := by
  rw [← risk_pair]
  exact le_add_of_nonneg_right (M.risk_nonneg _)

theorem risk_overlap (E F D : Cell V → Prop) :
    risk P (fun a => (E a ∨ F a) ∧ D a) ≤
      risk P (fun a => E a ∧ D a) + risk P (fun a => F a ∧ D a) := by
  refine le_trans (risk_mono M.pos ?_) (M.risk_union _ _)
  exact fun a h => or_and_right.mp h

end Matrix

end
end ABSS
