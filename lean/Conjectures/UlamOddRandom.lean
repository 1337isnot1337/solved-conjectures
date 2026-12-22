import Conjectures.UlamOddDefs
import Conjectures.UlamOddDensity

/-! A common piece of at least one edge, with the random permutation bound. -/

namespace Ulam.Odd
open Finset Filter
open scoped Classical
noncomputable section

variable {n m d : ℕ} {H : Fin 2 → System (Fin n)}

theorem random (h : Inputs d H m) (pn : 0 < n) (hm : 0 < m) :
    ∃ F, Piece H F ∧ 1 ≤ F.card ∧ (m:ℝ)^2 / (n:ℝ)^(arity d) ≤ F.card := by
  obtain ⟨p,G,sub,good,cnt⟩ := overlap (h 0).1 (h 1).1
  rw [(h 0).2,(h 1).2,Fintype.card_fin] at cnt
  have pos : 0 < G.card := Nat.pos_of_mul_pos_right (lt_of_lt_of_le (Nat.mul_pos hm hm) cnt)
  refine ⟨G,?_,pos,?_⟩
  · intro i
    fin_cases i
    · exact ⟨Equiv.refl _,fun e he => by simpa using sub he⟩
    exact ⟨p,good⟩
  rw [div_le_iff₀ (by positivity),sq]
  exact_mod_cast cnt.trans (Nat.mul_le_mul_left _ (Nat.choose_le_pow _ _))

end
end Ulam.Odd
