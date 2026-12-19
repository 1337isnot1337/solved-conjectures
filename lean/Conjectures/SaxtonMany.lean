import Conjectures.SaxtonInclusion
import Conjectures.SaxtonDerivative
import Conjectures.SaxtonSpan

namespace Saxton
open Finset
noncomputable section

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [Field K]
  {R S : Finset I} {B D : Finset J} {a : I → ℕ} {c : I → J → K}

variable [CharZero K]

theorem survives_wide {i : I} (hi : i ∈ R) (ha : 0 < a i)
    (hm : 2 * budget a R ≤ (hits c D {i}).card + 1)
    (hl : Survives c (lower a i) R D) : Survives c a R D := by
  by_contra hn
  have hb := lower_budget hi ha
  have hz : ZeroSum D (budget (lower a i) R) (c i) (weight c (lower a i) R) := by
    intro T ht hT
    have he : weight c a R T = 0 := by
      by_contra h
      exact hn ⟨T,ht,hT.trans hb,h⟩
    rw [weight,lower_target hi ha,add_comm] at he
    have hd := derivative_id hi c T (target (lower a i) R)
    rw [he,zero_mul] at hd
    exact hd.symm
  obtain ⟨B,hB,he,hw⟩ := hl
  apply hw
  apply hz.vanish (hits_sub c D {i}) (by omega) _ hB he
  intro j hj
  simpa using (in_hits.mp hj).2

/-- Every row in which the exponent is positive has at least 2D-1
available columns, where D is the sum of exponents. -/
theorem wide {a : I → ℕ} (hm : ∀ i ∈ R, 0 < a i → 2 * budget a R ≤ (hits c D {i}).card + 1) :
    Survives c a R D := by
  by_cases h : budget a R = 0
  · exact zero_budget _ _ h
  obtain ⟨i,hi,ha⟩ : ∃ i ∈ R, 0 < a i := by
    by_contra! hn
    apply h
    exact sum_eq_zero fun i hi => Nat.eq_zero_of_le_zero (hn i hi)
  have hb := lower_budget hi ha
  apply survives_wide hi ha (hm i hi ha)
  refine wide (a:=lower a i) ?_
  intro l hl hh
  have hp : 0 < a l := by
    unfold lower at hh
    split at hh <;> grind
  have := hm l hl hp
  omega
termination_by budget a R
decreasing_by omega
end
end Saxton
