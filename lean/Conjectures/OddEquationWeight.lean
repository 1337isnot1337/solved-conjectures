import Conjectures.OddEquationDesign

/-! Only complete blocks contribute when no shorter block is active. -/
namespace OddEquation
open Finset
noncomputable section

namespace Design
variable {B : Type} [Fintype B] {E : B → Law} (P : Design E)
  {b : B} {s : Choice E (E b)} {θ : B → ℝ}

def weight (θ : B → ℝ) (b : B) (s : Choice E (E b)) : ℝ :=
  scaleProd θ s * P.term b s

theorem support_or_zero (hs : (marks s).Nonempty) (he : Even (marks s).card)
    (hθ : ∀ c, (E c).d < (E b).d → θ c = 0) (hn : P.weight θ b s ≠ 0) :
    ∃ c, Nonempty (Match (e:=E b) s c) := by
  classical
  have hw := left_ne_zero_of_mul hn
  have hu := right_ne_zero_of_mul hn
  have hz : score (E b).a s P.z = 0 := by
    by_contra! h; exact hu (P.missed hs h)
  by_cases h : ∀ v, grouped (E b).a s v = 0
  · exact (hu (P.constant_knot hs he hz h)).elim
  push Not at h
  obtain ⟨⟨c,i⟩,hi⟩ := h
  obtain ⟨t,ht,h⟩ := proportional P.reg hz c i hi
  have hc : ∀ j : (E c).Label, ∃ k, s k = .inr ⟨c,j⟩ := by
    intro j
    apply occurs (a:=(E b).a)
    rw [h]
    exact mul_ne_zero ht ((E c).normal_ne j)
  obtain ⟨k,hk⟩ := hc i
  have hle := scale_short θ hθ hw hk
  obtain ⟨p⟩ := selection_of_occurs he hle hc
  exact ⟨c,p.matching P.reg.1 hz ht h⟩

theorem weight_nonpos (hs : (marks s).Nonempty) (he : Even (marks s).card)
    (hθ : ∀ c, (E c).d < (E b).d → θ c = 0) : P.weight θ b s ≤ 0 := by
  rcases eq_or_ne (P.weight θ b s) 0 with h|h
  · exact h.le
  obtain ⟨_,⟨p⟩⟩ := P.support_or_zero hs he hθ h
  rw [weight,scale_matched θ p]
  exact mul_nonpos_of_nonneg_of_nonpos ((E b).even.pow_nonneg _) (P.matched_term p).le

omit [Fintype B] in
theorem weight_neg (hθ : 0 < θ b) :
    ∃ s : Choice E (E b), (marks s).Nonempty ∧ Even (marks s).card ∧ P.weight θ b s < 0 := by
  obtain ⟨s,⟨p⟩⟩ := canonical E b
  refine ⟨s,?_,?_,?_⟩
  · rw [p.toSelection.marks_eq]; exact (E b).off_nonempty _
  · rw [p.toSelection.marks_eq,Law.erase_card];exact (E b).even
  · rw [weight,scale_matched θ p]
    exact mul_neg_of_pos_of_neg (pow_pos hθ _) (P.matched_term p)

end Design
end
end OddEquation
