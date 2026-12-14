import Conjectures.FerayWordSupportUpper

/-! Turn the conjugate average of the normalized character into a sum
over subsets. Each subset is weighted by its number of exits. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}

theorem overlap_conjugate (A : Finset (Fin n)) (g t : S n) :
    overlapWeight A (t*g*t⁻¹) = overlapWeight (A.image (⇑t⁻¹)) g := by
  have he (x : Fin n) : x ∈ A.image (⇑t⁻¹) ↔ t x ∈ A := by
    simp only [Finset.mem_image, Perm.inv_eq_iff_eq]
    simp
  have hi : (leavingMarks (A.image (⇑t⁻¹)) g).image t = leavingMarks A (t*g*t⁻¹) := by
    apply Finset.ext
    intro x
    rw [Finset.mem_image]
    unfold leavingMarks
    rw [Finset.mem_filter]
    simp only [Finset.mem_filter, Perm.mul_apply, he]
    constructor
    · rintro ⟨y,⟨h₁,h₂⟩,rfl⟩
      simpa using And.intro h₁ h₂
    · rintro ⟨h₁,h₂⟩
      refine ⟨t⁻¹ x, ⟨?_, h₂⟩, ?_⟩ <;> simp [h₁]
  rw [overlapWeight, overlapWeight, ← hi, Finset.card_image_of_injective _ t.injective,
    Finset.card_image_of_injective _ t⁻¹.injective]

theorem support_trace_bound (i : IrredChar (S n)) (g : S n) :
    (n.choose (supportSize i) : ℝ) * ‖i.val g‖ ≤ (Module.finrank ℂ i.rep : ℝ) *
      ∑ B ∈ Finset.univ.powersetCard (supportSize i), overlapWeight B g := by
  obtain ⟨A,hA,_,h⟩ := support_bounds i
  rw [← hA]
  have he : (∑ t : S n, overlapWeight A (t*g*t⁻¹)) =
      ∑ t : S n, overlapWeight (A.image t) g :=
    Fintype.sum_equiv (Equiv.inv _) _ _ (fun t => overlap_conjugate A g t)
  have ht := mul_le_mul_of_nonneg_left (h g) (Nat.cast_nonneg (α := ℝ) (n.choose A.card))
  have ha := marked_image_average A (fun B => overlapWeight B g)
  let _ : Nontrivial i.rep := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (S n))
    (Representation.asModule i.rep.ρ)
  have hd : 0 < (Module.finrank ℂ i.rep : ℝ) := by exact_mod_cast Module.finrank_pos
  rw [he, ha, ← mul_div_assoc, div_le_iff₀ hd, mul_left_comm, mul_assoc,
    mul_comm _ (Module.finrank ℂ i.rep : ℝ)] at ht
  exact le_of_mul_le_mul_left ht (by positivity : (0:ℝ) < Fintype.card (S n))


end
end FerayConjugatePowerWord.Mixture
