import Conjectures.FerayWordPairMultiplicity

/-! The finite sums in the high-degree bound for Féray's word use
absolute squares. Derive reality by applying a class average to the
character itself and pairing with its complex conjugate. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}


open scoped ComplexConjugate

private theorem class_left_trace (i : IrredChar (S n)) (g h : S n) :
    (Fintype.card (ClassMembers (ConjClasses.mk g)) : ℂ)⁻¹ *
      (∑ a : ClassMembers (ConjClasses.mk g), i.val (a.val * h)) =
      i.val g / (Module.finrank ℂ i.rep : ℂ) * i.val h := by
  have ht := congrArg (fun f : Module.End ℂ i.rep =>
    LinearMap.trace ℂ i.rep (f * i.rep.ρ h)) (uniformClass_fourier_scalar i.rep.ρ g)
  rw [← i.character]
  simp only [Algebra.smul_mul_assoc, one_mul, Finset.sum_mul, map_smul,
    map_sum, smul_eq_mul, Representation.character] at ht
  simpa only [FDRep.character, map_mul] using ht

private theorem character_correlation (i : IrredChar (S n)) (a : S n) :
    conj (∑ h, i.val (a*h) * conj (i.val h)) = ∑ h, i.val (a*h) * conj (i.val h) := by
  have hi (g : S n) : i.val g⁻¹ = i.val g := by
    rw [← i.character]
    exact same_inverse i.rep.character (fun t x => i.rep.char_conj x t) g
  rw [map_sum]
  apply Fintype.sum_equiv ((Equiv.mulLeft a).trans (Equiv.inv _))
  intro h
  change conj (i.val (a*h) * conj (i.val h)) = i.val (a*(a*h)⁻¹) * conj (i.val (a*h)⁻¹)
  rw [map_mul, starRingEnd_self_apply, hi, mul_inv_rev, mul_comm]
  have hc (t g : S n) : i.val (t * g * t⁻¹) = i.val g := by
    rw [← i.character, FDRep.char_conj]
  rw [← mul_assoc, hc, hi]


/-- Reality for these character values follows from the class scalar
and the nonzero inner product of the character with itself. -/
theorem irredChar_real (i : IrredChar (S n)) (g : S n) : conj (i.val g) = i.val g := by
  let d := Module.finrank ℂ i.rep
  let _ : Nontrivial i.rep := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (S n))
    (Representation.asModule i.rep.ρ)
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℂ) (M := i.rep)).ne'
  have hone : i.val 1 ≠ 0 := by rw [← i.character, FDRep.char_one]; exact hd
  let N := ∑ h, ‖i.val h‖ ^ 2
  have hn : 0 < N := Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨1, Finset.mem_univ _, sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hone)⟩
  let A := ClassMembers (ConjClasses.mk g)
  let c := (Fintype.card A : ℂ)⁻¹
  have he : c * (∑ a : A, ∑ h, i.val (a.val*h) * conj (i.val h)) =
      i.val g / (d : ℂ) * (N : ℂ) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    unfold N
    rw [Complex.ofReal_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    rw [← Finset.sum_mul, ← mul_assoc, class_left_trace, mul_assoc,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hc := congrArg (starRingEnd ℂ) he
  rw [map_mul, map_sum, map_mul, map_div₀, map_natCast, Complex.conj_ofReal] at hc
  simp only [c, map_inv₀, map_natCast, character_correlation] at hc
  exact (div_left_inj' hd).mp (mul_right_cancel₀
    (by exact_mod_cast hn.ne' : (N : ℂ) ≠ 0) (hc.symm.trans he))


end
end FerayConjugatePowerWord.Mixture
