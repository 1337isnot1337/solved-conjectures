import Conjectures.FerayWordPairStabilizers

/-! Identify the constant, standard and sign-twisted character
functions in Féray's low-mode subtraction. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}


def signFactor (b : Bool) (g : S n) : ℝ := if b then signReal g else 1

theorem signFactor_mul (b : Bool) (g h : S n) :
    signFactor b (g*h) = signFactor b g * signFactor b h := by
  cases b <;> simp [signFactor, signReal]

theorem signFactor_one (b : Bool) : signFactor b (1 : S n) = 1 := by
  simp [signFactor, signReal]

theorem signFactor_sq (b : Bool) (g : S n) : signFactor b g ^ 2 = 1 := by
  rw [← sq_abs]
  cases b <;> simp [signFactor, abs_signReal]

theorem signFactor_conj (b : Bool) (t g : S n) :
    signFactor b (t * g * t⁻¹) = signFactor b g := by
  rw [signFactor_mul, signFactor_mul, mul_comm (signFactor b t), mul_assoc,
    ← signFactor_mul, mul_inv_cancel, signFactor_one, mul_one]

def twistAction (b : Bool) (V : FDRep ℂ (S n)) : Representation ℂ (S n) V where
  toFun g := (signFactor b g : ℂ) • V.ρ g
  map_one' := by rw [signFactor_one, Complex.ofReal_one, one_smul, map_one]
  map_mul' g h := by
    rw [signFactor_mul, Complex.ofReal_mul, map_mul, mul_smul, smul_mul_assoc, mul_smul_comm]

def twistRep (b : Bool) (V : FDRep ℂ (S n)) : FDRep ℂ (S n) :=
  FDRep.of (twistAction b V)

theorem twist_char (b : Bool) (V : FDRep ℂ (S n)) (g : S n) :
    (twistRep b V).character g = (signFactor b g : ℂ) * V.character g := by
  change LinearMap.trace ℂ V ((signFactor b g : ℂ) • V.ρ g) = _
  rw [map_smul, smul_eq_mul]
  rfl


/-- The same integral-pairing test handles the two orientations at once. -/
theorem repr_twisted_unit (b : Bool) (F : S n → ℝ)
    (hc : ∀ t π, F (t * π * t⁻¹) = F π)
    (hnorm : (∑ π, F π ^ 2) = (n.factorial : ℝ)) (hdegree : 0 < F 1)
    (hint : ∀ V : FDRep ℂ (S n), ∃ k : ℤ, (∑ π, (F π : ℂ) * V.character π) =
      (Fintype.card (S n) : ℂ) * k) :
    ∃ i : IrredChar (S n), ∀ π, ((signFactor b π * F π : ℝ) : ℂ) = i.val π := by
  let f := fun π => signFactor b π * F π
  have hf (t π : S n) : f (t * π * t⁻¹) = f π := by simp only [f, hc, signFactor_conj]
  apply repr_of_unit_moments f hf (same_inverse f hf)
  · simpa only [f, mul_pow, signFactor_sq, one_mul] using hnorm
  · simpa only [f, signFactor_one, one_mul] using hdegree
  · intro V
    obtain ⟨k, hk⟩ := hint (twistRep b V)
    refine ⟨k, ?_⟩
    rw [← hk]
    apply Finset.sum_congr rfl
    intro g _
    rw [twist_char]
    unfold f
    push_cast
    ring

theorem repr_signFactor (n : ℕ) (b : Bool) :
    ∃ i : IrredChar (S n), ∀ π : S n, (signFactor b π : ℂ) = i.val π := by
  simpa only [mul_one] using repr_twisted_unit b (fun _ : S n => 1)
    (fun _ _ => rfl) (by simp [Fintype.card_perm]) one_pos
    (fun V => by simpa using integral_trace V)

theorem repr_signed_fixedExcess (hn : 2 ≤ n) (b : Bool) :
    ∃ i : IrredChar (S n), ∀ π : S n, ((signFactor b π * fixedExcess π : ℝ) : ℂ) =
      i.val π := by
  have hp : 0 < fixedExcess (1 : S n) := by
    rw [fixedExcess_one]
    have he : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  exact repr_twisted_unit b fixedExcess fixedExcess_conj (sum_fixedExcess_sq hn) hp
    (fixedExcess_integral (by omega))


end
end FerayConjugatePowerWord.Mixture
