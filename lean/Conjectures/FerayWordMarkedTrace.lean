import Conjectures.FerayWordStabilizerCoefficient

/-! Exact identities for the coefficient of a representation with a
marked vector, as needed for the Féray dimension and character bounds. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}


variable (V : FDRep ℂ (S n))

private def conjugateAverage (T : Module.End ℂ V) : Representation.IntertwiningMap V.ρ V.ρ where
  toLinearMap := ∑ t : S n, V.ρ t * T * V.ρ t⁻¹
  isIntertwining' g := by
    change (∑ t : S n, V.ρ t * T * V.ρ t⁻¹) * V.ρ g =
      V.ρ g * (∑ t : S n, V.ρ t * T * V.ρ t⁻¹)
    rw [Finset.sum_mul, Finset.mul_sum]
    symm
    apply Fintype.sum_equiv (Equiv.mulLeft g)
    intro t
    change V.ρ g * (V.ρ t * T * V.ρ t⁻¹) = V.ρ (g*t) * T * V.ρ (g*t)⁻¹ * V.ρ g
    rw [mul_inv_rev, map_mul, map_mul, mul_assoc _ (V.ρ t⁻¹ * V.ρ g⁻¹),
      mul_assoc (V.ρ t⁻¹), ← map_mul V.ρ g⁻¹ g, inv_mul_cancel, map_one, mul_one]
    simp only [mul_assoc]

private theorem conjugateAverage_trace (T : Module.End ℂ V) :
    LinearMap.trace ℂ V (∑ t : S n, V.ρ t * T * V.ρ t⁻¹) =
      (Fintype.card (S n) : ℂ) * LinearMap.trace ℂ V T := by
  have he (t : S n) : LinearMap.trace ℂ V (V.ρ t * T * V.ρ t⁻¹) =
      LinearMap.trace ℂ V T := by
    rw [LinearMap.trace_mul_comm, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  simp [map_sum, he]

theorem marked_schur [Representation.IsIrreducible V.ρ] (T : Module.End ℂ V) :
    (∑ t : S n, V.ρ t * T * V.ρ t⁻¹) =
      ((Fintype.card (S n) : ℂ) * LinearMap.trace ℂ V T / Module.finrank ℂ V) •
        (1 : Module.End ℂ V) := by
  obtain ⟨a, ha⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := V.ρ)).surjective (conjugateAverage V T)
  have h : (∑ t : S n, V.ρ t * T * V.ρ t⁻¹) = a • (1 : Module.End ℂ V) :=
    (congrArg Representation.IntertwiningMap.toLinearMap ha).symm
  have ht := conjugateAverage_trace V T
  rw [h, map_smul, LinearMap.trace_one, smul_eq_mul] at ht
  let _ : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (S n))
    (Representation.asModule V.ρ)
  have hd : (Module.finrank ℂ V : ℂ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  rw [h, ← ht, mul_div_cancel_right₀ _ hd]


/-- The sign factors cancel around the operator. This handles either
choice of orientation without a second irreducibility argument. -/
theorem marked_twist_schur [Representation.IsIrreducible V.ρ] (b : Bool)
    (T : Module.End ℂ V) :
    (∑ t : S n, twistAction b V t * T * twistAction b V t⁻¹) =
      ((Fintype.card (S n) : ℂ) * LinearMap.trace ℂ V T / Module.finrank ℂ V) •
        (1 : Module.End ℂ V) := by
  rw [← marked_schur V T]
  apply Finset.sum_congr rfl
  intro t _
  change ((signFactor b t : ℂ) • V.ρ t) * T * ((signFactor b t⁻¹ : ℂ) • V.ρ t⁻¹) = _
  rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, ← Complex.ofReal_mul,
    ← signFactor_mul, mul_inv_cancel, signFactor_one, Complex.ofReal_one, one_smul]

theorem marked_coefficient_pairing [Representation.IsIrreducible V.ρ] (b : Bool)
    (v : V) (f : Module.Dual ℂ V) (hf : f v = 1) :
    (∑ g : S n, f (twistAction b V g v) * f (twistAction b V g⁻¹ v)) =
      (Fintype.card (S n) : ℂ) / Module.finrank ℂ V := by
  have h := congrArg (fun T : Module.End ℂ V => f (T v)) (marked_twist_schur V b (f.smulRight v))
  simp only [LinearMap.sum_apply, Module.End.mul_apply, LinearMap.smulRight_apply,
    map_smul, map_sum, smul_eq_mul, LinearMap.trace_smulRight, hf, mul_one,
    LinearMap.smul_apply, Module.End.one_apply] at h
  simpa only [mul_comm] using h

theorem marked_coefficient_trace [Representation.IsIrreducible V.ρ] (b : Bool)
    (v : V) (f : Module.Dual ℂ V) (hf : f v = 1) (g : S n) :
    (∑ t : S n, f (twistAction b V (t*g*t⁻¹) v)) =
      (Fintype.card (S n) : ℂ) * (twistRep b V).character g / Module.finrank ℂ V := by
  have h := congrArg (fun T : Module.End ℂ V => f (T v)) (marked_twist_schur V b (twistAction b V g))
  simp only [LinearMap.sum_apply, Module.End.mul_apply, map_sum, LinearMap.smul_apply,
    map_smul, smul_eq_mul, Module.End.one_apply, hf, mul_one] at h
  simp only [map_mul, Module.End.mul_apply]
  exact h


end
end FerayConjugatePowerWord.Mixture
