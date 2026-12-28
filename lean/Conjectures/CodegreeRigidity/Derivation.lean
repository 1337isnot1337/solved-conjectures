import Mathlib.Algebra.MvPolynomial.Derivation
import Mathlib.Basic.Real.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Derivation.Basic
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Etale.Kaehler

/-!
# Derivations of the real numbers

Algebraically independent real numbers can be given arbitrary derivatives by a derivation of `ℝ`.
-/

open MvPolynomial

namespace CodegreeRigidity

open scoped IntermediateField.algebraAdjoinAdjoin in
theorem exists_derivation_basis {s : Set ℝ} (hs : IsTranscendenceBasis ℚ ((↑) : s → ℝ))
    (w : s → ℝ) : ∃ D : Derivation ℚ ℝ ℝ, ∀ i : s, D i = w i := by
  set A := Algebra.adjoin ℚ (Set.range ((↑) : s → ℝ)) with hA
  have het : Algebra.FormallyEtale A ℝ := by
    have := hs.isAlgebraic_field
    have h1 : Algebra.FormallyEtale A
        (IntermediateField.adjoin ℚ (Set.range ((↑) : s → ℝ))) :=
      .of_isLocalization (nonZeroDivisors _)
    have h2 : Algebra.FormallyEtale (IntermediateField.adjoin ℚ (Set.range ((↑) : s → ℝ))) ℝ :=
      Algebra.FormallyEtale.of_isSeparable _ ℝ
    exact .comp _ (IntermediateField.adjoin ℚ (Set.range ((↑) : s → ℝ))) _
  let e := hs.1.aevalEquiv
  let _ : Module (MvPolynomial s ℚ) ℝ := Module.compHom ℝ (aeval ((↑) : s → ℝ)).toRingHom
  have hsm : ∀ (f : MvPolynomial s ℚ) (x : ℝ), f • x = aeval ((↑) : s → ℝ) f * x := fun _ _ => rfl
  have : IsScalarTower ℚ (MvPolynomial s ℚ) ℝ := ⟨fun a b c => by
    rw [hsm, hsm, map_smul, smul_mul_assoc]⟩
  let D0 : Derivation ℚ (MvPolynomial s ℚ) ℝ := mkDerivation ℚ w
  let D1 : Derivation ℚ A ℝ := Derivation.mk' (D0.toLinearMap ∘ₗ e.symm.toLinearMap) (by
    intro a b
    change D0 (e.symm (a * b)) = a • D0 (e.symm b) + b • D0 (e.symm a)
    rw [map_mul, D0.leibniz, hsm, hsm]
    have h : ∀ a : A, aeval ((↑) : s → ℝ) (e.symm a) = (a : ℝ) := hs.1.aeval_repr
    rw [h, h]
    rfl)
  let E := KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale ℚ A ℝ
  let L := (D1.liftKaehlerDifferential).liftBaseChange ℝ
  let D : Derivation ℚ ℝ ℝ := (L ∘ₗ E.symm.toLinearMap).compDer (KaehlerDifferential.D ℚ ℝ)
  refine ⟨D, fun i => ?_⟩
  have h1 : (i : ℝ) = algebraMap A ℝ (e (X i)) := by
    rw [hs.1.algebraMap_aevalEquiv, aeval_X]
  change L (E.symm (KaehlerDifferential.D ℚ ℝ (i : ℝ))) = w i
  rw [h1, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]
  simp only [L, LinearMap.liftBaseChange_tmul, one_smul, Derivation.liftKaehlerDifferential_comp_D]
  change D0 (e.symm (e (X i))) = w i
  rw [AlgEquiv.symm_apply_apply]
  exact mkDerivation_X ℚ w i

/-- Algebraically independent real numbers have a derivation with prescribed values. -/
theorem exists_derivation {ι : Type*} {t : ι → ℝ} (ht : AlgebraicIndependent ℚ t) (w : ι → ℝ) :
    ∃ D : Derivation ℚ ℝ ℝ, ∀ i, D (t i) = w i := by
  obtain ⟨s, hs, hb⟩ := exists_isTranscendenceBasis_superset
    (R := ℚ) (A := ℝ) (s := Set.range t) ht.coe_range
  have hinj : Function.Injective t := ht.injective
  obtain ⟨D, hD⟩ := exists_derivation_basis hb
    (fun x => Function.extend t w 0 x)
  exact ⟨D, fun i => by
    rw [hD ⟨t i, hs ⟨i, rfl⟩⟩]; exact hinj.extend_apply w 0 i⟩

end CodegreeRigidity
