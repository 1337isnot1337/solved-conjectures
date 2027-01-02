import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.LinearCombination

/-!
# Derivations and roots in rings of formal power series
-/

open Polynomial

namespace Erdos104UnitCircles

open PowerSeries in
/-- A derivation of the coefficient field, applied to every coefficient. -/
noncomputable def coefD {𝕜 k : Type*} [Field 𝕜] [Field k] [Algebra 𝕜 k] (δ : Derivation 𝕜 k k) :
    Derivation 𝕜 k⟦X⟧ k⟦X⟧ :=
  Derivation.mk'
    { toFun := fun f => PowerSeries.mk fun n => δ (PowerSeries.coeff n f)
      map_add' := by intro f g; ext n; simp
      map_smul' := by intro c f; ext n; simp }
    (by
      intro f g
      ext n
      simp only [LinearMap.coe_mk, AddHom.coe_mk, PowerSeries.coeff_mk, PowerSeries.coeff_mul,
        map_sum, Derivation.leibniz, smul_eq_mul, map_add, Finset.sum_add_distrib]
      congr 1
      rw [← Finset.Nat.sum_antidiagonal_swap]
      rfl)

section

variable {𝕜 k : Type*} [Field 𝕜] [Field k] [Algebra 𝕜 k] (δ : Derivation 𝕜 k k)

open PowerSeries in
lemma coeff_coefD (f : k⟦X⟧) (n : ℕ) :
    PowerSeries.coeff n (coefD δ f) = δ (PowerSeries.coeff n f) := by
  change PowerSeries.coeff n (PowerSeries.mk fun n => δ (PowerSeries.coeff n f)) = _
  simp

open PowerSeries in
lemma constantCoeff_coefD (f : k⟦X⟧) :
    PowerSeries.constantCoeff (coefD δ f) = δ (PowerSeries.constantCoeff f) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_coefD]; simp

lemma coefD_C (a : k) : coefD δ (PowerSeries.C a) = PowerSeries.C (δ a) := by
  ext n
  rw [coeff_coefD, PowerSeries.coeff_C, PowerSeries.coeff_C]
  split_ifs <;> simp

lemma coefD_X : coefD δ (PowerSeries.X) = 0 := by
  ext n
  rw [coeff_coefD, PowerSeries.coeff_X]
  split_ifs <;> simp

open PowerSeries in
/-- Differentiation in the variable, over the ground field. -/
noncomputable def derX (𝕜 : Type*) {k : Type*} [Field 𝕜] [Field k] [Algebra 𝕜 k] :
    Derivation 𝕜 k⟦X⟧ k⟦X⟧ := (PowerSeries.derivative (R := k)).restrictScalars 𝕜

lemma derX_X : derX 𝕜 (PowerSeries.X : PowerSeries k) = 1 := by
  change PowerSeries.derivative (PowerSeries.X : PowerSeries k) = 1
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_X, PowerSeries.coeff_one]
  split_ifs <;> simp_all

lemma derX_C (a : k) : derX 𝕜 (PowerSeries.C a) = 0 :=
  PowerSeries.derivative_C

end

open PowerSeries in
/-- A simple root of the reduction lifts to a root in the ring of power series. -/
lemma exists_root_lift {k : Type*} [Field k] (Q : k⟦X⟧[X]) (hQ : IsUnit Q.leadingCoeff) (r : k)
    (h0 : (Q.map PowerSeries.constantCoeff).eval r = 0)
    (h1 : (derivative (Q.map PowerSeries.constantCoeff)).eval r ≠ 0) :
    ∃ ρ : k⟦X⟧, Q.eval ρ = 0 ∧ PowerSeries.constantCoeff ρ = r := by
  obtain ⟨u, hu⟩ := hQ
  let M : k⟦X⟧[X] := Polynomial.C (↑u⁻¹ : k⟦X⟧) * Q
  have hM : M.Monic := by
    have hu0 : (↑u⁻¹ : k⟦X⟧) ≠ 0 := u⁻¹.ne_zero
    rw [Monic, leadingCoeff_mul, leadingCoeff_C, ← hu, Units.inv_mul]
  have hker : ∀ g : k⟦X⟧, g ∈ Ideal.span {(PowerSeries.X : k⟦X⟧)} ↔ PowerSeries.constantCoeff g = 0 := by
    intro g; rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
  have hev : ∀ (P : k⟦X⟧[X]) (g : k⟦X⟧), PowerSeries.constantCoeff (P.eval g)
      = (P.map PowerSeries.constantCoeff).eval (PowerSeries.constantCoeff g) := by
    intro P g; rw [eval_map, eval₂_hom]
  have hc : PowerSeries.constantCoeff (↑u⁻¹ : k⟦X⟧) ≠ 0 := by
    have := (u⁻¹.isUnit).map (PowerSeries.constantCoeff (R := k))
    exact this.ne_zero
  have e0 : M.eval (PowerSeries.C r) ∈ Ideal.span {(PowerSeries.X : k⟦X⟧)} := by
    rw [hker, hev]
    simp only [M, Polynomial.map_mul, Polynomial.map_C, eval_mul, PowerSeries.constantCoeff_C]
    rw [h0, mul_zero]
  have e1 : IsUnit (Ideal.Quotient.mk (Ideal.span {(PowerSeries.X : k⟦X⟧)})
      (M.derivative.eval (PowerSeries.C r))) := by
    apply IsUnit.map
    rw [PowerSeries.isUnit_iff_constantCoeff, hev, isUnit_iff_ne_zero, PowerSeries.constantCoeff_C]
    rw [← derivative_map]
    simp only [M, Polynomial.map_mul, Polynomial.map_C, derivative_C_mul, eval_mul, eval_C]
    exact mul_ne_zero hc h1
  obtain ⟨ρ, hρ, hρr⟩ := HenselianRing.is_henselian (I := Ideal.span {(PowerSeries.X : k⟦X⟧)})
    M hM (PowerSeries.C r) e0 e1
  refine ⟨ρ, ?_, ?_⟩
  · have h2 : (↑u⁻¹ : k⟦X⟧) * Q.eval ρ = 0 := by
      have := hρ; rw [IsRoot, eval_mul, eval_C] at this; exact this
    exact (mul_eq_zero.mp h2).resolve_left u⁻¹.ne_zero
  · rw [hker, map_sub, PowerSeries.constantCoeff_C, sub_eq_zero] at hρr
    exact hρr

end Erdos104UnitCircles
