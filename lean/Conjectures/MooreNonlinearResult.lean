import Conjectures.MooreNonlinearTrace
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Uniform bound on the trace of one nonlinear irreducible factor. -/

namespace MooreGap.Nonlinear
open Finset Real Polynomial Filter

theorem trace {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ z : ℕ in atTop, ∀ a : ℝ, 0 ≤ a → a ≤ (log z)^(1/8:ℝ)/8 →
      ∀ {p : ℤ[X]} {S : Finset ℝ}, Factor.Record p S → 2 ≤ S.card →
        (∀ y ∈ S, |y^2 - 5*(z:ℝ)^2| ≤ 4*a) →
          (a+1)*|∑ y ∈ S, y| ≤ ε*S.card*z := by
  have grows : Tendsto (fun z : ℕ => (log z)^(1/8:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num)).comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [eventually_ge_atTop 1,grows.eventually_ge_atTop 16,
    grows.eventually_ge_atTop (10/ε)] with z hz hb hp
  intro a _ha small p S r size roots
  let b := (log z)^(1/8:ℝ)
  change a ≤ b/8 at small
  change 16 ≤ b at hb
  have one : 1 ≤ (z:ℝ) := by exact_mod_cast hz
  have Eq : log z = b^8 := by
    unfold b
    simpa using (rpow_inv_natCast_pow (log_nonneg one) (by decide : (8:ℕ) ≠ 0)).symm
  have h : Geometry S z b := by
    refine ⟨one,by linarith,fun x hx => center one ?_⟩
    exact (roots x hx).trans (by linarith)
  have pos : 0 < b := by linarith
  have ten : 10 ≤ b*ε := (div_le_iff₀ he).mp hp
  apply le_of_mul_le_mul_right _ pos
  calc
    _ ≤ b * |∑ y ∈ S, y| * b :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (by linarith : a+1 ≤ b) (abs_nonneg _)) pos.le
    _ = |∑ y ∈ S, y| * b^2 := by ring
    _ ≤ 10*S.card*z := h.trace_estimate hb Eq r size
    _ ≤ (b*ε)*S.card*z := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right ten (Nat.cast_nonneg S.card)) (Nat.cast_nonneg z)
    _ = _ := by ring

end MooreGap.Nonlinear
