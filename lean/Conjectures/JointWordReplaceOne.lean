import Conjectures.JointWordCenterZero

/-! Replace one factor at a time while keeping the other factors
fixed. The equality holds for joint moments, including observations
with repeated probes. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open Circuits
open scoped Classical
noncomputable section

attribute [local instance] Circuits.compactRanks_space arrayBorel unitSecond
variable {J : Type} [Fintype J] {m : ℕ} [NeZero m]

variable {μ : ProbabilityMeasure (Arrays J m)} {r : J → ℕ}
    {k l : ℕ} {M L C : ℝ} {H : J → Reading (Fin k) m → ℝ}
    {G : SlotTest ℕ (ZMod m)}

theorem contrast_draw {B : Reading (Fin k) m → ℝ} (hb : ∀ w, |B w| ≤ M)
    {z : SlotState ℕ (ZMod m)} (hz : GoodMass z.1) :
    draw (contrast B) z = draw B z - draw (recolor B) z := by
  apply HasSum.tsum_eq
  refine ((draw_sum hb z hz).sub (draw_sum (recolor_bound hb) z hz)).congr_fun ?_
  intro r
  simp only [contribution,contrast,mul_sub]

theorem SampleLimit.replace_one (h : SampleLimit μ) (hM : 1 ≤ M)
    (hH : ∀ i w, |H i w| ≤ M) (j : J) :
    arrayMoment μ H = arrayMoment μ (Function.update H j (recolor (H j))) := by
  let R := Function.update H j (recolor (H j))
  let D := Function.update H j (contrast (H j))
  have h₀ := zero_le_one.trans hM
  have hr (i w) : |R i w| ≤ M := by
    by_cases hi : i = j
    · subst i
      rw [show R j = _ from Function.update_self _ _ _]
      exact recolor_bound (hH j) _
    rw [show R i = _ from Function.update_of_ne hi _ _]
    exact hH _ _
  have hd (i w) : |D i w| ≤ 2 * M := by
    by_cases hi : i = j
    · subst i
      rw [show D j = _ from Function.update_self _ _ _]
      exact contrast_bound (hH j) _
    rw [show D i = _ from Function.update_of_ne hi _ _]
    exact (hH _ _).trans (by linarith only [h₀])
  have he := h.center_zero (by linarith only [hM] : 1 ≤ 2 * M) hd
    (fun w => (hH j w).trans (by linarith only [h₀])) (j := j)
    (show D j = contrast (H j) from Function.update_self _ _ _)
  apply sub_eq_zero.mp
  refine Eq.trans ?_ he
  unfold arrayMoment
  rw [← integral_sub (array_integrable h.projection _ h₀ hH)
    (array_integrable h.projection _ h₀ hr)]
  apply integral_congr_ae
  filter_upwards [h.projection.complete] with z hz
  simp only [arrayDraw,Function.iterate_zero_apply]
  rw [← prod_erase_mul _ _ (mem_univ j),← prod_erase_mul _ (fun i => draw (R i) (arrayAt i z))
    (mem_univ j),← prod_erase_mul _ (fun i => draw (D i) (arrayAt i z)) (mem_univ j)]
  have hq (A : Reading (Fin k) m → ℝ) :
      (∏ i ∈ univ.erase j, draw (Function.update H j A i) (arrayAt i z)) =
      ∏ i ∈ univ.erase j, draw (H i) (arrayAt i z) := by
    refine prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (mem_erase.mp hi).1]
  unfold R D
  rw [hq,hq,Function.update_self,Function.update_self,contrast_draw (hH j) (hz j),mul_sub]

end
end FerayNonpower.Joint
