import Conjectures.ABSSLabelFamily
import Conjectures.ABSSProbCond

/-! Separate the parent draw from all other coordinates of the generating function. -/

namespace ABSS.Label
open Finset
open scoped Classical
noncomputable section

open Real Function

variable {V U : Type} [Fintype V] [DecidableEq V] [Fintype U] {p : V → U → ℝ}

private theorem fix_draw (one : ∀ i, ∑ u, p i u = 1) (c : V)
    (F : U → V → U → ℝ) (u : U) :
    avg (law p) (fun ω => ∏ i, F (update ω c u c) i (update ω c u i)) =
      F u c u * ∏ i ∈ univ.erase c, avg (p i) (F u i) := by
  let g (i : V) (v : U) := F u i (if i = c then u else v)
  have h (ω : V → U) : (∏ i, F (update ω c u c) i (update ω c u i)) =
      ∏ i, g i (ω i) := by
    apply prod_congr rfl
    intro i _
    by_cases eq : i = c <;> simp [g,eq]
  simp_rw [h]
  rw [law_product p g,← mul_prod_erase _ _ (mem_univ c)]
  congr 1
  · simpa [g] using avg_const (one c) (F u c u)
  exact prod_congr rfl fun i hi => by simp [g,(mem_erase.mp hi).1]

theorem joint (nn : ∀ i u, 0 ≤ p i u) (one : ∀ i, ∑ u, p i u = 1)
    (c : V) (f : U → V → U → ℝ) (w : V → ℝ)
    (center : avg (p c) (fun u => exp (f u c u)) ≤ exp (w c))
    (other : ∀ u, p c u ≠ 0 → ∀ i, i ≠ c →
      avg (p i) (fun v => exp (f u i v)) ≤ exp (w i)) :
    avg (law p) (fun ω => exp (∑ i, f (ω c) i (ω i))) ≤ exp (∑ i, w i) := by
  let F (u : U) (i : V) (v : U) := exp (f u i v)
  have eq : avg (law p) (fun ω => exp (∑ i, f (ω c) i (ω i))) =
      avg (p c) (fun u => F u c u * ∏ i ∈ univ.erase c, avg (p i) (F u i)) := by
    simp_rw [Real.exp_sum,← fix_draw one c F]
    rw [← avg_smooth one c]
    simp only [avg,smooth,mul_sum,F]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [eq,Real.exp_sum,← mul_prod_erase _ _ (mem_univ c)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right center
    (prod_nonneg (s:=univ.erase c) (fun i _ => (exp_pos (w i)).le)))
  rw [← avg_mul_right]
  apply sum_le_sum
  intro u _
  by_cases z : p c u = 0
  · simp only [z,zero_mul,le_refl]
  apply mul_le_mul_of_nonneg_left _ (nn _ _)
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  apply prod_le_prod₀
  · exact fun i _ => sum_nonneg fun v _ => mul_nonneg (nn i v) (exp_pos _).le
  exact fun i hi => other u z i (mem_erase.mp hi).1

end
end ABSS.Label
