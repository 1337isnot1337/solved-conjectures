import Conjectures.FourierVariationPairs

/-! Exclude repeated neighbors using a bound on each transition probability. -/

namespace FourierDim.Info.Walk
open Finset
noncomputable section

variable {X E Y O : Type} [Fintype X] [Fintype E] [Fintype O] [DecidableEq X]
    (T : Walk X E Y) {v : X → O → ℝ}

theorem collision {b : ℝ} (cap : ∀ x u, T.step x u ≤ b) :
    T.pair_avg (fun u w => if u = w then 1 else 0) ≤ b := by
  have h (x : X) :
      (∑ u, T.step x u * ∑ w, T.step x w * (if u = w then (1:ℝ) else 0)) ≤ b := by
    simp only [mul_ite,mul_one,mul_zero,sum_ite_eq,mem_univ,ite_true]
    refine le_trans (sum_le_sum fun u _ =>
      mul_le_mul_of_nonneg_left (cap x u) ((T.step_law x).nn u)) ?_
    rw [← sum_mul,(T.step_law x).mass,one_mul]
  refine le_trans (sum_le_sum (s:=univ) fun x _ =>
    mul_le_mul_of_nonneg_left (h x) (T.law.nn x)) ?_
  rw [← sum_mul,T.law.mass,one_mul]

theorem pair_good (hv : ∀ x, Law (v x)) (low : T.loss v ≤ 1/200)
    (cap : ∀ x u, T.step x u ≤ 8/25) :
    1/2 ≤ T.pair_avg (fun u w => if u ≠ w ∧ tv (v u) (v w) ≤ 1/3 then 1 else 0) := by
  let good (u w : X) := if u ≠ w ∧ tv (v u) (v w) ≤ 1/3 then (1:ℝ) else 0
  let same (u w : X) := if u = w then (1:ℝ) else 0
  let far (u w : X) := if 1/3 < tv (v u) (v w) then (1:ℝ) else 0
  have one (u w : X) : 1 ≤ good u w + (same u w + far u w) := by
    by_cases e : u = w
    · simp [good,same,far,e,tv_self]
      norm_num
    rcases le_or_gt (tv (v u) (v w)) (1/3) with h|h
    · simp [good,same,far,e,h,not_lt.mpr h,-one_div]
    · simp [good,same,far,e,h,h.not_ge,-one_div]
  have b := T.pair_mono one
  rw [T.pair_const,T.pair_add good (fun u w => same u w + far u w),
    T.pair_add same far] at b
  have s : T.pair_avg same ≤ 8/25 := T.collision cap
  have d : T.pair_avg far ≤ 9/50 := T.pair_bad hv low
  change 1/2 ≤ T.pair_avg good
  linarith only [b,s,d]

end
end FourierDim.Info.Walk
