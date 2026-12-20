import Conjectures.FourierVariationStep
import Conjectures.FourierVariationAverage

/-! The first averaging step of Lemma 9. Squaring before averaging
gives an exceptional probability at most 9/50. -/

namespace FourierDim.Info.Walk
open Finset
noncomputable section

variable {X E Y O : Type} [Fintype X] [Fintype E] [Fintype O] (T : Walk X E Y)
    {v : X → O → ℝ}

theorem pair_tv_sq (hv : ∀ x, Law (v x)) :
    T.pair_avg (fun u w => (tv (v u) (v w))^2) ≤ 4 * T.loss v := by
  have h := sum_le_sum (s:=univ) fun x _ => mul_le_mul_of_nonneg_left
    (independent_tv_sq (T.step_law x) hv) (T.law.nn x)
  simpa only [pair_avg,loss,mul_left_comm (T.p _) (4:ℝ),← mul_sum] using h

theorem pair_bad (hv : ∀ x, Law (v x)) (low : T.loss v ≤ 1/200) :
    T.pair_avg (fun u w => if 1/3 < tv (v u) (v w) then 1 else 0) ≤ 9/50 := by
  have h (u w : X) : (if 1/3 < tv (v u) (v w) then (1:ℝ) else 0) ≤
      9 * (tv (v u) (v w))^2 := by
    split
    next big => nlinarith only [big]
    next => positivity
  refine (T.pair_mono h).trans ?_
  rw [T.pair_mul 9 (fun u w => (tv (v u) (v w))^2)]
  linarith only [T.pair_tv_sq hv,low]

end
end FourierDim.Info.Walk
