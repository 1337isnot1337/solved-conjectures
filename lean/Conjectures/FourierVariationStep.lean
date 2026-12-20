import Conjectures.FourierInfoResult

/-! Two independent neighbors of a common stationary vertex. -/

namespace FourierDim.Info.Walk
open Finset
noncomputable section

variable {X E Y : Type} [Fintype X] [Fintype E] (T : Walk X E Y)

def pair_avg (f : X → X → ℝ) :=
  ∑ x, T.p x * ∑ u, T.step x u * ∑ w, T.step x w * f u w

theorem pair_mono {f g : X → X → ℝ} (h : ∀ u w, f u w ≤ g u w) :
    T.pair_avg f ≤ T.pair_avg g := by
  refine sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ (T.law.nn x)
  refine sum_le_sum fun u _ => mul_le_mul_of_nonneg_left ?_ ((T.step_law x).nn u)
  exact sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (h u w) ((T.step_law x).nn w)

theorem pair_add (f g : X → X → ℝ) :
    T.pair_avg (fun u w => f u w + g u w) = T.pair_avg f + T.pair_avg g := by
  simp only [pair_avg,mul_add,sum_add_distrib]

theorem pair_mul (a : ℝ) (f : X → X → ℝ) :
    T.pair_avg (fun u w => a * f u w) = a * T.pair_avg f := by
  simp only [pair_avg,mul_left_comm (T.step _ _) a,mul_left_comm (T.p _) a,← mul_sum]

theorem pair_const (a : ℝ) : T.pair_avg (fun _ _ => a) = a := by
  simp only [pair_avg,← sum_mul,fun x => (T.step_law x).mass,one_mul,T.law.mass]

theorem pair_left (f : X → ℝ) :
    T.pair_avg (fun u _ => f u) = ∑ u, T.p u * f u := by
  simp only [pair_avg,← sum_mul,fun x => (T.step_law x).mass,one_mul]
  rw [← mix_avg,show mix T.p T.step = T.p from T.stationary]

theorem pair_right (f : X → ℝ) :
    T.pair_avg (fun _ w => f w) = ∑ w, T.p w * f w := by
  simp only [pair_avg,← sum_mul,fun x => (T.step_law x).mass,one_mul]
  rw [← mix_avg,show mix T.p T.step = T.p from T.stationary]

end
end FourierDim.Info.Walk
