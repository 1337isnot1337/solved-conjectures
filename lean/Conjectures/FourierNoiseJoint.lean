import Conjectures.FourierNoiseMarginal

namespace FourierDim.Info
open Finset
noncomputable section

variable {X E Y G : Type} [Fintype X] [Fintype E] [Fintype Y] [DecidableEq Y]
    [AddCommGroup G] {q : ℕ}

theorem av_swap (e : Y → G) (x y : Y) {a b : G}
    (h : a + e y = b + e x) (f : G → ℝ) :
    av (K q y) (fun w => f (a + ∑ i, e (w i))) =
    av (K q x) (fun w => f (b + ∑ i, e (w i))) := by
  have u : a - e x + e y = b := by
    rw [sub_add_eq_add_sub,h,add_sub_cancel_right]
  have t := K_transfer q e x y (fun g => f (a - e x + g))
  simp only [← add_assoc, sub_add_cancel, u] at t
  exact t

namespace Walk
variable (T : Walk X E Y)

theorem sum_step (a : X → G) (e : Y → G) (hq : 0 < q) (t : ℕ) (x : X) (f : G → ℝ) :
    av (T.observe q (t+1) x) (fun z => f (oSum a e (t+1) z)) =
    av (T.edge x) (fun i =>
      av (K q (T.label x i)) (fun w =>
        av (T.observe q t (T.dest x i)) (fun o =>
          f (oSum a e t o + ∑ j, e (w j))))) := by
  unfold av
  change (∑ z : Obs X Y q t × (Fin q → Y), _) = _
  rw [Fintype.sum_prod_type]
  simp only [T.observe_step hq, oSum, sum_mul, mul_sum]
  conv_lhs =>
    arg 2; ext o; rw [sum_comm]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun w _ => sum_congr rfl fun o _ => by ring

end Walk
end
end FourierDim.Info
