import Conjectures.JointWordCopies

/-! Under the enlarged uniform sample, a single switch has a stationarity
error bounded by the probability of changing the conditioning event. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology
open scoped Classical
noncomputable section

variable {X V : Type*} [Fintype X] [Fintype V]

theorem switch_sub (f g : X → V → V → ℝ) :
    switchMean (fun a u v => f a u v - g a u v) = switchMean f - switchMean g := by
  simp only [switchMean,mean_sub]

theorem switch_mul (r : ℝ) (f : X → V → V → ℝ) :
    switchMean (fun a u v => r * f a u v) = r * switchMean f := by
  simp only [switchMean,mean_smul]

theorem switch_abs (f : X → V → V → ℝ) :
    |switchMean f| ≤ switchMean fun a u v => |f a u v| :=
  (mean_abs _).trans (mean_mono fun _ => (mean_abs _).trans (mean_mono fun _ => mean_abs _))

namespace Circuits

variable {A : Type*} [Fintype A] {target : A → Bool} (b : {z // target z = true})
    {N : ℕ}

theorem bias_move (E : Inputs target N → Prop) (F : Inputs target N → ℝ) {M : ℝ}
    (hF : ∀ a, |F a| ≤ M) :
    |biased E F - biased E (fun a =>
      uniformMean fun u => uniformMean fun v => F (change a b u v))| ≤ M * variation b E := by
  let U := fun a : Inputs target N => fun _ _ : Fin (N+1) => boost E a * F a
  let W := fun (a : Inputs target N) (u v : Fin (N+1)) => boost E a * F (change a b u v)
  have he : switchMean U = uniformMean (fun a => boost E a * F a) := by
    simp only [switchMean,U,mean_const]
  have hw : switchMean W = uniformMean (fun a => boost E a *
      uniformMean fun u => uniformMean fun v => F (change a b u v)) := by
    simp only [switchMean,W,mean_smul]
  refine (le_mul_of_one_le_left (abs_nonneg _) (scale_range E).1).trans ?_
  rw [← abs_of_nonneg (zero_le_one.trans (scale_range E).1),← abs_mul,mul_sub,
    scaled_biased,scaled_biased,← he,← hw,← switch_reverse b U,← switch_sub]
  refine (switch_abs _).trans ?_
  rw [variation,← switch_mul]
  refine switch_mono fun a u v => ?_
  simp only [U,W,← sub_mul,boost,add_sub_add_left_eq_sub,abs_mul]
  rw [mul_comm M]
  exact mul_le_mul_of_nonneg_left (hF _) (abs_nonneg _)

theorem Robust.biased_move {E : (N : ℕ) → Inputs target N → Prop} (he : Robust E)
    (F : (N : ℕ) → Inputs target N → ℝ) {M : ℝ} (hF : ∀ N a, |F N a| ≤ M) :
    Tendsto (fun N => biased (E N) (F N) - biased (E N) (fun a =>
      uniformMean fun u => uniformMean fun v => F N (change a b u v))) atTop (𝓝 0) := by
  have hh := (he b).const_mul M
  rw [mul_zero] at hh
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hh.eventually (gt_mem_nhds hε)] with N hN
  rw [Real.dist_eq,sub_zero]
  exact (bias_move b (E N) (F N) (hF N)).trans_lt hN
end Circuits

end
end FerayNonpower.Joint
