import Conjectures.ABSSProbCenter

namespace ABSS
open Finset Real
open scoped Classical
noncomputable section

variable {Ω : Type} [Fintype Ω] {p : Ω → ℝ}

theorem avg_exp (hp : ∀ i, 0 ≤ p i) (hs : ∑ s, p s = 1)
    {f D : Ω → ℝ} {b t : ℝ} (h : ∀ i j, f i - f j ≤ D j) (hd : ∀ j, D j ≤ b)
    (small : |t| * b ≤ 1) :
    avg p (fun i => exp (t * f i)) ≤ exp (t^2 * b * avg p D) * exp (t * avg p f) := by
  let u (i : Ω) := t * (f i - avg p f)
  have bound (i : Ω) : |u i| ≤ 1 := by
    have step (j : Ω) : |f i - f j| ≤ b :=
      abs_sub_le_iff.mpr ⟨(h i j).trans (hd j),(h j i).trans (hd i)⟩
    have m := CliqueFreePacking.Sharp.mean_change (f:=fun _ => f i) hp hs step
    change |avg p (fun _ => f i) - avg p f| ≤ b at m
    rw [avg_const hs] at m
    unfold u
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left m (abs_nonneg t)).trans small
  have z : avg p u = 0 := by
    unfold u
    rw [avg_mul,avg_sub,avg_const hs,sub_self,mul_zero]
  have e (i : Ω) : exp (u i) ≤ 1 + u i + t^2 * (f i - avg p f)^2 := by
    rw [← mul_pow]
    have h' := (abs_le.mp (abs_exp_sub_one_sub_id_le (bound i))).2
    change exp (u i) ≤ 1 + u i + (u i)^2
    linarith only [h']
  have m : avg p (fun i => exp (u i)) ≤ exp (t^2 * b * avg p D) := by
    refine (avg_mono hp e).trans ?_
    rw [avg_add,avg_add,avg_const hs,z,add_zero,avg_mul,add_comm,mul_assoc (t^2)]
    exact (add_le_add_left (mul_le_mul_of_nonneg_left
      (avg_sq_center hp hs h hd) (sq_nonneg t)) 1).trans (add_one_le_exp _)
  have fac (i : Ω) : exp (t*f i) = exp (u i)*exp (t*avg p f) := by
    rw [← exp_add,show u i + t*avg p f = t*f i by unfold u; ring]
  simp only [fac]
  rw [avg_mul_right]
  exact mul_le_mul_of_nonneg_right m (exp_pos _).le

end
end ABSS
