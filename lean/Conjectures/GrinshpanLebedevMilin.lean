import Conjectures.GrinshpanLoss
import Conjectures.GrinshpanArea
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The finite Lebedev–Milin inequality

Let rⱼ be the coefficient of degree j in c'/c. Cauchy–Schwarz controls
the growth of the squared coefficient sum of c. The normalized factors
are bounded by exponentials whose exponents telescope.
-/

namespace Grinshpan.Flow.Milin
open Finset PowerSeries Real
noncomputable section

variable {r : ℕ → ℂ} {c : PowerSeries ℂ} {n : ℕ}

def balance (r : ℕ → ℂ) (n : ℕ) :=
  ∑ j ∈ range n, ((n-j:ℕ):ℝ) * deficit (r j) / ((j:ℝ)+1)

def Logarithmic (c : PowerSeries ℂ) (r : ℕ → ℂ) : Prop :=
  ∀ n : ℕ, ((n:ℂ)+1) * coeff (n+1) c = ∑ j ∈ range (n+1), r j * coeff (n-j) c

private def mass (r : ℕ → ℂ) (n : ℕ) := ∑ j ∈ range n, ‖r j‖^2

private def accum (c : PowerSeries ℂ) (n : ℕ) := ∑ j ∈ range (n+1), ‖coeff j c‖^2

private theorem exponent_step (r : ℕ → ℂ) (n : ℕ) :
    -balance r (n+1) / ((n:ℝ)+2) = -balance r n / ((n:ℝ)+1) +
      (mass r (n+1) - ((n:ℝ)+1)) / (((n:ℝ)+1)*((n:ℝ)+2)) := by
  have h₁ : balance r n =
      ∑ j ∈ range (n+1), ((n-j:ℕ):ℝ) * deficit (r j) / ((j:ℝ)+1) := by
    rw [sum_range_succ,balance,Nat.sub_self,Nat.cast_zero,zero_mul,zero_div,add_zero]
  have h₂ : mass r (n+1) - ((n:ℝ)+1) = ∑ j ∈ range (n+1), (‖r j‖^2-1) := by
    simp [mass,sum_sub_distrib]
  rw [h₁,h₂,balance,← sum_neg_distrib,← sum_neg_distrib]
  simp only [div_eq_mul_inv,sum_mul,← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  have := mem_range.mp hj
  rw [Nat.cast_sub (by omega : j ≤ n+1),Nat.cast_sub (by omega : j ≤ n),deficit]
  push_cast
  field_simp
  ring

theorem convolution_bound (u v : ℕ → ℂ) (n : ℕ) :
    ‖∑ j ∈ range (n+1), u j * v (n-j)‖^2 ≤
      (∑ j ∈ range (n+1), ‖u j‖^2) * ∑ j ∈ range (n+1), ‖v j‖^2 := by
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul]
  have h := sum_mul_sq_le_sq_mul_sq (range (n+1)) (fun j => ‖u j‖) (fun j => ‖v (n-j)‖)
  have hr := sum_range_reflect (fun j => ‖v j‖^2) (n+1)
  simp only [Nat.add_sub_cancel] at hr
  rwa [hr] at h

private theorem increase (h : Logarithmic c r) (n : ℕ) :
    accum c (n+1) ≤ (1+mass r (n+1)/((n:ℝ)+1)^2) * accum c n := by
  have ht := convolution_bound r (fun j => coeff j c) n
  rw [← h n,norm_mul,mul_pow] at ht
  have hn : ‖(n:ℂ)+1‖ = (n:ℝ)+1 := by
    simpa using Complex.norm_natCast (n+1)
  rw [hn] at ht
  rw [accum,sum_range_succ,add_mul,one_mul,div_mul_eq_mul_div]
  refine add_le_add le_rfl ((le_div_iff₀ (by positivity : 0 < ((n:ℝ)+1)^2)).mpr ?_)
  rw [mul_comm]
  exact ht

theorem lebedev_milin (h₀ : coeff 0 c = 1) (h : Logarithmic c r) (n : ℕ) :
    (∑ j ∈ range (n+1), ‖coeff j c‖^2) ≤
      ((n:ℝ)+1)*exp (-balance r n / ((n:ℝ)+1)) := by
  induction n with
  | zero => simp [h₀,balance]
  | succ n ih =>
    have hm : 0 ≤ mass r (n+1) := sum_nonneg fun _ _ => sq_nonneg _
    let x := (mass r (n+1) - ((n:ℝ)+1)) / (((n:ℝ)+1)*((n:ℝ)+2))
    have he : (1+mass r (n+1)/((n:ℝ)+1)^2)*((n:ℝ)+1) = ((n:ℝ)+2)*(x+1) := by
      unfold x
      field_simp
      ring
    refine (increase h n).trans ((mul_le_mul_of_nonneg_left ih (by positivity)).trans ?_)
    rw [Nat.cast_succ,show (n:ℝ)+1+1=n+2 by ring,exponent_step,exp_add,← mul_assoc,he]
    rw [mul_assoc,mul_comm (x+1)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (add_one_le_exp x)
      (exp_pos _).le) (by positivity)

/-- Milin's inequalities imply Robertson's bound and hence Bieberbach's. -/
theorem robertson (h₀ : coeff 0 c = 1) (h : Logarithmic c r)
    (hm : ∀ n, 0 ≤ balance r n) : Root.Prefix c ∧ Major (c^2) kernel := by
  have hp : Root.Prefix c := by
    intro n
    refine (lebedev_milin h₀ h n).trans (mul_le_of_le_one_right (by positivity) ?_)
    exact exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (hm n)) (by positivity))
  refine ⟨hp,fun n => ?_⟩
  rw [sq,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,kernel_coeff]
  have hs := convolution_bound (fun j => coeff j c) (fun j => coeff j c) n
  have hu := hs.trans (mul_self_le_mul_self (sum_nonneg fun _ _ => sq_nonneg _) (hp n))
  nlinarith

end
end Grinshpan.Flow.Milin
