import Conjectures.CageEnergyBasic

/-! The two logarithms have conjugate Fourier modes. -/
namespace MooreGap.Cage.Energy
open Finset
open scoped ComplexConjugate
noncomputable section

def coeff (r : ℝ) (j : ℕ) := 2*r^(j+1)/((j:ℝ)+1)

def remainder (r : ℝ) (n : ℕ) := r^(n+1)*(1-r)⁻¹/((n:ℝ)+1)

theorem taylor (r : ℝ) (w : ℂ) (n : ℕ) :
    (Complex.logTaylor (n+1) (-((r:ℂ)*w))).re =
      ∑ j ∈ range n, -(r^(j+1)*(w^(j+1)).re/((j:ℝ)+1)) := by
  rw [Complex.logTaylor,sum_range_succ',Log.taylor_term _ 0,Nat.cast_zero,div_zero,
    neg_zero,add_zero,Complex.re_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [Log.taylor_term,Complex.neg_re,Complex.div_natCast_re,mul_pow,← Complex.ofReal_pow,
    Complex.re_ofReal_mul,Nat.cast_add,Nat.cast_one]

theorem chord_upper {r : ℝ} {w : ℂ} (hr : 0 < r) (hr' : r < 1) (hw : ‖w‖ = 1) (n : ℕ) :
    Real.log (chord r w) ≤
      (∑ j ∈ range n, -(r^(j+1)*(w^(j+1)).re/((j:ℝ)+1))) + remainder r n := by
  have hm : ‖(r:ℂ)*w‖ = r := by rw [norm_mul,Complex.norm_of_nonneg hr.le,hw,mul_one]
  have hp : ‖-((r:ℂ)*w)‖ < 1 := by rw [norm_neg,hm]; exact hr'
  have e := (Complex.abs_re_le_norm _).trans (Complex.norm_log_sub_logTaylor_le n hp)
  rw [Complex.sub_re,Complex.log_re,← sub_eq_add_neg,norm_neg,hm,taylor] at e
  rw [chord,remainder]
  exact sub_le_iff_le_add'.mp (abs_le.mp e).2

theorem damped_upper {r : ℝ} {u v : ℂ} (hr : 0 < r) (hr' : r < 1)
    (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (n : ℕ) :
    damped r u v ≤ 2 * remainder r n -
      ∑ j ∈ range n, coeff r j * (u^(j+1)).re * (v^(j+1)).re := by
  have h₁ : ‖u*v‖ = 1 := by rw [norm_mul,hu,hv,one_mul]
  have h₂ : ‖u*conj v‖ = 1 := by rw [norm_mul,Complex.norm_conj,hu,hv,one_mul]
  refine (add_le_add (chord_upper hr hr' h₁ n) (chord_upper hr hr' h₂ n)).trans ?_
  rw [add_add_add_comm,← sum_add_distrib,← two_mul,add_comm,sub_eq_add_neg,← sum_neg_distrib]
  apply le_of_eq
  congr 1
  refine sum_congr rfl fun j _ => ?_
  rw [mul_pow,mul_pow,← map_pow,Complex.mul_re,Complex.mul_re,Complex.conj_re,
    Complex.conj_im,coeff]
  ring

end
end MooreGap.Cage.Energy
