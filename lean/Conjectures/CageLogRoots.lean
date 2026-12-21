import Conjectures.CageLogBasic
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! Complex roots of the path recurrence, including a repeated real root. -/
namespace MooreGap.Cage.Log
open Finset Roots
noncomputable section

theorem on_circle {x : ℝ} (hx : |x| ≤ 2) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ u.re = x/2 ∧ u^2 = x*u-1 := by
  obtain ⟨h,h'⟩ := abs_le.mp hx
  have hsq := Real.sq_sqrt (show 0 ≤ 1-(x/2)^2 by nlinarith)
  let u : ℂ := ⟨x/2,Real.sqrt (1-(x/2)^2)⟩
  refine ⟨u,?_,rfl,?_⟩
  · have hn : ‖u‖^2 = 1 := by
      rw [Complex.sq_norm,Complex.normSq_apply]
      dsimp [u]
      nlinarith
    nlinarith [norm_nonneg u]
  · rw [sq]
    apply Complex.ext
    · rw [Complex.mul_re,Complex.sub_re,Complex.re_ofReal_mul,Complex.one_re]
      dsimp [u]
      nlinarith
    · rw [Complex.mul_im,Complex.sub_im,Complex.im_ofReal_mul,Complex.one_im]
      dsimp [u]
      ring

variable {x : ℝ} {u : ℂ}

theorem power (eq : u^2 = x*u-1) (n : ℕ) :
    u^(n+2) = (p (n+1) x:ℂ)*u - p n x := by
  induction n with
  | zero => rw [p_one,p_zero,Complex.ofReal_one]; exact eq
  | succ n ih =>
    rw [pow_succ _ (n+2),ih,p_step,Complex.ofReal_sub,Complex.ofReal_mul]
    calc
      _ = (p (n+1) x:ℂ)*u^2 - (p n x:ℂ)*u := by ring
      _ = _ := by rw [eq]; ring

theorem even_diff (hx : u.re = x/2) (eq : u^2 = x*u-1) (j : ℕ) :
    evenAt x (j+1) - evenAt x j = 2*((u^2)^(j+1)).re := by
  rw [evenAt,evenAt,← pow_mul,Nat.mul_add,Nat.mul_one,power eq,Complex.sub_re,
    Complex.re_ofReal_mul,Complex.ofReal_re,hx,p_step]
  ring

theorem factor_eq (hu : ‖u‖ = 1) (hx : u.re = x/2) (eq : u^2 = x*u-1) :
    factor x = ‖1-(b:ℂ)*u^2‖^2 := by
  rw [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_one,Complex.normSq_eq_norm_sq,
    norm_mul,Complex.norm_of_nonneg (show 0 ≤ b by unfold b; norm_num), norm_pow, hu,
    one_mul,Complex.conj_re,Complex.re_ofReal_mul,eq,Complex.sub_re,Complex.re_ofReal_mul,
    Complex.one_re,hx,factor]
  ring

end
end MooreGap.Cage.Log
