import Conjectures.GrinshpanPhaseError

/-!
# The third difference with a uniform elementary error bound

Write m = q+4. For the coefficient of degree m−1 the nonlinear terms
cost at most 3√(q+2)δ and √δ(q+1)(q+2)δ/2. Combined with the sharper
real-part estimate this gives the bound below without C, U or V.
The test index i in c² can be q+2 for the quadratic and linear
arguments, or q+3 for the cubic argument.
-/

namespace Grinshpan.Flow.Milin
open PowerSeries Generating
noncomputable section

variable {δ β L : ℝ} {c e : Series} {z : ℂ} {q i : ℕ}

private theorem identity (hr : (1-X+X*e)*c = 1) :
    c^2 - C 3*(X*c^2) + C 3*(X^2*c^2) - X^3*c^2 =
      1-X-C 2*(X*e) + C 3*(X^2*(e^2*c)) - X^3*(e^3*c^2) := by
  simp only [map_ofNat]
  linear_combination ((1-X+X*e-3*X*e)*((1-X+X*e)*c+1)+3*(X*e)^2*c)*hr

private theorem coefficients (hr : (1-X+X*e)*c = 1) (q : ℕ) :
    coeff (q+3) (c^2) - 3*coeff (q+2) (c^2) + 3*coeff (q+1) (c^2) -
      coeff q (c^2) = -(2*coeff (q+2) e) + 3*coeff (q+1) (e^2*c) - coeff q (e^3*c^2) := by
  have h := congrArg (coeff (q+3)) (identity hr)
  rw [map_sub,map_add,map_sub,coeff_C_mul,coeff_C_mul,coeff_succ_X_mul,
    coeff_X_pow_mul _ 2 (q+1),coeff_X_pow_mul _ 3 q,map_sub,map_add,map_sub,map_sub,
    coeff_one,ite_eq_right (by omega),coeff_X,ite_eq_right (by omega),coeff_C_mul,
    coeff_C_mul,coeff_succ_X_mul,coeff_X_pow_mul _ 2 (q+1),coeff_X_pow_mul _ 3 q] at h
  simpa only [sub_zero,zero_sub] using h

theorem difference (hr : (1-X+X*e)*c = 1) (z : ℂ) (q : ℕ) :
    gap c z (q+3) - 3*gap c z (q+2) + 3*gap c z (q+1) - gap c z q =
      2*(z*coeff (q+2) e).re - 3*(z*coeff (q+1) (e^2*c)).re + (z*coeff q (e^3*c^2)).re := by
  have hh := coefficients hr q
  unfold gap
  rw [show coeff (q+3) (c^2) = 3*coeff (q+2) (c^2)-3*coeff (q+1) (c^2)+coeff q (c^2)
      -2*coeff (q+2) e + 3*coeff (q+1) (e^2*c)-coeff q (e^3*c^2) by linear_combination hh]
  norm_num [Complex.mul_re,Complex.mul_im]
  ring

private theorem nonlinear (he : Weighted e δ) (hp : Root.Prefix c) (hc : Major (c^2) kernel)
    (hz : ‖z‖ = 1) (hl : Real.sqrt δ*((q:ℝ)+4) ≤ L) :
    |3*(z*coeff (q+1) (e^2*c)).re| + |(z*coeff q (e^3*c^2)).re| ≤
      ((q:ℝ)+5 + L*((q:ℝ)+1)/2)*δ := by
  have hd := he.nn
  have hs := he.square_root hp (q+1)
  rw [Nat.cast_succ] at hs
  have hb : 3*‖coeff (q+1) (e^2*c)‖ ≤ ((q:ℝ)+5)*δ := by
    apply le_of_sq_le_sq _ (by positivity)
    have hu : 9*((q:ℝ)+1+1) ≤ ((q:ℝ)+5)^2 := by nlinarith [Nat.cast_nonneg (α := ℝ) q]
    linarith only [hs,mul_le_mul_of_nonneg_right hu (sq_nonneg δ)]
  have hu : Real.sqrt δ*((q:ℝ)+2) ≤ L := by linarith [Real.sqrt_nonneg δ]
  have hv := mul_le_mul_of_nonneg_left hu (show 0 ≤ δ*((q:ℝ)+1) by positivity)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 3)]
  have hv₁ := Complex.abs_re_le_norm (z*coeff (q+1) (e^2*c))
  have hv₂ := Complex.abs_re_le_norm (z*coeff q (e^3*c^2))
  rw [norm_mul,hz,one_mul] at hv₁ hv₂
  linarith only [hv₁,hv₂,hb,hv,he.cube_direct hc q]

theorem third_difference (he : Weighted e δ) (hp : Root.Prefix c) (hc : Major (c^2) kernel)
    (hr : (1-X+X*e)*c = 1) (hz : ‖z‖ = 1)
    (hv : |(coeff (q+2) e).re| ≤ (((q+2:ℕ):ℝ)+1/2)*δ)
    (hq : 1 ≤ q) (hi : q+2 ≤ i) (hi' : 16*i ≤ 9*(2*(q+2)+1))
    (hb : 1/10 ≤ β) (hl : Real.sqrt δ*((q:ℝ)+4) ≤ L) :
    |gap c z (q+3) - 3*gap c z (q+2) + 3*gap c z (q+1) - gap c z q| ≤
      β*gap c z i + (3*(q:ℝ)+11+3/2*i+L*(q+1)/2)*δ := by
  have hd := he.nn
  have hp' := phase_bound he hp hc hr hz (by linarith : 0 < β) hv
    (show 0 < i by omega) (by exact_mod_cast hi')
  have ha : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hx : (3:ℝ) ≤ i := by exact_mod_cast (show 3 ≤ i by omega)
  have h₁ : 4/10 ≤ β*((i:ℝ)+1) := by
    linarith only [mul_le_mul hb (show (4:ℝ) ≤ (i:ℝ)+1 by linarith) (by norm_num)
      (by linarith : 0 ≤ β)]
  have h₂ : 2 ≤ β*((i:ℝ)+1)*(2*((q+2:ℕ):ℝ)+1) := by
    have hh : 7 ≤ 2*((q+2:ℕ):ℝ)+1 := by push_cast; linarith
    linarith only [mul_le_mul h₁ hh (by norm_num) (by linarith)]
  have h₃ := mul_le_mul_of_nonneg_right
    ((div_le_one (by linarith : 0 < β*((i:ℝ)+1)*(2*((q+2:ℕ):ℝ)+1))).mpr h₂) hd
  rw [difference hr]
  have hn := nonlinear he hp hc hz hl
  refine (abs_add_le _ _).trans ?_
  have hsub := abs_sub (2*(z*coeff (q+2) e).re) (3*(z*coeff (q+1) (e^2*c)).re)
  push_cast at hp' h₃
  linarith only [h₃,hp',hn,hsub]

end
end Grinshpan.Flow.Milin
