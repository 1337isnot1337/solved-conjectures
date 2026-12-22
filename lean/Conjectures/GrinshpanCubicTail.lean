import Conjectures.GrinshpanCubicSlack

/-!
# The cubic tail and the rotated reciprocal coefficient

Separate the three summands with two linear factors in f³. The
remaining terms are majorized by the corresponding Koebe terms.
At n = 6 they cost at most 22 |a₂|, saving 22 δ. The comparison of
the two unit-disk deficits uses the multiplier 3/2 and the bound
1 − Re(r² B₁) ≤ 4 δ.
-/

namespace Grinshpan.Linear
open Finset PowerSeries Flow Flow.Radial Flow.Generating Flow.Milin
noncomputable section

variable {f : Series} {G : ℕ → ℝ → Series} {d : ℕ → ℝ → ℂ}
  {z r : ℂ} {n : ℕ}

section
variable {R : Type} [CommRing R]

private def tail (g : PowerSeries R) := C (3:R) * (X * (g-X)^2) + (g-X)^3

private theorem tail_eq (g : PowerSeries R) (hn : 6 ≤ n) :
    coeff n (tail g) = coeff n (g^3) - 3 * coeff (n-2) g := by
  have he : tail g = g^3 - C (3:R) * (X^2 * g) + C (2:R) * X^3 := by
    unfold tail
    simp only [map_ofNat]
    ring
  rw [he,map_add,map_sub,coeff_C_mul,coeff_X_pow_mul',ite_eq_left (by omega),
    coeff_C_mul_X_pow,ite_eq_right (by omega),add_zero]

end

private theorem residual_major (hf : Major f koebe) (h₁ : coeff 1 f = 1) :
    Major (tail f) (tail koebe) := by
  have hu := erase_major hf 1
  rw [pow_one,pow_one,h₁,koebe_first,Nat.cast_one,map_one,map_one,one_mul,one_mul] at hu
  exact ((major_X.mul (hu.pow 2)).scale (by norm_num : ‖(3:ℂ)‖ ≤ (3:ℝ))).add (hu.pow 3)

private theorem sixth (h₀ : constantCoeff f = 0) (h₁ : coeff 1 f = 1) (hf : Major f koebe) :
    ‖coeff 6 (f^3) - 3 * coeff 4 f‖ ≤ 22 * ‖coeff 2 f‖ := by
  have he : coeff 6 (f^3) - 3 * coeff 4 f =
      6*coeff 2 f*coeff 3 f + coeff 2 f^3 := by
    norm_num [pow_succ,coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
      sum_range_succ,h₀,h₁]
    ring
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,norm_mul,Complex.norm_ofNat,norm_pow]
  have ha : ‖coeff 2 f‖ ≤ 2 := by simpa using direct_bound hf 2
  have hb : ‖coeff 3 f‖ ≤ 3 := by simpa using direct_bound hf 3
  have hu : ‖coeff 2 f‖^2 ≤ 4 := by nlinarith only [ha,norm_nonneg (coeff 2 f)]
  linarith only [mul_le_mul_of_nonneg_left hb (norm_nonneg (coeff 2 f)),
    mul_le_mul_of_nonneg_left hu (norm_nonneg (coeff 2 f))]

def extra (n : ℕ) : ℝ := if n = 6 then 22 else 0

private theorem remaining (h₀ : constantCoeff f = 0) (h₁ : coeff 1 f = 1)
    (hf : Major f koebe) (hn : 6 ≤ n) :
    ‖coeff n (f^3) - 3 * coeff (n-2) f‖ ≤
      coeff n (koebe^3) - 3 * ((n:ℝ)-2) - extra n * delta f := by
  by_cases h : n = 6
  · subst n
    have hv : coeff 6 (koebe^3) = 56 := by
      rw [koebe_power (by decide) (by decide)]
      norm_num [unrolled,Nat.factorial]
    rw [hv,extra,delta]
    norm_num
    linarith only [sixth h₀ h₁ hf]
  have hu := residual_major hf h₁ n
  rw [tail_eq _ hn,tail_eq _ hn,koebe_first,Nat.cast_sub (by omega),Nat.cast_ofNat] at hu
  simpa only [extra,ite_eq_right h,zero_mul,sub_zero] using hu

private theorem rotate_loss (h : Approximates G d f) (hf : Major f koebe)
    (hr : ‖r‖ = 1) (he : r*coeff 2 f = (‖coeff 2 f‖:ℂ)) (hz : ‖z‖ = 1) (hn : 0 < n) :
    2 * debt f r z n ≤ 3 * debt f r (z*(r^2*first f)) n + 24*(n:ℝ)*delta f := by
  have hu : ‖z * part f r n‖ ≤ 1 := by
    rw [norm_mul,hz,one_mul]
    exact part_norm hf hr n
  have hb : ‖r^2 * first f‖ ≤ 1 := by
    rw [norm_mul,norm_pow,hr,one_pow,one_mul]
    exact first_norm h
  have hh := shift_loss hu hb (by norm_num : (1:ℝ) < 3/2)
  rw [mul_right_comm z (part f r n)] at hh
  have hd : loss (r^2 * first f) ≤ 4 * delta f := by
    have ht := (real_bounds h hr).1
    rw [he,Complex.ofReal_re] at ht
    rw [loss,delta]
    linarith only [ht]
  rw [debt_eq _ _ _ hn,debt_eq _ _ _ hn]
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) n)]

theorem cubic_tail (h : Approximates G d f) (hf : Major f koebe)
    (hr : ‖r‖ = 1) (he : r*coeff 2 f = (‖coeff 2 f‖:ℂ)) (hz : ‖z‖ = 1) (hn : 6 ≤ n) :
    (z*r^(n-1)*(first f * coeff n (f^3))).re ≤ coeff n (koebe^3) - extra n * delta f -
      2*debt f r z (n-2) + 24*((n:ℝ)-2)*delta f := by
  have hh := rotate_loss h hf hr he hz (show 0 < n-2 by omega)
  have hu := remaining h.normalized.1 h.normalized.2 hf hn
  have hb : (z*r^(n-1)*first f * (coeff n (f^3) - 3 * coeff (n-2) f)).re ≤
      coeff n (koebe^3) - 3 * ((n:ℝ)-2) - extra n * delta f := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul,norm_mul,norm_mul,norm_pow,hr,hz,one_pow,one_mul,one_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (first_norm h)).trans hu
  have hv : z*r^(n-1)*first f * (coeff n (f^3) - 3 * coeff (n-2) f) =
      z*r^(n-1)*(first f * coeff n (f^3)) -
        ((3:ℝ):ℂ) * (z*(r^2*first f) * direction f r (n-2)) := by
    rw [direction,show r^(n-1) = r^2 * r^(n-2-1) by rw [← pow_add]; congr 1; omega]
    push_cast
    ring
  rw [hv,Complex.sub_re,Complex.re_ofReal_mul] at hb
  change 2 * _ ≤ 3 * (((n-2:ℕ):ℝ) - (z*(r^2*first f) * direction f r (n-2)).re) + _ at hh
  rw [Nat.cast_sub (by omega),Nat.cast_ofNat] at hh
  linarith only [hb,hh]

end
end Grinshpan.Linear
