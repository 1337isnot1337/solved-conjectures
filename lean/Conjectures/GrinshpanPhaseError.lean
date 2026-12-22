import Conjectures.GrinshpanRootPowers

/-!
# The phase in the third difference

The linear term is controlled by the sharper real-part bound, the
weighted area estimate and the discrepancy of c² from Koebe.
For a test coefficient of index n in c², the loss costs β times its
deficit. The discrepancy costs 3nδ/2 without evaluating U.
-/

namespace Grinshpan.Flow.Milin
open PowerSeries Generating
noncomputable section

def gap (c : Series) (z : ℂ) (n : ℕ) := (n:ℝ)+1 - (z*coeff n (c^2)).re

variable {δ β : ℝ} {c e : Series} {z : ℂ} {n j : ℕ}

theorem gap_nonnegative (hc : Major (c^2) kernel) (hz : ‖z‖ = 1) (n : ℕ) :
    0 ≤ gap c z n := by
  rw [gap,sub_nonneg,← kernel_coeff]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul,hz,one_mul]
  exact hc n

private theorem gap_square (hc : Major (c^2) kernel) (hz : ‖z‖ = 1) (n : ℕ) :
    ‖(((n:ℝ)+1:ℝ):ℂ)-z*coeff n (c^2)‖^2 ≤ 2*((n:ℝ)+1)*gap c z n := by
  have hu : ‖z*coeff n (c^2)‖ ≤ (n:ℝ)+1 := by
    rw [norm_mul,hz,one_mul,← kernel_coeff]
    exact hc n
  have hs := pow_le_pow_left₀ (norm_nonneg _) hu 2
  rw [gap]
  generalize z*coeff n (c^2) = u at hs ⊢
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    Complex.ofReal_re,Complex.ofReal_im] at hs ⊢
  linarith only [hs]

private theorem paid {a b w N g : ℝ} (hw : 0 < w) (hb : 0 < β)
    (ha : a^2 ≤ 2*N*g) (he : w*b^2 ≤ δ) :
    2*a*b ≤ β*N*g + 2*δ/(β*w) := by
  rw [← sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left ha (show 0 ≤ β^2*w by positivity),
    he,mul_nonneg hw.le (sq_nonneg (β*a-2*b))]

private theorem discrepancy_paid {a b w N m : ℝ} (hw : 0 < w) (hN : 0 ≤ N)
    (hm : 0 ≤ m) (hd : 0 ≤ δ) (hi : 16*m ≤ 9*w)
    (ha : a^2 ≤ δ*N^2*m^3) (he : w*b^2 ≤ δ) :
    2*a*b ≤ 3/2*m*N*δ := by
  apply le_of_sq_le_sq _ (by positivity)
  apply le_of_mul_le_mul_left _ hw
  have h := mul_le_mul he ha (sq_nonneg _) hd
  linarith only [h,mul_le_mul_of_nonneg_right hi (show 0 ≤ m^2*N^2*δ^2 by positivity)]

private theorem difference (hz : ‖z‖ = 1) (u : ℂ) (N : ℝ) (hn : 0 ≤ N) :
    N * ‖1-z‖ ≤ ‖(N:ℂ)-z*u‖ + ‖u-(N:ℂ)‖ := by
  have hh : N*‖1-z‖ = ‖(N:ℂ)*(1-z)‖ := by
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg hn]
  rw [hh,show (N:ℂ)*(1-z) = ((N:ℂ)-z*u) + z*(u-(N:ℂ)) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul,hz,one_mul]

theorem phase_bound (he : Weighted e δ) (hp : Root.Prefix c) (hc : Major (c^2) kernel)
    (hr : (1-X+X*e)*c = 1) (hz : ‖z‖ = 1) (hb : 0 < β)
    (hv : |(coeff j e).re| ≤ ((j:ℝ)+1/2)*δ)
    (hn : 0 < n) (hi : 16*(n:ℝ) ≤ 9*(2*(j:ℝ)+1)) :
    |2*(z*coeff j e).re| ≤ β*gap c z n +
      (2*j+1+3/2*(n:ℝ)+2/(β*((n:ℝ)+1)*(2*j+1)))*δ := by
  have hw : 0 < 2*(j:ℝ)+1 := by positivity
  have hN : 0 < (n:ℝ)+1 := by positivity
  have hd : ‖coeff n (c^2)-(((n:ℝ)+1:ℝ):ℂ)‖^2 ≤ δ*((n:ℝ)+1)^2*(n:ℝ)^3 := by
    obtain _|n := n
    · omega
    have ht := he.discrepancy hp hc hr n
    push_cast
    convert ht using 1 <;> ring_nf
  have h₁ := paid hw hb (gap_square hc hz n) (he.bound j)
  have h₂ := discrepancy_paid hw hN.le (Nat.cast_nonneg n) he.nn hi hd (he.bound j)
  have h₃ := mul_le_mul_of_nonneg_right (difference hz (coeff n (c^2)) _ hN.le)
    (norm_nonneg (coeff j e))
  have ha : |(z*coeff j e).re| ≤ |(coeff j e).re| + ‖1-z‖*‖coeff j e‖ := by
    have hu := Complex.abs_re_le_norm ((1-z)*coeff j e)
    rw [norm_mul] at hu
    have hx := abs_sub (coeff j e).re ((1-z)*coeff j e).re
    rw [← Complex.sub_re,show coeff j e-(1-z)*coeff j e = z*coeff j e by ring] at hx
    exact hx.trans (add_le_add le_rfl hu)
  rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  apply le_of_mul_le_mul_right _ hN
  have hx : 2/(β*((n:ℝ)+1)*(2*j+1))*δ*((n:ℝ)+1) = 2*δ/(β*(2*j+1)) := by
    field_simp
  linarith only [h₁,h₂,h₃,hx,mul_le_mul_of_nonneg_right ha hN.le,
    mul_le_mul_of_nonneg_right hv hN.le]

end
end Grinshpan.Flow.Milin
