import Conjectures.GrinshpanClassical

/-!
# Equality in the second coefficient bound

If |a₂| = 2, the reciprocal area estimate forces the reciprocal
square root to be linear. This identifies the series as a rotated Koebe
function. Rotation preserves the sharp bound for each column.
-/

namespace Grinshpan.Linear
open Finset PowerSeries Flow Flow.Radial Flow.Generating Flow.Milin
noncomputable section

def rotate (A : ℂ) (F : PowerSeries ℝ) : Series := C A⁻¹ * rescale A (embed F)

variable {A : ℂ} {F G : PowerSeries ℝ} {p k n : ℕ}

private theorem power (A : ℂ) (F : PowerSeries ℝ) (k n : ℕ) :
    coeff n ((rotate A F)^k) = (A⁻¹)^k * (A^n * (↑(coeff n (F^k) : ℝ) : ℂ)) := by
  rw [rotate,mul_pow,← map_pow,← map_pow,← map_pow,coeff_C_mul,coeff_rescale,embed_coeff]

private theorem cancel_power (ha : ‖A‖ = 1) (k : ℕ) : A^k * (A⁻¹)^k = 1 := by
  have hu : A ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; exact one_ne_zero)
  rw [← mul_pow,mul_inv_cancel₀ hu,one_pow]

private theorem initial_rotated (ha : ‖A‖ = 1) :
    coeff n (initial (rotate A F) ((rotate A G)^k) p) =
      (A⁻¹)^k * (A^n * (↑(coeff n (initial F (G^k) p) : ℝ) : ℂ)) := by
  rw [initial_coeff,initial_coeff,Complex.ofReal_sum,mul_sum,mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [power,power,Complex.ofReal_mul]
  linear_combination (A⁻¹)^k*A^n*(↑(coeff i (G^k) : ℝ) : ℂ)*(↑(coeff n (F^i) : ℝ) : ℂ)*cancel_power ha i

private theorem rotated_column (ha : ‖A‖ = 1) (hk : 0 < k) (hp : k ≤ p) (n : ℕ) :
    ‖coeff n (remainder (rotate A koebe) (rotate A inverse) p k)‖ =
      coeff n (remainder koebe inverse p k) := by
  have he := initial_rotated (F := koebe) (G := inverse) (p := p) (n := n) (k := k) ha
  rw [coordinate,koebe_response hk hp] at he
  have ht : (A⁻¹)^k * (A^n * (↑(if n = k then 1 else 0 : ℝ) : ℂ)) =
      (if n = k then 1 else 0 : ℂ) := by
    split
    · subst n
      simpa [mul_comm] using cancel_power ha k
    · simp
  rw [Complex.ofReal_add,Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_neg,
    Complex.ofReal_one,mul_add,mul_add,ht] at he
  have hn := congrArg norm (add_left_cancel he)
  simp only [norm_mul,norm_pow,norm_neg,norm_one,norm_inv,ha,inv_one,one_pow,one_mul,
    Complex.norm_real,Real.norm_eq_abs] at hn
  rw [explicit hk hp,hn,abs_of_nonneg]
  split
  · exact (weight_pos hk hp ‹_›).le
  · exact le_rfl

theorem rotated_controlled (ha : ‖A‖ = 1) (p : ℕ) :
    Controlled (rotate A koebe) (rotate A inverse) p :=
  fun _ hk hp n => (rotated_column ha hk hp n).le

private theorem area_zero {e : Series} (ha : ‖A‖ = 1) (he : Root.Area A e) : e = 0 := by
  ext j
  rw [map_zero,← norm_eq_zero]
  have hs := he (j+1)
  rw [ha,one_pow,sub_self,sum_range_succ] at hs
  have hp : 0 ≤ ∑ i ∈ range j, ‖coeff i e‖ ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  nlinarith only [hs,hp,sq_nonneg ‖coeff j e‖]

theorem extremal_series {f c e : Series} (h₀ : constantCoeff f = 0)
    (hc : c^2 = quotient f) (hr : Root.Hyp c e A) (ha : ‖A‖ = 1) :
    f = rotate A koebe := by
  have he := hr.recip
  rw [area_zero ha hr.area,mul_zero,add_zero] at he
  have hx : embed X = X := PowerSeries.map_X _
  have hm : rescale A (embed (mk 1)) * (1-C A*X) = 1 := by
    have hh := congrArg (rescale A) (congrArg embed (mk_one_mul_one_sub_eq_one ℝ))
    rw [map_mul,map_sub,map_one,hx,map_mul,map_sub,map_one,rescale_X] at hh
    exact hh
  have hv : rescale A (embed (mk 1)) = c := by
    rw [← mul_one (rescale A (embed (mk 1))),← he,← mul_assoc,hm,one_mul]
  have hu : A ≠ 0 := norm_ne_zero_iff.mp (by rw [ha]; exact one_ne_zero)
  rw [rotate,koebe,map_mul,map_pow,hx,map_mul,map_pow,rescale_X,hv,← mul_assoc,
    ← mul_assoc,← map_mul,inv_mul_cancel₀ hu,map_one,one_mul,hc,X_quotient h₀]

theorem extremal_polynomial {f : ℝ → Series} (h : DirectFlow f) (ha : ‖coeff 2 (f 0)‖ = 2)
    (q : Polynomial ℂ) (hq : q.natDegree ≤ p) (hn : p < n) :
    ‖coeff n (q.eval₂ C (f 0))‖ ≤
      ∑ k ∈ Icc 1 p, weight n p k * ‖coeff k (q.eval₂ C (f 0))‖ := by
  have hu : ‖coeff 2 (f 0) / 2‖ = 1 := by norm_num [norm_div,ha]
  obtain ⟨h₀,h₁⟩ := h.normalized le_rfl
  have he := extremal_series h₀ (root_sq h₁) (h.estimates le_rfl) hu
  have hc := rotated_controlled hu p
  rw [← he] at hc
  rw [poly_eq hq]
  exact composition h₀ h₁ hc _ hn

end
end Grinshpan.Linear
