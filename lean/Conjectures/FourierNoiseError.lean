import Conjectures.FourierNoiseBasic
import Conjectures.FourierVariationPinsker

/-! Total variation via bounded observations. -/

namespace FourierDim.Info
open Finset
noncomputable section

variable {X : Type} [Fintype X] {p q f : X → ℝ} {δ : ℝ}

theorem av_bound (p q : X → ℝ) (hf : ∀ i, |f i| ≤ 1) :
    |av p f - av q f| ≤ 2 * tv p q := by
  unfold av tv
  rw [← sum_sub_distrib, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← sub_mul,abs_mul]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (hf i) (abs_nonneg (p i-q i))

theorem tv_test (h : ∀ g : X → ℝ, (∀ i, |g i| ≤ 1) → av p g - av q g ≤ 2*δ) :
    tv p q ≤ δ := by
  let g (i : X) : ℝ := if q i ≤ p i then 1 else -1
  have he i : p i * g i - q i * g i = |p i - q i| := by
    rw [← sub_mul]
    unfold g
    split
    · rename_i e
      rw [abs_of_nonneg (sub_nonneg.mpr e),mul_one]
    · rename_i e
      rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge e)),mul_neg_one]
  have b := h g (fun i => by unfold g; split <;> norm_num)
  unfold av at b
  rw [← sum_sub_distrib] at b
  simp only [he] at b
  unfold tv
  linarith

theorem av_error (hp : Law p) (h : ∀ i, |f i - q i| ≤ δ) :
    |av p f - av p q| ≤ δ := by
  unfold av
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ i, p i * δ := sum_le_sum fun i _ => by
      rw [← mul_sub,abs_mul,abs_of_nonneg (hp.nn i)]
      exact mul_le_mul_of_nonneg_left (h i) (hp.nn i)
    _ = δ := by rw [← sum_mul,hp.mass,one_mul]

theorem av_abs (hp : Law p) (hf : ∀ i, |f i| ≤ 1) : |av p f| ≤ 1 := by
  simpa only [av,mul_zero,sum_const_zero,sub_zero] using
    (av_error (q:=fun _ => 0) hp (fun i => by simpa using hf i))

end
end FourierDim.Info
