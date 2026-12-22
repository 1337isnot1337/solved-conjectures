import Conjectures.YanPengGapSpread

/-! For r at least three the squared spread is o(q⁻²). Summing the
pointwise comparisons against the unit total weight places every
coordinate above (1−δ)/q. -/

namespace YanPengSparsePerfection.Gap
open Finset

variable {r q : ℕ} {x : Fin q → ℝ} {δ : ℝ}

theorem close (hr : 3 ≤ r) (hq : 1 ≤ q) (hd : 0 < δ)
    (big : 32*(r.factorial:ℝ)/δ^2 ≤ q)
    {u v : ℝ} (h : (u-v)^2 ≤ 32*((r.factorial:ℝ)/(q:ℝ)^r)) :
    u ≤ v + δ/q := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast hq
  have hp' : (1:ℝ) ≤ q := by exact_mod_cast hq
  have hpow := pow_le_pow_right₀ hp' hr
  have h₁ : 32*((r.factorial:ℝ)/(q:ℝ)^r) ≤ 32*((r.factorial:ℝ)/(q:ℝ)^3) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity)
      (by positivity) hpow) (by positivity)
  have h₂ : 32*((r.factorial:ℝ)/(q:ℝ)^3) ≤ (δ/q)^2 := by
    rw [div_le_iff₀ (by positivity)] at big
    field_simp
    linarith only [big]
  have h₃ := (h.trans h₁).trans h₂
  nlinarith only [h₃,show 0 < δ/(q:ℝ) by positivity]

theorem weight_lower (hr : 3 ≤ r) (hq : 1 ≤ q) (hd : 0 < δ)
    (big : 32*(r.factorial:ℝ)/δ^2 ≤ q)
    (hx : x ∈ simplex (Fin q))
    (diff : ∀ i j, (x i - x j)^2 ≤ 32*((r.factorial:ℝ)/(q:ℝ)^r))
    (i : Fin q) : (1-δ)/q ≤ x i := by
  have hp : 0 < (q:ℝ) := by exact_mod_cast hq
  have ht : ∑ j, x j ≤ ∑ _ : Fin q, (x i + δ/q) :=
    sum_le_sum fun j _ => close hr hq hd big (diff j i)
  rw [hx.2,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_add,
    mul_div_cancel₀ _ hp.ne'] at ht
  rw [div_le_iff₀ hp]
  linarith only [ht]

end YanPengSparsePerfection.Gap
