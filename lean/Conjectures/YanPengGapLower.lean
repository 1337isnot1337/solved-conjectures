import Conjectures.YanPengGapWeights

/-! The cost of the missing edge at an optimum is itself a lower
bound on the gap. This gives an explicit finite error estimate. -/

namespace YanPengSparsePerfection.Gap
open Finset

theorem lower {r q : ℕ} (hr : 3 ≤ r) (hq : r ≤ q) {δ : ℝ} (hd : 0 < δ) (hd' : δ ≤ 1)
    (full : (r:ℝ)*(r-1) + 2*(r.factorial:ℝ) ≤ q)
    (big : 32*(r.factorial:ℝ)/δ^2 ≤ q)
    {e : Finset (Fin q)} (he : e.card = r) :
    (1-r*δ)*(r.factorial:ℝ)/(q:ℝ)^r ≤ dval r q - lagrangian r (deleted r e) := by
  have hq' : 1 ≤ q := by omega
  have hr' : 2 ≤ r := by omega
  have : Nonempty (Fin q) := ⟨⟨0,hq'⟩⟩
  obtain ⟨x,hx,_,opt⟩ := exists_maximizer r (deleted r e)
  have low := weight_lower hr hq' hd big hx (spread hr' hq full he hx opt)
  have hp : (1-δ:ℝ)^r / (q:ℝ)^r ≤ ∏ i ∈ e, x i := by
    rw [← div_pow,← he,← prod_const]
    exact prod_le_prod₀ (fun i _ => div_nonneg (sub_nonneg.mpr hd') (by positivity))
      (fun i _ => low i)
  have hb : (1:ℝ) - r*δ ≤ (1-δ)^r := by
    simpa only [mul_neg,sub_eq_add_neg] using one_add_mul_le_pow (show -2 ≤ -δ by linarith) r
  have hu := (lagPoly_le_lagrangian r (complete r q) hx).trans_eq
    (lagrangian_complete hr' hq')
  calc
    _ = (r.factorial:ℝ)*((1-r*δ)/(q:ℝ)^r) := by ring
    _ ≤ (r.factorial:ℝ) * ∏ i ∈ e, x i :=
      mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right hb (by positivity)).trans hp)
        (by positivity)
    _ ≤ _ := by linarith only [hu,deleted_cost he x,opt]

end YanPengSparsePerfection.Gap
