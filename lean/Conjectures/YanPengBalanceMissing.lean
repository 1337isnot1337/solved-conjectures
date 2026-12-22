import Conjectures.YanPengBalanceMin
import Conjectures.YanPengCoreScale
import Conjectures.YanPengSparsePerfection.Lagrange

namespace YanPengSparsePerfection.Turan
open Finset

variable {r q : ℕ} {δ : ℝ} {V : Type} [DecidableEq V]
  {W : Finset V} {P : Graph V} {c : V → Fin q}

theorem choose_tolerance (hr : 3 ≤ r) (hq : r ≤ q) (hd : 0 < δ) :
    ∃ u : ℝ, 0 < u ∧ u ≤ δ ∧
      ((q-1).choose (r-1) : ℝ) * (1/(q:ℝ)+u)^(r-1) ≤ (r:ℝ)*level r q + δ/2 := by
  let f (u : ℝ) := ((q-1).choose (r-1) : ℝ) * (1/(q:ℝ)+u)^(r-1)
  have cont : Continuous f := continuous_const.mul ((continuous_const.add continuous_id).pow _)
  obtain ⟨v,hv,hf⟩ := Metric.continuousAt_iff.mp (cont.continuousAt (x := 0)) (δ/2) (by positivity)
  let u := min δ (v/2)
  have hu : 0 < u := lt_min hd (by positivity)
  have huv : dist u 0 < v := by
    rw [Real.dist_eq,sub_zero,abs_of_pos hu]
    exact lt_of_le_of_lt (min_le_right _ _) (by linarith)
  refine ⟨u,hu,min_le_left _ _,?_⟩
  have near := hf huv
  rw [Real.dist_eq] at near
  have h₀ : f 0 = (r:ℝ)*level r q := by
    unfold f
    rw [add_zero,level_mul (by omega) (by omega)]
  rw [h₀] at near
  change f u ≤ _
  linarith only [(le_abs_self _).trans near.le]

theorem missing_from_parts (hr : 3 ≤ r) {u ζ : ℝ}
    (hu : ((q-1).choose (r-1) : ℝ) * (1/(q:ℝ)+u)^(r-1) ≤ (r:ℝ)*level r q + δ/2)
    (hz : ζ ≤ δ/2) (sub : P ⊆ completeParts r c W)
    (hp : ∀ i, ((part c W i).card:ℝ) ≤ (1/(q:ℝ)+u)*W.card)
    (hmin : MinDegree P W (((r:ℝ)*level r q - ζ)*(W.card:ℝ)^(r-1)))
    (x : V) (hx : x ∈ W) :
    ((star (completeParts r c W) x \ star P x).card:ℝ) ≤ δ*(W.card:ℝ)^(r-1) := by
  have hstar : star P x ⊆ star (completeParts r c W) x :=
    fun e he => mem_filter.mpr ⟨sub (mem_filter.mp he).1,(mem_filter.mp he).2⟩
  have hdeg : (degree (completeParts r c W) x:ℝ) ≤
      ((r:ℝ)*level r q + δ/2)*(W.card:ℝ)^(r-1) := by
    rw [completeParts_degree hx (by omega)]
    simp only [Nat.cast_sum,Nat.cast_prod]
    refine le_trans (product_upper (fun i => (part c W i).card) hp _ _) ?_
    rw [card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin,mul_pow,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hu (by positivity)
  rw [card_sdiff_of_subset hstar,Nat.cast_sub (card_le_card hstar)]
  change (degree (completeParts r c W) x:ℝ) - (degree P x : ℝ) ≤ _
  linarith only [hdeg,hmin x hx,mul_le_mul_of_nonneg_right hz
    (by positivity : 0 ≤ (W.card:ℝ)^(r-1))]

end YanPengSparsePerfection.Turan
