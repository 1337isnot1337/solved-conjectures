import Conjectures.CliqueFreePackingSharpGroupPairs

/-! Budget and second moment in (8). Dropping the tests leaves the
endpoint independent of each neighboring multiplier. A weighted square
inequality avoids requiring independence among neighbors. -/

namespace CliqueFreePacking.Sharp.Multiplier
open Finset Drift
noncomputable section

variable {S I : Type} [Fintype S] [DecidableEq I] {R p α β ε U g : ℝ}
    (D : Multiplier S R p α β ε U) {N : I → Finset I} {x : I → ℝ}
    {F : Finset (Finset I)} {i j : I}

theorem updated (h : Groups N x p g F) (hu : 1 ≤ U) (i : I) :
    mean (groupLaw D.prob) (fun σ => D.M N x F i σ * D.markAt F i σ) ≤
      β * (if i ∈ covered F then 1 else 0) := by
  rw [← D.Z_update h i]
  exact expect_le _ (groupLaw_nonneg D.nn) fun σ =>
    mul_le_mul_of_nonneg_right (D.M_bounds h hu i σ).2
      (by rcases D.mark_cases h i σ with h|h <;> simp [h])

theorem budget (h : Groups N x p g F) (tri : ∀ i j k, j ∈ N i → k ∈ N i → k ∉ N j)
    (hu : 1 ≤ U) (hj : j ∈ N i) (m : ℝ) (hm : 1 ≤ m) :
    mean (groupLaw D.prob) (fun σ => D.M N x F i σ * D.M N x F j σ * (m-D.markAt F j σ)) ≤
      m - β * (if j ∈ covered F then 1 else 0) := by
  let f (σ : ↥F → S) := m * D.Z F j σ - D.Z F j σ * D.markAt F j σ
  have he : mean (groupLaw D.prob) (fun σ => D.Z F i σ * f σ) = mean (groupLaw D.prob) f := by
    refine D.Z_unrelated h i f ?_
    intro σ τ hs
    have ht (a : ↥F) (ha : j ∈ a.val) := hs a fun hb => h.free tri a.property hb ha hj
    unfold f
    rw [D.member j σ τ fun a ha => ht a (mem_memberOf.mp ha)]
    have eq : D.markAt F j σ = D.markAt F j τ := by
      refine sum_congr rfl fun a _ => ?_
      by_cases ha : j ∈ a.val
      · rw [ht a ha]
      simp [ha]
    rw [eq]
  have ef : mean (groupLaw D.prob) f = m - β * (if j ∈ covered F then 1 else 0) := by
    unfold f
    rw [expect_sub,expect_scale,D.Z_mean h,mul_one,D.Z_update h]
  rw [← ef,← he]
  refine expect_le _ (groupLaw_nonneg D.nn) fun σ => ?_
  have hp : 0 ≤ m-D.markAt F j σ := by
    rcases D.mark_cases h j σ with h'|h' <;> rw [h'] <;> linarith
  have hc := mul_le_mul_of_nonneg_right
    (mul_le_mul (D.M_bounds h hu i σ).2 (D.M_bounds h hu j σ).2
      (D.M_bounds h hu j σ).1 (D.Z_bounds h hu i σ).1) hp
  exact hc.trans_eq (by unfold f; ring)

private theorem Z_second (h : Groups N x p g F) (j : I) :
    mean (groupLaw D.prob) (fun σ => D.Z F j σ ^ 2) ≤ 2 := by
  by_cases hj : j ∈ covered F
  · obtain ⟨A,ha,hk⟩ := mem_covered.mp hj
    simp only [D.Z_mem h ⟨A,ha⟩ hk]
    exact (groupLaw_at D.total (⟨A,ha⟩ : ↥F) (fun s => D.value s ^ 2)).trans_le D.second
  simp only [D.Z_out hj,one_pow,expect_const _ (groupLaw_sum D.total)]
  norm_num

private theorem square_pair (h : Groups N x p g F)
    (tri : ∀ i j k, j ∈ N i → k ∈ N i → k ∉ N j) (hu : 1 ≤ U) (hj : j ∈ N i) :
    mean (groupLaw D.prob) (fun σ => D.M N x F i σ * D.M N x F j σ ^ 2) ≤ 2 := by
  have he := D.Z_unrelated h i (fun σ => D.Z F j σ ^ 2) (fun σ τ hs => by
    rw [D.member j σ τ fun a ha => hs a fun hb =>
      h.free tri a.property hb (mem_memberOf.mp ha) hj])
  refine (expect_le _ (groupLaw_nonneg D.nn) ?_).trans (he.trans_le (D.Z_second h j))
  intro σ
  exact mul_le_mul (D.M_bounds h hu i σ).2 (pow_le_pow_left₀ (D.M_bounds h hu j σ).1
    (D.M_bounds h hu j σ).2 _) (sq_nonneg _) (D.Z_bounds h hu i σ).1

omit [DecidableEq I] in
private theorem weighted_square (hx : ∀ i, 0 ≤ x i) (J : Finset I) (v : I → ℝ) :
    (∑ j ∈ J, x j * v j)^2 ≤ mass x J * ∑ j ∈ J, x j * (v j)^2 := by
  have h : 2*(∑ j ∈ J, x j * v j)^2 ≤
      mass x J * (∑ j ∈ J, x j * (v j)^2) + (∑ j ∈ J, x j * (v j)^2) * mass x J := by
    rw [mass,pow_two,sum_mul_sum,sum_mul_sum,sum_mul_sum,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun k _ => ?_
    linarith only [mul_nonneg (mul_nonneg (hx j) (hx k)) (sq_nonneg (v j-v k))]
  linarith only [h]

theorem square (h : Groups N x p g F) (tri : ∀ i j k, j ∈ N i → k ∈ N i → k ∉ N j)
    (hx : ∀ i, 0 ≤ x i) (hu : 1 ≤ U) (i : I) (J : Finset I) (hj : J ⊆ N i) :
    mean (groupLaw D.prob) (fun σ => D.M N x F i σ * (∑ j ∈ J, x j * D.M N x F j σ)^2) ≤
      2 * mass x J ^ 2 := by
  let f j (σ : ↥F → S) := D.M N x F i σ * D.M N x F j σ ^ 2
  have e (σ : ↥F → S) : D.M N x F i σ * (∑ j ∈ J, x j * D.M N x F j σ)^2 ≤
      mass x J * ∑ j ∈ J, x j * f j σ := by
    refine (mul_le_mul_of_nonneg_left (weighted_square hx J fun j => D.M N x F j σ)
      (D.M_bounds h hu i σ).1).trans_eq ?_
    simp only [f,mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  refine (expect_le _ (groupLaw_nonneg D.nn) e).trans ?_
  rw [expect_scale,expect_tally _ J x f]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum (s:=J) fun j h' =>
    mul_le_mul_of_nonneg_left (D.square_pair h tri hu (hj h')) (hx j))
      (mass_nonneg hx J)).trans_eq ?_
  rw [← sum_mul,mass]
  ring

end
end CliqueFreePacking.Sharp.Multiplier
