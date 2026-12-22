import Conjectures.CliqueFreePackingSharpGroupCenter

/-! For the upward fluctuation bound (9), replace all multipliers in
the neighboring sum by capped ones whenever the tests at i pass.
When a test fails, the prefactor vanishes. This permits an unconditional
variance calculation with independent capped variables. -/

namespace CliqueFreePacking.Sharp.Multiplier
open Finset Drift
noncomputable section

variable {S I : Type} [Fintype S] [DecidableEq I] {R p α β ε U g : ℝ}
    (D : Multiplier S R p α β ε U) {N : I → Finset I} {x : I → ℝ}
    {F : Finset (Finset I)} {i j : I}

private theorem Z_add (h : Groups N x p g F) (j : I) (σ : ↥F → S) :
    D.Z F j σ = 1 + ∑ a : ↥F, if j ∈ a.val then D.value (σ a)-1 else 0 := by
  by_cases hj : j ∈ covered F
  · obtain ⟨A,ha,hk⟩ := mem_covered.mp hj
    let a : ↥F := ⟨A,ha⟩
    rw [D.Z_mem h a hk,sum_eq_single a]
    · rw [ite_eq_left hk]
      ring
    · intro b _ hn
      exact ite_eq_right fun hb => hn (Subtype.ext (h.unique b.property a.property hb hk))
    simp
  rw [D.Z_out hj,sum_eq_zero (fun a _ =>
    ite_eq_right fun ha => hj (subset_covered a.property ha)),add_zero]

private theorem neighbor_bound (h : Groups N x p g F) (hx : ∀ i, 0 ≤ x i)
    (hr : ∀ i, mass x (N i) ≤ R) (hu : 1 ≤ U) (i : I) (σ : ↥F → S)
    (hs : ∀ a : ↥F, load N x i a.val * D.value (σ a) ≤ R) :
    (∑ j ∈ N i, x j * D.M N x F j σ) ≤ mass x (N i) + D.shock N x F i σ := by
  refine (sum_le_sum (s:=N i) fun j _ =>
    mul_le_mul_of_nonneg_left (D.M_bounds h hu j σ).2 (hx j)).trans ?_
  simp only [D.Z_add h,mul_add,mul_one,sum_add_distrib]
  rw [weighted_load N x F i (fun a => D.value (σ a)-1)]
  apply add_le_add le_rfl
  refine sum_le_sum fun a _ => ?_
  have hl := load_nonneg (N:=N) hx i a.val
  have ht := (load_le (N:=N) hx i a.val).trans (hr i)
  exact mul_le_mul_of_nonneg_left (sub_le_sub (D.dominates _ hl ht _ (hs a))
    (D.cap_mean _ hl ht)) hl

private theorem penalty_le (R₀ h y : ℝ) :
    penalty R₀ (h+y) ≤ penalty R₀ h + 2 * max (h-R₀) 0 * y + y^2 := by
  rw [penalty,penalty]
  rcases le_total 0 (h-R₀) with hm|hm
  · rw [max_eq_left hm]
    rcases le_total 0 (h+y-R₀) with hp|hp
    · rw [max_eq_left hp]
      exact le_of_eq (by ring)
    rw [max_eq_right hp]
    linarith only [sq_nonneg (h-R₀+y)]
  rw [max_eq_right hm]
  rcases le_total 0 (h+y-R₀) with hp|hp
  · rw [max_eq_left hp]
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero,zero_mul,zero_add]
    exact pow_le_pow_left₀ hp (by linarith only [hm]) _
  rw [max_eq_right hp]
  linarith only [sq_nonneg y]

private theorem upward_point (h : Groups N x p g F) (hx : ∀ i, 0 ≤ x i)
    (hr : ∀ i, mass x (N i) ≤ R) (hu : 1 ≤ U) (i : I) (R₀ : ℝ) (σ : ↥F → S) :
    D.M N x F i σ * penalty R₀ (∑ j ∈ N i, x j * D.M N x F j σ) ≤
      D.Z F i σ * penalty R₀ (mass x (N i) + D.shock N x F i σ) := by
  have hn := (D.Z_bounds h hu i σ).1
  rw [D.factor]
  split
  next hs =>
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_max_right _ _)
      (max_le_max (sub_le_sub (D.neighbor_bound h hx hr hu i σ hs) (le_refl R₀)) le_rfl) 2) hn
  rw [zero_mul]
  exact mul_nonneg hn (sq_nonneg _)

theorem upward (h : Groups N x p g F) (tri : ∀ i j k, j ∈ N i → k ∈ N i → k ∉ N j)
    (hx : ∀ i, 0 ≤ x i) (hr : ∀ i, mass x (N i) ≤ R)
    (hu : 1 ≤ U) (hb : 0 ≤ β) (he : 0 ≤ ε) (i : I) (R₀ : ℝ) :
    mean (groupLaw D.prob)
      (fun σ => D.M N x F i σ * penalty R₀ (∑ j ∈ N i, x j * D.M N x F j σ)) ≤
      penalty R₀ (mass x (N i)) + 10*α*R*D.payment N x F i + 10*β*ε*R^2 := by
  let f (σ : ↥F → S) := penalty R₀ (mass x (N i) + D.shock N x F i σ)
  have hf := D.Z_unrelated h i f (fun σ τ hs => by unfold f; rw [D.shock_reads h tri i σ τ hs])
  refine (expect_le _ (groupLaw_nonneg D.nn) (D.upward_point h hx hr hu i R₀)).trans
    (hf.trans_le ?_)
  refine (expect_le _ (groupLaw_nonneg D.nn) (fun σ =>
    penalty_le R₀ (mass x (N i)) (D.shock N x F i σ))).trans ?_
  rw [expect_plus,expect_plus,expect_const _ (groupLaw_sum D.total),expect_scale,
    D.shock_mean,mul_zero,add_zero,add_assoc]
  exact add_le_add le_rfl (D.shock_square h hx hr hb he i)

end
end CliqueFreePacking.Sharp.Multiplier
