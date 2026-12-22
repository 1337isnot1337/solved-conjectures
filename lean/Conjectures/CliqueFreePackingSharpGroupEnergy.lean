import Conjectures.CliqueFreePackingSharpGroupPairs

/-! Summing the two losses counts each group load once on the first
side. On the second side, every grouped cell has heavy neighbors of
total old weight at least g. -/

namespace CliqueFreePacking.Sharp.Multiplier
open Finset Drift
noncomputable section

variable {S I : Type} [Fintype S] [DecidableEq I] {R p α β ε U g : ℝ}
    (D : Multiplier S R p α β ε U) {N : I → Finset I} {x : I → ℝ}
    {F : Finset (Finset I)} {i j : I}

theorem weighted_load (N : I → Finset I) (x : I → ℝ) (F : Finset (Finset I)) (i : I)
    (f : ↥F → ℝ) :
    (∑ j ∈ N i, x j * ∑ a : ↥F, if j ∈ a.val then f a else 0) =
      ∑ a : ↥F, load N x i a.val * f a := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [show load N x i a.val = ∑ j ∈ N i, if j ∈ a.val then x j else 0 by
    rw [← sum_filter,load,mass]; congr 1,sum_mul]
  simp [mul_ite,ite_mul]

theorem payment_nn (hx : ∀ i, 0 ≤ x i) (hb : 0 ≤ β) (i : I) :
    0 ≤ D.payment N x F i :=
  mul_nonneg hb (sum_nonneg fun _ _ => mul_nonneg (load_nonneg hx _ _) (D.losses _).1)

private theorem incoming (N : I → Finset I) (x : I → ℝ) (F : Finset (Finset I)) (i : I) :
    (∑ j ∈ N i, x j * (β * D.loss N x F j i)) = D.payment N x F i := by
  rw [payment,← weighted_load]
  simp only [loss,mul_sum,mul_left_comm (x _) β]

private theorem outgoing (h : Groups N x p g F) (hx : ∀ i, 0 ≤ x i) (hb : 0 ≤ β) (i : I) :
    β*g*(if i ∈ covered F then 1 else 0) ≤ ∑ j ∈ N i, x j * (β * D.loss N x F i j) := by
  by_cases hi : i ∈ covered F
  · obtain ⟨A,ha,hj⟩ := mem_covered.mp hi
    rw [ite_eq_left hi,mul_one]
    apply (mul_le_mul_of_nonneg_left ((h.eligible A ha).reward i hj) hb).trans
    rw [mass,sum_filter,mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [D.loss_mem h ⟨A,ha⟩ hj]
    split
    next hl =>
      rw [D.heavy _ hl,mul_one,mul_comm]
    rw [mul_zero]
    exact mul_nonneg (hx j) (mul_nonneg hb (D.losses _).1)
  rw [ite_eq_right hi,mul_zero]
  exact sum_nonneg fun j _ => mul_nonneg (hx j) (mul_nonneg hb (D.loss_bounds h i j).1)

theorem pressure (h : Groups N x p g F) (tri : ∀ i j k, j ∈ N i → k ∈ N i → k ∉ N j)
    (hx : ∀ i, 0 ≤ x i) (hr : ∀ i, mass x (N i) ≤ R)
    (hu : 1 ≤ U) (hb : 0 ≤ β) (hs : β ≤ 1) (i : I) :
    (∑ j ∈ N i, x j * mean (groupLaw D.prob) (fun σ => D.M N x F i σ * D.M N x F j σ)) ≤
      mass x (N i) - (D.payment N x F i + β*g*(if i ∈ covered F then 1 else 0))/2 := by
  refine (sum_le_sum (s:=N i) fun j hj => mul_le_mul_of_nonneg_left
    (D.pair_loss h tri hx hr hu hb hs hj) (hx j)).trans ?_
  simp only [mul_sub,mul_one,← mul_div_assoc,mul_add,sum_sub_distrib,← sum_div,
    sum_add_distrib,D.incoming]
  unfold mass
  linarith only [D.outgoing h hx hb i]

theorem pair (h : Groups N x p g F) (tri : ∀ i j k, j ∈ N i → k ∈ N i → k ∉ N j)
    (hx : ∀ i, 0 ≤ x i) (hr : ∀ i, mass x (N i) ≤ R)
    (hu : 1 ≤ U) (hb : 0 ≤ β) (hs : β ≤ 1) (hj : j ∈ N i) :
    mean (groupLaw D.prob) (fun σ => D.M N x F i σ * D.M N x F j σ) ≤ 1 := by
  refine (D.pair_loss h tri hx hr hu hb hs hj).trans (sub_le_self _ ?_)
  exact div_nonneg (add_nonneg (mul_nonneg hb (D.loss_bounds h j i).1)
    (mul_nonneg hb (D.loss_bounds h i j).1)) (by norm_num)

end
end CliqueFreePacking.Sharp.Multiplier
