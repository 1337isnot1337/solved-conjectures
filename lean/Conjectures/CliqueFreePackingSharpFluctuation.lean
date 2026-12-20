import Conjectures.CliqueFreePackingSharpCovariance

/-! Separate the influence of each flag on common conflict neighbors
from its influence through the two resources on its own board. -/

namespace CliqueFreePacking.Sharp
open Finset Sampling Drift
open scoped Classical
noncomputable section

variable {B V : Type} [Fintype B] [Fintype V] [DecidableEq B] [DecidableEq V] {k : ℕ}
    {N : Cell B k V → Finset (Cell B k V)} {q : Cell B k V → ℝ}
    {D : B → Board k V} {θ : ℝ} {i j l : Cell B k V}


private def axes (D : B → Board k V) (j : Cell B k V) := rowSet D j ∪ colSet D j

private theorem axes_rate (h : Rare N q D θ) (j : Cell B k V) :
    ∑ z ∈ axes D j, q z ≤ 2*θ := by
  have a : ∑ z ∈ rowSet D j, q z ≤ θ := h.rate _ (.inl (row j))
  have b : ∑ z ∈ colSet D j, q z ≤ θ := h.rate _ (.inr (col j))
  have e := add_le_add a b
  rw [← sum_union_inter] at e
  have hp : 0 ≤ ∑ z ∈ rowSet D j ∩ colSet D j, q z := sum_nonneg fun _ _ => h.nonneg _
  unfold axes
  linarith only [hp,e]

private theorem axes_board (h : l ∈ axes D j) : l.1 = j.1 := by
  rcases mem_union.mp h with a|b
  · exact (supported_iff.mp (row_subset _ _ a)).1
  · exact (supported_iff.mp (col_subset _ _ b)).1

private theorem axes_square (hn : Neighbors N D) (i z : Cell B k V) (y : Cell B k V → ℝ) :
    (∑ j ∈ N i, if z ∈ axes D j then y j else 0)^2 =
      ∑ j ∈ N i, if z ∈ axes D j then (y j)^2 else 0 := by
  by_cases e : ∃ j ∈ N i, z ∈ axes D j
  · obtain ⟨j,hj,hz⟩ := e
    have hu (l : Cell B k V) (hl : l ∈ N i) (hne : l ≠ j) : z ∉ axes D l :=
      fun he => hne (hn.unique i l j hl hj ((axes_board he).symm.trans (axes_board hz)))
    rw [sum_eq_single_of_mem j hj (fun l hl hne => ite_eq_right (hu l hl hne)),
      sum_eq_single_of_mem j hj (fun l hl hne => ite_eq_right (hu l hl hne)),ite_eq_left hz,ite_eq_left hz]
  have h0 (j : Cell B k V) (hj : j ∈ N i) : z ∉ axes D j := fun h => e ⟨j,hj,h⟩
  rw [sum_eq_zero (fun j hj => ite_eq_right (h0 j hj)),sum_eq_zero (fun j hj => ite_eq_right (h0 j hj))]
  norm_num

private theorem axes_total (h : Rare N q D θ) (hn : Neighbors N D)
    (i : Cell B k V) (y : Cell B k V → ℝ) :
    (∑ z, q z * (∑ j ∈ N i, if z ∈ axes D j then y j else 0)^2) ≤
      2*θ*(∑ j ∈ N i, (y j)^2) := by
  simp only [axes_square hn,mul_sum]
  rw [sum_comm]
  refine sum_le_sum fun j _ => ?_
  simp only [mul_ite,mul_zero,← sum_filter,filter_mem_eq_inter,univ_inter,← sum_mul]
  exact mul_le_mul_of_nonneg_right (axes_rate h j) (sq_nonneg _)

private theorem two_sources (hn : Neighbors N D) (i z : Cell B k V)
    {y : Cell B k V → ℝ} (hy : ∀ j, 0 ≤ y j) :
    (∑ j ∈ N i, if z ∈ flagSet N D j then y j else 0)^2 ≤
      2*(mass y (N i ∩ N z))^2 + 2*(∑ j ∈ N i, if z ∈ axes D j then y j else 0)^2 := by
  have e : N i ∩ N z = (N i).filter (fun j => j ∈ N z) := by ext; simp
  have a : (∑ j ∈ N i, if z ∈ flagSet N D j then y j else 0) ≤
      mass y (N i ∩ N z) + ∑ j ∈ N i, if z ∈ axes D j then y j else 0 := by
    rw [mass,e,sum_filter,← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    have b : z ∈ flagSet N D j ↔ j ∈ N z ∨ z ∈ axes D j := by
      simp only [flagSet,axes,mem_union,or_assoc]
      exact or_congr ⟨hn.symm j z,hn.symm z j⟩ Iff.rfl
    by_cases c : j ∈ N z <;> by_cases d : z ∈ axes D j <;> simp [b,c,d,hy]
  have nn : 0 ≤ ∑ j ∈ N i, if z ∈ flagSet N D j then y j else 0 :=
    sum_nonneg fun j _ => ite_nonneg (hy j) le_rfl
  have quad (x y : ℝ) : (x+y)^2 ≤ 2*x^2+2*y^2 := by nlinarith [sq_nonneg (x-y)]
  exact (pow_le_pow_left₀ nn a 2).trans (quad _ _)

theorem Rare.fluctuation (h : Rare N q D θ) (hn : Neighbors N D) (i : Cell B k V)
    {y : Cell B k V → ℝ} (hy : ∀ j, 0 ≤ y j) :
    mean (law q) (fun ω => (flaggedLoad N q D y i ω - mass y (N i))^2) ≤
      16*θ^2*(mass y (N i))^2 + 8*(∑ z, q z * (mass y (N i ∩ N z))^2) +
      16*θ*(∑ j ∈ N i, (y j)^2) := by
  have e := sum_le_sum (s:=univ) fun z _ =>
    mul_le_mul_of_nonneg_left (two_sources hn i z hy) (h.nonneg z)
  have eq (x y : ℝ) : x * (2*y) = 2*(x*y) := mul_left_comm _ _ _
  simp only [mul_add,eq,sum_add_distrib,← mul_sum] at e
  linarith only [h.flag_deviation hn i hy,e,axes_total h hn i y]
end
end CliqueFreePacking.Sharp
