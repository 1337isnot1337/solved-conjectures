import Conjectures.ErdosFaudreeOrdmanPaths
import Mathlib.Analysis.Real.Sqrt

/-! Bound the profile score directly at the optimizing slope. A scalar
inequality gives the desired linear bound in the weighted number of
paths, without a separate optimization over edge densities. -/

namespace ErdosFaudreeOrdmanRectangle
open Finset
noncomputable section

/-- The three terms are equal at a = b = 3. -/
theorem tangent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    27 ≤ a*b + 27/a + 27/b := by
  let s := Real.sqrt (a*b)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have he : s^2 = a*b := Real.sq_sqrt (by positivity)
  have hm : 2*s ≤ a+b := by nlinarith [sq_nonneg (a-b)]
  have h : 0 ≤ s*(s-3)^2*(s+6) := by positivity
  have aux : 27 * (a*b) ≤ (a*b)^2 + 27*b + 27*a := by
    rw [← he]
    linarith
  apply le_of_mul_le_mul_right _ (mul_pos ha hb)
  convert aux using 1
  field_simp

variable {I : Type*} [Fintype I]

private theorem charge (P : I → I → ℝ) (sym : ∀ i j, P i j = P j i)
    (hp : ∀ i j, 0 ≤ P i j) (a : I → ℝ) (ha : ∀ i j, 0 < P i j → 0 < a i) :
    27 * (∑ i, ∑ j, P i j) ≤ (∑ i, ∑ j, P i j * (a i * a j)) +
      54 * ∑ i, (∑ j, P i j) / a i := by
  have other : (∑ i, ∑ j, P i j / a j) = ∑ i, (∑ j, P i j) / a i := by
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_div]
    exact sum_congr rfl fun i _ => by rw [sym i j]
  have main : 27 * (∑ i, ∑ j, P i j) ≤ (∑ i, ∑ j, P i j * (a i * a j)) +
      27 * (∑ i, ∑ j, P i j / a i) + 27 * (∑ i, ∑ j, P i j / a j) := by
    simp only [mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rcases (hp i j).eq_or_lt with hz|hz
    · simp [← hz]
    have hh := mul_le_mul_of_nonneg_left
      (tangent (ha i j hz) (ha j i (by rw [sym j i]; exact hz))) hz.le
    simp only [div_eq_mul_inv] at hh ⊢
    linarith
  rw [other] at main
  simp_rw [← sum_div] at main
  linarith

/-- For an active type i put dᵢ = ∑ⱼ Wᵢⱼ xⱼ. The row charge is xᵢ nᵢ
when dᵢ is positive and zero otherwise. -/
theorem score_bound {x n : I → ℝ} {W : I → I → ℝ}
    (hx : ∀ i, 0 ≤ x i) (hn : ∀ i, 0 ≤ n i) (hw : ∀ i j, 0 ≤ W i j)
    (sym : ∀ i j, W i j = W j i)
    (support : ∀ i, 0 < mass W x i → 0 < n i)
    {F : ℝ} (cap : F ≤ 1/8 + bilinear x W x / 4 - (∑ i, x i * n i)/2) :
    F ≤ 1/8 + bilinear (weight x n (mass W x)) W (weight x n (mass W x)) / 108 := by
  let P := fun i j => x i * (x j * W i j)
  let a := fun i => mass W x i / n i
  have hp (i j : I) : 0 ≤ P i j := mul_nonneg (hx i) (mul_nonneg (hx j) (hw i j))
  have refl (i j : I) : P i j = P j i := by unfold P; rw [sym i j]; ring
  have row (i : I) : (∑ j, P i j) = x i * mass W x i := by
    unfold P mass
    rw [← mul_sum]
    congr 1
    exact sum_congr rfl fun j _ => mul_comm _ _
  have pos (i j : I) (h : 0 < P i j) : 0 < a i := by
    have hi : 0 < ∑ t, P i t := h.trans_le (single_le_sum (fun t _ => hp i t) (mem_univ j))
    rw [row] at hi
    have hd := pos_of_mul_pos_right hi (hx i)
    exact div_pos hd (support i hd)
  have upper : (∑ i, (∑ j, P i j) / a i) ≤ ∑ i, x i * n i := by
    refine sum_le_sum fun i _ => ?_
    rw [row]
    unfold a
    by_cases hz : mass W x i = 0
    · simpa [hz] using mul_nonneg (hx i) (hn i)
    · rw [div_div_eq_mul_div]
      exact le_of_eq (by field_simp)
  have eq : (∑ i, ∑ j, P i j * (a i * a j)) =
      bilinear (weight x n (mass W x)) W (weight x n (mass W x)) := by
    unfold bilinear weight P a
    simp only [mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  have h := charge P refl hp a pos
  rw [eq] at h
  have tot : (∑ i, ∑ j, P i j) = bilinear x W x := by simp only [bilinear,P,mul_sum]
  rw [tot] at h
  linarith

theorem many_covers {q F T : ℝ} (hq : 10 ≤ q) (hF : F ≤ 1/8 + T/108)
    (hT : T ≤ q/2) : F < q/56 := by linarith

theorem overlap {q F T : ℝ} (hq : 9 ≤ q) (hF : F ≤ 1/8 + T/108)
    (hT : T ≤ 2*q/5) : F < q/56 := by linarith

end
end ErdosFaudreeOrdmanRectangle
