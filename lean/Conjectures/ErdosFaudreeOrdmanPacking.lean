import Conjectures.ErdosFaudreeOrdmanDirected
import Conjectures.ErdosFaudreeOrdmanMatched

/-! Combine the local matching inequality on each coordinate with the
charges for disjoint high neighbors. -/

namespace ErdosFaudreeOrdmanRectangle.Packing
open Finset
open scoped Classical
noncomputable section

variable {I C D : Type} [Fintype I] [Fintype D] {S : C → Finset I}
    {Y L : I → I → ℝ} {x H : I → ℝ} {v : I → D → ℝ} {τ : ℝ}

theorem gram_sum (v : I → D → ℝ) (x : I → ℝ) (Y : I → I → ℝ) :
    (∑ s, bilinear (fun i => x i * v i s) Y (fun i => x i * v i s)) =
      bilinear x (fun i j => Y i j * gram v i j) x := by
  simp only [gram,bilinear,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl fun j _ => sum_congr rfl fun s _ => by ring

theorem Data.coordinates (a : Data S v L H τ) (h : Dual S Y) (hx : ∀ i, 0 < x i) :
    Real.sqrt 2 * bilinear x (fun i j => excess Y i j * gram v i j) x ≤
      bilinear x (fun i j => negative Y i j * gram v i j) x := by
  rw [← gram_sum,← gram_sum,mul_sum]
  refine sum_le_sum fun t _ => h.matched (fun i => mul_nonneg (hx i).le (a.nn i t)) ?_
  intro i j hi hj
  exact a.clique i j t (pos_of_mul_pos_right hi (hx i).le) (pos_of_mul_pos_right hj (hx j).le)

def factor (H : I → ℝ) (i j : I) := if j = i then H i else 2*H i

omit [Fintype D] in
private theorem account (Y : I → I → ℝ) (x H : I → ℝ) :
    ∑ i, expense Y x i * H i =
      bilinear x (fun i j => negative Y i j * factor H i j) x := by
  apply sum_congr rfl
  intro i _
  have he : negative Y i i * x i = ∑ j, if j = i then negative Y i j * x j else 0 := by simp
  rw [expense,he,off,mul_sum,← sum_add_distrib,mul_sum,sum_mul,mul_sum]
  apply sum_congr rfl
  intro j _
  by_cases h : j = i <;> simp [factor,h] <;> ring

theorem Data.reserve (a : Data S v L H τ) (h : Dual S Y) (hx : ∀ i, 0 < x i) :
    bilinear x (fun i j => negative Y i j * gram v i j) x +
      (∑ i, expense Y x i * H i) ≤ bilinear x (negative Y) x := by
  rw [account]
  simp only [bilinear,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rcases (negative_nn Y i j).eq_or_lt with he|hp
  · simp [← he]
  have hm : meet S i j := h.present _ _ (by intro hz; simp [negative,hz] at hp)
  have hc : gram v i j + factor H i j ≤ 1 := by
    by_cases he : j = i
    · subst j
      simpa [factor] using a.diag i
    simpa [factor,he] using a.pair i j (Ne.symm he) hm
  rw [← mul_add,← mul_add,← mul_add]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_right hp.le hc) (hx j).le) (hx i).le

private theorem coverage (a : Data S v L H τ) (h : Dual S Y) (hx : ∀ i, 0 < x i) :
    τ * bilinear x (excess Y) x ≤ bilinear x (fun i j => excess Y i j * gram v i j) x +
      bilinear x (fun i j => excess Y i j * rootPrice L i j) x := by
  simp only [bilinear,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rcases (excess_nn Y i j).eq_or_lt with hz|hp
  · simp [← hz]
  have ne : i ≠ j := by
    intro he
    subst j
    have hu : 2*Y i i-1 ≤ 0 := by linarith [h.diagonal i]
    simp [excess,max_eq_left hu] at hp
  have hc : τ ≤ gram v i j + rootPrice L i j := a.cover i j ne (high_meet h hp)
  have hb := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hc hp.le) (hx j).le) (hx i).le
  linarith only [hb]

/-- The packing inequality has no restriction on the number of labels.
Only the supplied coordinate and price certificates depend on it. -/
theorem Data.bound (a : Data S v L H τ) (h : Dual S Y) (hx : ∀ i, 0 < x i) :
    Real.sqrt 2 * τ * bilinear x (excess Y) x ≤ bilinear x (negative Y) x := by
  have ht := mul_le_mul_of_nonneg_left (coverage a h hx) (Real.sqrt_nonneg 2)
  rw [mul_add,← mul_assoc] at ht
  exact ht.trans ((add_le_add (a.coordinates h hx) (a.directed h hx)).trans (a.reserve h hx))

end
end ErdosFaudreeOrdmanRectangle.Packing
