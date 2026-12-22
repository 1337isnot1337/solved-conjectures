import Conjectures.ErdosFaudreeOrdmanSlack

/-! Combine a coordinate allocation using the matching inequality with
a second allocation of the unspent negative scores. -/

namespace ErdosFaudreeOrdmanRectangle.Allocation
open Finset Packing Matching
open scoped Classical
noncomputable section

variable {I C D : Type} [Fintype I] [Fintype D]
    {S : C → Finset I} {v : I → D → ℝ} {Y : I → I → ℝ} {x : I → ℝ}

structure Coordinates (S : C → Finset I) (v : I → D → ℝ) : Prop where
  nn : ∀ i k, 0 ≤ v i k
  clique : ∀ i j k, 0 < v i k → 0 < v j k → meet S i j
  norm : ∀ i, gram v i i ≤ 1

omit [Fintype I] in
theorem Coordinates.gram_nn (a : Coordinates S v) (i j : I) : 0 ≤ gram v i j :=
  sum_nonneg fun k _ => mul_nonneg (a.nn i k) (a.nn j k)

omit [Fintype I] in
theorem Coordinates.gram_le (a : Coordinates S v) (i j : I) : gram v i j ≤ 1 := by
  have e : 2 * gram v i j ≤ gram v i i + gram v j j := by
    simp only [gram,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun k _ => by nlinarith [sq_nonneg (v i k-v j k)]
  linarith [a.norm i,a.norm j]

def remaining (v : I → D → ℝ) (Y : I → I → ℝ) (i j : I) :=
  (1-gram v i j) * negative Y i j

omit [Fintype I] in
theorem Coordinates.cost (a : Coordinates S v) (h : Dual S Y) : Cost (remaining v Y) where
  sym i j := by
    have e : gram v i j = gram v j i := sum_congr rfl fun _ _ => mul_comm _ _
    simp only [remaining,e,negative,h.sym i j]
  nn i j := mul_nonneg (sub_nonneg.mpr (a.gram_le i j)) (negative_nn _ _ _)

def line (p : ℝ) := max p (1414/1000 - 238/100*(1-p))

omit [Fintype I] in
private theorem line_le (h : Dual S Y) (i j : I) :
    line (max 0 (Y i j)) ≤ max 0 (Y i j) + c * bonus Y i j := by
  have nn := mul_nonneg c_pos.le (bonus_nn Y i j)
  refine max_le (by linarith) ?_
  have hc : 414/1000 ≤ c := by
    unfold c
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),Real.sqrt_nonneg 2]
  rcases le_or_gt (Y i j) 0 with hy|hy
  · rw [max_eq_left hy]
    linarith only [nn]
  rw [max_eq_right hy.le]
  have lower := mul_le_mul_of_nonneg_left
    (show 1-8*c*(1-Y i j) ≤ bonus Y i j from le_max_right _ _) c_pos.le
  have ht : 8*c^2 ≤ 138/100 := by linarith [c_eq]
  linarith only [lower,hc,mul_le_mul_of_nonneg_right ht (sub_nonneg.mpr (h.entry i j))]

theorem Coordinates.first (a : Coordinates S v) (h : Dual S Y) (hx : ∀ i, 0 ≤ x i) :
    bilinear x (fun i j => line (max 0 (Y i j)) * gram v i j) x ≤
      bilinear x (fun i j => negative Y i j * gram v i j) x := by
  rw [← gram_sum,← gram_sum]
  refine sum_le_sum fun k _ => ?_
  let z (i : I) := x i * v i k
  have hz (i : I) : 0 ≤ z i := mul_nonneg (hx i) (a.nn i k)
  have hm := h.matched_strong hz (fun i j hi hj =>
    a.clique i j k (pos_of_mul_pos_right hi (hx i)) (pos_of_mul_pos_right hj (hx j)))
  apply le_trans _ hm
  change bilinear z _ z ≤ _
  simp only [bilinear,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  linarith only [mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (line_le h i j) (hz j)) (hz i)]

def need (v : I → D → ℝ) (Y : I → I → ℝ) (K : ℝ) (i j : I) :=
  max 0 (Y i j) - line (max 0 (Y i j)) * gram v i j - K * cut Y i j

theorem Coordinates.bound {K : ℝ} {B : I → I → ℝ} (a : Coordinates S v)
    (h : Dual S Y) (hx : ∀ i, 0 ≤ x i) (sx : ∑ i, x i = 1) (hk : 0 ≤ K)
    (hb : ∀ i, Budget (remaining v Y) (B i))
    (ht : ∀ i j, 0 < need v Y K i j → need v Y K i j ^ 2 ≤ B i j * B j i) :
    bilinear x Y x / 2 ≤ K/4 := by
  have hu : bilinear x (cut Y) x ≤ 1/2 :=
    capped (fun _ _ => le_min zero_le_one (mul_nonneg (by norm_num) (le_max_left _ _)))
      (fun _ _ => min_le_left _ _) (fun i j => by simp only [cut,h.sym i j])
      (fun i => by simp [cut,max_eq_left (h.diagonal i)]) h.clique_cap hx sx
  have hh := add_le_add (a.first h hx) ((a.cost h).aggregate hx hb ht)
  have eq : bilinear x Y x - K * bilinear x (cut Y) x =
      (bilinear x (fun i j => line (max 0 (Y i j)) * gram v i j) x +
        bilinear x (need v Y K) x) -
      (bilinear x (fun i j => negative Y i j * gram v i j) x +
        bilinear x (remaining v Y) x) := by
    simp only [bilinear,mul_sum,← sum_add_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold need remaining negative
    rcases le_total (Y i j) 0 with he|he
    · rw [max_eq_left he,max_eq_right (neg_nonneg.mpr he)]
      ring
    rw [max_eq_right he,max_eq_left (neg_nonpos.mpr he)]
    ring
  linarith only [eq,hh,mul_le_mul_of_nonneg_left hu hk]

end
end ErdosFaudreeOrdmanRectangle.Allocation
