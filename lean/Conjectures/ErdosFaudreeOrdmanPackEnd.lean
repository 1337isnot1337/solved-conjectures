import Conjectures.ErdosFaudreeOrdmanPacking

/-! The packing certificates imply strict bounds with seven or eight
covering cliques. Continuity of the homogeneous estimate allows missing
types, including the empty mask. -/

namespace ErdosFaudreeOrdmanRectangle.Packing
open Finset
open scoped Classical
noncomputable section

variable {I C D : Type} [Fintype I] {S : C → Finset I} {Y L : I → I → ℝ}
    {H x : I → ℝ} {v : I → D → ℝ} {τ : ℝ}

theorem Data.bound_nonnegative [Fintype D] (a : Data S v L H τ) (h : Dual S Y)
    (hx : ∀ i, 0 ≤ x i) :
    Real.sqrt 2 * τ * bilinear x (excess Y) x ≤ bilinear x (negative Y) x := by
  let z (t : ℝ) (i : I) := x i + t
  let T := {t : ℝ | Real.sqrt 2 * τ * bilinear (z t) (excess Y) (z t) ≤
    bilinear (z t) (negative Y) (z t)}
  have closed : IsClosed T := by
    unfold T bilinear z
    exact isClosed_le (by fun_prop) (by fun_prop)
  have subset : Set.Ioi (0:ℝ) ⊆ T :=
    fun t ht => a.bound h (x:=z t) (fun i => add_pos_of_nonneg_of_pos (hx i) ht)
  have hzero : (0:ℝ) ∈ closure (Set.Ioi (0:ℝ)) := by simp [closure_Ioi]
  have ht := closure_minimal subset closed hzero
  simpa [T,z] using ht

private theorem excess_bounds (h : Dual S Y) (hx : ∀ i, 0 ≤ x i) (sx : ∑ i, x i = 1) :
    0 ≤ bilinear x (excess Y) x ∧ bilinear x (excess Y) x ≤ 1/2 := by
  have hu : bilinear x (cut Y) x ≤ 1/2 :=
    capped (fun _ _ => le_min zero_le_one (mul_nonneg (by norm_num) (le_max_left _ _)))
      (fun _ _ => min_le_left _ _) (fun i j => by simp only [cut,h.sym i j])
      (fun i => by simp [cut,max_eq_left (h.diagonal i)]) h.clique_cap hx sx
  have hle (i j : I) : excess Y i j ≤ cut Y i j := by
    unfold excess cut
    exact le_min (max_le zero_le_one (by linarith [h.entry i j]))
      (max_le (mul_nonneg (by norm_num) (le_max_left _ _))
        (by linarith [le_max_right 0 (Y i j)]))
  refine ⟨sum_nonneg fun i _ => mul_nonneg (hx i)
    (sum_nonneg fun j _ => mul_nonneg (hx j) (excess_nn _ _ _)),?_⟩
  refine le_trans ?_ hu
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
    (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hle i j) (hx j)) (hx i)

variable [Fintype C]

/-- Each positive pair occurs in at least one covering clique, while
each negative pair occurs in at most the number of labels. -/
theorem label_account (h : Dual S Y) (hx : ∀ i, 0 ≤ x i) :
    bilinear x Y x + bilinear x (negative Y) x ≤
      (Fintype.card C:ℝ) * bilinear x (negative Y) x := by
  let u (i : I) (c : C) : ℝ := if i ∈ S c then 1 else 0
  have nn (i : I) (c : C) : 0 ≤ u i c := by unfold u; split <;> norm_num
  have hg : bilinear x (fun i j => Y i j * gram u i j) x ≤ 0 := by
    rw [← gram_sum]
    refine sum_nonpos fun c _ => ?_
    have hm : Matching.On (S c) (fun i => x i * u i c) := by
      refine ⟨fun i => mul_nonneg (hx i) (nn i c),fun i hi => ?_⟩
      by_contra hn
      simp [u,hn] at hi
    exact hm.nonpos h (fun _ hi _ hj => ⟨c,hi,hj⟩)
  have cell (i j : I) : Y i j + negative Y i j ≤
      Y i j * gram u i j + (Fintype.card C:ℝ)*negative Y i j := by
    rcases le_or_gt (Y i j) 0 with he|he
    · have bound : gram u i j ≤ (Fintype.card C:ℝ) := by
        calc
          _ ≤ ∑ _c : C, (1:ℝ) := sum_le_sum fun c _ => by
            unfold u
            split_ifs <;> norm_num
          _ = _ := by simp
      rw [negative,max_eq_right (neg_nonneg.mpr he)]
      linarith [mul_nonneg (sub_nonneg.mpr bound) (neg_nonneg.mpr he)]
    obtain ⟨c,hi,hj⟩ := h.present _ _ he.ne'
    have bound : 1 ≤ gram u i j := by
      have hp := single_le_sum (f:=fun k => u i k * u j k)
        (fun k _ => mul_nonneg (nn i k) (nn j k)) (mem_univ c)
      simpa [gram,u,hi,hj] using hp
    rw [negative,max_eq_left (neg_nonpos.mpr he.le)]
    linarith [mul_nonneg he.le (sub_nonneg.mpr bound)]
  have hh : bilinear x Y x + bilinear x (negative Y) x ≤
      bilinear x (fun i j => Y i j * gram u i j) x +
        (Fintype.card C:ℝ) * bilinear x (negative Y) x := by
    simp only [bilinear,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    linarith only [mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (cell i j) (hx j)) (hx i)]
  linarith

private theorem sqrt_lower : 707 / 500 < Real.sqrt 2 := by
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num),Real.sqrt_nonneg 2]

variable [Fintype D]

theorem Data.seven_gap (a : Data S v L H (354/1000)) (h : Dual S Y)
    (hq : Fintype.card C = 7) (hx : ∀ i, 0 ≤ x i) (sx : ∑ i, x i = 1) :
    bilinear x Y x / 2 ≤ 12499 / 100000 := by
  have hs := label_account h hx
  rw [hq] at hs
  push_cast at hs
  have he := (excess_bounds h hx sx).1
  have hp := a.bound_nonnegative h hx
  have hh := h.cap hx sx
  rw [← Matching.bmass] at hh
  linarith only [hs,he,hp,hh,mul_le_mul_of_nonneg_right sqrt_lower.le he]

theorem Data.seven_labels (a : Data S v L H (354/1000)) (h : Dual S Y)
    (hq : Fintype.card C = 7) (hx : ∀ i, 0 ≤ x i) (sx : ∑ i, x i = 1) :
    bilinear x Y x / 2 < (Fintype.card C:ℝ)/56 := by
  refine lt_of_le_of_lt (a.seven_gap h hq hx sx) ?_
  rw [hq]
  norm_num

theorem Data.eight_gap (a : Data S v L H (320/1000)) (h : Dual S Y)
    (_hq : Fintype.card C = 8) (hx : ∀ i, 0 ≤ x i) (sx : ∑ i, x i = 1) :
    bilinear x Y x / 2 ≤ 14 / 100 := by
  obtain ⟨he,hu⟩ := excess_bounds h hx sx
  have hp := a.bound_nonnegative h hx
  have hh := h.cap hx sx
  rw [← Matching.bmass] at hh
  linarith only [hu,hp,hh,mul_le_mul_of_nonneg_right sqrt_lower.le he]

theorem Data.eight_labels (a : Data S v L H (320/1000)) (h : Dual S Y)
    (hq : Fintype.card C = 8) (hx : ∀ i, 0 ≤ x i) (sx : ∑ i, x i = 1) :
    bilinear x Y x / 2 < (Fintype.card C:ℝ)/56 := by
  refine lt_of_le_of_lt (a.eight_gap h hq hx sx) ?_
  rw [hq]
  norm_num

end
end ErdosFaudreeOrdmanRectangle.Packing
