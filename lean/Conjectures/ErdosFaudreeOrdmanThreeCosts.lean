import Conjectures.ErdosFaudreeOrdmanThreeCoord

/-! The scalar budget is linear between 0, 1/2, 0.5858 and 1. -/

namespace ErdosFaudreeOrdmanRectangle.Three
open Finset Matching
noncomputable section

open Lift Packing

structure Costs (g e f : ℝ) : Prop where
  diag : g ≤ 1
  half : 4/7 ≤ g
  bend : (1-g)*(5858/10000) - e*(2*(5858/10000)-1) ≤ 3/14
  high : (1-g) - e - f*(1-5858/10000) ≤ 3/14

theorem Costs.bound {g e f y : ℝ} (c : Costs g e f) (hy : y ≤ 1) :
    y - 3/14 * min 1 (2 * max 0 y) ≤
      g*y + e*max 0 (2*y-1) + f*max 0 (y-5858/10000) := by
  obtain ⟨a,b,w,z⟩ := c
  rcases le_total y 0 with l|l
  · rw [max_eq_left l,max_eq_left (by linarith : 2*y-1 ≤ 0),
      max_eq_left (by linarith : y-5858/10000 ≤ 0),min_eq_right (by norm_num)]
    linarith only [mul_le_mul_of_nonpos_right a l]
  rw [max_eq_right l]
  rcases le_total y (1/2) with m|m
  · rw [min_eq_right (by linarith),max_eq_left (by linarith : 2*y-1 ≤ 0),
      max_eq_left (by linarith : y-5858/10000 ≤ 0)]
    linarith only [mul_le_mul_of_nonneg_right b l]
  rw [min_eq_left (by linarith),max_eq_right (by linarith : 0 ≤ 2*y-1)]
  rcases le_total y (5858/10000) with d|d
  · rw [max_eq_left (by linarith : y-5858/10000 ≤ 0)]
    linarith only [mul_le_mul_of_nonneg_right b (sub_nonneg.mpr d),
      mul_le_mul_of_nonneg_right w (sub_nonneg.mpr m)]
  rw [max_eq_right (sub_nonneg.mpr d)]
  linarith only [mul_le_mul_of_nonneg_right w (sub_nonneg.mpr hy),
    mul_le_mul_of_nonneg_right z (sub_nonneg.mpr d)]

set_option maxHeartbeats 800000 in
theorem check_costs {r s d : ℕ} (hr : r ≤ 3) (hs : s ≤ 3)
    (hd : 1 ≤ d) (hi : d ≤ r) (hj : d ≤ s) (hu : r+s ≤ 3+d) :
    Costs (inner r s d + b r * b s) (3/8 * (point r + point s) * inner r s d)
      (1/32 * inner r s d + b r * b s) := by
  have h1 := hd.trans hi
  have h2 := hd.trans hj
  have h3 := hi.trans hr
  interval_cases r <;> interval_cases s <;> interval_cases d <;> try omega
  all_goals constructor <;> norm_num [inner,a,b,point]

theorem cost_pair {Y : Mask → Mask → ℝ} (h : Dual (masks 3) Y) (i j : Mask) :
    Y i j - 3/14 * cut Y i j ≤ allScore Y i j := by
  by_cases he : Y i j = 0
  · norm_num [allScore,localScore,surcharge,edgeTerm,cut,excess,he]
  obtain ⟨x,hx,hy⟩ := h.present _ _ he
  have size (s : Mask) : s.card ≤ 3 := (card_le_univ _).trans_eq (Fintype.card_fin _)
  have p : 1 ≤ (i ∩ j).card :=
    card_pos.mpr ⟨x,mem_inter.mpr ⟨(mem_filter.mp hx).2,(mem_filter.mp hy).2⟩⟩
  have u : i.card + j.card ≤ 3 + (i ∩ j).card := by
    rw [← card_union_add_card_inter]
    exact Nat.add_le_add_right (size _) _
  have c := check_costs (size i) (size j) p (card_le_card inter_subset_left)
    (card_le_card inter_subset_right) u
  have e := c.bound (h.entry i j)
  rw [allScore,localScore,edgeTerm,excess,surcharge,gram_eq,extra,extra,cut]
  linarith only [e]

end
end ErdosFaudreeOrdmanRectangle.Three
