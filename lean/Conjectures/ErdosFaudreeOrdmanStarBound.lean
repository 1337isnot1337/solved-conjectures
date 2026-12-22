import Conjectures.ErdosFaudreeOrdmanStationary
import Conjectures.ErdosFaudreeOrdmanAllocationEnd
import Conjectures.ErdosFaudreeOrdmanSlopeEnd

/-! Test vectors supported on active types can be combined with the
slope-two and weighted cap inequalities. -/

namespace ErdosFaudreeOrdmanRectangle
open Finset Matching Packing
open scoped Classical
noncomputable section

variable {I C D : Type} [Fintype I] {S : C → Finset I} {Y : I → I → ℝ}
    {v : I → D → ℝ} {x z r : I → ℝ} {t θ : ℝ}

def slope (p : ℝ) := max p (2*p - 5858/10000)

theorem slope_zero : slope 0 = 0 := by unfold slope; norm_num

theorem Allocation.Coordinates.slope_bound [Fintype D]
    (a : Allocation.Coordinates S v) (h : Dual S Y) (hx : ∀ i, 0 ≤ x i) :
    bilinear x Y x ≤
      bilinear x (fun i j => max 0 (Y i j) - gram v i j * slope (max 0 (Y i j))) x := by
  let T (i j : I) := Y i j + max 0 (Y i j - 5858/10000)
  have total : bilinear x (fun i j => T i j * gram v i j) x ≤ 0 := by
    rw [← gram_sum]
    refine sum_nonpos fun k _ => h.slope_two (fun i => mul_nonneg (hx i) (a.nn i k)) ?_
    intro i j hi hj
    exact a.clique i j k (pos_of_mul_pos_right hi (hx i)) (pos_of_mul_pos_right hj (hx j))
  have cell (i j : I) : Y i j ≤ max 0 (Y i j) - gram v i j * slope (max 0 (Y i j)) +
      T i j * gram v i j := by
    unfold T
    rcases le_total (Y i j) 0 with he|he
    · rw [max_eq_left he,slope_zero,max_eq_left (by linarith)]
      linarith only [mul_nonpos_of_nonpos_of_nonneg he (sub_nonneg.mpr (a.gram_le i j))]
    rw [max_eq_right he,slope]
    rcases le_total (Y i j) (5858/10000) with hu|hu
    · rw [max_eq_left (by linarith),max_eq_left (by linarith)]
      exact le_of_eq (by ring)
    rw [max_eq_right (by linarith),max_eq_right (by linarith)]
    exact le_of_eq (by ring)
  refine le_trans ?_ (add_le_of_nonpos_right total)
  simp only [bilinear,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [← mul_add,← mul_add]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (cell i j) (hx j)) (hx i)

theorem Stationary.average (hx : Stationary Y x) (h : Dual S Y)
    (hz : ∀ i, 0 ≤ z i) (supp : ∀ i, 0 < z i → 0 < x i) :
    ∑ i, x i * mass Y z i = (∑ i, z i) * bilinear x Y x := by
  rw [← bmass,transpose h.sym,bmass,sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rcases (hz i).eq_or_lt with h₀|hi
  · simp [← h₀]
  rw [hx.active _ (supp i hi)]

theorem Stationary.test (hx : Stationary Y x) (h : Dual S Y)
    (hz : ∀ i, 0 ≤ z i) (supp : ∀ i, 0 < z i → 0 < x i) (hp : 0 < ∑ i, z i)
    (cost : ∀ i, 0 < x i → mass Y z i ≤ t * ∑ i, z i) : bilinear x Y x ≤ t := by
  apply le_of_mul_le_mul_left _ hp
  rw [← hx.average h hz supp]
  calc
    _ ≤ ∑ i, x i * (t * ∑ j, z j) := by
      refine sum_le_sum fun i _ => ?_
      rcases (hx.nn i).eq_or_lt with he|hi
      · simp [← he]
      exact mul_le_mul_of_nonneg_left (cost i hi) hi.le
    _ = _ := by rw [← sum_mul,hx.one,one_mul,mul_comm]

theorem Stationary.star_bound [Fintype D] (hx : Stationary Y x) (h : Dual S Y)
    (a : Allocation.Coordinates S v) (hz : ∀ i, 0 ≤ z i)
    (supp : ∀ i, 0 < z i → 0 < x i) (ht : 0 ≤ θ) (hp : 0 < θ + ∑ i, z i)
    (hr : ∀ i, 0 < x i → 0 ≤ r i)
    (cost : ∀ i, 0 < x i → r i + mass Y z i ≤ t * (θ+∑ i, z i))
    (cell : ∀ i j, 0 < x i → 0 < x j → 0 < Y i j →
      θ * (Y i j - gram v i j * slope (Y i j)) ≤ halfSum (r i) (r j) * cut Y i j) :
    bilinear x Y x ≤ t := by
  let w (i : I) := max 0 (r i)
  have cap := h.weighted_cap hx.nn hx.one (r:=w) (fun i => le_max_left _ _)
  have scores : θ * bilinear x Y x ≤ ∑ i, w i * x i := by
    refine le_trans (mul_le_mul_of_nonneg_left (a.slope_bound h hx.nn) ht) (le_trans ?_ cap)
    simp only [bilinear,mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    rcases (hx.nn i).eq_or_lt with e|hi
    · simp [← e]
    rcases (hx.nn j).eq_or_lt with e|hj
    · simp [← e]
    rcases le_or_gt (Y i j) 0 with e|he
    · simp [cut,max_eq_left e,slope_zero]
    unfold w
    rw [max_eq_right he.le,max_eq_right (hr i hi),max_eq_right (hr j hj)]
    linarith only [mul_le_mul_of_nonneg_left (cell i j hi hj he) (mul_nonneg hi.le hj.le)]
  have rhs : (∑ i, w i * x i) + (∑ i, z i) * bilinear x Y x ≤ t*(θ+∑ i, z i) := by
    rw [← hx.average h hz supp,← sum_add_distrib]
    calc
      _ ≤ ∑ i, x i * (t * (θ+∑ j, z j)) := by
        refine sum_le_sum fun i _ => ?_
        rcases (hx.nn i).eq_or_lt with e|hi
        · simp [← e]
        rw [show w i = r i from max_eq_right (hr i hi)]
        linarith only [mul_le_mul_of_nonneg_left (cost i hi) hi.le]
      _ = _ := by rw [← sum_mul,hx.one,one_mul]
  apply le_of_mul_le_mul_left _ hp
  linarith only [scores,rhs]

end
end ErdosFaudreeOrdmanRectangle
