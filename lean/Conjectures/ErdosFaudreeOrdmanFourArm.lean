import Conjectures.ErdosFaudreeOrdmanTwoDual

/-! The large-score case of the four-label star. In this range one
square completion, at 1/3, works for every arm. Only the occupancy
pairs (2,1), (2,2) and (3,2) are needed besides the single edge. -/

namespace ErdosFaudreeOrdmanRectangle.Four
open Finset
noncomputable section

def top (h : ℝ) := min 1 ((1+h)/2)
def slack (h : ℝ) := top h - 3/4
def floorM (h : ℝ) := 5/18 + slack h/6
def base (h : ℝ) := 315/1000 + 175/1000 * slack h

structure Strong (h p d : ℝ) : Prop where
  low : 3/4 ≤ p
  high : p ≤ top h
  two : d ≤ 2
  four : 4*p-1-h ≤ d
  five : 6*p-1-3*h ≤ d

variable {h p d m z : ℝ}

theorem strong (hp : 3/4 ≤ p) (hu : p ≤ 1)
    (a : Two.Arm h d p) : Strong h p (min 2 d) := by
  have b := a 2 1
  have c := a 2 2
  have e := a 3 2
  norm_num at b c e
  refine ⟨hp,le_min hu (by linarith),min_le_left _ _,le_min ?_ (by linarith),
    le_min ?_ (by linarith)⟩
  · linarith
  linarith

namespace Strong

theorem one (a : Strong h p d) : p ≤ 1 := a.high.trans (min_le_left _ _)
theorem twice (a : Strong h p d) : 2*p ≤ 1+h := by
  linarith only [a.high.trans (min_le_right _ _)]
theorem positive (a : Strong h p d) (hh : h ≤ 11/10) : 0 < d := by
  linarith only [a.four,a.low,hh]

theorem square (a : Strong h p d) (hh : h ≤ 11/10) :
    (p-1/3)^2 ≤ d*(h/4-1/36) := by
  have hb : 0 ≤ h/4-1/36 := by linarith only [a.low,a.twice]
  have hc := mul_nonneg (show 0 ≤ p/4-1/12 by linarith only [a.low]) (sub_nonneg.mpr a.one)
  rcases le_total p h with he|he
  · have he' := mul_nonneg (sub_nonneg.mpr he)
      (show 0 ≤ p/2-2/9-(h-p)/4 by linarith only [a.low,hh])
    linarith only [hc,he',mul_le_mul_of_nonneg_right a.four hb]
  have he' := mul_nonneg (sub_nonneg.mpr he)
    (show 0 ≤ p/4-1/12+1/6-3*(p-h)/4 by linarith only [a.low,a.twice])
  have ht := mul_nonneg (show 0 ≤ p/4-1/12 by linarith only [a.low])
    (show 0 ≤ 1-p-(p-h) by linarith only [a.twice])
  linarith only [ht,he',mul_le_mul_of_nonneg_right a.five hb]

theorem reward (a : Strong h p d) (hh : h ≤ 11/10) (z : ℝ) :
    2*p*z - d*z^2 ≤ 2*z/3 + h/4 - 1/36 := by
  apply le_of_mul_le_mul_left _ (a.positive hh)
  linarith only [a.square hh,sq_nonneg (d*z-(p-1/3))]

theorem slack_nonneg (a : Strong h p d) : 0 ≤ slack h := sub_nonneg.mpr (a.low.trans a.high)

theorem upper (a : Strong h p d) (hh : h ≤ 11/10) :
    p-2/5 ≤ d*(9/20) := by linarith only [a.low,a.four,hh]

/-- Each arm loses at most the total slack from the maximum score.
The affine majorant accounts for the sum of those losses just once. -/
theorem estimate (a : Strong h p d) (hh : h ≤ 11/10) (hm : floorM h ≤ m)
    (hz : d*z = p-m) : z ≤ base h + 48/100 * (top h-p) := by
  let e := top h-p
  have he : 0 ≤ e := sub_nonneg.mpr a.high
  have hs : e ≤ slack h := by unfold e slack; linarith only [a.low]
  have hb : slack h ≤ 1/4 := by
    unfold slack
    linarith only [show top h ≤ 1 from min_le_left _ _]
  have hu : 0 ≤ base h + 48/100 * e := by
    unfold base
    linarith only [he,a.slack_nonneg]
  apply le_of_mul_le_mul_left _ (a.positive hh)
  rw [hz]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right a.four hu)
  have eq : p = 3/4 + slack h - e := by unfold slack e; ring
  change p-m ≤ (4*p-1-h)*(base h+48/100*e)
  unfold base
  unfold floorM at hm
  rw [eq]
  rcases le_total h 1 with hi|hi
  · have eh : h = 1/2 + 2*slack h := by
      rw [slack,top,min_eq_right (by linarith)]
      ring
    rw [show 4*(3/4+slack h-e)-1-h = 3/2+2*slack h-4*e by linarith only [eh]]
    linarith only [hm,a.slack_nonneg,sq_nonneg (slack h),
      mul_nonneg he (show 0 ≤ 46/100 + 26/100*slack h - 192/100*e by linarith only [hs,hb])]
  have ea : slack h = 1/4 := by rw [slack,top,min_eq_left (by linarith)]; norm_num
  have cm := mul_nonneg (sub_nonneg.mpr hh) hu
  unfold base at cm
  rw [ea] at hm cm ⊢
  have ce := mul_nonneg he (show 0 ≤ 1/4-e by linarith only [hs,hb])
  linarith only [hm,cm,ce,hs,hb]

end Strong

theorem slack_le (h : ℝ) : slack h ≤ 1/4 := by
  unfold slack top
  linarith only [min_le_left (1:ℝ) ((1+h)/2)]

end
end ErdosFaudreeOrdmanRectangle.Four
