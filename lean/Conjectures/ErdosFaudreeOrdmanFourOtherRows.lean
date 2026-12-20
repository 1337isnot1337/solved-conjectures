import Conjectures.ErdosFaudreeOrdmanFourWeights

/-! The row estimate for doubletons and triples in the large-arm
range. For a small center score, bound the total weighted deficit
of the incident leaves. For a large center score use the repeated
center profile and a lower bound on the incident test mass. -/

namespace ErdosFaudreeOrdmanRectangle.Four.Weights
open Finset
noncomputable section
variable {h m y : ℝ} {p d z w : Fin 4 → ℝ} {s : Finset (Fin 4)}

private theorem below (a : Weights h m p d z) (hs : s.card ≤ 3)
    (hy : y ≤ m) (hu : ∀ i ∈ s, w i ≤ 1)
    (hw : ∀ i ∈ s, w i ≤ 1-p i-y) :
    y + ∑ i ∈ s, w i * z i ≤ m := by
  have h₁ : (∑ i ∈ s, w i*z i) ≤ ∑ i ∈ s, z i := by
    exact sum_le_sum fun i hi => mul_le_of_le_one_left (a.nn i) (hu i hi)
  have h₂ : ∑ i ∈ s, w i*z i ≤ (1/4-y) * ∑ i ∈ s, z i := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
      (by linarith only [hw i hi,(a.arm i).low]) (a.nn i)
  have h₃ : ∑ i ∈ s, w i*z i ≤ (1-top h-y)*(∑ i ∈ s, z i) + 48/100*slack h := by
    refine le_trans ?_ (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (a.deficits s) (by norm_num : (0:ℝ) ≤ 48/100)))
    rw [mul_sum,mul_sum,← sum_add_distrib]
    exact sum_le_sum fun i hi => by
      linarith only [mul_le_mul_of_nonneg_right (hw i hi) (a.nn i),
        mul_le_mul_of_nonneg_left (a.small_weight i) (sub_nonneg.mpr (a.arm i).high)]
  have nn := sum_nonneg (s:=s) fun i _ => a.nn i
  rcases le_total (∑ i ∈ s, z i) 1 with lt|gt
  · rcases le_total y (1/4) with le|le
    · linarith only [a.min_level,h₂,mul_le_of_le_one_right (sub_nonneg.mpr le) lt]
    linarith only [h₂,hy,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr le) nn]
  have b : -top h + (∑ i ∈ s, z i) + 48/100*slack h ≤ m := by
    have ht := a.subtotal hs
    have hl := a.lower
    have hl' := slack_le h
    unfold base at ht
    unfold floorM at hl
    unfold slack at *
    linarith only [ht,hl,hl']
  rcases le_total y (-top h) with l|l
  · linarith only [l,h₁,b,(a.arm 0).slack_nonneg]
  linarith only [h₃,b,mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr gt)]

private theorem above (a : Weights h m p d z) (hs : 2 ≤ s.card)
    (hy : m ≤ y) (hu : y ≤ 1) (hw : ∀ i ∈ s, w i ≤ 1-2*p i+h-2*y) :
    y + ∑ i ∈ s, w i * z i ≤ m := by
  have hc : (2:ℝ) ≤ s.card := by exact_mod_cast hs
  have hp := (a.arm 0).low.trans (a.arm 0).high
  have hh : 1/2 ≤ h := by linarith only [hp.trans (min_le_right _ _)]
  have hm : (9/10+h)/2 ≤ top h := le_min (by linarith only [a.high]) (by linarith)
  have hb : 0 ≤ top h - m := by linarith only [hp,a.upper]
  have hz : 6/5 + h/2 - 2*m ≤ 2 * ∑ i ∈ s, z i := by
    have total : ∑ i ∈ s, (top h-m) ≤
        ∑ i ∈ s, (2*z i + (top h-p i)) := by
      exact sum_le_sum fun i _ => by
        linarith only [a.leaf i,mul_le_mul_of_nonneg_right (a.arm i).two (a.nn i)]
    rw [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum] at total
    have short := a.deficits s
    unfold slack at short
    linarith only [total,short,mul_le_mul_of_nonneg_right hc hb,hm]
  have hslope : h-1/2-2*m ≤ 0 := by
    have ml := a.lower
    unfold floorM slack at ml
    linarith only [ml,hm,a.high]
  have ht : ∑ i ∈ s, w i*z i ≤ (h-1/2-2*y) * ∑ i ∈ s, z i := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_right
      (by linarith only [hw i hi,(a.arm i).low]) (a.nn i)
  rcases le_total 1 (2 * ∑ i ∈ s, z i) with hi|hi
  · linarith only [ht,mul_le_mul_of_nonpos_left hi (show h-1/2-2*y ≤ 0 by
      linarith only [hy,hslope]),hslope]
  have endpt : 1 + (h-5/2) * (∑ i ∈ s, z i) ≤ m := by
    linarith only [mul_le_mul_of_nonneg_left hz (show 0 ≤ 5/2-h by linarith only [a.high]),
      mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr a.high),
      mul_nonneg (show 0 ≤ 3-2*h by linarith only [a.high]) (sub_nonneg.mpr a.upper),hh]
  linarith only [endpt,ht,mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hi)]

theorem other (a : Weights h m p d z) (small : s.card ≤ 3) (large : 2 ≤ s.card)
    (hy : y ≤ 1) (hu : ∀ i ∈ s, w i ≤ 1) (hw : ∀ i ∈ s, w i ≤ 1-p i-y)
    (ht : ∀ i ∈ s, w i ≤ 1-2*p i+h-2*y) :
    y + ∑ i ∈ s, w i * z i ≤ m := by
  rcases le_total y m with e|e
  · exact below a small e hu hw
  exact above a large e hy ht

end
end ErdosFaudreeOrdmanRectangle.Four.Weights
