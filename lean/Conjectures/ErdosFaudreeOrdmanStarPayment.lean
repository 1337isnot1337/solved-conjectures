import Conjectures.ErdosFaudreeOrdmanStarTransfer
import Conjectures.ErdosFaudreeOrdmanStarChords
import Conjectures.ErdosFaudreeOrdmanStarRules

/-! Select the auxiliary objective on a tested edge and pass the two
linear score bounds to the weighted cap estimate. -/

namespace ErdosFaudreeOrdmanRectangle.Star
open Finset Lift
noncomputable section

def benchmark (g : ℕ) (p : ℝ) :=
  min ((1-(g:ℝ)/10^8)*p) ((1-2*(g:ℝ)/10^8)*p + (g:ℝ)*5858/10^12)

theorem aux_benchmark (g : ℕ) {p : ℝ} (hp : 0 ≤ p) : Aux g p (benchmark g p) := by
  constructor
  · exact hp
  · have h : benchmark g p ≤ (1-(g:ℝ)/10^8)*p := min_le_left _ _
    norm_num [unit]
    linarith only [h]
  have h : benchmark g p ≤ (1-2*(g:ℝ)/10^8)*p + (g:ℝ)*5858/10^12 := min_le_right _ _
  norm_num [unit]
  linarith only [h]

theorem payment (g : ℕ) (p t z r s : ℝ) (hp : 0 < p) (ht : 0 ≤ t)
    (hz : (g:ℝ) ≤ 10^8 * z) (_hr : 0 ≤ r) (_hs : 0 ≤ s)
    (hi : t*benchmark g p ≤ halfSum r s)
    (lo : p < 1/2 → t*((1-(g:ℝ)/10^8)/2) ≤ halfSum r s) :
    t*(p - z*slope p) ≤ halfSum r s * min 1 (2 * max 0 p) := by
  have nz : 0 ≤ z := by linarith [Nat.cast_nonneg (α:=ℝ) g]
  have small : p - z*slope p ≤ (1-(g:ℝ)/10^8)*p := by
    linarith only [mul_le_mul_of_nonneg_left (show p ≤ slope p from le_max_left _ _) nz,
      mul_le_mul_of_nonneg_right hz hp.le]
  rw [max_eq_right hp.le]
  rcases lt_or_ge p (1/2) with l|l
  · rw [min_eq_right (by linarith)]
    linarith only [mul_le_mul_of_nonneg_left small ht,mul_le_mul_of_nonneg_right (lo l) hp.le]
  rw [min_eq_left (by linarith),mul_one]
  refine le_trans (mul_le_mul_of_nonneg_left (le_min small ?_) ht) hi
  have u : 0 ≤ 2*p-5858/10000 := by linarith
  linarith only [mul_le_mul_of_nonneg_left
    (show 2*p-5858/10000 ≤ slope p from le_max_right _ _) nz,
    mul_le_mul_of_nonneg_right hz u]

private theorem full {q : ℕ} {j : Mask q} (hj : j.card = q) : j = univ :=
  eq_of_subset_of_card_le (subset_univ _) (by simp [hj])

theorem arm_skip {B : Box} {Y : Mask B.q → Mask B.q → ℝ} (h : Dual (masks B.q) Y)
    (a : Inputs B Y) (hf : 500 ≤ B.floor) (i j : Mask B.q) (hi : i.card = 1)
    (hj : j.card = B.q) : 1/2 ≤ Y i j := by
  obtain ⟨c,rfl⟩ := card_eq_one.mp hi
  rw [full hj,h.sym]
  have floor : (500:ℝ) ≤ B.floor := by exact_mod_cast hf
  have key := a.arm c
  unfold clipped at key
  rcases max_choice (-10:ℝ) (Y univ {c}) with he|he <;> rw [he] at key <;> linarith

theorem pair_first_last {q : ℕ} (i j : Mask q) :
    ∃ e : Fin q ≃ Fin q, let t : Pattern := ⟨i.card,j.card,(i∩j).card⟩
      i = mask t e (first q t) ∧ j = mask t e (last q t) := by
  obtain ⟨e,h₁,h₂⟩ := orbit i j
  refine ⟨e,?_⟩
  dsimp only
  rw [mask,mask,slot_first,slot_last]
  · exact ⟨h₁,h₂⟩
  intro h
  change j.card = q at h
  change (i ∩ j).card = i.card
  rw [full h,inter_univ]

end
end ErdosFaudreeOrdmanRectangle.Star
