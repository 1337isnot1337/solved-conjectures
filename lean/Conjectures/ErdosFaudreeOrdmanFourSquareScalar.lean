import Conjectures.ErdosFaudreeOrdmanFourStarCoordinates
import Conjectures.ErdosFaudreeOrdmanStarBound

/-! Scalar estimates for the two square tests. A lower bound on the
smaller residual and on the sum controls the square root term. -/

namespace ErdosFaudreeOrdmanRectangle.Four.Cycle
open Finset Lift Packing
noncomputable section

theorem half_bound {r s a b c D : ℝ} (hd : 0 ≤ D) (ha : 0 ≤ a)
    (hr : a*D ≤ r) (hs : a*D ≤ s) (total : (a+b)*D ≤ r+s)
    (test : (c-(a+b)/2)^2 ≤ a*b) : D*c ≤ halfSum r s := by
  have hn := mul_nonneg ha hd
  have hp : a*b*D^2 ≤ r*s := by
    linarith only [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hs),
      mul_le_mul_of_nonneg_left total hn]
  have root : (c-(a+b)/2)*D ≤ Real.sqrt (r*s) := by
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_right test (sq_nonneg D)).trans hp
  rw [Real.sqrt_mul (hn.trans hr)] at root
  rw [halfSum,add_sq,Real.sq_sqrt (hn.trans hr),Real.sq_sqrt (hn.trans hs)]
  linarith only [total,root]

def Covers (p g r s D : ℝ) :=
  D*(p - g*slope p) ≤ halfSum r s * min 1 (2*max 0 p)

theorem Covers.flip {p g r s D : ℝ} (h : Covers p g r s D) : Covers p g s r D := by
  unfold Covers halfSum at h ⊢
  rw [add_comm (Real.sqrt s)]
  exact h

theorem cover_score {p g r s D c : ℝ} (hp : 0 < p) (hg : 1/2 ≤ g) (hd : 0 ≤ D)
    (hc : 1/4 ≤ c) (hh : D*c ≤ halfSum r s)
    (hb : p/2 ≤ c ∨ 2929/10000 ≤ c ∨
      51627/100000 ≤ g ∧ (1-51627/100000)*5858/10000 ≤ c) : Covers p g r s D := by
  have nn : 0 ≤ slope p := hp.le.trans (le_max_left _ _)
  have lo : p ≤ slope p := le_max_left _ _
  have hi : 2*p-5858/10000 ≤ slope p := le_max_right _ _
  have low := mul_le_mul_of_nonneg_right hg nn
  unfold Covers
  rw [max_eq_right hp.le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hh
    (le_min zero_le_one (mul_nonneg (by norm_num) hp.le)))
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hd
  rcases le_total p (1/2) with e|e
  · rw [min_eq_right (by linarith only [e])]
    linarith only [mul_le_mul_of_nonneg_right hc hp.le,lo,low]
  rw [min_eq_left (by linarith only [e]),mul_one]
  rcases hb with h|h|⟨h,hc'⟩
  · linarith only [h,lo,low]
  · linarith only [h,hi,low]
  linarith only [mul_le_mul_of_nonneg_right h nn,hi,lo,hc']

private theorem table {a b d : ℕ} (hd : 1 ≤ d) (hda : d ≤ a) (hab : a ≤ b)
    (hb : b ≤ 4) (hu : a+b ≤ 4+d) (ne : a ≠ b ∨ d ≠ a) :
    50000 ≤ starGram true a b d ∧ (a = 1 → b = 2 → 51627 ≤ starGram true a b d) := by
  have ok : ∀ a ∈ range 5, ∀ b ∈ range 5, ∀ d ∈ range 5, 1 ≤ d → d ≤ a → a ≤ b →
      a+b ≤ 4+d → (a ≠ b ∨ d ≠ a) → 50000 ≤ starGram true a b d ∧
      (a = 1 → b = 2 → 51627 ≤ starGram true a b d) := by decide +kernel
  exact ok a (mem_range.mpr (by omega)) b (mem_range.mpr (by omega)) d
    (mem_range.mpr (by omega)) hd hda hab hu ne

theorem geometry {Y : Face → Face → ℝ} (h : Dual (masks 4) Y)
    {i j : Face} (hp : 0 < Y i j) (le : i.card ≤ j.card) :
    1/2 ≤ gram (system true) i j ∧ (i.card = 1 → j.card = 2 →
      51627/100000 ≤ gram (system true) i j) := by
  have hm := h.present _ _ hp.ne'
  have ne : i ≠ j := by rintro rfl; exact hp.not_ge (h.diagonal _)
  have low := star_lower true hm ne le
  have hd : 1 ≤ (i ∩ j).card := by
    obtain ⟨k,hi,hj⟩ := hm
    exact card_pos.mpr ⟨k,mem_inter.mpr ⟨(mem_filter.mp hi).2,(mem_filter.mp hj).2⟩⟩
  have hc (a : Face) : a.card ≤ 4 := (card_le_univ _).trans (by simp)
  have hu : i.card+j.card ≤ 4+(i∩j).card := by
    have := card_union_add_card_inter i j
    have := hc (i ∪ j)
    omega
  have hn : i.card ≠ j.card ∨ (i∩j).card ≠ i.card := by
    by_contra! e
    exact ne ((eq_of_subset_of_card_le inter_subset_left e.2.ge).symm.trans
      (eq_of_subset_of_card_le inter_subset_right (e.2.trans e.1).ge))
  have t := table hd (card_le_card inter_subset_left) le (hc j) hu hn
  constructor
  · have h₁ : (50000:ℝ) ≤ starGram true i.card j.card (i∩j).card := by exact_mod_cast t.1
    linarith only [h₁,low]
  intro hi hj
  have h₁ : (51627:ℝ) ≤ starGram true i.card j.card (i∩j).card :=
    by exact_mod_cast t.2 hi hj
  linarith only [h₁,low]

end
end ErdosFaudreeOrdmanRectangle.Four.Cycle
