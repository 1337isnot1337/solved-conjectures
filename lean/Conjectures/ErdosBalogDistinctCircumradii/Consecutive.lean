import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# Consecutive elements of a finite set of reals
-/

namespace ErdosBalogDistinctCircumradii

open Finset

noncomputable section

open Classical in
/-- Pairs `x < y` of elements of `T` with no element of `T` strictly between them. -/
def consec (T : Finset ℝ) : Finset (ℝ × ℝ) :=
  (T ×ˢ T).filter fun p => p.1 < p.2 ∧ ∀ w ∈ T, p.1 < w → p.2 ≤ w

theorem mem_consec {T : Finset ℝ} {p : ℝ × ℝ} :
    p ∈ consec T ↔ p.1 ∈ T ∧ p.2 ∈ T ∧ p.1 < p.2 ∧ ∀ w ∈ T, p.1 < w → p.2 ≤ w := by
  classical
  simp only [consec, mem_filter, mem_product]
  tauto

theorem card_le_consec (T : Finset ℝ) : T.card ≤ (consec T).card + 1 := by
  classical
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp
  have h : T.erase (T.max' hT) ⊆ (consec T).image Prod.fst := by
    intro x hx
    obtain ⟨hne, hxT⟩ := mem_erase.mp hx
    have hlt : x < T.max' hT := lt_of_le_of_ne (T.le_max' x hxT) hne
    obtain ⟨y, hy, hmin⟩ := (T.filter (x < ·)).exists_min_image id
      ⟨T.max' hT, mem_filter.mpr ⟨T.max'_mem hT, hlt⟩⟩
    obtain ⟨hyT, hxy⟩ := mem_filter.mp hy
    exact mem_image.mpr ⟨(x, y), mem_consec.mpr ⟨hxT, hyT, hxy, fun w hw hxw =>
      hmin w (mem_filter.mpr ⟨hw, hxw⟩)⟩, rfl⟩
  have h1 := (card_le_card h).trans card_image_le
  rw [card_erase_of_mem (T.max'_mem hT)] at h1
  omega

/-- The half-open intervals `(x, y]` of consecutive pairs are disjoint. -/
theorem consec_unique {T : Finset ℝ} {p q : ℝ × ℝ} (hp : p ∈ consec T) (hq : q ∈ consec T)
    {w : ℝ} (h1 : p.1 < w) (h2 : w ≤ p.2) (h3 : q.1 < w) (h4 : w ≤ q.2) : p = q := by
  obtain ⟨p1, p2, -, p4⟩ := mem_consec.mp hp
  obtain ⟨q1, q2, -, q4⟩ := mem_consec.mp hq
  have e1 : p.1 = q.1 := by
    rcases lt_trichotomy p.1 q.1 with h | h | h
    · exact absurd (p4 _ q1 h) (not_le.mpr (h3.trans_le h2))
    · exact h
    · exact absurd (q4 _ p1 h) (not_le.mpr (h1.trans_le h4))
  refine Prod.ext e1 (le_antisymm (p4 _ q2 ?_) (q4 _ p2 ?_)) <;> linarith

end

end ErdosBalogDistinctCircumradii
