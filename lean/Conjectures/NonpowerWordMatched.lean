import Conjectures.NonpowerWordCountTail

/-! The same part on the two sides may be kept as a common part.
A small discount is available when neither residual list is concentrated
in a single part. No maximality or measurable selection is needed. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

structure Matched (m x y : Parts) : Prop where
  common : NonnegativeParts m
  left : NonnegativeParts x
  right : NonnegativeParts y
  total : m.sum + x.sum = 1
  equal : x.sum = y.sum

def spread (t : ℝ) (x y : Parts) :=
  4*t ≤ x.sum ∧ (∀ a ∈ x, a ≤ x.sum - t) ∧ (∀ b ∈ y, b ≤ y.sum - t)

def far (δ : ℝ) (m x y : Parts) :=
  ¬ ∀ i, |orderedParts (m+x) i - orderedParts (m+y) i| ≤ δ

def baseCount (k : ℕ) (x y : Parts) := 1 + truncatedCount k x + truncatedCount k y

def discount (t : ℝ) (x y : Parts) := if spread t x y then t^2 else 0

def countCost (k : ℕ) (t : ℝ) (x y : Parts) := baseCount k x y - discount t x y

def Controls (k : ℕ) (t : ℝ) (F G : RankTest) :=
  ∀ m x y, Matched m x y →
    F (orderedParts (m+x)) - G (orderedParts (m+y)) ≤ countCost k t x y

variable {m x y : Parts} {k : ℕ} {t δ : ℝ} {F G : RankTest}

theorem Matched.symm (h : Matched m x y) : Matched m y x :=
  ⟨h.common,h.right,h.left,(congrArg (m.sum + ·) h.equal.symm).trans h.total,h.equal.symm⟩

theorem Matched.left_unit (h : Matched m x y) : (m+x).sum = 1 := by
  rw [Multiset.sum_add,h.total]

theorem Matched.left_mass (h : Matched m x y) : massPartition (orderedParts (m+x)) :=
  ordered_unit (h.common.add h.left) h.left_unit

theorem Matched.mass_bound (h : Matched m x y) : x.sum ≤ 1 := by
  linarith [h.common.mass,h.total]

theorem Matched.spread_comm (h : Matched m x y) : spread t x y ↔ spread t y x := by
  simp only [spread,h.equal,and_comm (a := ∀ a ∈ x, a ≤ y.sum - t)]

theorem far_comm (δ : ℝ) (m x y : Parts) : far δ m x y ↔ far δ m y x := by
  simp only [far,abs_sub_comm (orderedParts (m+x) _) (orderedParts (m+y) _)]

theorem baseCount_comm (k : ℕ) (x y : Parts) : baseCount k x y = baseCount k y x := by
  unfold baseCount
  ring

theorem Matched.cost_comm (h : Matched m x y) :
    countCost k t x y = countCost k t y x := by
  simp only [countCost,baseCount_comm k x y,discount,h.spread_comm (t := t)]

theorem Controls.symm (h : Controls k t F G) : Controls k t (-G) (-F) := by
  intro m x y hm
  have he := h m y x hm.symm
  rw [hm.symm.cost_comm] at he
  change -(G (orderedParts (m+x))) - -(F (orderedParts (m+y))) ≤ _
  linarith

theorem Controls.base (h : Controls k t F G) (hm : Matched m x y) :
    F (orderedParts (m+x)) - G (orderedParts (m+y)) ≤ baseCount k x y := by
  exact (h m x y hm).trans (sub_le_self _ (by unfold discount; split <;> positivity))

theorem Matched.cost_range (hm : Matched m x y) (ht : 0 < t) (ht' : t ≤ 1) (k : ℕ) :
    0 ≤ countCost k t x y ∧ countCost k t x y ≤ 1 + 2 / cutoffSize k := by
  obtain ⟨hl,hu⟩ := truncatedCount_bounds k hm.left
  obtain ⟨hl',hu'⟩ := truncatedCount_bounds k hm.right
  have he := add_le_add hu hu'
  rw [← add_div] at he
  have hr := he.trans (div_le_div_of_nonneg_right (show x.sum+y.sum ≤ 2 by
    linarith [hm.mass_bound,hm.symm.mass_bound]) (cutoffSize_pos k).le)
  unfold countCost baseCount discount
  split <;> constructor <;> nlinarith


end
end FerayNonpower
