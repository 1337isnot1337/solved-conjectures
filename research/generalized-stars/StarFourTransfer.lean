import StarFourTransferUpper
import GSFourLower
import SuffixSmallerBoundsLower

/-!
# Two splits with four remaining positions after the first

The upper constant for the relation maximum is one. The lower
constant uses only the rank and the second split position. Both
transfer to the hypergraph maximum by the finite support reduction.
-/

namespace Stars.FourTail
open Finset

variable {r n a b : ℕ} {d : ℕ → ℕ}

/-- The two suffix constructions. -/
theorem suffixes_lower (tail : a+4 = r)
    (pos : ∀ i ∈ Ico 1 r, 0 < d i) (ab : a < b)
    (active : ∀ i, i ∈ [a,b] ↔ 1 ≤ i ∧ i < r ∧ 1 < d i)
    (fit : d a * d b ≤ n) :
    suffixes r n a b d ≤ (2*r)^b * relationMaximum r n d := by
  have ha := (active a).mp (by simp)
  have hb := (active b).mp (by simp)
  obtain ⟨first,last⟩ := two_products pos ab active
  have small : blockProduct d a r ≤ n := first.le.trans fit
  have small' : blockProduct d b r ≤ n :=
    last.le.trans ((Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt ha.2.2)).trans fit)
  have left := Smaller.suffix_maximum_lower pos ha.1 ha.2.1 ha.2.2 small
  have right := Smaller.suffix_maximum_lower pos hb.1 hb.2.1 hb.2.2 small'
  rw [first,show r-a = 4 by omega] at left
  rw [last] at right
  exact max_le (left.trans (Nat.mul_le_mul_right _
      (Nat.pow_le_pow_right (by omega) ab.le))) right

/-- The extra term has a construction with no loss. -/
theorem grouped_lower
    (large : 8 ≤ r) (small : r ≤ 9) (aa : r-4 = a) (bb : r-3 = b)
    (pos : ∀ i ∈ Ico 1 r, 0 < d i) (ha : 1 < d a) (hb : 1 < d b)
    (fit : d a * d b ≤ n) : grouped r n a b d ≤ relationMaximum r n d := by
  subst a b
  have rel := FourLower.grouped_relation d large small pos ha hb fit
  exact (relationMaximum_isGreatest r n d
    ⟨r-4, mem_Ico.mpr ⟨by omega, by omega⟩, ha⟩).2 rel

/-- The two polynomial constructions and the linked sums cover the full
formula, with a single factor depending only on r. -/
theorem formula_lower (large : 8 ≤ r) (tail : a+4 = r)
    (pos : ∀ i ∈ Ico 1 r, 0 < d i) (ab : a < b)
    (active : ∀ i, i ∈ [a,b] ↔ 1 ≤ i ∧ i < r ∧ 1 < d i)
    (fit : d a * d b ≤ n) :
    formula r n a b d ≤ (2*r)^b * relationMaximum r n d := by
  have both := suffixes_lower tail pos ab active fit
  by_cases h : b = a+1 ∧ r ≤ 9
  · rw [formula, ite_eq_left h]
    have ha := (active a).mp (by simp)
    have hb := (active b).mp (by simp)
    have aa : r-4 = a := by omega
    have bb : r-3 = b := by omega
    have lower := grouped_lower large h.2 aa bb pos ha.2.2 hb.2.2 fit
    have scale : 0 < (2*r)^b := Nat.pow_pos (by omega)
    exact max_le both (lower.trans (Nat.le_mul_of_pos_left _ scale))
  rw [formula, ite_eq_right h]
  exact both

/-- When the grouped term dominates it is the exact relation maximum. -/
theorem grouped_exact (large : 8 ≤ r) (small : r ≤ 9) (tail : a+4 = r)
    (pos : ∀ i ∈ Ico 1 r, 0 < d i)
    (active : ∀ i, i ∈ [a,a+1] ↔ 1 ≤ i ∧ i < r ∧ 1 < d i)
    (fit : d a * d (a+1) ≤ n)
    (wins : suffixes r n a (a+1) d ≤ grouped r n a (a+1) d) :
    relationMaximum r n d = grouped r n a (a+1) d := by
  have ha := (active a).mp (by simp)
  have hb := (active (a+1)).mp (by simp)
  have lo := grouped_lower large small (by omega : r-4 = a) (by omega : r-3 = a+1)
    pos ha.2.2 hb.2.2 fit
  have hi := adjacent_upper (n := n) large tail pos active
  rw [formula, ite_eq_left (by exact ⟨rfl,small⟩ : a+1 = a+1 ∧ r ≤ 9),
    max_eq_right wins] at hi
  exact le_antisymm hi lo

/-- The order of the maximum size of an obstructing relation. -/
theorem formula_bounds (large : 8 ≤ r) (tail : a+4 = r)
    (pos : ∀ i ∈ Ico 1 r, 0 < d i) (ab : a < b)
    (active : ∀ i, i ∈ [a,b] ↔ 1 ≤ i ∧ i < r ∧ 1 < d i)
    (fit : d a * d b ≤ n) :
    formula r n a b d ≤ (2*r)^b * relationMaximum r n d ∧
    relationMaximum r n d ≤ formula r n a b d :=
  ⟨formula_lower large tail pos ab active fit, formula_upper large tail pos ab active fit⟩

/-- The corresponding generalized star Turán number. -/
theorem formula_stars (large : 8 ≤ r) (tail : a+4 = r)
    (pos : ∀ i ∈ Ico 1 r, 0 < d i) (ab : a < b)
    (active : ∀ i, i ∈ [a,b] ↔ 1 ≤ i ∧ i < r ∧ 1 < d i)
    (fit : d a * d b ≤ n) (room : r ≤ n) :
    formula r n a b d ≤ (2*r)^b * (realizationFactor r * starMaximum r n d) ∧
    starMaximum r n d ≤ upperFactor r * formula r n a b d := by
  have ha := (active a).mp (by simp)
  have transfer := maxima_reduction r n d room pos ⟨a, mem_Ico.mpr ⟨ha.1,ha.2.1⟩,ha.2.2⟩
  have bounds := formula_bounds large tail pos ab active fit
  exact ⟨bounds.1.trans (Nat.mul_le_mul_left _ transfer.2),
    transfer.1.trans (Nat.mul_le_mul_left _ bounds.2)⟩

end Stars.FourTail
