import GrekosFourDefs
import Conjectures.GrekosGrowthSeparation

/-!
# Protecting a mark in three-term sums

Adapt the intact-digit and carry arguments of the Grekos order-growth
construction (GrekosGrowthSeparation and GrekosGrowthCarry). Using
different mark digits in two bands handles repeated occurrences without
changing the exclusion interval of the original alphabet.
-/

namespace GrekosFour
open GrekosOrderGrowth GrekosOrderGrowth.Block Finset

variable {A : Set ℕ} {X M b : ℕ} {B : Finset ℕ}

/-- Even six terms with two exceptions each leave an intact digit in
either prescribed band of seventeen places. -/
private theorem intact_band (x y : Fin 3 → ℕ)
    (hx : ∀ j, (bad X M B 34 (x j)).card ≤ 2)
    (hy : ∀ j, (bad X M B 34 (y j)).card ≤ 2)
    (a : ℕ) (ha : a ≤ 17) :
    ∃ i ∈ Ico a (a + 17), (∀ j, digit X M i (x j) ∈ B) ∧
      ∀ j, digit X M i (y j) ∈ B := by
  let faults (z : Fin 3 → ℕ) := univ.biUnion fun j => bad X M B 34 (z j)
  have size (z : Fin 3 → ℕ) (hz : ∀ j, (bad X M B 34 (z j)).card ≤ 2) :
      (faults z).card ≤ 6 :=
    (card_biUnion_le_card_mul _ _ 2 (fun j _ => hz j)).trans (by simp)
  have lt : (faults x ∪ faults y).card < (Ico a (a + 17)).card := by
    rw [Nat.card_Ico]
    exact (card_union_le _ _).trans_lt
      ((Nat.add_le_add (size x hx) (size y hy)).trans_lt (by omega))
  obtain ⟨i, hi, out⟩ := not_subset.mp (fun h => lt.not_ge (card_le_card h))
  have bound : i ∈ range 34 := mem_range.mpr (by have := (mem_Ico.mp hi).2; omega)
  have ok (z : Fin 3 → ℕ) (h : i ∉ faults z) (j) : digit X M i (z j) ∈ B := by
    by_contra no
    exact h (mem_biUnion.mpr ⟨j, mem_univ _, mem_filter.mpr ⟨bound, no⟩⟩)
  exact ⟨i, hi, ok x (fun e => out (mem_union_left _ e)), ok y (fun e => out (mem_union_right _ e))⟩

/-- Quotient at a single place, keeping the carry in the range 0 to 3. -/
private theorem sum_digit (X M i : ℕ) (x : Fin 3 → ℕ) :
    ∃ c ≤ 3, (∑ j, digit X M i (x j)) + c ≡
      (∑ j, x j) / place X M i [MOD M] := by
  obtain ⟨c, hc, eq⟩ := carry 0 (place X M i) x
  simp only [zero_add, Nat.zero_div] at eq
  refine ⟨c, hc, ?_⟩
  rw [eq]
  exact (sum_congruent fun j => Nat.mod_modEq _ _).add_right c

private def erase_mark (b : ℕ) (x : Fin 3 → ℕ) (j : Fin 3) :=
  if x j = b then 0 else x j

private def copies (b : ℕ) (x : Fin 3 → ℕ) :=
  (univ.filter fun j => x j = b).card

/-- At a fixed place, the removed contribution is one copy of the mark
digit for each occurrence, before applying any carries. -/
private theorem digit_split (X M i b : ℕ) (x : Fin 3 → ℕ) :
    (∑ j, digit X M i (x j)) = (∑ j, digit X M i (erase_mark b x j)) +
      copies b x * digit X M i b := by
  have count : copies b x * digit X M i b =
      ∑ j, if x j = b then digit X M i b else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul]
    rfl
  rw [count, ← sum_add_distrib]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : x j = b
  · simp [erase_mark, h, digit]
  simp [erase_mark, h]

private theorem collision (s : Alphabet 5 M B) (x y : Fin 3 → ℕ) (i : ℕ)
    (hx : ∀ j, digit X M i (erase_mark b x j) ∈ B)
    (hy : ∀ j, digit X M i (y j) ∈ B)
    (marked : 16 ≤ copies b x * digit X M i b ∧ copies b x * digit X M i b ≤ 24)
    (eq : ∑ j, y j = ∑ j, x j) : False := by
  obtain ⟨c, hc, cy⟩ := sum_digit X M i y
  obtain ⟨d, hd, dx⟩ := sum_digit X M i x
  rw [eq] at cy
  rw [digit_split X M i b x] at dx
  have congr := Int.natCast_modEq_iff.mpr (cy.trans dx.symm)
  push_cast at congr
  let t : ℤ := ↑(copies b x * digit X M i b) + d - c
  refine s.exclude _ _ hy hx t (by unfold t; omega) (by unfold t; omega) ?_
  unfold t
  push_cast
  convert congr.sub_right ((∑ j, (digit X M i (erase_mark b x j) : ℤ)) + c) using 1 <;> ring

/-- A triple containing b has no representation by three terms avoiding
b. Use digit 16 for one copy and digit 8 for two or three copies. -/
theorem triple_isolation (s : Alphabet 5 M B)
    (first : ∀ i < 17, digit X M i b = 16)
    (second : ∀ i, 17 ≤ i → i < 34 → digit X M i b = 8)
    (few : ∀ a ∈ A, a ≠ b → (bad X M B 34 a).card ≤ 2) :
    Protected A b := by
  intro u hu v hv h
  obtain ⟨y, hy, eq⟩ := rep_iff_mem.mpr h
  let x (j : Fin 3) := if j = 0 then b else if j = 1 then u else v
  have sum : ∑ j, y j = ∑ j, x j := by
    rw [Fin.sum_univ_three x]
    exact eq
  have pos : 0 < copies b x :=
    card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ _, rfl⟩⟩
  have upper : copies b x ≤ 3 := (card_le_univ _).trans (by simp)
  have hx (j) : (bad X M B 34 (erase_mark b x j)).card ≤ 2 := by
    unfold erase_mark
    split
    · have zero : bad X M B 34 0 = ∅ := by simp [bad, digit, s.zero]
      simp [zero]
    next ne =>
      apply few _ _ ne
      unfold x at ne ⊢
      split
      · exact (ne (by simp [*])).elim
      split
      · exact hu
      exact hv
  have bound (j) : (bad X M B 34 (y j)).card ≤ 2 := few _ (hy j).1 (hy j).2
  by_cases single : copies b x = 1
  · obtain ⟨i, hi, a, c⟩ := intact_band _ _ hx bound 0 (by decide)
    refine collision s x y i a c ?_ sum
    rw [single, first i (mem_Ico.mp hi).2]
    decide
  obtain ⟨i, hi, a, c⟩ := intact_band _ _ hx bound 17 le_rfl
  refine collision s x y i a c ?_ sum
  rw [second i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2]
  omega

end GrekosFour
