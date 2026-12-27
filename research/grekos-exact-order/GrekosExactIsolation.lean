import GrekosExactDefs
import Conjectures.GrekosGrowthSeparation

/-!
# Protecting a mark with one band per multiplicity

Adapt the intact-digit and carry arguments of GrekosGrowthSeparation and
GrekosGrowthCarry. With r copies of the mark, use the band whose digit
is the integer quotient of 4(h+1) by r. The rounding loss is below r,
so the signed carry still leaves the sum in the forbidden interval.
-/

namespace GrekosExact
open GrekosOrderGrowth GrekosOrderGrowth.Block Finset

variable {A : Set ℕ} {X M b h : ℕ} {B : Finset ℕ}

/-- With two exceptional digits per summand a band of more than 4k
places contains an intact place for both k-term sums. -/
private theorem intact_band {L k : ℕ} (x y : Fin k → ℕ)
    (hx : ∀ j, (bad X M B L (x j)).card ≤ 2)
    (hy : ∀ j, (bad X M B L (y j)).card ≤ 2)
    (I : Finset ℕ) (sub : I ⊆ range L) (many : 4*k < I.card) :
    ∃ i ∈ I, (∀ j, digit X M i (x j) ∈ B) ∧
      ∀ j, digit X M i (y j) ∈ B := by
  let faults (z : Fin k → ℕ) := univ.biUnion fun j => bad X M B L (z j)
  have size (z : Fin k → ℕ) (hz : ∀ j, (bad X M B L (z j)).card ≤ 2) :
      (faults z).card ≤ k * 2 :=
    (card_biUnion_le_card_mul _ _ 2 (fun j _ => hz j)).trans (by simp)
  have lt : (faults x ∪ faults y).card < I.card := by
    exact (card_union_le _ _).trans_lt
      ((Nat.add_le_add (size x hx) (size y hy)).trans_lt (by omega))
  obtain ⟨i, hi, out⟩ := not_subset.mp (fun h => lt.not_ge (card_le_card h))
  have bound : i ∈ range L := sub hi
  have ok (z : Fin k → ℕ) (h : i ∉ faults z) (j) : digit X M i (z j) ∈ B := by
    by_contra no
    exact h (mem_biUnion.mpr ⟨j, mem_univ _, mem_filter.mpr ⟨bound, no⟩⟩)
  exact ⟨i, hi, ok x (fun e => out (mem_union_left _ e)), ok y (fun e => out (mem_union_right _ e))⟩

/-- The carry at a single place is between zero and the number of summands. -/
private theorem sum_digit {k : ℕ} (X M i : ℕ) (x : Fin k → ℕ) :
    ∃ c ≤ k, (∑ j, digit X M i (x j)) + c ≡
      (∑ j, x j) / place X M i [MOD M] := by
  obtain ⟨c, hc, eq⟩ := carry 0 (place X M i) x
  simp only [zero_add, Nat.zero_div] at eq
  refine ⟨c, hc, ?_⟩
  rw [eq]
  exact (sum_congruent fun j => Nat.mod_modEq _ _).add_right c

private def erase_mark {k : ℕ} (b : ℕ) (x : Fin k → ℕ) (j : Fin k) :=
  if x j = b then 0 else x j

private def copies {k : ℕ} (b : ℕ) (x : Fin k → ℕ) :=
  (univ.filter fun j => x j = b).card

/-- At a fixed place, the removed contribution is one copy of the mark
digit for each occurrence, before applying any carries. -/
private theorem digit_split {k : ℕ} (X M i b : ℕ) (x : Fin k → ℕ) :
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

private theorem collision {k : ℕ} (s : Alphabet (h+1) M B) (len : k = h-1) (x y : Fin k → ℕ) (i : ℕ)
    (hx : ∀ j, digit X M i (erase_mark b x j) ∈ B)
    (hy : ∀ j, digit X M i (y j) ∈ B)
    (marked : 3*(h+1) ≤ copies b x * digit X M i b ∧ copies b x * digit X M i b ≤ 4*(h+1))
    (eq : ∑ j, y j = ∑ j, x j) : False := by
  subst k
  obtain ⟨c, hc, cy⟩ := sum_digit X M i y
  obtain ⟨d, hd, dx⟩ := sum_digit X M i x
  rw [eq] at cy
  rw [digit_split X M i b x] at dx
  have congr := Int.natCast_modEq_iff.mpr (cy.trans dx.symm)
  push_cast at congr
  let t : ℤ := ↑(copies b x * digit X M i b) + d - c
  have deny := s.exclude
  rw [show h+1-2 = h-1 by omega] at deny
  refine deny _ _ hy hx t (by unfold t; omega) (by unfold t; omega) ?_
  unfold t
  push_cast
  convert congr.sub_right ((∑ j, (digit X M i (erase_mark b x j) : ℤ)) + c) using 1 <;> ring

/-- A sum of h−1 terms containing b cannot be represented without b
using the same number of terms. Repeated occurrences of b are allowed. -/
theorem isolation (hh : 3 ≤ h) (s : Alphabet (h+1) M B)
    (digits : ∀ r, 1 ≤ r → r ≤ h-1 → ∀ i, (r-1) * (4*h) ≤ i → i < r * (4*h) →
        digit X M i b = 4*(h+1)/r)
    (few : ∀ a ∈ A, a ≠ b → (bad X M B ((h-1)*(4*h)) a).card ≤ 2) :
    Protected h A b := by
  intro n hn also
  obtain ⟨u, hu, rfl⟩ := rep_iff_mem.mpr hn
  have len : h - 1 = h - 2 + 1 := by omega
  rw [len] at also
  obtain ⟨y, hy, eq⟩ := rep_iff_mem.mpr also
  let x : Fin (h - 2 + 1) → ℕ := Fin.cons b u
  have sum : ∑ j, y j = ∑ j, x j := by
    rw [Fin.sum_univ_succ x]
    simpa [x] using eq
  have hx (j) : (bad X M B ((h-1)*(4*h)) (erase_mark b x j)).card ≤ 2 := by
    unfold erase_mark
    split
    · have zero : bad X M B ((h-1)*(4*h)) 0 = ∅ := by simp [bad, digit, s.zero]
      simp [zero]
    next ne =>
      apply few _ _ ne
      cases j using Fin.cases with
      | zero => exact (ne (by simp [x])).elim
      | succ j => simpa [x] using hu j
  have bound (j) : (bad X M B ((h-1)*(4*h)) (y j)).card ≤ 2 :=
    few _ (hy j).1 (hy j).2
  let r := copies b x
  have pos : 1 ≤ r := card_pos.mpr ⟨0, mem_filter.mpr ⟨mem_univ _, by simp [x]⟩⟩
  have up : r ≤ h-1 := (card_le_univ _).trans (by simpa using len.symm.le)
  let I := Ico ((r-1)*(4*h)) (r*(4*h))
  have sub : I ⊆ range ((h-1)*(4*h)) := fun i hi =>
    mem_range.mpr ((mem_Ico.mp hi).2.trans_le (Nat.mul_le_mul_right _ up))
  have width : 4*(h-2+1) < I.card := by
    unfold I
    rw [Nat.card_Ico]
    have mul : (r-1)*(4*h) + 4*h = r*(4*h) := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel pos]
    omega
  obtain ⟨i, hi, a, c⟩ := intact_band _ _ hx bound I sub width
  refine collision s len.symm x y i a c ?_ sum
  rw [digits r pos up i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2]
  change 3*(h+1) ≤ r*(4*(h+1)/r) ∧ r*(4*(h+1)/r) ≤ 4*(h+1)
  have div := Nat.mod_add_div (4*(h+1)) r
  have loss := Nat.mod_lt (4*(h+1)) pos
  omega

end GrekosExact
