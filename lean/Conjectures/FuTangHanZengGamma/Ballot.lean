import Mathlib

/-!
# Ballot paths

A *ballot path* of length `r` is a word `h : Fin r → Bool × Bool`. Its `l`-th letter
`(down, up)` is read as "first go down by `down`, then go up by `up`". The path is
`Nonneg` when the height never becomes negative, including after the down half-steps.
After the substitution `height ↦ 2·height + parity` these are the usual ±1 ballot paths of
length `2r`, hence they are counted by the ballot numbers

`bal r h = (2h+1) (2r)! / ((r-h)! (r+h+1)!)`.

We prove this count by the obvious recursion on the last letter (`card_ballotSet`) and the
closed formula by induction (`bal_eq_balQ`).
-/

namespace FtzGamma

open Finset

/-- A letter of a ballot path: `(down, up)`. -/
abbrev Step := Bool × Bool

/-- Letter `l` of a path, with the neutral letter `(false, false)` outside the path. -/
def stepAt {r : ℕ} (h : Fin r → Step) (l : ℕ) : Step :=
  if hl : l < r then h ⟨l, hl⟩ else (false, false)

/-- Height of a path after its first `i` letters. -/
def height {r : ℕ} (h : Fin r → Step) (i : ℕ) : ℤ :=
  ∑ l ∈ range i, (((stepAt h l).2.toNat : ℤ) - (stepAt h l).1.toNat)

/-- The path never goes below `0`: at each letter the down half-step is allowed. -/
def Nonneg {r : ℕ} (h : Fin r → Step) : Prop :=
  ∀ i < r, ((stepAt h i).1.toNat : ℤ) ≤ height h i

open Classical in
/-- Nonnegative paths of length `r` ending at height `H`. -/
noncomputable def ballotSet (r H : ℕ) : Finset (Fin r → Step) :=
  univ.filter fun h => Nonneg h ∧ height h r = H

lemma height_succ {r : ℕ} (h : Fin r → Step) (i : ℕ) :
    height h (i + 1) = height h i + (stepAt h i).2.toNat - (stepAt h i).1.toNat := by
  rw [height, sum_range_succ, ← height]; ring

lemma Nonneg.height_nonneg {r : ℕ} {h : Fin r → Step} (hh : Nonneg h) : 0 ≤ height h r := by
  cases r with
  | zero => simp [height]
  | succ r =>
    rw [height_succ]
    have := hh r (Nat.lt_succ_self r)
    have : (0 : ℤ) ≤ (stepAt h r).2.toNat := by positivity
    linarith

section snoc

variable {r : ℕ} (h : Fin r → Step) (x : Step)

lemma stepAt_snoc_of_lt {l : ℕ} (hl : l < r) :
    stepAt (Fin.snoc h x : Fin (r + 1) → Step) l = stepAt h l := by
  have : (⟨l, by omega⟩ : Fin (r + 1)) = Fin.castSucc ⟨l, hl⟩ := rfl
  simp only [stepAt, hl, Nat.lt_succ_of_lt hl, dite_true, this, Fin.snoc_castSucc]

lemma stepAt_snoc_self : stepAt (Fin.snoc h x : Fin (r + 1) → Step) r = x := by
  have : (⟨r, by omega⟩ : Fin (r + 1)) = Fin.last r := rfl
  simp only [stepAt, Nat.lt_succ_self, dite_true, this, Fin.snoc_last]

lemma height_snoc_of_le {i : ℕ} (hi : i ≤ r) :
    height (Fin.snoc h x : Fin (r + 1) → Step) i = height h i :=
  sum_congr rfl fun l hl => by rw [stepAt_snoc_of_lt h x (by simp at hl; omega)]

lemma height_snoc_succ :
    height (Fin.snoc h x : Fin (r + 1) → Step) (r + 1) = height h r + x.2.toNat - x.1.toNat := by
  rw [height_succ, height_snoc_of_le h x le_rfl, stepAt_snoc_self]

lemma nonneg_snoc :
    Nonneg (Fin.snoc h x : Fin (r + 1) → Step) ↔ Nonneg h ∧ (x.1.toNat : ℤ) ≤ height h r := by
  constructor
  · intro hh
    refine ⟨fun i hi => ?_, ?_⟩
    · have := hh i (by omega)
      rwa [stepAt_snoc_of_lt h x hi, height_snoc_of_le h x hi.le] at this
    · have := hh r (by omega)
      rwa [stepAt_snoc_self, height_snoc_of_le h x le_rfl] at this
  · rintro ⟨hh, hx⟩ i hi
    rcases Nat.lt_or_ge i r with hir | hir
    · rw [stepAt_snoc_of_lt h x hir, height_snoc_of_le h x hir.le]; exact hh i hir
    · obtain rfl : i = r := by omega
      rw [stepAt_snoc_self, height_snoc_of_le h x le_rfl]; exact hx

end snoc

/-- The ballot numbers, by their recursion on the last letter. -/
def bal : ℕ → ℕ → ℕ
  | 0, h => if h = 0 then 1 else 0
  | r + 1, 0 => bal r 0 + bal r 1
  | r + 1, h + 1 => bal r h + 2 * bal r (h + 1) + bal r (h + 2)

open Classical in
lemma card_filter_step (r H d u : ℕ) :
    (univ.filter fun h : Fin r → Step =>
        Nonneg h ∧ (d : ℤ) ≤ height h r ∧ height h r + u - d = H).card
      = if u ≤ H then (ballotSet r (H + d - u)).card else 0 := by
  split_ifs with hu
  · congr 1
    refine filter_congr fun h _ => ?_
    have : ((H + d - u : ℕ) : ℤ) = H + d - u := by rw [Nat.cast_sub (by omega)]; push_cast; ring
    rw [this]
    constructor
    · rintro ⟨h1, -, h3⟩; exact ⟨h1, by linarith⟩
    · rintro ⟨h1, h3⟩
      refine ⟨h1, ?_, by linarith⟩
      have : (u : ℤ) ≤ H := by exact_mod_cast hu
      linarith
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro h - ⟨-, h2, h3⟩
    have : (H : ℤ) < u := by exact_mod_cast (Nat.lt_of_not_le hu)
    linarith

open Classical in
lemma card_ballotSet_succ (r H : ℕ) :
    (ballotSet (r + 1) H).card
      = (ballotSet r H).card + (if 1 ≤ H then (ballotSet r (H - 1)).card else 0)
        + (ballotSet r (H + 1)).card + (if 1 ≤ H then (ballotSet r H).card else 0) := by
  have key : (ballotSet (r + 1) H).card = ∑ x : Step,
      (univ.filter fun h : Fin r → Step =>
        Nonneg h ∧ ((x.1.toNat : ℕ) : ℤ) ≤ height h r
          ∧ height h r + (x.2.toNat : ℕ) - (x.1.toNat : ℕ) = H).card := by
    rw [ballotSet, card_filter]
    rw [← Fintype.sum_equiv (Fin.snocEquiv fun _ => Step) _ _ (fun _ => rfl),
      Fintype.sum_prod_type]
    refine sum_congr rfl fun x _ => ?_
    rw [card_filter]
    refine sum_congr rfl fun h _ => ?_
    change (if Nonneg (Fin.snoc h x : Fin (r + 1) → Step)
      ∧ height (Fin.snoc h x : Fin (r + 1) → Step) (r + 1) = H then 1 else 0) = _
    rw [nonneg_snoc, height_snoc_succ]
    simp only [and_assoc]
  rw [key]
  simp only [card_filter_step]
  rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool]
  simp only [Bool.toNat_true, Bool.toNat_false, Nat.add_zero, Nat.sub_zero,
    Nat.zero_le, ite_true]
  rw [show H + 1 - 1 = H by omega]
  ring

/-- The number of nonnegative paths of length `r` ending at height `H` is `bal r H`. -/
theorem card_ballotSet (r H : ℕ) : (ballotSet r H).card = bal r H := by
  induction r generalizing H with
  | zero =>
    classical
    have hmem : ∀ h : Fin 0 → Step, h ∈ ballotSet 0 H ↔ H = 0 := by
      intro h
      rw [ballotSet, mem_filter]
      simp only [mem_univ, true_and, height, range_zero, sum_empty]
      constructor
      · rintro ⟨-, h0⟩; exact_mod_cast h0.symm
      · intro h0; exact ⟨fun i hi => absurd hi (Nat.not_lt_zero _), by simp [h0]⟩
    by_cases hH : H = 0
    · rw [show ballotSet 0 H = univ from eq_univ_of_forall fun h => (hmem h).mpr hH]
      simp [bal, hH]
    · rw [show ballotSet 0 H = ∅ from eq_empty_of_forall_notMem fun h hh => hH ((hmem h).mp hh)]
      simp [bal, hH]
  | succ r ih =>
    rw [card_ballotSet_succ]
    simp only [ih]
    cases H with
    | zero => simp [bal]
    | succ H => simp [bal]; ring

lemma bal_eq_zero {r h : ℕ} (hrh : r < h) : bal r h = 0 := by
  induction r generalizing h with
  | zero => simp only [bal]; split_ifs <;> omega
  | succ r ih =>
    obtain ⟨h, rfl⟩ : ∃ h', h = h' + 1 := ⟨h - 1, by omega⟩
    simp only [bal, ih (by omega : r < h), ih (by omega : r < h + 1), ih (by omega : r < h + 2)]

open Nat

/-- The closed form of the ballot numbers. -/
noncomputable def balQ (r h : ℕ) : ℚ :=
  (2 * (h : ℚ) + 1) * ((2 * r)! : ℚ) / (((r - h)! : ℚ) * ((r + h + 1)! : ℚ))

lemma balQ_eq {r h x y z : ℕ} (hx : r - h = x) (hy : r + h + 1 = y) (hz : 2 * r = z) :
    balQ r h = (2 * (h : ℚ) + 1) * (z ! : ℚ) / ((x ! : ℚ) * (y ! : ℚ)) := by
  rw [balQ, hx, hy, hz]

/-- `bal r h = (2h+1)(2r)!/((r-h)!(r+h+1)!)` for `h ≤ r`. -/
theorem bal_eq_balQ {r h : ℕ} (hhr : h ≤ r) : (bal r h : ℚ) = balQ r h := by
  induction r generalizing h with
  | zero =>
    obtain rfl : h = 0 := by omega
    simp [bal, balQ]
  | succ r ih =>
    cases h with
    | zero =>
      simp only [bal, Nat.cast_add]
      rcases Nat.eq_zero_or_pos r with rfl | hr
      · rw [ih le_rfl]; simp [bal, balQ, Nat.factorial]
      · obtain ⟨a, rfl⟩ : ∃ a, r = a + 1 := ⟨r - 1, by omega⟩
        rw [ih (by omega), ih (by omega),
          balQ_eq (x := a + 1) (y := a + 2) (z := 2 * a + 2) (by omega) (by omega) (by omega),
          balQ_eq (x := a) (y := a + 3) (z := 2 * a + 2) (by omega) (by omega) (by omega),
          balQ_eq (x := a + 2) (y := a + 3) (z := 2 * a + 4) (by omega) (by omega) (by omega)]
        simp only [Nat.factorial_succ]
        push_cast
        field_simp
        ring
    | succ h =>
      simp only [bal, Nat.cast_add, Nat.cast_mul]
      rcases Nat.lt_or_ge (h + 1) r with h1 | h1
      · obtain ⟨a, rfl⟩ : ∃ a, r = h + 2 + a := ⟨r - h - 2, by omega⟩
        rw [ih (by omega), ih (by omega), ih (by omega),
          balQ_eq (x := a + 2) (y := 2 * h + a + 3) (z := 2 * h + 2 * a + 4)
            (by omega) (by omega) (by omega),
          balQ_eq (x := a + 1) (y := 2 * h + a + 4) (z := 2 * h + 2 * a + 4)
            (by omega) (by omega) (by omega),
          balQ_eq (x := a) (y := 2 * h + a + 5) (z := 2 * h + 2 * a + 4)
            (by omega) (by omega) (by omega),
          balQ_eq (x := a + 2) (y := 2 * h + a + 5) (z := 2 * h + 2 * a + 6)
            (by omega) (by omega) (by omega)]
        simp only [Nat.factorial_succ]
        push_cast
        field_simp
        ring
      · rcases Nat.eq_or_lt_of_le h1 with h2 | h2
        · -- `r = h + 1`
          subst h2
          rw [ih (by omega), ih (by omega), bal_eq_zero (by omega),
            balQ_eq (x := 1) (y := 2 * h + 2) (z := 2 * h + 2) (by omega) (by omega) (by omega),
            balQ_eq (x := 0) (y := 2 * h + 3) (z := 2 * h + 2) (by omega) (by omega) (by omega),
            balQ_eq (x := 1) (y := 2 * h + 4) (z := 2 * h + 4) (by omega) (by omega) (by omega)]
          simp only [Nat.factorial_succ, Nat.factorial_zero]
          push_cast
          field_simp
          ring
        · -- `r = h`
          obtain rfl : r = h := by omega
          rw [ih le_rfl, bal_eq_zero (by omega), bal_eq_zero (by omega),
            balQ_eq (x := 0) (y := 2 * r + 1) (z := 2 * r) (by omega) (by omega) (by omega),
            balQ_eq (x := 0) (y := 2 * r + 3) (z := 2 * r + 2) (by omega) (by omega) (by omega)]
          simp only [Nat.factorial_succ, Nat.factorial_zero]
          push_cast
          field_simp
          ring

end FtzGamma
