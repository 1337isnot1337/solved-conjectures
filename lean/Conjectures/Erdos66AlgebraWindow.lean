module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/AlgebraWindow.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66AlgebraOuter

/-!
Section 4.2. A fixed residue occurs either the floor or the ceiling number
of times in an arbitrary integer interval. This includes empty intervals.
-/

@[expose] public section

namespace Erdos66.Digit.Cut

open Finset

variable {q u : ℕ}

def window (q a l u : ℕ) : Finset ℕ :=
  (range l).filter fun j ↦ (a + j) % q = u

theorem mem_window {a l j : ℕ} :
    j ∈ window q a l u ↔ j < l ∧ (a + j) % q = u := by
  rw [window, mem_filter, mem_range]

theorem window_lower (hq : 0 < q) (hu : u < q) (a l : ℕ) :
    l / q ≤ (window q a l u).card := by
  let r := (u + q - a % q) % q
  have hr : r < q := Nat.mod_lt _ hq
  have ha : (a + r) % q = u := by
    have ham := Nat.mod_lt a hq
    unfold r
    rw [← Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_sub_cancel' (by omega),
      Nat.add_mod_right, Nat.mod_eq_of_lt hu]
  rw [← card_range (l / q)]
  apply card_le_card_of_injOn (fun i ↦ r + q * i)
  · intro i hi
    have h := (Nat.le_div_iff_mul_le hq).mp (show i + 1 ≤ l / q from mem_range.mp hi)
    rw [Nat.succ_mul, mul_comm i] at h
    change r + q * i ∈ window q a l u
    rw [mem_window, ← add_assoc, Nat.add_mul_mod_self_left]
    exact ⟨by omega, ha⟩
  · intro i _ j _ he
    exact Nat.eq_of_mul_eq_mul_left hq (Nat.add_left_cancel he)

theorem window_upper (q a l u : ℕ) : (window q a l u).card ≤ l / q + 1 := by
  rw [← card_range (l / q + 1)]
  apply card_le_card_of_injOn (fun j ↦ j / q)
  · intro i hi
    exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_window.mp hi).1.le))
  · intro i hi j hj he
    have h : a + i ≡ a + j [MOD q] :=
      (mem_window.mp hi).2.trans (mem_window.mp hj).2.symm
    change i / q = j / q at he
    have hm : i % q = j % q := Nat.ModEq.add_left_cancel' a h
    calc
      _ = i % q + q * (i / q) := (Nat.mod_add_div _ _).symm
      _ = _ := by rw [hm, he, Nat.mod_add_div]

theorem quotient_bounds (hq : 0 < q) (l : ℕ) :
    (l : ℝ) / q - 1 ≤ (↑(l / q) : ℝ) ∧ (↑(l / q) : ℝ) ≤ (l : ℝ) / q := by
  have hq' : 0 < (q : ℝ) := Nat.cast_pos.mpr hq
  constructor
  · rw [sub_le_iff_le_add, div_le_iff₀ hq', add_mul, one_mul, mul_comm]
    have hh := Nat.mod_add_div l q
    have hr := Nat.mod_lt l hq
    exact_mod_cast (show l ≤ q * (l / q) + q by omega)
  · rw [le_div_iff₀ hq']
    exact_mod_cast Nat.div_mul_le_self l q

theorem window_bounds (hq : 0 < q) (hu : u < q) (a l : ℕ) :
    (l : ℝ) / q - 1 ≤ ((window q a l u).card : ℝ) ∧
      ((window q a l u).card : ℝ) ≤ (l : ℝ) / q + 1 := by
  obtain ⟨h1, h2⟩ := quotient_bounds hq l
  exact ⟨h1.trans (Nat.cast_le.mpr (window_lower hq hu a l)),
    le_trans (Nat.cast_le.mpr (window_upper q a l u))
      (by rw [Nat.cast_add, Nat.cast_one]; exact add_le_add_left h2 _)⟩

theorem lower_fibers {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    {g : α → β} {b : ℝ} (hm : Set.MapsTo g s t)
    (h : ∀ y ∈ t, b ≤ ((s.filter fun x ↦ g x = y).card : ℝ)) :
    b * t.card ≤ (s.card : ℝ) := by
  rw [card_eq_sum_card_fiberwise hm, Nat.cast_sum]
  exact le_trans (le_of_eq (by rw [sum_const, nsmul_eq_mul, mul_comm] :
    b * t.card = ∑ _ ∈ t, b)) (sum_le_sum h)

theorem upper_fibers {α β : Type*} [DecidableEq β] {s : Finset α} {t : Finset β}
    {g : α → β} {b : ℝ} (hm : Set.MapsTo g s t)
    (h : ∀ y ∈ t, ((s.filter fun x ↦ g x = y).card : ℝ) ≤ b) :
    (s.card : ℝ) ≤ b * t.card := by
  rw [card_eq_sum_card_fiberwise hm, Nat.cast_sum]
  exact (sum_le_sum h).trans (by rw [sum_const, nsmul_eq_mul, mul_comm])

end Erdos66.Digit.Cut
