import Conjectures.MisereDominationGame.Heap

/-! # Single-heap and two-heap consequences of the outcome rule -/

namespace MisereDominationGame

instance : DecidablePred isP := fun x => by unfold isP PN; infer_instance

/-- A single heap (a bordered run) is a P-position exactly at lengths 1, 5 and the lengths
at least 10 congruent to 2 modulo 4. -/
theorem isP_single (m : ℕ) : isP (sig m) ↔ m = 1 ∨ m = 5 ∨ (10 ≤ m ∧ m % 4 = 2) := by
  constructor
  · intro hP; prep; gsig m; crunch
  · intro hm; prep; gsig m; crunch

theorem path_no_endpoint (n : ℕ) (hn : n = 1 ∨ n = 5 ∨ n % 4 = 2) : ¬ isP (sig (n - 2)) := by
  prep; gsig (n - 2); intro hQ; crunch

theorem path_no_split (n a b : ℕ) (hn : n = 1 ∨ n = 5 ∨ n % 4 = 2) (hab : a + b + 3 = n) :
    ¬ isP (sig a + sig b) := by
  prep; gsig a; gsig b; intro hQ; crunch

theorem path_witness (n : ℕ) (h1 : 1 ≤ n) (hn : ¬ (n = 1 ∨ n = 5 ∨ n % 4 = 2)) :
    isP (sig (n - 2)) ∨ ∃ a b, a + b + 3 = n ∧ isP (sig a + sig b) := by
  have h4 : n % 4 = 0 ∨ n % 4 = 1 ∨ n % 4 = 3 := by omega
  rcases h4 with h4 | h4 | h4
  · by_cases h12 : 12 ≤ n
    · left; prep; gsig (n - 2); crunch
    · have : n = 4 ∨ n = 8 := by omega
      rcases this with rfl | rfl
      · right; exact ⟨0, 1, rfl, by decide⟩
      · right; exact ⟨0, 5, rfl, by decide⟩
  · by_cases h13 : 13 ≤ n
    · right; refine ⟨0, n - 3, by omega, ?_⟩
      rw [sig_zero, zero_add]; prep; gsig (n - 3); crunch
    · have : n = 9 := by omega
      subst this; right; exact ⟨3, 3, rfl, by decide⟩
  · by_cases h15 : 15 ≤ n
    · right; refine ⟨(n - 3) / 2, (n - 3) / 2, by omega, ?_⟩
      prep; gsig ((n - 3) / 2); crunch
    · have : n = 3 ∨ n = 7 ∨ n = 11 := by omega
      rcases this with rfl | rfl | rfl
      · left; decide
      · left; decide
      · right; exact ⟨2, 6, rfl, by decide⟩

end MisereDominationGame
