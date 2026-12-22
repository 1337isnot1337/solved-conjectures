import Conjectures.DukesRevstackAllOrders.Dominated
import Conjectures.DukesRevstackAllOrders.Mission
import Conjectures.DukesRevstackFiniteInterlacing
import Conjectures.DukesRevstackFiniteStart

/-! # Dukes's revstack interlacing conjecture for every order

For every `n ≥ 3` the descent polynomials of the permutations of sizes `n` and
`n + 1` that are sorted by `n - 2` and `n - 1` revstack passes have a simple root
at zero and otherwise only simple negative roots, and the negative roots strictly
interlace (Dukes, Conjecture 5.6).

The transitions `3 → 4` to `127 → 128` are `DukesRevstack.finite_interlacing`.
For `n ≥ 128` the remainder in the recurrence is dominated at every negative root
(`remainderDominated`), and the induction step is
`DukesRevstack.literal_revstack_interlacing_step`. -/

open Polynomial
open scoped BigOperators

namespace DukesRevstackAllOrders

open DukesRevstack

/-- Every transition from order 127 on. -/
theorem interlaces_from_127 (n : ℕ) (hn : 127 ≤ n) : literalInterlaces n := by
  induction n, hn using Nat.le_induction with
  | base => exact finite_interlacing 127 (by norm_num) le_rfl
  | succ n hn ih =>
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    obtain ⟨_, a, _, ha, _, hneg, _, _, hfac⟩ := ih
    rw [revstackDescentPolynomial_eq (k + 1 + 1) (by omega)] at hfac
    have hred := mul_left_cancel₀ X_ne_zero hfac
    obtain ⟨b, hb, hbneg, hinter, h1, h2⟩ := literal_revstack_interlacing_step (k + 1 + 1)
      (by omega) (remainderDominated _ (by omega)) a ha hneg hred
    exact ⟨a, b, ha, hb, hneg, hbneg, hinter, h1, h2⟩

/-- **Dukes's Conjecture 5.6** for every `n ≥ 3`. -/
theorem dukes_conjecture (n : ℕ) (hn : 3 ≤ n) : literalInterlaces n := by
  rcases Nat.le_total n 127 with h | h
  · exact finite_interlacing n hn h
  · exact interlaces_from_127 n h

/-- The Prove2Me form of the conjecture, for the definitions in `Mission`. -/
theorem negative_roots_interlace (m : ℕ) (hm : 2 ≤ m) :
    ∃ r : Fin m → ℝ, ∃ s : Fin (m+1) → ℝ,
      StrictMono r ∧ StrictMono s ∧ (∀ i, r i < 0) ∧ (∀ j, s j < 0) ∧
      Mission.revPoly (m+1)=Polynomial.X*(∏ i, (Polynomial.X-Polynomial.C (r i))) ∧
      Mission.revPoly (m+2)=Polynomial.X*(∏ j, (Polynomial.X-Polynomial.C (s j))) ∧
      ∀ i : Fin m, s i.castSucc < r i ∧ r i < s i.succ := by
  obtain ⟨r, s, hr, hs, hrneg, hsneg, hinter, h1, h2⟩ := dukes_conjecture (m + 1) (by omega)
  exact ⟨r, s, hr, hs, hrneg, hsneg, (Mission.revPoly_eq _).trans h1,
    (Mission.revPoly_eq _).trans h2, hinter⟩

end DukesRevstackAllOrders
