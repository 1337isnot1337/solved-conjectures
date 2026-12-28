import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Fin.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Integers whose differences divide them

For every `g` there are positive integers `b₀ < ⋯ < b_{g-1}` with `b j - b i ∣ b j` for `i < j`.
-/

namespace TournamentRank

theorem exists_difference_divisors (g : ℕ) : ∃ b : Fin g → ℕ, StrictMono b ∧ (∀ i, 0 < b i) ∧
    ∀ i j, i < j → b j - b i ∣ b j := by
  induction g with
  | zero => exact ⟨fun _ => 1, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ g ih =>
    obtain ⟨b, hb, hpos, hdvd⟩ := ih
    have hL : ∀ i, b i ∣ ∏ i, b i := fun i => Finset.dvd_prod_of_mem b (Finset.mem_univ i)
    have hL0 : 0 < ∏ i, b i := Finset.prod_pos fun i _ => hpos i
    refine ⟨Fin.cons (∏ i, b i) fun i => (∏ i, b i) + b i, ?_, ?_, ?_⟩
    · intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd hij (lt_irrefl _)
        | succ j => simpa using hpos j
      | succ i =>
        induction j using Fin.cases with
        | zero => exact absurd hij (Fin.not_lt_zero _)
        | succ j => simpa using hb (Fin.succ_lt_succ_iff.1 hij)
    · intro i
      induction i using Fin.cases with
      | zero => simpa using hL0
      | succ i => simpa using Or.inl hL0
    · intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd hij (lt_irrefl _)
        | succ j => simpa using hL j
      | succ i =>
        induction j using Fin.cases with
        | zero => exact absurd hij (Fin.not_lt_zero _)
        | succ j =>
          have h := hdvd i j (Fin.succ_lt_succ_iff.1 hij)
          simpa [Nat.add_sub_add_left] using dvd_add (h.trans (hL j)) h

end TournamentRank
