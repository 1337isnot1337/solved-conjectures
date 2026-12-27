/-
Copyright (c) 2026 Juan Pablo Traverso Gianini. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE-three-squares.
Authors: Juan Pablo Traverso Gianini
Developed with Claude Opus 5.5 in Claude Code.
https://github.com/jtraverso/three-squares-gauss-legendre/blob/783ec66b0db2ff2acf75cc2cd22a9e69737411b5/ThreeSquaresLib/Main.lean
Adaptation by OpenAI Codex and Cinna Davis for Lean 4.35.0.
Only the sufficient condition for integer squares is included.
Project imports use Conjectures.GaussLegendre. See LICENSE-three-squares.
-/
module

public import Conjectures.GaussLegendre.Arith

/-!
# The Gauss–Legendre criterion for sums of three integer squares

Use the integer sufficiency direction from the original proof. Remove factors
of four, then use the unimodular form with the arithmetic parameters.
-/

@[expose] public section

namespace ThreeSquares

/-- **Sufficiency.** A natural number not of the form `4^a (8 b + 7)` is a sum of three squares. -/
theorem sum_three_sq_of_not (n : ℕ) (h : ¬ ∃ a b : ℕ, n = 4 ^ a * (8 * b + 7)) :
    ∃ x y z : ℤ, x ^ 2 + y ^ 2 + z ^ 2 = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · exact ⟨0, 0, 0, by norm_num⟩
    by_cases h4 : n % 4 = 0
    · obtain ⟨m, rfl⟩ : ∃ m, n = 4 * m := ⟨n / 4, by omega⟩
      have hm : ¬ ∃ a b : ℕ, m = 4 ^ a * (8 * b + 7) := by
        rintro ⟨a, b, rfl⟩
        exact h ⟨a + 1, b, by ring⟩
      obtain ⟨x, y, z, hxyz⟩ := ih m (by omega) hm
      exact ⟨2 * x, 2 * y, 2 * z, by push_cast; rw [← hxyz]; ring⟩
    · have h8 : n % 8 ≠ 7 := by
        intro h8
        exact h ⟨0, n / 8, by omega⟩
      obtain ⟨a, b, ha, hd, hdvd⟩ := exists_param h4 h8
      exact sum_three_sq_of_dvd n ha hd hdvd

end ThreeSquares
