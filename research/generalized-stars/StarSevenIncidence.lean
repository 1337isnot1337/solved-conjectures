import StarSevenDefs

/-!
# Counting incidences in a light family of four-cliques

Each vertex contributes at most two incidences unless its clique degree
is three. Combining this bound with the group counts determines the
numbers of vertices, cliques, high vertices and groups at equality.
-/

namespace Stars
open Finset

variable {A : Type*} [DecidableEq A] {E : Finset (Finset A)} {V : Finset A}

/-- Only vertices of degree three can contribute a third incidence. -/
theorem seven_incidence (u : Uniform E 4) (onV : ∀ F ∈ E, F ⊆ V)
    (light : ∀ x : A, linkDegree E {x} ≤ 3) :
    4 * E.card ≤ 2 * V.card + (sevenHigh V E).card := by
  have count := sum_linkDegree_on u 1 V onV
  rw [powersetCard_one, sum_map, Nat.choose_one_right, mul_comm] at count
  have base : ∑ _ ∈ V, (2 : ℕ) = 2 * V.card := by simp [mul_comm]
  rw [← count, sevenHigh, card_filter, ← base, ← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have := light x
  change linkDegree E {x} ≤ 2 + if linkDegree E {x} = 3 then 1 else 0
  split <;> omega

/-- The incidence and group bounds force strict inequality except
possibly on nine vertices, with two groups and six high vertices. -/
theorem seven_arithmetic {n m h q : ℕ} (large : 5 ≤ n)
    (inc : 4*m ≤ 2*n+h) (families : 3*q ≤ m) (pts : h ≤ 3*q) :
    m ≤ rounded n 5 4 ∧ (m = rounded n 5 4 → n = 9 ∧ m = 6 ∧ h = 6 ∧ q = 2) := by
  unfold rounded
  rw [show Nat.choose 5 4 = 5 by decide]
  by_cases rem : n % 5 = 4
  · rw [rem, Nat.choose_self]
    omega
  rw [Nat.choose_eq_zero_of_lt (show n % 5 < 4 by omega)]
  refine ⟨by omega, fun eq => ?_⟩
  have blocks : n / 5 = 1 := by omega
  have few : q ≤ 1 := by omega
  omega

end Stars
