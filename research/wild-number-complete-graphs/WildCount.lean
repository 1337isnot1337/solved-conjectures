import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith

/-!
# From local prices and path costs to five starts

The finite incidence hypotheses are explicit. The interpretation of a path, a slot and
an extension in a one-factorization is the written part of the argument.
-/

namespace WildCount
open Finset

/-- Across the high-scoring extensions, the total charge on each slot is at most
its capacity. This includes the two absent colours as one pooled slot. -/
theorem atMostFive {Y J : Type} (high : Finset Y) (slots : Finset J)
    (charge : Y → J → ℕ) (cap : J → ℕ) (t : ℕ)
    (cost : ∀ y ∈ high, t ≤ ∑ j ∈ slots, charge y j)
    (capacity : ∀ j ∈ slots, (∑ y ∈ high, charge y j) ≤ cap j)
    (budget : (∑ j ∈ slots, cap j) < 6 * t) :
    high.card ≤ 5 := by
  have h : high.card * t < 6 * t := calc
    _ = ∑ _ ∈ high, t := by simp
    _ ≤ ∑ y ∈ high, ∑ j ∈ slots, charge y j := sum_le_sum cost
    _ = ∑ j ∈ slots, ∑ y ∈ high, charge y j := sum_comm
    _ ≤ ∑ j ∈ slots, cap j := sum_le_sum capacity
    _ < _ := budget
  by_contra! h'
  exact (not_lt_of_ge (Nat.mul_le_mul_right t h')) h

/-- Summing the lower path bound cancels the centred cost. Each five-set
has the same number of preimages under the map forgetting order and the last vertex. -/
theorem incidences {P X : Type} [DecidableEq X]
    (paths : Finset P) (cores : Finset X) (core : P → X)
    (w : X → ℤ) (cost : P → ℤ) (size : paths.card = 3603600)
    (maps : ∀ p ∈ paths, core p ∈ cores)
    (fibres : ∀ x ∈ cores, (paths.filter fun p => core p = x).card = 1200)
    (centred : ∑ p ∈ paths, cost p = 0)
    (bound : ∀ p ∈ paths, 80777 ≤ cost p + 10000000 * w (core p)) :
    25 ≤ ∑ x ∈ cores, w x := by
  have hw : (∑ p ∈ paths, w (core p)) = 1200 * ∑ x ∈ cores, w x := by
    rw [← sum_fiberwise_of_maps_to maps, mul_sum]
    refine sum_congr rfl fun x hx => ?_
    calc
      _ = ∑ _ ∈ paths.filter (fun p => core p = x), w x := by
        exact sum_congr rfl fun p hp => congrArg w (mem_filter.mp hp).2
      _ = _ := by simp [fibres x hx]
  have h := sum_le_sum bound
  rw [sum_const, size, sum_add_distrib, centred, ← mul_sum, hw] at h
  norm_num at h
  omega

/-- Different extensions can yield the same six-set. Bound this multiplicity
before counting the six-sets. -/
theorem fiveStarts {X Y : Type} [DecidableEq Y]
    (cores : Finset X) (starts : Finset Y) (extensions : X → Finset Y) (w : X → ℤ)
    (mass : 25 ≤ ∑ x ∈ cores, w x)
    (enough : ∀ x ∈ cores, w x ≤ ((extensions x).card : ℤ))
    (maps : ∀ x ∈ cores, extensions x ⊆ starts)
    (mult : ∀ y ∈ starts, (cores.filter fun x => y ∈ extensions x).card ≤ 6) :
    5 ≤ starts.card := by
  have h : (∑ x ∈ cores, w x) ≤ (starts.card : ℤ) * 6 := calc
    _ ≤ ∑ x ∈ cores, ((extensions x).card : ℤ) := sum_le_sum enough
    _ = ∑ x ∈ cores, ∑ y ∈ starts, if y ∈ extensions x then (1 : ℤ) else 0 := by
      refine sum_congr rfl fun x hx => ?_
      have he : starts.filter (· ∈ extensions x) = extensions x := by
        ext y
        exact mem_filter.trans ⟨fun h => h.2, fun h => ⟨maps x hx h, h⟩⟩
      rw [← sum_filter, he]
      simp
    _ = ∑ y ∈ starts, ∑ x ∈ cores, if y ∈ extensions x then (1 : ℤ) else 0 := sum_comm
    _ ≤ ∑ _ ∈ starts, (6 : ℤ) := by
      refine sum_le_sum fun y hy => ?_
      rw [← sum_filter]
      simpa using (show ((cores.filter fun x => y ∈ extensions x).card : ℤ) ≤ 6 by
        exact_mod_cast mult y hy)
    _ = _ := by simp
  omega
end WildCount
