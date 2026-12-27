import SuffixSmallerSets

/-!
# Passing from all subsets of size d to a whole set

If every d-set costs at least d times a rate plus a nonnegative
reserve, then some point has final increment at least that rate.
Remove such points until d remain. This proves the required averaging
inequality while retaining the reserve.
-/

namespace Stars.Smaller.Loss
open Finset

variable {V R : Type*} [DecidableEq V] [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {U S T : Finset V} {w : Finset V → R}

/-- A nonempty subset whose loss meets the rate forces a large
last increment in the full set. -/
private theorem last (h : Loss U w) (su : S ⊆ U) (ts : T ⊆ S) (pos : T.Nonempty)
    {η : R} (bound : T.card * η ≤ w T) :
    ∃ x ∈ S, η ≤ w S - w (S.erase x) := by
  by_contra! small
  have step (x : V) (xs : x ∈ S) (A : Finset V) (xa : x ∉ A) (asub : A ⊆ S) :
      w (insert x A) - w A < η := by
    have cost := h.grow (subset_erase.mpr ⟨asub, xa⟩)
      ((erase_subset x S).trans su) (su xs) (notMem_erase _ _)
    rw [insert_erase xs] at cost
    exact cost.trans_lt (small x xs)
  have weak (A : Finset V) (asub : A ⊆ S) : w A ≤ A.card * η := by
    induction A using Finset.induction_on with
    | empty => simp [h.zero]
    | @insert x A xa ih =>
      obtain ⟨xs, asub⟩ := insert_subset_iff.mp asub
      rw [card_insert_of_notMem xa, Nat.cast_add, Nat.cast_one]
      linarith only [ih asub, step x xs A xa asub]
  obtain ⟨x, xt⟩ := pos
  have cost := step x (ts xt) (T.erase x) (notMem_erase _ _) ((erase_subset _ _).trans ts)
  rw [insert_erase xt] at cost
  have rem := weak (T.erase x) ((erase_subset _ _).trans ts)
  rw [← card_erase_add_one xt, Nat.cast_add, Nat.cast_one] at bound
  linarith only [cost, rem, bound]

/-- Lower bounds at every d-subset extend to its supersets,
preserving a nonnegative additive term. -/
theorem average (h : Loss U w) (su : S ⊆ U) {d : ℕ} (pos : 0 < d)
    (fit : d ≤ S.card) {e η : R} (he : 0 ≤ e)
    (tests : ∀ T ⊆ S, T.card = d → (d : R) * η + e ≤ w T) :
    S.card * η + e ≤ w S := by
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases eq : S.card = d
    · rw [eq]
      exact tests _ (Subset.refl _) eq
    obtain ⟨T, ts, size⟩ := exists_subset_card_eq fit
    have many := tests T ts size
    obtain ⟨x, xs, cost⟩ := h.last su ts (card_pos.mp (show 0 < T.card by omega))
      (η := η) (by rw [size]; linarith only [many, he])
    have small := ih _ (erase_ssubset xs) ((erase_subset _ _).trans su)
      (by rw [card_erase_of_mem xs]; omega)
      (fun A asub => tests A (asub.trans (erase_subset _ _)))
    rw [← card_erase_add_one xs, Nat.cast_add, Nat.cast_one]
    linarith only [small, cost]

end Stars.Smaller.Loss
