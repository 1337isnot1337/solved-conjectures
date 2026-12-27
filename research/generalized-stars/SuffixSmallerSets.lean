import SuffixSmallerDefs

/-!
# Loss after processing a fixed set

The hypotheses on loss are those in SuffixLoss. Conditioning preserves
them and changes the witness size by the number of fixed points.
-/

namespace Stars.Smaller
open Finset

variable {V R : Type*} [DecidableEq V] [Field R] [LinearOrder R] [IsStrictOrderedRing R]

/-- Nondecreasing losses with increasing increments on the subsets of U. -/
structure Loss (U : Finset V) (w : Finset V → R) : Prop where
  zero : w ∅ = 0
  mono : ∀ ⦃S T : Finset V⦄, S ⊆ T → T ⊆ U → w S ≤ w T
  inc : ∀ S T P : Finset V, T ⊆ P → P ⊆ U → S ⊆ U → Disjoint S P →
    w (S ∪ T) - w T ≤ w (S ∪ P) - w P

/-- Every g-set has a further point giving the stated loss. -/
def Witness (U : Finset V) (w : Finset V → R) (g : ℕ) (β : R) : Prop :=
  ∀ Y ⊆ U, Y.card = g → ∃ x ∈ U, x ∉ Y ∧ β ≤ w (insert x Y) - w Y

/-- Loss after processing a fixed set of points. -/
def after (w : Finset V → R) (P : Finset V) (S : Finset V) : R := w (S ∪ P) - w P

variable {U P S T : Finset V} {w : Finset V → R} {x : V} {g q : ℕ} {β : R}

omit [IsStrictOrderedRing R] in
theorem Loss.nonneg (h : Loss U w) (st : S ⊆ U) : 0 ≤ w S := by
  rw [← h.zero]
  exact h.mono (empty_subset _) st

theorem Loss.cond (h : Loss U w) (hp : P ⊆ U) : Loss (U \ P) (after w P) := by
  refine ⟨by simp [after], ?_, ?_⟩
  · intro S T st tu
    have grow := h.mono (union_subset_union st (Subset.refl P))
      (union_subset (tu.trans sdiff_subset) hp)
    unfold after
    linarith only [grow]
  intro S T A ta au su dis
  obtain ⟨au', _⟩ := subset_sdiff.mp au
  obtain ⟨su', sp⟩ := subset_sdiff.mp su
  have step := h.inc S (T ∪ P) (A ∪ P) (union_subset_union ta (Subset.refl _))
    (union_subset au' hp) su' (disjoint_union_right.mpr ⟨dis, sp⟩)
  unfold after
  rw [union_assoc, union_assoc]
  linarith only [step]

omit [IsStrictOrderedRing R] in
theorem Loss.grow (h : Loss U w) (st : S ⊆ T) (tu : T ⊆ U) (hx : x ∈ U) (xt : x ∉ T) :
    w (insert x S) - w S ≤ w (insert x T) - w T := by
  have step := h.inc {x} S T st tu (singleton_subset_iff.mpr hx)
    (disjoint_singleton_left.mpr xt)
  rwa [singleton_union, singleton_union] at step

theorem cond_witness (bad : Witness U w g β) (hp : P ⊆ U) (size : q + P.card = g) :
    Witness (U \ P) (after w P) q β := by
  intro Y hy cy
  obtain ⟨yu, dp⟩ := subset_sdiff.mp hy
  obtain ⟨x, hx, out, cost⟩ := bad (Y ∪ P) (union_subset yu hp)
    (by rw [card_union_of_disjoint dp, cy, size])
  obtain ⟨xy, xp⟩ := not_or.mp (fun h => out (mem_union.mpr h))
  refine ⟨x, mem_sdiff.mpr ⟨hx, xp⟩, xy, ?_⟩
  unfold after
  rw [insert_union]
  linarith only [cost]

end Stars.Smaller
