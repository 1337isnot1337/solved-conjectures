import GPEndpointDefs

/-! # The two path orders towards a cut vertex after deleting an endpoint -/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V} {r : V → ℕ}

/-- The initial segment after q ends at p. Its only possible contact
with the remaining segment is at p. -/
theorem endpoint_base (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (ord : PathOrder U univ r) (p q : V) (first : r q = 0) (i j : ℕ)
    (pi : r p = i + 1) (span : i + j + 2 = Fintype.card V)
    (sep : ∀ x ∈ leftEnd r q i, ∀ y ∈ front (reverseRank r) j, ¬ U x y) :
    Cut U (insert p (leftEnd r q i)) ∅ (front (reverseRank r) j) p q (fun x => r x - 1) := by
  have same (x y : V) : x = y ↔ r x = r y :=
    ⟨congrArg r, ord.inj x (mem_univ _) y (mem_univ _)⟩
  have extend : insert p (leftEnd r q i) = leftEnd r q (i + 1) := by
    ext x
    rw [mem_insert, same, mem_leftEnd ord q first, mem_leftEnd ord q first]
    omega
  refine ⟨sym, loopless, ?_, mem_insert_self _ _, ?_, by simp, ?_, by simp,
    ?_, notMem_empty _, ?_, ?_, by simp, ?_⟩
  · rw [extend]
    exact leftEnd_order ord q first (by omega)
  · rw [extend, card_leftEnd ord q first (by omega)]
    omega
  · rw [extend]
    apply disjoint_left.mpr
    intro x hx hy
    rw [mem_leftEnd ord q first] at hx
    rw [mem_front, reverseRank] at hy
    omega
  · rw [extend, mem_leftEnd ord q first]
    omega
  · rw [mem_front, reverseRank]
    omega
  · intro x
    have : r x < Fintype.card V := by simpa using ord.lt x (mem_univ _)
    rw [extend, mem_leftEnd ord q first, mem_front, reverseRank, same x q]
    omega
  · intro x hx y hy e
    exact (mem_insert.mp hx).resolve_right fun h => sep x h y hy e

/-- Reading the terminal segment in reverse gives the other path to p. -/
theorem endpoint_reverse_base (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (ord : PathOrder U univ r) (p q : V) (first : r q = 0) (i j : ℕ)
    (pi : r p = i + 1) (span : i + j + 2 = Fintype.card V)
    (sep : ∀ x ∈ leftEnd r q i, ∀ y ∈ front (reverseRank r) j, ¬ U x y) :
    Cut U (insert p (front (reverseRank r) j)) ∅ (leftEnd r q i) p q (reverseRank r) := by
  have base := endpoint_base sym loopless ord p q first i j pi span sep
  have rev := reverse_order sym ord
  have rp : reverseRank r p = j := by unfold reverseRank; omega
  have extend : insert p (front (reverseRank r) j) = front (reverseRank r) (j + 1) := by
    ext x
    have same : x = p ↔ reverseRank r x = reverseRank r p :=
      ⟨congrArg _, rev.inj x (mem_univ _) p (mem_univ _)⟩
    rw [mem_insert, same, mem_front, mem_front]
    omega
  refine ⟨sym, loopless, ?_, mem_insert_self _ _, ?_, by simp, ?_, by simp,
    ?_, notMem_empty _, ?_, ?_, by simp, ?_⟩
  · rw [extend]
    exact front_order rev _ (by omega)
  · rw [extend, card_front rev _ (by omega), rp]
  · apply disjoint_left.mpr
    intro x hx hy
    rcases mem_insert.mp hx with rfl | h
    · rw [mem_leftEnd ord q first] at hy
      omega
    exact disjoint_left.mp base.aw (mem_insert_of_mem hy) h
  · rw [extend, mem_front, reverseRank]
    omega
  · exact fun h => base.qa (mem_insert_of_mem h)
  · intro x
    have cover := base.cover x
    simp only [mem_insert, notMem_empty] at cover ⊢
    tauto
  · intro x hx y hy e
    exact (mem_insert.mp hx).resolve_right fun h => sep y hy x h ((sym x y).mp e)

end GPInterval.Rank.Pair
