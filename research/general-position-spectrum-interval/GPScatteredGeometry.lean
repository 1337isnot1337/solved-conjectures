import GPScatteredDefs

/-!
# Paths and capacities after deleting a separating pair

The last part B, read backwards up to q, is the moving path in the
transfer argument. The fixed side is I ∪ M. Its middle stretch also
runs backwards, beginning at a neighbour of q.
-/

namespace GPInterval.Rank.Pair.Scattered
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V}
    {r : V → ℕ} {I M B : Finset V} {p q : V} {t : ℕ}
    (sc : Scattered U r I M B p q)
include sc

theorem lt (x : V) : r x < Fintype.card V := by
  simpa using sc.ord.lt x (mem_univ _)

theorem mem_fst (x : V) : x ∈ I ↔ r x < r p := by rw [sc.fst, mem_front]

theorem mem_snd (x : V) : x ∈ B ↔ r q < r x := by
  rw [sc.snd, mem_front]
  have := sc.lt q
  have := sc.lt x
  unfold reverseRank
  omega

theorem no_q : q ∉ B := by rw [sc.mem_snd]; exact lt_irrefl _

theorem ne (sym : ∀ a b, U a b ↔ U b a) : B.Nonempty := by
  have rev := reverse_order sym sc.ord
  have bound : reverseRank r q < Fintype.card V := by simpa using rev.lt q (mem_univ _)
  rw [← card_pos, sc.snd, card_front rev _ bound.le]
  exact sc.right

theorem dis : Disjoint I M := by
  exact disjoint_left.mpr fun v hv hm => lt_asymm ((sc.mem_fst v).mp hv) ((sc.mid v).mp hm).1

private theorem cover (x : V) : x ∈ I ∪ M ∨ x ∈ B ∨ x = p ∨ x = q := by
  have h (v) : x = v ↔ r x = r v :=
    ⟨congrArg r, sc.ord.inj _ (mem_univ _) _ (mem_univ _)⟩
  rw [mem_union, sc.mem_fst, sc.mid, sc.mem_snd, h p, h q]
  omega

theorem boundary (sym : ∀ a b, U a b ↔ U b a) : Gap.Boundary U B p q := by
  have := sc.gap
  refine ⟨?_, by rw [sc.mem_snd]; omega, sc.no_q, by rintro rfl; omega⟩
  intro x hx y edge
  exact (sc.cover y).resolve_left fun hy => sc.sep _ hy _ hx ((sym _ _).mp edge)

/-- A local rank on the middle stretch, starting at the neighbour of q. -/
theorem backward (sym : ∀ a b, U a b ↔ U b a) :
    ∃ s : V → ℕ, PathOrder U M s ∧ (∀ v ∈ M, s v + r v + 1 = r q) ∧
      ∃ z ∈ M, s z = 0 ∧ U q z := by
  have gap := sc.gap
  have lq := sc.lt q
  have lp := sc.lt p
  have rev := reverse_order sym sc.ord
  refine ⟨_, middle_order rev M (reverseRank r q + 1) (reverseRank r p)
    (by unfold reverseRank; omega) (by unfold reverseRank; omega) ?_, ?_, ?_⟩
  · intro x
    have := sc.lt x
    rw [sc.mid]
    unfold reverseRank
    omega
  · intro v hv
    have := (sc.mid v).mp hv
    unfold reverseRank
    omega
  · obtain ⟨z, _, nz⟩ := sc.ord.onto (r q-1) (by rw [card_univ]; omega)
    exact ⟨z, (sc.mid z).mpr (by omega), by unfold reverseRank; omega,
      (sym _ _).mpr (sc.ord.next z (mem_univ _) q (mem_univ _) (by omega))⟩

/-- The vertex q is last on the reverse of B together with q. -/
theorem transfer_cut (m : MissingDegree U t) :
    Cut U (insert q B) ∅ (I ∪ M) q p (reverseRank r) := by
  have gap := sc.gap
  have rev := reverse_order m.sym sc.ord
  have bound : reverseRank r q + 1 ≤ Fintype.card V := by
    simpa using Nat.succ_le_of_lt <| rev.lt q (mem_univ _)
  have eq : insert q B = front (reverseRank r) (reverseRank r q + 1) := by
    ext z
    have same : z = q ↔ reverseRank r z = reverseRank r q :=
      ⟨congrArg _, rev.inj _ (mem_univ _) _ (mem_univ _)⟩
    rw [sc.snd, mem_insert, mem_front, mem_front, same]
    omega
  have pq : p ≠ q := by rintro rfl; omega
  have pb : p ∉ B := by rw [sc.mem_snd]; omega
  refine ⟨m.sym, m.loopless, by rw [eq]; exact front_order rev _ bound,
    mem_insert_self _ _, by rw [eq, card_front rev _ bound], by simp, ?_, by simp,
    by simp [pq, pb], by simp, by rw [mem_union, sc.mem_fst, sc.mid]; omega,
    ?_, by simp, ?_⟩
  · apply disjoint_left.mpr
    intro v hv hm
    rw [mem_insert, sc.mem_snd] at hv
    rw [mem_union, sc.mem_fst, sc.mid] at hm
    rcases hv with rfl | _ <;> omega
  · intro x
    have := sc.cover x
    simp only [mem_insert, notMem_empty]
    tauto
  · intro v hv w hw e
    exact (mem_insert.mp hv).resolve_right (fun h => sc.sep _ hw _ h ((m.sym _ _).mp e))

/-- The two removed vertices account for at most two capacity units.
Both top scores occur, so a missing score fits on the two sides. -/
theorem upper (m : MissingDegree U t) (right : ContainsP3 U B) :
    t ≤ I.card + M.card + cap U B := by
  obtain ⟨_, _, _, _, _, _, ab, bc, ac, no⟩ := right
  obtain ⟨E, oe, last⟩ := penultimate U m.sym m.loopless ab bc ac no
  have miss : t ≠ cap U univ - 1 := fun e => m.miss ⟨E, oe, last.trans e.symm⟩
  have rest : univ \ ((I ∪ M) ∪ B) ⊆ ({p,q} : Finset V) := by
    intro v hv
    simp only [mem_sdiff, mem_union] at hv
    have := sc.cover v
    simp only [mem_union] at this
    simp only [mem_insert, mem_singleton]
    tauto
  have := (card_le_card rest).trans_eq (card_pair (sc.boundary m.sym).pq)
  have := cap_growth U E oe _ _ (subset_univ ((I ∪ M) ∪ B))
  have := capacity_sum oe (I ∪ M) B
  have := capacity_le_card U (I ∪ M)
  have := card_union_le I M
  have := m.high
  omega

end GPInterval.Rank.Pair.Scattered
