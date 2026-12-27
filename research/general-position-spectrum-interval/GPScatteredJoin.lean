import GPComponentSource
import GPScatteredReach

/-!
# Scores across a directed cut inside an induced subgraph

Both sides retain their internal distances. Use the source piece
bound on one side and its reverse on the other.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} {U D F H : Arcs V} {S T Z : Finset V} {s : V → ℕ}

/-- A spanning directed geodesic allows at most two selected vertices. -/
theorem path_score_le (ord : PathOrder U Z s) (rank : Ranked D Z s Z.card) :
    scoreOn D Z ≤ 2 := by
  classical
  obtain ⟨A, sub, g, size⟩ := scoreOn_max D Z
  have inside : Ranked (restricted D Z) Z s Z.card :=
    ⟨rank.lt, rank.onto, fun u hu v hv e => ⟨rank.next u hu v hv e, hu, hv⟩,
      fun u v hv e => rank.step _ _ hv e.1⟩
  rw [← size]
  refine rank_count _ _ s 1 g ?_ ?_
  · intro u hu v hv w hw
    exact ranked_between _ _ _ _ inside (sub hu) (sub hv) (sub hw)
  intro j
  apply card_le_one_iff.mpr
  intro u v hu hv
  obtain ⟨hu, eu⟩ := mem_filter.mp hu
  obtain ⟨hv, ev⟩ := mem_filter.mp hv
  exact ord.inj _ (sub hu) _ (sub hv) (eu.trans ev.symm)

private theorem rev_general {A : Finset V} (g : General (restricted D S) A) :
    General (restricted (Bip.rev D) S) A := by
  have eq : restricted (Bip.rev D) S = Bip.rev (restricted D S) := by
    funext u v
    simp only [restricted, Bip.rev, show u ∈ S ∧ v ∈ S ↔ v ∈ S ∧ u ∈ S from and_comm]
  rw [eq]
  exact Bip.general_rev g

private theorem rev_score (D : Arcs V) (S : Finset V) : scoreOn (Bip.rev D) S = scoreOn D S := by
  apply le_antisymm
  · obtain ⟨A, sub, g, size⟩ := scoreOn_max (Bip.rev D) S
    exact size.symm.trans_le (scoreOn_bound _ _ _ sub (rev_general g))
  obtain ⟨A, sub, g, size⟩ := scoreOn_max D S
  exact size.symm.trans_le (scoreOn_bound _ _ _ sub (rev_general g))

variable [DecidableEq V]

/-- The prescribed source and target orientations each give a lower
bound, and the sum of their scores gives an upper bound. -/
theorem join_bounds (dis : Disjoint S T) (piece : SourcePiece D H S)
    (same : ∀ u v, u ∉ S → v ∉ S → (H u v ↔ F u v)) :
    scoreOn D S ≤ scoreOn H (S ∪ T) ∧ scoreOn F T ≤ scoreOn H (S ∪ T) ∧
      scoreOn H (S ∪ T) ≤ scoreOn D S + scoreOn F T := by
  have left : SourcePiece D (restricted H (S ∪ T)) S := by
    intro u v hv
    exact ⟨fun e => (piece _ _ hv).mp e.1, fun h =>
      ⟨(piece _ _ hv).mpr h, mem_union_left _ h.1, mem_union_left _ hv⟩⟩
  have right : SourcePiece (Bip.rev F) (Bip.rev (restricted H (S ∪ T))) T := by
    intro u v hv
    have vs := disjoint_right.mp dis hv
    constructor
    · intro edge
      have e : restricted H (S ∪ T) v u := edge
      have us : u ∉ S := fun h => vs ((piece _ _ h).mp e.1).1
      exact ⟨(mem_union.mp e.2.2).resolve_left us, (same v u vs us).mp e.1⟩
    intro h
    exact ⟨(same v u vs (disjoint_right.mp dis h.1)).mpr h.2,
      mem_union_right _ hv, mem_union_right _ h.1⟩
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨A, sub, g, size⟩ := left.realize
    exact size.symm.trans_le (scoreOn_bound _ _ _ (sub.trans subset_union_left) g)
  · obtain ⟨A, sub, g, size⟩ := right.realize
    rw [rev_score] at size
    exact size.symm.trans_le (scoreOn_bound _ _ _ (sub.trans subset_union_right) (Bip.general_rev g))
  obtain ⟨A, sub, g, size⟩ := scoreOn_max H (S ∪ T)
  have lo := left.bound g
  have hi := right.bound (Bip.general_rev g)
  rw [rev_score] at hi
  have rest : A \ S ⊆ A ∩ T := by
    intro x hx
    obtain ⟨xa, xs⟩ := mem_sdiff.mp hx
    exact mem_inter.mpr ⟨xa, (mem_union.mp (sub xa)).resolve_left xs⟩
  rw [← size, ← card_inter_add_card_sdiff A S]
  exact Nat.add_le_add lo ((card_le_card rest).trans hi)

end GPInterval.Rank.Pair
