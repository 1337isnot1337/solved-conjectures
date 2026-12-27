import GPTwinProfile

/-!
# Two outer cliques around a clique with two attachment vertices

When no crossing edge is admissible, the two first noncomplete
prefixes cannot both fit in the target. Keep the first outer clique
and just enough of the other clique to reach the target after adding
two more vertices to the first end.
-/

namespace GPInterval.Rank.Pair.Gap
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V} {r : V → ℕ}
  {X : Finset V} {p q : V} {t : ℕ}

theorem outer_ends (m : MissingDegree U t) (path : GapPath U t r X p q)
    (none : ∀ ⦃s : V → ℕ⦄ ⦃Y : Finset V⦄ ⦃u v z w : V⦄, GapPath U t s Y u v →
      ¬ Admissible U t s u v z w) :
    ∃ i, 2 ≤ i ∧ i ≤ r p ∧ i + 3 ≤ t ∧ Clique U (front r i) ∧
      ¬ Clique U (front r (i+1)) ∧ Clique U (front (reverseRank r) (t-i-2)) ∧
      ∀ a ∈ front r (i+2), ∀ b ∈ front (reverseRank r) (t-i-2), ¬ U a b := by
  have rev := path.rev m.sym
  obtain ⟨l, L⟩ := first_gap m.sym m.loopless path.ord (Nat.succ_le_of_lt (path.lt p))
    (missing_side m path)
  obtain ⟨w, W⟩ := first_gap m.sym m.loopless rev.ord (Nat.succ_le_of_lt (rev.lt q))
    (missing_side m rev)
  have lp := L.hi
  have wq := W.hi
  have lt := path.left m L.cl
  have pq := path.pq
  have size := path.lt q
  have span : r p + 1 + (reverseRank r q + 1) ≤ Fintype.card V := by
    unfold reverseRank
    omega
  by_cases split : l + w + 2 ≤ t
  · exfalso
    apply m.miss
    refine degree_split_at m.sym m.loopless path.ord span L W t split path.cap ?_
    intro a ha b hb edge
    have right := mem_front.mp hb
    have qb : r q ≤ r b := by unfold reverseRank at right; omega
    by_contra! small
    exact none path ⟨Nat.le_of_lt_succ (mem_front.mp ha), qb, edge, by omega⟩
  refine ⟨l, L.lo, by omega, lt, L.cl, ?_, ?_, ?_⟩
  · intro cl
    obtain ⟨u, hu, v, _, z, hz, _, _, uz, gap⟩ := L.p3
    exact gap (cl u hu z hz uz)
  · have sub : front (reverseRank r) (t-l-2) ⊆ front (reverseRank r) w :=
      fun _ hb => mem_front.mpr ((mem_front.mp hb).trans_le (by omega))
    exact fun a ha b hb => W.cl a (sub ha) b (sub hb)
  intro a ha b hb edge
  have left := mem_front.mp ha
  have right := mem_front.mp hb
  have qb : r q < r b := by unfold reverseRank at right wq; omega
  by_cases ap : r a ≤ r p
  · exact none path (path.short m.sym ap qb.le edge (by omega))
  -- Only the first vertex of X can lie in this prefix beyond p.
  have ax := (path.inside a).mpr ⟨by omega, by omega⟩
  rcases (path.ear.adj a ax b).mp edge with h | h | h
  · exact qb.asymm ((path.inside b).mp h.1).2
  · subst b
    omega
  · subst b
    omega

end GPInterval.Rank.Pair.Gap
