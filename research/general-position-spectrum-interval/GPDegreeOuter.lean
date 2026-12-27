import GPDegreeProfile

/-!
# Two outer cliques when no crossing is admissible

If the two first noncomplete segments fit in the target, split the
target between the ends. Otherwise keep just enough of the second
clique to balance the first one and the two vertices following it.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V} {r : V → ℕ} {p x q : V} {t : ℕ}

theorem outer_ends (m : MissingDegree U t) (path : DegreePath U r p x q)
    (none : ∀ ⦃s : V → ℕ⦄ ⦃u y v z w : V⦄, DegreePath U s u y v →
      ¬ Admissible U t s y z w) :
    ∃ i, 2 ≤ i ∧ i < r x ∧ i + 3 ≤ t ∧ Clique U (front r i) ∧
      ¬ Clique U (front r (i+1)) ∧ Clique U (front (reverseRank r) (t-i-2)) ∧
      ∀ a ∈ front r (i+2), ∀ b ∈ front (reverseRank r) (t-i-2), ¬ U a b := by
  have rev := path.rev m.sym
  have := path.lt x
  obtain ⟨l, L⟩ := first_gap m.sym m.loopless path.ord (path.lt x).le (missing_side m path)
  obtain ⟨w, W⟩ := first_gap m.sym m.loopless rev.ord (rev.lt x).le (missing_side m rev)
  have lx := L.hi
  have wx := W.hi
  have lt := m.left path L.cl
  have span : r x + reverseRank r x ≤ Fintype.card V := by unfold reverseRank; omega
  by_cases split : l + w + 2 ≤ t
  · exfalso
    apply m.miss
    refine degree_split_at m.sym m.loopless path.ord span L W t split ?_ ?_
    · let A := front r (r x) ∪ front (reverseRank r) (reverseRank r x)
      have sub : univ \ A ⊆ {x} := by
        intro y hy
        have := path.lt y
        simp only [A, mem_sdiff, mem_univ, true_and, mem_union, mem_front, reverseRank] at hy
        exact mem_singleton.mpr (path.ord.inj _ (mem_univ _) _ (mem_univ _) (by omega))
      obtain ⟨D, o⟩ := simple_orientation U m.sym m.loopless
      have := (card_le_card sub).trans_eq (card_singleton _)
      have := cap_growth U D o _ _ (subset_univ A)
      have := capacity_sum o (front r (r x)) (front (reverseRank r) (reverseRank r x))
      have := m.high
      unfold A at *
      omega
    intro a ha b hb edge
    have right := mem_front.mp hb
    have xb : r x < r b := by unfold reverseRank at right; omega
    by_contra! small
    exact none path ⟨mem_front.mp ha, xb, edge, by omega⟩
  refine ⟨l, L.lo, lx, lt, L.cl, ?_, ?_, ?_⟩
  · intro cl
    obtain ⟨u, hu, v, _, z, hz, _, _, uz, gap⟩ := L.p3
    exact gap (cl u hu z hz uz)
  · have sub : front (reverseRank r) (t-l-2) ⊆ front (reverseRank r) w :=
      fun _ hb => mem_front.mpr ((mem_front.mp hb).trans_le (by omega))
    exact fun a ha b hb => W.cl a (sub ha) b (sub hb)
  intro a ha b hb edge
  have left := mem_front.mp ha
  have right := mem_front.mp hb
  have xb : r x + 1 < r b := by unfold reverseRank at right wx; omega
  by_cases ax : r a < r x
  · exact none path (path.short m.sym ax (by omega) edge (by omega))
  have same := path.ord.inj a (mem_univ _) x (mem_univ _) (by omega)
  subst a
  have := path.px
  have := path.xq
  rcases (path.adj b).mp edge with h | h <;> subst b <;> omega

end GPInterval.Rank.Pair
