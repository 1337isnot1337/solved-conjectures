import GPFirstFive

/-!
# Score five with an interior vertex of degree two

Read the path so that at least four vertices precede the degree-two
vertex. A missing five forces a chord from rank zero to rank four and
an edge from one of the first three vertices to the last. If this edge
starts at rank two, turning the first four vertices moves it to rank
one, preserving the two steps at the degree-two vertex.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V} {r : V → ℕ} {x p q : V}

/-- In the triangle-free case an interior degree-two vertex gives score
five whenever five is below the transitive capacity. -/
theorem degree_five
    (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (ord : PathOrder U univ r) (tri : ∀ x y z, U x y → U y z → ¬ U z x)
    (px : r p + 1 = r x) (xq : r x + 1 = r q) (adj : ∀ y, U x y ↔ y = p ∨ y = q)
    (hi : 5 < cap U univ) : ∃ D, Orients U D ∧ score D = 5 := by
  by_cases six : cap U univ = 6
  · have e := ord.next p (mem_univ _) x (mem_univ _) px
    have f := ord.next x (mem_univ _) q (mem_univ _) xq
    have pq : p ≠ q := by rintro rfl; omega
    have no : ¬ U p q := fun h => tri p x q e f ((sym p q).mp h)
    simpa only [six] using penultimate U sym loopless e f pq no
  by_cases small : Fintype.card V ≤ 7
  · obtain ⟨D, o⟩ := simple_orientation U sym loopless
    obtain ⟨S, E, sub, oe, tr, card⟩ := cap_attained U D o univ
    have le := card_le_univ S
    have eq := eq_of_subset_of_card_le sub (by rw [card_univ]; omega)
    exact (traceable_comparability_spectrum U sym loopless ⟨r, ord⟩
      ⟨E, oe, eq ▸ tr⟩ (by omega) 5).mpr ⟨by omega, by omega⟩
  obtain ⟨s, u, v, path, ux, xv, adj', long⟩ :
      ∃ (s : V → ℕ) (u v : V), PathOrder U univ s ∧ s u + 1 = s x ∧ s x + 1 = s v ∧
        (∀ y, U x y ↔ y = u ∨ y = v) ∧ 4 ≤ s x := by
    by_cases left : 4 ≤ r x
    · exact ⟨r, p, q, ord, px, xq, adj, left⟩
    have lt : r q < Fintype.card V := by simpa using ord.lt q (mem_univ _)
    refine ⟨_, q, p, reverse_order sym ord, ?_, ?_, fun y => (adj y).trans or_comm, ?_⟩
    all_goals unfold reverseRank; omega
  by_contra miss
  obtain ⟨⟨z, w, zero, four, zw⟩, ⟨a, b, ha, hb, edge⟩⟩ :=
    first_five sym loopless path tri (by omega) miss
  have lt : s v < Fintype.card V := by simpa using path.lt v (mem_univ _)
  by_cases close : s a ≤ 1
  · exact miss (short_detour sym loopless path tri ux xv adj' (a := a) (b := b)
      (by omega) (by omega) edge (by unfold reverseRank; omega) hi)
  have after : 4 < s x := by
    by_contra short
    have eq := path.inj w (mem_univ _) x (mem_univ _) (by omega)
    subst w
    rcases (adj' z).mp ((sym z x).mp zw) with h | h <;> subst z <;> omega
  have turned := turn_prefix sym path zero zw
  apply miss
  refine short_detour sym loopless turned tri (p := u) (q := v) (x := x)
    ?_ ?_ adj' (a := a) (b := b) ?_ ?_ edge ?_ hi
  all_goals try simp only [reverseRank]
  all_goals split_ifs <;> omega

end GPInterval.Rank.Pair
