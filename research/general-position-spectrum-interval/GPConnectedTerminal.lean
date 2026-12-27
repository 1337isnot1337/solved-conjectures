import GPClusterEntry

/-! # A connected terminal set of prescribed score -/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V}

/-- If every induced three-vertex path meets v, deleting v separates
a clique on which v has both a neighbour and a non-neighbour. Otherwise
the path ordering lemma supplies an obstruction to every single omission. -/
theorem connected_terminal (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    {H : Finset V} (path : HasPath U (univ \ H)) (big : 5 ≤ H.card)
    (conn : ∀ A ⊆ H, A.Nonempty → A ≠ H → ∃ x ∈ A, ∃ y ∈ H, y ∉ A ∧ U x y)
    (tr : ∃ D, Orients U D ∧ TransitiveOn D H)
    (missing : ∀ x ∈ H, ∃ y ∈ H, x ≠ y ∧ ¬ U x y)
    (del : ∀ x ∈ H, ¬ Clique U (H.erase x)) : ∃ D, Orients U D ∧ score D = H.card := by
  by_cases common : ∃ v ∈ H, ¬ ContainsP3 U (H.erase v)
  · obtain ⟨v, hv, no⟩ := common
    obtain ⟨c, hc, ne, miss⟩ := missing v hv
    have cluster (x) (hx : x ∈ H.erase v) (y) (hy : y ∈ H.erase v)
        (z) (hz : z ∈ H.erase v) (xy : U x y) (yz : U y z) (diff : x ≠ z) : U x z :=
      by_contra fun gap => no ⟨x, hx, y, hy, z, hz, xy, yz, diff, gap⟩
    obtain ⟨C, D, parts, vc, vd, dis, cl, sep, cC, adj, w, hw, vw⟩ :=
      cluster_parts sym conn hv cluster (del v hv) (mem_erase.mpr ⟨ne.symm, hc⟩)
    have sub : D ⊆ H.erase v := fun x hx => mem_erase.mpr
      ⟨fun eq => vd (eq ▸ hx), (parts x).mpr (.inr (.inr hx))⟩
    have dl : ¬ ContainsP3 U D := by
      rintro ⟨x, hx, y, hy, z, hz, xy, yz, diff, gap⟩
      exact no ⟨x, sub hx, y, sub hy, z, sub hz, xy, yz, diff, gap⟩
    exact several_cliques sym loopless path hv parts vc vd dis cl dl sep cC miss adj hw vw
  have avoid (x : V) (hx : x ∈ H) :
      ∃ a ∈ H, ∃ b ∈ H, ∃ c ∈ H, U a b ∧ U b c ∧ a ≠ c ∧
        ¬ U a c ∧ a ≠ x ∧ b ≠ x ∧ c ≠ x := by
    have yes : ContainsP3 U (H.erase x) := by_contra fun no => common ⟨x, hx, no⟩
    obtain ⟨a, ha, b, hb, c, hc, ab, bc, ac, gap⟩ := yes
    exact ⟨a, mem_of_mem_erase ha, b, mem_of_mem_erase hb, c, mem_of_mem_erase hc,
      ab, bc, ac, gap, ne_of_mem_erase ha, ne_of_mem_erase hb, ne_of_mem_erase hc⟩
  obtain ⟨q, inj, ordered⟩ := path_order sym loopless big conn avoid
  exact ordered_terminal sym path (card_pos.mp (by omega)) tr q inj ordered

end GPInterval.Rank.Pair
