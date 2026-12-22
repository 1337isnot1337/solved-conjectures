import Conjectures.TenCycleComponents
import Conjectures.TenCycleThin

/-! The number of edges of the clique host and its thinning. -/

namespace DukeErdosRodlTenCycles.Sharp

open SimpleGraph Finset

theorem clique_edges (b s d : ℕ) :
    2 * (cliques b s d).edgeSet.ncard = b*s*(s-1) := by
  classical
  let G := cliques b s d
  have full (i : Fin b) (j : Fin s) : G.degree (.inl (i,j)) = s-1 := by
    let f : Fin s → Vertex b s d := fun x => .inl (i,x)
    have nb : G.neighborFinset (.inl (i,j)) = (univ.erase j).image f := by
      ext v
      rw [mem_neighborFinset]
      rcases v with ⟨i',j'⟩ | l
      · simp [G, cliques, label, f]
        grind
      · simp [G, cliques, label, f]
    have inj : Function.Injective f := by intro x y eq; simpa [f] using eq
    rw [← card_neighborFinset_eq_degree, nb, card_image_of_injective _ inj,
      card_erase_of_mem (mem_univ j), card_univ, Fintype.card_fin]
  have isolated (l : Fin d) : G.degree (.inr l) = 0 := by
    rw [← card_neighborFinset_eq_degree, card_eq_zero]
    ext v
    rw [mem_neighborFinset]
    rcases v with ⟨i,j⟩ | t <;> simp [G, cliques, label]
  change 2 * G.edgeSet.ncard = _
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset, ← G.sum_degrees_eq_twice_card_edges,
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp [full, isolated, mul_assoc]

/-- Trim the clique host to the requested size. The component bound survives deletion. -/
theorem clique_host (b s d m : ℕ) (hs : 0 < s) (hm : 2*m ≤ b*s*(s-1)) :
    ∃ G : SimpleGraph (Vertex b s d), G.edgeSet.ncard = m ∧
      ∀ H ≤ G, TenCycleProperty H → H.edgeSet.ncard ≤ s^2 := by
  rw [← clique_edges b s d] at hm
  obtain ⟨G, le, size⟩ := Sample.thin_edges (cliques b s d) m (by omega)
  exact ⟨G, size, fun _ sub cyc =>
    tenCycle_edges_le_of_components (sub.trans le) cyc (component hs)⟩

end DukeErdosRodlTenCycles.Sharp
