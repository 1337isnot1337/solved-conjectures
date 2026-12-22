import Conjectures.GraphicalDistFamily.Asymptotics
import Conjectures.GraphicalDistFamily.Witness
import Conjectures.GraphicalDistTheorems

/-! Counterexamples to the graphical dist conjecture. For every even `r ≥ 2` some
connected chordal graph of width two with a vertex order has a graphical dist
polynomial with `r` distinct nonreal zeros. The polynomial of an explicit graph on 71
vertices also has a nonreal zero. -/

namespace GraphicalDistFamily

open Polynomial

/-- For every even `r ≥ 2` there is a connected chordal graph of width two on some
`Fin n` whose graphical dist polynomial has at least `r` distinct nonreal zeros. -/
theorem arbitrarily_many_roots (r : ℕ) (hr : 2 ≤ r) (he : Even r) :
    ∃ n : ℕ, ∃ G : SimpleGraph (Fin n), G.Connected ∧ ChordalWidthTwo G ∧
      ∃ z : Fin r → ℂ, Function.Injective z ∧
        ∀ i, (distPolynomial G).eval (z i)=0 ∧ (z i).im ≠ 0 := by
  obtain ⟨M,R,L,h⟩ := family_roots r hr he
  exact ⟨_, familyGraph r M R L, familyGraph_connected, familyGraph_chordal (by omega), h⟩

/-- The graphical dist polynomial of the 71-vertex graph has a nonreal zero. -/
theorem explicit_witness :
    ∃ z : ℂ, (distPolynomial witness).eval z=0 ∧ z.im ≠ 0 := by
  classical
  have card := GraphicalDist.count_nonreal_roots
  obtain ⟨z,hz⟩ := Multiset.card_pos_iff_exists_mem.mp (by rw [card]; norm_num :
    0 < (TransportationEhrhart.nonrealRoots GraphicalDist.countPolynomial).card)
  rw [TransportationEhrhart.nonrealRoots, Multiset.mem_filter] at hz
  refine ⟨z, ?_, hz.2⟩
  rw [dist_witness]
  exact (mem_roots'.mp hz.1).2

/-! ### The polynomial over the reals

The module `GraphicalDistGraph` states the orientation sum with sets of arcs and real
coefficients. The two definitions agree, so its conditional counts hold. -/

theorem witness_eq : witness = GraphicalDist.witnessGraph := by
  have key : ∀ a b : ℕ, b < 71 →
      (witnessEdge a b ↔ a ∈ GraphicalDist.earlierNeighbors b) := by
    intro a b hb
    unfold witnessEdge GraphicalDist.earlierNeighbors
    split_ifs <;> simp <;> omega
  ext u v
  rw [witness_adj, GraphicalDist.witness_adjacency, GraphicalDist.mem_witnessEdges,
    GraphicalDist.mem_witnessEdges, key _ _ v.isLt, key _ _ u.isLt]
  constructor
  · intro h
    refine ⟨?_, h.imp (fun h => ⟨v.isLt,h⟩) fun h => ⟨u.isLt,h⟩⟩
    rintro rfl
    exact h.elim (fun h => (GraphicalDist.earlierNeighbors_lt h).ne rfl)
      fun h => (GraphicalDist.earlierNeighbors_lt h).ne rfl
  · exact fun h => h.2.imp And.right And.right

theorem distPolynomial_eq_map {n : ℕ} (G : SimpleGraph (Fin n)) :
    distPolynomial G = (GraphicalDist.dist G).map Complex.ofRealHom := by
  classical
  rw [distPolynomial_eq, GraphicalDist.dist, Polynomial.map_sum]
  simp only [Polynomial.map_pow, Polynomial.map_X]
  symm
  refine Finset.sum_nbij' (fun o a b => decide ((a,b) ∈ o))
    (fun E => Finset.univ.filter fun p => E p.1 p.2 = true) ?_ ?_ ?_ ?_ ?_
  · intro o ho
    obtain ⟨h1,h2⟩ := (GraphicalDist.mem_orientations _ _).mp ho
    obtain ⟨rank,inc⟩ := (GraphicalDist.acyclic_iff_rank o).mp h2
    have arc : ∀ u v, decide ((u,v) ∈ o) = true → GraphicalDist.Directed o u v :=
      fun u v h => (decide_eq_true_eq.mp h : (u,v) ∈ o)
    refine (mem_goodSet _ _).mpr ⟨fun u v => ⟨by simpa [GraphicalDist.Directed] using h1 u v, ?_⟩,
      fun v => (rank v : ℤ), fun u v e => Nat.cast_lt.mpr (inc u v (arc _ _ e))⟩
    rintro ⟨a,b⟩
    exact lt_asymm (inc u v (arc _ _ a)) (inc v u (arc _ _ b))
  · intro E hE
    obtain ⟨h1,rank,inc⟩ := (mem_goodSet _ _).mp hE
    refine (GraphicalDist.mem_orientations _ _).mpr
      ⟨fun u v => by simpa [GraphicalDist.Directed] using (h1 u v).1, ?_⟩
    have walk : ∀ {u v}, Relation.TransGen (GraphicalDist.Directed
        (Finset.univ.filter fun p : Fin n × Fin n => E p.1 p.2 = true)) u v → rank u < rank v := by
      intro u v h
      induction h with
      | single e => exact inc _ _ (by simpa [GraphicalDist.Directed] using e)
      | tail _ e ih => exact ih.trans (inc _ _ (by simpa [GraphicalDist.Directed] using e))
    exact fun v h => lt_irrefl _ (walk h)
  · intro o _
    ext p
    simp
  · intro E _
    funext a b
    simp
  · intro o _
    congr 2

/-- The orientation sum of the 71-vertex graph has the computed coefficients. -/
theorem dist_witnessGraph :
    GraphicalDist.dist GraphicalDist.witnessGraph = GraphicalDist.countPolynomial :=
  Polynomial.map_injective _ Complex.ofReal_injective
    ((distPolynomial_eq_map _).symm.trans (witness_eq ▸ dist_witness))

/-- The number of acyclic orientations of the 71-vertex graph, and the numbers of
distinct real roots and of nonreal roots (with multiplicity) of its polynomial. -/
theorem witness_counts :
    (GraphicalDist.orientations GraphicalDist.witnessGraph).card = 2*3^42*3628800*11^18 ∧
    (GraphicalDist.dist GraphicalDist.witnessGraph).roots.toFinset.card = 10 ∧
    (TransportationEhrhart.nonrealRoots
      (GraphicalDist.dist GraphicalDist.witnessGraph)).card = 2 :=
  GraphicalDist.orientation_count_consequences dist_witnessGraph

end GraphicalDistFamily
