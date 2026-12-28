import Conjectures.RamaniPortCost.Auxiliary
import Conjectures.RamaniPortCost.Geometry

/-!
# The minimum cost of graph-constrained port arrays

Ramani (arXiv:2608.16035), Problem 10.4.  For a finite graph `J` with positive costs `w`, `P_N` is
the least cost of a port array with `N` rows and `L_N` the least cost of positive integer labels
whose product along every edge is at least `N`.  The submodules contain:

* `Basic`: port arrays, `portCost` (`P_N`) and `productCost` (`L_N`).
* `Auxiliary`: the formula for `P_N` by an independent set in an auxiliary graph, for every `N`.
* `Minima`, `Product`, `Formula`: the greedy formula for `L_N` and its leading coefficient.
* `Equitable`, `Sparse`: `P_N = L_N` for every `N ≥ 1` when the 3-core of `J` is bipartite.
* `FourRows`: equality at every order is equivalent to equality at four rows and to
  3-colorability, for graphs satisfying the neighborhood condition.
* `Decomposition`: the published partite decomposition theorem, stated as the proposition
  `PartiteDecompositionTheorem J`.
* `Random`, `Switching`, `HostPair`, `Host`, `HostGraph`: typical graphs with exact degrees.
* `Large`: `P_N = L_N` for all large `N` and the asymptotic formula for `P_N`, both conditional on
  `PartiteDecompositionTheorem J`.
* `Crown`: the exact order of the crown construction and, under the same condition on the port
  graph, the second term of its size.
* `Examples`, `Geometry`: cycles, stars, the complete graph on four vertices, and the two port
  graphs obtained from projective planes.
-/

namespace RamaniPortCost

section Further

open Finset

variable {V : Type*} [Fintype V]

/-- Equation (3) for the port cost holds without further hypotheses when the 3-core is bipartite. -/
theorem portCost_asymptotic_of_bipartite_core {J : SimpleGraph V}
    (hJ : (J.induce (threeCore J : Set V)).IsBipartite) {w : V → ℝ} (hw : ∀ i, 0 < w i)
    {L : List (ℝ × ℝ)} {R : Finset V} (h : Reduction J w (nonisolates J) L R) :
    ∃ K, ∀ N, 1 ≤ N →
      |portCost J w N - (wt w (isolates J) + leadCoeff w L R * √N)| ≤ K := by
  obtain ⟨K, hK⟩ := productCost_asymptotic J hw h
  exact ⟨K, fun N hN => by rw [(portCost_eq_of_bipartite_core hJ hw hN).1]; exact hK N hN⟩

open Classical in
/-- The 3-core of a 2-degenerate graph is empty, so Theorem 1 applies to it at every order. -/
theorem portCost_eq_of_two_degenerate {J : SimpleGraph V}
    (hJ : ∀ W : Finset V, W.Nonempty → ∃ u ∈ W, (W.filter (J.Adj u)).card ≤ 2) {w : V → ℝ}
    (hw : ∀ i, 0 < w i) {N : ℕ} (hN : 1 ≤ N) : portCost J w N = productCost J w N ∧
      ∃ a, EquitablyRealizable J N a ∧ cost w a = portCost J w N := by
  refine portCost_eq_of_bipartite_core ?_ hw hN
  have h0 : threeCore J = ∅ := by
    by_contra h
    obtain ⟨u, hu, h2⟩ := hJ _ (Finset.nonempty_iff_ne_empty.2 h)
    have := (threeCore_spec J).1 u hu
    omega
  exact ⟨SimpleGraph.Coloring.mk (fun _ => 0) fun {u} =>
    absurd (h0 ▸ mem_coe.1 u.2 : u.1 ∈ (∅ : Finset V)) (notMem_empty _)⟩

/-- The published hypothesis holds for a graph without edges. -/
theorem partiteDecompositionTheorem_bot : PartiteDecompositionTheorem (⊥ : SimpleGraph V) := by
  classical
  intro d _
  refine ⟨0, 1, one_pos, 0, fun n _ a _ D _ _ _ G _ hdiv => ⟨∅, by simp, ?_⟩⟩
  intro i j x y hxy
  obtain ⟨⟨m, hm⟩, -⟩ := hdiv
  have := hm i j
  rw [ite_eq_right (by simp), card_eq_zero, filter_eq_empty_iff] at this
  exact absurd hxy (this (mem_univ (x, y)))

/-- The published hypothesis holds for a single edge. -/
theorem partiteDecompositionTheorem_edge :
    PartiteDecompositionTheorem (⊤ : SimpleGraph (Fin 2)) := by
  classical
  intro d _
  refine ⟨0, 1, one_pos, 0, fun n _ a _ D _ _ _ G _ hdiv =>
    ⟨univ.filter fun φ => G.Adj ⟨0, φ 0⟩ ⟨1, φ 1⟩, ?_, ?_⟩⟩
  · intro φ hφ i j hij
    have h := (mem_filter.1 hφ).2
    fin_cases i <;> fin_cases j
    · simp at hij
    · exact h
    · exact h.symm
    · simp at hij
  · intro i j x y hxy
    obtain ⟨⟨m, hm⟩, -⟩ := hdiv
    have hij : (⊤ : SimpleGraph (Fin 2)).Adj i j := by
      by_contra hij
      have := hm i j
      rw [ite_eq_right hij, card_eq_zero, filter_eq_empty_iff] at this
      exact this (mem_univ (x, y)) hxy
    refine ⟨hij, ?_⟩
    fin_cases i <;> fin_cases j
    · simp at hij
    · refine ⟨Fin.cons x (Fin.cons y finZeroElim), ⟨?_, rfl, rfl⟩, ?_⟩
      · simpa using hxy
      · rintro φ ⟨-, h1, h2⟩
        funext k
        fin_cases k
        · exact h1
        · exact h2
    · refine ⟨Fin.cons y (Fin.cons x finZeroElim), ⟨?_, rfl, rfl⟩, ?_⟩
      · simpa using hxy.symm
      · rintro φ ⟨-, h1, h2⟩
        funext k
        fin_cases k
        · exact h2
        · exact h1
    · simp at hij

variable {P : Type*} [Fintype P] [DecidableEq P] {E : Finset (Finset P)} {B : Finset P}

/-- Equation (8) holds without further hypotheses when the port graph has bipartite 3-core. -/
theorem maxCrownEdges_asymptotic_of_bipartite_core (hE : ∀ p, ∃ e ∈ E, p ∈ e)
    (hE2 : ∀ e ∈ E, 2 ≤ e.card) (hB : 0 < B.card)
    (hJ : ((portGraph E B).induce (threeCore (portGraph E B) : Set _)).IsBipartite)
    {L : List (ℝ × ℝ)} {R : Finset {p // p ∉ B}}
    (h : Reduction (portGraph E B) (fun _ => 1) (nonisolates (portGraph E B)) L R) :
    ∃ K, ∀ n : ℕ, |(maxCrownEdges E B n : ℝ) - (E.card / B.card * n -
      E.card * leadCoeff (fun _ => 1) L R / (B.card * √B.card) * √n)| ≤ K :=
  maxCrownEdges_asymptotic_of_portCost hE hE2 hB
    (portCost_asymptotic_of_bipartite_core hJ (fun _ => one_pos) h)

end Further

end RamaniPortCost
