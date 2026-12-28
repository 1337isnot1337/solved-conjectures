import Conjectures.EvenPathPackings.Positive
import Conjectures.EvenPathPackings.Tree
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Maximal packings of even paths with few ends at every vertex

Füredi, Riet and Tyomkyn conjectured that for every `k` there is a constant `c` such that every
finite graph `G` has a maximal collection of edge-disjoint paths of length `2 * k` in which every
vertex is an end of at most `c * degeneracy G` paths (`EvenPathConjecture k`).

* `exists_counterexample`: for `k ≥ 6` and `m ≥ 2` there is a bipartite graph of degeneracy two
  with `k * (m + 1)` vertices such that every maximal collection has a vertex that is an end of at
  least `(m - 1) / 4` paths.
* `evenPathConjecture_false`: the conjecture is false for every `k ≥ 6`.
* `evenPathConjecture_bipartite_false`: it is false for every `k ≥ 6` for bipartite graphs too.
* `evenPathConjecture_true`: the conjecture is true for `1 ≤ k ≤ 4`.
* `tree_question_negative`: the path cannot be replaced by an arbitrary tree in which all distances
  between leaves are even.

The case `k = 5` is not decided.
-/

namespace EvenPathPackings

open SimpleGraph

/-- **Theorem 1.** For all `k ≥ 6` and `m ≥ 2` there is a bipartite graph of degeneracy two with
`k * (m + 1)` vertices such that in every maximal collection of edge-disjoint paths of length
`2 * k` some vertex is an end of at least `(m - 1) / 4` paths. -/
theorem exists_counterexample {k m : ℕ} (hk : 6 ≤ k) (hm : 2 ≤ m) :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V),
      degeneracy G = 2 ∧ G.IsBipartite ∧ Nat.card V = k * (m + 1) ∧
        ∀ C : Finset (Σ u v : V, G.Walk u v), IsMaximalPacking G (2 * k) C →
          ∃ x, ((m : ℝ) - 1) / 4 ≤ endCount C x := by
  refine ⟨Vtx k m, inferInstance, chain k m, chain_degeneracy hk hm, chain_isBipartite k m, ?_,
    fun C hC => ?_⟩
  · rw [Nat.card_eq_fintype_card, chain_card_vertices hk (by omega)]
  · obtain ⟨x, hx⟩ := chain_endCount hk hm hC
    refine ⟨x, ?_⟩
    have : (m : ℝ) ≤ 4 * endCount C x + 1 := by exact_mod_cast hx
    linarith

/-- For every real `c` there is `m ≥ 2` with `2 * c < (m - 1) / 4`. -/
lemma exists_large (c : ℝ) : ∃ m : ℕ, 2 ≤ m ∧ c * 2 < ((m : ℝ) - 1) / 4 := by
  obtain ⟨m, hm⟩ := exists_nat_gt (8 * c + 1)
  refine ⟨m + 2, by omega, ?_⟩
  push_cast
  linarith

/-- The conjecture is false for every `k ≥ 6`, even if only bipartite graphs are considered. -/
theorem evenPathConjecture_bipartite_false {k : ℕ} (hk : 6 ≤ k) :
    ¬ ∃ c : ℝ, ∀ (V : Type) [Finite V] (G : SimpleGraph V), G.IsBipartite →
      ∃ C : Finset (Σ u v : V, G.Walk u v), IsMaximalPacking G (2 * k) C ∧
        ∀ x, (endCount C x : ℝ) ≤ c * degeneracy G := by
  rintro ⟨c, hc⟩
  obtain ⟨m, hm, hlt⟩ := exists_large c
  obtain ⟨V, _, G, hd, hb, -, hG⟩ := exists_counterexample hk hm
  obtain ⟨C, hC, hle⟩ := hc V G hb
  obtain ⟨x, hx⟩ := hG C hC
  have := hle x
  rw [hd] at this
  push_cast at this
  linarith

/-- **The conjecture of Füredi, Riet and Tyomkyn is false for every `k ≥ 6`.** -/
theorem evenPathConjecture_false {k : ℕ} (hk : 6 ≤ k) : ¬ EvenPathConjecture k := by
  rintro ⟨c, hc⟩
  exact evenPathConjecture_bipartite_false hk ⟨c, fun V _ G _ => hc V G⟩

/-- **Theorem 2.** The conjecture of Füredi, Riet and Tyomkyn is true for `1 ≤ k ≤ 4`. -/
theorem evenPathConjecture_true {k : ℕ} (hk1 : 1 ≤ k) (hk4 : k ≤ 4) : EvenPathConjecture k := by
  refine ⟨pathConst k, fun V _ G => ?_⟩
  obtain ⟨C, hC, h⟩ := exists_maximalPacking hk1 hk4 G
  exact ⟨C, hC, fun x => by exact_mod_cast h x⟩

/-- For `k ≥ 6` the path of length `2 * k` is a tree with even distances between its leaves for
which the packing statement fails. -/
theorem pathGraph_treePackingStatement_false {k : ℕ} (hk : 6 ≤ k) :
    (pathGraph (2 * k + 1)).IsTree ∧ EvenLeafDistances (pathGraph (2 * k + 1)) ∧
      ¬ TreePackingStatement (pathGraph (2 * k + 1)) := by
  refine ⟨isTree_pathGraph_add_one _, pathGraph_evenLeafDistances (by omega), ?_⟩
  rintro ⟨c, hc⟩
  obtain ⟨m, hm, hlt⟩ := exists_large c
  obtain ⟨C, hC, hle⟩ := hc (Vtx k m) (chain k m)
  obtain ⟨x, hx⟩ := chain_leafCount hk hm hC
  have h1 := hle x
  rw [chain_degeneracy hk hm] at h1
  have : (m : ℝ) ≤ 4 * leafCount C x + 1 := by exact_mod_cast hx
  push_cast at h1
  linarith

/-- **The question about trees has a negative answer**: the packing statement does not hold for
every finite tree with at least one edge in which all distances between leaves are even. -/
theorem tree_question_negative :
    ¬ ∀ (W : Type) [Finite W] [Nontrivial W] (T : SimpleGraph W), T.IsTree →
      EvenLeafDistances T → TreePackingStatement T := by
  intro h
  obtain ⟨h1, h2, h3⟩ := pathGraph_treePackingStatement_false (k := 6) le_rfl
  exact h3 (h _ _ h1 h2)

/-- It is enough to test induced subgraphs, as in the source paper. -/
theorem degenerateLE_iff_induced {V : Type*} [Finite V] {G : SimpleGraph V} {d : ℕ} :
    DegenerateLE G d ↔
      ∀ s : Set V, s.Nonempty → ∃ v ∈ s, {w | w ∈ s ∧ G.Adj v w}.ncard ≤ d := by
  constructor
  · intro h s hs
    obtain ⟨v, hv, hd⟩ := h ((⊤ : G.Subgraph).induce s) hs
    have hv : v ∈ s := hv
    refine ⟨v, hv, le_trans (Set.ncard_le_ncard (fun w hw => ?_) (Set.toFinite _)) hd⟩
    exact ⟨hv, hw.1, by simpa using hw.2⟩
  · intro h H hH
    obtain ⟨v, hv, hd⟩ := h H.verts hH
    refine ⟨v, hv, le_trans (Set.ncard_le_ncard (fun w hw => ?_) (Set.toFinite _)) hd⟩
    have hw : H.Adj v w := hw
    exact ⟨H.edge_vert hw.symm, H.adj_sub hw⟩

/-- For a tree with one vertex the packing statement fails for a trivial reason: every nonempty
graph contains a copy of the tree, whatever edges are deleted. -/
theorem treePackingStatement_unit_false : ¬ TreePackingStatement (⊥ : SimpleGraph Unit) := by
  rintro ⟨c, hc⟩
  obtain ⟨C, hC, -⟩ := hc Unit ⊥
  exact hC.maximal ⟨⟨⟨id, fun h => h.elim⟩, fun _ _ h => h⟩⟩

end EvenPathPackings
