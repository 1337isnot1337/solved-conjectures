import Conjectures.TreeAlphaFragileIndependenceDegeneracy.Complete
import Conjectures.TreeAlphaFragileIndependenceDegeneracy.Separator

/-!
# Fractionally tree-α-fragile graph classes have bounded independence degeneracy

Dallard, Milanič, Munaro and Yang (arXiv 2506.12424, Conjecture 1.4) conjectured that every fractionally
tree-`α`-fragile graph class has bounded independence degeneracy. This development proves the conjecture
and the results on map graphs in `results/tree-alpha-fragile-independence-degeneracy/PROOF.md`. No
theorem from the literature is assumed.

* `indepDegeneracy_le`: if `1/2 < β` and a finite graph has a `β`-general cover by sets that induce graphs of
  tree-independence number at most `k`, then its independence degeneracy is at most `2k(k+1)/(2β-1)`.
* `indepDegeneracy_le_of_fragile`, `conjecture_1_4`: the bound `6k(k+1)` with `k = max(1, f(3))` for
  fractionally tree-`α`-fragile classes, and the conjecture.
* `half_cover_completeBipartite`: there is no such bound for `β = 1/2`.
* `indepDegeneracy_le_treeAlpha`, `treeAlpha_completeBipartite`: for `β = 1` the best bound is `k`
  (`indepDegeneracy_le_of_cover_one`).
* `proposition_3`: every `g`-map graph has clique cover degeneracy at most `8 + √(8g)`, and some `g`-map
  graph has clique cover degeneracy at least `2 + ⌊√(2g)⌋`.
* `IsMapGraph.corollary_4`: every `g`-map graph with `n ≥ 1` vertices has a clique-based separator of at
  most `97 √((g+1)n)` cliques. `IsMapGraph.exists_cliqueSeparator` has `15` in place of `97`.

The definitions are in the modules `Defs`, `Surface` (embeddings and the Euler genus), `MapGraph` and
`Separator` of the directory `TreeAlphaFragileIndependenceDegeneracy`.
-/

namespace TreeAlphaFragileIndependenceDegeneracy

universe u

/-- **Proposition 3.** Every finite `g`-map graph has clique cover degeneracy at most `8 + √(8g)`, and some
finite `g`-map graph has clique cover degeneracy at least `2 + ⌊√(2g)⌋`. -/
theorem proposition_3 (g : ℕ) :
    (∀ (V : Type u) [Finite V] (G : SimpleGraph V), IsMapGraph g G →
      (cliqueCoverDegeneracy G : ℝ) ≤ 8 + √(8 * g)) ∧
    ∃ (n : ℕ) (G : SimpleGraph (Fin n ⊕ Fin n)), IsMapGraph g G ∧
      2 + ⌊√(2 * g)⌋₊ ≤ cliqueCoverDegeneracy G :=
  ⟨fun _ _ _ hG => hG.cliqueCoverDegeneracy_le, exists_cliqueCoverDegeneracy_ge g⟩

open SimpleGraph
open scoped Classical

universe v

/-- The first remark of the written proof: any single value `r ≥ 3` gives a bound. -/
theorem indepDegeneracy_le_of_fragile_at {𝒢 : ∀ V : Type v, SimpleGraph V → Prop} {f : ℕ → ℕ}
    (h : FragileWith 𝒢 f) {r : ℕ} (hr : 3 ≤ r) {V : Type v} [Finite V] {G : SimpleGraph V}
    (hG : 𝒢 V G) :
    (indepDegeneracy G : ℝ) ≤ 2 * f r * (f r + 1) / (1 - 2 / r) := by
  obtain ⟨𝒞, h1, h2⟩ := h r (by omega) V G hG
  have hr' : (3 : ℝ) ≤ r := by exact_mod_cast hr
  have h3 : 1 / (r : ℝ) ≤ 1 / 3 := one_div_le_one_div_of_le (by norm_num) hr'
  refine (indepDegeneracy_le (by linarith) h1 h2).trans (le_of_eq ?_)
  congr 1
  ring

/-- The case `β = 1` for covers: the independence degeneracy is at most `k`. -/
theorem indepDegeneracy_le_of_cover_one {V : Type v} [Finite V] {G : SimpleGraph V} {k : ℕ}
    {𝒞 : Multiset (Finset V)} (h𝒞 : IsGeneralCover 1 𝒞)
    (hk : ∀ C ∈ 𝒞, treeAlpha (G.induce (C : Set V)) ≤ k) : indepDegeneracy G ≤ k := by
  obtain ⟨C, hC⟩ := Multiset.exists_mem_of_ne_zero h𝒞.1
  have hall : ∀ v, v ∈ C := by
    intro v
    have h1 : 𝒞.card ≤ (𝒞.filter (v ∈ ·)).card := by
      have := h𝒞.2 v
      rw [one_mul] at this
      exact_mod_cast this
    have h2 := Multiset.eq_of_le_of_card_le (Multiset.filter_le (v ∈ ·) 𝒞) h1
    exact Multiset.filter_eq_self.1 h2 C hC
  refine csSup_le' fun d hd => ?_
  obtain ⟨X, ⟨x, hx⟩, h⟩ := hd
  refine le_trans ?_ ((indepDegeneracy_le_treeAlpha _).trans (hk C hC))
  refine HasDenseSubgraph.le_indepDegeneracy ⟨Subtype.val ⁻¹' X, ⟨⟨x, hall x⟩, hx⟩, fun v => ?_⟩
  refine (h ⟨v.1.1, v.2⟩).trans ?_
  obtain ⟨s, hs⟩ := exists_isNIndepSet_indepNum
    (G := (G.induce X).induce ((G.induce X).neighborSet ⟨v.1.1, v.2⟩))
  let e : (G.induce X).neighborSet ⟨v.1.1, v.2⟩ →
      ((G.induce (C : Set V)).induce (Subtype.val ⁻¹' X)).neighborSet v :=
    fun w => ⟨⟨⟨w.1.1, hall _⟩, w.1.2⟩, w.2⟩
  have he : Function.Injective e := fun a b hab =>
    Subtype.ext (Subtype.ext (congrArg (fun z => (z.1.1.1 : V)) hab))
  beta_reduce
  rw [← hs.card_eq, ← Finset.card_image_of_injective s he]
  refine IsIndepSet.card_le_indepNum ?_
  intro a ha b hb hab
  obtain ⟨a', ha', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ha)
  obtain ⟨b', hb', rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hb)
  exact fun h => hs.isIndepSet ha' hb' (fun h' => hab (by rw [h'])) h

/-- The inequality `θ ≤ 16 α + g` for map graphs, from the written proof of Corollary 4. -/
theorem IsMapGraph.cliqueCoverNum_le {V : Type v} [Finite V] {G : SimpleGraph V} {g : ℕ}
    (hG : IsMapGraph g G) : cliqueCoverNum G ≤ 16 * G.indepNum + g := by
  have := Fintype.ofFinite V
  have key : ∀ X : Finset V, ∃ (I : Finset V) (𝒦 : Finset (Set V)), I ⊆ X ∧
      G.IsIndepSet (I : Set V) ∧ 𝒦.card ≤ 16 * I.card + g ∧ (∀ K ∈ 𝒦, G.IsClique K) ∧
      ∀ v ∈ X, ∃ K ∈ 𝒦, v ∈ K := by
    intro X
    induction X using Finset.strongInduction with
    | _ X ih =>
      by_cases hX : X.card ≤ g
      · refine ⟨∅, X.image fun v => {v}, by simp, by simp, Finset.card_image_le.trans (by omega), ?_,
          fun v hv => ⟨{v}, Finset.mem_image_of_mem _ hv, rfl⟩⟩
        intro K hK
        obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hK
        simp
      · push Not at hX
        obtain ⟨x, hx, 𝒦, h1, h2, h3⟩ := hG.exists_vertex (Finset.card_pos.1 (by omega : 0 < X.card))
        have h4 : 𝒦.card ≤ 15 := by
          by_contra h
          have := Nat.mul_le_mul_left X.card (by omega : 16 ≤ 𝒦.card)
          omega
        obtain ⟨I, 𝒦', h5, h6, h7, h8, h9⟩ := ih (X.filter fun v => v ≠ x ∧ ¬ G.Adj x v)
          (Finset.filter_ssubset.2 ⟨x, hx, by simp⟩)
        have hI : ∀ v ∈ I, v ≠ x ∧ ¬ G.Adj x v := fun v hv => (Finset.mem_filter.1 (h5 hv)).2
        refine ⟨insert x I, insert {x} (𝒦 ∪ 𝒦'), ?_, ?_, ?_, ?_, ?_⟩
        · exact Finset.insert_subset hx (h5.trans (Finset.filter_subset _ _))
        · rw [Finset.coe_insert]
          intro a ha b hb hab
          rcases ha with rfl | ha <;> rcases hb with rfl | hb
          · exact absurd rfl hab
          · exact (hI b hb).2
          · exact fun h => (hI a ha).2 h.symm
          · exact h6 ha hb hab
        · rw [Finset.card_insert_of_notMem fun h => (hI x h).1 rfl]
          have h10 := Finset.card_insert_le ({x} : Set V) (𝒦 ∪ 𝒦')
          have h11 := Finset.card_union_le 𝒦 𝒦'
          omega
        · intro K hK
          rcases Finset.mem_insert.1 hK with rfl | hK
          · simp
          · exact (Finset.mem_union.1 hK).elim (h2 K) (h8 K)
        · intro v hv
          by_cases hvx : v = x
          · exact ⟨{x}, Finset.mem_insert_self _ _, hvx⟩
          by_cases hxv : G.Adj x v
          · obtain ⟨K, hK, h⟩ := h3 v hv hxv
            exact ⟨K, Finset.mem_insert_of_mem (Finset.mem_union_left _ hK), h⟩
          · obtain ⟨K, hK, h⟩ := h9 v (Finset.mem_filter.2 ⟨hv, hvx, hxv⟩)
            exact ⟨K, Finset.mem_insert_of_mem (Finset.mem_union_right _ hK), h⟩
  obtain ⟨I, 𝒦, -, h1, h2, h3, h4⟩ := key Finset.univ
  have h5 := h1.card_le_indepNum
  exact (TreeAlphaFragileIndependenceDegeneracy.cliqueCoverNum_le 𝒦 h3
    fun v => h4 v (Finset.mem_univ v)).trans (by omega)

/-- The definition of map graphs is not vacuous: `K_{n,n}` is not a planar map graph if `n ≥ 9`. -/
theorem not_isMapGraph_zero_completeBipartite {n : ℕ} (hn : 9 ≤ n) :
    ¬ IsMapGraph 0 (completeBipartiteGraph (Fin n) (Fin n)) := by
  intro h
  have h1 := h.cliqueCoverDegeneracy_le
  have h2 : n ≤ cliqueCoverDegeneracy (completeBipartiteGraph (Fin n) (Fin n)) := by
    refine (indepDegeneracy_completeBipartite n).symm.le.trans (csSup_le' ?_)
    rintro k ⟨X, hX, h⟩
    exact HasDenseSubgraph.le_cliqueCoverDegeneracy ⟨X, hX, fun v =>
      (h v).trans (indepNum_le_cliqueCoverNum _)⟩
  have h3 : (9 : ℝ) ≤ cliqueCoverDegeneracy (completeBipartiteGraph (Fin n) (Fin n)) := by
    exact_mod_cast hn.trans h2
  norm_num at h1
  linarith

end TreeAlphaFragileIndependenceDegeneracy
