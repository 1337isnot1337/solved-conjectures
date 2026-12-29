import Conjectures.EdgeCriticalTreeTriples.GraphStability

/-!
# The stability theorem for triangles
-/

namespace EdgeCriticalTreeTriples

open Finset

universe u

section final
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The graph `G - W`, kept on the same vertex set: all edges meeting `W` are removed. -/
def away (G : SimpleGraph V) (W : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∉ W ∧ y ∉ W
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

instance (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) : DecidableRel (away G W).Adj :=
  fun x y => inferInstanceAs (Decidable (G.Adj x y ∧ x ∉ W ∧ y ∉ W))

omit [DecidableEq V] in
lemma card_arcs (G : SimpleGraph V) [DecidableRel G.Adj] : #(arcs G) = 2 * #G.edgeFinset := by
  rw [← G.sum_degrees_eq_twice_card_edges]
  refine (card_filter_prod fun x y => G.Adj x y).trans (sum_congr rfl fun x _ => ?_)
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1; ext y; simp

lemma triangles_away (G : SimpleGraph V) [DecidableRel G.Adj] (W : Finset V) :
    (away G W).cliqueFinset 3 = {h ∈ G.cliqueFinset 3 | Disjoint h W} := by
  ext h
  rw [mem_filter]
  constructor
  · intro hh
    obtain ⟨x, y, z, -, -, -, rfl⟩ := card_eq_three.1 (isTripleSystem_triangles h hh)
    obtain ⟨h1, h2, h3⟩ := mem_triangles.1 hh
    refine ⟨mem_triangles.2 ⟨h1.1, h2.1, h3.1⟩, ?_⟩
    simp [h1.2.1, h1.2.2, h2.2.2]
  · rintro ⟨hh, hW⟩
    obtain ⟨x, y, z, -, -, -, rfl⟩ := card_eq_three.1 (isTripleSystem_triangles h hh)
    obtain ⟨h1, h2, h3⟩ := mem_triangles.1 hh
    simp only [disjoint_insert_left, disjoint_singleton_left] at hW
    exact mem_triangles.2 ⟨⟨h1, hW.1, hW.2.1⟩, ⟨h2, hW.1, hW.2.2⟩, ⟨h3, hW.2.1, hW.2.2⟩⟩

variable {α : Type*} [Fintype α] [DecidableEq α] {T : SimpleGraph α} {t : ℕ}

/-- **Stability for triangles.** A `T^△`-free graph with at least `(t/4 - δ) n²` triangles has a
set `W` of `t` vertices of degree at least `(1 - ε) n` such that `G - W` has `n²/4` edges up to
`ε n²`, at most `ε n²` triangles, and is bipartite after deleting at most `ε n²` edges. -/
theorem triangle_stability (hT : T.IsTree) (ht : 1 ≤ t)
    (hτ : T.vertexCoverNum = (t + 1 : ℕ)) (hσ : crosscutNum T = (t + 1 : ℕ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj], (triangleExpansion T).Free G →
      (t / 4 - δ) * (Fintype.card V : ℝ) ^ 2 ≤ #(G.cliqueFinset 3) → ∃ W : Finset V, #W = t ∧
        (∀ w ∈ W, (1 - ε) * (Fintype.card V : ℝ) ≤ G.degree w) ∧
        |(#(away G W).edgeFinset : ℝ) - (Fintype.card V : ℝ) ^ 2 / 4| ≤
          ε * (Fintype.card V : ℝ) ^ 2 ∧
        (#((away G W).cliqueFinset 3) : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 ∧
        ∃ (B : SimpleGraph V) (_ : DecidableRel B.Adj), B ≤ away G W ∧ B.IsBipartite ∧
          (#((away G W).edgeFinset \ B.edgeFinset) : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 := by
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  let η : ℝ := ε / (t + 1)
  have hη : 0 < η := by positivity
  have he : η * (t + 1) = ε := by simp only [η]; field_simp
  have he1 : 2 * η ≤ ε := by nlinarith
  obtain ⟨δ, hδ, n₀, h⟩ := exists_dominating_set_graph.{u} hT ht hτ hσ η hη
  refine ⟨δ / 2, by positivity, n₀, fun V _ _ hn G _ hG hlow => ?_⟩
  have hfree := (expansionFree_triangles_iff G).2 hG
  obtain ⟨h1, h2, h3⟩ := h V hn G hfree
  obtain ⟨W, A, hW, h4, h5⟩ := h3 (by linarith)
  set n := Fintype.card V
  set H := G.cliqueFinset 3
  set N := (n : ℝ) ^ 2 with hN
  have hN0 : 0 ≤ N := by positivity
  have he2 : 2 * (η * N) ≤ ε * N := by nlinarith
  have he3 : 0 ≤ η * N := by positivity
  have he4 : t * (η * N) + η * N = ε * N := by rw [← he]; ring
  have hfull : (#(full H W ∩ cross A) : ℝ) ≤ #(full H W) := by
    exact_mod_cast card_le_card inter_subset_left
  obtain ⟨w₀, hw₀⟩ : W.Nonempty := card_pos.1 (by omega)
  refine ⟨W, hW, fun w hw => ?_, ?_, ?_, ?_⟩
  · -- degrees
    let D := G.neighborFinset w
    have hsub : full H W ∩ cross A ⊆ (D ∩ A) ×ˢ (D \ A) ∪ (D \ A) ×ˢ (D ∩ A) := by
      rintro ⟨x, y⟩ h
      obtain ⟨h, h'⟩ := mem_inter.1 h
      have h6 := mem_triangles.1 (mem_full.1 h w hw)
      rw [mem_cross] at h'
      simp only [D, mem_union, mem_product, mem_inter, mem_sdiff, SimpleGraph.mem_neighborFinset]
      have := h6.2.1.symm; have := h6.2.2.symm
      tauto
    have h6 := (card_le_card hsub).trans (card_union_le _ _)
    rw [card_product, card_product] at h6
    have h7 : #(D ∩ A) + #(D \ A) = G.degree w := by
      rw [card_inter_add_card_sdiff, SimpleGraph.card_neighborFinset_eq_degree]
    have h6' : (#(full H W ∩ cross A) : ℝ) ≤
        #(D ∩ A) * #(D \ A) + #(D \ A) * #(D ∩ A) := by exact_mod_cast h6
    have h7' : (#(D ∩ A) + #(D \ A) : ℝ) = G.degree w := by exact_mod_cast h7
    have h8 : (1 - 2 * η) * N ≤ (G.degree w : ℝ) ^ 2 := by
      rw [← h7']; nlinarith [sq_nonneg ((#(D ∩ A) : ℝ) - #(D \ A))]
    by_contra! hcon
    have hd : (0 : ℝ) ≤ G.degree w := by positivity
    have hn0 : (0 : ℝ) ≤ n := by positivity
    have h9 : (G.degree w : ℝ) < (1 - 2 * η) * n := by
      refine hcon.trans_le ?_; gcongr
    have h10 : (0 : ℝ) < (1 - 2 * η) * n := hd.trans_lt h9
    have h11 : (G.degree w : ℝ) ^ 2 < ((1 - 2 * η) * n) ^ 2 := by gcongr
    have h12 : 0 ≤ (1 - 2 * η) * (2 * η) * (n : ℝ) ^ 2 := by
      have : 0 ≤ 1 - 2 * η := by
        by_contra! h; nlinarith
      positivity
    rw [hN] at h8
    nlinarith
  · -- edges
    have h6 : #(full H W ∩ cross A) ≤ #(arcs (away G W)) := by
      refine card_le_card ?_
      rintro ⟨x, y⟩ h
      have h7 := (mem_inter.1 h).1
      have h8 := full_notMem hfree.1 h7
      exact mem_arcs.2 ⟨(mem_triangles.1 (mem_full.1 h7 w₀ hw₀)).1, h8.1, h8.2⟩
    have h7 : #(arcs (away G W)) ≤ #(arcs G) := by
      refine card_le_card ?_
      rintro ⟨x, y⟩ h
      exact mem_arcs.2 (mem_arcs.1 h).1
    have h8 := card_arcs (away G W)
    have h6' : (#(full H W ∩ cross A) : ℝ) ≤ 2 * #(away G W).edgeFinset := by
      exact_mod_cast h6.trans h8.le
    have h7' : (2 * #(away G W).edgeFinset : ℝ) ≤ #(arcs G) := by
      exact_mod_cast h8.ge.trans h7
    rw [abs_le]
    constructor <;> linarith
  · -- triangles
    rw [triangles_away]
    have h6 := card_avoid_le (W := W) hfree.1
    rw [hW] at h6
    have h6' : (t * #(full H W) + 2 * #{h ∈ H | Disjoint h W} : ℝ) ≤ 2 * #H := by
      exact_mod_cast h6
    have h7 : t * ((1 / 2 - η) * N) ≤ t * #(full H W) := by gcongr; exact h5.trans hfull
    linarith
  · -- a large bipartite subgraph
    let B : SimpleGraph V :=
      { Adj := fun x y => (away G W).Adj x y ∧ ¬ (x ∈ A ↔ y ∈ A)
        symm := ⟨fun _ _ h => ⟨h.1.symm, fun h' => h.2 h'.symm⟩⟩
        loopless := ⟨fun _ h => h.2 Iff.rfl⟩ }
    have hBdec : DecidableRel B.Adj := fun x y =>
      inferInstanceAs (Decidable ((away G W).Adj x y ∧ ¬ (x ∈ A ↔ y ∈ A)))
    refine ⟨B, hBdec, fun x y h => h.1, ?_, ?_⟩
    · have c : B.Coloring Bool := SimpleGraph.Coloring.mk (fun x => decide (x ∈ A)) (by
        intro x y h; simpa using h.2)
      simpa using c.colorable
    · have h6 : #(arcs (away G W \ B)) ≤ #(arcs G \ cross A) := by
        refine card_le_card ?_
        rintro ⟨x, y⟩ h
        have h7 := mem_arcs.1 h
        rw [SimpleGraph.sdiff_adj] at h7
        refine mem_sdiff.2 ⟨mem_arcs.2 h7.1.1, fun h' => h7.2 ⟨h7.1, mem_cross.1 h'⟩⟩
      have h7 : #(arcs (away G W \ B)) = 2 * #((away G W).edgeFinset \ B.edgeFinset) :=
        (card_arcs _).trans (by congr 2; ext e; simp)
      rw [h7] at h6
      have h6' : (2 * #((away G W).edgeFinset \ B.edgeFinset) : ℝ) ≤ #(arcs G \ cross A) := by
        exact_mod_cast h6
      linarith

end final

end EdgeCriticalTreeTriples
