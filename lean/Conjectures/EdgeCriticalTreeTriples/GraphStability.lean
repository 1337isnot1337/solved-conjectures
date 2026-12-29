import Conjectures.EdgeCriticalTreeTriples.MantelStability
import Mathlib.Combinatorics.SimpleGraph.Copy
import Mathlib.Combinatorics.SimpleGraph.Bipartite

/-!
# Stability for the number of triangles
-/

namespace EdgeCriticalTreeTriples

open Finset

universe u

/-- The graph `T^△`: every edge of `T` together with its private vertex becomes a triangle. -/
def triangleExpansion {α : Type*} (T : SimpleGraph α) : SimpleGraph (α ⊕ T.edgeSet) where
  Adj x y := match x, y with
    | .inl a, .inl b => T.Adj a b
    | .inl a, .inr e => a ∈ e.1
    | .inr e, .inl a => a ∈ e.1
    | .inr _, .inr _ => False
  symm := ⟨by rintro (a | e) (b | f) h <;> first | exact h.symm | exact h⟩
  loopless := ⟨by rintro (a | e) h; exacts [T.irrefl h, h]⟩

/-- `T^△` is the union of the triangles on the triples of the expansion. -/
theorem triangleExpansion_adj_iff {α : Type*} (T : SimpleGraph α) (x y : α ⊕ T.edgeSet) :
    (triangleExpansion T).Adj x y ↔ x ≠ y ∧ ∃ e, x ∈ expansionEdge T e ∧ y ∈ expansionEdge T e := by
  classical
  have hl : ∀ (a : α) (e : T.edgeSet), Sum.inl a ∈ expansionEdge T e ↔ a ∈ e.1 := by
    intro a e; simp [expansionEdge]
  have hr : ∀ (f e : T.edgeSet), Sum.inr f ∈ expansionEdge T e ↔ f = e := by
    intro f e; simp [expansionEdge]
  rcases x with a | e <;> rcases y with b | f
  · simp only [hl, ne_eq, Sum.inl.injEq]
    constructor
    · intro h
      exact ⟨T.ne_of_adj h, ⟨s(a, b), h⟩, by simp, by simp⟩
    · rintro ⟨hne, ⟨e, he⟩, h1, h2⟩
      obtain rfl := (Sym2.mem_and_mem_iff hne).1 ⟨h1, h2⟩
      exact he
  · simp only [hl, hr]
    exact ⟨fun h => ⟨by simp, f, h, rfl⟩, by rintro ⟨-, e, h, rfl⟩; exact h⟩
  · simp only [hl, hr]
    exact ⟨fun h => ⟨by simp, e, rfl, h⟩, by rintro ⟨-, _, rfl, h⟩; exact h⟩
  · simp only [hr]
    exact ⟨fun h => h.elim, by rintro ⟨hne, _, rfl, rfl⟩; exact (hne rfl).elim⟩

section
variable {α : Type*} {T : SimpleGraph α} {V : Type*} [Fintype V] [DecidableEq V]

/-- A graph contains `T^△` precisely when its triangles contain the expansion of `T`. -/
theorem isContained_triangleExpansion_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    (triangleExpansion T).IsContained G ↔ ContainsExpansion T (G.cliqueFinset 3) := by
  constructor
  · rintro ⟨f⟩
    refine ⟨f.toEmbedding, ?_⟩
    rintro ⟨e, he⟩
    induction e with | _ a b =>
    rw [map_expansionEdge _ a b he, mem_triangles]
    refine ⟨f.toHom.map_adj ?_, f.toHom.map_adj ?_, f.toHom.map_adj ?_⟩
    · exact he
    · exact Sym2.mem_mk_left a b
    · exact Sym2.mem_mk_right a b
  · rintro ⟨φ, h⟩
    refine ⟨⟨⟨φ, ?_⟩, φ.injective⟩⟩
    intro x y hxy
    obtain ⟨hne, e, hx, hy⟩ := (triangleExpansion_adj_iff T x y).1 hxy
    exact (SimpleGraph.mem_cliqueFinset_iff.1 (h e)).1 (mem_coe.2 (mem_map_of_mem φ hx))
      (mem_coe.2 (mem_map_of_mem φ hy)) (φ.injective.ne hne)

lemma expansionFree_triangles_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    ExpansionFree T (G.cliqueFinset 3) ↔ (triangleExpansion T).Free G := by
  rw [SimpleGraph.Free, isContained_triangleExpansion_iff]
  exact ⟨fun h => h.2, fun h => ⟨isTripleSystem_triangles, h⟩⟩

end

section stab
variable {α : Type*} [Fintype α] [DecidableEq α] {T : SimpleGraph α} {t : ℕ}

set_option maxHeartbeats 800000 in
/-- **Structure of graphs with nearly the maximum number of triangles.** -/
theorem exists_dominating_set_graph (hT : T.IsTree) (ht : 1 ≤ t)
    (hτ : T.vertexCoverNum = (t + 1 : ℕ)) (hσ : crosscutNum T = (t + 1 : ℕ)) (ε : ℝ) (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ n₀ : ℕ, ∀ (V : Type u) [Fintype V] [DecidableEq V], n₀ ≤ Fintype.card V →
      ∀ (G : SimpleGraph V) [DecidableRel G.Adj], ExpansionFree T (G.cliqueFinset 3) →
      (#(arcs G) : ℝ) ≤ (1 / 2 + ε) * (Fintype.card V : ℝ) ^ 2 ∧
      (2 * #(G.cliqueFinset 3) : ℝ) ≤ (t / 2 + ε) * (Fintype.card V : ℝ) ^ 2 ∧
      ((t / 2 - δ) * (Fintype.card V : ℝ) ^ 2 ≤ 2 * #(G.cliqueFinset 3) →
        ∃ W A : Finset V, #W = t ∧ (#(arcs G \ cross A) : ℝ) ≤ ε * (Fintype.card V : ℝ) ^ 2 ∧
          (1 / 2 - ε) * (Fintype.card V : ℝ) ^ 2 ≤ #(full (G.cliqueFinset 3) W ∩ cross A)) := by
  classical
  wlog hε1 : ε < 1 / 4 generalizing ε
  · obtain ⟨δ, hδ, n₀, h⟩ := this (1 / 5) (by norm_num) (by norm_num)
    refine ⟨δ, hδ, n₀, fun V _ _ hn G _ hfree => ?_⟩
    obtain ⟨h1, h2, h3⟩ := h V hn G hfree
    have hn2 : (0 : ℝ) ≤ (Fintype.card V : ℝ) ^ 2 := by positivity
    refine ⟨by nlinarith, by nlinarith, fun hH => ?_⟩
    obtain ⟨W, A, hW, h4, h5⟩ := h3 hH
    exact ⟨W, A, hW, by nlinarith, by nlinarith⟩
  obtain ⟨D⟩ := exists_treeData hT ht hτ hσ
  have ht' : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have ht0 : (0 : ℝ) < t := by linarith
  let η : ℝ := ε / (100 * t)
  have hη : 0 < η := by positivity
  have hηt : t * η * 100 = ε := by simp only [η]; field_simp
  have hηε : η * 100 ≤ ε := by nlinarith
  obtain ⟨δ₁, hδ₁, n₁, hn₁⟩ := D.shadow_structure.{u} hT η hη
  let η₂ : ℝ := min η (δ₁ / (2 * t))
  have hη₂ : 0 < η₂ := by positivity
  have m1 : η₂ ≤ η := min_le_left _ _
  have m2 : t * η₂ ≤ δ₁ / 2 := by
    calc t * η₂ ≤ t * (δ₁ / (2 * t)) := by gcongr; exact min_le_right _ _
      _ = _ := by field_simp
  obtain ⟨n₂, hn₂⟩ := few_triangles.{u} (t + 1) η₂ hη₂
  obtain ⟨n₃, hn₃⟩ := few_triangles.{u} (t + 1) (2 * η) (by positivity)
  let δ : ℝ := min η (δ₁ / 2)
  have m3 : δ ≤ η := min_le_left _ _
  have m4 : δ ≤ δ₁ / 2 := min_le_right _ _
  refine ⟨δ, by positivity, n₁ + n₂ + n₃ + 1, fun V _ _ hn G _ hfree => ?_⟩
  set H := G.cliqueFinset 3
  obtain ⟨h1, h2⟩ := hn₁ V (by omega) H hfree
  set n := Fintype.card V
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
  have hS : (#(oShadow H) : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : #(oShadow H) ≤ n ^ 2 := (card_le_univ _).trans (by rw [Fintype.card_prod, sq])
    exact_mod_cast this
  have hcrude : (#H : ℝ) ≤ (t + 1) * (n : ℝ) ^ 2 := by nlinarith
  have h3 := (hn₂ V (by omega) G hcrude).1
  have h4 := (hn₃ V (by omega) G hcrude).2
  have hSA : (#(oShadow H) : ℝ) ≤ #(arcs G) := by
    exact_mod_cast card_le_card oShadow_triangles_subset
  change (#(arcs G) : ℝ) ≤ (1 / 2 + η₂) * (n : ℝ) ^ 2 at h3
  have hSt : t * (#(oShadow H) : ℝ) ≤ t * ((1 / 2 + η₂) * (n : ℝ) ^ 2) := by
    gcongr; exact hSA.trans h3
  have p1 : η₂ * (n : ℝ) ^ 2 ≤ η * (n : ℝ) ^ 2 := by gcongr
  have p2 : t * η₂ * (n : ℝ) ^ 2 ≤ t * η * (n : ℝ) ^ 2 := by gcongr
  have p3 : t * η * (n : ℝ) ^ 2 * 100 = ε * (n : ℝ) ^ 2 := by rw [← hηt]; ring
  have p4 : η * (n : ℝ) ^ 2 ≤ t * η * (n : ℝ) ^ 2 := by
    have : 0 ≤ η * (n : ℝ) ^ 2 := by positivity
    nlinarith
  have p5 : t * η₂ * (n : ℝ) ^ 2 ≤ δ₁ / 2 * (n : ℝ) ^ 2 := by gcongr
  have p6 : δ * (n : ℝ) ^ 2 ≤ η * (n : ℝ) ^ 2 := by gcongr
  have p7 : δ * (n : ℝ) ^ 2 ≤ δ₁ / 2 * (n : ℝ) ^ 2 := by gcongr
  have p8 : 0 ≤ η * (n : ℝ) ^ 2 := by positivity
  refine ⟨by linarith, by linarith, fun hH => ?_⟩
  obtain ⟨Λ, hΛ⟩ := h2 (by linarith)
  have hS' : (1 / 2 - 2 * η) * (n : ℝ) ^ 2 ≤ #(oShadow H) := by
    have a : (t : ℝ) * ((1 / 2 - 2 * η) * (n : ℝ) ^ 2) ≤ t * #(oShadow H) := by linarith
    exact le_of_mul_le_mul_left a (by linarith)
  obtain ⟨A, hA⟩ := h4 (by change _ * (n : ℝ) ^ 2 ≤ _; linarith)
  change _ ≤ 13 * (2 * η) * (n : ℝ) ^ 2 at hA
  set good := {q ∈ oShadow H | Labelled H t Λ q}
  have hgood : (1 / 2 - 3 * η) * (n : ℝ) ^ 2 ≤ #good := by
    have : (#good : ℝ) + #{q ∈ oShadow H | ¬ Labelled H t Λ q} = #(oShadow H) := by
      exact_mod_cast card_filter_add_card_filter_not (Labelled H t Λ)
    linarith
  set gc := good ∩ cross A
  have hgc : (1 / 2 - 29 * η) * (n : ℝ) ^ 2 ≤ #gc := by
    have h5 : #good ≤ #gc + #(arcs G \ cross A) := by
      rw [← card_inter_add_card_sdiff good (cross A)]
      exact Nat.add_le_add_left (card_le_card (sdiff_subset_sdiff
        ((filter_subset _ _).trans oShadow_triangles_subset) subset_rfl)) _
    have h5' : (#good : ℝ) ≤ #gc + #(arcs G \ cross A) := by exact_mod_cast h5
    nlinarith
  have hgood_symm : ∀ x y, (x, y) ∈ good → (y, x) ∈ good := by
    intro x y h
    obtain ⟨h, h5, h6, h7⟩ := mem_filter.1 h
    simp only at h5 h6 h7
    refine mem_filter.2 ⟨oShadow_symm h, h5.symm, ?_, ?_⟩
    · simp only [← h5]; exact h6
    · simp only [← h5]; intro w hw; rw [Finset.insert_comm]; exact h7 w hw
  have hgc_symm : ∀ x y, (x, y) ∈ gc → (y, x) ∈ gc := by
    intro x y h
    obtain ⟨h, h'⟩ := mem_inter.1 h
    refine mem_inter.2 ⟨hgood_symm _ _ h, ?_⟩
    rw [mem_cross] at h' ⊢; tauto
  have hne : gc.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < #gc := lt_of_lt_of_le (by nlinarith) hgc
    exact_mod_cast this
  obtain ⟨⟨x, y⟩, hxy, hbig⟩ := exists_degree_sum gc hgc_symm hne ((1 - 58 * η) * n) (by
    change _ * (n : ℝ) ≤ _; nlinarith)
  simp only at hbig
  obtain ⟨hxy1, hxy2⟩ := mem_inter.1 hxy
  have hxyL := (mem_filter.1 hxy1).2
  have hN : ∀ z ∈ nbrs gc x ∪ nbrs gc y, Λ z = Λ x := by
    intro z hz
    rcases mem_union.1 hz with h | h
    · exact (mem_filter.1 (mem_inter.1 (mem_nbrs.1 h)).1).2.1.symm
    · exact ((mem_filter.1 (mem_inter.1 (mem_nbrs.1 h)).1).2.1.symm).trans hxyL.1.symm
  have hdis : Disjoint (nbrs gc x) (nbrs gc y) := by
    rw [disjoint_left]
    intro z h h'
    have e1 := mem_cross.1 (mem_inter.1 (mem_nbrs.1 h)).2
    have e2 := mem_cross.1 (mem_inter.1 (mem_nbrs.1 h')).2
    have e3 := mem_cross.1 hxy2
    tauto
  set N := nbrs gc x ∪ nbrs gc y with hNdef
  have hNc : (#Nᶜ : ℝ) ≤ 58 * η * n := by
    have h8 : (#Nᶜ : ℝ) + #N = n := by exact_mod_cast card_compl_add_card N
    have h9 : (#N : ℝ) = #(nbrs gc x) + #(nbrs gc y) := by
      exact_mod_cast card_union_of_disjoint hdis
    linarith
  have hW : #(Λ x) = t := hxyL.2.1
  refine ⟨Λ x, A, hW, by nlinarith, ?_⟩
  have hsub : gc ⊆ (full H (Λ x) ∩ cross A) ∪ Nᶜ ×ˢ univ := by
    rintro ⟨a, b⟩ h
    obtain ⟨h, h'⟩ := mem_inter.1 h
    by_cases ha : a ∈ N
    · refine mem_union_left _ (mem_inter.2 ⟨mem_full.2 fun w hw => ?_, h'⟩)
      rw [← hN a ha] at hw
      exact (mem_filter.1 h).2.2.2 w hw
    · exact mem_union_right _ (by simp [ha])
  have h6 := (card_le_card hsub).trans (card_union_le _ _)
  rw [card_product, card_univ] at h6
  have h7 : (#gc : ℝ) ≤ #(full H (Λ x) ∩ cross A) + #Nᶜ * n := by exact_mod_cast h6
  nlinarith

end stab

end EdgeCriticalTreeTriples
