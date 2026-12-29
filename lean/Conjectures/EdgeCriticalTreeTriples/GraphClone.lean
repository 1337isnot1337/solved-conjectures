import Conjectures.EdgeCriticalTreeTriples.GraphStability
import Conjectures.EdgeCriticalTreeTriples.Clone

/-!
# The largest number of triangles, and cloning in graphs
-/

namespace EdgeCriticalTreeTriples

open Finset

open scoped Classical in
/-- `ex(n, K₃, F^△)`: the largest number of triangles in a graph on `n` vertices without a copy
of `F^△`. -/
noncomputable def exTriangles {α : Type*} (n : ℕ) (F : SimpleGraph α) : ℕ :=
  (univ.filter fun G : SimpleGraph (Fin n) => (triangleExpansion F).Free G).sup
    fun G => #(G.cliqueFinset 3)

section
variable {α : Type*} {T : SimpleGraph α} {V : Type*} [Fintype V] [DecidableEq V]

lemma card_le_exTriangles (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : (triangleExpansion T).Free G) :
    #(G.cliqueFinset 3) ≤ exTriangles (Fintype.card V) T := by
  classical
  let e := Fintype.equivFin V
  obtain ⟨G', hG'⟩ : ∃ G' : SimpleGraph (Fin (Fintype.card V)), G' = G.comap e.symm := ⟨_, rfl⟩
  have hfree : (triangleExpansion T).Free G' := fun h =>
    hG ((hG' ▸ h).trans ⟨(SimpleGraph.Iso.comap e.symm G).toCopy⟩)
  refine le_trans ?_ (Finset.le_sup (f := fun G : SimpleGraph (Fin (Fintype.card V)) =>
    #(G.cliqueFinset 3)) (mem_filter.2 ⟨mem_univ G', hfree⟩))
  refine card_le_card_of_injOn (fun h => h.map e.toEmbedding) (fun h hh => ?_)
    (Finset.map_injective _).injOn
  obtain ⟨x, y, z, -, -, -, rfl⟩ := card_eq_three.1 (isTripleSystem_triangles h hh)
  have hh := mem_triangles.1 hh
  simp only [map_insert, map_singleton]
  exact SimpleGraph.mem_cliqueFinset_iff.2 (SimpleGraph.is3Clique_triple_iff.2
    (by simpa [hG'] using hh))

open scoped Classical in
lemma exists_card_eq_exTriangles {n : ℕ} (hT : T ≠ ⊥) :
    ∃ G : SimpleGraph (Fin n), (triangleExpansion T).Free G ∧
      #(G.cliqueFinset 3) = exTriangles n T := by
  have : (univ.filter fun G : SimpleGraph (Fin n) => (triangleExpansion T).Free G).Nonempty := by
    refine ⟨⊥, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
    rintro ⟨φ⟩
    obtain ⟨a, b, hab⟩ : ∃ a b, T.Adj a b := by
      by_contra! h
      exact hT (by ext a b; simp [h a b])
    exact φ.toHom.map_adj (v := .inl a) (w := .inl b) hab
  obtain ⟨G, hG, h⟩ := Finset.exists_mem_eq_sup _ this fun G => #(G.cliqueFinset 3)
  exact ⟨G, (mem_filter.1 hG).2, h.symm⟩

end

section
variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The graph on `C` and two classes of new vertices.  A new vertex is adjacent to the common
neighbours of the corresponding class `Q`, and to all vertices of the other class. -/
def cloneGraph (G : SimpleGraph V) (C Q₁ Q₂ : Finset V) (k₁ k₂ : ℕ) :
    SimpleGraph (C ⊕ (Fin k₁ ⊕ Fin k₂)) where
  Adj x y := match x, y with
    | .inl a, .inl b => G.Adj a b
    | .inl a, .inr (.inl _) => ∀ q ∈ Q₁, G.Adj a q
    | .inl a, .inr (.inr _) => ∀ q ∈ Q₂, G.Adj a q
    | .inr (.inl _), .inl a => ∀ q ∈ Q₁, G.Adj a q
    | .inr (.inr _), .inl a => ∀ q ∈ Q₂, G.Adj a q
    | .inr (.inl _), .inr (.inl _) => False
    | .inr (.inl _), .inr (.inr _) => True
    | .inr (.inr _), .inr (.inl _) => True
    | .inr (.inr _), .inr (.inr _) => False
  symm := ⟨by rintro (a | a | a) (b | b | b) h <;> first | exact h.symm | exact h⟩
  loopless := ⟨by rintro (a | a | a) h; exacts [G.irrefl h, h, h]⟩

omit [Fintype V] [DecidableEq V] in
/-- An injection of the used vertices into a class. -/
lemma exists_choice {k : ℕ} (U : Finset (Fin k)) (Q : Finset V) (hU : #U ≤ #Q) (hQ : Q.Nonempty) :
    ∃ j : Fin k → V, (∀ i, j i ∈ Q) ∧ Set.InjOn j U := by
  classical
  obtain ⟨q₀, hq₀⟩ := hQ
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le (α := U) (β := Q) (by simpa using hU)
  refine ⟨fun i => if h : i ∈ U then (j ⟨i, h⟩ : V) else q₀, fun i => ?_, fun a ha b hb hab => ?_⟩
  · by_cases h : i ∈ U
    · simp only [h, dite_true]; exact (j ⟨i, h⟩).2
    · simpa only [h, dite_false] using hq₀
  · have ha : a ∈ U := ha
    have hb : b ∈ U := hb
    simp only [ha, hb, dite_true] at hab
    have := j.injective (Subtype.ext hab)
    exact congrArg Subtype.val this

variable {α : Type*} [Fintype α] {T : SimpleGraph α} [DecidableRel T.Adj]

omit [Fintype V] in
/-- Cloning keeps the graph free of `T^△`. -/
theorem cloneGraph_free {G : SimpleGraph V} (hfree : (triangleExpansion T).Free G)
    {C Q₁ Q₂ : Finset V} (h1 : Disjoint Q₁ C) (h2 : Disjoint Q₂ C) (h12 : Disjoint Q₁ Q₂)
    (hc : ∀ x ∈ Q₁, ∀ y ∈ Q₂, G.Adj x y) (hQ₁ : Fintype.card α + #T.edgeFinset ≤ #Q₁)
    (hQ₂ : Fintype.card α + #T.edgeFinset ≤ #Q₂) (hne₁ : Q₁.Nonempty) (hne₂ : Q₂.Nonempty)
    (k₁ k₂ : ℕ) : (triangleExpansion T).Free (cloneGraph G C Q₁ Q₂ k₁ k₂) := by
  classical
  rintro ⟨φ⟩
  have hused : ∀ {k : ℕ} (g : Fin k → C ⊕ (Fin k₁ ⊕ Fin k₂)), Function.Injective g →
      #({i | ∃ v, φ v = g i} : Finset (Fin k)) ≤ Fintype.card α + #T.edgeFinset := by
    intro k g hg
    have h1 : ({i | ∃ v, φ v = g i} : Finset (Fin k)).image g ⊆ univ.image φ := by
      intro v hv
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hv
      obtain ⟨w, hw⟩ := (mem_filter.1 hi).2
      exact mem_image.2 ⟨w, mem_univ _, hw⟩
    have h2 := (card_le_card h1).trans card_image_le
    rw [card_image_of_injective _ hg, card_univ, Fintype.card_sum] at h2
    rwa [show Fintype.card T.edgeSet = #T.edgeFinset from (T.edgeFinset_card).symm] at h2
  obtain ⟨j₁, hj₁, hi₁⟩ := exists_choice _ Q₁ ((hused (fun i => .inr (.inl i))
    (Sum.inr_injective.comp Sum.inl_injective)).trans hQ₁) hne₁
  obtain ⟨j₂, hj₂, hi₂⟩ := exists_choice _ Q₂ ((hused (fun i => .inr (.inr i))
    (Sum.inr_injective.comp Sum.inr_injective)).trans hQ₂) hne₂
  let ι : C ⊕ (Fin k₁ ⊕ Fin k₂) → V := Sum.elim (↑) (Sum.elim j₁ j₂)
  have hhom : ∀ x y, (cloneGraph G C Q₁ Q₂ k₁ k₂).Adj x y → G.Adj (ι x) (ι y) := by
    rintro (a | a | a) (b | b | b) h
    · exact h
    · exact h _ (hj₁ b)
    · exact h _ (hj₂ b)
    · exact (h _ (hj₁ a)).symm
    · exact h.elim
    · exact hc _ (hj₁ a) _ (hj₂ b)
    · exact (h _ (hj₂ a)).symm
    · exact (hc _ (hj₁ b) _ (hj₂ a)).symm
    · exact h.elim
  refine hfree ⟨⟨⟨ι ∘ φ, fun h => hhom _ _ (φ.toHom.map_adj h)⟩, fun a b hab => ?_⟩⟩
  apply φ.injective
  have hab : ι (φ a) = ι (φ b) := hab
  have m1 : ∀ c i, φ c = .inr (.inl i) → i ∈ ({i | ∃ v, φ v = .inr (.inl i)} : Finset (Fin k₁)) :=
    fun c i h => mem_filter.2 ⟨mem_univ _, c, h⟩
  have m2 : ∀ c i, φ c = .inr (.inr i) → i ∈ ({i | ∃ v, φ v = .inr (.inr i)} : Finset (Fin k₂)) :=
    fun c i h => mem_filter.2 ⟨mem_univ _, c, h⟩
  rcases ha : φ a with c | i | i <;> rcases hb : φ b with c' | i' | i' <;> rw [ha, hb] at hab <;>
    simp only [ι, Sum.elim_inl, Sum.elim_inr] at hab
  · exact congrArg _ (Subtype.ext hab)
  · exact absurd (hab ▸ c.2) (disjoint_left.1 h1 (hj₁ i'))
  · exact absurd (hab ▸ c.2) (disjoint_left.1 h2 (hj₂ i'))
  · exact absurd (hab ▸ c'.2) (disjoint_left.1 h1 (hj₁ i))
  · rw [hi₁ (m1 a i ha) (m1 b i' hb) hab]
  · exact absurd (hab ▸ hj₂ i') (disjoint_left.1 h12 (hj₁ i))
  · exact absurd (hab ▸ c'.2) (disjoint_left.1 h2 (hj₂ i))
  · exact absurd (hab ▸ hj₂ i) (disjoint_left.1 h12 (hj₁ i'))
  · rw [hi₂ (m2 a i ha) (m2 b i' hb) hab]

/-- The number of triangles after cloning. -/
theorem graph_clone_bound {G : SimpleGraph V} [DecidableRel G.Adj]
    (hfree : (triangleExpansion T).Free G)
    {W C Q₁ Q₂ : Finset V} (hWC : W ⊆ C) (h1 : Disjoint Q₁ C) (h2 : Disjoint Q₂ C)
    (h12 : Disjoint Q₁ Q₂) (hc : ∀ x ∈ Q₁, ∀ y ∈ Q₂, G.Adj x y)
    (hQ₁ : Fintype.card α + #T.edgeFinset ≤ #Q₁) (hQ₂ : Fintype.card α + #T.edgeFinset ≤ #Q₂)
    (hne₁ : Q₁.Nonempty) (hne₂ : Q₂.Nonempty)
    (hW₁ : ∀ w ∈ W, ∀ y ∈ Q₁, G.Adj w y) (hW₂ : ∀ w ∈ W, ∀ y ∈ Q₂, G.Adj w y)
    {F₁ F₂ : Finset (Finset V)} (hF₁ : ∀ e ∈ F₁, e ⊆ C ∧ #e = 2) (hF₂ : ∀ e ∈ F₂, e ⊆ C ∧ #e = 2)
    (hH₁ : ∀ e ∈ F₁, ∀ y ∈ Q₁, insert y e ∈ G.cliqueFinset 3)
    (hH₂ : ∀ e ∈ F₂, ∀ y ∈ Q₂, insert y e ∈ G.cliqueFinset 3) (k₁ k₂ : ℕ) :
    #{h ∈ G.cliqueFinset 3 | h ⊆ C} + #F₁ * k₁ + #F₂ * k₂ + #W * (k₁ * k₂) ≤
      exTriangles (#C + (k₁ + k₂)) T := by
  classical
  have hle := card_le_exTriangles _ (cloneGraph_free hfree h1 h2 h12 hc hQ₁ hQ₂ hne₁ hne₂ k₁ k₂)
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin] at hle
  refine le_trans ?_ hle
  set G' := cloneGraph G C Q₁ Q₂ k₁ k₂
  let μ : Finset V → Finset (C ⊕ (Fin k₁ ⊕ Fin k₂)) := fun e =>
    (e.subtype (· ∈ C)).map Function.Embedding.inl
  have hμ : ∀ e e' : Finset V, e ⊆ C → e' ⊆ C → μ e = μ e' → e = e' := by
    intro e e' he he' h
    rw [← subtype_map_of_mem he, Finset.map_injective _ h, subtype_map_of_mem he']
  have hμr : ∀ e x, Sum.inr x ∉ μ e := by simp [μ]
  have hμ2 : ∀ a b (ha : a ∈ C) (hb : b ∈ C), μ {a, b} = {.inl ⟨a, ha⟩, .inl ⟨b, hb⟩} := by
    intro a b ha hb
    ext x
    rcases x with ⟨x, hx⟩ | x
    · simp [μ]
    · simp [μ]
  have hμ3 : ∀ a b c (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C),
      μ {a, b, c} = {.inl ⟨a, ha⟩, .inl ⟨b, hb⟩, .inl ⟨c, hc⟩} := by
    intro a b c ha hb hc
    ext x
    rcases x with ⟨x, hx⟩ | x
    · simp [μ]
    · simp [μ]
  -- the class of a new vertex
  have hclass : ∀ (F : Finset (Finset V)) (Q : Finset V) (k : ℕ)
      (g : Fin k → Fin k₁ ⊕ Fin k₂), Function.Injective g → Q.Nonempty →
      (∀ e ∈ F, e ⊆ C ∧ #e = 2) → (∀ e ∈ F, ∀ y ∈ Q, insert y e ∈ G.cliqueFinset 3) →
      (∀ (a : C) i, (∀ q ∈ Q, G.Adj a q) → G'.Adj (.inr (g i)) (.inl a)) →
      #F * k ≤ #{h ∈ G'.cliqueFinset 3 | (∃ i, .inr (g i) ∈ h) ∧ ∀ x, .inr x ∈ h → ∃ i, x = g i} := by
    intro F Q k g hg hQ hF hH hadj
    have hcard : #F * k = #(F ×ˢ (univ : Finset (Fin k))) := by simp
    rw [hcard]
    refine card_le_card_of_injOn (fun q => insert (.inr (g q.2)) (μ q.1)) ?_ ?_
    · rintro ⟨e, i⟩ hq
      have he : e ∈ F := (mem_product.1 hq).1
      obtain ⟨heC, he2⟩ := hF e he
      obtain ⟨a, b, hab, rfl⟩ := card_eq_two.1 he2
      simp only [insert_subset_iff, singleton_subset_iff] at heC
      have hadjs : ∀ q ∈ Q, G.Adj a q ∧ G.Adj b q ∧ G.Adj a b := fun q hq => by
        have := mem_triangles.1 (hH _ he q hq)
        exact ⟨this.1.symm, this.2.1.symm, this.2.2⟩
      obtain ⟨q₀, hq₀⟩ := hQ
      refine mem_filter.2 ⟨?_, ⟨i, mem_insert_self _ _⟩, fun x hx => ?_⟩
      · change insert (Sum.inr (g i)) (μ {a, b}) ∈ _
        rw [hμ2 a b heC.1 heC.2]
        exact mem_triangles.2 ⟨hadj ⟨a, heC.1⟩ i fun q hq => (hadjs q hq).1,
          hadj ⟨b, heC.2⟩ i fun q hq => (hadjs q hq).2.1, (hadjs q₀ hq₀).2.2⟩
      · rcases mem_insert.1 hx with h | h
        · exact ⟨i, Sum.inr_injective h⟩
        · exact absurd h (hμr _ _)
    · rintro ⟨e, i⟩ hq ⟨e', i'⟩ hq' h
      have he := (hF e (mem_product.1 hq).1).1
      have he' := (hF e' (mem_product.1 hq').1).1
      have h : insert (Sum.inr (g i)) (μ e) = insert (Sum.inr (g i')) (μ e') := h
      have h1 : i = i' := by
        have : Sum.inr (g i) ∈ insert (Sum.inr (g i')) (μ e') := by rw [← h]; simp
        rcases mem_insert.1 this with h | h
        · exact hg (Sum.inr_injective h)
        · exact absurd h (hμr _ _)
      subst h1
      have h2 : μ e = μ e' := by
        rw [← erase_insert (hμr e (g i)), h, erase_insert (hμr e' (g i))]
      rw [hμ e e' he he' h2]
  let S₀ := {h ∈ G'.cliqueFinset 3 | ∀ x, .inr x ∉ h}
  let S₁ := {h ∈ G'.cliqueFinset 3 | (∃ i, .inr (.inl i) ∈ h) ∧ ∀ x, .inr x ∈ h → ∃ i, x = .inl i}
  let S₂ := {h ∈ G'.cliqueFinset 3 | (∃ i, .inr (.inr i) ∈ h) ∧ ∀ x, .inr x ∈ h → ∃ i, x = .inr i}
  let S₃ := {h ∈ G'.cliqueFinset 3 | ∃ i j, .inr (.inl i) ∈ h ∧ .inr (.inr j) ∈ h}
  have c0 : #{h ∈ G.cliqueFinset 3 | h ⊆ C} ≤ #S₀ := by
    refine card_le_card_of_injOn μ (fun h hh => ?_) fun h hh h' hh' he =>
      hμ h h' (mem_filter.1 hh).2 (mem_filter.1 hh').2 he
    obtain ⟨hh, hC⟩ := mem_filter.1 hh
    refine mem_filter.2 ⟨?_, hμr h⟩
    obtain ⟨x, y, z, -, -, -, rfl⟩ := card_eq_three.1 (isTripleSystem_triangles h hh)
    simp only [insert_subset_iff, singleton_subset_iff] at hC
    rw [hμ3 x y z hC.1 hC.2.1 hC.2.2]
    have hh := mem_triangles.1 hh
    exact mem_triangles.2 hh
  have c1 : #F₁ * k₁ ≤ #S₁ := hclass F₁ Q₁ k₁ Sum.inl Sum.inl_injective hne₁ hF₁ hH₁ fun _ _ h => h
  have c2 : #F₂ * k₂ ≤ #S₂ := hclass F₂ Q₂ k₂ Sum.inr Sum.inr_injective hne₂ hF₂ hH₂ fun _ _ h => h
  have c3 : #W * (k₁ * k₂) ≤ #S₃ := by
    have h1 : #((W.subtype (· ∈ C)) ×ˢ (univ : Finset (Fin k₁ × Fin k₂))) = #W * (k₁ * k₂) := by
      rw [card_product, ← card_map (Function.Embedding.subtype (· ∈ C)), subtype_map_of_mem hWC,
        card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    rw [← h1]
    refine card_le_card_of_injOn (fun q => {.inl q.1, .inr (.inl q.2.1), .inr (.inr q.2.2)}) ?_ ?_
    · rintro ⟨w, i, j⟩ hq
      have hw : (w : V) ∈ W := by simpa using (mem_product.1 hq).1
      refine mem_filter.2 ⟨mem_triangles.2 ⟨fun q hq => hW₁ w hw q hq, fun q hq => hW₂ w hw q hq,
        trivial⟩, i, j, by simp, by simp⟩
    · rintro ⟨w, i, j⟩ - ⟨w', i', j'⟩ - h
      simp only [Finset.ext_iff, mem_insert, mem_singleton] at h
      have a1 := (h (.inl w)).1 (.inl rfl)
      have a2 := (h (.inr (.inl i))).1 (.inr (.inl rfl))
      have a3 := (h (.inr (.inr j))).1 (.inr (.inr rfl))
      simp only [reduceCtorEq, or_false, false_or, Sum.inl.injEq, Sum.inr.injEq] at a1 a2 a3
      rw [a1, a2, a3]
  have d1 : Disjoint S₀ S₁ := disjoint_left.2 fun h h1 h2 => by
    obtain ⟨-, ⟨i, hi⟩, -⟩ := mem_filter.1 h2
    exact (mem_filter.1 h1).2 _ hi
  have d2 : Disjoint (S₀ ∪ S₁) S₂ := disjoint_left.2 fun h h1 h2 => by
    obtain ⟨-, ⟨i, hi⟩, -⟩ := mem_filter.1 h2
    rcases mem_union.1 h1 with h1 | h1
    · exact (mem_filter.1 h1).2 _ hi
    · obtain ⟨j, hj⟩ := (mem_filter.1 h1).2.2 _ hi; simp at hj
  have d3 : Disjoint (S₀ ∪ S₁ ∪ S₂) S₃ := disjoint_left.2 fun h h1 h2 => by
    obtain ⟨-, i, j, hi, hj⟩ := mem_filter.1 h2
    rcases mem_union.1 h1 with h1 | h1
    · rcases mem_union.1 h1 with h1 | h1
      · exact (mem_filter.1 h1).2 _ hi
      · obtain ⟨l, hl⟩ := (mem_filter.1 h1).2.2 _ hj; simp at hl
    · obtain ⟨l, hl⟩ := (mem_filter.1 h1).2.2 _ hi; simp at hl
  have hsub : S₀ ∪ S₁ ∪ S₂ ∪ S₃ ⊆ G'.cliqueFinset 3 := by
    simp only [union_subset_iff]
    exact ⟨⟨⟨filter_subset _ _, filter_subset _ _⟩, filter_subset _ _⟩, filter_subset _ _⟩
  have := card_le_card hsub
  rw [card_union_of_disjoint d3, card_union_of_disjoint d2, card_union_of_disjoint d1] at this
  omega

end

/-- The complete tripartite graph with a part of size `t` gives `t k₁ k₂` triangles. -/
theorem graph_cover_lower {α : Type*} {T : SimpleGraph α} {t : ℕ}
    (hτ : T.vertexCoverNum = (t + 1 : ℕ)) (k₁ k₂ : ℕ) :
    t * (k₁ * k₂) ≤ exTriangles (t + (k₁ + k₂)) T := by
  classical
  let side : Fin t ⊕ (Fin k₁ ⊕ Fin k₂) → Fin 3 := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1)
    fun _ => 2)
  let G : SimpleGraph (Fin t ⊕ (Fin k₁ ⊕ Fin k₂)) := (⊤ : SimpleGraph (Fin 3)).comap side
  have hfree : (triangleExpansion T).Free G := by
    rw [← expansionFree_triangles_iff]
    refine free_of_cover (W := univ.map Function.Embedding.inl) isTripleSystem_triangles ?_ ?_
    · rw [hτ, card_map, card_univ, Fintype.card_fin]; exact_mod_cast Nat.lt_succ_self t
    · intro h hh
      obtain ⟨x, y, z, -, -, -, rfl⟩ := card_eq_three.1 (isTripleSystem_triangles h hh)
      have hh := mem_triangles.1 hh
      simp only [G, SimpleGraph.comap_adj, SimpleGraph.top_adj] at hh
      have h0 : side x = 0 ∨ side y = 0 ∨ side z = 0 := by omega
      have hl : ∀ v, side v = 0 → v ∈ univ.map (Function.Embedding.inl :
          Fin t ↪ Fin t ⊕ (Fin k₁ ⊕ Fin k₂)) := by
        rintro (v | v | v) h
        · simp
        · simp [side] at h
        · simp [side] at h
      rcases h0 with h | h | h
      exacts [⟨x, hl x h, by simp⟩, ⟨y, hl y h, by simp⟩, ⟨z, hl z h, by simp⟩]
  have hle := card_le_exTriangles G hfree
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin] at hle
  refine le_trans ?_ hle
  have h1 : t * (k₁ * k₂) = #(univ : Finset (Fin t × Fin k₁ × Fin k₂)) := by simp
  rw [h1]
  refine card_le_card_of_injOn (fun q => {.inl q.1, .inr (.inl q.2.1), .inr (.inr q.2.2)}) ?_ ?_
  · rintro ⟨w, i, j⟩ -
    exact mem_triangles.2 (by simp [G, side])
  · rintro ⟨w, i, j⟩ - ⟨w', i', j'⟩ - h
    simp only [Finset.ext_iff, mem_insert, mem_singleton] at h
    have a1 := (h (.inl w)).1 (.inl rfl)
    have a2 := (h (.inr (.inl i))).1 (.inr (.inl rfl))
    have a3 := (h (.inr (.inr j))).1 (.inr (.inr rfl))
    simp only [reduceCtorEq, or_false, false_or, Sum.inl.injEq, Sum.inr.injEq] at a1 a2 a3
    rw [a1, a2, a3]

end EdgeCriticalTreeTriples
