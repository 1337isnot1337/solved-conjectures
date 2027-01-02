import Conjectures.Erdos596EdgeRamsey.Finite
import Mathlib.Combinatorics.SimpleGraph.Subgraph

/-!
# Finitely many colors: forbidden graphs of treewidth at least three

The other direction of the finite criterion quoted in Section 1 of
`results/erdos-596-edge-ramsey/ordered-lifts.md`. It uses the girth Ramsey theorem of Reiher and
Rödl. That theorem is not proved here. It is stated as the proposition `GirthRamseyTheorem`, in the
form of Definition 1.1 and Theorem 1.2 of Reiher, Rödl and Schacht, *Unavoidable subgraphs in Ramsey
graphs* (arXiv:2502.09830), and it is an explicit hypothesis of `premise_of_treewidth_three` and
`finite_criterion`.
-/

namespace Erdos596EdgeRamsey

open SimpleGraph NearestNeighbourProducts

universe u v

/-- A forest of copies: the members can be listed without repetition such that each member after the
first one meets the union of the earlier members in the empty set, in a single vertex, or in the two
ends of a common edge. -/
def IsForestOfCopies {V : Type*} {G : SimpleGraph V} (𝓕 : Set G.Subgraph) : Prop :=
  ∃ (n : ℕ) (A : Fin n → G.Subgraph), Function.Injective A ∧ Set.range A = 𝓕 ∧
    ∀ j : Fin n, 0 < (j : ℕ) → (A j).verts ∩ (⋃ i < j, (A i).verts) = ∅ ∨
      (∃ x, (A j).verts ∩ (⋃ i < j, (A i).verts) = {x}) ∨
      ∃ x y, (A j).verts ∩ (⋃ i < j, (A i).verts) = {x, y} ∧ (A j).Adj x y ∧ ∃ i < j, (A i).Adj x y

/-- **The girth Ramsey theorem** of Reiher and Rödl, as a statement. For every finite graph `F`,
every number `r ≥ 2` of colors and every `s` there are a finite graph `G` and a system `𝓖` of induced
copies of `F` in `G` such that every coloring of the edges of `G` with `r` colors has a monochromatic
member of `𝓖`, and such that every subsystem `𝓕` with at least two and at most `s` members becomes a
forest of copies after adding at most `|𝓕| - 2` members of `𝓖`. -/
def GirthRamseyTheorem : Prop :=
  ∀ (W : Type) [Finite W] (F : SimpleGraph W) (r s : ℕ), 2 ≤ r →
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V) (𝓖 : Set G.Subgraph),
      (∀ A ∈ 𝓖, A.IsInduced ∧ Nonempty (A.coe ≃g F)) ∧
      (∀ c : G.edgeSet → Fin r, ∃ A ∈ 𝓖, ∃ d, ∀ e : G.edgeSet, e.1 ∈ A.edgeSet → c e = d) ∧
      ∀ 𝓕 : Finset G.Subgraph, (𝓕 : Set G.Subgraph) ⊆ 𝓖 → 2 ≤ 𝓕.card → 𝓕.card ≤ s →
        ∃ 𝓧 : Finset G.Subgraph, (𝓧 : Set G.Subgraph) ⊆ 𝓖 ∧ 𝓧.card ≤ 𝓕.card - 2 ∧
          IsForestOfCopies ((𝓕 : Set G.Subgraph) ∪ 𝓧)

/-- A finite graph without edges has treewidth at most `k` for each `k`. -/
lemma hasWidthAtMost_bot (W : Type v) [Finite W] (k : ℕ) :
    HasWidthAtMost (⊥ : SimpleGraph W) k := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin W
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine hasWidthAtMost_of_card _ ?_
    rw [Nat.card_congr e]
    simp
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨T, -, hT⟩ := (connected_top : (⊤ : SimpleGraph (Fin n)).Connected).exists_isTree_le
    refine ⟨Fin n, inferInstance, ⟨T, hT, fun i => {e.symm i}, fun w => ?_, fun _ _ h => h.elim⟩,
      fun i => by simp⟩
    have h1 : {i | w ∈ ({e.symm i} : Finset W)} = {e w} := by
      ext i
      simp [Equiv.eq_symm_apply, eq_comm]
    rw [h1]
    have : Nonempty ({e w} : Set (Fin n)) := ⟨⟨e w, rfl⟩⟩
    exact ⟨Preconnected.of_subsingleton⟩

/-- Isolated vertices do not matter for the treewidth. -/
lemma hasWidthAtMost_of_support {W : Type v} [Finite W] {F : SimpleGraph W} {k : ℕ} (s : Set W)
    (hs : ∀ x y, F.Adj x y → x ∈ s) (h : HasWidthAtMost (F.induce s) k) : HasWidthAtMost F k := by
  classical
  refine HasWidthAtMost.glue (G₁ := F.induce s) (G₂ := (⊥ : SimpleGraph (sᶜ : Set W)))
    (Function.Embedding.subtype _) (Function.Embedding.subtype _) (fun v => ?_) (fun x y hxy => ?_)
    (fun a b _ ha => ?_) (fun a b _ ha => ?_) h (hasWidthAtMost_bot _ k)
  · by_cases hv : v ∈ s
    · exact Or.inl ⟨⟨v, hv⟩, rfl⟩
    · exact Or.inr ⟨⟨v, hv⟩, rfl⟩
  · exact Or.inl ((SimpleGraph.map_adj _ _ _ _).2
      ⟨⟨x, hs x y hxy⟩, ⟨y, hs y x hxy.symm⟩, hxy, rfl, rfl⟩)
  · obtain ⟨b, hb⟩ := ha
    have h1 : b.1 = a.1 := hb
    exact absurd a.2 (h1 ▸ b.2)
  · obtain ⟨b, hb⟩ := ha
    have h1 : b.1 = a.1 := hb
    exact absurd b.2 (h1 ▸ a.2)

/-- The union of a forest of copies of the triangle has treewidth at most two. -/
lemma forest_width {V : Type v} [Finite V] {G : SimpleGraph V} {𝓕 : Set G.Subgraph}
    (h𝓕 : IsForestOfCopies 𝓕) (hcard : ∀ A ∈ 𝓕, Nat.card A.verts ≤ 3) (U : SimpleGraph V)
    (hU : ∀ x y, U.Adj x y → ∃ A ∈ 𝓕, A.Adj x y) : HasWidthAtMost U 2 := by
  classical
  obtain ⟨n, A, -, hA, hj⟩ := h𝓕
  let S : ℕ → Set V := fun N => {x | ∃ i : Fin n, (i : ℕ) < N ∧ x ∈ (A i).verts}
  let H : ℕ → SimpleGraph V := fun N =>
    { Adj := fun x y => ∃ i : Fin n, (i : ℕ) < N ∧ (A i).Adj x y
      symm := ⟨fun _ _ ⟨i, hi, h⟩ => ⟨i, hi, h.symm⟩⟩
      loopless := ⟨fun _ ⟨_, _, h⟩ => h.ne rfl⟩ }
  have key : ∀ N, N ≤ n → HasWidthAtMost ((H N).induce (S N)) 2 := by
    intro N
    induction N with
    | zero =>
      intro _
      refine hasWidthAtMost_of_card _ ?_
      have : IsEmpty (S 0) := ⟨fun x => by obtain ⟨i, hi, -⟩ := x.2; exact Nat.not_lt_zero _ hi⟩
      simp
    | succ N ih =>
      intro hN
      let j : Fin n := ⟨N, hN⟩
      have hlt : ∀ i : Fin n, i < j ↔ (i : ℕ) < N := fun i => Iff.rfl
      have hS : S N = ⋃ i < j, (A i).verts := by
        ext x
        simp only [S, Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, hlt]
      have hmem : ∀ x, x ∈ S (N + 1) ↔ x ∈ S N ∨ x ∈ (A j).verts := by
        intro x
        constructor
        · rintro ⟨i, hi, hx⟩
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | h
          · exact Or.inl ⟨i, h, hx⟩
          · have h1 : i = j := Fin.ext h
            exact Or.inr (h1 ▸ hx)
        · rintro (⟨i, hi, hx⟩ | hx)
          · exact ⟨i, by omega, hx⟩
          · exact ⟨j, Nat.lt_succ_self N, hx⟩
      -- two common vertices form a common edge
      have hcom : ∀ x y, x ≠ y → x ∈ S N → x ∈ (A j).verts → y ∈ S N → y ∈ (A j).verts →
          (A j).Adj x y ∧ (H N).Adj x y := by
        intro x y hne hx hx' hy hy'
        have hx2 : x ∈ (A j).verts ∩ ⋃ i < j, (A i).verts := ⟨hx', hS ▸ hx⟩
        have hy2 : y ∈ (A j).verts ∩ ⋃ i < j, (A i).verts := ⟨hy', hS ▸ hy⟩
        have h0 : 0 < (j : ℕ) := by
          obtain ⟨i, hi, -⟩ := hx
          exact (Nat.zero_le _).trans_lt hi
        rcases hj j h0 with h | ⟨z, h⟩ | ⟨z, w, h, h1, i, hi, h2⟩
        · rw [h] at hx2
          exact absurd hx2 (Set.notMem_empty x)
        · rw [h] at hx2 hy2
          exact absurd (hx2.trans hy2.symm) hne
        · rw [h] at hx2 hy2
          rcases hx2 with rfl | hx2 <;> rcases hy2 with rfl | hy2
          · exact absurd rfl hne
          · obtain rfl := hy2
            exact ⟨h1, i, hi, h2⟩
          · obtain rfl := hx2
            exact ⟨h1.symm, i, hi, h2.symm⟩
          · exact absurd (hx2.trans hy2.symm) hne
      let f₁ : S N ↪ S (N + 1) := ⟨fun x => ⟨x.1, (hmem _).2 (Or.inl x.2)⟩, fun x y h =>
        Subtype.ext (congrArg (fun z : S (N + 1) => z.1) h)⟩
      let f₂ : (A j).verts ↪ S (N + 1) := ⟨fun x => ⟨x.1, (hmem _).2 (Or.inr x.2)⟩, fun x y h =>
        Subtype.ext (congrArg (fun z : S (N + 1) => z.1) h)⟩
      have r1 : ∀ x : S (N + 1), x ∈ Set.range f₁ → x.1 ∈ S N := by
        rintro _ ⟨x, rfl⟩
        exact x.2
      have r2 : ∀ x : S (N + 1), x ∈ Set.range f₂ → x.1 ∈ (A j).verts := by
        rintro _ ⟨x, rfl⟩
        exact x.2
      refine HasWidthAtMost.glue (G₁ := (H N).induce (S N)) (G₂ := (A j).coe) f₁ f₂ (fun x => ?_)
        (fun x y hxy => ?_) (fun a b hab ha hb => ?_) (fun a b hab ha hb => ?_) (ih (by omega))
        (hasWidthAtMost_of_card _ (hcard _ (hA ▸ ⟨j, rfl⟩)))
      · rcases (hmem _).1 x.2 with h | h
        · exact Or.inl ⟨⟨x.1, h⟩, rfl⟩
        · exact Or.inr ⟨⟨x.1, h⟩, rfl⟩
      · obtain ⟨i, hi, h⟩ : ∃ i : Fin n, (i : ℕ) < N + 1 ∧ (A i).Adj x.1 y.1 := hxy
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h1 | h1
        · exact Or.inl ((SimpleGraph.map_adj _ _ _ _).2 ⟨⟨x.1, i, h1, h.fst_mem⟩,
            ⟨y.1, i, h1, h.snd_mem⟩, ⟨i, h1, h⟩, rfl, rfl⟩)
        · have h2 : i = j := Fin.ext h1
          subst h2
          exact Or.inr ((SimpleGraph.map_adj _ _ _ _).2
            ⟨⟨x.1, h.fst_mem⟩, ⟨y.1, h.snd_mem⟩, h, rfl, rfl⟩)
      · exact (hcom a.1 b.1 (fun h => hab (Subtype.ext h)) a.2 (r2 _ ha) b.2 (r2 _ hb)).2
      · exact (hcom a.1 b.1 (fun h => hab (Subtype.ext h)) (r1 _ ha) a.2 (r1 _ hb) b.2).1
  have hUH : ∀ x y, U.Adj x y → ∃ i : Fin n, (i : ℕ) < n ∧ (A i).Adj x y := by
    intro x y h
    obtain ⟨B, hB, h1⟩ := hU x y h
    rw [← hA] at hB
    obtain ⟨i, rfl⟩ := hB
    exact ⟨i, i.2, h1⟩
  refine hasWidthAtMost_of_support (S n) (fun x y h => ?_)
    ((key n le_rfl).of_embedding id Function.injective_id fun x y h => hUH x.1 y.1 h)
  obtain ⟨i, hi, h1⟩ := hUH x y h
  exact ⟨i, hi, h1.fst_mem⟩

/-- A system with at most one member is a forest. -/
lemma isForest_of_card_le_one {V : Type*} {G : SimpleGraph V} {𝓕 : Finset G.Subgraph}
    (h : 𝓕.card ≤ 1) : IsForestOfCopies (𝓕 : Set G.Subgraph) := by
  refine ⟨𝓕.card, fun i => (𝓕.equivFin.symm i).1, fun i j hij =>
    𝓕.equivFin.symm.injective (Subtype.ext hij), ?_, fun j hj => absurd j.2 (by omega)⟩
  ext A
  constructor
  · rintro ⟨i, rfl⟩
    exact (𝓕.equivFin.symm i).2
  · exact fun hA => ⟨𝓕.equivFin ⟨A, hA⟩, by simp⟩

/-- **Treewidth at least three.** Assume the girth Ramsey theorem. If the finite graph `F` has
treewidth at least three, then for every `n ≥ 1` there is an `F`-free graph that arrows the triangle
for `n` colors. -/
theorem premise_of_treewidth_three (girth : GirthRamseyTheorem) {W : Type v} [Finite W]
    {F : SimpleGraph W} (hF : 3 ≤ treewidth F) :
    FinitePremise.{u} F (⊤ : SimpleGraph (Fin 3)) := by
  classical
  intro n hn
  obtain ⟨V, _, G, 𝓖, h1, h2, h3⟩ := girth (Fin 3) ⊤ (max n 2) F.edgeSet.ncard (le_max_right _ _)
  have hcard : ∀ A ∈ 𝓖, Nat.card A.verts ≤ 3 := fun A hA => by
    obtain ⟨-, ⟨e⟩⟩ := h1 A hA
    rw [Nat.card_congr e.toEquiv]
    simp
  let H : SimpleGraph V :=
    { Adj := fun x y => ∃ A ∈ 𝓖, A.Adj x y
      symm := ⟨fun _ _ ⟨A, hA, h⟩ => ⟨A, hA, h.symm⟩⟩
      loopless := ⟨fun _ ⟨_, _, h⟩ => h.ne rfl⟩ }
  -- the union of the triangles still arrows
  have harr : Arrows H (⊤ : SimpleGraph (Fin 3)) (Fin n) := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine Arrows.of_embedding ?_ (Fin.castLEEmb (le_max_left n 2))
    intro c
    obtain ⟨A, hA, d, hd⟩ := h2 fun e => if h : e.1 ∈ H.edgeSet then c ⟨e.1, h⟩ else ⟨0, by omega⟩
    obtain ⟨-, ⟨e⟩⟩ := h1 A hA
    have hadj : ∀ i j : Fin 3, i ≠ j → A.Adj (e.symm i).1 (e.symm j).1 := fun i j hij =>
      e.symm.map_adj_iff.2 hij
    let f : Copy (⊤ : SimpleGraph (Fin 3)) H := ⟨⟨fun i => (e.symm i).1, fun {i j} h =>
      ⟨A, hA, hadj i j h⟩⟩, fun i j h => e.symm.injective (Subtype.ext h)⟩
    refine ⟨f, d, ?_⟩
    rintro ⟨e', he'⟩
    induction e' using Sym2.ind with
    | _ i j =>
      have h4 := hd ⟨s((e.symm i).1, (e.symm j).1), (hadj i j he').adj_sub⟩ (hadj i j he')
      have h5 : s((e.symm i).1, (e.symm j).1) ∈ H.edgeSet := ⟨A, hA, hadj i j he'⟩
      rw [dite_eq_left h5] at h4
      exact h4
  -- a copy of `F` would lie in a forest of triangles
  have hfree : F.Free H := by
    rintro ⟨f⟩
    have hT : ∀ e : F.edgeSet, ∃ A ∈ 𝓖, ∀ x y, e.1 = s(x, y) → A.Adj (f x) (f y) := by
      rintro ⟨e, he⟩
      induction e using Sym2.ind with
      | _ x y =>
        obtain ⟨A, hA, h⟩ : H.Adj (f x) (f y) := f.toHom.map_adj he
        refine ⟨A, hA, fun x' y' h' => ?_⟩
        rcases Sym2.eq_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h
        · exact h.symm
    choose T hT1 hT2 using hT
    have := Fintype.ofFinite F.edgeSet
    let 𝓕 : Finset G.Subgraph := Finset.univ.image T
    have h𝓕 : (𝓕 : Set G.Subgraph) ⊆ 𝓖 := by
      intro A hA
      obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hA)
      exact hT1 e
    have h𝓕c : 𝓕.card ≤ F.edgeSet.ncard := by
      refine Finset.card_image_le.trans ?_
      rw [Finset.card_univ, ← Nat.card_eq_fintype_card]
      rfl
    obtain ⟨𝓧, h4, h5⟩ : ∃ 𝓧 : Set G.Subgraph, 𝓧 ⊆ 𝓖 ∧ IsForestOfCopies ((𝓕 : Set G.Subgraph) ∪ 𝓧) := by
      by_cases h : 2 ≤ 𝓕.card
      · obtain ⟨𝓧, h4, -, h5⟩ := h3 𝓕 h𝓕 h h𝓕c
        exact ⟨𝓧, h4, h5⟩
      · exact ⟨∅, Set.empty_subset _, by
          rw [Set.union_empty]; exact isForest_of_card_le_one (by omega)⟩
    have h6 : HasWidthAtMost (F.map f.toEmbedding) 2 := by
      refine forest_width h5 (fun A hA => hcard A (hA.elim (fun h => h𝓕 h) fun h => h4 h)) _ ?_
      intro x y hxy
      obtain ⟨a, b, hab, rfl, rfl⟩ := (SimpleGraph.map_adj _ _ _ _).1 hxy
      exact ⟨T ⟨s(a, b), hab⟩, Or.inl (Finset.mem_coe.2 (Finset.mem_image_of_mem _
        (Finset.mem_univ _))), hT2 ⟨s(a, b), hab⟩ a b rfl⟩
    have h7 : treewidth F ≤ 2 := treewidth_le_iff.2 (h6.of_embedding f f.injective fun x y h =>
      (SimpleGraph.map_adj _ _ _ _).2 ⟨x, y, h, rfl, rfl⟩)
    omega
  -- move the host to the given universe
  let e : ULift.{u} V ≃ V := Equiv.ulift
  let H' : SimpleGraph (ULift.{u} V) := H.comap e
  have hiso : H' ≃g H := ⟨e, Iff.rfl⟩
  refine ⟨ULift.{u} V, H', fun h => hfree (h.trans ⟨hiso.toCopy⟩), fun c => ?_⟩
  obtain ⟨f, d, hf⟩ := harr fun e => c (hiso.symm.toCopy.mapEdgeSet e)
  exact ⟨hiso.symm.toCopy.comp f, d, fun e => by
    rw [← hf e]
    congr 1
    obtain ⟨e, he⟩ := e
    induction e using Sym2.ind with
    | _ x y => rfl⟩

/-- **The finite criterion.** Assume the girth Ramsey theorem. For a finite graph `F` the finite
premise for `F` and the triangle holds exactly when `F` has treewidth at least three. -/
theorem finite_criterion (girth : GirthRamseyTheorem) {W : Type v} [Finite W] (F : SimpleGraph W) :
    FinitePremise.{u} F (⊤ : SimpleGraph (Fin 3)) ↔ 3 ≤ treewidth F :=
  ⟨treewidth_two_not_premise, premise_of_treewidth_three girth⟩

end Erdos596EdgeRamsey
