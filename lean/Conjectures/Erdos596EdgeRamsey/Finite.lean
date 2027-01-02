import Conjectures.Erdos596EdgeRamsey.LastEdges
import Conjectures.NearestNeighbourProducts.Treewidth
import Mathlib.Combinatorics.Compactness
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Order.Prod.Lex.Basic

/-!
# Finitely many colors: forbidden graphs of treewidth at most two

One direction of the finite criterion quoted in Section 1 of
`results/erdos-596-edge-ramsey/ordered-lifts.md`. If `F` has treewidth at most two, then there is a
number of colors, the number of vertices of `F` plus one, with which the edges of every `F`-free
graph can be colored without a monochromatic triangle (`treewidth_two_not_premise`).

Treewidth is the one of `Conjectures.NearestNeighbourProducts.Treewidth`. It is a natural number, so
the empty graph has treewidth `0` there. This makes no difference for the comparison with `3`.
-/

namespace Erdos596EdgeRamsey

open SimpleGraph NearestNeighbourProducts

universe u v

/-- A finite graph of treewidth at most `k` is contained in a graph, given by the symmetric relation
`A`, which can be built by adding one vertex at a time such that the earlier neighbors of each
vertex form a clique of size at most `k`. -/
lemma exists_build_order {W : Type v} [Finite W] {F : SimpleGraph W} {k : ℕ}
    (hF : HasWidthAtMost F k) :
    ∃ (A : W → W → Prop) (ord : W → ℕ), Function.Injective ord ∧ (∀ x y, F.Adj x y → A x y) ∧
      (∀ x y, A x y → A y x) ∧ ∀ w, ∃ K : Finset W, K.card ≤ k ∧
        (∀ x, A x w → ord x < ord w → x ∈ K) ∧ (∀ x ∈ K, ord x < ord w) ∧
        ∀ x ∈ K, ∀ y ∈ K, x ≠ y → A x y := by
  classical
  obtain ⟨ι, _, D, hD⟩ := hF
  obtain ⟨r⟩ := D.isTree.connected.nonempty
  choose t ht1 ht2 using fun w => exists_highest D.isTree r (D.connected w)
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin W
  obtain ⟨ord, h1, h2, -⟩ := exists_rank (fun w => toLex (D.tree.dist r (t w), e w)) fun x y h =>
    e.injective (Prod.ext_iff.1 (toLex.injective h)).2
  refine ⟨fun x y => x ≠ y ∧ ∃ i, x ∈ D.bag i ∧ y ∈ D.bag i, ord, h1, fun x y h => ⟨h.ne, D.edge x y h⟩,
    fun x y ⟨h, i, h', h''⟩ => ⟨h.symm, i, h'', h'⟩, fun w => ?_⟩
  refine ⟨((D.bag (t w)).erase w).filter fun x => ord x < ord w, ?_, fun x ⟨hne, i, hxi, hwi⟩ hlt => ?_,
    fun x hx => (Finset.mem_filter.1 hx).2, fun x hx y hy hxy => ⟨hxy, t w, ?_, ?_⟩⟩
  · refine (Finset.card_filter_le _ _).trans ?_
    have h3 := Finset.card_erase_of_mem (ht1 w)
    have h4 := hD (t w)
    omega
  · refine Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hne, ?_⟩, hlt⟩
    have h3 : D.tree.dist r (t x) ≤ D.tree.dist r (t w) := by
      rcases (Prod.Lex.lt_iff.1 ((h2 x w).1 hlt)) with h | h
      · exact h.le
      · exact h.1.le
    have hx := ht2 x i hxi
    have hw := ht2 w i hwi
    rcases above_chain D.isTree hx hw with h | h
    · refine mem_of_between D.isTree (D.connected x) (ht1 x) hxi (x := t w) ?_
      unfold Above at *
      omega
    · have h4 : D.tree.dist (t w) (t x) = 0 := by
        unfold Above at h
        omega
      rw [(D.isTree.connected.dist_eq_zero_iff).1 h4]
      exact ht1 x
  · exact Finset.mem_of_mem_erase (Finset.mem_filter.1 hx).1
  · exact Finset.mem_of_mem_erase (Finset.mem_filter.1 hy).1

/-- A graph with an edge, in which the two ends of every edge have a common neighbor outside any
given set of at most `|W|` vertices, contains every graph of treewidth at most two on `W`. -/
lemma contains_of_many_triangles {U : Type u} {G : SimpleGraph U} {W : Type v} [Finite W]
    {F : SimpleGraph W} (hF : HasWidthAtMost F 2) {a b : U} (hab : G.Adj a b)
    (hG : ∀ x y, G.Adj x y → ∀ S : Finset U, S.card ≤ Nat.card W →
      ∃ z, z ∉ S ∧ G.Adj x z ∧ G.Adj y z) : F ⊑ G := by
  classical
  have := Fintype.ofFinite W
  obtain ⟨A, ord, hord, hFA, hAs, hA⟩ := exists_build_order hF
  have key : ∀ N : ℕ, ∃ f : W → U, (∀ x y, ord x < N → ord y < N → f x = f y → x = y) ∧
      (∀ x, ord x < N → ∃ z, G.Adj (f x) z) ∧
      ∀ x y, ord x < N → ord y < N → A x y → x ≠ y → G.Adj (f x) (f y) := by
    intro N
    induction N with
    | zero => exact ⟨fun _ => a, by simp, by simp, by simp⟩
    | succ N ih =>
      obtain ⟨f, h1, h2, h3⟩ := ih
      by_cases hN : ∃ w, ord w = N
      swap
      · have h4 : ∀ x, ord x < N + 1 → ord x < N := fun x h =>
          lt_of_le_of_ne (Nat.lt_succ_iff.1 h) fun h' => hN ⟨x, h'⟩
        exact ⟨f, fun x y hx hy => h1 x y (h4 x hx) (h4 y hy), fun x hx => h2 x (h4 x hx),
          fun x y hx hy => h3 x y (h4 x hx) (h4 y hy)⟩
      obtain ⟨w, hw⟩ := hN
      obtain ⟨K, hK1, hK2, hK3, hK4⟩ := hA w
      -- an unused vertex adjacent to the images of the earlier neighbors
      have hz : ∃ z, z ∉ Finset.univ.image f ∧ (∃ y, G.Adj z y) ∧ ∀ x ∈ K, G.Adj (f x) z := by
        have hS : (Finset.univ.image f).card ≤ Nat.card W := by
          rw [Nat.card_eq_fintype_card]
          exact Finset.card_image_le
        rcases Finset.eq_empty_or_nonempty K with hK | ⟨x, hx⟩
        · obtain ⟨z, hz1, hz2, -⟩ := hG a b hab _ hS
          exact ⟨z, hz1, ⟨a, hz2.symm⟩, by simp [hK]⟩
        · have hxN : ord x < N := hw ▸ hK3 x hx
          by_cases hy : ∃ y ∈ K, y ≠ x
          · obtain ⟨y, hyK, hyx⟩ := hy
            have h4 := h3 x y hxN (hw ▸ hK3 y hyK) (hK4 x hx y hyK hyx.symm) hyx.symm
            obtain ⟨z, hz1, hz2, hz3⟩ := hG _ _ h4 _ hS
            refine ⟨z, hz1, ⟨_, hz2.symm⟩, fun v hv => ?_⟩
            have h5 : v = x ∨ v = y := by
              by_contra! h
              have h6 : ({v, x, y} : Finset W) ⊆ K := by
                intro u hu
                simp only [Finset.mem_insert, Finset.mem_singleton] at hu
                rcases hu with rfl | rfl | rfl
                · exact hv
                · exact hx
                · exact hyK
              have h7 := Finset.card_le_card h6
              rw [Finset.card_eq_three.2 ⟨v, x, y, h.1, h.2, hyx.symm, rfl⟩] at h7
              omega
            rcases h5 with rfl | rfl
            · exact hz2
            · exact hz3
          · push Not at hy
            obtain ⟨y, hxy⟩ := h2 x hxN
            obtain ⟨z, hz1, hz2, -⟩ := hG _ _ hxy _ hS
            exact ⟨z, hz1, ⟨_, hz2.symm⟩, fun v hv => by rw [hy v hv]; exact hz2⟩
      obtain ⟨z, hz1, hz2, hz3⟩ := hz
      have hzf : ∀ x, f x ≠ z := fun x h => hz1 (Finset.mem_image.2 ⟨x, Finset.mem_univ _, h⟩)
      have hlt : ∀ x, ord x < N + 1 → x ≠ w → ord x < N := fun x h hne =>
        lt_of_le_of_ne (Nat.lt_succ_iff.1 h) fun h' => hne (hord (h'.trans hw.symm))
      refine ⟨Function.update f w z, fun x y hx hy => ?_, fun x hx => ?_, fun x y hx hy hxy hne => ?_⟩
      · by_cases hxw : x = w <;> by_cases hyw : y = w
        · exact fun _ => hxw.trans hyw.symm
        · rw [hxw, Function.update_self, Function.update_of_ne hyw]
          exact fun h => absurd h.symm (hzf y)
        · rw [hyw, Function.update_self, Function.update_of_ne hxw]
          exact fun h => absurd h (hzf x)
        · rw [Function.update_of_ne hxw, Function.update_of_ne hyw]
          exact h1 x y (hlt x hx hxw) (hlt y hy hyw)
      · by_cases hxw : x = w
        · rw [hxw, Function.update_self]
          exact hz2
        · rw [Function.update_of_ne hxw]
          exact h2 x (hlt x hx hxw)
      · by_cases hxw : x = w <;> by_cases hyw : y = w
        · exact absurd (hxw.trans hyw.symm) hne
        · rw [hxw, Function.update_self, Function.update_of_ne hyw]
          exact (hz3 y (hK2 y (hxw ▸ hAs _ _ hxy) (hw ▸ hlt y hy hyw))).symm
        · rw [hyw, Function.update_self, Function.update_of_ne hxw]
          exact hz3 x (hK2 x (hyw ▸ hxy) (hw ▸ hlt x hx hxw))
        · rw [Function.update_of_ne hxw, Function.update_of_ne hyw]
          exact h3 x y (hlt x hx hxw) (hlt y hy hyw) hxy hne
  obtain ⟨f, h1, -, h3⟩ := key ((Finset.univ.sup ord) + 1)
  have h4 : ∀ x, ord x < Finset.univ.sup ord + 1 := fun x =>
    Nat.lt_succ_of_le (Finset.le_sup (Finset.mem_univ x))
  exact ⟨⟨⟨f, fun {x y} h => h3 x y (h4 x) (h4 y) (hFA x y h) h.ne⟩, fun x y h =>
    h1 x y (h4 x) (h4 y) h⟩⟩

/-- The edge coloring `c` of `G` has no monochromatic triangle. -/
def TriangleAvoiding {U C : Type*} (G : SimpleGraph U) (c : Sym2 U → C) : Prop :=
  ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z → ¬ (c s(x, y) = c s(x, z) ∧ c s(x, y) = c s(y, z))

/-- Finite graphs without `F`. -/
lemma exists_coloring_of_finite {U : Type u} {W : Type v} [Finite W] {F : SimpleGraph W}
    (hF : HasWidthAtMost F 2) : ∀ (N : ℕ) (G : SimpleGraph U), G.edgeSet.Finite →
      G.edgeSet.ncard = N → F.Free G →
      ∃ c : Sym2 U → Fin (Nat.card W + 1), TriangleAvoiding G c := by
  classical
  intro N
  induction N with
  | zero =>
    intro G hfin h0 _
    refine ⟨fun _ => 0, fun x y z hxy => ?_⟩
    have h1 := (Set.ncard_eq_zero hfin).1 h0
    have h2 : s(x, y) ∈ G.edgeSet := hxy
    rw [h1] at h2
    exact absurd h2 (Set.notMem_empty _)
  | succ N ih =>
    intro G hfin hN hfree
    -- an edge in few triangles
    obtain ⟨a, b, hab, S, hS, hSz⟩ : ∃ a b, G.Adj a b ∧ ∃ S : Finset U, S.card ≤ Nat.card W ∧
        ∀ z, G.Adj a z → G.Adj b z → z ∈ S := by
      by_contra! hcon
      have h1 : G.edgeSet.Nonempty := by
        rw [← Set.ncard_pos hfin, hN]
        exact Nat.succ_pos _
      obtain ⟨e, he⟩ := h1
      induction e using Sym2.ind with
      | _ a b =>
        refine hfree (contains_of_many_triangles hF (G := G) he fun x y hxy S hS => ?_)
        obtain ⟨z, h2, h3, h4⟩ := hcon x y hxy S hS
        exact ⟨z, h4, h2, h3⟩
    have hle : G.deleteEdges {s(a, b)} ≤ G := deleteEdges_le _
    have hE : (G.deleteEdges {s(a, b)}).edgeSet = G.edgeSet \ {s(a, b)} := edgeSet_deleteEdges _
    obtain ⟨c, hc⟩ := ih (G.deleteEdges {s(a, b)}) (hfin.subset (edgeSet_mono hle)) (by
      rw [hE, Set.ncard_sdiff_singleton_of_mem (show s(a, b) ∈ G.edgeSet from hab), hN]
      rfl) (fun h => hfree (h.mono_right hle))
    obtain ⟨γ, hγ⟩ : ∃ γ, γ ∉ S.image fun z => c s(a, z) := by
      by_contra! h
      have h1 : (Finset.univ : Finset (Fin (Nat.card W + 1))) ⊆ S.image fun z => c s(a, z) :=
        fun γ _ => h γ
      have h2 := (Finset.card_le_card h1).trans Finset.card_image_le
      rw [Finset.card_univ, Fintype.card_fin] at h2
      omega
    let c' := Function.update c s(a, b) γ
    have hc1 : ∀ e, e ≠ s(a, b) → c' e = c e := fun e he => Function.update_of_ne he _ _
    have hc2 : c' s(a, b) = γ := Function.update_self _ _ _
    -- triangles that contain the restored edge
    have h1 : ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z → s(x, y) = s(a, b) →
        ¬ (c' s(x, y) = c' s(x, z) ∧ c' s(x, y) = c' s(y, z)) := by
      intro x y z hxy hxz hyz he ⟨h2, h3⟩
      have h4 : s(x, z) ≠ s(a, b) := by
        rw [← he]
        intro h
        rcases Sym2.eq_iff.1 h with h | h
        · exact hyz.ne h.2.symm
        · exact hxy.ne h.1
      have h5 : s(y, z) ≠ s(a, b) := by
        rw [← he]
        intro h
        rcases Sym2.eq_iff.1 h with h | h
        · exact hxy.ne h.1.symm
        · exact hxz.ne h.2.symm
      rw [he, hc2, hc1 _ h4] at h2
      rw [he, hc2, hc1 _ h5] at h3
      rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hγ (Finset.mem_image.2 ⟨z, hSz z hxz hyz, h2.symm⟩)
      · exact hγ (Finset.mem_image.2 ⟨z, hSz z hyz hxz, h3.symm⟩)
    refine ⟨c', fun x y z hxy hxz hyz ⟨h2, h3⟩ => ?_⟩
    by_cases e1 : s(x, y) = s(a, b)
    · exact h1 x y z hxy hxz hyz e1 ⟨h2, h3⟩
    by_cases e2 : s(x, z) = s(a, b)
    · refine h1 x z y hxz hxy hyz.symm e2 ⟨h2.symm, ?_⟩
      rw [Sym2.eq_swap (a := z), ← h2, h3]
    by_cases e3 : s(y, z) = s(a, b)
    · refine h1 y z x hyz hxy.symm hxz.symm e3 ⟨?_, ?_⟩
      · rw [Sym2.eq_swap (a := y) (b := x), h3]
      · rw [Sym2.eq_swap (a := z) (b := x), ← h2, h3]
    rw [hc1 _ e1, hc1 _ e2] at h2
    rw [hc1 _ e1, hc1 _ e3] at h3
    exact hc x y z (deleteEdges_adj.2 ⟨hxy, e1⟩) (deleteEdges_adj.2 ⟨hxz, e2⟩)
      (deleteEdges_adj.2 ⟨hyz, e3⟩) ⟨h2, h3⟩

/-- **Treewidth at most two.** If the finite graph `F` has treewidth at most two, then the edges of
every `F`-free graph have a coloring with `|V(F)| + 1` colors without monochromatic triangles. -/
theorem exists_coloring_of_treewidth_two {W : Type v} [Finite W] {F : SimpleGraph W}
    (hF : treewidth F ≤ 2) {U : Type u} {G : SimpleGraph U} (hG : F.Free G) :
    ∃ c : Sym2 U → Fin (Nat.card W + 1), TriangleAvoiding G c := by
  classical
  have h1 : ∀ s : Finset (Sym2 U), ∃ c : Sym2 U → Fin (Nat.card W + 1),
      TriangleAvoiding (G ⊓ fromEdgeSet (s : Set (Sym2 U))) c := fun s => by
    refine exists_coloring_of_finite (treewidth_le_iff.1 hF) _ _ (s.finite_toSet.subset ?_) rfl
      fun h => hG (h.mono_right inf_le_left)
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have h2 : (G ⊓ fromEdgeSet (s : Set (Sym2 U))).Adj x y := he
      exact ((fromEdgeSet_adj _).1 h2.2).1
  choose c hc using h1
  obtain ⟨χ, hχ⟩ := Finset.rado_selection (β := fun _ : Sym2 U => Fin (Nat.card W + 1)) c
  refine ⟨χ, fun x y z hxy hxz hyz ⟨h2, h3⟩ => ?_⟩
  obtain ⟨t, hst, ht⟩ := hχ {s(x, y), s(x, z), s(y, z)}
  have m1 : s(x, y) ∈ ({s(x, y), s(x, z), s(y, z)} : Finset (Sym2 U)) := by simp
  have m2 : s(x, z) ∈ ({s(x, y), s(x, z), s(y, z)} : Finset (Sym2 U)) := by simp
  have m3 : s(y, z) ∈ ({s(x, y), s(x, z), s(y, z)} : Finset (Sym2 U)) := by simp
  rw [ht _ m1, ht _ m2] at h2
  rw [ht _ m1, ht _ m3] at h3
  exact hc t x y z ⟨hxy, (fromEdgeSet_adj _).2 ⟨hst m1, hxy.ne⟩⟩
    ⟨hxz, (fromEdgeSet_adj _).2 ⟨hst m2, hxz.ne⟩⟩ ⟨hyz, (fromEdgeSet_adj _).2 ⟨hst m3, hyz.ne⟩⟩
    ⟨h2, h3⟩

/-- A coloring without monochromatic triangles refutes the arrow. -/
lemma not_arrows_of_avoiding {U C : Type*} {G : SimpleGraph U} {c : Sym2 U → C}
    (hc : TriangleAvoiding G c) : ¬ Arrows G (⊤ : SimpleGraph (Fin 3)) C := by
  intro h
  obtain ⟨f, d, hf⟩ := h.exists_pair (fun x y => c s(x, y)) fun x y => by rw [Sym2.eq_swap]
  have h01 : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
  have h02 : (⊤ : SimpleGraph (Fin 3)).Adj 0 2 := by decide
  have h12 : (⊤ : SimpleGraph (Fin 3)).Adj 1 2 := by decide
  exact hc _ _ _ (f.toHom.map_adj h01) (f.toHom.map_adj h02) (f.toHom.map_adj h12)
    ⟨(hf _ _ h01).trans (hf _ _ h02).symm, (hf _ _ h01).trans (hf _ _ h12).symm⟩

/-- If the finite premise holds for `F` and the triangle, then `F` has treewidth at least three. -/
theorem treewidth_two_not_premise {W : Type v} [Finite W] {F : SimpleGraph W}
    (h : FinitePremise.{u} F (⊤ : SimpleGraph (Fin 3))) : 3 ≤ treewidth F := by
  by_contra hlt
  obtain ⟨V, G, hG, harr⟩ := h (Nat.card W + 1) (by omega)
  obtain ⟨c, hc⟩ := exists_coloring_of_treewidth_two (by omega) hG
  exact not_arrows_of_avoiding hc harr

end Erdos596EdgeRamsey
