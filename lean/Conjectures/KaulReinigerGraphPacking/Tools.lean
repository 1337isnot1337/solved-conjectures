import Conjectures.KaulReinigerGraphPacking.Truncation
import Conjectures.GeneralPositionNordhausGaddum.TutteBerge
import Mathlib.Combinatorics.SimpleGraph.Acyclic

/-!
# Tools for the equality cases

Forests as `1`-degenerate graphs, placements by blocks of positions, greedy completion outside a
union of components, matchings (with the Tutte–Berge barrier taken from the shared package),
and edge-minimal obstructions.
-/

open Finset

namespace KaulReinigerGraphPacking

open SimpleGraph
open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

/-! ## Forests -/

lemma isDegenerate_one_of_isAcyclic {H : SimpleGraph α} (h : H.IsAcyclic) :
    IsDegenerate H 1 := by
  intro s ⟨x, hx⟩
  set K := H.induce (s : Set α) with hK
  set c := K.connectedComponentMk ⟨x, hx⟩ with hc
  have htree : c.toSimpleGraph.IsTree := (h.induce _).isTree_connectedComponent c
  have finish : ∀ y : c.supp, c.toSimpleGraph.degree y ≤ 1 →
      ∃ x ∈ s, (s.filter (H.Adj x)).card ≤ 1 := by
    intro y hy
    refine ⟨y.1.1, y.1.2, card_le_one.mpr fun a ha b hb => ?_⟩
    obtain ⟨has, haa⟩ := mem_filter.mp ha
    obtain ⟨hbs, hbb⟩ := mem_filter.mp hb
    have key : ∀ (z : α) (hz : z ∈ s), H.Adj y.1.1 z → ∃ w : c.supp, w.1.1 = z ∧
        w ∈ c.toSimpleGraph.neighborFinset y := by
      intro z hz hadj
      have hK' : K.Adj y.1 ⟨z, hz⟩ := hadj
      have hm : (⟨z, hz⟩ : (s : Set α)) ∈ c.supp := by
        have h1 : K.connectedComponentMk y.1 = c := y.2
        exact (ConnectedComponent.connectedComponentMk_eq_of_adj hK').symm.trans h1
      refine ⟨⟨_, hm⟩, rfl, ?_⟩
      rw [mem_neighborFinset]
      exact hK'
    obtain ⟨w, hw, hwn⟩ := key a has haa
    obtain ⟨w', hw', hwn'⟩ := key b hbs hbb
    rw [← card_neighborFinset_eq_degree] at hy
    rw [← hw, ← hw', card_le_one.mp hy w hwn w' hwn']
  rcases subsingleton_or_nontrivial c.supp with hs | hs
  · have hne : Nonempty c.supp := ⟨⟨⟨x, hx⟩, rfl⟩⟩
    obtain ⟨y⟩ := hne
    refine finish y ?_
    have : c.toSimpleGraph.neighborFinset y = ∅ := by
      ext w
      rw [mem_neighborFinset]
      simp only [notMem_empty, iff_false]
      exact fun h => h.ne (Subsingleton.elim _ _)
    rw [← card_neighborFinset_eq_degree, this]
    simp
  · obtain ⟨y, hy⟩ := htree.exists_vert_degree_one_of_nontrivial
    exact finish y hy.le

lemma isAcyclic_of_isDegenerate_one {H : SimpleGraph α} (h : IsDegenerate H 1) :
    H.IsAcyclic := by
  intro v p hp
  obtain ⟨x, hx, hc⟩ := h p.support.toFinset ⟨v, by simp⟩
  rw [List.mem_toFinset] at hx
  have h2 := (hp.ncard_neighborSet_toSubgraph_eq_two hx)
  have h3 : p.toSubgraph.neighborSet x ⊆ (p.support.toFinset.filter (H.Adj x) : Set α) := by
    intro y hy
    rw [coe_filter]
    refine ⟨?_, hy.adj_sub⟩
    rw [List.mem_toFinset, ← p.mem_verts_toSubgraph]
    exact p.toSubgraph.edge_vert hy.symm
  have h4 := Set.ncard_le_ncard h3
  rw [h2, Set.ncard_coe_finset] at h4
  omega

/-- A forest has no nonempty vertex set in which every vertex has two neighbours. -/
lemma IsDegenerate.no_core {H : SimpleGraph α} (h : IsDegenerate H 1) (W : Finset α)
    (hW : W.Nonempty)
    (h2 : ∀ x ∈ W, ∃ y ∈ W, ∃ z ∈ W, H.Adj x y ∧ H.Adj x z ∧ y ≠ z) : False := by
  obtain ⟨x, hx, hc⟩ := h W hW
  obtain ⟨y, hy, z, hz, hxy, hxz, hyz⟩ := h2 x hx
  exact hyz (card_le_one.mp hc y (mem_filter.mpr ⟨hy, hxy⟩) z (mem_filter.mpr ⟨hz, hxz⟩))

/-- No triangles in a forest. -/
lemma IsDegenerate.not_triangle {H : SimpleGraph α} (h : IsDegenerate H 1) {x y z : α}
    (h1 : H.Adj x y) (h2 : H.Adj y z) (h3 : H.Adj x z) : False := by
  refine h.no_core {x, y, z} ⟨x, by simp⟩ fun w hw => ?_
  simp only [mem_insert, mem_singleton] at hw
  rcases hw with rfl | rfl | rfl
  · exact ⟨y, by simp, z, by simp, h1, h3, h2.ne⟩
  · exact ⟨x, by simp, z, by simp, h1.symm, h2, h3.ne⟩
  · exact ⟨x, by simp, y, by simp, h3.symm, h2.symm, h1.ne⟩

/-- A forest on a nonempty vertex set `s` has at most `|s| - 1` edges inside `s`. -/
lemma IsDegenerate.forest_sum_le {H : SimpleGraph α} (h : IsDegenerate H 1) (s : Finset α)
    (hs : s.Nonempty) : ∑ x ∈ s, (s.filter (H.Adj x)).card + 2 ≤ 2 * s.card := by
  induction s using Finset.strongInduction with
  | _ s ih =>
    obtain ⟨u, hu, hc⟩ := h s hs
    have key : ∀ x, (s.filter (H.Adj x)).card
        = ((s.erase u).filter (H.Adj x)).card + if H.Adj x u then 1 else 0 := by
      intro x
      conv_lhs => rw [← insert_erase hu]
      rw [filter_insert]
      split
      · rw [card_insert_of_notMem (by simp)]
      · simp
    rw [← add_sum_erase s _ hu, sum_congr rfl (fun x (_ : x ∈ s.erase u) => key x),
      sum_add_distrib]
    have h2 : (∑ x ∈ s.erase u, if H.Adj x u then 1 else 0) ≤ (s.filter (H.Adj u)).card := by
      rw [sum_boole]
      refine card_le_card fun x hx => ?_
      rw [mem_filter] at hx ⊢
      exact ⟨mem_of_mem_erase hx.1, hx.2.symm⟩
    have h3 : (s.erase u).card + 1 = s.card := card_erase_add_one hu
    rcases (s.erase u).eq_empty_or_nonempty with he | he
    · have h4 : s.filter (H.Adj u) = ∅ := by
        rw [filter_eq_empty_iff]
        intro y hy hadj
        have : y ∈ s.erase u := mem_erase.mpr ⟨hadj.ne', hy⟩
        simp [he] at this
      rw [he] at h3 ⊢
      rw [h4]
      simp only [sum_empty, card_empty, zero_add] at h3 ⊢
      omega
    · have h1 := ih _ (erase_ssubset hu) he
      omega

/-- In a forest, two families of vertices of degree at least two with pairwise disjoint
neighbourhoods and the same union of neighbourhoods coincide. -/
lemma IsDegenerate.cover_unique {H : SimpleGraph α} (h : IsDegenerate H 1) {A B : Finset α}
    (hA : ∀ a ∈ A, 2 ≤ H.degree a) (hB : ∀ b ∈ B, 2 ≤ H.degree b)
    (dA : ∀ a ∈ A, ∀ a' ∈ A, ∀ w, H.Adj a w → H.Adj a' w → a = a')
    (dB : ∀ b ∈ B, ∀ b' ∈ B, ∀ w, H.Adj b w → H.Adj b' w → b = b')
    (hAB : ∀ w, (∃ a ∈ A, H.Adj a w) ↔ ∃ b ∈ B, H.Adj b w) : A = B := by
  by_contra hne
  set A' := A \ B with hA'
  set B' := B \ A with hB'
  have cross : ∀ a ∈ A', ∀ w, H.Adj a w → ∃ b ∈ B', H.Adj b w := by
    intro a ha w haw
    obtain ⟨haA, haB⟩ := mem_sdiff.mp ha
    obtain ⟨b, hb, hbw⟩ := (hAB w).mp ⟨a, haA, haw⟩
    refine ⟨b, mem_sdiff.mpr ⟨hb, fun hbA => ?_⟩, hbw⟩
    exact haB (dA a haA b hbA w haw hbw ▸ hb)
  have cross' : ∀ b ∈ B', ∀ w, H.Adj b w → ∃ a ∈ A', H.Adj a w := by
    intro b hb w hbw
    obtain ⟨hbB, hbA⟩ := mem_sdiff.mp hb
    obtain ⟨a, ha, haw⟩ := (hAB w).mpr ⟨b, hbB, hbw⟩
    refine ⟨a, mem_sdiff.mpr ⟨ha, fun haB => ?_⟩, haw⟩
    exact hbA (dB b hbB a haB w hbw haw ▸ ha)
  set N := A'.biUnion (fun a => H.neighborFinset a) with hN
  have hNA : ∀ w ∈ N, ∃ a ∈ A', H.Adj a w := by
    intro w hw
    obtain ⟨a, ha, haw⟩ := mem_biUnion.mp hw
    exact ⟨a, ha, (mem_neighborFinset _ _ _).mp haw⟩
  have hmem : ∀ a ∈ A', ∀ w, H.Adj a w → w ∈ N := fun a ha w haw =>
    mem_biUnion.mpr ⟨a, ha, (mem_neighborFinset _ _ _).mpr haw⟩
  have two : ∀ x, 2 ≤ H.degree x → ∃ y z, H.Adj x y ∧ H.Adj x z ∧ y ≠ z := by
    intro x hx
    rw [← card_neighborFinset_eq_degree] at hx
    obtain ⟨y, hy, z, hz, hyz⟩ := one_lt_card.mp hx
    exact ⟨y, z, (mem_neighborFinset _ _ _).mp hy, (mem_neighborFinset _ _ _).mp hz, hyz⟩
  refine h.no_core (A' ∪ B' ∪ N) ?_ fun x hx => ?_
  · by_contra he
    rw [not_nonempty_iff_eq_empty, union_eq_empty, union_eq_empty] at he
    exact hne (Subset.antisymm (sdiff_eq_empty_iff_subset.mp he.1.1)
      (sdiff_eq_empty_iff_subset.mp he.1.2))
  simp only [mem_union] at hx ⊢
  rcases hx with (hx | hx) | hx
  · obtain ⟨y, z, hy, hz, hyz⟩ := two x (hA x (mem_sdiff.mp hx).1)
    exact ⟨y, Or.inr (hmem x hx y hy), z, Or.inr (hmem x hx z hz), hy, hz, hyz⟩
  · obtain ⟨y, z, hy, hz, hyz⟩ := two x (hB x (mem_sdiff.mp hx).1)
    obtain ⟨a, ha, hay⟩ := cross' x hx y hy
    obtain ⟨a', ha', haz⟩ := cross' x hx z hz
    exact ⟨y, Or.inr (hmem a ha y hay), z, Or.inr (hmem a' ha' z haz), hy, hz, hyz⟩
  · obtain ⟨a, ha, hax⟩ := hNA x hx
    obtain ⟨b, hb, hbx⟩ := cross a ha x hax
    refine ⟨a, Or.inl (Or.inl ha), b, Or.inl (Or.inr hb), hax.symm, hbx.symm, fun e => ?_⟩
    exact (mem_sdiff.mp ha).2 (e ▸ (mem_sdiff.mp hb).1)

/-! ## Placements by blocks -/

/-- Placing classes of labels into equally large classes of positions packs, if no edge of `H`
joins two classes between whose positions `G` has an edge. -/
lemma packs_of_coloring {κ : Type*} [DecidableEq κ] {G : SimpleGraph β} {H : SimpleGraph α}
    (c : α → κ) (c' : β → κ)
    (hcard : ∀ k, (univ.filter (fun x => c x = k)).card = (univ.filter (fun p => c' p = k)).card)
    (h : ∀ x y, H.Adj x y → ∀ p q, c' p = c x → c' q = c y → ¬ G.Adj p q) : Packs G H := by
  have e : ∀ k, {x // c x = k} ≃ {p // c' p = k} := fun k =>
    Fintype.equivOfCardEq (by rw [Fintype.card_subtype, Fintype.card_subtype]; exact hcard k)
  refine ⟨Equiv.ofFiberEquiv e, fun x y hxy => h x y hxy _ _ ?_ ?_⟩
  · exact Equiv.ofFiberEquiv_map e x
  · exact Equiv.ofFiberEquiv_map e y

/-- Greedy insertion of labels of a `d`-degenerate graph at positions in `P`. -/
lemma greedy_degenerate {G : SimpleGraph β} {H : SimpleGraph α} {d b : ℕ}
    (hd : IsDegenerate H d) (hb : ∀ p, G.degree p ≤ b) (P : Finset β) (t : Finset α) (g : α → β)
    (hcount : t.card + d * b ≤ P.card) :
    ∃ g' : α → β, PartialPack G H t g' ∧ ∀ y ∈ t, g' y ∈ P := by
  obtain ⟨g', h1, _, h3⟩ := greedy G H P ∅ g (PartialPack.empty _ _ _) t
    (disjoint_empty_left _) (by
      intro r hr hne
      obtain ⟨x, hx, hc⟩ := hd r hne
      refine ⟨x, hx, fun g' _ _ _ => ?_⟩
      rw [empty_union]
      refine exists_free G H P _ g' x ?_
      have h2 : (r.erase x).card < t.card :=
        (card_lt_card (erase_ssubset hx)).trans_le (card_le_card hr)
      have h4 : ∑ y ∈ (r.erase x).filter (H.Adj x), G.degree (g' y) ≤ d * b := by
        refine (sum_le_card_nsmul _ _ b fun y _ => hb _).trans ?_
        rw [smul_eq_mul]
        exact Nat.mul_le_mul_right _
          ((card_le_card (filter_subset_filter _ (erase_subset _ _))).trans hc)
      omega)
  rw [empty_union] at h1
  exact ⟨g', h1, h3⟩

/-- Put an independent set of labels on a union `U` of components of `G`, and the other labels
outside `U`, where a partial packing of a set `M` containing all their edges is given. -/
lemma packs_of_rest {G : SimpleGraph β} {H : SimpleGraph α}
    (hcard : Fintype.card α = Fintype.card β)
    (I : Finset α) (U : Finset β) (hIU : I.card = U.card)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ H.Adj x y) (hU : ∀ p q, G.Adj p q → (p ∈ U ↔ q ∈ U))
    (M : Finset α) (hMI : Disjoint I M) (hM : ∀ x ∉ I, ∀ y ∉ I, H.Adj x y → x ∈ M)
    (g₂ : α → β) (h2 : PartialPack G H M g₂) (m2 : ∀ x ∈ M, g₂ x ∉ U) : Packs G H := by
  rcases isEmpty_or_nonempty β with hβ | hβ
  · have : IsEmpty α := Fintype.card_eq_zero_iff.mp (hcard.trans Fintype.card_eq_zero)
    obtain ⟨f⟩ := Fintype.card_eq.mp hcard
    exact ⟨f, fun x => isEmptyElim x⟩
  have g0 : α → β := fun _ => Classical.arbitrary β
  have hIc : Iᶜ.card = Uᶜ.card := by rw [card_compl, card_compl, hIU, hcard]
  -- the labels of `I`
  have hbot : IsDegenerate (⊥ : SimpleGraph α) 0 := fun s ⟨x, hx⟩ => ⟨x, hx, by simp⟩
  obtain ⟨g₁, h1, m1⟩ := greedy_degenerate (G := G) (b := G.maxDegree) hbot
    G.degree_le_maxDegree U I g0 (by omega)
  have p1 : PartialPack G H I g₁ := ⟨h1.1, fun x hx y hy h => absurd h (hI x hx y hy)⟩
  have hMsub : M ⊆ Iᶜ := fun x hx => mem_compl.mpr (Finset.disjoint_right.mp hMI hx)
  have m2' : ∀ x ∈ M, g₂ x ∈ Uᶜ := fun x hx => mem_compl.mpr (m2 x hx)
  obtain ⟨g₃, h3, k3, m3⟩ := greedy G H Uᶜ M g₂ h2 (Iᶜ \ M) disjoint_sdiff (by
    intro r hr hne
    obtain ⟨x, hx⟩ := hne
    refine ⟨x, hx, fun g' _ _ _ => ?_⟩
    refine exists_free G H Uᶜ _ g' x ?_
    have hx' := mem_sdiff.mp (hr hx)
    have h5 : (M ∪ r.erase x).filter (H.Adj x) = ∅ := by
      rw [filter_eq_empty_iff]
      intro y hy hadj
      have hyI : y ∉ I := by
        rcases mem_union.mp hy with h | h
        · exact mem_compl.mp (hMsub h)
        · exact mem_compl.mp (mem_sdiff.mp (hr (mem_of_mem_erase h))).1
      exact hx'.2 (hM x (mem_compl.mp hx'.1) y hyI hadj)
    have h6 : M ∪ r.erase x ⊆ Iᶜ.erase x := by
      intro y hy
      rcases mem_union.mp hy with h | h
      · exact mem_erase.mpr ⟨fun e => hx'.2 (e ▸ h), hMsub h⟩
      · exact mem_erase.mpr ⟨ne_of_mem_erase h, (mem_sdiff.mp (hr (mem_of_mem_erase h))).1⟩
    have h7 := card_le_card h6
    have h8 := card_erase_add_one hx'.1
    rw [h5, sum_empty]
    omega)
  rw [union_sdiff_of_subset hMsub] at h3
  refine packs_glue hcard I U hU g₁ g₃ p1 h3 m1 fun x hx => ?_
  have : x ∈ Iᶜ := mem_compl.mpr hx
  rw [← mem_compl]
  by_cases hxM : x ∈ M
  · rw [k3 x hxM]; exact m2' x hxM
  · exact m3 x (mem_sdiff.mpr ⟨this, hxM⟩)

/-- Put an independent set of labels on a union `U` of components of `G`, and complete the rest
greedily outside `U`. Only the labels with a neighbour outside `I` have to be counted. -/
lemma packs_outside {G : SimpleGraph β} {H : SimpleGraph α} {d b : ℕ}
    (hcard : Fintype.card α = Fintype.card β) (hd : IsDegenerate H d) (hb : ∀ p, G.degree p ≤ b)
    (I : Finset α) (U : Finset β) (hIU : I.card = U.card)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ H.Adj x y) (hU : ∀ p q, G.Adj p q → (p ∈ U ↔ q ∈ U))
    (M : Finset α) (hMI : Disjoint I M) (hM : ∀ x ∉ I, ∀ y ∉ I, H.Adj x y → x ∈ M)
    (hMc : M.card + d * b ≤ Uᶜ.card) : Packs G H := by
  rcases isEmpty_or_nonempty β with hβ | hβ
  · have : IsEmpty α := Fintype.card_eq_zero_iff.mp (hcard.trans Fintype.card_eq_zero)
    obtain ⟨f⟩ := Fintype.card_eq.mp hcard
    exact ⟨f, fun x => isEmptyElim x⟩
  have g0 : α → β := fun _ => Classical.arbitrary β
  obtain ⟨g₂, h2, m2⟩ := greedy_degenerate hd hb Uᶜ M g0 hMc
  exact packs_of_rest hcard I U hIU hI hU M hMI hM g₂ h2 fun x hx => mem_compl.mp (m2 x hx)

/-- Placing `I₁` and `I₂` on the two independent sides `X`, `Y` of a union of components. -/
lemma packs_two_sides {G : SimpleGraph β} {H : SimpleGraph α}
    (hcard : Fintype.card α = Fintype.card β) (I₁ I₂ : Finset α) (X Y : Finset β)
    (hI : Disjoint I₁ I₂) (hXY : Disjoint X Y) (h1 : I₁.card = X.card) (h2 : I₂.card = Y.card)
    (hX : ∀ p ∈ X, ∀ q ∈ X, ¬ G.Adj p q) (hY : ∀ p ∈ Y, ∀ q ∈ Y, ¬ G.Adj p q)
    (hU : ∀ p q, G.Adj p q → (p ∈ X ∪ Y ↔ q ∈ X ∪ Y))
    (h12 : ∀ x ∈ I₁, ∀ y ∈ I₂, ¬ H.Adj x y)
    (hrest : ∀ x y, H.Adj x y → x ∈ I₁ ∨ x ∈ I₂ ∨ y ∈ I₁ ∨ y ∈ I₂) : Packs G H := by
  set c : α → Fin 3 := fun x => if x ∈ I₁ then 0 else if x ∈ I₂ then 1 else 2 with hc
  set c' : β → Fin 3 := fun p => if p ∈ X then 0 else if p ∈ Y then 1 else 2 with hc'
  have k0 : ∀ x, c x = 0 ↔ x ∈ I₁ := fun x => by
    simp only [hc]; split_ifs with a b <;> simp [a]
  have k1 : ∀ x, c x = 1 ↔ x ∈ I₂ := fun x => by
    simp only [hc]; split_ifs with a b
    · exact iff_of_false (by decide) (Finset.disjoint_left.mp hI a)
    · exact iff_of_true rfl b
    · exact iff_of_false (by decide) b
  have l0 : ∀ p, c' p = 0 ↔ p ∈ X := fun p => by
    simp only [hc']; split_ifs with a b <;> simp [a]
  have l1 : ∀ p, c' p = 1 ↔ p ∈ Y := fun p => by
    simp only [hc']; split_ifs with a b
    · exact iff_of_false (by decide) (Finset.disjoint_left.mp hXY a)
    · exact iff_of_true rfl b
    · exact iff_of_false (by decide) b
  have f0 : univ.filter (fun x => c x = 0) = I₁ := by ext x; simp [k0]
  have f1 : univ.filter (fun x => c x = 1) = I₂ := by ext x; simp [k1]
  have g0 : univ.filter (fun p => c' p = 0) = X := by ext p; simp [l0]
  have g1 : univ.filter (fun p => c' p = 1) = Y := by ext p; simp [l1]
  refine packs_of_coloring c c' (fun i => ?_) fun x y hxy p q hp hq hG => ?_
  · have h01 : ∀ i : Fin 3, i ≠ 2 → (univ.filter (fun x => c x = i)).card
        = (univ.filter (fun p => c' p = i)).card := by
      intro i hi
      have : i = 0 ∨ i = 1 := by omega
      rcases this with rfl | rfl
      · rw [f0, g0, h1]
      · rw [f1, g1, h2]
    by_cases hi : i = 2
    swap
    · exact h01 i hi
    subst hi
    have s1 : ∑ i : Fin 3, (univ.filter (fun x => c x = i)).card = Fintype.card α := by
      rw [← card_univ]
      exact (card_eq_sum_card_fiberwise (fun x _ => mem_univ (c x))).symm
    have s2 : ∑ i : Fin 3, (univ.filter (fun p => c' p = i)).card = Fintype.card β := by
      rw [← card_univ]
      exact (card_eq_sum_card_fiberwise (fun x _ => mem_univ (c' x))).symm
    rw [Fin.sum_univ_three] at s1 s2
    have := h01 0 (by decide)
    have := h01 1 (by decide)
    omega
  have hUc := hU p q hG
  have key : ∀ r, r ∈ X ∪ Y ↔ c' r ≠ 2 := by
    intro r
    rw [mem_union, ← l0, ← l1]
    omega
  have key' : ∀ z, c z ≠ 2 ↔ z ∈ I₁ ∨ z ∈ I₂ := by
    intro z
    rw [← k0, ← k1]
    omega
  rw [key, key, hp, hq, key', key'] at hUc
  rcases hrest x y hxy with h | h | h | h
  all_goals
    have hx : x ∈ I₁ ∨ x ∈ I₂ := by tauto
    have hy : y ∈ I₁ ∨ y ∈ I₂ := by tauto
  all_goals
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact hX p ((l0 p).mp (hp.trans ((k0 x).mpr hx))) q
        ((l0 q).mp (hq.trans ((k0 y).mpr hy))) hG
    · exact h12 x hx y hy hxy
    · exact h12 y hy x hx hxy.symm
    · exact hY p ((l1 p).mp (hp.trans ((k1 x).mpr hx))) q
        ((l1 q).mp (hq.trans ((k1 y).mpr hy))) hG

/-- As `packs_outside`, when the edges left outside form a star with centre `c`. -/
lemma packs_outside_star {G : SimpleGraph β} {H : SimpleGraph α}
    (hcard : Fintype.card α = Fintype.card β) (I : Finset α) (U : Finset β)
    (hIU : I.card = U.card) (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ H.Adj x y)
    (hU : ∀ p q, G.Adj p q → (p ∈ U ↔ q ∈ U)) (c : α) (hc : c ∉ I)
    (hstar : ∀ x ∉ I, ∀ y ∉ I, H.Adj x y → x = c ∨ y = c) (p : β) (hp : p ∉ U)
    (hdeg : G.degree p + (Iᶜ.filter (H.Adj c)).card + 1 ≤ Uᶜ.card) : Packs G H := by
  set L := Iᶜ.filter (H.Adj c) with hL
  set N := (Uᶜ.erase p).filter (fun q => ¬ G.Adj p q) with hN
  have hNc : L.card ≤ N.card := by
    have h1 := card_filter_add_card_filter_not (s := Uᶜ.erase p) (fun q => ¬ G.Adj p q)
    have h2 : ((Uᶜ.erase p).filter (fun q => ¬ ¬ G.Adj p q)).card ≤ G.degree p := by
      refine card_le_card fun q hq => ?_
      rw [mem_neighborFinset]
      exact not_not.mp (mem_filter.mp hq).2
    have h3 := card_erase_add_one (mem_compl.mpr hp)
    rw [← hN] at h1
    omega
  obtain ⟨N', hN', hN'c⟩ := exists_subset_card_eq hNc
  have hcI : c ∈ Iᶜ := mem_compl.mpr hc
  have hcL : c ∉ L := fun h => (mem_filter.mp h).2.ne rfl
  have hpN : p ∉ N' := fun h => (mem_erase.mp (mem_filter.mp (hN' h)).1).1 rfl
  have hNU : ∀ q ∈ N', q ∉ U := fun q hq =>
    mem_compl.mp (mem_of_mem_erase (mem_filter.mp (hN' hq)).1)
  have hLI : ∀ x ∈ L, x ∉ I := fun x hx => mem_compl.mp (mem_filter.mp hx).1
  set k : α → Fin 4 := fun x => if x ∈ I then 0 else if x = c then 1 else if x ∈ L then 2 else 3
    with hk
  set k' : β → Fin 4 := fun q => if q ∈ U then 0 else if q = p then 1 else if q ∈ N' then 2 else 3
    with hk'
  have f0 : univ.filter (fun x => k x = 0) = I := by
    ext x; simp only [hk, mem_filter, mem_univ, true_and]; split_ifs <;> simp_all
  have f1 : univ.filter (fun x => k x = 1) = {c} := by
    ext x; simp only [hk, mem_filter, mem_univ, true_and, mem_singleton]
    refine ⟨fun h => ?_, fun h => by subst h; simp [hc]⟩
    split_ifs at h with a b
    all_goals first | exact b | exact absurd h (by decide)
  have f2 : univ.filter (fun x => k x = 2) = L := by
    ext x; simp only [hk, mem_filter, mem_univ, true_and]
    split_ifs with a b
    · exact iff_of_false (by decide) fun h => hLI x h a
    · exact iff_of_false (by decide) (b ▸ hcL)
    all_goals simp_all
  have g0 : univ.filter (fun q => k' q = 0) = U := by
    ext q; simp only [hk', mem_filter, mem_univ, true_and]; split_ifs <;> simp_all
  have g1 : univ.filter (fun q => k' q = 1) = {p} := by
    ext q; simp only [hk', mem_filter, mem_univ, true_and, mem_singleton]
    refine ⟨fun h => ?_, fun h => by subst h; simp [hp]⟩
    split_ifs at h with a b
    all_goals first | exact b | exact absurd h (by decide)
  have g2 : univ.filter (fun q => k' q = 2) = N' := by
    ext q; simp only [hk', mem_filter, mem_univ, true_and]
    split_ifs with a b
    · exact iff_of_false (by decide) fun h => hNU q h a
    · exact iff_of_false (by decide) (b ▸ hpN)
    all_goals simp_all
  have h012 : ∀ i : Fin 4, i ≠ 3 → (univ.filter (fun x => k x = i)).card
      = (univ.filter (fun q => k' q = i)).card := by
    intro i hi
    have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases this with rfl | rfl | rfl
    · rw [f0, g0, hIU]
    · rw [f1, g1, card_singleton, card_singleton]
    · rw [f2, g2, hN'c]
  refine packs_of_coloring k k' (fun i => ?_) fun x y hxy a b ha hb hG => ?_
  · by_cases hi : i = 3
    swap
    · exact h012 i hi
    subst hi
    have s1 : ∑ i : Fin 4, (univ.filter (fun x => k x = i)).card = Fintype.card α := by
      rw [← card_univ]
      exact (card_eq_sum_card_fiberwise (fun x _ => mem_univ (k x))).symm
    have s2 : ∑ i : Fin 4, (univ.filter (fun q => k' q = i)).card = Fintype.card β := by
      rw [← card_univ]
      exact (card_eq_sum_card_fiberwise (fun x _ => mem_univ (k' x))).symm
    rw [Fin.sum_univ_four] at s1 s2
    have := h012 0 (by decide)
    have := h012 1 (by decide)
    have := h012 2 (by decide)
    omega
  -- no edge of `H` lands on an edge of `G`
  have hUc : k' a = 0 ↔ k' b = 0 := by
    have key : ∀ q, k' q = 0 ↔ q ∈ U := fun q => by
      rw [← g0]; simp
    rw [key, key]; exact hU a b hG
  rw [ha, hb] at hUc
  have kx : ∀ x, k x = 0 ↔ x ∈ I := fun x => by rw [← f0]; simp
  rw [kx, kx] at hUc
  by_cases hx : x ∈ I
  · exact hI x hx y (hUc.mp hx) hxy
  have hy : y ∉ I := fun h => hx (hUc.mpr h)
  have main : ∀ z, H.Adj c z → z ∉ I → ∀ a b, k' a = k c → k' b = k z → ¬ G.Adj a b := by
    intro z hcz hz a b ha hb hG
    have h1 : k c = 1 := by simp [hk, hc]
    have hzL : z ∈ L := mem_filter.mpr ⟨mem_compl.mpr hz, hcz⟩
    have h2 : k z = 2 := by
      simp only [hk, hz, hcz.ne', hzL, ite_false, ite_true]
    have ha' : a ∈ univ.filter (fun q => k' q = 1) := by simp [ha, h1]
    have hb' : b ∈ univ.filter (fun q => k' q = 2) := by simp [hb, h2]
    rw [g1, mem_singleton] at ha'
    rw [g2] at hb'
    subst ha'
    exact (mem_filter.mp (hN' hb')).2 hG
  rcases hstar x hx y hy hxy with rfl | rfl
  · exact main y hxy hy a b ha hb hG
  · exact main x hxy.symm hx b a hb ha hG.symm

/-! ## Matchings -/

/-- A graph of maximum degree one embeds in the complement of `G` as soon as that complement has
a matching with enough vertices. -/
lemma packs_of_matching {G : SimpleGraph β} {H : SimpleGraph α}
    (hcard : Fintype.card α = Fintype.card β) (hH : ∀ x, H.degree x ≤ 1) (M : SimpleGraph β)
    (hM : GeneralPositionNordhausGaddum.IsMatchingOn Gᶜ univ M)
    (hc : ∑ x, H.degree x ≤ (GeneralPositionNordhausGaddum.covered M univ).card) :
    Packs G H := by
  rcases isEmpty_or_nonempty β with hβ | hβ
  · have : IsEmpty α := Fintype.card_eq_zero_iff.mp (hcard.trans Fintype.card_eq_zero)
    obtain ⟨f⟩ := Fintype.card_eq.mp hcard
    exact ⟨f, fun x => isEmptyElim x⟩
  have uniqH : ∀ x y z, H.Adj x y → H.Adj x z → y = z := by
    intro x y z h1 h2
    have := hH x
    rw [← card_neighborFinset_eq_degree] at this
    exact card_le_one.mp this y ((mem_neighborFinset _ _ _).mpr h1) z
      ((mem_neighborFinset _ _ _).mpr h2)
  have step : ∀ n (s : Finset α) (g : α → β), (univ \ s).card = n → PartialPack G H s g →
      (∀ x ∈ s, ∀ y, H.Adj x y → y ∈ s) → (∀ x ∈ s, H.degree x = 1) →
      (∀ x ∈ s, ∀ q, M.Adj (g x) q → q ∈ s.image g) → Packs G H := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro s g hn hg hclosed hdeg hMc
      by_cases he : ∀ x y, H.Adj x y → x ∈ s ∧ y ∈ s
      · obtain ⟨f, hf, _⟩ := hg.extend hcard he
        exact ⟨f, hf⟩
      push Not at he
      obtain ⟨x, y, hxy, hxs'⟩ := he
      have hxs : x ∉ s := fun h => hxs' h (hclosed x h y hxy)
      have hys : y ∉ s := fun h => hxs (hclosed y h x hxy.symm)
      have dx : H.degree x = 1 := le_antisymm (hH x)
        ((H.degree_pos_iff_exists_adj x).mpr ⟨y, hxy⟩)
      have dy : H.degree y = 1 := le_antisymm (hH y)
        ((H.degree_pos_iff_exists_adj y).mpr ⟨x, hxy.symm⟩)
      have hlt : (s.image g).card < (GeneralPositionNordhausGaddum.covered M univ).card := by
        refine lt_of_le_of_lt card_image_le (lt_of_lt_of_le ?_ hc)
        have h1 : ∑ z ∈ insert x s, H.degree z ≤ ∑ z, H.degree z :=
          sum_le_sum_of_subset (subset_univ _)
        rw [sum_insert hxs, sum_congr rfl hdeg, sum_const, smul_eq_mul, mul_one, dx] at h1
        omega
      obtain ⟨p, hp, hpi⟩ := exists_mem_notMem_of_card_lt_card hlt
      obtain ⟨_, q, hpq⟩ := GeneralPositionNordhausGaddum.mem_covered.mp hp
      have hqi : q ∉ s.image g := by
        intro h
        obtain ⟨z, hz, rfl⟩ := mem_image.mp h
        exact hpi (hMc z hz p hpq.symm)
      have hpqne : p ≠ q := hpq.ne
      have hG : ¬ G.Adj p q := (hM.le hpq).2
      have h1 : PartialPack G H (insert x s) (Function.update g x p) :=
        hg.insert hxs hpi fun z hz hxz => by
          rw [uniqH x y z hxy hxz] at hys
          exact absurd hz hys
      have hgx : ∀ z ∈ s, Function.update g x p z = g z := fun z hz =>
        Function.update_of_ne (fun e => hxs (by rw [← e]; exact hz)) _ _
      have hyx : y ∉ insert x s := by
        rw [mem_insert, not_or]
        exact ⟨hxy.ne', hys⟩
      have himg : (insert x s).image (Function.update g x p) = insert p (s.image g) := by
        rw [image_insert, Function.update_self, image_congr (fun z hz => hgx z hz)]
      have h2 := h1.insert (p := q) hyx (by
          rw [himg, mem_insert, not_or]
          exact ⟨hpqne.symm, hqi⟩) (by
          intro z hz hyz
          have : z = x := uniqH y z x hyz hxy.symm
          subst this
          rw [Function.update_self]
          exact fun h => hG h.symm)
      set g2 := Function.update (Function.update g x p) y q with hg2
      have e1 : ∀ z ∈ s, g2 z = g z := fun z hz => by
        rw [hg2, Function.update_of_ne (fun e => hys (by rw [← e]; exact hz)), hgx z hz]
      have e2 : g2 x = p := by
        rw [hg2, Function.update_of_ne hxy.ne, Function.update_self]
      have e3 : g2 y = q := by rw [hg2, Function.update_self]
      have himg2 : (insert y (insert x s)).image g2 = insert q (insert p (s.image g)) := by
        rw [image_insert, image_insert, e2, e3, image_congr (fun z hz => e1 z hz)]
      refine ih _ ?_ (insert y (insert x s)) g2 rfl h2 ?_ ?_ ?_
      · rw [← hn]
        refine card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset_sdiff Subset.rfl
          ((subset_insert _ _).trans (subset_insert _ _)), fun h => ?_⟩)
        have : x ∈ univ \ s := mem_sdiff.mpr ⟨mem_univ _, hxs⟩
        rw [← h, mem_sdiff] at this
        exact this.2 (mem_insert_of_mem (mem_insert_self _ _))
      · intro z hz w hzw
        rw [mem_insert, mem_insert] at hz ⊢
        rcases hz with rfl | rfl | hz
        · exact Or.inr (Or.inl (uniqH _ _ _ hzw hxy.symm))
        · exact Or.inl (uniqH _ _ _ hzw hxy)
        · exact Or.inr (Or.inr (hclosed z hz w hzw))
      · intro z hz
        rw [mem_insert, mem_insert] at hz
        rcases hz with rfl | rfl | hz
        exacts [dy, dx, hdeg z hz]
      · intro z hz r hr
        rw [himg2, mem_insert, mem_insert]
        rw [mem_insert, mem_insert] at hz
        rcases hz with rfl | rfl | hz
        · rw [e3] at hr
          exact Or.inr (Or.inl (hM.uniq hr hpq.symm))
        · rw [e2] at hr
          exact Or.inl (hM.uniq hr hpq)
        · rw [e1 z hz] at hr
          exact Or.inr (Or.inr (hMc z hz r hr))
  exact step _ ∅ (fun _ => Classical.arbitrary β) rfl (PartialPack.empty _ _ _) (by simp)
    (by simp) (by simp)

/-- **Tutte–Berge barrier** for a failed packing of a graph of maximum degree one. -/
lemma barrier_of_not_packs {G : SimpleGraph β} {H : SimpleGraph α}
    (hcard : Fintype.card α = Fintype.card β) (hH : ∀ x, H.degree x ≤ 1) (hno : ¬ Packs G H)
    (m : ℕ) (hm : 2 * m = ∑ x, H.degree x) :
    ∃ A : Finset β, A.card + Fintype.card β + 2
      ≤ (GeneralPositionNordhausGaddum.oddComps Gᶜ (univ \ A)).card + 2 * m := by
  obtain ⟨A, _, h⟩ := GeneralPositionNordhausGaddum.exists_barrier (J := Gᶜ) univ m (by
      rw [hm, card_univ, ← hcard]
      refine (sum_le_card_nsmul _ _ 1 fun x _ => hH x).trans ?_
      simp) (fun M hM => by
      by_contra h
      exact hno (packs_of_matching hcard hH M hM (by omega)))
  exact ⟨A, by simpa using h⟩

/-! ## Edge-minimal obstructions -/

lemma exists_minimal {G : SimpleGraph β} {H : SimpleGraph α} (hno : ¬ Packs G H) :
    ∃ H' ≤ H, ¬ Packs G H' ∧ ∀ u v, H'.Adj u v → Packs G (H'.deleteEdges {s(u, v)}) := by
  induction hn : H.edgeSet.ncard using Nat.strong_induction_on generalizing H with
  | _ n ih =>
    by_cases h : ∀ u v, H.Adj u v → Packs G (H.deleteEdges {s(u, v)})
    · exact ⟨H, le_rfl, hno, h⟩
    push Not at h
    obtain ⟨u, v, huv, hnp⟩ := h
    obtain ⟨H', hle, h1, h2⟩ := ih _ (hn ▸ ncard_deleteEdges_lt huv) hnp rfl
    exact ⟨H', hle.trans (deleteEdges_le _), h1, h2⟩

/-- A sum of `k` degrees is strictly below `S_k` if it misses room for a non-isolated vertex. -/
lemma sum_degree_lt_topSum {J : SimpleGraph α} {k : ℕ} {s : Finset α} (hs : s.card < k)
    {x : α} (hx : x ∉ s) (hdx : 1 ≤ J.degree x) : ∑ y ∈ s, J.degree y < topSum J k := by
  have := le_topSum J (s := insert x s) (k := k) (by rw [card_insert_of_notMem hx]; omega)
  rw [sum_insert hx] at this
  omega

end

end KaulReinigerGraphPacking
