import Conjectures.ApexForestBlowups.Web
import Conjectures.NearestNeighbourProducts.Treewidth

/-!
# The excluded grid theorem

`excluded_grid`: for every `g` there is `w` such that every finite graph without a `g × g` grid minor has
treewidth at most `w`.

* `exists_highly_connected`: if the treewidth is larger than `4 * w`, there is a set `Q` such that after the
  deletion of at most `w` vertices one component contains more than half of `Q`. The vertices of this
  component form the set `big G Q S`.
* `exists_path_hitting`: one path meets all these components.
* `exists_segments`: this path has many disjoint segments such that each meets all components `big G Q S`
  for small `S`. Any two of the segments are linked by many disjoint paths.

The theorem follows with `isMinor_grid_of_linked`. The value of `w` is not computed.
-/

namespace ApexForestBlowups

open Finset Relation
open scoped Classical

universe u

open PathwidthFourBlowups KrillMinorClass
open NearestNeighbourProducts (HasWidthAtMost)

variable {V : Type u} {G : SimpleGraph V}

/-! ## Balanced separators -/

/-- The complete graph on `K`. -/
def cliqueOn (K : Set V) : SimpleGraph V where
  Adj a b := a ≠ b ∧ a ∈ K ∧ b ∈ K
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- Gluing two induced subgraphs along a clique. -/
lemma glue_induce [Finite V] {H H₁ H₂ : SimpleGraph V} {U U₁ U₂ : Set V} {k : ℕ}
    (hU : U = U₁ ∪ U₂) (h₁ : HasWidthAtMost (H₁.induce U₁) k) (h₂ : HasWidthAtMost (H₂.induce U₂) k)
    (hH : ∀ x ∈ U, ∀ y ∈ U, H.Adj x y →
      (x ∈ U₁ ∧ y ∈ U₁ ∧ H₁.Adj x y) ∨ (x ∈ U₂ ∧ y ∈ U₂ ∧ H₂.Adj x y))
    (hK : ∀ x ∈ U₁, x ∈ U₂ → ∀ y ∈ U₁, y ∈ U₂ → x ≠ y → H₁.Adj x y ∧ H₂.Adj x y) :
    HasWidthAtMost (H.induce U) k := by
  have hs₁ : U₁ ⊆ U := hU ▸ Set.subset_union_left
  have hs₂ : U₂ ⊆ U := hU ▸ Set.subset_union_right
  refine HasWidthAtMost.glue (Set.embeddingOfSubset _ _ hs₁) (Set.embeddingOfSubset _ _ hs₂)
    (fun v => ?_) (fun x y hxy => ?_) (fun a b hab ha hb => ?_) (fun a b hab ha hb => ?_) h₁ h₂
  · rcases (hU ▸ v.2 : (v : V) ∈ U₁ ∪ U₂) with h | h
    exacts [.inl ⟨⟨v, h⟩, rfl⟩, .inr ⟨⟨v, h⟩, rfl⟩]
  · rcases hH x x.2 y y.2 hxy with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact .inl ((SimpleGraph.map_adj _ _ _ _).2 ⟨⟨x, h1⟩, ⟨y, h2⟩, h3, rfl, rfl⟩)
    · exact .inr ((SimpleGraph.map_adj _ _ _ _).2 ⟨⟨x, h1⟩, ⟨y, h2⟩, h3, rfl, rfl⟩)
  · obtain ⟨a', ha'⟩ := ha
    obtain ⟨b', hb'⟩ := hb
    have h1 : (a : V) ∈ U₂ := congrArg Subtype.val ha' ▸ a'.2
    have h2 : (b : V) ∈ U₂ := congrArg Subtype.val hb' ▸ b'.2
    exact (hK a a.2 h1 b b.2 h2 fun h => hab (Subtype.ext h)).1
  · obtain ⟨a', ha'⟩ := ha
    obtain ⟨b', hb'⟩ := hb
    have h1 : (a : V) ∈ U₁ := congrArg Subtype.val ha' ▸ a'.2
    have h2 : (b : V) ∈ U₁ := congrArg Subtype.val hb' ▸ b'.2
    exact (hK a h1 a.2 b h2 b.2 fun h => hab (Subtype.ext h)).2

/-- The vertices outside `S` that reach more than half of `Q` without meeting `S`. -/
def big (G : SimpleGraph V) (Q S : Finset V) : Set V :=
  {x | x ∉ S ∧ Q.card < 2 * (Q.filter fun u => Reach G {v | v ∉ S} x u).card}

/-- If balanced separators with at most `w` vertices exist for all sets with `3 * w` vertices, then the
treewidth is at most `4 * w`. This is the induction step with a clique on a set `Q`. -/
lemma width_of_separators [Finite V] {w : ℕ} (hw : 1 ≤ w)
    (hsep : ∀ Q : Finset V, Q.card = 3 * w → ∃ S : Finset V, S.card ≤ w ∧ big G Q S = ∅) (n : ℕ) :
    ∀ U Q : Finset V, U.card = n → Q ⊆ U → Q.card ≤ 3 * w →
      HasWidthAtMost ((G ⊔ cliqueOn Q).induce (U : Set V)) (4 * w) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro U Q₀ hUn hQ₀U hQ₀
  by_cases hU : U.card ≤ 4 * w + 1
  · exact NearestNeighbourProducts.hasWidthAtMost_of_card _ (by simpa using hU)
  obtain ⟨Q, hQ₀Q, hQU, hQ⟩ := exists_subsuperset_card_eq hQ₀U hQ₀ (by omega)
  suffices h : HasWidthAtMost ((G ⊔ cliqueOn Q).induce (U : Set V)) (4 * w) by
    refine h.of_embedding id Function.injective_id fun x y hxy => ?_
    rcases hxy with hxy | hxy
    exacts [.inl hxy, .inr ⟨hxy.1, hQ₀Q hxy.2.1, hQ₀Q hxy.2.2⟩]
  obtain ⟨S₀, hS₀, hbig⟩ := hsep Q hQ
  obtain ⟨S, hS⟩ : ∃ S, S = S₀ ∩ U := ⟨_, rfl⟩
  have hSU : S ⊆ U := hS ▸ inter_subset_right
  have hSw : S.card ≤ w := (card_le_card (hS ▸ inter_subset_left)).trans hS₀
  -- the components of `U \ S`
  let Y : Set V := {v | v ∈ U ∧ v ∉ S}
  let C : V → Finset V := fun v => U.filter fun u => u ∉ S ∧ Reach G Y v u
  have hCQ : ∀ v ∈ Y, 2 * ((C v).filter fun u => u ∈ Q).card ≤ 3 * w := by
    intro v hv
    have hv₀ : v ∉ S₀ := fun h => hv.2 (hS ▸ mem_inter.2 ⟨h, hv.1⟩)
    have h1 : v ∉ big G Q S₀ := by rw [hbig]; exact Set.notMem_empty v
    have h2 : ((C v).filter fun u => u ∈ Q) ⊆ Q.filter fun u => Reach G {v | v ∉ S₀} v u := by
      intro u hu
      obtain ⟨hu, huQ⟩ := mem_filter.1 hu
      refine mem_filter.2 ⟨huQ, (mem_filter.1 hu).2.2.mono le_rfl fun x hx h => ?_⟩
      exact hx.2 (hS ▸ mem_inter.2 ⟨h, hx.1⟩)
    have h3 := card_le_card h2
    by_contra! h4
    exact h1 ⟨hv₀, by omega⟩
  -- the pieces are glued one after the other
  have key : ∀ m, ∀ T : Finset V, T.card = m → T ⊆ U →
      (∀ a ∈ T, a ∉ S ∧ ∀ b ∈ U, b ∉ S → G.Adj a b → b ∈ T) →
      HasWidthAtMost ((G ⊔ cliqueOn (Q ∪ S : Finset V)).induce ((Q ∪ S ∪ T : Finset V) : Set V))
        (4 * w) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ihm =>
    intro T hTm hTU hT
    rcases T.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · refine NearestNeighbourProducts.hasWidthAtMost_of_card _ ?_
      have := card_union_le Q S
      rw [union_empty]
      simp only [SetLike.coe_sort_coe, Nat.card_eq_fintype_card, Fintype.card_coe]
      omega
    have hvY : v ∈ Y := ⟨hTU hv, (hT v hv).1⟩
    have hvC : v ∈ C v := mem_filter.2 ⟨hvY.1, hvY.2, .refl⟩
    have hCT : C v ⊆ T := by
      intro u hu
      have h1 := (mem_filter.1 hu).2.2
      clear hu
      induction h1 with
      | refl => exact hv
      | tail _ h1 ih => exact (hT _ ih).2 _ h1.2.1 h1.2.2 h1.1
    have hCcl : ∀ a ∈ C v, ∀ b ∈ U, b ∉ S → G.Adj a b → b ∈ C v := fun a ha b hb hbS hab =>
      mem_filter.2 ⟨hb, hbS, (mem_filter.1 ha).2.2.tail ⟨hab, hb, hbS⟩⟩
    have h1 := ihm (T \ C v).card (by
      rw [← hTm]
      exact card_lt_card ⟨sdiff_subset, fun h => (mem_sdiff.1 (h hv)).2 hvC⟩) (T \ C v) rfl
      (sdiff_subset.trans hTU) fun a ha => by
        obtain ⟨haT, haC⟩ := mem_sdiff.1 ha
        refine ⟨(hT a haT).1, fun b hb hbS hab => mem_sdiff.2 ⟨(hT a haT).2 b hb hbS hab, fun hbC => ?_⟩⟩
        exact haC (hCcl b hbC a (hTU haT) (hT a haT).1 hab.symm)
    have hC₁ : ((C v).filter fun u => u ∈ Q).card ≤ 3 * w / 2 := by have := hCQ v hvY; omega
    have h2 := ih (C v ∪ S).card (by
      rw [← hUn]
      refine card_lt_card ⟨union_subset (filter_subset _ _) hSU, fun h => ?_⟩
      have h3 : Q ⊆ ((C v).filter fun u => u ∈ Q) ∪ S := fun u hu => by
        rcases mem_union.1 (h (hQU hu)) with h4 | h4
        exacts [mem_union_left _ (mem_filter.2 ⟨h4, hu⟩), mem_union_right _ h4]
      have h4 := (card_le_card h3).trans (card_union_le _ _)
      omega) (C v ∪ S) (((C v).filter fun u => u ∈ Q) ∪ S) rfl
      (union_subset_union_left (filter_subset _ _)) ((card_union_le _ _).trans (by omega))
    refine glue_induce ?_ h1 h2 ?_ ?_
    · rw [← coe_union, coe_inj]
      ext u
      have := @hCT u
      simp only [mem_union, mem_sdiff]
      tauto
    · intro x hx y hy hxy
      simp only [coe_union, Set.mem_union, mem_coe, mem_sdiff, SimpleGraph.sup_adj, cliqueOn] at hx hy hxy ⊢
      rcases hxy with hxy | ⟨hne, hxQ, hyQ⟩
      · have hUx : x ∈ U := by
          rcases hx with (hx | hx) | hx
          exacts [hQU hx, hSU hx, hTU hx]
        have hUy : y ∈ U := by
          rcases hy with (hy | hy) | hy
          exacts [hQU hy, hSU hy, hTU hy]
        by_cases hxC : x ∈ C v
        · by_cases hyS : y ∈ S
          · exact .inr ⟨.inl hxC, .inr hyS, .inl hxy⟩
          · exact .inr ⟨.inl hxC, .inl (hCcl x hxC y hUy hyS hxy), .inl hxy⟩
        · by_cases hyC : y ∈ C v
          · by_cases hxS : x ∈ S
            · exact .inr ⟨.inr hxS, .inl hyC, .inl hxy⟩
            · exact absurd (hCcl y hyC x hUx hxS hxy.symm) hxC
          · exact .inl ⟨hx.imp_right fun h => ⟨h, hxC⟩, hy.imp_right fun h => ⟨h, hyC⟩, .inl hxy⟩
      · exact .inl ⟨.inl hxQ, .inl hyQ, .inr ⟨hne, hxQ, hyQ⟩⟩
    · have hmem : ∀ x ∈ ((Q ∪ S ∪ T \ C v : Finset V) : Set V), x ∈ ((C v ∪ S : Finset V) : Set V) →
          x ∈ Q ∪ S ∧ x ∈ ((C v).filter fun u => u ∈ Q) ∪ S := by
        intro x h3 h4
        simp only [coe_union, Set.mem_union, mem_coe, mem_sdiff, mem_union, mem_filter] at h3 h4 ⊢
        tauto
      intro x hx hx' y hy hy' hxy
      exact ⟨.inr ⟨hxy, (hmem x hx hx').1, (hmem y hy hy').1⟩,
        .inr ⟨hxy, (hmem x hx hx').2, (hmem y hy hy').2⟩⟩
  have h := key _ (U \ S) rfl sdiff_subset fun a ha =>
    ⟨(mem_sdiff.1 ha).2, fun b hb hbS _ => mem_sdiff.2 ⟨hb, hbS⟩⟩
  have hUeq : Q ∪ S ∪ U \ S = U := by
    ext u
    have h1 := @hQU u
    have h2 := @hSU u
    simp only [mem_union, mem_sdiff]
    tauto
  rw [hUeq] at h
  refine h.of_embedding id Function.injective_id fun x y hxy => ?_
  rcases hxy with hxy | hxy
  exacts [.inl hxy, .inr ⟨hxy.1, mem_coe.2 (mem_union_left _ hxy.2.1),
    mem_coe.2 (mem_union_left _ hxy.2.2)⟩]

/-- Large treewidth gives a set `Q` that has no balanced separator with at most `w` vertices. -/
lemma exists_highly_connected [Finite V] {w : ℕ} (hw : 1 ≤ w) (h : ¬ HasWidthAtMost G (4 * w)) :
    ∃ Q : Finset V, ∀ S : Finset V, S.card ≤ w → (big G Q S).Nonempty := by
  have := Fintype.ofFinite V
  by_contra! hc
  refine h ((width_of_separators hw (fun Q _ => hc Q) _ univ ∅ rfl (empty_subset _)
    (Nat.zero_le _)).of_embedding (fun v => ⟨v, by simp⟩) (fun a b hab => congrArg Subtype.val hab)
      fun x y hxy => .inl hxy)

/-! ## The components `big G Q S` -/

lemma big_mem {Q S : Finset V} {x y : V} (hx : x ∈ big G Q S) (h : Reach G {v | v ∉ S} x y) :
    y ∈ big G Q S := by
  refine ⟨Reach.mem h hx.1, hx.2.trans_le (Nat.mul_le_mul_left 2 (card_le_card fun u hu => ?_))⟩
  obtain ⟨huQ, hu⟩ := mem_filter.1 hu
  exact mem_filter.2 ⟨huQ, (Reach.symm h hx.1).trans hu⟩

lemma big_reach {Q S : Finset V} {x y : V} (hx : x ∈ big G Q S) (hy : y ∈ big G Q S) :
    Reach G {v | v ∉ S} x y := by
  obtain ⟨u, hu⟩ : ((Q.filter fun u => Reach G {v | v ∉ S} x u) ∩
      Q.filter fun u => Reach G {v | v ∉ S} y u).Nonempty := by
    rw [← card_pos]
    have h1 := card_union_add_card_inter (Q.filter fun u => Reach G {v | v ∉ S} x u)
      (Q.filter fun u => Reach G {v | v ∉ S} y u)
    have h2 := card_le_card (union_subset (filter_subset (fun u => Reach G {v | v ∉ S} x u) Q)
      (filter_subset (fun u => Reach G {v | v ∉ S} y u) Q))
    have := hx.2
    have := hy.2
    omega
  obtain ⟨h1, h2⟩ := mem_inter.1 hu
  exact ((mem_filter.1 h1).2).trans (Reach.symm (mem_filter.1 h2).2 hy.1)

lemma big_anti {Q S S' : Finset V} (h : S ⊆ S') : big G Q S' ⊆ big G Q S := fun _ hx =>
  ⟨fun hS => hx.1 (h hS), hx.2.trans_le (Nat.mul_le_mul_left 2 (card_le_card fun _ hu =>
    mem_filter.2 ⟨(mem_filter.1 hu).1, (mem_filter.1 hu).2.mono le_rfl
      fun _ (hv : _ ∉ S') hS => hv (h hS)⟩))⟩

/-- A walk between two vertices of `big G Q S` that avoids `S` stays in `big G Q S`. -/
lemma big_reach' {Q S : Finset V} {x y : V} (hx : x ∈ big G Q S) (hy : y ∈ big G Q S) :
    Reach G (big G Q S) x y := by
  have h := big_reach hx hy
  clear hy
  induction h with
  | refl => exact .refl
  | tail h1 h2 ih => exact ih.tail ⟨h2.1, big_mem hx (h1.tail h2)⟩

/-- There is a path that meets all sets `big G Q S` with `S.card ≤ w`. -/
lemma exists_path_hitting [Finite V] {Q : Finset V} {w : ℕ}
    (hQ : ∀ S : Finset V, S.card ≤ 2 * w → (big G Q S).Nonempty) :
    ∃ l : List V, l.IsChain G.Adj ∧ l.Nodup ∧ ∀ S : Finset V, S.card ≤ w → ∃ v ∈ l, v ∈ big G Q S := by
  have := Fintype.ofFinite V
  have key : ∀ (n : ℕ) (x : V) (l : List V) (S : Finset V), S.card ≤ w →
      (univ.filter fun S : Finset V => ∀ v ∈ x :: l, v ∉ big G Q S).card = n →
      (x :: l).IsChain G.Adj → (x :: l).Nodup → x ∈ big G Q S → (∀ v ∈ l, v ∉ big G Q S) →
      ∃ l : List V, l.IsChain G.Adj ∧ l.Nodup ∧ ∀ S : Finset V, S.card ≤ w → ∃ v ∈ l, v ∈ big G Q S := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro x l S hS hn hc hnd hx hl
    by_cases h : ∀ S : Finset V, S.card ≤ w → ∃ v ∈ x :: l, v ∈ big G Q S
    · exact ⟨_, hc, hnd, h⟩
    push Not at h
    obtain ⟨S', hS', hSl⟩ := h
    obtain ⟨b, hb⟩ := hQ (S ∪ S') ((card_union_le _ _).trans (by omega))
    obtain ⟨y, l', h1, h2, h3, h4, -, h6⟩ := exists_extend (big G Q S') _
      (univ.filter fun v => v ∈ big G Q S) x l rfl hc hnd (mem_filter.2 ⟨mem_univ _, hx⟩)
      (fun v hv => ⟨fun h => hl v hv (mem_filter.1 h).2, hSl v (List.mem_cons_of_mem _ hv)⟩)
      ⟨b, big_anti subset_union_right hb, (big_reach' hx (big_anti subset_union_left hb)).mono le_rfl
        fun v hv => mem_coe.2 (mem_filter.2 ⟨mem_univ _, hv⟩)⟩
    refine ih _ ?_ y l' S' hS' rfl h2 h3 h1 h6
    rw [← hn]
    refine card_lt_card ⟨fun T hT => ?_, fun h => ?_⟩
    · exact mem_filter.2 ⟨mem_univ _, fun v hv => (mem_filter.1 hT).2 v (h4.subset hv)⟩
    · exact (mem_filter.1 (h (mem_filter.2 ⟨mem_univ _, hSl⟩))).2 y List.mem_cons_self h1
  obtain ⟨x, hx⟩ := hQ ∅ (by simp)
  exact key _ x [] ∅ (by simp) rfl (by simp) (by simp) hx (by simp)

/-- A path that meets all sets `big G Q S` with `S.card ≤ t * k` has `t` disjoint segments that meet all
sets `big G Q S` with `S.card < k`. -/
lemma exists_segments {Q : Finset V} {k : ℕ} (hk : 1 ≤ k) (t : ℕ) : ∀ l : List V, l.IsChain G.Adj →
    l.Nodup → (∀ S : Finset V, S.card ≤ t * k → ∃ v ∈ l, v ∈ big G Q S) →
    ∃ A : Fin t → Set V, (∀ i, Conn G (A i)) ∧ (∀ i, ∀ v ∈ A i, v ∈ l) ∧
      (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
      ∀ i, ∀ S : Finset V, S.card < k → ∃ v ∈ A i, v ∈ big G Q S := by
  induction t with
  | zero => exact fun l _ _ _ => ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
      fun i => i.elim0, fun i => i.elim0⟩
  | succ t ih =>
    intro l hc hnd hl
    have htk : (t + 1) * k = t * k + k := by ring
    -- the shortest initial segment that meets all the sets
    have hex : ∃ n, ∀ S : Finset V, S.card < k → ∃ v ∈ l.take n, v ∈ big G Q S :=
      ⟨l.length, fun S hS => by rw [List.take_length]; exact hl S (by omega)⟩
    obtain ⟨n, hn, hmin⟩ : ∃ n, (∀ S : Finset V, S.card < k → ∃ v ∈ l.take n, v ∈ big G Q S) ∧
        ∀ m < n, ¬ ∀ S : Finset V, S.card < k → ∃ v ∈ l.take m, v ∈ big G Q S :=
      ⟨Nat.find hex, Nat.find_spec hex, fun m hm => Nat.find_min hex hm⟩
    have hn0 : 0 < n := by
      by_contra h
      obtain ⟨v, hv, -⟩ := hn ∅ (by rw [card_empty]; omega)
      rw [Nat.le_zero.1 (not_lt.1 h)] at hv
      simp at hv
    have h1 := hmin (n - 1) (by omega)
    push Not at h1
    obtain ⟨X, hX, hXl⟩ := h1
    have hdis : ∀ v ∈ l.take n, v ∉ l.drop n := fun v h1 h2 =>
      List.disjoint_take_drop hnd le_rfl h1 h2
    obtain ⟨A, hA1, hA2, hA3, hA4⟩ := ih (l.drop n) (hc.drop n) (hnd.sublist (List.drop_sublist _ _))
      fun S hS => by
        -- one vertex is added to `X`
        have h2 : ∃ Y : Finset V, Y.card ≤ k ∧ X ⊆ Y ∧ ∀ v ∈ l.take n, v ∉ big G Q Y := by
          by_cases hnl : n - 1 < l.length
          · refine ⟨insert l[n - 1] X, (card_insert_le _ _).trans hX, subset_insert _ _, ?_⟩
            intro v hv hvb
            obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hv
            rw [List.length_take] at hm
            rw [List.getElem_take] at hvb
            rcases eq_or_ne m (n - 1) with rfl | hmn
            · exact hvb.1 (mem_insert_self _ _)
            · refine hXl l[m] ?_ (big_anti (subset_insert _ _) hvb)
              exact List.mem_take_iff_getElem.2 ⟨m, by omega, rfl⟩
          · refine ⟨X, hX.le, subset_rfl, fun v hv => hXl v ?_⟩
            rw [List.take_of_length_le (by omega)] at hv ⊢
            exact hv
        obtain ⟨Y, hY, hXY, hYl⟩ := h2
        obtain ⟨v, hv, hvb⟩ := hl (S ∪ Y) ((card_union_le _ _).trans (by omega))
        rw [← List.take_append_drop n l, List.mem_append] at hv
        rcases hv with hv | hv
        · exact absurd (big_anti subset_union_right hvb) (hYl v hv)
        · exact ⟨v, hv, big_anti subset_union_left hvb⟩
    have hne : l.take n ≠ [] := fun h => by
      obtain ⟨v, hv, -⟩ := hn ∅ (by rw [card_empty]; omega)
      rw [h] at hv
      simp at hv
    refine ⟨Fin.cons {v | v ∈ l.take n} A, fun i => ?_, fun i => ?_, fun i j hij => ?_, fun i => ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · exact conn_list (hc.take n) hne
      · exact hA1 i
    · refine Fin.cases ?_ (fun i => ?_) i
      · exact fun v hv => List.mem_of_mem_take hv
      · exact fun v hv => List.mem_of_mem_drop (hA2 i v hv)
    · induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j => exact Set.disjoint_left.2 fun v h1 h2 => hdis v h1 (hA2 j v h2)
      | succ i =>
        induction j using Fin.cases with
        | zero => exact Set.disjoint_left.2 fun v h1 h2 => hdis v h2 (hA2 i v h1)
        | succ j => exact hA3 i j fun h => hij (congrArg Fin.succ h)
    · refine Fin.cases ?_ (fun i => ?_) i
      · exact hn
      · exact hA4 i

/-- **The excluded grid theorem.** For every `g` there is `w` such that every finite graph whose treewidth
is larger than `w` has the `g × g` grid as a minor. -/
theorem excluded_grid (g : ℕ) : ∃ w : ℕ, ∀ {V : Type u} [Finite V] {G : SimpleGraph V},
    ¬ IsMinor (grid g) G → HasWidthAtMost G w := by
  obtain ⟨t, k, H⟩ := isMinor_grid_of_linked.{u} g
  refine ⟨4 * (2 * (t * (k + 1)) + 1), fun {V _ G} hG => ?_⟩
  by_contra hw
  obtain ⟨Q, hQ⟩ := exists_highly_connected (by omega) hw
  obtain ⟨l, hl, hnd, hlQ⟩ := exists_path_hitting (w := t * (k + 1)) fun S hS => hQ S (by omega)
  obtain ⟨A, h1, -, h2, h3⟩ := exists_segments (Nat.le_add_left 1 k) t l hl hnd hlQ
  refine hG (H h1 h2 fun i j _ X hX => ?_)
  obtain ⟨a, ha, haX⟩ := h3 i X (by omega)
  obtain ⟨b, hb, hbX⟩ := h3 j X (by omega)
  exact ⟨a, ha, haX.1, b, hb, big_reach haX hbX⟩

end ApexForestBlowups
