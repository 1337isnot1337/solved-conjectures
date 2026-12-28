import Conjectures.BallTouchingBlowups.Round

/-!
# The tree-partition

The nodes of the tree are lists of labels, and the parent of a nonempty list is its tail. The label of
a region is `inr` of its vertex set, and the label of a small component is `inl` of a vertex set.
`exists_treeMap` builds the tree-partition of Section 4 of the written proof from the last round to the
first one.
-/

namespace BallTouchingBlowups

open scoped Classical

/-- The tree of all lists. A list is adjacent to its tail. -/
def listTree (β : Type*) : SimpleGraph (List β) where
  Adj x y := (∃ a, y = a :: x) ∨ ∃ a, x = a :: y
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => by
    rcases h with ⟨a, h⟩ | ⟨a, h⟩ <;> exact absurd (congrArg List.length h) (by simp)⟩

lemma listTree_append {β : Type*} {x y : List β} (h : (listTree β).Adj x y) (z : List β) :
    (listTree β).Adj (x ++ z) (y ++ z) := by
  rcases h with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · exact .inl ⟨a, rfl⟩
  · exact .inr ⟨a, rfl⟩

variable {V : Type*}

/-- The labels of the nodes. -/
abbrev Label (V : Type*) := Finset V ⊕ Finset V

/-- The map `f` is a tree-partition of `G[U \ Z]` with bags of at most `w` vertices. The vertices of
`B` are in the root bag. -/
structure TreeMap (G : SimpleGraph V) (Z U : Finset V) (B : V → Prop) (w : ℝ)
    (f : V → List (Label V)) : Prop where
  root : ∀ v ∈ U \ Z, B v → f v = []
  adj : ∀ u ∈ U \ Z, ∀ v ∈ U \ Z, G.Adj u v → f u = f v ∨ (listTree (Label V)).Adj (f u) (f v)
  card : ∀ x, (((U \ Z).filter fun v => f v = x).card : ℝ) ≤ w

/-- A root bag `B`, small components of `C`, and tree-partitions for the regions in `L` are put
together. -/
lemma exists_treeMap_node {G : SimpleGraph V} {Z U B C : Finset V} {w : ℝ} {κ : V → Finset V}
    {L : List (Region V)} {fL : Region V → V → List (Label V)}
    (hcov : ∀ v ∈ U \ Z, v ∈ B ∨ v ∈ C ∨ ∃ Q ∈ L, v ∈ Q.U) (hB : (B.card : ℝ) ≤ w)
    (hκ : ∀ v ∈ C, v ∉ B → v ∈ κ v ∧ ((κ v).card : ℝ) ≤ w)
    (hκ2 : ∀ u ∈ C, u ∉ B → ∀ v ∈ C, v ∉ B → G.Adj u v → κ u = κ v)
    (hL : L.Pairwise fun Q Q' => Disjoint Q.U Q'.U)
    (hsep : ∀ Q ∈ L, ∀ u ∈ Q.U, ∀ v ∈ U \ Z, v ∉ Q.U → G.Adj u v → v ∈ B ∧ v ∈ Q.F)
    (hBL : ∀ Q ∈ L, ∀ v ∈ Q.U, v ∉ B ∧ v ∉ C)
    (hf : ∀ Q ∈ L, TreeMap G Z Q.U (fun u => ∃ v ∈ Q.F, G.Adj u v) w (fL Q)) :
    ∃ f, TreeMap G Z U (fun v => v ∈ B) w f := by
  have huniq : ∀ Q ∈ L, ∀ Q' ∈ L, ∀ v, v ∈ Q.U → v ∈ Q'.U → Q = Q' := by
    intro Q hQ Q' hQ' v hv hv'
    by_contra hne
    have : Std.Symm fun Q Q' : Region V => Disjoint Q.U Q'.U := ⟨fun _ _ h => h.symm⟩
    exact Finset.disjoint_left.1 (hL.forall hQ hQ' hne) hv hv'
  let f : V → List (Label V) := fun v =>
    if v ∈ B then [] else if v ∈ C then [.inl (κ v)] else
      if h : ∃ Q ∈ L, v ∈ Q.U then fL h.choose v ++ [.inr h.choose.U] else []
  have fB : ∀ v, v ∈ B → f v = [] := fun v hv => by simp [f, hv]
  have fC : ∀ v, v ∉ B → v ∈ C → f v = [.inl (κ v)] := fun v hv hv' => by simp [f, hv, hv']
  have fQ : ∀ Q ∈ L, ∀ v ∈ Q.U, f v = fL Q v ++ [.inr Q.U] := by
    intro Q hQ v hv
    have hex : ∃ Q ∈ L, v ∈ Q.U := ⟨Q, hQ, hv⟩
    have he : hex.choose = Q := huniq _ hex.choose_spec.1 _ hQ v hex.choose_spec.2 hv
    simp only [f, (hBL Q hQ v hv).1, (hBL Q hQ v hv).2, ite_false, dite_eq_left hex, he]
  have cls : ∀ v ∈ U \ Z, v ∈ B ∨ (v ∉ B ∧ v ∈ C) ∨ ∃ Q ∈ L, v ∈ Q.U := by
    intro v hv
    by_cases hvB : v ∈ B
    · exact .inl hvB
    · rcases hcov v hv with h | h | h
      · exact .inl h
      · exact .inr (.inl ⟨hvB, h⟩)
      · exact .inr (.inr h)
  have hZ : ∀ {Q v}, v ∈ U \ Z → v ∈ Q → v ∈ Q \ Z := fun hv hQ =>
    Finset.mem_sdiff.2 ⟨hQ, (Finset.mem_sdiff.1 hv).2⟩
  -- the case in which one end is in a region
  have leaf : ∀ Q ∈ L, ∀ u ∈ Q.U, u ∈ U \ Z → ∀ v ∈ U \ Z, G.Adj u v →
      f u = f v ∨ (listTree (Label V)).Adj (f u) (f v) := by
    intro Q hQ u huQ hu v hv huv
    by_cases hvQ : v ∈ Q.U
    · rw [fQ Q hQ u huQ, fQ Q hQ v hvQ]
      rcases (hf Q hQ).adj u (hZ hu huQ) v (hZ hv hvQ) huv with h | h
      · exact .inl (by rw [h])
      · exact .inr (listTree_append h _)
    · obtain ⟨h1, h2⟩ := hsep Q hQ u huQ v hv hvQ huv
      rw [fQ Q hQ u huQ, fB v h1, (hf Q hQ).root u (hZ hu huQ) ⟨v, h2, huv⟩]
      exact .inr (.inr ⟨_, rfl⟩)
  refine ⟨f, fun v _ hv => fB v hv, fun u hu v hv huv => ?_, fun x => ?_⟩
  · rcases cls u hu with hu1 | ⟨hu1, hu2⟩ | ⟨Q, hQ, huQ⟩
    · rcases cls v hv with hv1 | ⟨hv1, hv2⟩ | ⟨Q, hQ, hvQ⟩
      · exact .inl (by rw [fB u hu1, fB v hv1])
      · rw [fB u hu1, fC v hv1 hv2]; exact .inr (.inl ⟨_, rfl⟩)
      · exact (leaf Q hQ v hvQ hv u hu huv.symm).imp Eq.symm SimpleGraph.Adj.symm
    · rcases cls v hv with hv1 | ⟨hv1, hv2⟩ | ⟨Q, hQ, hvQ⟩
      · rw [fB v hv1, fC u hu1 hu2]; exact .inr (.inr ⟨_, rfl⟩)
      · rw [fC u hu1 hu2, fC v hv1 hv2, hκ2 u hu2 hu1 v hv2 hv1 huv]; exact .inl rfl
      · exact (leaf Q hQ v hvQ hv u hu huv.symm).imp Eq.symm SimpleGraph.Adj.symm
    · exact leaf Q hQ u huQ hu v hv huv
  · rcases ((U \ Z).filter fun v => f v = x).eq_empty_or_nonempty with h0 | ⟨v₀, hv₀⟩
    · rw [h0]; simpa using (Nat.cast_nonneg _).trans hB
    obtain ⟨hv₁, rfl⟩ := Finset.mem_filter.1 hv₀
    rcases cls v₀ hv₁ with h1 | ⟨h1, h2⟩ | ⟨Q, hQ, h1⟩
    · refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun v hv => ?_)) hB
      obtain ⟨hv, hfv⟩ := Finset.mem_filter.1 hv
      rw [fB v₀ h1] at hfv
      rcases cls v hv with h2 | ⟨h2, h3⟩ | ⟨Q, hQ, h2⟩
      · exact h2
      · rw [fC v h2 h3] at hfv; simp at hfv
      · rw [fQ Q hQ v h2] at hfv; simp at hfv
    · refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun v hv => ?_)) (hκ v₀ h2 h1).2
      obtain ⟨hv, hfv⟩ := Finset.mem_filter.1 hv
      rw [fC v₀ h1 h2] at hfv
      rcases cls v hv with h3 | ⟨h3, h4⟩ | ⟨Q, hQ, h3⟩
      · rw [fB v h3] at hfv; simp at hfv
      · rw [fC v h3 h4] at hfv
        have : κ v = κ v₀ := by simpa using hfv
        exact this ▸ (hκ v h4 h3).1
      · rw [fQ Q hQ v h3] at hfv
        have := congrArg List.getLast? hfv
        simp at this
    · refine le_trans (Nat.cast_le.2 (Finset.card_le_card fun v hv => ?_))
        ((hf Q hQ).card (fL Q v₀))
      obtain ⟨hv, hfv⟩ := Finset.mem_filter.1 hv
      rw [fQ Q hQ v₀ h1] at hfv
      rcases cls v hv with h3 | ⟨h3, h4⟩ | ⟨Q', hQ', h3⟩
      · rw [fB v h3] at hfv; simp at hfv
      · rw [fC v h3 h4] at hfv
        have := congrArg List.getLast? hfv
        simp at this
      · rw [fQ Q' hQ' v h3] at hfv
        obtain ⟨h4, h5⟩ := List.append_inj' hfv rfl
        have h6 : Q'.U = Q.U := by simpa using h5
        rw [h6] at h3
        have h7 : Q' = Q := huniq _ hQ' _ hQ v (h6 ▸ h3) h3
        subst h7
        exact Finset.mem_filter.2 ⟨hZ hv h3, h4⟩

/-- The vertices of a region with a neighbour in the front. -/
noncomputable def Region.touch (R : Region V) (G : SimpleGraph V) : Finset V :=
  R.U.filter fun u => ∃ v ∈ R.F, G.Adj u v

/-- A set can be divided into parts of at most `w` vertices without edges between them, after at most
`w₁` vertices are deleted. -/
def Splits (G : SimpleGraph V) (C : Finset V) (w₁ w : ℝ) : Prop :=
  ∃ (Y : Finset V) (κ : V → Finset V), Y ⊆ C ∧ (Y.card : ℝ) ≤ w₁ ∧
    (∀ v ∈ C \ Y, v ∈ κ v ∧ ((κ v).card : ℝ) ≤ w) ∧
    ∀ u ∈ C \ Y, ∀ v ∈ C \ Y, G.Adj u v → κ u = κ v

/-- The part of a region in the slab of the next round. -/
noncomputable def Region.nextSlab (R : Region V) (i : ℕ) : Finset V :=
  R.U.filter fun v => v ∈ R.Λ (i + 1) ∧ v ∉ R.Φ (i + 1)

variable {P : Par V} {G : SimpleGraph V} {Z : Finset V} {w₁ w K : ℝ}

/-- The regions of the last round. -/
lemma exists_treeMap_last {R : Region V} (hw₁ : 0 ≤ w₁) (hw : 4 * w₁ ≤ w)
    (hT : ((R.touch G).card : ℝ) ≤ w₁) (hS : Splits G R.U w₁ w) :
    ∃ f, TreeMap G Z R.U (fun u => ∃ v ∈ R.F, G.Adj u v) w f := by
  obtain ⟨Y, κ, hYU, hY, hκ, hκ2⟩ := hS
  obtain ⟨f, hf⟩ := exists_treeMap_node (G := G) (Z := Z) (U := R.U) (B := R.touch G ∪ Y)
    (C := R.U) (w := w) (κ := κ) (L := []) (fL := fun _ _ => [])
    (fun v hv => .inr (.inl (Finset.mem_sdiff.1 hv).1)) (by
      have : ((R.touch G ∪ Y).card : ℝ) ≤ (R.touch G).card + Y.card := by
        exact_mod_cast Finset.card_union_le _ _
      linarith)
    (fun v hv hB => hκ v (Finset.mem_sdiff.2 ⟨hv, fun h => hB (Finset.mem_union_right _ h)⟩))
    (fun u hu huB v hv hvB =>
      hκ2 u (Finset.mem_sdiff.2 ⟨hu, fun h => huB (Finset.mem_union_right _ h)⟩)
        v (Finset.mem_sdiff.2 ⟨hv, fun h => hvB (Finset.mem_union_right _ h)⟩))
    List.Pairwise.nil (by simp) (by simp) (by simp)
  exact ⟨f, fun v hv hB => hf.root v hv (Finset.mem_union_left _
    (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hv).1, hB⟩)), hf.adj, hf.card⟩

/-- One round: tree-partitions for the new regions are extended to the old region. -/
lemma exists_treeMap_step {i : ℕ} {R : Region V} {c z : ℝ} {L : List (Region V)} {S X : Finset V}
    (hR : Good G P.d P.m P.τ P.s i R) (o : RoundOut P G (i + 1) K (R.start i) c z L S X)
    (hw : 4 * w₁ ≤ w) (hX : X ⊆ Z) (hRX : R.X ⊆ Z) (hT : ((R.touch G).card : ℝ) ≤ w₁)
    (hΦ : ((R.U.filter fun v => v ∈ R.Φ (i + 1)).card : ℝ) ≤ w₁) (hS : (S.card : ℝ) ≤ w₁)
    (hC : Splits G (R.nextSlab i) w₁ w)
    (hL : ∀ Q ∈ L, ∃ f, TreeMap G Z Q.U (fun u => ∃ v ∈ Q.F, G.Adj u v) w f) :
    ∃ f, TreeMap G Z R.U (fun u => ∃ v ∈ R.F, G.Adj u v) w f := by
  obtain ⟨Y, κ, hYU, hY, hκ, hκ2⟩ := hC
  choose! fL hfL using hL
  set B := (R.touch G ∪ R.U.filter fun v => v ∈ R.Φ (i + 1)) ∪ (S ∪ Y) with hBdef
  have hstart : ∀ {v}, v ∈ (R.start i).U → v ∉ R.Φ (i + 1) ∧ v ∉ R.Λ (i + 1) :=
    fun hv => (Finset.mem_filter.1 hv).2
  have hYB : ∀ {v}, v ∉ B → v ∉ Y := fun hv h =>
    hv (Finset.mem_union_right _ (Finset.mem_union_right _ h))
  have hBL : ∀ Q ∈ L, ∀ v ∈ Q.U, v ∉ B ∧ v ∉ R.nextSlab i := by
    intro Q hQ v hv
    obtain ⟨h1, h2⟩ := hstart ((o.sub Q hQ).1 hv)
    have h3 : v ∉ R.nextSlab i := fun h => h2 (Finset.mem_filter.1 h).2.1
    refine ⟨fun h => ?_, h3⟩
    rcases Finset.mem_union.1 h with h | h
    · rcases Finset.mem_union.1 h with h | h
      · obtain ⟨h4, u, h5, h6⟩ := Finset.mem_filter.1 h
        exact absurd (hR.next v h4 u h5 h6) (not_or.2 ⟨h1, h2⟩)
      · exact h1 (Finset.mem_filter.1 h).2
    · rcases Finset.mem_union.1 h with h | h
      · exact Finset.disjoint_left.1 (o.sub Q hQ).2 h hv
      · exact h3 (hYU h)
  suffices key : ∃ f, TreeMap G Z R.U (fun v => v ∈ B) w f by
    obtain ⟨f, hf⟩ := key
    exact ⟨f, fun v hv hB => hf.root v hv (Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_filter.2 ⟨(Finset.mem_sdiff.1 hv).1, hB⟩))), hf.adj, hf.card⟩
  refine exists_treeMap_node (G := G) (Z := Z) (U := R.U) (B := B)
    (C := R.nextSlab i) (w := w) (κ := κ) (L := L) (fL := fL) (fun v hv => ?_) ?_
    (fun v hv hB => hκ v (Finset.mem_sdiff.2 ⟨hv, hYB hB⟩))
    (fun u hu huB v hv hvB => hκ2 u (Finset.mem_sdiff.2 ⟨hu, hYB huB⟩)
      v (Finset.mem_sdiff.2 ⟨hv, hYB hvB⟩)) o.disj (fun Q hQ u hu v hv hvQ huv => ?_) hBL hfL
  · obtain ⟨hvU, hvZ⟩ := Finset.mem_sdiff.1 hv
    by_cases h1 : v ∈ R.Φ (i + 1)
    · exact .inl (Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_filter.2 ⟨hvU, h1⟩)))
    by_cases h2 : v ∈ R.Λ (i + 1)
    · exact .inr (.inl (Finset.mem_filter.2 ⟨hvU, h2, h1⟩))
    rcases o.cover v (Finset.mem_filter.2 ⟨hvU, h1, h2⟩) with h3 | h3 | h3
    · exact .inl (Finset.mem_union_right _ (Finset.mem_union_left _ h3))
    · exact absurd (hX h3) hvZ
    · exact .inr (.inr h3)
  · have h1 := (Finset.card_union_le (R.touch G) (R.U.filter fun v => v ∈ R.Φ (i + 1)))
    have h2 := Finset.card_union_le S Y
    have h3 := Finset.card_union_le (R.touch G ∪ R.U.filter fun v => v ∈ R.Φ (i + 1)) (S ∪ Y)
    have h4 : (B.card : ℝ) ≤ ((R.touch G).card + (R.U.filter fun v => v ∈ R.Φ (i + 1)).card) +
        (S.card + Y.card) := by
      rw [hBdef]; exact_mod_cast h3.trans (Nat.add_le_add h1 h2)
    linarith
  · have hvZ := (Finset.mem_sdiff.1 hv).2
    obtain ⟨h1, h2⟩ := o.near Q hQ
    rcases (o.good Q hQ).1.outside u hu v hvQ huv with h3 | h3
    · refine ⟨?_, h3⟩
      rcases Finset.mem_union.1 (h1 h3) with h4 | h4
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ h4)
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ h4)
    · exact absurd ((Finset.union_subset hRX hX) (h2 h3)) hvZ

end BallTouchingBlowups
