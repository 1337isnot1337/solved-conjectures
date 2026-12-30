import Conjectures.MultiWordRepresentability.Cover
import Mathlib.Tactic.Linarith

/-!
# Triangle-free expanding graphs are not word-representable

This takes the place of Lemma 5. Besides triangle-freeness and a lower bound on the number of
vertices, the only property of the graph that is used is `EdgeDense G s`: any two disjoint sets of
`s` vertices are joined by an edge. In the written proof the layers are cleaned vertex by vertex
and the growth is controlled by the sparseness of small sets.
Here one maximal set with few neighbours is removed from every
layer, and the remaining sets grow by the factor `K` in every step.
-/

namespace MultiWordRepresentability

open Finset SimpleGraph Relation

universe u

/-- Any two disjoint sets with at least `s` vertices are joined by an edge. -/
def EdgeDense {V : Type u} (G : SimpleGraph V) (s : ℕ) : Prop :=
  ∀ X Y : Finset V, Disjoint X Y → s ≤ #X → s ≤ #Y → ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y

section

variable {V : Type u} {G : SimpleGraph V} {s K : ℕ}

open Classical in
/-- After fewer than `s` vertices of `Y` are deleted, all small sets expand into `Z`. -/
theorem exists_expanding (hd : EdgeDense G s) (Y Z : Finset V) (hYZ : Disjoint Y Z)
    (hZ : (2 * K + 1) * s ≤ #Z) : ∃ Y' ⊆ Y, #(Y \ Y') < s ∧ ∀ S ⊆ Y', S.Nonempty → #S ≤ s →
      K * #S ≤ #(Z.filter fun z => ∃ x ∈ S, G.Adj x z) := by
  let N : Finset V → Finset V := fun S => Z.filter fun z => ∃ x ∈ S, G.Adj x z
  let Bad : Finset V → Prop := fun X => #X ≤ 2 * s ∧ #(N X) ≤ K * #X
  obtain ⟨X, hX, hmax⟩ := exists_max_image (Y.powerset.filter Bad) card
    ⟨∅, by simp [Bad, N]⟩
  obtain ⟨hXY, hX2, hXN⟩ : X ⊆ Y ∧ Bad X := by simpa using hX
  have hXs : #X < s := by
    by_contra hlt
    push Not at hlt
    have h1 : #(Z \ N X) < s := by
      by_contra h
      push Not at h
      obtain ⟨x, hx, z, hz, hxz⟩ := hd X (Z \ N X) (hYZ.mono hXY sdiff_subset) hlt h
      rw [mem_sdiff] at hz
      exact hz.2 (mem_filter.2 ⟨hz.1, x, hx, hxz⟩)
    have h2 : #(Z \ N X) + #(N X) = #Z := card_sdiff_add_card_eq_card (filter_subset _ _)
    have h3 : K * #X ≤ K * (2 * s) := Nat.mul_le_mul_left _ hX2
    nlinarith
  refine ⟨Y \ X, sdiff_subset, ?_, fun S hS hS0 hSs => ?_⟩
  · rwa [sdiff_sdiff_right_self, inf_eq_inter, inter_eq_right.2 hXY]
  have hdis : Disjoint X S := disjoint_of_subset_right hS disjoint_sdiff
  have h2 : #(X ∪ S) = #X + #S := card_union_of_disjoint hdis
  have h1 : ¬ Bad (X ∪ S) := fun h => by
    have := hmax _ (mem_filter.2 ⟨mem_powerset.2 (union_subset hXY (hS.trans sdiff_subset)), h⟩)
    have := hS0.card_pos
    omega
  have h3 : ¬ #(N (X ∪ S)) ≤ K * (#X + #S) := fun h => h1 ⟨by omega, by rwa [h2]⟩
  have h4 : N (X ∪ S) ⊆ N X ∪ N S := by
    intro z hz
    obtain ⟨hz, x, hx, hxz⟩ := mem_filter.1 hz
    rcases mem_union.1 hx with hx | hx
    · exact mem_union_left _ (mem_filter.2 ⟨hz, x, hx, hxz⟩)
    · exact mem_union_right _ (mem_filter.2 ⟨hz, x, hx, hxz⟩)
  have h5 := (card_le_card h4).trans (card_union_le _ _)
  change K * #S ≤ #(N S)
  rw [mul_add] at h3
  omega

open Classical in
/-- Growth through `h` layers. The relation `ρ` contains all edges from a layer to the next. -/
theorem exists_growing (hd : EdgeDense G s) (hs : 1 ≤ s) (hK : 1 ≤ K) (ρ : V → V → Prop) :
    ∀ (h : ℕ) (Y : ℕ → Finset V), (∀ i < h, Disjoint (Y i) (Y (i + 1))) →
      (∀ i ≤ h, (2 * K + 2) * s ≤ #(Y i)) →
      (∀ i < h, ∀ a ∈ Y i, ∀ b ∈ Y (i + 1), G.Adj a b → ρ a b) →
      ∃ Z ⊆ Y 0, #(Y 0 \ Z) < s ∧ ∀ S ⊆ Z, S.Nonempty →
        ∃ T ⊆ Y h, min (K ^ h * #S) s ≤ #T ∧ ∀ b ∈ T, ∃ a ∈ S, ReflTransGen ρ a b := by
  intro h
  induction h with
  | zero =>
    intro Y _ _ _
    exact ⟨Y 0, subset_rfl, by simpa using Nat.pos_of_ne_zero (by omega : s ≠ 0), fun S hS _ =>
      ⟨S, hS, by simp, fun b hb => ⟨b, hb, .refl⟩⟩⟩
  | succ h ih =>
    intro Y h1 h2 h3
    obtain ⟨Z₁, hZ₁, hc, hg⟩ := ih (fun i => Y (i + 1)) (fun i hi => h1 _ (by omega))
      (fun i hi => h2 _ (by omega)) fun i hi => h3 _ (by omega)
    have hZ₁c : (2 * K + 1) * s ≤ #Z₁ := by
      have e1 : #(Y 1 \ Z₁) + #Z₁ = #(Y 1) := card_sdiff_add_card_eq_card hZ₁
      have e2 := h2 1 (by omega)
      have e3 : #(Y 1 \ Z₁) < s := hc
      nlinarith
    obtain ⟨Z, hZ, hZc, he⟩ := exists_expanding (K := K) hd (Y 0) Z₁
      ((h1 0 (Nat.succ_pos _)).mono_right hZ₁) hZ₁c
    refine ⟨Z, hZ, hZc, fun S hS hS0 => ?_⟩
    obtain ⟨S', hS'S, hS'c⟩ := exists_subset_card_eq (Nat.min_le_left #S s)
    have hS'0 : S'.Nonempty := card_pos.1 (by
      rw [hS'c]; exact lt_min hS0.card_pos hs)
    have hN := he S' (hS'S.trans hS) hS'0 (by rw [hS'c]; exact min_le_right _ _)
    obtain ⟨T, hT, hTc, hTr⟩ := hg _ (filter_subset (fun z => ∃ x ∈ S', G.Adj x z) Z₁)
      (card_pos.1 (lt_of_lt_of_le (Nat.mul_pos hK hS'0.card_pos) hN))
    refine ⟨T, hT, le_trans ?_ hTc, fun b hb => ?_⟩
    · have h4 : K ^ (h + 1) * #S' ≤ K ^ h * #(Z₁.filter fun z => ∃ x ∈ S', G.Adj x z) := by
        rw [pow_succ, mul_assoc]
        exact Nat.mul_le_mul_left _ hN
      refine le_min ?_ (min_le_right _ _)
      refine le_trans ?_ h4
      rcases le_total #S s with hle | hle
      · rw [hS'c, min_eq_left hle]
        exact min_le_left _ _
      · rw [hS'c, min_eq_right hle]
        exact (min_le_right _ _).trans (Nat.le_mul_of_pos_left _ (Nat.pow_pos hK))
    · obtain ⟨a, ha, hab⟩ := hTr b hb
      obtain ⟨ha, x, hx, hxa⟩ := mem_filter.1 ha
      exact ⟨x, hS'S hx, .head (h3 0 (Nat.succ_pos _) x (hZ (hS (hS'S hx))) a (hZ₁ ha) hxa) hab⟩

/-- The counterpart of Lemma 5. A triangle-free graph in which any two disjoint sets of
`s` vertices are joined by an edge has no semi-transitive orientation, if it has at least
`(2 h + 1) (2 K + 2) s` vertices and `K ^ h ≥ s`. -/
theorem not_semi_of_edgeDense [Fintype V] (hd : EdgeDense G s) (ht : G.CliqueFree 3)
    {h : ℕ} (hh : 1 ≤ h) (hs : 1 ≤ s) (hK : 1 ≤ K) (hKh : s ≤ K ^ h)
    (hn : (2 * h + 1) * ((2 * K + 2) * s) ≤ Fintype.card V) : ¬ Semi G := by
  classical
  rintro ⟨D, hD⟩
  obtain ⟨f, hf, hfD⟩ := SimplifiedDeBruijn.exists_rank D hD.acyclic
  set y := (2 * K + 2) * s with hy
  set N := Fintype.card V with hN
  let e : Fin N ↪o ℕ := (univ.image f).orderEmbOfFin (by rw [card_image_of_injective _ hf]; rfl)
  have he : ∀ t, ∃ v, f v = e t := fun t => by
    have := orderEmbOfFin_mem (univ.image f) (by rw [card_image_of_injective _ hf]; rfl) t
    obtain ⟨v, -, hv⟩ := mem_image.1 this
    exact ⟨v, hv⟩
  choose g hg using he
  have hgi : Function.Injective g := fun a b hab => e.injective (by rw [← hg, ← hg, hab])
  let Y : ℕ → Finset V := fun i =>
    (univ.filter fun t : Fin N => i * y ≤ t ∧ t < (i + 1) * y).image g
  have hYc : ∀ i ≤ 2 * h, #(Y i) = y := by
    intro i hi
    rw [card_image_of_injective _ hgi]
    have : (univ.filter fun t : Fin N => i * y ≤ t ∧ t < (i + 1) * y).map Fin.valEmbedding
        = Ico (i * y) ((i + 1) * y) := by
      ext t
      simp only [mem_map, mem_filter, mem_univ, true_and, Fin.valEmbedding_apply, mem_Ico]
      constructor
      · rintro ⟨t, h, rfl⟩; exact h
      · intro ht
        have : (i + 1) * y ≤ (2 * h + 1) * y := Nat.mul_le_mul_right _ (by omega)
        exact ⟨⟨t, ht.2.trans_le (this.trans hn)⟩, ht, rfl⟩
    rw [← card_map, this, Nat.card_Ico, add_mul, one_mul, Nat.add_sub_cancel_left]
  have hlt : ∀ i j, i < j → ∀ a ∈ Y i, ∀ b ∈ Y j, f a < f b := by
    intro i j hij a ha b hb
    obtain ⟨t, ht, rfl⟩ := mem_image.1 ha
    obtain ⟨t', ht', rfl⟩ := mem_image.1 hb
    rw [hg, hg]
    refine e.strictMono (Fin.lt_def.2 ?_)
    have h1 := (mem_filter.1 ht).2.2
    have h2 := (mem_filter.1 ht').2.1
    exact h1.trans_le (le_trans (Nat.mul_le_mul_right _ hij) h2)
  have hdir : ∀ i j, i < j → ∀ a ∈ Y i, ∀ b ∈ Y j, G.Adj a b → D a b := by
    intro i j hij a ha b hb hab
    refine ((hD.orient a b).1 hab).resolve_right fun hba => ?_
    exact lt_asymm (hlt i j hij a ha b hb) (hfD _ _ hba)
  have hdisj : ∀ i j, i < j → Disjoint (Y i) (Y j) := by
    intro i j hij
    refine disjoint_left.2 fun a ha hb => lt_irrefl _ (hlt i j hij a ha a hb)
  -- upwards and downwards from the middle layer `Y h`
  obtain ⟨Z, hZ, hZc, hZg⟩ := exists_growing (K := K) hd hs hK D h (fun i => Y (h + i))
    (fun i _ => hdisj _ _ (by omega)) (fun i hi => (hYc _ (by omega)).ge)
    fun i _ => hdir _ _ (by omega)
  obtain ⟨Z', hZ', hZc', hZg'⟩ := exists_growing (K := K) hd hs hK (flip D) h (fun i => Y (h - i))
    (fun i _ => (hdisj _ _ (by omega)).symm) (fun i hi => (hYc _ (by omega)).ge)
    fun i _ a ha b hb hab => hdir _ _ (by omega) b hb a ha hab.symm
  simp only [add_zero, Nat.sub_zero, Nat.sub_self] at hZ hZc hZ' hZc' hZg'
  obtain ⟨z, hz⟩ : (Z ∩ Z').Nonempty := by
    rw [nonempty_iff_ne_empty]
    intro hne
    have h1 : Y h ⊆ (Y h \ Z) ∪ (Y h \ Z') := by
      intro a ha
      by_contra hc
      have : a ∈ Z ∩ Z' := by
        simp only [mem_union, mem_sdiff, not_or, not_and, not_not] at hc
        exact mem_inter.2 ⟨hc.1 ha, hc.2 ha⟩
      rw [hne] at this
      simp at this
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    rw [hYc h (by omega)] at h2
    nlinarith
  obtain ⟨hz1, hz2⟩ := mem_inter.1 hz
  obtain ⟨T, hT, hTc, hTr⟩ := hZg {z} (by simpa using hz1) (by simp)
  obtain ⟨T', hT', hTc', hTr'⟩ := hZg' {z} (by simpa using hz2) (by simp)
  simp only [card_singleton, mul_one, min_eq_right hKh] at hTc hTc'
  obtain ⟨u, hu, v, hv, huv⟩ := hd T' T
    ((hdisj 0 (h + h) (by omega)).mono hT' hT) hTc' hTc
  have hfz1 := hlt 0 h (by omega) u (hT' hu) z (hZ hz1)
  have hfz2 := hlt h (h + h) (by omega) z (hZ hz1) v (hT hv)
  have huv' := hdir 0 (h + h) (by omega) u (hT' hu) v (hT hv) huv
  have hzv : ReflTransGen D z v := by
    obtain ⟨a, ha, h⟩ := hTr v hv
    rwa [mem_singleton.1 ha] at h
  have huz : ReflTransGen D u z := by
    obtain ⟨a, ha, h⟩ := hTr' u hu
    rw [mem_singleton.1 ha] at h
    exact reflTransGen_swap.1 h
  have huz' : TransGen D u z :=
    (reflTransGen_iff_eq_or_transGen.1 huz).resolve_left (by rintro rfl; exact lt_irrefl _ hfz1)
  have hzv' : TransGen D z v :=
    (reflTransGen_iff_eq_or_transGen.1 hzv).resolve_left (by rintro rfl; exact lt_irrefl _ hfz2)
  have h1 := short hD huv' .refl huz' hzv
  have h2 := short hD huv' huz hzv' .refl
  exact ht {u, z, v} (is3Clique_triple_iff.2 ⟨(hD.orient _ _).2 (.inl h1), huv,
    (hD.orient _ _).2 (.inl h2)⟩)

end

end MultiWordRepresentability
