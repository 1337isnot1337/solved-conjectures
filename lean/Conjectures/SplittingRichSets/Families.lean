import Mathlib.Data.Set.Finite.Lattice
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Cofinality.Ordinal

/-!
# Disjoint and almost disjoint families built from small pieces

Set-theoretic part of the splitting theorems. `greedy` is the transfinite choice of pairwise
disjoint pieces, `grid` applies it to all pairs from an infinite set, and `exists_adFamily` glues
the pieces along the members of an almost disjoint family. No regularity of cardinals is used.
-/

open Cardinal Set

universe u

namespace SplittingRichSets

variable {α β I Ξ : Type u}

/-- `𝒟` is a family of pairwise disjoint subsets of `A` with the property `P`. -/
def DisjointFamily (P : Set α → Prop) (A : Set α) (𝒟 : Set (Set α)) : Prop :=
  (∀ D ∈ 𝒟, D ⊆ A ∧ P D) ∧ 𝒟.PairwiseDisjoint id

/-- `𝒴` is an almost disjoint family on `Y`: its members are subsets of `Y` of cardinality `#Y`, and
any two distinct members meet in fewer than `#Y` points. -/
def AlmostDisjointFamily (Y : Set α) (𝒴 : Set (Set α)) : Prop :=
  (∀ s ∈ 𝒴, s ⊆ Y ∧ #s = #Y) ∧ 𝒴.Pairwise fun s t => #(s ∩ t : Set α) < #Y

theorem mk_biUnion_finite_lt {ν : Cardinal.{u}} (hν : ℵ₀ ≤ ν) (J : Set I) (W : I → Set α)
    (hJ : #J < ν) (hW : ∀ i ∈ J, (W i).Finite) : #(⋃ i ∈ J, W i : Set α) < ν := by
  rcases lt_or_ge #J ℵ₀ with h | h
  · exact (lt_aleph0_iff_set_finite.2
      (Set.Finite.biUnion (lt_aleph0_iff_set_finite.1 h) hW)).trans_le hν
  · refine lt_of_le_of_lt ((mk_biUnion_le _ _).trans ?_) hJ
    exact mul_le_of_le h le_rfl (ciSup_le' fun i =>
      ((lt_aleph0_iff_set_finite.2 (hW i.1 i.2)).le.trans h))

theorem mk_biUnion_le_of_le {c : Cardinal.{u}} (hc : ℵ₀ ≤ c) (J : Set I) (W : I → Set α)
    (hJ : #J ≤ c) (hW : ∀ i ∈ J, #(W i) ≤ c) : #(⋃ i ∈ J, W i : Set α) ≤ c :=
  (mk_biUnion_le _ _).trans (mul_le_of_le hc hJ (ciSup_le' fun i => hW i.1 i.2))

/-- Transfinite choice of pairwise disjoint pieces. `Small i B` says that at step `i` one can avoid
the set `B`. -/
theorem greedy [LinearOrder I] [WellFoundedLT I] (P Small : I → Set α → Prop)
    (hsmall : ∀ i (W : I → Set α), (∀ j < i, P j (W j)) → Small i (⋃ j ∈ Iio i, W j))
    (hex : ∀ i B, Small i B → ∃ W, P i W ∧ Disjoint W B) :
    ∃ W : I → Set α, (∀ i, P i (W i)) ∧ Pairwise fun i j => Disjoint (W i) (W j) := by
  choose! F hF1 hF2 using hex
  let W : I → Set α := (wellFounded_lt (α := I)).fix fun i prev =>
    F i (⋃ j, ⋃ h : j < i, prev j h)
  have hW : ∀ i, W i = F i (⋃ j ∈ Iio i, W j) := fun i => by
    simp only [W]
    rw [WellFounded.fix_eq]
    rfl
  have hP : ∀ i, P i (W i) := fun i => by
    induction i using WellFoundedLT.induction with
    | ind i ih => rw [hW]; exact hF1 _ _ (hsmall i W ih)
  have hd : ∀ i j, j < i → Disjoint (W i) (W j) := fun i j hj => by
    have := hF2 i _ (hsmall i W fun j _ => hP j)
    rw [← hW] at this
    exact this.mono_right (subset_biUnion_of_mem (u := W) (show j ∈ Iio i from hj))
  refine ⟨W, hP, fun i j hij => ?_⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact (hd j i h).symm
  · exact hd i j h

/-- Finite witnesses for all tests `i`, one for each second index, all pairwise disjoint. -/
theorem grid [Infinite Ξ] (P : Ξ → Set α → Prop) (A : Set α)
    (h : ∀ i (B : Set α), #B < #Ξ →
      ∃ W : Set α, W.Finite ∧ W.Nonempty ∧ W ⊆ A ∧ P i W ∧ Disjoint W B) :
    ∃ W : Ξ × Ξ → Set α, (∀ p, (W p).Finite ∧ (W p).Nonempty ∧ W p ⊆ A ∧ P p.1 (W p)) ∧
      Pairwise fun p q => Disjoint (W p) (W q) := by
  have hinf : ℵ₀ ≤ #Ξ := aleph0_le_mk Ξ
  have e : (#Ξ).ord.ToType ≃ Ξ × Ξ := Classical.choice (Cardinal.eq.1 (by
    rw [mk_ord_toType, mk_prod, lift_id, mul_eq_self hinf]))
  obtain ⟨W, h1, h2⟩ := greedy (I := (#Ξ).ord.ToType)
    (fun i W => W.Finite ∧ W.Nonempty ∧ W ⊆ A ∧ P (e i).1 W) (fun _ B => #B < #Ξ)
    (fun i W hW => mk_biUnion_finite_lt hinf _ _ (by
      have := Cardinal.mk_Iio_lt i (by rw [mk_ord_toType, Ordinal.type_toType])
      rwa [mk_ord_toType] at this) fun j hj => (hW j hj).1)
    (fun i B hB => by
      obtain ⟨W, a, b, c, d, f⟩ := h (e i).1 B hB
      exact ⟨W, ⟨a, b, c, d⟩, f⟩)
  refine ⟨fun p => W (e.symm p), fun p => by simpa using h1 (e.symm p), fun p q hpq => ?_⟩
  exact h2 (e.symm.injective.ne hpq)

/-- An indexed disjoint family of nonempty sets gives a family of the same cardinality. -/
theorem DisjointFamily.of_index {P : Set α → Prop} {A : Set α} (F : I → Set α)
    (hF : ∀ i, F i ⊆ A ∧ P (F i)) (hne : ∀ i, (F i).Nonempty)
    (hd : Pairwise fun i j => Disjoint (F i) (F j)) :
    DisjointFamily P A (range F) ∧ #(range F) = #I := by
  have hinj : Function.Injective F := fun i j hij => by
    by_contra hne'
    have := hd hne'
    beta_reduce at this
    rw [hij, disjoint_self] at this
    exact (hne j).ne_empty this
  refine ⟨⟨by rintro _ ⟨i, rfl⟩; exact hF i, ?_⟩, mk_range_eq F hinj⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
  exact hd fun h => hij (by rw [h])

/-- An indexed almost disjoint family gives a family of the same cardinality. -/
theorem AlmostDisjointFamily.of_index {A : Set α} (F : I → Set α)
    (hF : ∀ i, F i ⊆ A ∧ #(F i) = #A)
    (hd : Pairwise fun i j => #(F i ∩ F j : Set α) < #A) :
    AlmostDisjointFamily A (range F) ∧ #(range F) = #I := by
  have hinj : Function.Injective F := fun i j hij => by
    by_contra hne'
    have := hd hne'
    simp only [hij, inter_self, (hF j).2, lt_self_iff_false] at this
  refine ⟨⟨by rintro _ ⟨i, rfl⟩; exact hF i, ?_⟩, mk_range_eq F hinj⟩
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
  exact hd fun h => hij (by rw [h])

/-- The sizes of almost disjoint families on a set depend only on its cardinality. -/
theorem AlmostDisjointFamily.transfer {Y : Set α} {Z : Set β} (h : #Y = #Z) {𝒴 : Set (Set α)}
    (h𝒴 : AlmostDisjointFamily Y 𝒴) :
    ∃ 𝒵 : Set (Set β), AlmostDisjointFamily Z 𝒵 ∧ #𝒵 = #𝒴 := by
  obtain ⟨e⟩ := Cardinal.eq.1 h
  let g : Y → β := fun y => (e y : β)
  have hg : Function.Injective g := Subtype.val_injective.comp e.injective
  have key : ∀ s : Set α, s ⊆ Y → #(g '' (Subtype.val ⁻¹' s) : Set β) = #s := fun s hs => by
    rw [mk_image_eq hg, mk_preimage_of_injective_of_subset_range _ _ Subtype.val_injective
      (by simpa using hs)]
  have := AlmostDisjointFamily.of_index (A := Z) (fun s : 𝒴 => g '' (Subtype.val ⁻¹' s.1))
    (fun s => ⟨by rintro _ ⟨y, -, rfl⟩; exact (e y).2, by
      rw [key _ (h𝒴.1 _ s.2).1, (h𝒴.1 _ s.2).2, h]⟩)
    (fun s t hst => by
      beta_reduce
      rw [← image_inter hg, ← preimage_inter,
        key _ (inter_subset_left.trans (h𝒴.1 _ s.2).1), ← h]
      exact h𝒴.2 s.2 t.2 fun h => hst (Subtype.ext h))
  exact ⟨_, this⟩

/-- Gluing the pieces of a grid along an almost disjoint family of second indices. -/
theorem exists_adFamily [Infinite Ξ] (P : Set α → Prop) (A : Set α) (hA : #A = #Ξ)
    (W : Ξ × Ξ → Set α) (hW : ∀ p, (W p).Finite ∧ (W p).Nonempty ∧ W p ⊆ A)
    (hd : Pairwise fun p q => Disjoint (W p) (W q))
    (hP : ∀ f : Ξ → Ξ, P (⋃ i, W (i, f i))) {𝒴 : Set (Set α)} (h𝒴 : AlmostDisjointFamily A 𝒴) :
    ∃ 𝒜 : Set (Set α), AlmostDisjointFamily A 𝒜 ∧ (∀ D ∈ 𝒜, P D) ∧ #𝒜 = #𝒴 := by
  have hinf : ℵ₀ ≤ #Ξ := aleph0_le_mk Ξ
  obtain ⟨𝒵, h𝒵, hc⟩ := h𝒴.transfer (Z := (univ : Set Ξ)) (by rw [hA, mk_univ])
  have hf : ∀ s : 𝒵, ∃ f : Ξ → Ξ, Function.Injective f ∧ ∀ i, f i ∈ s.1 := fun s => by
    have := (h𝒵.1 _ s.2).2
    rw [mk_univ] at this
    obtain ⟨e⟩ := Cardinal.eq.1 this.symm
    exact ⟨fun i => e i, Subtype.val_injective.comp e.injective, fun i => (e i).2⟩
  choose f hf1 hf2 using hf
  have := AlmostDisjointFamily.of_index (A := A) (fun s : 𝒵 => ⋃ i, W (i, f s i))
    (fun s => ⟨iUnion_subset fun i => (hW _).2.2, le_antisymm
      (mk_le_mk_of_subset (iUnion_subset fun i => (hW _).2.2)) (by
        rw [hA]
        choose w hw using fun i => (hW (i, f s i)).2.1
        refine mk_le_of_injective (f := fun i => (⟨w i, mem_iUnion.2 ⟨i, hw i⟩⟩ :
          (⋃ i, W (i, f s i) : Set α))) fun i j hij => ?_
        have hij : w i = w j := congrArg Subtype.val hij
        by_contra hne
        have := hd (i := (i, f s i)) (j := (j, f s j)) fun h => hne (congrArg Prod.fst h)
        exact disjoint_left.1 this (hw i) (hij ▸ hw j))⟩)
    (fun s t hst => by
      have hsmall : #({i | f s i ∈ s.1 ∩ t.1} : Set Ξ) < #Ξ := by
        refine lt_of_le_of_lt ?_ ((h𝒵.2 s.2 t.2 fun h => hst (Subtype.ext h)).trans_eq mk_univ)
        exact mk_le_of_injective (f := fun i => (⟨f s i.1, i.2⟩ : (s.1 ∩ t.1 : Set Ξ)))
          fun i j hij => Subtype.ext (hf1 s (congrArg Subtype.val hij))
      rw [hA]
      refine lt_of_le_of_lt (mk_le_mk_of_subset ?_)
        (mk_biUnion_finite_lt hinf _ (fun i => W (i, f s i)) hsmall fun i _ => (hW _).1)
      rintro x ⟨h1, h2⟩
      obtain ⟨i, hi⟩ := mem_iUnion.1 h1
      obtain ⟨j, hj⟩ := mem_iUnion.1 h2
      have h3 : (i, f s i) = (j, f t j) := by
        by_contra hne
        exact disjoint_left.1 (hd hne) hi hj
      refine mem_biUnion (x := i) ⟨hf2 s i, ?_⟩ hi
      rw [show f s i = f t j from (Prod.ext_iff.1 h3).2]
      exact hf2 t j)
  exact ⟨_, this.1, by rintro _ ⟨s, rfl⟩; exact hP _, this.2.trans hc⟩

/-- Adjoining a fixed smaller set to every member of an almost disjoint family. -/
theorem AlmostDisjointFamily.adjoin {A E : Set α} (hA : ℵ₀ ≤ #A) (hE : E ⊆ A) (hEA : #E < #A)
    {𝒴 : Set (Set α)} (h𝒴 : AlmostDisjointFamily A 𝒴) :
    ∃ 𝒜 : Set (Set α), AlmostDisjointFamily A 𝒜 ∧ (∀ D ∈ 𝒜, E ⊆ D) ∧ #𝒜 = #𝒴 := by
  have := AlmostDisjointFamily.of_index (A := A) (fun s : 𝒴 => s.1 ∪ E)
    (fun s => ⟨union_subset (h𝒴.1 _ s.2).1 hE, le_antisymm
      (mk_le_mk_of_subset (union_subset (h𝒴.1 _ s.2).1 hE))
      ((h𝒴.1 _ s.2).2.symm.le.trans (mk_le_mk_of_subset subset_union_left))⟩)
    (fun s t hst => by
      beta_reduce
      rw [← inter_union_distrib_right]
      exact (mk_union_le _ _).trans_lt
        (add_lt_of_lt hA (h𝒴.2 s.2 t.2 fun h => hst (Subtype.ext h)) hEA))
  exact ⟨_, this.1, by rintro _ ⟨s, rfl⟩; exact subset_union_right, this.2⟩

/-- If the property `P` passes to larger subsets of `A`, a disjoint family can be made a partition
of `A` by adding the remainder to one member. -/
theorem DisjointFamily.exists_partition {P : Set α → Prop} {A : Set α} {𝒟 : Set (Set α)}
    (h𝒟 : DisjointFamily P A 𝒟) (hne : 𝒟.Nonempty) (h0 : ∀ D, P D → D.Nonempty)
    (hmono : ∀ D D', D ⊆ D' → D' ⊆ A → P D → P D') :
    ∃ 𝒟' : Set (Set α), DisjointFamily P A 𝒟' ∧ ⋃₀ 𝒟' = A ∧ #𝒟' = #𝒟 := by
  classical
  obtain ⟨D₀, hD₀⟩ := hne
  let F : 𝒟 → Set α := fun D => if D.1 = D₀ then D₀ ∪ (A \ ⋃₀ 𝒟) else D.1
  have hsub : ∀ D : 𝒟, D.1 ⊆ F D ∧ F D ⊆ A := fun D => by
    by_cases h : D.1 = D₀
    · simp only [F, h, ite_true]
      exact ⟨subset_union_left, union_subset (h𝒟.1 _ hD₀).1 sdiff_subset⟩
    · simp only [F, h, ite_false]
      exact ⟨subset_rfl, (h𝒟.1 _ D.2).1⟩
  have hF : ∀ D : 𝒟, F D ⊆ A ∧ P (F D) := fun D =>
    ⟨(hsub D).2, hmono _ _ (hsub D).1 (hsub D).2 (h𝒟.1 _ D.2).2⟩
  have hdd : ∀ D E : 𝒟, D ≠ E → D.1 ≠ D₀ → Disjoint (F D) (F E) := fun D E hDE hD => by
    have h1 : Disjoint D.1 E.1 := h𝒟.2 D.2 E.2 fun h => hDE (Subtype.ext h)
    simp only [F, hD, ite_false]
    by_cases h : E.1 = D₀
    · simp only [h, ite_true]
      refine disjoint_union_right.2 ⟨h ▸ h1, ?_⟩
      exact disjoint_left.2 fun x hx hx' => hx'.2 ⟨D.1, D.2, hx⟩
    · simpa only [h, ite_false] using h1
  obtain ⟨a, b⟩ := DisjointFamily.of_index F hF (fun D => h0 _ (hF D).2) fun D E hDE => by
    by_cases hD : D.1 = D₀
    · exact (hdd E D hDE.symm fun hE => hDE (Subtype.ext (hD.trans hE.symm))).symm
    · exact hdd D E hDE hD
  refine ⟨_, a, subset_antisymm (sUnion_subset fun D hD => (a.1 D hD).1) fun x hx => ?_, b⟩
  by_cases h : x ∈ ⋃₀ 𝒟
  · obtain ⟨D, hD, hxD⟩ := h
    exact ⟨_, ⟨⟨D, hD⟩, rfl⟩, (hsub ⟨D, hD⟩).1 hxD⟩
  · exact ⟨_, ⟨⟨D₀, hD₀⟩, rfl⟩, by simp only [F, ite_true]; exact Or.inr ⟨hx, h⟩⟩

/-- A set meeting every member of a disjoint family is at least as large as the family. -/
theorem DisjointFamily.mk_le {P : Set α → Prop} {A B : Set α} {𝒟 : Set (Set α)}
    (h𝒟 : DisjointFamily P A 𝒟) (hB : ∀ D ∈ 𝒟, (D ∩ B).Nonempty) : #𝒟 ≤ #B := by
  choose w hw using fun D : 𝒟 => hB D.1 D.2
  refine mk_le_of_injective (f := fun D : 𝒟 => (⟨w D, (hw D).2⟩ : B)) fun D E hDE => ?_
  have hDE : w D = w E := congrArg Subtype.val hDE
  by_contra hne
  have h1 : Disjoint D.1 E.1 := h𝒟.2 D.2 E.2 fun h => hne (Subtype.ext h)
  exact disjoint_left.1 h1 (hw D).1 (hDE ▸ (hw E).1)

/-- An infinite set of cardinality `κ` has `κ` disjoint subsets of cardinality `κ`. -/
theorem exists_disjoint_adFamily (α : Type u) [Infinite α] :
    ∃ 𝒴 : Set (Set α), AlmostDisjointFamily univ 𝒴 ∧ 𝒴.PairwiseDisjoint id ∧ #𝒴 = #α := by
  obtain ⟨e⟩ := Cardinal.eq.1 (show #(α × α) = #α by
    rw [mk_prod, lift_id, mul_eq_self (aleph0_le_mk α)])
  have hd : Pairwise fun a b : α =>
      Disjoint (range fun x => e (a, x)) (range fun x => e (b, x)) := fun a b hab =>
    disjoint_left.2 (by
      rintro _ ⟨x, rfl⟩ ⟨y, hy⟩
      exact hab (congrArg Prod.fst (e.injective hy)).symm)
  have := AlmostDisjointFamily.of_index (A := (univ : Set α)) (fun a : α => range fun x => e (a, x))
    (fun a => ⟨subset_univ _, by
      rw [mk_univ, mk_range_eq _ fun x y h => congrArg Prod.snd (e.injective h)]⟩)
    (fun a b hab => by
      beta_reduce
      rw [(hd hab).inter_eq, mk_univ]
      simpa using aleph0_pos.trans_le (aleph0_le_mk α))
  refine ⟨_, this.1, ?_, this.2⟩
  rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hab
  exact hd fun h => hab (by rw [h])

end SplittingRichSets
