import Conjectures.SplittingRichSets.Rich
import Mathlib.SetTheory.Cardinal.Regular

/-!
# The largest disjoint family of CR subsets when `μ` is infinite

Disjoint families of size `μ` (Section 4) and of the optimal size, the least number of points whose
deletion destroys richness (Section 6), with the row bounds that the members share.
-/

open Cardinal Set

universe u

namespace SplittingRichSets

variable {S : Type u} [AddCommSemigroup S]

/-- The least number of points of `A` whose deletion destroys combinatorial richness. -/
noncomputable def destructionNumber (A : Set S) : Cardinal.{u} :=
  sInf {c | ∃ B ⊆ A, ¬ IsCR (A \ B) ∧ #B = c}

theorem exists_destroying [Nonempty S] (A : Set S) :
    ∃ B ⊆ A, ¬ IsCR (A \ B) ∧ #B = destructionNumber A :=
  csInf_mem (s := {c | ∃ B ⊆ A, ¬ IsCR (A \ B) ∧ #B = c})
    ⟨_, A, subset_rfl, by simpa using not_isCR_empty, rfl⟩

theorem destructionNumber_le {A B : Set S} (hB : B ⊆ A) (h : ¬ IsCR (A \ B)) :
    destructionNumber A ≤ #B := csInf_le' ⟨B, hB, h, rfl⟩

theorem isCR_sdiff_of_lt {A B : Set S} (h : #B < destructionNumber A) : IsCR (A \ B) := by
  by_contra hc
  refine (destructionNumber_le (B := A ∩ B) inter_subset_left ?_).not_gt
    ((mk_le_mk_of_subset inter_subset_right).trans_lt h)
  rwa [sdiff_self_inter]

/-- A deletion destroying richness must meet every member of a disjoint family. -/
theorem DisjointFamily.mk_le_destructionNumber [Nonempty S] {A : Set S} {𝒟 : Set (Set S)}
    (h𝒟 : DisjointFamily IsCR A 𝒟) : #𝒟 ≤ destructionNumber A := by
  obtain ⟨B, -, hB, hc⟩ := exists_destroying A
  rw [← hc]
  refine h𝒟.mk_le fun D hD => ?_
  by_contra hne
  refine hB ((h𝒟.1 D hD).2.mono fun x hx => ⟨(h𝒟.1 D hD).1 hx, fun hx' => hne ⟨x, hx, hx'⟩⟩)

theorem thickNumber_le_destructionNumber [Nonempty S] (hμ : ℵ₀ ≤ thickNumber S) {A : Set S}
    (hA : IsCR A) : thickNumber S ≤ destructionNumber A := by
  by_contra! h
  obtain ⟨B, -, hB, hc⟩ := exists_destroying A
  exact hB (hA.sdiff hμ (hc ▸ h))

/-! ### Families of size `μ` -/

/-- For infinite `μ` a CR set contains `μ` disjoint CR sets. If `R k` rows are enough for `2k`
columns in `A`, they are enough for `k` columns in each member. -/
theorem exists_family_thickNumber [Nonempty S] (hμ : ℵ₀ ≤ thickNumber S) {A : Set S} (R : ℕ → ℕ)
    (hR : ∀ k, 1 ≤ k → 1 ≤ R k) (hA : ∀ k, 1 ≤ k → RowBound A (k + k) (R k)) :
    ∃ 𝒟, DisjointFamily (fun D => IsCR D ∧ ∀ k, 1 ≤ k → RowBound D k (R k)) A 𝒟 ∧
      #𝒟 = thickNumber S := by
  obtain ⟨T, -, hc⟩ := SplittingRichSets.exists_thick S
  obtain ⟨W, h1, h2, h3⟩ := exists_grid hμ hc R hA
  have : Nonempty T := mk_ne_zero_iff.1 (hc ▸ (aleph0_pos.trans_le hμ).ne')
  have := DisjointFamily.of_index (I := T)
    (P := fun D : Set S => IsCR D ∧ ∀ k, 1 ≤ k → RowBound D k (R k)) (A := A)
    (fun ξ => ⋃ i, W (i, ξ))
    (fun ξ => ⟨iUnion_subset fun i => (h1 _).2.2, fun k hk => ⟨R k, hR k hk, h3 (fun _ => ξ) k hk⟩,
      h3 fun _ => ξ⟩)
    (fun ξ => nonempty_iUnion.2 ⟨Classical.arbitrary T, (h1 _).2.1⟩)
    (fun ξ η h => disjoint_iUnion_left.2 fun i => disjoint_iUnion_right.2 fun j =>
      h2 fun h' => h (congrArg Prod.snd h'))
  exact ⟨_, this.1, this.2.trans hc⟩

theorem IsCR.exists_bounds {A : Set S} (hA : IsCR A) :
    ∃ R : ℕ → ℕ, ∀ k, 1 ≤ k → 1 ≤ R k ∧ RowBound A k (R k) := by
  choose! R hR using hA
  exact ⟨R, hR⟩

omit [AddCommSemigroup S] in
theorem DisjointFamily.imp {P Q : Set S → Prop} (h : ∀ D, P D → Q D) {A : Set S}
    {𝒟 : Set (Set S)} (h𝒟 : DisjointFamily P A 𝒟) : DisjointFamily Q A 𝒟 :=
  ⟨fun D hD => ⟨(h𝒟.1 D hD).1, h D (h𝒟.1 D hD).2⟩, h𝒟.2⟩

theorem IsCR.exists_family_thickNumber [Nonempty S] (hμ : ℵ₀ ≤ thickNumber S) {A : Set S}
    (hA : IsCR A) : ∃ 𝒟, DisjointFamily IsCR A 𝒟 ∧ #𝒟 = thickNumber S := by
  obtain ⟨R, hR⟩ := hA.exists_bounds
  obtain ⟨𝒟, h, hc⟩ := SplittingRichSets.exists_family_thickNumber hμ (A := A)
    (fun k => R (k + k)) (fun k hk => (hR _ (by omega)).1) (fun k hk => (hR _ (by omega)).2)
  exact ⟨𝒟, h.imp fun _ h => h.1, hc⟩

theorem IsCR.thickNumber_le_mk [Nonempty S] (hμ : ℵ₀ ≤ thickNumber S) {A : Set S}
    (hA : IsCR A) : thickNumber S ≤ #A := by
  obtain ⟨𝒟, h, hc⟩ := hA.exists_family_thickNumber hμ
  rw [← hc]
  refine h.mk_le fun D hD => ?_
  rw [inter_eq_left.2 (h.1 D hD).1]
  exact (h.1 D hD).2.nonempty

/-! ### Families of the optimal size -/

/-- A single row bound for all deletions of fewer than `σ` points, if `σ` has uncountable
cofinality. -/
theorem exists_uniform_bound {A : Set S} {σ : Cardinal.{u}} (hσ : ℵ₀ < σ.ord.cof)
    (hA : ∀ B : Set S, #B < σ → IsCR (A \ B)) {k : ℕ} (hk : 1 ≤ k) :
    ∃ R, 1 ≤ R ∧ ∀ B : Set S, #B < σ → RowBound (A \ B) k R := by
  by_contra! h
  choose! B hB hB' using h
  have hsup : ⨆ r : ULift.{u} ℕ, #(if 1 ≤ r.down then B r.down else ∅ : Set S) < σ := by
    refine iSup_lt_of_lt_cof_ord (by simpa using hσ) fun r => ?_
    split_ifs with hr
    · exact hB _ hr
    · simpa using (aleph0_pos.trans hσ).trans_le (Ordinal.cof_ord_le σ)
  have hσ' : ℵ₀ < σ := hσ.trans_le (Ordinal.cof_ord_le σ)
  have hU : #(⋃ r : ULift.{u} ℕ, if 1 ≤ r.down then B r.down else ∅ : Set S) < σ :=
    (mk_iUnion_le _).trans_lt (mul_lt_of_lt hσ'.le (by simpa using hσ') hsup)
  obtain ⟨r, hr, h1⟩ := hA _ hU k hk
  refine hB' r hr (h1.mono (sdiff_subset_sdiff_right ?_))
  refine subset_trans ?_ (subset_iUnion _ (ULift.up r))
  simp [hr]

/-- The transfinite construction in Section 6. At step `i` one uses row bounds `R i` that are
valid after the deletion of fewer than `ν i` points. -/
theorem exists_family_steps [Nonempty S] (hμ : ℵ₀ ≤ thickNumber S) {A : Set S} {τ : Cardinal.{u}}
    (ν : τ.ord.ToType → Cardinal.{u}) (R : τ.ord.ToType → ℕ → ℕ)
    (hν : ∀ i, max #(Iio i) (thickNumber S) < ν i)
    (hR : ∀ i k, 1 ≤ k → 1 ≤ R i k ∧ ∀ B : Set S, #B < ν i → RowBound (A \ B) k (R i k)) :
    ∃ F : τ.ord.ToType → Set S, (∀ i, F i ⊆ A ∧ IsCR (F i) ∧
      ∀ k, 1 ≤ k → RowBound (F i) k (R i k)) ∧ Pairwise fun i j => Disjoint (F i) (F j) := by
  obtain ⟨F, h1, h2⟩ := greedy (I := τ.ord.ToType)
    (fun i W => W ⊆ A ∧ #W ≤ thickNumber S ∧ ∀ k, 1 ≤ k → RowBound W k (R i k))
    (fun i B => #B < ν i)
    (fun i W hW => (mk_biUnion_le_of_le (hμ.trans (le_max_right _ _)) _ _ (le_max_left _ _)
      fun j hj => (hW j hj).2.1.trans (le_max_right _ _)).trans_lt (hν i))
    (fun i B hB => by
      obtain ⟨W, a, b, c⟩ := exists_small_subset hμ (R i) fun k hk => (hR i k hk).2 B hB
      exact ⟨W, ⟨a.trans sdiff_subset, b, c⟩, disjoint_left.2 fun x hx => (a hx).2⟩)
  exact ⟨F, fun i => ⟨(h1 i).1, fun k hk => ⟨_, (hR i k hk).1, (h1 i).2.2 k hk⟩, (h1 i).2.2⟩, h2⟩

/-- Section 6 with common row bounds: this covers every optimum `τ` except those above `μ` of
countable cofinality. -/
theorem exists_family_common_bounds [Nonempty S] (hμ : ℵ₀ ≤ thickNumber S) {A : Set S}
    (hA : IsCR A)
    (hτ : destructionNumber A = thickNumber S ∨ ℵ₀ < (destructionNumber A).ord.cof) :
    ∃ (𝒟 : Set (Set S)) (R : ℕ → ℕ), (∀ k, 1 ≤ k → 1 ≤ R k) ∧
      DisjointFamily (fun D => IsCR D ∧ ∀ k, 1 ≤ k → RowBound D k (R k)) A 𝒟 ∧
      #𝒟 = destructionNumber A := by
  rcases (thickNumber_le_destructionNumber hμ hA).eq_or_lt with h | h
  · obtain ⟨R, hR⟩ := hA.exists_bounds
    obtain ⟨𝒟, h1, hc⟩ := exists_family_thickNumber hμ (A := A)
      (fun k => R (k + k)) (fun k hk => (hR _ (by omega)).1) (fun k hk => (hR _ (by omega)).2)
    exact ⟨𝒟, _, fun k hk => (hR (k + k) (by omega)).1, h1, hc.trans h⟩
  · have hcof := hτ.resolve_left h.ne'
    choose! R hR using fun k (hk : 1 ≤ k) =>
      exists_uniform_bound (A := A) hcof (fun B hB => isCR_sdiff_of_lt hB) hk
    obtain ⟨F, h1, h2⟩ := exists_family_steps hμ (A := A) (τ := destructionNumber A)
      (fun _ => destructionNumber A) (fun _ => R) (fun i => max_lt (by
        have := Cardinal.mk_Iio_lt i (by rw [mk_ord_toType, Ordinal.type_toType])
        rwa [mk_ord_toType] at this) h) fun _ => hR
    have := DisjointFamily.of_index
      (P := fun D : Set S => IsCR D ∧ ∀ k, 1 ≤ k → RowBound D k (R k)) F h1
      (fun i => (h1 i).2.1.nonempty) h2
    exact ⟨_, R, fun k hk => (hR k hk).1, this.1, this.2.trans (mk_ord_toType _)⟩

/-- For infinite `μ` the optimum is attained, whatever its cofinality. -/
theorem exists_family_destructionNumber [Nonempty S] (hμ : ℵ₀ ≤ thickNumber S) {A : Set S}
    (hA : IsCR A) : ∃ 𝒟, DisjointFamily IsCR A 𝒟 ∧ #𝒟 = destructionNumber A := by
  rcases (thickNumber_le_destructionNumber hμ hA).eq_or_lt with h | h
  · obtain ⟨𝒟, h1, hc⟩ := hA.exists_family_thickNumber hμ
    exact ⟨𝒟, h1, hc.trans h⟩
  · have hlt : ∀ i : (destructionNumber A).ord.ToType,
        max #(Iio i) (thickNumber S) < destructionNumber A := fun i => max_lt (by
      have := Cardinal.mk_Iio_lt i (by rw [mk_ord_toType, Ordinal.type_toType])
      rwa [mk_ord_toType] at this) h
    have hbound : ∀ (i : (destructionNumber A).ord.ToType) (k : ℕ), 1 ≤ k → ∃ R, 1 ≤ R ∧
        ∀ B : Set S, #B < Order.succ (max #(Iio i) (thickNumber S)) → RowBound (A \ B) k R :=
      fun i k hk => by
        have hreg := isRegular_succ (hμ.trans (le_max_right #(Iio i) _))
        refine exists_uniform_bound ?_ (fun B hB => isCR_sdiff_of_lt
          ((Order.lt_succ_iff.1 hB).trans_lt (hlt i))) hk
        rw [hreg.cof_ord]
        exact Order.lt_succ_iff.2 (hμ.trans (le_max_right _ _))
    choose! R hR using hbound
    obtain ⟨F, h1, h2⟩ := exists_family_steps hμ (A := A) (τ := destructionNumber A)
      (fun i => Order.succ (max #(Iio i) (thickNumber S))) R (fun i => Order.lt_succ _) hR
    have := DisjointFamily.of_index (P := IsCR) F (fun i => ⟨(h1 i).1, (h1 i).2.1⟩)
      (fun i => (h1 i).2.1.nonempty) h2
    exact ⟨_, this.1, this.2.trans (mk_ord_toType _)⟩

/-! ### Almost disjoint families -/

/-- Section 4: almost disjoint families of CR subsets when `μ` is infinite. -/
theorem IsCR.exists_adFamily [Nonempty S] (hμ : ℵ₀ ≤ thickNumber S) {A : Set S} (hA : IsCR A)
    {𝒴 : Set (Set S)} (h𝒴 : AlmostDisjointFamily A 𝒴) :
    ∃ 𝒜, AlmostDisjointFamily A 𝒜 ∧ (∀ D ∈ 𝒜, IsCR D) ∧ #𝒜 = #𝒴 := by
  obtain ⟨R, hR⟩ := hA.exists_bounds
  rcases (hA.thickNumber_le_mk hμ).eq_or_lt with h | h
  · obtain ⟨W, h1, h2, h3⟩ := exists_grid hμ (Ξ := A) h.symm (A := A) (fun k => R (k + k))
      fun k hk => (hR _ (by omega)).2
    have : Infinite A := infinite_iff.2 (h ▸ hμ)
    exact SplittingRichSets.exists_adFamily IsCR A rfl W h1 h2
      (fun f k hk => ⟨_, (hR (k + k) (by omega)).1, h3 f k hk⟩) h𝒴
  · obtain ⟨E, hE, hc, hE'⟩ := exists_small_subset hμ R fun k hk => (hR k hk).2
    obtain ⟨𝒜, a, b, c⟩ := h𝒴.adjoin (hμ.trans h.le) hE (hc.trans_lt h)
    exact ⟨𝒜, a, fun D hD => IsCR.mono (b D hD) fun k hk => ⟨_, (hR k hk).1, hE' k hk⟩, c⟩

end SplittingRichSets
