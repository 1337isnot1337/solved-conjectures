import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Set.Card

/-!
# Periodic convex tilings and the star number

Definitions used by the whole development, with the facts about periodic locally finite tilings
that do not depend on a particular construction.

* `IsConvexTiling T` : `T` is a locally finite periodic tiling by full-dimensional convex
  polytopes of uniformly bounded diameter.
* `star T C` : the number of members of `T` that meet `C`; a common boundary point suffices.
* `starNumber T` : the supremum of `star T C` over the members `C` of `T`.
-/

open Set Metric Topology Pointwise

namespace ErdosRogersStarNumber

section Defs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A convex polytope: the convex hull of a finite set. -/
def IsPolytope (C : Set E) : Prop := ∃ s : Set E, s.Finite ∧ C = convexHull ℝ s

/-- The number of members of `T` that meet `C`. If `C` is a nonempty member, it counts itself. -/
noncomputable def star (T : Set (Set E)) (C : Set E) : ℕ∞ :=
  {D ∈ T | (C ∩ D).Nonempty}.encard

/-- The star number of a family: the supremum of the star sizes of its members. -/
noncomputable def starNumber (T : Set (Set E)) : ℕ∞ := ⨆ C ∈ T, star T C

/-- A periodic locally finite tiling by full-dimensional convex polytopes of uniformly bounded
diameter. The tiling need not be face to face. -/
structure IsConvexTiling (T : Set (Set E)) : Prop where
  polytope : ∀ C ∈ T, IsPolytope C
  nonempty_interior : ∀ C ∈ T, (interior C).Nonempty
  cover : ⋃₀ T = univ
  interiors_disjoint : T.PairwiseDisjoint interior
  locallyFinite : ∀ K : Set E, IsCompact K → {C ∈ T | (K ∩ C).Nonempty}.Finite
  bounded : ∃ R : ℝ, ∀ C ∈ T, ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ R
  periodic : ∃ Λ : Submodule ℤ E, ∃ _ : DiscreteTopology Λ, IsZLattice ℝ Λ ∧
    ∀ v ∈ Λ, ∀ C ∈ T, v +ᵥ C ∈ T

/-- Every member of the family is centrally symmetric about some point. -/
def AllSymmetric (T : Set (Set E)) : Prop :=
  ∀ C ∈ T, ∃ c : E, ∀ x ∈ C, (2 : ℝ) • c - x ∈ C

/-- Two members of the family are not congruent. -/
def HasNoncongruentTiles (T : Set (Set E)) : Prop :=
  ∃ C ∈ T, ∃ D ∈ T, ∀ f : E ≃ᵢ E, f '' C ≠ D

/-- Two members are told apart by a ball of radius at most `1/2` that fits in only one. -/
def HasDistinctInradii (T : Set (Set E)) : Prop :=
  ∃ C ∈ T, ∃ D ∈ T, ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 2 ∧ (∃ x, closedBall x ρ ⊆ C) ∧
    ∀ x, ¬ closedBall x ρ ⊆ D

omit [NormedSpace ℝ E] in
theorem HasDistinctInradii.noncongruent {T : Set (Set E)} (h : HasDistinctInradii T) :
    HasNoncongruentTiles T := by
  obtain ⟨C, hC, D, hD, ρ, _, _, ⟨x, hx⟩, hn⟩ := h
  refine ⟨C, hC, D, hD, fun f hf => hn (f x) ?_⟩
  rw [← f.image_closedBall, ← hf]
  exact image_mono hx

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem starNumber_le_iff {T : Set (Set E)} {N : ℕ∞} : starNumber T ≤ N ↔ ∀ C ∈ T, star T C ≤ N := by
  simp [starNumber]

end Defs

namespace IsConvexTiling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {T : Set (Set E)}

theorem isCompact (h : IsConvexTiling T) {C : Set E} (hC : C ∈ T) : IsCompact C := by
  obtain ⟨s, hs, rfl⟩ := h.polytope C hC
  exact hs.isCompact_convexHull ℝ

theorem isClosed (h : IsConvexTiling T) {C : Set E} (hC : C ∈ T) : IsClosed C :=
  (h.isCompact hC).isClosed

theorem convex (h : IsConvexTiling T) {C : Set E} (hC : C ∈ T) : Convex ℝ C := by
  obtain ⟨s, hs, rfl⟩ := h.polytope C hC
  exact convex_convexHull ℝ s

theorem nonempty (h : IsConvexTiling T) {C : Set E} (hC : C ∈ T) : C.Nonempty :=
  (h.nonempty_interior C hC).mono interior_subset

theorem exists_mem (h : IsConvexTiling T) (x : E) : ∃ C ∈ T, x ∈ C := by
  have : x ∈ ⋃₀ T := h.cover ▸ mem_univ x
  simpa using this

/-- Each star is finite. -/
theorem star_ne_top (h : IsConvexTiling T) {C : Set E} (hC : C ∈ T) : star T C ≠ ⊤ :=
  (h.locallyFinite C (h.isCompact hC)).encard_lt_top.ne

variable [FiniteDimensional ℝ E]

/-- A basis of periods. -/
theorem exists_basis (h : IsConvexTiling T) :
    ∃ b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E,
      ∀ v ∈ Submodule.span ℤ (range b), ∀ C ∈ T, v +ᵥ C ∈ T := by
  obtain ⟨Λ, hd, hz, hp⟩ := h.periodic
  have := ZLattice.module_free ℝ Λ
  have := ZLattice.module_finite ℝ Λ
  let b := (Module.finBasis ℤ Λ).ofZLatticeBasis ℝ Λ
  have hr : Module.finrank ℤ Λ = Module.finrank ℝ E := ZLattice.rank ℝ Λ
  refine ⟨b.reindex (finCongr hr), fun v hv C hC => hp v ?_ C hC⟩
  have h2 : range (b.reindex (finCongr hr)) = range b := by
    simp
  rw [h2] at hv
  exact (Module.Basis.ofZLatticeBasis_span ℝ (L := Λ) (Module.finBasis ℤ Λ)) ▸ hv

/-- There are finitely many tiles up to translation by the lattice of any basis of periods. -/
theorem finite_classes_of_basis (h : IsConvexTiling T) {κ : Type*} [Finite κ]
    (b : Module.Basis κ ℝ E) (hb : ∀ v ∈ Submodule.span ℤ (range b), ∀ C ∈ T, v +ᵥ C ∈ T) :
    ∃ S ⊆ T, S.Finite ∧ ∀ C ∈ T, ∃ D ∈ S, ∃ v ∈ Submodule.span ℤ (range b), C = v +ᵥ D := by
  have := Fintype.ofFinite κ
  have hK : IsCompact (closure (ZSpan.fundamentalDomain b)) :=
    (ZSpan.fundamentalDomain_isBounded b).isCompact_closure
  refine ⟨_, sep_subset _ _, h.locallyFinite _ hK, fun C hC => ?_⟩
  obtain ⟨x, hx⟩ := h.nonempty hC
  refine ⟨(-(ZSpan.floor b x : E)) +ᵥ C, ⟨hb _ (neg_mem (ZSpan.floor b x).2) C hC,
    ZSpan.fract b x, subset_closure (ZSpan.fract_mem_fundamentalDomain b x), ?_⟩,
    ZSpan.floor b x, (ZSpan.floor b x).2, ?_⟩
  · refine ⟨x, hx, ?_⟩
    simp [ZSpan.fract_apply, sub_eq_neg_add]
  · rw [vadd_vadd]; simp

/-- A periodic tiling has finitely many tiles up to translation. -/
theorem finite_translation_classes (h : IsConvexTiling T) :
    ∃ S ⊆ T, S.Finite ∧ ∀ C ∈ T, ∃ D ∈ S, ∃ v : E, C = v +ᵥ D := by
  obtain ⟨b, hb⟩ := h.exists_basis
  obtain ⟨S, h1, h2, h3⟩ := h.finite_classes_of_basis b hb
  refine ⟨S, h1, h2, fun C hC => ?_⟩
  obtain ⟨D, hD, v, _, hv⟩ := h3 C hC
  exact ⟨D, hD, v, hv⟩

/-- The inradii of a periodic tiling are bounded away from zero. -/
theorem exists_inradius (h : IsConvexTiling T) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ C ∈ T, ∃ x, closedBall x ρ ⊆ C := by
  obtain ⟨S, hST, hS, hcl⟩ := h.finite_translation_classes
  have h1 : ∃ ρ : ℝ, 0 < ρ ∧ ∀ C ∈ S, ∃ x, closedBall x ρ ⊆ C := by
    clear hcl
    induction S, hS using Set.Finite.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | @insert C S _ _ ih =>
      obtain ⟨ρ, hρ, hh⟩ := ih ((subset_insert _ _).trans hST)
      obtain ⟨x, hx⟩ := h.nonempty_interior C (hST (mem_insert _ _))
      obtain ⟨δ, hδ, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (mem_interior_iff_mem_nhds.1 hx)
      refine ⟨min ρ δ, lt_min hρ hδ, ?_⟩
      rintro D (rfl | hD)
      · exact ⟨x, (closedBall_subset_closedBall (min_le_right _ _)).trans hb⟩
      · obtain ⟨y, hy⟩ := hh D hD
        exact ⟨y, (closedBall_subset_closedBall (min_le_left _ _)).trans hy⟩
  obtain ⟨ρ, hρ, hh⟩ := h1
  refine ⟨ρ, hρ, fun C hC => ?_⟩
  obtain ⟨D, hD, v, rfl⟩ := hcl C hC
  obtain ⟨x, hx⟩ := hh D hD
  refine ⟨v +ᵥ x, ?_⟩
  have := vadd_set_mono (a := v) hx
  rwa [Metric.vadd_closedBall] at this

end IsConvexTiling

section Map

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {T : Set (Set E)}

/-- The image of a family under a linear isometry. -/
def mapFamily (e : E ≃ₗᵢ[ℝ] F) (T : Set (Set E)) : Set (Set F) := (fun C => e '' C) '' T

theorem IsPolytope.image {C : Set E} (h : IsPolytope C) (e : E →ₗ[ℝ] F) : IsPolytope (e '' C) := by
  obtain ⟨s, hs, rfl⟩ := h
  exact ⟨e '' s, hs.image _, (e.image_convexHull s)⟩

theorem mapFamily_isConvexTiling (e : E ≃ₗᵢ[ℝ] F) (h : IsConvexTiling T) :
    IsConvexTiling (mapFamily e T) where
  polytope := by
    rintro _ ⟨C, hC, rfl⟩
    exact (h.polytope C hC).image e.toLinearEquiv.toLinearMap
  nonempty_interior := by
    rintro _ ⟨C, hC, rfl⟩
    have := e.toHomeomorph.image_interior C
    exact this ▸ (h.nonempty_interior C hC).image _
  cover := by
    refine eq_univ_of_forall fun y => ?_
    obtain ⟨C, hC, hy⟩ := h.exists_mem (e.symm y)
    exact ⟨_, ⟨C, hC, rfl⟩, e.symm y, hy, by simp⟩
  interiors_disjoint := by
    rintro _ ⟨C, hC, rfl⟩ _ ⟨D, hD, rfl⟩ hne
    have h1 := e.toHomeomorph.image_interior C
    have h2 := e.toHomeomorph.image_interior D
    have hCD : C ≠ D := fun hh => hne (by rw [hh])
    have := h.interiors_disjoint hC hD hCD
    simp only [Function.onFun] at this ⊢
    change e '' interior C = interior (e '' C) at h1
    change e '' interior D = interior (e '' D) at h2
    rw [← h1, ← h2]
    exact (disjoint_image_iff e.injective).2 this
  locallyFinite := by
    intro K hK
    refine ((h.locallyFinite (e.symm '' K) (hK.image e.symm.continuous)).image
      (fun C => e '' C)).subset ?_
    rintro _ ⟨⟨C, hC, rfl⟩, y, hy, x, hx, rfl⟩
    exact ⟨C, ⟨hC, x, ⟨_, hy, by simp⟩, hx⟩, rfl⟩
  bounded := by
    obtain ⟨R, hR⟩ := h.bounded
    refine ⟨R, ?_⟩
    rintro _ ⟨C, hC, rfl⟩ _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    simpa using hR C hC x hx y hy
  periodic := by
    obtain ⟨Λ, hd, hz, hp⟩ := h.periodic
    refine ⟨ZLattice.comap ℝ Λ (e.symm.toContinuousLinearEquiv : F →ₗ[ℝ] E), inferInstance,
      inferInstance, ?_⟩
    rintro v hv _ ⟨C, hC, rfl⟩
    refine ⟨e.symm v +ᵥ C, hp _ hv C hC, ?_⟩
    ext y
    simp only [mem_image, mem_vadd_set, vadd_eq_add]
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨e x, ⟨x, hx, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, ⟨x, hx, rfl⟩, by simp⟩

theorem star_mapFamily (e : E ≃ₗᵢ[ℝ] F) (C : Set E) :
    star (mapFamily e T) (e '' C) = star T C := by
  have hinj : Function.Injective (fun C : Set E => e '' C) := e.injective.image_injective
  rw [star, star, ← hinj.encard_image]
  congr 1
  ext D
  constructor
  · rintro ⟨⟨D, hD, rfl⟩, h⟩
    refine ⟨D, ⟨hD, ?_⟩, rfl⟩
    change (e '' C ∩ e '' D).Nonempty at h
    rw [← image_inter e.injective] at h
    exact h.of_image
  · rintro ⟨D, ⟨hD, h⟩, rfl⟩
    refine ⟨⟨D, hD, rfl⟩, ?_⟩
    change (e '' C ∩ e '' D).Nonempty
    rw [← image_inter e.injective]
    exact h.image _

theorem starNumber_mapFamily (e : E ≃ₗᵢ[ℝ] F) : starNumber (mapFamily e T) = starNumber T := by
  simp only [starNumber, mapFamily, iSup_image]
  exact iSup_congr fun C => iSup_congr fun _ => star_mapFamily e C

theorem allSymmetric_mapFamily (e : E ≃ₗᵢ[ℝ] F) (h : AllSymmetric T) :
    AllSymmetric (mapFamily e T) := by
  rintro _ ⟨C, hC, rfl⟩
  obtain ⟨c, hc⟩ := h C hC
  refine ⟨e c, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact ⟨_, hc x hx, by simp⟩

theorem hasDistinctInradii_mapFamily (e : E ≃ₗᵢ[ℝ] F) (h : HasDistinctInradii T) :
    HasDistinctInradii (mapFamily e T) := by
  obtain ⟨C, hC, D, hD, ρ, h0, h1, ⟨x, hx⟩, hn⟩ := h
  refine ⟨_, ⟨C, hC, rfl⟩, _, ⟨D, hD, rfl⟩, ρ, h0, h1, ⟨e x, ?_⟩, fun y hy => hn (e.symm y) ?_⟩
  · change closedBall (e x) ρ ⊆ e '' C
    rw [← e.image_closedBall]
    exact image_mono hx
  · change closedBall y ρ ⊆ e '' D at hy
    intro z hz
    have : e z ∈ closedBall y ρ := by
      rw [mem_closedBall] at hz ⊢
      rwa [← e.symm.dist_map, e.symm_apply_apply]
    obtain ⟨w, hw, hwz⟩ := hy this
    rwa [← e.injective hwz]

end Map

end ErdosRogersStarNumber
