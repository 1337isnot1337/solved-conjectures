import Conjectures.ErdosRogersStarNumber.Brick
import Conjectures.ErdosRogersStarNumber.FiveDim

/-!
# Tilings by translates in dimensions through five

The multiplicity theorem and the star bound for tilings by translates of a convex body, from two
published theorems that appear as named hypotheses: the necessary conditions of Minkowski, Venkov
and McMullen, and Garber's five-dimensional case of the Voronoi conjecture.
-/

open Set Metric Topology MeasureTheory Filter Pointwise

namespace ErdosRogersStarNumber

/-- The tiles `K + x`, `x ∈ X`, meet face to face: two tiles are disjoint or meet in a common
exposed face. The functional zero exposes the whole tile. -/
def FaceToFace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (K X : Set E) : Prop :=
  ∀ x ∈ X, ∀ y ∈ X, tileAt K x ∩ tileAt K y = ∅ ∨
    ∃ n, tileAt K x ∩ tileAt K y = face (tileAt K x) n

/-- **The theorem of Minkowski, Venkov and McMullen**, in the direction that is used. If translates
of a convex body tile Euclidean space, not necessarily face to face, then the body is a centrally
symmetric polytope with centrally symmetric facets, and it also has a face-to-face lattice tiling.
The published theorem also describes the belts of the polytope and has a converse; neither is used.
This statement is assumed here, not proved. -/
def MinkowskiVenkovMcMullen : Prop :=
  ∀ (d : ℕ), 1 ≤ d → ∀ K X : Set (EuclideanSpace ℝ (Fin d)), IsTranslativeTiling K X →
    IsPolytope K ∧ (∃ c, ∀ x ∈ K, (2 : ℝ) • c - x ∈ K) ∧
    (∀ β, β ≠ 0 → IsFacet K β → ∃ c, ∀ x ∈ face K β, (2 : ℝ) • c - x ∈ face K β) ∧
    ∃ (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))) (_ : DiscreteTopology Λ), IsZLattice ℝ Λ ∧
      IsTranslativeTiling K (Λ : Set (EuclideanSpace ℝ (Fin d))) ∧
      FaceToFace K (Λ : Set (EuclideanSpace ℝ (Fin d)))

/-- **Garber's theorem**, the Voronoi conjecture in dimension five: a convex body that tiles
five-dimensional space face to face by translates is affinely equivalent to the Voronoi cell of a
lattice. This published theorem is assumed here, not proved. -/
def GarberVoronoiFive : Prop :=
  ∀ K X : Set (EuclideanSpace ℝ (Fin 5)), IsTranslativeTiling K X → FaceToFace K X →
    ∃ (A : EuclideanSpace ℝ (Fin 5) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 5))
      (Λ : Submodule ℤ (EuclideanSpace ℝ (Fin 5))) (_ : DiscreteTopology Λ),
      IsZLattice ℝ Λ ∧ A '' K = voronoiCell Λ

section Linear

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem tileAt_image (L : E ≃L[ℝ] E) (K : Set E) (x : E) :
    tileAt (L '' K) (L x) = L '' tileAt K x := by
  unfold tileAt
  rw [image_image, image_image]
  exact image_congr fun u _ => (map_add L u x).symm

theorem IsTranslativeTiling.image {K X : Set E} (h : IsTranslativeTiling K X) (L : E ≃L[ℝ] E) :
    IsTranslativeTiling (L '' K) (L '' X) where
  isCompact := h.isCompact.image L.continuous
  convex := h.convex.linear_image L.toLinearEquiv.toLinearMap
  nonempty_interior := by
    have := L.toHomeomorph.image_interior K
    change (interior (L.toHomeomorph '' K)).Nonempty
    rw [← this]; exact h.nonempty_interior.image _
  cover z := by
    obtain ⟨x, hx, hz⟩ := h.cover (L.symm z)
    exact ⟨L x, mem_image_of_mem L hx, by
      rw [tileAt_image]; exact ⟨_, hz, L.apply_symm_apply z⟩⟩
  disjoint := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
    rw [tileAt_image, tileAt_image]
    change Disjoint (interior (L.toHomeomorph '' _)) (interior (L.toHomeomorph '' _))
    rw [← L.toHomeomorph.image_interior, ← L.toHomeomorph.image_interior]
    exact (disjoint_image_iff L.injective).2 (h.disjoint x hx y hy fun h => hxy (by rw [h]))

/-- Multiplicity does not depend on the linear coordinates. -/
theorem HasMultiplicity.of_image [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {K X : Set E} {m : ℕ} (L : E ≃L[ℝ] E) (h : HasMultiplicity (L '' K) (L '' X) m) :
    HasMultiplicity K X m := by
  have h1 : QuasiMeasurePreserving L (volume : Measure E) volume :=
    Measure.LinearMap.quasiMeasurePreserving volume (f := L.toLinearEquiv.toLinearMap)
      (LinearEquiv.isUnit_det' L.toLinearEquiv).ne_zero
  filter_upwards [h1.ae h] with z hz
  rw [← hz, ← L.injective.encard_image]
  congr 1
  ext y
  have hs : (m : ℝ) • (L '' K) = L '' ((m : ℝ) • K) := (image_smul_set L _ _).symm
  constructor
  · rintro ⟨x, ⟨hx, hzx⟩, rfl⟩
    exact ⟨mem_image_of_mem L hx, by rw [hs, tileAt_image]; exact mem_image_of_mem L hzx⟩
  · rintro ⟨⟨x, hx, rfl⟩, hzx⟩
    rw [hs, tileAt_image, L.injective.mem_set_image] at hzx
    exact ⟨x, ⟨hx, hzx⟩, rfl⟩

end Linear

section Main

variable {d : ℕ} {K X : Set (EuclideanSpace ℝ (Fin d))}

/-- A tile that is centered at the origin satisfies the conditions used for the face equations. -/
theorem MinkowskiVenkovMcMullen.tileBody (hM : MinkowskiVenkovMcMullen) (hd : 1 ≤ d)
    (h : IsTranslativeTiling K X) (hsym : ∀ x ∈ K, -x ∈ K) : TileBody K where
  isPolytope := (hM d hd K X h).1
  nonempty_interior := h.nonempty_interior
  neg := hsym
  facet_symmetric := (hM d hd K X h).2.2.1

/-- **Multiplicity in dimensions through four.** -/
theorem translates_multiplicity_four (hM : MinkowskiVenkovMcMullen) (hd : 1 ≤ d) (hd4 : d ≤ 4)
    (h : IsTranslativeTiling K X) {m : ℕ} (hm : 0 < m) : HasMultiplicity K X m := by
  obtain ⟨c, hc⟩ := (hM d hd K X h).2.1
  have h1 := h.recenter (-c)
  have hsym : ∀ u ∈ tileAt K (-c), -u ∈ tileAt K (-c) := by
    intro u hu
    rw [mem_tileAt] at hu ⊢
    convert hc _ hu using 1
    module
  have h2 := (multiplicity_of_finrank_le_four (hM.tileBody hd h1 hsym) h1
    (by rwa [finrank_euclideanSpace_fin]) hm).recenter c
  have h3 : tileAt (tileAt K (-c)) c = K := by
    ext z; rw [mem_tileAt, mem_tileAt, sub_neg_eq_add, sub_add_cancel]
  rwa [h3] at h2

/-- **Multiplicity in dimension five.** -/
theorem translates_multiplicity_five (hM : MinkowskiVenkovMcMullen) (hG : GarberVoronoiFive)
    {K X : Set (EuclideanSpace ℝ (Fin 5))} (h : IsTranslativeTiling K X) {m : ℕ} (hm : 0 < m) :
    HasMultiplicity K X m := by
  obtain ⟨Λ₀, _, -, hΛ₀, hface⟩ := (hM 5 (by norm_num) K X h).2.2.2
  obtain ⟨A, Λ, _, -, hA⟩ := hG K _ hΛ₀ hface
  set L : EuclideanSpace ℝ (Fin 5) ≃L[ℝ] EuclideanSpace ℝ (Fin 5) :=
    A.linear.toContinuousLinearEquiv
  have hAL : ∀ x, A x = L x + A 0 := fun x => by
    have := A.map_vadd 0 x
    rwa [vadd_eq_add, vadd_eq_add, add_zero] at this
  have h1 : tileAt (L '' K) (A 0) = voronoiCell Λ := by
    rw [← hA, tileAt, image_image]
    exact image_congr fun x _ => (hAL x).symm
  have h2 := (h.image L).recenter (A 0)
  rw [h1] at h2
  have h3 := (multiplicity_voronoi_five (hM.tileBody (by norm_num) h2 fun _ => voronoi_neg) h2
    (finrank_euclideanSpace_fin) hm).recenter (-A 0)
  have h4 : tileAt (voronoiCell Λ) (-A 0) = L '' K := by
    rw [← h1]
    ext z; rw [mem_tileAt, mem_tileAt, sub_neg_eq_add, add_sub_cancel_right]
  rw [h4] at h3
  exact h3.of_image L

/-- **The multiplicity theorem.** Let translates of a convex body tile Euclidean space of dimension
`1 ≤ d ≤ 5`, not necessarily face to face or periodically. For every positive integer `m`, almost
every point belongs to exactly `m ^ d` of the bodies `m K + x`. The two published theorems about
the shape of the body are hypotheses. -/
theorem translates_multiplicity (hM : MinkowskiVenkovMcMullen) (hG : GarberVoronoiFive)
    (hd : 1 ≤ d) (hd5 : d ≤ 5) (h : IsTranslativeTiling K X) {m : ℕ} (hm : 0 < m) :
    HasMultiplicity K X m := by
  rcases hd5.eq_or_lt with rfl | hlt
  · exact translates_multiplicity_five hM hG h hm
  · exact translates_multiplicity_four hM hd (by omega) h hm

/-- **The star theorem.** In such a tiling every tile meets at least `2 ^ (d + 1) - 1` tiles, itself
included, and at most `2 (2 ^ d - 1)` other tiles in codimension one. Equality in either bound
holds exactly when every contact with another tile has codimension one. -/
theorem translates_contacts (hM : MinkowskiVenkovMcMullen) (hG : GarberVoronoiFive) (hd : 1 ≤ d)
    (hd5 : d ≤ 5) (h : IsTranslativeTiling K X) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    ContactBounds K X x :=
  .of_multiplicity h (hM d hd K X h).2.1 (translates_multiplicity hM hG hd hd5 h two_pos) hx

/-- Through dimension four the star theorem does not need Garber's theorem. -/
theorem translates_contacts_four (hM : MinkowskiVenkovMcMullen) (hd : 1 ≤ d) (hd4 : d ≤ 4)
    (h : IsTranslativeTiling K X) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ X) :
    ContactBounds K X x :=
  .of_multiplicity h (hM d hd K X h).2.1 (translates_multiplicity_four hM hd hd4 h two_pos) hx

/-- In dimension five every tile meets at least 63 tiles, itself included. -/
theorem translates_star_five (hM : MinkowskiVenkovMcMullen) (hG : GarberVoronoiFive)
    {K X : Set (EuclideanSpace ℝ (Fin 5))} (h : IsTranslativeTiling K X)
    {x : EuclideanSpace ℝ (Fin 5)} (hx : x ∈ X) : 63 ≤ (starVectors K X x).encard := by
  obtain ⟨s, H, hs, -, -, hle, -⟩ := translates_contacts hM hG (by norm_num) le_rfl h hx
  rw [finrank_euclideanSpace_fin] at hle
  rw [hs]
  exact_mod_cast hle

end Main

end ErdosRogersStarNumber
