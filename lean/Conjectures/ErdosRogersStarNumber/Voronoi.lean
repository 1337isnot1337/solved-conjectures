import Conjectures.ErdosRogersStarNumber.Packing

/-!
# Lattice Voronoi cells

The faces of the Voronoi cell of a lattice are described by the lattice vectors whose inequality is
tight. Facets come from lattice vectors, and the vector that pairs two facets of a face is a
lattice vector.
-/

open Set Metric Topology Filter

namespace ErdosRogersStarNumber

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The Voronoi cell of a lattice about the origin. -/
def voronoiCell (Λ : Submodule ℤ E) : Set E := {z | ∀ t ∈ Λ, 2 * inner ℝ t z ≤ inner ℝ t t}

/-- The lattice vector `t` gives equality at `z`, so that `z` is as close to `t` as to zero. -/
def Tight (Λ : Submodule ℤ E) (z t : E) : Prop := t ∈ Λ ∧ 2 * inner ℝ t z = inner ℝ t t

variable {Λ : Submodule ℤ E} {z t s : E}

theorem tight_zero (z : E) : Tight Λ z 0 := ⟨Λ.zero_mem, by simp⟩

theorem voronoi_neg (h : z ∈ voronoiCell Λ) : -z ∈ voronoiCell Λ := by
  intro t ht
  have := h (-t) (Λ.neg_mem ht)
  rw [inner_neg_left, inner_neg_neg] at this
  rwa [inner_neg_right]

theorem Tight.mem_face (hz : z ∈ voronoiCell Λ) (h : Tight Λ z t) :
    z ∈ face (voronoiCell Λ) t :=
  ⟨hz, fun q hq => by have := hq t h.1; have := h.2; linarith⟩

/-- The sum of two tight vectors is tight exactly when they are orthogonal. -/
theorem Tight.add_iff (hs : Tight Λ z s) (ht : Tight Λ z t) :
    Tight Λ z (s + t) ↔ inner ℝ s t = 0 := by
  have h1 := hs.2
  have h2 := ht.2
  have h3 := real_inner_comm s t
  simp only [Tight, inner_add_left, inner_add_right]
  constructor
  · rintro ⟨-, h⟩; linarith
  · intro h; exact ⟨Λ.add_mem hs.1 ht.1, by linarith⟩

theorem Tight.inner_nonneg (hz : z ∈ voronoiCell Λ) (hs : Tight Λ z s) (ht : Tight Λ z t) :
    0 ≤ inner ℝ s t := by
  have h1 := hs.2
  have h2 := ht.2
  have h3 := real_inner_comm s t
  have h := hz _ (Λ.add_mem hs.1 ht.1)
  simp only [inner_add_left, inner_add_right] at h
  linarith

/-- The difference of two tight vectors is tight exactly when the triangle has a right angle. -/
theorem Tight.sub_iff (hs : Tight Λ z s) (ht : Tight Λ z t) :
    Tight Λ z (s - t) ↔ inner ℝ s t = inner ℝ t t := by
  have h1 := hs.2
  have h2 := ht.2
  have h3 := real_inner_comm s t
  simp only [Tight, inner_sub_left, inner_sub_right]
  constructor
  · rintro ⟨-, h⟩; linarith
  · intro h; exact ⟨Λ.sub_mem hs.1 ht.1, by linarith⟩

/-- Moving by a tight vector gives another point of the cell. -/
theorem Tight.sub_mem (hz : z ∈ voronoiCell Λ) (ht : Tight Λ z t) : z - t ∈ voronoiCell Λ := by
  intro s hs
  have h := hz _ (Λ.add_mem hs ht.1)
  have h2 := ht.2
  have h3 := real_inner_comm s t
  simp only [inner_add_left, inner_add_right, inner_sub_right] at h ⊢
  linarith

/-- The tight vectors after moving by a tight vector. -/
theorem Tight.sub_right_iff (ht : Tight Λ z t) : Tight Λ (z - t) s ↔ Tight Λ z (s + t) := by
  have h2 := ht.2
  have h3 := real_inner_comm s t
  simp only [Tight, inner_add_left, inner_add_right, inner_sub_right]
  have h4 : s ∈ Λ ↔ s + t ∈ Λ :=
    ⟨fun h => Λ.add_mem h ht.1, fun h => by simpa using Λ.sub_mem h ht.1⟩
  rw [h4]
  refine and_congr_right fun _ => ⟨fun h => by linarith, fun h => by linarith⟩

/-- Tightness along a set where the linear form is constant. -/
theorem Tight.of_eq (h : Tight Λ z t) {z' : E} (he : inner ℝ t z' = inner ℝ t z) :
    Tight Λ z' t := ⟨h.1, by rw [he]; exact h.2⟩

/-- The face with a tight normal consists of the points where the normal is tight. -/
theorem Tight.mem_face_iff (hz : z ∈ voronoiCell Λ) (h : Tight Λ z t) {q : E}
    (hq : q ∈ voronoiCell Λ) : q ∈ face (voronoiCell Λ) t ↔ Tight Λ q t :=
  ⟨fun h1 => h.of_eq (inner_eq_of_mem_face h1 (h.mem_face hz)), fun h1 => h1.mem_face hq⟩

variable [FiniteDimensional ℝ E] [DiscreteTopology Λ]

/-- Only the tight inequalities matter for small displacements. -/
theorem voronoi_near (hz : z ∈ voronoiCell Λ) :
    ∀ᶠ u in 𝓝 (0 : E), (∀ t, Tight Λ z t → inner ℝ t u ≤ 0) → z + u ∈ voronoiCell Λ := by
  set R := 2 * (‖z‖ + 1) with hR
  have hfin : ((Λ : Set E) ∩ closedBall 0 R).Finite := by
    have : DiscreteTopology Λ.toAddSubgroup := inferInstanceAs (DiscreteTopology Λ)
    have hcl : IsClosed (Λ : Set E) :=
      AddSubgroup.isClosed_of_discreteTopology (G := E) (U := Λ.toAddSubgroup)
    rw [inter_comm]
    exact Metric.finite_isBounded_inter_isClosed DiscreteTopology.isDiscrete isBounded_closedBall hcl
  have h1 : ∀ᶠ u in 𝓝 (0 : E), ∀ t ∈ (Λ : Set E) ∩ closedBall 0 R, ¬ Tight Λ z t →
      2 * inner ℝ t (z + u) ≤ inner ℝ t t := by
    refine (hfin.eventually_all).2 fun t ht => ?_
    by_cases htt : Tight Λ z t
    · exact Eventually.of_forall fun _ h => absurd htt h
    have hlt : 2 * inner ℝ t z < inner ℝ t t :=
      lt_of_le_of_ne (hz t ht.1) fun h => htt ⟨ht.1, h⟩
    have h2 : Tendsto (fun u : E => 2 * inner ℝ t (z + u)) (𝓝 0) (𝓝 (2 * inner ℝ t z)) :=
      (by fun_prop : Continuous fun u : E => 2 * inner ℝ t (z + u)).tendsto' _ _ (by simp)
    filter_upwards [h2.eventually (gt_mem_nhds hlt)] with u hu _ using hu.le
  filter_upwards [h1, ball_mem_nhds (0 : E) one_pos] with u hu hu1 htight t ht
  by_cases htR : ‖t‖ ≤ R
  · by_cases htt : Tight Λ z t
    · have := htight t htt
      have := htt.2
      rw [inner_add_right]; linarith
    · exact hu t ⟨ht, by rwa [mem_closedBall, dist_zero_right]⟩ htt
  · push Not at htR
    have h2 : ‖z + u‖ ≤ ‖z‖ + 1 :=
      (norm_add_le _ _).trans (by have := mem_ball_zero_iff.1 hu1; linarith)
    have h3 := real_inner_le_norm t (z + u)
    rw [real_inner_self_eq_norm_sq]
    nlinarith [norm_nonneg t, norm_nonneg (z + u)]

/-- Every facet of the cell comes from a lattice vector. -/
theorem voronoi_facet {β : E} (hβ : β ≠ 0)
    (h : IsFacet (voronoiCell Λ) β) : ∃ t ∈ Λ, t ≠ 0 ∧ (∃ l : ℝ, 0 < l ∧ t = l • β) ∧
      ∀ q ∈ voronoiCell Λ, (q ∈ face (voronoiCell Λ) β ↔ Tight Λ q t) := by
  obtain ⟨r, hr⟩ := h
  have hrβ := hr.mem
  have hββ : 0 < inner ℝ β β := real_inner_self_pos.2 hβ
  obtain ⟨t, ht, ht0⟩ : ∃ t, Tight Λ r t ∧ 0 < inner ℝ t β := by
    by_contra hcon
    push Not at hcon
    have h1 : Tendsto (fun c : ℝ => c • β) (𝓝[>] 0) (𝓝 0) :=
      ((by fun_prop : Continuous fun c : ℝ => c • β).tendsto' 0 0 (zero_smul _ _)).mono_left
        nhdsWithin_le_nhds
    obtain ⟨c, hc, hc0⟩ := ((h1.eventually (voronoi_near hrβ.1)).and self_mem_nhdsWithin).exists
    have hc0 : 0 < c := hc0
    have h2 := hrβ.2 _ (hc fun t ht => by
      rw [real_inner_smul_right]
      exact mul_nonpos_of_nonneg_of_nonpos hc0.le (hcon t ht))
    rw [inner_add_right, real_inner_smul_right] at h2
    nlinarith
  have htf := ht.mem_face hrβ.1
  have hperp : ∀ w ∈ (ℝ ∙ β)ᗮ, inner ℝ t w = 0 := fun w hw =>
    hr.inner_eq_zero (fun g hg => htf.2 g hg.1) hw
  set l := inner ℝ t β / inner ℝ β β with hl
  have hl0 : 0 < l := div_pos ht0 hββ
  have htl : t = l • β := by
    have h1 : t - l • β ∈ (ℝ ∙ β)ᗮ := by
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right,
        real_inner_smul_right, hl, div_mul_cancel₀ _ hββ.ne', real_inner_comm, sub_self]
    have h2 : inner ℝ (t - l • β) (t - l • β) = 0 := by
      rw [inner_sub_left, hperp _ h1, real_inner_smul_left,
        Submodule.mem_orthogonal_singleton_iff_inner_right.1 h1, mul_zero, sub_zero]
    exact sub_eq_zero.1 (inner_self_eq_zero.1 h2)
  refine ⟨t, ht.1, fun h0 => by simp [h0] at ht0, ⟨l, hl0, htl⟩, fun q hq => ?_⟩
  constructor
  · intro hqβ
    refine ht.of_eq ?_
    rw [htl, real_inner_smul_left, real_inner_smul_left, inner_eq_of_mem_face hqβ hrβ]
  · intro hqt
    refine mem_face_of_eq hrβ hq ?_
    have h1 := inner_eq_of_mem_face (hqt.mem_face hq) htf
    rw [htl, real_inner_smul_left, real_inner_smul_left] at h1
    exact mul_left_cancel₀ hl0.ne' h1

omit [FiniteDimensional ℝ E] in
/-- A compact set determines the vector by which it was translated. -/
theorem translate_unique {A B : Set E} (hB : IsCompact B) (hne : B.Nonempty) {t t' : E}
    (h : ∀ u, u ∈ A ↔ u + t ∈ B) (h' : ∀ u, u ∈ A ↔ u + t' ∈ B) : t = t' := by
  obtain ⟨b, hb⟩ := exists_mem_face hB hne (t' - t)
  have h1 : b - t + t' ∈ B := (h' _).1 ((h _).2 (by rw [sub_add_cancel]; exact hb.1))
  have h2 := hb.2 _ h1
  rw [show b - t + t' = b + (t' - t) by abel, inner_add_right] at h2
  have h3 : inner ℝ (t' - t) (t' - t) = 0 := le_antisymm (by linarith) real_inner_self_nonneg
  exact (sub_eq_zero.1 (inner_self_eq_zero.1 h3)).symm

/-- In a Voronoi cell the vector that pairs two facets of an exposed face is a lattice vector, and
it is tight exactly along the first facet. -/
theorem Paired.lattice (hK : IsCompact (voronoiCell Λ))
    {φ n β : E} (h : Paired (voronoiCell Λ) φ n β t) : t ∈ Λ ∧ t ≠ 0 ∧
      ∀ q ∈ face (voronoiCell Λ) φ,
        (q ∈ face (face (voronoiCell Λ) φ) n ↔ Tight Λ q t) := by
  obtain ⟨t', ht', ht0, ⟨l, hl0, hl⟩, htight⟩ := voronoi_facet h.ne_zero h.isFacet
  have hBne := exists_mem_face hK ⟨0, fun t _ => by simp⟩ β
  have hB : IsCompact (face (voronoiCell Λ) β) :=
    hK.of_isClosed_subset (face_isClosed hK.isClosed β) (face_subset _ _)
  have h1 : t = t' := by
    refine translate_unique hB hBne h.translate fun u => ?_
    rw [TileBody.mem_face_neg fun _ => voronoi_neg]
    constructor
    · intro hu
      have h2 := (htight _ hu.1).1 hu
      have h3 := voronoi_neg (h2.sub_mem hu.1)
      rw [show -(-u - t') = u + t' by abel] at h3
      refine (htight _ h3).2 ⟨ht', ?_⟩
      have h4 := h2.2
      rw [inner_neg_right] at h4
      rw [inner_add_right]; linarith
    · intro hu
      have h2 := (htight _ hu.1).1 hu
      have h3 := voronoi_neg (h2.sub_mem hu.1)
      rw [add_sub_cancel_right] at h3
      refine (htight _ h3).2 ⟨ht', ?_⟩
      have h4 := h2.2
      rw [inner_add_right] at h4
      rw [inner_neg_right]; linarith
  subst h1
  refine ⟨ht', ht0, fun q hq => ?_⟩
  rw [h.face_eq, mem_inter_iff, htight q hq.1]
  exact and_iff_right hq

end ErdosRogersStarNumber
