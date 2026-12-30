import Conjectures.ErdosRogersStarNumber.Packing

/-!
# Dimensions through four

Tiles that satisfy the classical necessary conditions for tiling by translates have multiplicity
`m ^ d` after dilation by `m` in dimensions `d ≤ 4`.
-/

open Set Metric Topology MeasureTheory Filter Pointwise

namespace ErdosRogersStarNumber

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A nonempty polytope in a line is a segment. -/
theorem exists_segment [FiniteDimensional ℝ E] {Q : Set E} (hQ : IsPolytope Q) (hne : Q.Nonempty)
    {W : Submodule ℝ E} (hW : InFlat Q W) (hdim : Module.finrank ℝ W ≤ 1) :
    ∃ a b, Q = segment ℝ a b := by
  obtain ⟨w, hw⟩ : ∃ w : E, ∀ v ∈ W, ∃ c : ℝ, v = c • w := by
    obtain ⟨w, hw⟩ := finrank_le_one_iff.1 hdim
    refine ⟨w, fun v hv => ?_⟩
    obtain ⟨c, hc⟩ := hw ⟨v, hv⟩
    exact ⟨c, by rw [← Submodule.coe_smul, hc]⟩
  obtain ⟨a, ha⟩ := exists_mem_face hQ.isCompact hne (-w)
  obtain ⟨b, hb⟩ := exists_mem_face hQ.isCompact hne w
  refine ⟨a, b, Subset.antisymm (fun q hq => ?_) (hQ.convex.segment_subset ha.1 hb.1)⟩
  obtain ⟨α, hα⟩ := hw _ (hW q hq a ha.1)
  obtain ⟨β, hβ⟩ := hw _ (hW b hb.1 a ha.1)
  have h1 := ha.2 q hq
  have h2 := hb.2 q hq
  rw [inner_neg_left, inner_neg_left, neg_le_neg_iff] at h1
  have hq' : q = a + α • w := by rw [← hα]; abel
  have hb' : b = a + β • w := by rw [← hβ]; abel
  by_cases hw0 : w = 0
  · rw [hq', hb', hw0]
    simp
  have hww : 0 < inner ℝ w w := real_inner_self_pos.2 hw0
  rw [hq', inner_add_right, real_inner_smul_right] at h1 h2
  rw [hb', inner_add_right, real_inner_smul_right] at h2
  have hα0 : 0 ≤ α := by
    by_contra h; nlinarith
  have hαβ : α ≤ β := by
    by_contra h; nlinarith
  rw [segment_eq_image']
  rcases hα0.eq_or_lt with h | h
  · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [hq', ← h]⟩
  · have hβ0 : 0 < β := h.trans_le hαβ
    refine ⟨α / β, ⟨by positivity, (div_le_one hβ0).2 hαβ⟩, ?_⟩
    change a + (α / β) • (b - a) = q
    rw [hβ, smul_smul, div_mul_cancel₀ _ hβ0.ne', ← hq']

theorem isZonotope_segment (a b : E) : IsZonotope (segment ℝ a b) :=
  ⟨1, fun _ => a, fun _ => b, by simp⟩

/-- In a symmetric set, opposite faces are reflections of each other. -/
theorem face_reflect {Q : Set E} {c : E} (hc : ∀ x ∈ Q, (2 : ℝ) • c - x ∈ Q) (n u : E) :
    u ∈ face Q (-n) ↔ (2 : ℝ) • c - u ∈ face Q n := by
  have h1 : ∀ x, x ∈ Q ↔ (2 : ℝ) • c - x ∈ Q := fun x =>
    ⟨hc x, fun h => by simpa using hc _ h⟩
  simp only [face, Set.mem_ofPred_eq, ← h1 u, inner_neg_left, neg_le_neg_iff, inner_sub_right]
  refine and_congr_right fun _ => ⟨fun h q hq => ?_, fun h q hq => ?_⟩
  · have := h _ (hc q hq)
    rw [inner_sub_right] at this
    linarith
  · have := h _ (hc q hq)
    rw [inner_sub_right] at this
    linarith

/-- If a set and its face are symmetric, the opposite face is a translate. -/
theorem translate_of_symmetric {Q : Set E} {c c' n : E} (hc : ∀ x ∈ Q, (2 : ℝ) • c - x ∈ Q)
    (hc' : ∀ x ∈ face Q n, (2 : ℝ) • c' - x ∈ face Q n) (u : E) :
    u ∈ face Q (-n) ↔ u + ((2 : ℝ) • c' - (2 : ℝ) • c) ∈ face Q n := by
  rw [face_reflect hc]
  constructor
  · intro h
    convert hc' _ h using 1
    abel
  · intro h
    convert hc' _ h using 1
    abel

/-- If a set is symmetric and its opposite faces are translates, the faces are symmetric. -/
theorem symmetric_of_translate {Q : Set E} {c n t : E} (hc : ∀ x ∈ Q, (2 : ℝ) • c - x ∈ Q)
    (ht : ∀ u, u ∈ face Q (-n) ↔ u + t ∈ face Q n) :
    ∃ c', ∀ x ∈ face Q n, (2 : ℝ) • c' - x ∈ face Q n := by
  refine ⟨c + (1 / 2 : ℝ) • t, fun x hx => ?_⟩
  have h1 : (2 : ℝ) • c - x ∈ face Q (-n) := by rw [face_reflect hc, sub_sub_cancel]; exact hx
  convert (ht _).1 h1 using 1
  module

end Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {V : Submodule ℝ E} {Q : Set E}

theorem dilates_of_finrank_le_one (hQ : IsPolytope Q) (hV : InFlat Q V)
    (hdim : Module.finrank ℝ V ≤ 1) : Dilates V Q := by
  rcases Q.eq_empty_or_nonempty with rfl | hne
  · intro η _ _ m _ z
    exact Eventually.of_forall fun v => by simp [mult, ind]
  · obtain ⟨a, b, rfl⟩ := exists_segment hQ hne hV hdim
    exact (isZonotope_segment a b).dilates hV

/-- Centrally symmetric polygons dilate, for every weight. -/
theorem dilates_of_symmetric_polygon (hQ : IsPolytope Q) (hV : InFlat Q V)
    (hdim : Module.finrank ℝ V ≤ 2) {c : E} (hc : ∀ x ∈ Q, (2 : ℝ) • c - x ∈ Q) :
    Dilates V Q := by
  rcases Q.eq_empty_or_nonempty with rfl | hne
  · intro η _ _ m _ z
    exact Eventually.of_forall fun v => by simp [mult, ind]
  refine dilates_of_translate hQ hV fun n hn hn0 => ?_
  have hlt := finrank_inf_lt hn hn0
  have hd := dilates_of_finrank_le_one (hQ.face n) (hV.face n) (by omega)
  obtain ⟨a, b, hab⟩ := exists_segment (hQ.face n) (exists_mem_face hQ.isCompact hne n) (hV.face n)
    (by omega)
  obtain ⟨c', hc'⟩ := (isZonotope_segment a b).symmetric
  rw [← hab] at hc'
  exact ⟨_, translate_of_symmetric hc hc', hd⟩

/-- Integer dilation preserves zero multiplicity along `V` for single differences of the
tiling. -/
def SingleDilates (X : Set E) (V : Submodule ℝ E) (Q : Set E) : Prop :=
  ∀ a : E, ZeroAlong V (mult Q (diff a (ind X))) → ∀ m : ℕ, m ≠ 0 →
    ZeroAlong V (mult ((m : ℝ) • Q) (diff a (ind X)))

theorem Dilates.single (h : Dilates V Q) {K X : Set E} (hX : IsTranslativeTiling K X) :
    SingleDilates X V Q := fun a h0 m hm => h _ (hX.locallyFinite.diff a) h0 m hm

theorem ae_flat_congr {W W' : Submodule ℝ E} (h : W = W') {z : E} {P : E → Prop}
    (hP : ∀ᵐ w : W, P (z + w)) : ∀ᵐ w : W', P (z + w) := by
  subst h; exact hP

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem neg_flat {n : E} : (V ⊓ (ℝ ∙ (-n))ᗮ : Submodule ℝ E) = V ⊓ (ℝ ∙ n)ᗮ := by
  rw [← Set.neg_singleton, Submodule.span_neg]

/-- For one difference of the tiling, zero multiplicity along an exposed face of the tile passes to
integer dilates when it does so for the unpaired facets and the paired facets satisfy the dilated
pair equation. -/
theorem smul_of_facets {K X : Set E} (hK : TileBody K) (hX : IsTranslativeTiling K X)
    {φ a : E} (hV : InFlat (face K φ) V) {m : ℕ} (hm : m ≠ 0)
    (h0 : ZeroAlong V (mult (face K φ) (diff a (ind X))))
    (hU : ∀ n ∈ V, n ≠ 0 →
      ZeroAlong (V ⊓ (ℝ ∙ n)ᗮ) (mult (face (face K φ) n) (diff a (ind X))) →
      ZeroAlong (V ⊓ (ℝ ∙ n)ᗮ) (mult ((m : ℝ) • face (face K φ) n) (diff a (ind X))))
    (hP : ∀ n ∈ V, n ≠ 0 → ∀ β t, Paired K φ n β t →
      ZeroAlong (V ⊓ (ℝ ∙ n)ᗮ) (mult (face (face K φ) n) (diff t (diff a (ind X)))) →
      ZeroAlong (V ⊓ (ℝ ∙ n)ᗮ)
        (mult ((m : ℝ) • face (face K φ) n) (diff t (diff a (ind X))))) :
    ZeroAlong V (mult ((m : ℝ) • face K φ) (diff a (ind X))) := by
  have hm0 : (0 : ℝ) < m := by positivity
  have hQ := hK.isPolytope.face φ
  have hη := hX.locallyFinite.diff a
  refine h0.smul hQ.isCompact hV hη hm0 (FaceEq.constAlong (hQ.smul _) (hV.smul _) hη ?_)
  intro n hn hn0 z
  rw [face_smul hm0, face_smul hm0]
  have hb := (hQ.face n).isCompact.isBounded
  rcases dichotomy hK hX hV hn hn0 h0 with h | ⟨β, t, h⟩ | ⟨h1, h2⟩
  · rw [h]; exact Eventually.of_forall fun _ => rfl
  · have ht := h.face_translate
    refine telescope hb ht hη hm (hP n hn hn0 β t h fun y => ?_) z
    filter_upwards [h0.constAlong.faceEq hQ hV hη n hn hn0 y] with w hw
    rw [mult_diff hη hb, hw, mult_translate ht, sub_self]
  · have h3 := hU n hn hn0 h1 z
    have h4 := hU (-n) (V.neg_mem hn) (neg_ne_zero.2 hn0) (by rwa [neg_flat]) z
    rw [neg_flat] at h4
    filter_upwards [h3, h4] with w h5 h6
    rw [h5, h6]

/-- An exposed face of the tile dilates for single differences of the tiling when its unpaired
facets do and its paired facets satisfy the dilated pair equation. -/
theorem singleDilates_of_facets {K X : Set E} (hK : TileBody K) (hX : IsTranslativeTiling K X)
    {φ : E} (hV : InFlat (face K φ) V)
    (hU : ∀ n ∈ V, n ≠ 0 → SingleDilates X (V ⊓ (ℝ ∙ n)ᗮ) (face (face K φ) n))
    (hP : ∀ n ∈ V, n ≠ 0 → ∀ β t, Paired K φ n β t → ∀ a,
      ZeroAlong V (mult (face K φ) (diff a (ind X))) →
      ZeroAlong (V ⊓ (ℝ ∙ n)ᗮ) (mult (face (face K φ) n) (diff t (diff a (ind X)))) →
      ∀ m : ℕ, m ≠ 0 → ZeroAlong (V ⊓ (ℝ ∙ n)ᗮ)
        (mult ((m : ℝ) • face (face K φ) n) (diff t (diff a (ind X))))) :
    SingleDilates X V (face K φ) := fun a h0 m hm =>
  smul_of_facets hK hX hV hm h0 (fun n hn hn0 h => hU n hn hn0 a h m hm)
    fun n hn hn0 β t h h1 => hP n hn hn0 β t h a h0 h1 m hm

/-- Exposed faces of dimension at most two. -/
theorem singleDilates_polygon {K X : Set E} (hK : TileBody K) (hX : IsTranslativeTiling K X)
    {φ : E} (hV : InFlat (face K φ) V) (hdim : Module.finrank ℝ V ≤ 2) :
    SingleDilates X V (face K φ) := by
  have hd : ∀ n ∈ V, n ≠ 0 → Dilates (V ⊓ (ℝ ∙ n)ᗮ) (face (face K φ) n) := fun n hn hn0 =>
    dilates_of_finrank_le_one ((hK.isPolytope.face φ).face n) (hV.face n)
      (by have := finrank_inf_lt hn hn0; omega)
  exact singleDilates_of_facets hK hX hV (fun n hn hn0 => (hd n hn hn0).single hX)
    fun n hn hn0 β t _ a _ h0 m hm => hd n hn hn0 _ ((hX.locallyFinite.diff a).diff t) h0 m hm

/-- Centrally symmetric exposed faces of dimension at most three. -/
theorem singleDilates_symmetric {K X : Set E} (hK : TileBody K) (hX : IsTranslativeTiling K X)
    {φ : E} (hV : InFlat (face K φ) V) (hdim : Module.finrank ℝ V ≤ 3) {c : E}
    (hc : ∀ x ∈ face K φ, (2 : ℝ) • c - x ∈ face K φ) : SingleDilates X V (face K φ) := by
  refine singleDilates_of_facets hK hX hV (fun n hn hn0 => ?_)
    fun n hn hn0 β t h a _ h0 m hm => ?_
  · obtain ⟨φ', hφ'⟩ := hK.isPolytope.face_face φ n
    have := hV.face n
    rw [hφ'] at this ⊢
    exact singleDilates_polygon hK hX this (by have := finrank_inf_lt hn hn0; omega)
  · obtain ⟨c', hc'⟩ := symmetric_of_translate hc h.face_translate
    exact dilates_of_symmetric_polygon ((hK.isPolytope.face φ).face n) (hV.face n)
      (by have := finrank_inf_lt hn hn0; omega) hc' _ ((hX.locallyFinite.diff a).diff t) h0 m hm

/-- Opposite facets of the tile have the same multiplicity along their common direction. -/
theorem facet_eq {K X : Set E} (hK : TileBody K) (hX : IsTranslativeTiling K X) {n : E}
    (hn0 : n ≠ 0) (z : E) : ∀ᵐ w : (ℝ ∙ n)ᗮ, mult (face K n) (ind X) (z + w) =
      mult (face K (-n)) (ind X) (z + w) := by
  have h1 : ConstAlong ⊤ (mult K (ind X)) := fun z =>
    ⟨1, (ae_top_iff (P := fun z => mult K (ind X) z = 1) z).2 hX.mult_eq_one⟩
  exact ae_flat_congr (P := fun u => mult (face K n) (ind X) u = mult (face K (-n)) (ind X) u)
    (top_inf_eq _) (h1.faceEq hK.isPolytope (inFlat_top _) hX.locallyFinite n trivial hn0 z)

/-- The equation of a facet of the tile, for the vector that carries the opposite facet to it. -/
theorem facet_zero {K X : Set E} (hK : TileBody K) (hX : IsTranslativeTiling K X) {n t : E}
    (hn0 : n ≠ 0) (ht : ∀ u, u ∈ face K (-n) ↔ u + t ∈ face K n) :
    ZeroAlong (ℝ ∙ n)ᗮ (mult (face K n) (diff t (ind X))) := by
  intro z
  filter_upwards [facet_eq hK hX hn0 z] with w hw
  rw [mult_diff hX.locallyFinite (hK.isPolytope.face n).isCompact.isBounded, hw, mult_translate ht,
    sub_self]

/-- Multiplicity follows when the facets of the tile dilate for the differences that pair them. -/
theorem multiplicity_of_facets {K X : Set E} (hK : TileBody K) (hX : IsTranslativeTiling K X)
    {m : ℕ} (hm : 0 < m)
    (hF : ∀ β t, β ≠ 0 → IsFacet K β → (∀ u, u ∈ face K (-β) ↔ u + t ∈ face K β) →
      ZeroAlong (ℝ ∙ β)ᗮ (mult ((m : ℝ) • face K β) (diff t (ind X)))) :
    HasMultiplicity K X m := by
  rw [hasMultiplicity_iff hX]
  have hm0 : (0 : ℝ) < m := by positivity
  have hη := hX.locallyFinite
  have hmain := mult_smul_of_faceEq hK.isPolytope hK.nonempty_interior hη hX.mult_eq_one hm0
    (fun n _ hn0 z => ?_)
  · simpa using hmain
  rw [face_smul hm0, face_smul hm0]
  refine ae_flat_congr (P := fun u => mult ((m : ℝ) • face K n) (ind X) u =
    mult ((m : ℝ) • face K (-n)) (ind X) u) (top_inf_eq _).symm ?_
  by_cases hfac : IsFacet K n
  · obtain ⟨t, ht⟩ := hK.exists_translate hn0 hfac
    have hb := (hK.isPolytope.face n).isCompact.isBounded
    exact telescope hb ht hη hm.ne' (hF n t hn0 hfac ht) z
  · -- a face of smaller dimension has zero multiplicity
    have h3 : ∀ n', (ℝ ∙ n')ᗮ = (ℝ ∙ n)ᗮ → ¬ IsFacet K n' →
        ∀ᵐ w : (ℝ ∙ n)ᗮ, mult ((m : ℝ) • face K n') (ind X) (z + w) = 0 := by
      intro n' hn' hnf
      filter_upwards [ae_innerPt ((hK.isPolytope.face n').smul m)
        ((hn' ▸ face_inFlat K n').smul m) hη z] with w hw
      by_contra hne
      obtain ⟨x, hx, hxm⟩ := exists_of_mult_ne_zero hne
      obtain ⟨r, hr⟩ : ∃ r, InnerPt (ℝ ∙ n)ᗮ (face K n') r := ⟨_, (hw x hx hxm).of_smul hm0⟩
      rw [← hn'] at hr
      exact hnf ⟨r, hr⟩
    have h4 : (ℝ ∙ (-n))ᗮ = (ℝ ∙ n)ᗮ := by rw [← Set.neg_singleton, Submodule.span_neg]
    have h5 : ¬ IsFacet K (-n) := by
      rintro ⟨r, ε, hε, hr⟩
      refine hfac ⟨-r, ε, hε, fun w hw hws => ?_⟩
      have := hr (-w) (by rw [h4]; exact Submodule.neg_mem _ hw) (by rwa [norm_neg])
      rw [TileBody.mem_face_neg hK.neg] at this
      convert this using 1
      abel
    filter_upwards [h3 n rfl hfac, h3 (-n) h4 h5] with w h6 h7
    rw [h6, h7]

/-- **Multiplicity in dimensions through four**, for a tile that satisfies the classical necessary
conditions. -/
theorem multiplicity_of_finrank_le_four {K X : Set E} (hK : TileBody K)
    (hX : IsTranslativeTiling K X) (hdim : Module.finrank ℝ E ≤ 4) {m : ℕ} (hm : 0 < m) :
    HasMultiplicity K X m := by
  refine multiplicity_of_facets hK hX hm fun β t hβ hfac ht => ?_
  obtain ⟨c, hc⟩ := hK.facet_symmetric β hβ hfac
  refine singleDilates_symmetric hK hX (face_inFlat K β) ?_ hc t (facet_zero hK hX hβ ht) m hm.ne'
  have h1 := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ β)
  rw [finrank_span_singleton hβ] at h1
  omega

end ErdosRogersStarNumber
