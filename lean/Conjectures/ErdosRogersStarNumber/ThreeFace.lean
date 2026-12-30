import Conjectures.ErdosRogersStarNumber.Align

/-!
# Three-dimensional faces of a Voronoi tile

Integer dilation preserves zero multiplicity for a single difference of the tiling along every
exposed face of dimension at most three. No symmetry of the face is needed.
-/

open Set Metric Topology MeasureTheory Filter Pointwise

namespace ErdosRogersStarNumber

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

omit [InnerProductSpace ℝ E] in
theorem Period.nsmul {η : E → ℝ} {s : E} (h : Period η s) (m : ℕ) : Period η (m • s) := by
  induction m with
  | zero => intro u; rw [zero_smul, add_zero]
  | succ m ih => intro u; rw [succ_nsmul, ← add_assoc, h, ih]

omit [InnerProductSpace ℝ E] in
theorem Period.mult_eq {η : E → ℝ} {s : E} (h : Period η s) (Q : Set E) (z : E) :
    mult Q η (z + s) = mult Q η z := by
  rw [← mult_shift]
  exact congrArg (fun η => mult Q η z) (funext h)

/-- A segment is cut at an inner point. -/
theorem ind_segment_split (x e : E) (he : e ≠ 0) {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (z : E) :
    ind (segment ℝ x (x + β • e)) z = ind (segment ℝ x (x + α • e)) z +
      ind (segment ℝ (x + α • e) (x + β • e)) z - ind {x + α • e} z := by
  have key : ∀ {γ δ : ℝ}, γ ≤ δ → ∀ z, z ∈ segment ℝ (x + γ • e) (x + δ • e) ↔
      ∃ θ, γ ≤ θ ∧ θ ≤ δ ∧ z = x + θ • e := by
    intro γ δ h z
    rw [segment_eq_image']
    constructor
    · rintro ⟨t, ⟨h0, h1⟩, rfl⟩
      exact ⟨γ + t * (δ - γ), by nlinarith, by nlinarith, by module⟩
    · rintro ⟨θ, h0, h1, rfl⟩
      rcases h.eq_or_lt with h2 | h2
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [show θ = γ by linarith]⟩
      · refine ⟨(θ - γ) / (δ - γ), ⟨div_nonneg (by linarith) (by linarith),
          (div_le_one (by linarith)).2 (by linarith)⟩, ?_⟩
        have h3 : (θ - γ) / (δ - γ) * (δ - γ) = θ - γ := div_mul_cancel₀ _ (by linarith)
        change x + γ • e + ((θ - γ) / (δ - γ)) • (x + δ • e - (x + γ • e)) = _
        rw [show x + δ • e - (x + γ • e) = (δ - γ) • e by module, smul_smul, h3]
        module
  have h0 : ∀ {δ : ℝ}, 0 ≤ δ → ∀ z, z ∈ segment ℝ x (x + δ • e) ↔
      ∃ θ, 0 ≤ θ ∧ θ ≤ δ ∧ z = x + θ • e := fun h z => by
    have := key h z
    rwa [zero_smul, add_zero] at this
  by_cases hz : ∃ θ : ℝ, z = x + θ • e
  · obtain ⟨θ, rfl⟩ := hz
    have hinj : ∀ θ' : ℝ, x + θ • e = x + θ' • e ↔ θ = θ' := fun θ' => by
      rw [add_right_inj]; exact (smul_left_injective ℝ he).eq_iff
    have e1 : x + θ • e ∈ segment ℝ x (x + β • e) ↔ 0 ≤ θ ∧ θ ≤ β := by
      rw [h0 (hα.trans hαβ)]
      constructor
      · rintro ⟨θ', h1, h2, h3⟩; rw [(hinj θ').1 h3]; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨θ, h1, h2, rfl⟩
    have e2 : x + θ • e ∈ segment ℝ x (x + α • e) ↔ 0 ≤ θ ∧ θ ≤ α := by
      rw [h0 hα]
      constructor
      · rintro ⟨θ', h1, h2, h3⟩; rw [(hinj θ').1 h3]; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨θ, h1, h2, rfl⟩
    have e3 : x + θ • e ∈ segment ℝ (x + α • e) (x + β • e) ↔ α ≤ θ ∧ θ ≤ β := by
      rw [key hαβ]
      constructor
      · rintro ⟨θ', h1, h2, h3⟩; rw [(hinj θ').1 h3]; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨θ, h1, h2, rfl⟩
    have e4 : x + θ • e ∈ ({x + α • e} : Set E) ↔ θ = α := by rw [mem_singleton_iff, hinj]
    unfold ind
    simp only [e1, e2, e3, e4]
    rcases lt_trichotomy θ α with h | h | h
    · simp [h.le, h.ne, not_le.2 h, h.le.trans hαβ]
    · simp [h, hα, hαβ]
    · simp [h.le, h.ne', not_le.2 h, hα.trans h.le]
  · have h1 : z ∉ segment ℝ x (x + β • e) := fun h =>
      hz (((h0 (hα.trans hαβ) z).1 h).imp fun _ h => h.2.2)
    have h2 : z ∉ segment ℝ x (x + α • e) := fun h => hz (((h0 hα z).1 h).imp fun _ h => h.2.2)
    have h3 : z ∉ segment ℝ (x + α • e) (x + β • e) := fun h =>
      hz (((key hαβ z).1 h).imp fun _ h => h.2.2)
    have h4 : z ∉ ({x + α • e} : Set E) := fun h => hz ⟨α, h⟩
    rw [ind_of_notMem h1, ind_of_notMem h2, ind_of_notMem h3, ind_of_notMem h4]; ring

theorem mult_segment_split {η : E → ℝ} (hη : LocallyFiniteWeight η) (x e : E) (he : e ≠ 0)
    {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) (z : E) :
    mult (segment ℝ x (x + β • e)) η z = mult (segment ℝ x (x + α • e)) η z +
      mult (segment ℝ (x + α • e) (x + β • e)) η z - mult {x + α • e} η z := by
  classical
  have hb : ∀ a b : E, Bornology.IsBounded (segment ℝ a b) := fun a b =>
    (isPolytope_segment a b).isCompact.isBounded
  obtain ⟨T₁, -, h₁⟩ := exists_finset hη (hb x (x + β • e)) ‖z‖
  obtain ⟨T₂, -, h₂⟩ := exists_finset hη (hb x (x + α • e)) ‖z‖
  obtain ⟨T₃, -, h₃⟩ := exists_finset hη (hb (x + α • e) (x + β • e)) ‖z‖
  obtain ⟨T₄, -, h₄⟩ := exists_finset hη (Bornology.isBounded_singleton (x := x + α • e)) ‖z‖
  set T := T₁ ∪ T₂ ∪ T₃ ∪ T₄
  rw [h₁ T (by grind) z le_rfl, h₂ T (by grind) z le_rfl, h₃ T (by grind) z le_rfl,
    h₄ T (by grind) z le_rfl, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun u _ => by rw [ind_segment_split x e he hα hαβ]; ring

theorem smul_segment (m : ℝ) (a b : E) : m • segment ℝ a b = segment ℝ (m • a) (m • b) :=
  image_segment ℝ (LinearMap.lsmul ℝ E m).toAffineMap a b

/-- An orthogonal frame with two given vectors. -/
theorem exists_frame [FiniteDimensional ℝ E] {V : Submodule ℝ E} (hdim : Module.finrank ℝ V = 3)
    {b f : E} (hb : b ∈ V) (hb0 : b ≠ 0) (hf : f ∈ V ⊓ (ℝ ∙ b)ᗮ) (hf0 : f ≠ 0) :
    ∃ e ∈ (V ⊓ (ℝ ∙ b)ᗮ) ⊓ (ℝ ∙ f)ᗮ, Frame V b e f ∧
      ∀ v ∈ (V ⊓ (ℝ ∙ b)ᗮ) ⊓ (ℝ ∙ f)ᗮ, ∃ q : ℝ, v = q • e := by
  have h1 := finrank_inf_eq hb hb0
  have h2 := finrank_inf_eq hf hf0
  have h3 : Module.finrank ℝ ((V ⊓ (ℝ ∙ b)ᗮ) ⊓ (ℝ ∙ f)ᗮ : Submodule ℝ E) = 1 := by omega
  obtain ⟨⟨e, he⟩, he0, hspan⟩ := finrank_eq_one_iff'.1 h3
  have hbf := mem_perp.1 hf.2
  have hbe := mem_perp.1 he.1.2
  have hfe := mem_perp.1 he.2
  have hline : ∀ v ∈ (V ⊓ (ℝ ∙ b)ᗮ) ⊓ (ℝ ∙ f)ᗮ, ∃ q : ℝ, v = q • e := fun v hv => by
    obtain ⟨q, hq⟩ := hspan ⟨v, hv⟩
    exact ⟨q, (congrArg Subtype.val hq).symm⟩
  refine ⟨e, he, ⟨hb, he.1.1, hf.1, hb0, fun h => he0 (Subtype.ext h), hf0, hbe, hbf,
    by rw [real_inner_comm, hfe], fun v hv => ?_⟩, hline⟩
  have hbb : inner ℝ b b ≠ 0 := inner_self_ne_zero.2 hb0
  have hff : inner ℝ f f ≠ 0 := inner_self_ne_zero.2 hf0
  obtain ⟨q, hq⟩ := hline (v - (inner ℝ b v / inner ℝ b b) • b - (inner ℝ f v / inner ℝ f f) • f)
    ⟨⟨V.sub_mem (V.sub_mem hv (V.smul_mem _ hb)) (V.smul_mem _ hf.1), mem_perp.2 (by
      rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right, hbf,
        div_mul_cancel₀ _ hbb]; ring)⟩, mem_perp.2 (by
      rw [inner_sub_right, inner_sub_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_comm b f, hbf, div_mul_cancel₀ _ hff]; ring)⟩
  exact ⟨_, q, _, by rw [← hq]; abel⟩

end Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- A polytope without inner points in a translate of `W` has zero multiplicity along `W`. -/
theorem zeroAlong_of_not_innerPt {W : Submodule ℝ E} {G : Set E} (hG : IsPolytope G)
    (hW : InFlat G W) (h : ¬ ∃ r, InnerPt W G r) {η : E → ℝ} (hη : LocallyFiniteWeight η) :
    ZeroAlong W (mult G η) := by
  intro z
  filter_upwards [ae_innerPt hG hW hη z] with w hw
  by_contra hne
  obtain ⟨x, hx, hxm⟩ := exists_of_mult_ne_zero hne
  exact h ⟨_, hw x hx hxm⟩

theorem zeroAlong_smul_of_not_innerPt {W : Submodule ℝ E} {G : Set E} (hG : IsPolytope G)
    (hW : InFlat G W) (h : ¬ ∃ r, InnerPt W G r) {η : E → ℝ} (hη : LocallyFiniteWeight η) {m : ℝ}
    (hm : 0 < m) : ZeroAlong W (mult (m • G) η) :=
  zeroAlong_of_not_innerPt (hG.smul m) (hW.smul m) (fun ⟨_, hr⟩ => h ⟨_, hr.of_smul hm⟩) hη

theorem zeroAlong_singleton {W : Submodule ℝ E} (hW : 0 < Module.finrank ℝ W) (q : E) {η : E → ℝ}
    (hη : LocallyFiniteWeight η) : ZeroAlong W (mult {q} η) := by
  obtain ⟨⟨w, hw⟩, hw0⟩ := (Module.finrank_pos_iff_exists_ne_zero (R := ℝ) (M := W)).1 hW
  refine zeroAlong_of_not_innerPt (by simpa using isPolytope_segment q q)
    (fun a ha b hb => by rw [mem_singleton_iff.1 ha, mem_singleton_iff.1 hb, sub_self]
                         exact W.zero_mem) ?_ hη
  rintro ⟨r, hr⟩
  obtain ⟨z, hz, hne⟩ := hr.exists_ne hw (fun h => hw0 (Subtype.ext h)) q
  exact hne hz

/-- Two segments with a common end in the same direction: equality of the multiplicities passes to
integer dilates. -/
theorem segment_dilate {W : Submodule ℝ E} (hW : Module.finrank ℝ W = 1) {x e : E} (he : e ∈ W)
    (he0 : e ≠ 0) {α β : ℝ} (hα : 0 ≤ α) (hαβ : α ≤ β) {η : E → ℝ} (hη : LocallyFiniteWeight η)
    (h : ∀ z, ∀ᵐ w : W, mult (segment ℝ x (x + α • e)) η (z + w) =
      mult (segment ℝ x (x + β • e)) η (z + w)) {m : ℕ} (hm : m ≠ 0) (z : E) :
    ∀ᵐ w : W, mult ((m : ℝ) • segment ℝ x (x + α • e)) η (z + w) =
      mult ((m : ℝ) • segment ℝ x (x + β • e)) η (z + w) := by
  have hflat : InFlat (segment ℝ (x + α • e) (x + β • e)) W := by
    intro p hp q hq
    rw [segment_eq_image'] at hp hq
    obtain ⟨s, -, rfl⟩ := hp
    obtain ⟨t, -, rfl⟩ := hq
    convert W.smul_mem ((s - t) * (β - α)) he using 1
    module
  have h0 : ZeroAlong W (mult (segment ℝ (x + α • e) (x + β • e)) η) := by
    intro z
    filter_upwards [h z, zeroAlong_singleton (by omega) (x + α • e) hη z] with w h1 h2
    rw [mult_segment_split hη x e he0 hα hαβ, h2] at h1
    linarith
  have h1 := dilates_of_finrank_le_one (isPolytope_segment _ _) hflat hW.le η hη h0 m hm
  have hm0 : (0 : ℝ) ≤ m := by positivity
  have hs : ∀ γ : ℝ, (m : ℝ) • (x + γ • e) = (m : ℝ) • x + (m * γ) • e := fun γ => by module
  simp only [smul_segment, hs] at h1 ⊢
  filter_upwards [h1 z, zeroAlong_singleton (by omega) ((m : ℝ) • x + (m * α) • e) hη z]
    with w h2 h3
  rw [mult_segment_split hη _ e he0 (mul_nonneg hm0 hα) (mul_le_mul_of_nonneg_left hαβ hm0), h2, h3]
  ring

variable {Λ : Submodule ℤ E} [DiscreteTopology Λ] {X : Set E}

/-- The dilated equation for two opposite edges of the paired facet, the first of them shorter. -/
theorem edges_smul (hK : TileBody (voronoiCell Λ)) (hX : IsTranslativeTiling (voronoiCell Λ) X)
    {φ a ρ b e f x₀ y₀ : E} {α β : ℝ} {V : Submodule ℝ E}
    (hV : InFlat (face (voronoiCell Λ) φ) V) (hdim : Module.finrank ℝ V = 3)
    (hρ : InnerPt V (face (voronoiCell Λ) φ) ρ) (F : Frame V b e f)
    (hL : ∀ z ∈ face (voronoiCell Λ) φ,
      (z ∈ face (face (voronoiCell Λ) φ) b ↔ Tight Λ z b))
    (hA : face (face (face (voronoiCell Λ) φ) b) f = segment ℝ x₀ (x₀ + α • e))
    (hB : face (face (face (voronoiCell Λ) φ) b) (-f) = segment ℝ y₀ (y₀ + β • e))
    (hα : 0 ≤ α) (hαβ : α < β)
    (h0 : ZeroAlong V (mult (face (voronoiCell Λ) φ) (diff a (ind X))))
    (heq : ∀ z, ∀ᵐ w : ((V ⊓ (ℝ ∙ b)ᗮ) ⊓ (ℝ ∙ f)ᗮ : Submodule ℝ E),
      mult (face (face (face (voronoiCell Λ) φ) b) f) (diff b (diff a (ind X))) (z + w) =
      mult (face (face (face (voronoiCell Λ) φ) b) (-f)) (diff b (diff a (ind X))) (z + w))
    {m : ℕ} (hm : m ≠ 0) (z : E) :
    ∀ᵐ w : ((V ⊓ (ℝ ∙ b)ᗮ) ⊓ (ℝ ∙ f)ᗮ : Submodule ℝ E),
      mult ((m : ℝ) • face (face (face (voronoiCell Λ) φ) b) f)
        (diff b (diff a (ind X))) (z + w) =
      mult ((m : ℝ) • face (face (face (voronoiCell Λ) φ) b) (-f))
        (diff b (diff a (ind X))) (z + w) := by
  have hη := (hX.locallyFinite.diff a).diff b
  have hLp : IsPolytope (face (face (voronoiCell Λ) φ) b) := (hK.isPolytope.face φ).face b
  have hLV := hV.face b
  have hbf : f ∈ V ⊓ (ℝ ∙ b)ᗮ := ⟨F.hf, mem_perp.2 F.bf⟩
  have hdimW : Module.finrank ℝ ((V ⊓ (ℝ ∙ b)ᗮ) ⊓ (ℝ ∙ f)ᗮ : Submodule ℝ E) = 1 := by
    have h1 := finrank_inf_eq F.hb F.b0
    have h2 := finrank_inf_eq hbf F.f0
    omega
  have heW : e ∈ (V ⊓ (ℝ ∙ b)ᗮ) ⊓ (ℝ ∙ f)ᗮ := ⟨⟨F.he, mem_perp.2 F.be⟩, mem_perp.2 F.fe⟩
  have hBW : InFlat (face (face (face (voronoiCell Λ) φ) b) (-f))
      ((V ⊓ (ℝ ∙ b)ᗮ) ⊓ (ℝ ∙ f)ᗮ) := by
    have := hLV.face (-f)
    rwa [neg_flat] at this
  by_cases hzero : ZeroAlong ((V ⊓ (ℝ ∙ b)ᗮ) ⊓ (ℝ ∙ f)ᗮ)
      (mult (face (face (face (voronoiCell Λ) φ) b) f) (diff b (diff a (ind X))))
  · -- both edges have zero multiplicity
    have hzero' : ZeroAlong ((V ⊓ (ℝ ∙ b)ᗮ) ⊓ (ℝ ∙ f)ᗮ)
        (mult (face (face (face (voronoiCell Λ) φ) b) (-f)) (diff b (diff a (ind X)))) := by
      intro z
      filter_upwards [hzero z, heq z] with w h1 h2
      rw [← h2, h1]
    filter_upwards [dilates_of_finrank_le_one (hLp.face f) (hLV.face f) hdimW.le _ hη hzero m hm z,
      dilates_of_finrank_le_one (hLp.face (-f)) hBW hdimW.le _ hη hzero' m hm z] with w h1 h2
    rw [h1, h2]
  have hzero' : ¬ ZeroAlong ((V ⊓ (ℝ ∙ b)ᗮ) ⊓ (ℝ ∙ (-f))ᗮ)
      (mult (face (face (face (voronoiCell Λ) φ) b) (-f)) (diff b (diff a (ind X)))) := by
    rw [neg_flat]
    refine fun h => hzero fun z => ?_
    filter_upwards [h z, heq z] with w h1 h2
    rw [h2, h1]
  have hα0 : 0 < α := by
    refine lt_of_le_of_ne hα fun h => hzero ?_
    rw [hA, ← h, zero_smul, add_zero, segment_same]
    exact zeroAlong_singleton (by omega) _ hη
  -- a period moves the longer edge to a common end with the shorter one
  have key : ∀ (e' x y s : E), e' ∈ (V ⊓ (ℝ ∙ b)ᗮ) ⊓ (ℝ ∙ f)ᗮ → e' ≠ 0 →
      face (face (face (voronoiCell Λ) φ) b) f = segment ℝ x (x + α • e') →
      face (face (face (voronoiCell Λ) φ) b) (-f) = segment ℝ y (y + β • e') → s = x - y →
      Period (diff b (diff a (ind X))) s →
      ∀ᵐ w : ((V ⊓ (ℝ ∙ b)ᗮ) ⊓ (ℝ ∙ f)ᗮ : Submodule ℝ E),
        mult ((m : ℝ) • face (face (face (voronoiCell Λ) φ) b) f)
          (diff b (diff a (ind X))) (z + w) =
        mult ((m : ℝ) • face (face (face (voronoiCell Λ) φ) b) (-f))
          (diff b (diff a (ind X))) (z + w) := by
    intro e' x y s he' he0' hA' hB' hs hper
    have hshift : ∀ u, u ∈ face (face (face (voronoiCell Λ) φ) b) (-f) ↔
        u + s ∈ segment ℝ x (x + β • e') := by
      intro u
      rw [hB', segment_eq_image', segment_eq_image', hs]
      refine exists_congr fun t => and_congr_right fun _ => ?_
      change y + t • (y + β • e' - y) = u ↔ x + t • (x + β • e' - x) = u + (x - y)
      rw [add_sub_cancel_left, add_sub_cancel_left]
      constructor
      · rintro rfl; abel
      · intro h
        rw [← sub_eq_iff_eq_add] at h
        rw [← h]; abel
    have h1 : ∀ z, mult (face (face (face (voronoiCell Λ) φ) b) (-f)) (diff b (diff a (ind X))) z =
        mult (segment ℝ x (x + β • e')) (diff b (diff a (ind X))) z := fun z => by
      rw [mult_translate hshift, hper.mult_eq]
    have h2 : ∀ z, mult ((m : ℝ) • face (face (face (voronoiCell Λ) φ) b) (-f))
        (diff b (diff a (ind X))) z =
        mult ((m : ℝ) • segment ℝ x (x + β • e')) (diff b (diff a (ind X))) z := fun z => by
      rw [mult_translate (mem_smul_translate hshift (Nat.cast_ne_zero.2 hm)),
        Nat.cast_smul_eq_nsmul, (hper.nsmul m).mult_eq]
    simp only [h1, hA'] at heq
    simp only [h2, hA']
    exact segment_dilate hdimW he' he0' hα hαβ.le hη heq hm z
  rcases align hK hX hV hdim hρ F hL hA hB hα0 hαβ h0 hzero hzero' with h | h
  · exact key e x₀ y₀ _ heW F.e0 hA hB rfl h
  · refine key (-e) (x₀ + α • e) (y₀ + β • e) _ (Submodule.neg_mem _ heW) (neg_ne_zero.2 F.e0)
      ?_ ?_ rfl h
    · rw [hA, segment_symm, smul_neg, add_neg_cancel_right]
    · rw [hB, segment_symm, smul_neg, add_neg_cancel_right]

omit [MeasurableSpace E] [BorelSpace E] in
/-- The pairing vector of a facet is a normal of the facet. -/
theorem Paired.normal (hK : IsCompact (voronoiCell Λ)) {φ n β b r : E} {V : Submodule ℝ E}
    (hV : InFlat (face (voronoiCell Λ) φ) V) (hn : n ∈ V) (hn0 : n ≠ 0)
    (hp : Paired (voronoiCell Λ) φ n β b)
    (hr : InnerPt (V ⊓ (ℝ ∙ n)ᗮ) (face (face (voronoiCell Λ) φ) n) r) :
    b ∈ V ∧ (ℝ ∙ b)ᗮ = (ℝ ∙ n)ᗮ ∧
      face (face (voronoiCell Λ) φ) n = face (face (voronoiCell Λ) φ) b := by
  obtain ⟨-, hb0, hbt⟩ := hp.lattice hK
  have hrR := hr.mem.1
  have hrb := (hbt r hrR).1 hr.mem
  have hbV : b ∈ V := by
    have h1 := (hp.face_translate (r - b)).2 (by rw [sub_add_cancel]; exact hr.mem)
    have h2 := hV r hrR _ h1.1
    rwa [sub_sub_cancel] at h2
  obtain ⟨l, hl⟩ := eq_smul_of_perp hn hn0 hbV fun w hw =>
    hr.inner_eq_zero (fun g hg => (hrb.mem_face hrR.1).2 g hg.1.1) hw
  have hl0 : l ≠ 0 := fun h => hb0 (by rw [hl, h, zero_smul])
  refine ⟨hbV, by rw [hl, Submodule.span_singleton_smul_eq (IsUnit.mk0 l hl0)], ?_⟩
  have h1 : r ∈ face (face (voronoiCell Λ) φ) b :=
    ⟨hrR, fun q hq => (hrb.mem_face hrR.1).2 q hq.1⟩
  ext q
  constructor
  · intro hq
    have h2 := (hbt q hq.1).1 hq
    exact ⟨hq.1, fun q' hq' => (h2.mem_face hq.1.1).2 q' hq'.1⟩
  · intro hq
    exact (hbt q hq.1).2 (hrb.of_eq (inner_eq_of_mem_face hq h1))

/-- **The lemma for three-dimensional faces.** Let the exposed face `R` have zero multiplicity for
a single difference of the tiling. For each facet `L` of `R` paired by `b`, the dilate `m L` has
zero multiplicity for the further difference by `b`. -/
theorem paired_smul (hK : TileBody (voronoiCell Λ)) (hX : IsTranslativeTiling (voronoiCell Λ) X)
    {φ a ρ n β b : E} {V : Submodule ℝ E} (hV : InFlat (face (voronoiCell Λ) φ) V)
    (hdim : Module.finrank ℝ V = 3) (hρ : InnerPt V (face (voronoiCell Λ) φ) ρ) (hn : n ∈ V)
    (hn0 : n ≠ 0) (hp : Paired (voronoiCell Λ) φ n β b)
    (h0 : ZeroAlong V (mult (face (voronoiCell Λ) φ) (diff a (ind X))))
    {m : ℕ} (hm : m ≠ 0) :
    ZeroAlong (V ⊓ (ℝ ∙ n)ᗮ)
      (mult ((m : ℝ) • face (face (voronoiCell Λ) φ) n) (diff b (diff a (ind X)))) := by
  have hm0 : (0 : ℝ) < m := by positivity
  have hRp : IsPolytope (face (voronoiCell Λ) φ) := hK.isPolytope.face φ
  have hη := hX.locallyFinite.diff a
  by_cases hin : ∃ r, InnerPt (V ⊓ (ℝ ∙ n)ᗮ) (face (face (voronoiCell Λ) φ) n) r
  swap
  · exact zeroAlong_smul_of_not_innerPt (hRp.face n) (hV.face n) hin (hη.diff b) hm0
  obtain ⟨r, hr⟩ := hin
  obtain ⟨-, hb0, hbt⟩ := hp.lattice hK.isPolytope.isCompact
  obtain ⟨hbV, hline, hface⟩ := hp.normal hK.isPolytope.isCompact hV hn hn0 hr
  have hFE : ZeroAlong (V ⊓ (ℝ ∙ n)ᗮ)
      (mult (face (face (voronoiCell Λ) φ) n) (diff b (diff a (ind X)))) := by
    intro z
    filter_upwards [h0.constAlong.faceEq hRp hV hη n hn hn0 z] with w hw
    rw [mult_diff hη (hRp.face n).isCompact.isBounded, hw, mult_translate hp.face_translate,
      sub_self]
  rw [hface] at hbt hr hFE ⊢
  rw [← hline] at hFE hr ⊢
  -- the facet equations of the paired facet
  set L := face (face (voronoiCell Λ) φ) b with hLdef
  have hLp : IsPolytope L := hRp.face b
  have hLV : InFlat L (V ⊓ (ℝ ∙ b)ᗮ) := hV.face b
  have hT := hη.diff b
  refine hFE.smul hLp.isCompact hLV hT hm0 (FaceEq.constAlong (hLp.smul _) (hLV.smul _) hT ?_)
  intro f hf hf0 z
  rw [face_smul hm0, face_smul hm0]
  have heq := hFE.constAlong.faceEq hLp hLV hT
  obtain ⟨e, he, F, hspan⟩ := exists_frame hdim hbV hb0 hf hf0
  have hLne : L.Nonempty := ⟨r, hr.mem⟩
  have hdimW : Module.finrank ℝ ((V ⊓ (ℝ ∙ b)ᗮ) ⊓ (ℝ ∙ f)ᗮ : Submodule ℝ E) ≤ 1 := by
    have h1 := finrank_inf_eq hbV hb0
    have h2 := finrank_inf_eq hf hf0
    omega
  have hAV : InFlat (face L f) ((V ⊓ (ℝ ∙ b)ᗮ) ⊓ (ℝ ∙ f)ᗮ) := hLV.face f
  have hBV : InFlat (face L (-f)) ((V ⊓ (ℝ ∙ b)ᗮ) ⊓ (ℝ ∙ f)ᗮ) := by
    have := hLV.face (-f)
    rwa [neg_flat] at this
  have hseg : ∀ g, InFlat (face L g) ((V ⊓ (ℝ ∙ b)ᗮ) ⊓ (ℝ ∙ f)ᗮ) →
      ∃ x, ∃ α : ℝ, 0 ≤ α ∧ face L g = segment ℝ x (x + α • e) := by
    intro g hg
    obtain ⟨x, y, hxy⟩ := exists_segment (hLp.face g) (exists_mem_face hLp.isCompact hLne g) hg hdimW
    obtain ⟨q, hq⟩ := hspan _ (hg y (hxy ▸ right_mem_segment ℝ x y) x
      (hxy ▸ left_mem_segment ℝ x y))
    rcases le_total 0 q with h | h
    · exact ⟨x, q, h, by rw [hxy, ← hq, add_sub_cancel]⟩
    · refine ⟨y, -q, by linarith, ?_⟩
      rw [hxy, segment_symm, neg_smul, ← hq, neg_sub, add_sub_cancel]
  obtain ⟨x₀, α, hα, hA⟩ := hseg f hAV
  obtain ⟨y₀, γ, hγ, hB⟩ := hseg (-f) hBV
  rcases lt_trichotomy α γ with h | h | h
  · exact edges_smul hK hX hV hdim hρ F hbt hA hB hα h h0 (heq f hf hf0) hm z
  · -- equal lengths
    have ht : ∀ u, u ∈ face L (-f) ↔ u + (x₀ - y₀) ∈ face L f := by
      intro u
      rw [hA, hB, segment_eq_image', segment_eq_image', h]
      refine exists_congr fun t => and_congr_right fun _ => ?_
      change y₀ + t • (y₀ + γ • e - y₀) = u ↔ x₀ + t • (x₀ + γ • e - x₀) = u + (x₀ - y₀)
      rw [add_sub_cancel_left, add_sub_cancel_left]
      constructor
      · rintro rfl; abel
      · intro h
        rw [← sub_eq_iff_eq_add] at h
        rw [← h]; abel
    have hbd := (hLp.face f).isCompact.isBounded
    refine telescope hbd ht hT hm (dilates_of_finrank_le_one (hLp.face f) hAV hdimW _
      (hT.diff _) (fun y => ?_) m hm) z
    filter_upwards [heq f hf hf0 y] with w hw
    rw [mult_diff hT hbd, hw, mult_translate ht, sub_self]
  · have h1 : ∀ z, ∀ᵐ w : ((V ⊓ (ℝ ∙ b)ᗮ) ⊓ (ℝ ∙ (-f))ᗮ : Submodule ℝ E),
        mult (face L (-f)) (diff b (diff a (ind X))) (z + w) =
        mult (face L (- -f)) (diff b (diff a (ind X))) (z + w) := fun z => by
      refine ae_flat_congr (P := fun u => mult (face L (-f)) (diff b (diff a (ind X))) u =
        mult (face L (- -f)) (diff b (diff a (ind X))) u) neg_flat.symm ?_
      filter_upwards [heq f hf hf0 z] with w hw
      rw [neg_neg, hw]
    have h2 := edges_smul hK hX hV hdim hρ F.neg hbt hB (by rw [neg_neg]; exact hA) hγ h h0 h1 hm z
    have h3 := ae_flat_congr (P := fun u =>
      mult ((m : ℝ) • face L (-f)) (diff b (diff a (ind X))) u =
      mult ((m : ℝ) • face L (- -f)) (diff b (diff a (ind X))) u) neg_flat h2
    filter_upwards [h3] with w hw
    rw [hw, neg_neg]

/-- **Exposed faces of dimension at most three** of a Voronoi tile dilate for single differences
of the tiling. -/
theorem singleDilates_three (hK : TileBody (voronoiCell Λ))
    (hX : IsTranslativeTiling (voronoiCell Λ) X) {φ : E} {V : Submodule ℝ E}
    (hV : InFlat (face (voronoiCell Λ) φ) V) (hdim : Module.finrank ℝ V ≤ 3) :
    SingleDilates X V (face (voronoiCell Λ) φ) := by
  by_cases h2 : Module.finrank ℝ V ≤ 2
  · exact singleDilates_polygon hK hX hV h2
  have h3 : Module.finrank ℝ V = 3 := by omega
  by_cases hin : ∃ ρ, InnerPt V (face (voronoiCell Λ) φ) ρ
  swap
  · exact fun a _ m hm => zeroAlong_smul_of_not_innerPt (hK.isPolytope.face φ) hV hin
      (hX.locallyFinite.diff a) (by positivity)
  obtain ⟨ρ, hρ⟩ := hin
  refine singleDilates_of_facets hK hX hV (fun n hn hn0 => ?_)
    fun n hn hn0 β t h a h0 _ m hm => paired_smul hK hX hV h3 hρ hn hn0 h h0 hm
  obtain ⟨φ', hφ'⟩ := hK.isPolytope.face_face φ n
  have := hV.face n
  rw [hφ'] at this ⊢
  exact singleDilates_polygon hK hX this (by have := finrank_inf_lt hn hn0; omega)

end ErdosRogersStarNumber
