import Conjectures.ErdosRogersStarNumber.Edge

/-!
# The neighboring facet of a paired polygon

Let `R` be a three-dimensional exposed face of a Voronoi tile with zero multiplicity for a single
difference of the tiling, and let `L` be a facet of `R` paired by `b`. If an edge of `L` has nonzero
multiplicity for the further difference by `b`, then the other facet of `R` at that edge is paired
as well.
-/

open Set Metric Topology MeasureTheory Filter Pointwise

namespace ErdosRogersStarNumber

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- An orthogonal basis of a three-dimensional subspace. -/
structure Frame (V : Submodule ℝ E) (b e f : E) : Prop where
  hb : b ∈ V
  he : e ∈ V
  hf : f ∈ V
  b0 : b ≠ 0
  e0 : e ≠ 0
  f0 : f ≠ 0
  be : inner ℝ b e = 0
  bf : inner ℝ b f = 0
  ef : inner ℝ e f = 0
  span : ∀ v ∈ V, ∃ p q s : ℝ, v = p • b + q • e + s • f

namespace Frame

variable {V : Submodule ℝ E} {b e f : E}

theorem neg (h : Frame V b e f) : Frame V b e (-f) where
  hb := h.hb
  he := h.he
  hf := V.neg_mem h.hf
  b0 := h.b0
  e0 := h.e0
  f0 := neg_ne_zero.2 h.f0
  be := h.be
  bf := by rw [inner_neg_right, h.bf, neg_zero]
  ef := by rw [inner_neg_right, h.ef, neg_zero]
  span v hv := by
    obtain ⟨p, q, s, h1⟩ := h.span v hv
    exact ⟨p, q, -s, by rw [h1, neg_smul_neg]⟩

theorem bb (h : Frame V b e f) : 0 < inner ℝ b b := real_inner_self_pos.2 h.b0
theorem ee (h : Frame V b e f) : 0 < inner ℝ e e := real_inner_self_pos.2 h.e0
theorem ff (h : Frame V b e f) : 0 < inner ℝ f f := real_inner_self_pos.2 h.f0
theorem eb (h : Frame V b e f) : inner ℝ e b = 0 := by rw [real_inner_comm, h.be]
theorem fb (h : Frame V b e f) : inner ℝ f b = 0 := by rw [real_inner_comm, h.bf]
theorem fe (h : Frame V b e f) : inner ℝ f e = 0 := by rw [real_inner_comm, h.ef]

/-- Vectors of the subspace orthogonal to `e` are combinations of `b` and `f`. -/
theorem span_of_perp (h : Frame V b e f) {v : E} (hv : v ∈ V) (hve : inner ℝ v e = 0) :
    ∃ p s : ℝ, v = p • b + s • f := by
  obtain ⟨p, q, s, h1⟩ := h.span v hv
  have h2 : q * inner ℝ e e = 0 := by
    rw [h1] at hve
    simpa [inner_add_left, real_inner_smul_left, h.be, h.fe] using hve
  have hq := (mul_eq_zero.1 h2).resolve_right h.ee.ne'
  exact ⟨p, s, by rw [h1, hq, zero_smul, add_zero]⟩

/-- Vectors of the subspace orthogonal to `b` and `f` are multiples of `e`. -/
theorem span_e (h : Frame V b e f) {v : E} (hv : v ∈ V) (hvb : inner ℝ b v = 0)
    (hvf : inner ℝ f v = 0) : ∃ q : ℝ, v = q • e := by
  obtain ⟨p, q, s, h1⟩ := h.span v hv
  have h2 : p * inner ℝ b b = 0 := by
    rw [h1] at hvb
    simpa [inner_add_right, real_inner_smul_right, h.be, h.bf] using hvb
  have h3 : s * inner ℝ f f = 0 := by
    rw [h1] at hvf
    simpa [inner_add_right, real_inner_smul_right, h.fe, h.fb] using hvf
  exact ⟨q, by rw [h1, (mul_eq_zero.1 h2).resolve_right h.bb.ne',
    (mul_eq_zero.1 h3).resolve_right h.ff.ne', zero_smul, zero_smul, zero_add, add_zero]⟩

end Frame

/-- The line of the edges does not depend on the pair of normals that defines it. -/
theorem line_eq {V : Submodule ℝ E} {b f σ : E} {p s k : ℝ} (hs : s ≠ 0)
    (hσ : σ = p • b + s • f) :
    (V ⊓ (ℝ ∙ σ)ᗮ) ⊓ (ℝ ∙ (b - k • σ))ᗮ = (V ⊓ (ℝ ∙ b)ᗮ) ⊓ (ℝ ∙ f)ᗮ := by
  ext v
  simp only [Submodule.mem_inf, mem_perp]
  have h1 : inner ℝ σ v = p * inner ℝ b v + s * inner ℝ f v := by
    rw [hσ, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have h2 : inner ℝ (b - k • σ) v = inner ℝ b v - k * inner ℝ σ v := by
    rw [inner_sub_left, real_inner_smul_left]
  constructor
  · rintro ⟨⟨hv, h3⟩, h4⟩
    rw [h2, h3, mul_zero, sub_zero] at h4
    rw [h1, h4, mul_zero, zero_add] at h3
    exact ⟨⟨hv, h4⟩, (mul_eq_zero.1 h3).resolve_left hs⟩
  · rintro ⟨⟨hv, h3⟩, h4⟩
    rw [h3, h4, mul_zero, mul_zero, zero_add] at h1
    exact ⟨⟨hv, h1⟩, by rw [h2, h3, h1, mul_zero, sub_zero]⟩

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] {Λ : Submodule ℤ E}
  [DiscreteTopology Λ] {X : Set E}

/-- **The neighboring facet is paired.** -/
theorem exists_side (hK : TileBody (voronoiCell Λ)) (hX : IsTranslativeTiling (voronoiCell Λ) X)
    {φ a ρ b e f x q : E} {κ : ℝ} {V : Submodule ℝ E} (hV : InFlat (face (voronoiCell Λ) φ) V)
    (hρ : InnerPt V (face (voronoiCell Λ) φ) ρ) (F : Frame V b e f)
    (hL : ∀ z ∈ face (voronoiCell Λ) φ,
      (z ∈ face (face (voronoiCell Λ) φ) b ↔ Tight Λ z b))
    (hbR : ∀ z ∈ face (face (voronoiCell Λ) φ) b, z - b ∈ face (voronoiCell Λ) φ)
    (hx : x ∈ face (face (face (voronoiCell Λ) φ) b) f) (hκ : κ ≠ 0)
    (hx' : x + κ • e ∈ face (face (face (voronoiCell Λ) φ) b) f)
    (hq : q ∈ face (face (voronoiCell Λ) φ) b) (hqx : inner ℝ f q < inner ℝ f x)
    (h0 : ZeroAlong V (mult (face (voronoiCell Λ) φ) (diff a (ind X))))
    (hne : ¬ ZeroAlong ((V ⊓ (ℝ ∙ b)ᗮ) ⊓ (ℝ ∙ f)ᗮ)
      (mult (face (face (face (voronoiCell Λ) φ) b) f) (diff b (diff a (ind X))))) :
    ∃ r ∈ V, inner ℝ r e = 0 ∧ 0 < inner ℝ r f ∧
      (∀ z ∈ face (face (face (voronoiCell Λ) φ) b) f,
        Tight Λ z r ∧ z - r ∈ face (voronoiCell Λ) φ) ∧
      ∃ z ∈ face (voronoiCell Λ) φ, Tight Λ z r ∧ inner ℝ b z < inner ℝ b x := by
  set R := face (voronoiCell Λ) φ with hR
  set L := face R b with hLdef
  set A := face L f with hA
  have hRp : IsPolytope R := hK.isPolytope.face φ
  have hη := hX.locallyFinite.diff a
  have hxL : x ∈ L := hx.1
  have hxR : x ∈ R := hxL.1
  have hqR : q ∈ R := hq.1
  obtain ⟨ψ, hψ⟩ := hRp.face_face b f
  rw [← hLdef, ← hA] at hψ
  obtain ⟨σ, hσV, hσ0, ⟨r₀, hr₀⟩, hAS, hqS⟩ := hRp.exists_facet_in hV hρ hqR
    (show q ∉ face R ψ by rw [← hψ]; exact fun h => absurd (h.2 x hxL) (not_le.2 hqx))
  rw [← hψ] at hAS
  have hxS := hAS hx
  have hσe : inner ℝ σ e = 0 := by
    have h1 := inner_eq_of_mem_face (hAS hx') hxS
    rw [inner_add_right, real_inner_smul_right] at h1
    exact (mul_eq_zero.1 (by linarith : κ * inner ℝ σ e = 0)).resolve_left hκ
  obtain ⟨p, s, hσ⟩ := F.span_of_perp hσV hσe
  have hσv : ∀ v, inner ℝ σ v = p * inner ℝ b v + s * inner ℝ f v := fun v => by
    rw [hσ, inner_add_left, real_inner_smul_left, real_inner_smul_left]
  have hbq : inner ℝ b q = inner ℝ b x := inner_eq_of_mem_face hq hxL
  have hσq : inner ℝ σ q < inner ℝ σ x :=
    lt_of_le_of_ne (hxS.2 q hqR) fun h => hqS (mem_face_of_eq hxS hqR h)
  have hs : 0 < s := by
    rw [hσv, hσv, hbq] at hσq
    by_contra h
    push Not at h
    nlinarith
  have hp : 0 ≤ p := by
    have h1 := hxS.2 _ (hbR x hxL)
    rw [inner_sub_right, hσv b, F.fb, mul_zero, add_zero] at h1
    by_contra h
    have := F.bb
    nlinarith
  -- on the neighboring facet, `b` is a normal of the edge
  set k := inner ℝ b σ / inner ℝ σ σ with hk
  have hσσ : 0 < inner ℝ σ σ := real_inner_self_pos.2 hσ0
  set n := b - k • σ with hn
  have hnσ : inner ℝ σ n = 0 := by
    rw [hn, inner_sub_right, real_inner_smul_right, hk, div_mul_cancel₀ _ hσσ.ne',
      real_inner_comm, sub_self]
  have hnV : n ∈ V ⊓ (ℝ ∙ σ)ᗮ := ⟨V.sub_mem F.hb (V.smul_mem _ hσV), mem_perp.2 hnσ⟩
  have hn0 : n ≠ 0 := by
    intro h
    have h1 : b = k • σ := sub_eq_zero.1 h
    have h2 : inner ℝ b f = k * (s * inner ℝ f f) := by
      nth_rw 1 [h1]
      rw [real_inner_smul_left, hσv f, F.bf, mul_zero, zero_add]
    rw [F.bf] at h2
    have h3 : k = 0 := (mul_eq_zero.1 h2.symm).resolve_right (mul_pos hs F.ff).ne'
    exact F.b0 (by rw [h1, h3, zero_smul])
  have hbn : 0 < inner ℝ b n := by
    have h1 : inner ℝ b n = inner ℝ n n := by
      have : b = n + k • σ := by rw [hn]; abel
      nth_rw 1 [this]
      rw [inner_add_left, real_inner_smul_left, hnσ, mul_zero, add_zero]
    rw [h1]; exact real_inner_self_pos.2 hn0
  -- a point of the facet away from `b`
  obtain ⟨δ, hδ, hδ1, hδ2⟩ := hr₀.exists_smul hnV
  have hfar : r₀ - δ • n ∈ face R σ ∧ inner ℝ b (r₀ - δ • n) < inner ℝ b x := by
    refine ⟨hδ2, ?_⟩
    have h1 := hxL.2 _ hδ1.1
    rw [inner_add_right, real_inner_smul_right] at h1
    rw [inner_sub_right, real_inner_smul_right]
    have := mul_pos hδ hbn
    linarith
  rcases dichotomy hK hX hV hσV hσ0 h0 with h1 | ⟨β, r, h1⟩ | ⟨h1, -⟩
  · exfalso
    have h2 := (h1 ▸ hxS : x ∈ face R (-σ)).2 q hqR
    rw [inner_neg_left, inner_neg_left] at h2
    linarith
  · -- the paired case
    obtain ⟨-, hr0, hrt⟩ := h1.lattice hK.isPolytope.isCompact
    have h2 : ∀ z ∈ face R σ, z - r ∈ face R (-σ) := fun z hz =>
      (h1.face_translate _).2 (by rwa [sub_add_cancel])
    have hrV : r ∈ V := by
      have := hV x hxR _ (h2 x hxS).1
      rwa [sub_sub_cancel] at this
    obtain ⟨l, hl⟩ := eq_smul_of_perp hσV hσ0 hrV fun w hw =>
      hr₀.inner_eq_zero (fun g hg =>
        (((hrt _ hr₀.mem.1).1 hr₀.mem).mem_face hr₀.mem.1.1).2 g hg.1.1) hw
    have hl0 : 0 < l := by
      have h3 := hxS.2 _ (h2 x hxS).1
      rw [inner_sub_right, hl, real_inner_smul_right] at h3
      have h4 : l ≠ 0 := fun h => hr0 (by rw [hl, h, zero_smul])
      refine lt_of_le_of_ne ?_ h4.symm
      by_contra h5
      nlinarith
    refine ⟨r, hrV, by rw [hl, real_inner_smul_left, hσe, mul_zero], ?_, fun z hz =>
      ⟨(hrt z hz.1.1).1 (hAS hz), (h2 z (hAS hz)).1⟩, _, hfar.1.1, (hrt _ hfar.1.1).1 hfar.1,
      hfar.2⟩
    rw [hl, real_inner_smul_left, hσv, F.bf, mul_zero, zero_add]
    exact mul_pos hl0 (mul_pos hs F.ff)
  · -- an unpaired neighbor would give the edge zero multiplicity
    exfalso
    obtain ⟨φ', hφ'⟩ := hK.isPolytope.face_face φ σ
    rw [← hR] at hφ'
    have hSV : InFlat (face R σ) (V ⊓ (ℝ ∙ σ)ᗮ) := hV.face σ
    have hbz : ∀ z ∈ face R σ, inner ℝ n z = inner ℝ b z - k * inner ℝ σ x := fun z hz => by
      rw [hn, inner_sub_left, real_inner_smul_left, inner_eq_of_mem_face hz hxS]
    have hface : face (face R σ) n = A := by
      ext z
      constructor
      · intro hz
        have h3 := hz.2 x hxS
        rw [hbz x hxS, hbz z hz.1] at h3
        have hzL : z ∈ L := mem_face_of_eq hxL hz.1.1 (le_antisymm (hxL.2 z hz.1.1) (by linarith))
        have h4 := inner_eq_of_mem_face hz.1 hxS
        rw [hσv, hσv, inner_eq_of_mem_face hzL hxL] at h4
        exact mem_face_of_eq hx hzL (mul_left_cancel₀ hs.ne' (by linarith))
      · intro hz
        refine ⟨hAS hz, fun z' hz' => ?_⟩
        rw [hbz z' hz', hbz z (hAS hz)]
        have := hz.1.2 z' hz'.1
        linarith
    have hline := line_eq (V := V) (k := k) hs.ne' hσ
    rw [hφ'] at hSV h1 hface
    have hrest := dichotomy hK hX hSV hnV hn0 h1
    rw [hface] at hrest
    have hb := (((hRp.face b).face f).isCompact).isBounded
    rcases hrest with h3 | ⟨β, u, h3⟩ | ⟨h3, -⟩
    · rw [h3, ← hφ'] at hx
      have h4 := hx.2 _ hfar.1
      rw [inner_neg_left, inner_neg_left, hbz _ hfar.1, hbz x hx.1] at h4
      linarith [hfar.2]
    · obtain ⟨-, hu0, hut⟩ := h3.lattice hK.isPolytope.isCompact
      have h4 := h3.face_translate
      rw [hface] at h4 hut
      have hxS' : x ∈ face (voronoiCell Λ) φ' := hφ' ▸ hxS
      have hxu := (hut x hxS').1 hx
      have huV : u ∈ V ⊓ (ℝ ∙ σ)ᗮ := by
        have h5 := hSV x hxS' _ ((h4 (x - u)).2 (by rwa [sub_add_cancel])).1
        rwa [sub_sub_cancel] at h5
      have hue : inner ℝ u e = 0 := by
        have h5 := (hut _ (hφ' ▸ hAS hx')).1 hx'
        have h6 := h5.2
        have h7 := hxu.2
        rw [inner_add_right, real_inner_smul_right] at h6
        exact (mul_eq_zero.1 (by linarith : κ * inner ℝ u e = 0)).resolve_left hκ
      obtain ⟨p', s', hu⟩ := F.span_of_perp huV.1 hue
      have huv : ∀ v, inner ℝ u v = p' * inner ℝ b v + s' * inner ℝ f v := fun v => by
        rw [hu, inner_add_left, real_inner_smul_left, real_inner_smul_left]
      have hbt := (hL x hxR).1 hxL
      have h5 := hxu.inner_nonneg hxR.1 hbt
      rw [huv, F.fb, mul_zero, add_zero] at h5
      have hp' : 0 ≤ p' := by
        by_contra h; have := F.bb; nlinarith
      have h6 := (hxu.mem_face hxR.1).2 q hqR.1
      rw [huv, huv, hbq] at h6
      have hs' : 0 ≤ s' := by
        by_contra h; nlinarith
      have h7 : inner ℝ σ u = 0 := mem_perp.1 huV.2
      rw [hσv, real_inner_comm, huv, real_inner_comm u f, huv, F.bf, F.fb] at h7
      have h8 : p * (p' * inner ℝ b b) + s * (s' * inner ℝ f f) = 0 := by linarith
      have h9 := mul_nonneg hp (mul_nonneg hp' F.bb.le)
      have h10 := mul_nonneg hs.le (mul_nonneg hs' F.ff.le)
      have h11 : s' = 0 := by
        have : s * (s' * inner ℝ f f) = 0 := by linarith
        exact (mul_eq_zero.1 ((mul_eq_zero.1 this).resolve_left hs.ne')).resolve_right F.ff.ne'
      rw [h11, zero_smul, add_zero] at hu
      have h12 : u = b := by
        have h13 := hxu.2
        have h14 := hbt.2
        rw [hu, real_inner_smul_left, real_inner_smul_left, real_inner_smul_right] at h13
        have hp0 : p' ≠ 0 := fun h => hu0 (by rw [hu, h, zero_smul])
        have h15 : p' * inner ℝ b b * (p' - 1) = 0 := by linear_combination -h13 + p' * h14
        have h16 := sub_eq_zero.1 ((mul_eq_zero.1 h15).resolve_left (mul_ne_zero hp0 F.bb.ne'))
        rw [hu, h16, one_smul]
      subst h12
      refine hne fun z => ?_
      refine ae_flat_congr (P := fun w => mult A (diff u (diff a (ind X))) w = 0) hline ?_
      filter_upwards [h1.constAlong.faceEq (hK.isPolytope.face φ') hSV hη n hnV hn0 z] with w hw
      rw [hface] at hw
      rw [mult_diff hη hb, hw, mult_translate h4, sub_self]
    · refine hne fun z => ?_
      refine ae_flat_congr (P := fun w => mult A (diff b (diff a (ind X))) w = 0) hline ?_
      filter_upwards [h3 z, h3 (z + b)] with w h4 h5
      rw [mult_diff hη hb, h4, add_right_comm, h5, sub_self]

end ErdosRogersStarNumber
