import Conjectures.ErdosRogersStarNumber.Sites

/-!
# Dimension five

A lattice Voronoi cell in dimension five that satisfies the classical necessary conditions has
multiplicity `m ^ 5` after dilation by `m`, for every tiling by its translates. The tiling need not
be the lattice tiling.
-/

open Set Metric Topology MeasureTheory Filter Pointwise

namespace ErdosRogersStarNumber

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exposed normals of a set with an inner point separate it. -/
theorem not_face_eq_neg {Q : Set E} {n p q : E} (hp : p ∈ face Q n) (hq : q ∈ Q)
    (hqn : q ∉ face Q n) : face Q n ≠ face Q (-n) := by
  intro h
  have h1 := (h ▸ hp : p ∈ face Q (-n)).2 q hq
  rw [inner_neg_left, inner_neg_left, neg_le_neg_iff] at h1
  exact hqn (mem_face_of_eq hp hq (le_antisymm (hp.2 q hq) h1))

variable [FiniteDimensional ℝ E] {Λ : Submodule ℤ E} [DiscreteTopology Λ]

/-- At an inner point of a proper face of the facet of `a`, some tight vector is not a multiple of
`a`. -/
theorem exists_tight {a n ρ : E} (hn : n ∈ (ℝ ∙ a)ᗮ) (hn0 : n ≠ 0)
    (hρ : ρ ∈ face (face (voronoiCell Λ) a) n) :
    ∃ c, Tight Λ ρ c ∧ ∀ l : ℝ, c ≠ l • a := by
  by_contra hcon
  push Not at hcon
  have hnn : 0 < inner ℝ n n := real_inner_self_pos.2 hn0
  have hna := mem_perp.1 hn
  have h1 : Tendsto (fun c : ℝ => c • n) (𝓝[>] 0) (𝓝 0) :=
    ((by fun_prop : Continuous fun c : ℝ => c • n).tendsto' 0 0 (zero_smul _ _)).mono_left
      nhdsWithin_le_nhds
  obtain ⟨c, hc, hc0⟩ :=
    ((h1.eventually (voronoi_near hρ.1.1)).and self_mem_nhdsWithin).exists
  have hc0 : 0 < c := hc0
  have h2 := hc fun t ht => by
    obtain ⟨l, rfl⟩ := hcon t ht
    rw [real_inner_smul_left, real_inner_smul_right, hna, mul_zero, mul_zero]
  have h3 : ρ + c • n ∈ face (voronoiCell Λ) a := mem_face_of_eq hρ.1 h2 (by
    rw [inner_add_right, real_inner_smul_right, hna, mul_zero, add_zero])
  have h4 := hρ.2 _ h3
  rw [inner_add_right, real_inner_smul_right] at h4
  nlinarith

/-- **The pairing vector of `L` in the neighboring three-dimensional face.** Here `L` is a
two-dimensional face with tight orthogonal vectors `a` and `b`, no three orthogonal vectors are
tight along `L`, and `R` is a three-dimensional face in the facet of `a`, containing `L`, on which
`b` is not tight. If `u`, in the direction space of `R`, is tight along `L`, then `u = b`. -/
theorem pairing_eq {φ a b n u z ρ : E} (hz : z ∈ voronoiCell Λ) {P : Submodule ℝ E}
    (hP : Module.finrank ℝ P ≤ 3) (hzP : ∀ t, Tight Λ z t → t ∈ P)
    (hcube : ∀ d e f, Tight Λ z d → Tight Λ z e → Tight Λ z f → d ≠ 0 → e ≠ 0 → f ≠ 0 →
      inner ℝ d e = 0 → inner ℝ d f = 0 → inner ℝ e f = 0 → False)
    (ha : Tight Λ z a) (hb : Tight Λ z b) (hu : Tight Λ z u) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hu0 : u ≠ 0) (hab : inner ℝ a b = 0) (hn : n ∈ (ℝ ∙ a)ᗮ) (hn0 : n ≠ 0)
    (hR : face (face (voronoiCell Λ) a) n = face (voronoiCell Λ) φ)
    (hρ : InnerPt ((ℝ ∙ a)ᗮ ⊓ (ℝ ∙ n)ᗮ) (face (voronoiCell Λ) φ) ρ)
    (hzR : z ∈ face (voronoiCell Λ) φ) (huV : u ∈ (ℝ ∙ a)ᗮ ⊓ (ℝ ∙ n)ᗮ) (hbρ : ¬ Tight Λ ρ b) :
    u = b := by
  have hρK := hρ.mem.1
  have hρR := hR ▸ hρ.mem
  have hRV : InFlat (face (voronoiCell Λ) φ) ((ℝ ∙ a)ᗮ ⊓ (ℝ ∙ n)ᗮ) := by
    rw [← hR]; exact (face_inFlat _ a).face n
  obtain ⟨c, hcρ, hca⟩ := exists_tight hn hn0 hρR
  -- vectors tight at the inner point of `R`
  have hperp : ∀ t, Tight Λ ρ t → ∀ v ∈ (ℝ ∙ a)ᗮ ⊓ (ℝ ∙ n)ᗮ, inner ℝ t v = 0 := fun t ht v hv =>
    hρ.inner_eq_zero (fun g hg => (ht.mem_face hρK).2 g hg.1) hv
  have hup : ∀ t, Tight Λ ρ t → Tight Λ z t := fun t ht => ht.of_eq (by
    have := hperp t ht _ (hRV z hzR ρ hρ.mem)
    rwa [inner_sub_right, sub_eq_zero] at this)
  have hc := hup c hcρ
  have haρ : Tight Λ ρ a := ha.of_eq
    (inner_eq_of_mem_face hρR.1 (hR ▸ hzR : z ∈ face (face (voronoiCell Λ) a) n).1)
  have hau : inner ℝ a u = 0 := mem_perp.1 huV.1
  have hcu : inner ℝ c u = 0 := hperp c hcρ u huV
  have haa : 0 < inner ℝ a a := real_inner_self_pos.2 ha0
  have huu : 0 < inner ℝ u u := real_inner_self_pos.2 hu0
  have hc0 : c ≠ 0 := fun h => hca 0 (by rw [h, zero_smul])
  have hcc : 0 < inner ℝ c c := real_inner_self_pos.2 hc0
  have hca1 : c ≠ a := fun h => hca 1 (by rw [h, one_smul])
  have t0 : Tight Λ z 0 := tight_zero z
  have tab := (ha.add_iff hb).2 hab
  have tau := (ha.add_iff hu).2 hau
  have tcu := (hc.add_iff hu).2 hcu
  have huc : u ≠ c := fun h => by rw [← h] at hcu; exact huu.ne' hcu
  have hua : u ≠ a := fun h => by rw [h] at hau; exact haa.ne' hau
  have hauc : a + u ≠ c := fun h => by
    rw [← h, inner_add_left, hau, zero_add] at hcu; exact huu.ne' hcu
  have hba : b ≠ a := fun h => by rw [h] at hab; exact haa.ne' hab
  obtain ⟨κ, hadd, hinj⟩ := exists_class hP hz hzP
  have hκ0 : κ 0 = 0 := by
    have := hadd 0 0 t0 t0
    rwa [add_zero, left_eq_add] at this
  have hne : ∀ {s t}, Tight Λ z s → Tight Λ z t → s ≠ t → κ s ≠ κ t := fun hs ht h h' =>
    h (hinj _ _ hs ht h')
  have hne0 : ∀ {s}, Tight Λ z s → s ≠ 0 → κ s ≠ 0 := fun hs h => hκ0 ▸ hne hs t0 h
  rcases class_cases₁ (κ a) (κ c) (κ u) (κ b) ⟨hne0 ha ha0, hne0 hc hc0, hne hc ha hca1,
    hne0 hu hu0, hne hu ha hua, hne hu hc huc, hadd a u ha hu ▸ hne tau hc hauc, hne0 hb hb0,
    hne hb ha hba⟩ with h | h | h | h | h | h
  · exact absurd (hinj _ _ hb hc h ▸ hcρ) hbρ
  · rw [← hadd a b ha hb] at h
    have h1 := hinj _ _ tab hc h
    have h2 := (hcρ.sub_iff haρ).2 (by
      rw [← h1, inner_add_left, real_inner_comm a b, hab, add_zero])
    rw [← h1, add_sub_cancel_left] at h2
    exact absurd h2 hbρ
  · exact (hinj _ _ hb hu h).symm
  · rw [← hadd a u ha hu] at h
    rw [hinj _ _ hb tau h, inner_add_right, hau, add_zero] at hab
    exact absurd hab haa.ne'
  · rw [← hadd c u hc hu] at h
    rw [hinj _ _ hb tcu h, inner_add_right, hau, add_zero] at hab
    exact (hcube a c u ha hc hu ha0 hc0 hu0 hab hau hcu).elim
  · rw [← hadd a b ha hb, ← hadd c u hc hu] at h
    have h1 := congrArg (inner ℝ a) (hinj _ _ tab tcu h)
    rw [inner_add_right, inner_add_right, hab, hau, add_zero, add_zero] at h1
    have h2 := (hc.sub_iff ha).2 (by rw [real_inner_comm, h1])
    exact (hcube a u (c - a) ha hu h2 ha0 hu0 (sub_ne_zero.2 hca1) hau
      (by rw [inner_sub_right, h1, sub_self])
      (by rw [inner_sub_right, real_inner_comm, hcu, real_inner_comm, hau, sub_self])).elim

/-- **Two orthogonal pairs.** If `a`, `b` are orthogonal and tight at `z`, and `c`, `d` are tight at
`z`, not tight at a point where `a` and `b` are, with `a ⟂ c` and `b ⟂ d`, then three nonzero tight
vectors at `z` are orthogonal to each other. -/
theorem exists_cube {a b c d z q : E} (hz : z ∈ voronoiCell Λ) {P : Submodule ℝ E}
    (hP : Module.finrank ℝ P ≤ 3) (hzP : ∀ t, Tight Λ z t → t ∈ P)
    (hcube : ∀ d e f, Tight Λ z d → Tight Λ z e → Tight Λ z f → d ≠ 0 → e ≠ 0 → f ≠ 0 →
      inner ℝ d e = 0 → inner ℝ d f = 0 → inner ℝ e f = 0 → False)
    (ha : Tight Λ z a) (hb : Tight Λ z b) (hc : Tight Λ z c) (hd : Tight Λ z d) (ha0 : a ≠ 0)
    (hb0 : b ≠ 0) (hab : inner ℝ a b = 0) (hac : inner ℝ a c = 0) (hbd : inner ℝ b d = 0)
    (hqa : Tight Λ q a) (hqb : Tight Λ q b) (hqc : ¬ Tight Λ q c) (hqd : ¬ Tight Λ q d) :
    False := by
  have hba' : inner ℝ b a = 0 := by rw [real_inner_comm, hab]
  have haa : 0 < inner ℝ a a := real_inner_self_pos.2 ha0
  have hba : b ≠ a := fun h => by rw [h] at hab; exact haa.ne' hab
  have t0 : Tight Λ z 0 := tight_zero z
  have tab := (ha.add_iff hb).2 hab
  have tac := (ha.add_iff hc).2 hac
  have tbd := (hb.add_iff hd).2 hbd
  have hqab := (hqa.add_iff hqb).2 hab
  have hq : ∀ {s t}, Tight Λ q t → ¬ Tight Λ q s → s ≠ t := fun ht hs h => hs (h ▸ ht)
  have hc0 : c ≠ 0 := hq (tight_zero q) hqc
  have hd0 : d ≠ 0 := hq (tight_zero q) hqd
  obtain ⟨κ, hadd, hinj⟩ := exists_class hP hz hzP
  have hκ0 : κ 0 = 0 := by
    have := hadd 0 0 t0 t0
    rwa [add_zero, left_eq_add] at this
  have hne : ∀ {s t}, Tight Λ z s → Tight Λ z t → s ≠ t → κ s ≠ κ t := fun hs ht h h' =>
    h (hinj _ _ hs ht h')
  have hne0 : ∀ {s}, Tight Λ z s → s ≠ 0 → κ s ≠ 0 := fun hs h => hκ0 ▸ hne hs t0 h
  rcases class_cases₂ (κ a) (κ b) (κ c) (κ d) ⟨hne0 ha ha0, hne0 hb hb0, hne hb ha hba,
    hne0 hc hc0, hne hc ha (hq hqa hqc), hne hc hb (hq hqb hqc),
    hadd a b ha hb ▸ hne hc tab (hq hqab hqc), hne0 hd hd0, hne hd ha (hq hqa hqd),
    hne hd hb (hq hqb hqd), hadd a b ha hb ▸ hne hd tab (hq hqab hqd)⟩ with h | h | h | h
  · rw [hinj _ _ hd hc h] at hbd
    exact hcube a b c ha hb hc ha0 hb0 hc0 hab hac hbd
  · rw [← hadd a c ha hc] at h
    rw [hinj _ _ hd tac h, inner_add_right, hba', zero_add] at hbd
    exact hcube a b c ha hb hc ha0 hb0 hc0 hab hac hbd
  · rw [← hadd b d hb hd] at h
    rw [← hinj _ _ tbd hc h, inner_add_right, hab, zero_add] at hac
    exact hcube a b d ha hb hd ha0 hb0 hd0 hab hac hbd
  · rw [← hadd b d hb hd, ← hadd a c ha hc] at h
    have h1 := congrArg (inner ℝ b) (hinj _ _ tbd tac h)
    rw [inner_add_right, inner_add_right, hbd, hba', add_zero, zero_add] at h1
    have h2 := (hc.sub_iff hb).2 (by rw [real_inner_comm, h1])
    exact hcube a b (c - b) ha hb h2 ha0 hb0 (sub_ne_zero.2 (hq hqb hqc)) hab
      (by rw [inner_sub_right, hac, hab, sub_self]) (by rw [inner_sub_right, h1, sub_self])

variable [MeasurableSpace E] [BorelSpace E] {X : Set E}

/-- A two-dimensional face `L` without central symmetry in the intersection of the facets of two
orthogonal lattice vectors `a`, `b`: the dilated equation holds, or the facet of `a` contains a
paired three-dimensional face that contains `L`. -/
theorem side_cases (hK : TileBody (voronoiCell Λ)) (hX : IsTranslativeTiling (voronoiCell Λ) X)
    (hE : Module.finrank ℝ E = 5) {ψ a b z q r₀ : E} {W : Submodule ℝ E}
    (hLW : InFlat (face (voronoiCell Λ) ψ) W) (hW : Module.finrank ℝ W = 2)
    (hz : InnerPt W (face (voronoiCell Λ) ψ) z)
    (hcube : ∀ d e f, Tight Λ z d → Tight Λ z e → Tight Λ z f → d ≠ 0 → e ≠ 0 → f ≠ 0 →
      inner ℝ d e = 0 → inner ℝ d f = 0 → inner ℝ e f = 0 → False)
    (ha : Tight Λ z a) (hb : Tight Λ z b) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (hab : inner ℝ a b = 0)
    (hr₀ : InnerPt (ℝ ∙ a)ᗮ (face (voronoiCell Λ) a) r₀) (hq : q ∈ voronoiCell Λ)
    (hqa : Tight Λ q a) (hqb : Tight Λ q b) (hqL : q ∉ face (voronoiCell Λ) ψ)
    (h0 : ZeroAlong (ℝ ∙ a)ᗮ (mult (face (voronoiCell Λ) a) (diff a (ind X)))) {m : ℕ}
    (hm : m ≠ 0) :
    ZeroAlong W (mult ((m : ℝ) • face (voronoiCell Λ) ψ) (diff b (diff a (ind X)))) ∨
      ∃ c, Tight Λ z c ∧ inner ℝ a c = 0 ∧ ¬ Tight Λ q c := by
  have hη := hX.locallyFinite.diff a
  have hzK := hz.mem.1
  have hWperp : ∀ t, Tight Λ z t → ∀ w ∈ W, inner ℝ t w = 0 := fun t ht w hw =>
    hz.inner_eq_zero (fun g hg => (ht.mem_face hzK).2 g hg.1) hw
  have hψW : ∀ w ∈ W, inner ℝ ψ w = 0 := fun w hw =>
    hz.inner_eq_zero (fun g hg => hz.mem.2 g hg.1) hw
  have hzP : ∀ t, Tight Λ z t → t ∈ Wᗮ := fun t ht =>
    (Submodule.mem_orthogonal' W t).2 (hWperp t ht)
  have hP : Module.finrank ℝ Wᗮ ≤ 3 := by
    have := Submodule.finrank_add_finrank_orthogonal W; omega
  have hqB := hqa.mem_face hq
  have hzB := ha.mem_face hzK
  have hLB : face (face (voronoiCell Λ) a) ψ = face (voronoiCell Λ) ψ := by
    ext x
    constructor
    · exact fun hx => mem_face_of_eq hz.mem hx.1.1
        (le_antisymm (hz.mem.2 x hx.1.1) (hx.2 z hzB))
    · refine fun hx => ⟨mem_face_of_eq hzB hx.1 ?_, fun g hg => hx.2 g hg.1⟩
      have := hWperp a ha _ (hLW x hx z hz.mem)
      rwa [inner_sub_right, sub_eq_zero] at this
  obtain ⟨n, hn, hn0, ⟨ρ, hρ⟩, hLR, hqR⟩ := (hK.isPolytope.face a).exists_facet_in
    (face_inFlat _ a) hr₀ hqB (by rw [hLB]; exact hqL)
  rw [hLB] at hLR
  have hzR := hLR hz.mem
  rcases dichotomy hK hX (face_inFlat _ a) hn hn0 h0 with h1 | ⟨β, c, hp⟩ | ⟨h1, -⟩
  · exact absurd h1 (not_face_eq_neg hzR hqB hqR)
  · obtain ⟨-, -, hct⟩ := hp.lattice hK.isPolytope.isCompact
    exact Or.inr ⟨c, (hct z hzB).1 hzR, hp.inner_eq_zero, fun h => hqR ((hct q hqB).2 h)⟩
  left
  have hRV : InFlat (face (face (voronoiCell Λ) a) n) ((ℝ ∙ a)ᗮ ⊓ (ℝ ∙ n)ᗮ) :=
    (face_inFlat _ a).face n
  obtain ⟨φ, hφ⟩ := hK.isPolytope.face_face a n
  have hRa : ∀ x ∈ face (voronoiCell Λ) φ, x ∈ face (voronoiCell Λ) a := fun x hx =>
    (hφ ▸ hx : x ∈ face (face (voronoiCell Λ) a) n).1
  have hqR' : q ∉ face (voronoiCell Λ) φ := hφ ▸ hqR
  rw [hφ] at hρ hLR hzR h1 hRV
  set V := (ℝ ∙ a)ᗮ ⊓ (ℝ ∙ n)ᗮ with hV
  have hVdim : Module.finrank ℝ V = 3 := by
    have h2 := finrank_perp ha0
    have h3 := finrank_inf_eq hn hn0
    rw [hV]; omega
  have hρK := hρ.mem.1
  -- the facet of `b` does not contain this three-dimensional face
  have hbρ : ¬ Tight Λ ρ b := by
    intro h
    have h2 : V = (ℝ ∙ a)ᗮ ⊓ (ℝ ∙ b)ᗮ := by
      refine Submodule.eq_of_le_of_finrank_eq (fun v hv => ⟨hv.1, mem_perp.2
        (hρ.inner_eq_zero (fun g hg => (h.mem_face hρK).2 g hg.1) hv)⟩) ?_
      have h3 := finrank_perp ha0
      have h4 := finrank_inf_eq (mem_perp.2 hab) hb0
      omega
    have haρ : Tight Λ ρ a := hqa.of_eq (inner_eq_of_mem_face (hRa ρ hρ.mem) hqB)
    have h3 : q - ρ ∈ V := by
      rw [h2]
      refine ⟨mem_perp.2 ?_, mem_perp.2 ?_⟩ <;> rw [inner_sub_right]
      · linarith [haρ.2, hqa.2]
      · linarith [h.2, hqb.2]
    have h4 := hρ.inner_eq_zero (fun g hg => hρ.mem.2 g hg.1) h3
    rw [inner_sub_right, sub_eq_zero] at h4
    exact hqR' (mem_face_of_eq hρ.mem hq h4)
  -- `L` is a facet of the three-dimensional face
  obtain ⟨p, hpR, hpL⟩ : ∃ p ∈ face (voronoiCell Λ) φ, p ∉ face (voronoiCell Λ) ψ := by
    by_contra hcon
    push Not at hcon
    have h2 : V ≤ W := fun v hv => by
      obtain ⟨δ, hδ, h3, -⟩ := hρ.exists_smul hv
      have h4 := hLW _ (hcon _ h3) _ (hcon _ hρ.mem)
      rw [add_sub_cancel_left] at h4
      exact (W.smul_mem_iff hδ.ne').1 h4
    have := Submodule.finrank_mono h2
    omega
  have hRL : face (face (voronoiCell Λ) φ) ψ = face (voronoiCell Λ) ψ := by
    ext x
    exact ⟨fun hx => mem_face_of_eq hz.mem hx.1.1 (le_antisymm (hz.mem.2 x hx.1.1) (hx.2 z hzR)),
      fun hx => ⟨hLR hx, fun g hg => hx.2 g hg.1⟩⟩
  obtain ⟨n₂, hn₂, hn₂0, -, hLn, hpn⟩ := (hK.isPolytope.face φ).exists_facet_in hRV hρ hpR
    (by rw [hRL]; exact hpL)
  rw [hRL] at hLn
  have hWW : V ⊓ (ℝ ∙ n₂)ᗮ = W := by
    symm
    refine Submodule.eq_of_le_of_finrank_eq (fun w hw => ?_) ?_
    · obtain ⟨δ, hδ, h3, -⟩ := hz.exists_smul hw
      have h4 := hRV.face n₂ _ (hLn h3) _ (hLn hz.mem)
      rw [add_sub_cancel_left] at h4
      exact ((V ⊓ (ℝ ∙ n₂)ᗮ).smul_mem_iff hδ.ne').1 h4
    · have := finrank_inf_eq hn₂ hn₂0
      omega
  have hLeq : face (face (voronoiCell Λ) φ) n₂ = face (voronoiCell Λ) ψ := by
    refine Subset.antisymm (fun x hx => mem_face_of_eq hz.mem hx.1.1 ?_) hLn
    have h3 := hRV.face n₂ _ hx _ (hLn hz.mem)
    rw [hWW] at h3
    have h4 := hψW _ h3
    rwa [inner_sub_right, sub_eq_zero] at h4
  rcases dichotomy hK hX hRV hn₂ hn₂0 h1 with h2 | ⟨β, u, hp⟩ | ⟨h2, -⟩
  · exact absurd h2 (not_face_eq_neg (hLn hz.mem) hpR hpn)
  · obtain ⟨-, hu0, hut⟩ := hp.lattice hK.isPolytope.isCompact
    have hzu := (hut z hzR).1 (hLn hz.mem)
    have huV : u ∈ V := by
      have h3 := (hp.face_translate (z - u)).2 (by rw [sub_add_cancel]; exact hLn hz.mem)
      have h4 := hRV z hzR _ h3.1
      rwa [sub_sub_cancel] at h4
    have hub := pairing_eq hzK hP hzP hcube ha hb hzu ha0 hb0 hu0 hab hn hn0 hφ hρ hzR huV hbρ
    have h3 := paired_smul hK hX hRV hVdim hρ hn₂ hn₂0 hp h1 hm
    rwa [hWW, hLeq, hub] at h3
  · rw [hWW, hLeq] at h2
    have h3 := singleDilates_polygon hK hX hLW hW.le a h2 m hm
    intro y
    filter_upwards [h3 y, h3 (y + b)] with w h4 h5
    rw [mult_diff hη ((hK.isPolytope.face ψ).smul m).isCompact.isBounded, h4, add_right_comm, h5,
      sub_self]

/-- **Faces without central symmetry.** The dilated equation for two differences holds along each
two-dimensional face of the intersection of the facets of two orthogonal lattice vectors, when that
face is not centrally symmetric. -/
theorem nonsymmetric_smul (hK : TileBody (voronoiCell Λ))
    (hX : IsTranslativeTiling (voronoiCell Λ) X) (hE : Module.finrank ℝ E = 5) {ψ a b q r r' : E}
    {W : Submodule ℝ E} (hLW : InFlat (face (voronoiCell Λ) ψ) W) (hW : Module.finrank ℝ W = 2)
    (hns : ¬ ∃ c : E, ∀ x ∈ face (voronoiCell Λ) ψ, (2 : ℝ) • c - x ∈ face (voronoiCell Λ) ψ)
    (hLa : ∀ x ∈ face (voronoiCell Λ) ψ, Tight Λ x a)
    (hLb : ∀ x ∈ face (voronoiCell Λ) ψ, Tight Λ x b) (ha0 : a ≠ 0) (hb0 : b ≠ 0)
    (hab : inner ℝ a b = 0) (hr : InnerPt (ℝ ∙ a)ᗮ (face (voronoiCell Λ) a) r)
    (hr' : InnerPt (ℝ ∙ b)ᗮ (face (voronoiCell Λ) b) r') (hq : q ∈ voronoiCell Λ)
    (hqa : Tight Λ q a) (hqb : Tight Λ q b) (hqL : q ∉ face (voronoiCell Λ) ψ)
    (ha : ZeroAlong (ℝ ∙ a)ᗮ (mult (face (voronoiCell Λ) a) (diff a (ind X))))
    (hb : ZeroAlong (ℝ ∙ b)ᗮ (mult (face (voronoiCell Λ) b) (diff b (ind X)))) {m : ℕ}
    (hm : m ≠ 0) :
    ZeroAlong W (mult ((m : ℝ) • face (voronoiCell Λ) ψ) (diff b (diff a (ind X)))) := by
  by_cases hin : ∃ z, InnerPt W (face (voronoiCell Λ) ψ) z
  swap
  · exact zeroAlong_smul_of_not_innerPt (hK.isPolytope.face ψ) hLW hin
      ((hX.locallyFinite.diff a).diff b) (by positivity)
  obtain ⟨z, hz⟩ := hin
  have hcube : ∀ d e f, Tight Λ z d → Tight Λ z e → Tight Λ z f → d ≠ 0 → e ≠ 0 → f ≠ 0 →
      inner ℝ d e = 0 → inner ℝ d f = 0 → inner ℝ e f = 0 → False :=
    fun d e f hd he hf hd0 he0 hf0 h1 h2 h3 =>
      hns (symmetric_of_cube hE hLW hW hz hd he hf hd0 he0 hf0 h1 h2 h3)
  have hza := hLa z hz.mem
  have hzb := hLb z hz.mem
  have hba : inner ℝ b a = 0 := by rw [real_inner_comm, hab]
  rcases side_cases hK hX hE hLW hW hz hcube hza hzb ha0 hb0 hab hr hq hqa hqb hqL ha hm with
    h | ⟨c, hc, hac, hqc⟩
  · exact h
  rcases side_cases hK hX hE hLW hW hz hcube hzb hza hb0 ha0 hba hr' hq hqb hqa hqL hb hm with
    h | ⟨d, hd, hbd, hqd⟩
  · rwa [diff_comm] at h
  have hzP : ∀ t, Tight Λ z t → t ∈ Wᗮ := fun t ht => (Submodule.mem_orthogonal' W t).2
    fun w hw => hz.inner_eq_zero (fun g hg => (ht.mem_face hz.mem.1).2 g hg.1) hw
  have hP : Module.finrank ℝ Wᗮ ≤ 3 := by
    have := Submodule.finrank_add_finrank_orthogonal W; omega
  exact (exists_cube hz.mem.1 hP hzP hcube hza hzb hc hd ha0 hb0 hab hac hbd hqa hqb hqc hqd).elim

omit [FiniteDimensional ℝ E] [DiscreteTopology Λ] [MeasurableSpace E] [BorelSpace E] in
/-- The vector that carries a facet of the cell to its opposite pairs these facets. -/
theorem paired_facet {β t : E} (hβ : β ≠ 0) (hfac : IsFacet (voronoiCell Λ) β)
    (ht : ∀ u, u ∈ face (voronoiCell Λ) (-β) ↔ u + t ∈ face (voronoiCell Λ) β) :
    Paired (voronoiCell Λ) 0 β β t where
  ne_zero := hβ
  isFacet := hfac
  translate := ht
  inner_eq_zero := inner_zero_left _
  face_eq := by rw [face_zero, inter_eq_right.2 (face_subset _ _)]
  face_neg_eq := by rw [face_zero, inter_eq_right.2 (face_subset _ _)]

omit [MeasurableSpace E] [BorelSpace E] in
/-- A facet of the cell is the facet of a lattice vector. -/
theorem facet_lattice (hK : TileBody (voronoiCell Λ)) {β t : E} (hβ : β ≠ 0)
    (hfac : IsFacet (voronoiCell Λ) β)
    (ht : ∀ u, u ∈ face (voronoiCell Λ) (-β) ↔ u + t ∈ face (voronoiCell Λ) β) :
    t ≠ 0 ∧ (ℝ ∙ t)ᗮ = (ℝ ∙ β)ᗮ ∧ face (voronoiCell Λ) β = face (voronoiCell Λ) t ∧
      ∀ q ∈ voronoiCell Λ, (q ∈ face (voronoiCell Λ) t ↔ Tight Λ q t) := by
  have hp := paired_facet hβ hfac ht
  obtain ⟨-, ht0, htt⟩ := hp.lattice hK.isPolytope.isCompact
  obtain ⟨r, hr⟩ := hfac
  obtain ⟨-, h1, h2⟩ := hp.normal hK.isPolytope.isCompact (V := ⊤) (r := r) (inFlat_top _) trivial hβ
    (by rwa [top_inf_eq, face_zero])
  rw [face_zero] at h2 htt
  exact ⟨ht0, h1, h2, fun q hq => by rw [← h2]; exact htt q hq⟩

/-- **The facet equations dilate in dimension five.** -/
theorem facet_smul_five (hK : TileBody (voronoiCell Λ))
    (hX : IsTranslativeTiling (voronoiCell Λ) X) (hE : Module.finrank ℝ E = 5) {β a : E}
    (hβ : β ≠ 0) (hfac : IsFacet (voronoiCell Λ) β)
    (hat : ∀ u, u ∈ face (voronoiCell Λ) (-β) ↔ u + a ∈ face (voronoiCell Λ) β) {m : ℕ}
    (hm : m ≠ 0) :
    ZeroAlong (ℝ ∙ β)ᗮ (mult ((m : ℝ) • face (voronoiCell Λ) β) (diff a (ind X))) := by
  have hm0 : (0 : ℝ) < m := by positivity
  have h0 := facet_zero hK hX hβ hat
  obtain ⟨ha0, h1, h2, hta⟩ := facet_lattice hK hβ hfac hat
  obtain ⟨r, hr⟩ := hfac
  rw [← h1, h2] at h0 hr ⊢
  have hBV : InFlat (face (voronoiCell Λ) a) (ℝ ∙ a)ᗮ := face_inFlat _ a
  have hdim := finrank_perp ha0
  refine smul_of_facets hK hX hBV hm h0 (fun n hn hn0 h => ?_) fun n hn hn0 β' b hp hG0 => ?_
  · -- an unpaired facet
    obtain ⟨φ', hφ'⟩ := hK.isPolytope.face_face a n
    have h3 := hBV.face n
    rw [hφ'] at h h3 ⊢
    exact singleDilates_three hK hX h3 (by have := finrank_inf_lt hn hn0; omega) a h m hm
  -- a facet paired by `b`
  have hBp : IsPolytope (face (voronoiCell Λ) a) := hK.isPolytope.face a
  have hT := (hX.locallyFinite.diff a).diff b
  by_cases hin : ∃ s, InnerPt ((ℝ ∙ a)ᗮ ⊓ (ℝ ∙ n)ᗮ) (face (face (voronoiCell Λ) a) n) s
  swap
  · exact zeroAlong_smul_of_not_innerPt (hBp.face n) (hBV.face n) hin hT hm0
  obtain ⟨s, hs⟩ := hin
  obtain ⟨-, hb0, hbt⟩ := hp.lattice hK.isPolytope.isCompact
  obtain ⟨hbV, h3, h4⟩ := hp.normal hK.isPolytope.isCompact hBV hn hn0 hs
  have hab : inner ℝ a b = 0 := hp.inner_eq_zero
  -- the facet of `b`
  have hbz := facet_zero hK hX hp.ne_zero hp.translate
  obtain ⟨-, h5, h6, -⟩ := facet_lattice hK hp.ne_zero hp.isFacet hp.translate
  obtain ⟨r', hr'⟩ := hp.isFacet
  rw [← h5, h6] at hbz hr'
  rw [h4] at hbt hG0 ⊢
  rw [← h3] at hG0 ⊢
  set G := face (face (voronoiCell Λ) a) b with hG
  have hGp : IsPolytope G := hBp.face b
  have hGV : InFlat G ((ℝ ∙ a)ᗮ ⊓ (ℝ ∙ b)ᗮ) := hBV.face b
  have hdimG := finrank_inf_eq hbV hb0
  have hGa : ∀ x ∈ G, Tight Λ x a := fun x hx => (hta x hx.1.1).1 hx.1
  have hGb : ∀ x ∈ G, Tight Λ x b := fun x hx => (hbt x hx.1).1 hx
  have hGsym : ∀ x ∈ G, (2 : ℝ) • ((1 / 2 : ℝ) • (a + b)) - x ∈ G := by
    intro x hx
    have hxa := hGa x hx
    have hxb := hGb x hx
    rw [smul_smul, mul_one_div_cancel two_ne_zero, one_smul]
    have h7 := voronoi_neg (((hxa.add_iff hxb).2 hab).sub_mem hx.1.1)
    rw [neg_sub] at h7
    have h8 : a + b - x ∈ face (voronoiCell Λ) a := (hta _ h7).2 ⟨hxa.1, by
      rw [inner_sub_right, inner_add_right, hab]; linarith [hxa.2]⟩
    refine (hbt _ h8).2 ⟨hxb.1, ?_⟩
    rw [inner_sub_right, inner_add_right, real_inner_comm a b, hab]; linarith [hxb.2]
  refine hG0.smul hGp.isCompact hGV hT hm0 (FaceEq.constAlong (hGp.smul _) (hGV.smul _) hT ?_)
  intro f hf hf0 y
  rw [face_smul hm0, face_smul hm0]
  have hdimL := finrank_inf_eq hf hf0
  -- the faces without central symmetry
  have key : ∀ g, g ∈ (ℝ ∙ a)ᗮ ⊓ (ℝ ∙ b)ᗮ → g ≠ 0 →
      (¬ ∃ c : E, ∀ x ∈ face G g, (2 : ℝ) • c - x ∈ face G g) →
      ZeroAlong (((ℝ ∙ a)ᗮ ⊓ (ℝ ∙ b)ᗮ) ⊓ (ℝ ∙ g)ᗮ)
        (mult ((m : ℝ) • face G g) (diff b (diff a (ind X)))) := by
    intro g hg hg0 hns
    obtain ⟨q, hqG, hqL⟩ : ∃ q ∈ G, q ∉ face G g := by
      by_contra hcon
      push Not at hcon
      exact hns ⟨_, fun x hx => hcon _ (hGsym x hx.1)⟩
    have hdimg := finrank_inf_eq hg hg0
    have hLa : ∀ x ∈ face G g, Tight Λ x a := fun x hx => hGa x hx.1
    have hLb : ∀ x ∈ face G g, Tight Λ x b := fun x hx => hGb x hx.1
    have hLW := hGV.face g
    obtain ⟨φ₁, hφ₁⟩ := hK.isPolytope.face_face a b
    obtain ⟨ψ, hψ⟩ := hK.isPolytope.face_face φ₁ g
    rw [← hφ₁, ← hG] at hψ
    rw [hψ] at hns hqL hLa hLb hLW ⊢
    exact nonsymmetric_smul hK hX hE hLW (by omega) hns hLa hLb ha0 hb0 hab hr hr' hqG.1.1
      (hGa q hqG) (hGb q hqG) hqL h0 hbz hm
  by_cases hsym : ∃ c : E, ∀ x ∈ face G f, (2 : ℝ) • c - x ∈ face G f
  · obtain ⟨c, hc⟩ := hsym
    have ht := translate_of_symmetric hGsym hc
    have hbd := (hGp.face f).isCompact.isBounded
    refine telescope hbd ht hT hm (dilates_of_symmetric_polygon (hGp.face f) (hGV.face f)
      (by omega) hc _ (hT.diff _) (fun y => ?_) m hm) y
    filter_upwards [hG0.constAlong.faceEq hGp hGV hT f hf hf0 y] with w hw
    rw [mult_diff hT hbd, hw, mult_translate ht, sub_self]
  · have h7 : ¬ ∃ c : E, ∀ x ∈ face G (-f), (2 : ℝ) • c - x ∈ face G (-f) := by
      rintro ⟨c, hc⟩
      have ht := translate_of_symmetric hGsym hc
      refine hsym ?_
      have := symmetric_of_translate (n := f) (t := -((2 : ℝ) • c -
        (2 : ℝ) • ((1 / 2 : ℝ) • (a + b)))) hGsym fun u => ?_
      · exact this
      · rw [neg_neg] at ht
        rw [ht, neg_add_cancel_right]
    have h8 := key (-f) (Submodule.neg_mem _ hf) (neg_ne_zero.2 hf0) h7 y
    rw [neg_flat] at h8
    filter_upwards [key f hf hf0 hsym y, h8] with w h9 h10
    rw [h9, h10]

/-- **Multiplicity in dimension five**, for a lattice Voronoi cell that satisfies the classical
necessary conditions, and for every tiling by its translates. -/
theorem multiplicity_voronoi_five (hK : TileBody (voronoiCell Λ))
    (hX : IsTranslativeTiling (voronoiCell Λ) X) (hE : Module.finrank ℝ E = 5) {m : ℕ}
    (hm : 0 < m) : HasMultiplicity (voronoiCell Λ) X m :=
  multiplicity_of_facets hK hX hm fun _ _ hβ hfac ht => facet_smul_five hK hX hE hβ hfac ht hm.ne'

end ErdosRogersStarNumber
