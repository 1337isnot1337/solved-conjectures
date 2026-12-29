import Conjectures.VolterraValues.Psh
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Pseudoconvex sets

Elementary constructions of pseudoconvex sets, the choice of pseudoconvex neighbourhoods of a
holomorphically convex compact set (Fact 3 of the written proof), and the transfer of the three
published theorems from `ℂ^N` to every finite dimensional complex space.
-/

open Set Metric Filter Topology Real

namespace VolterraValues

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedAddCommGroup F]
  [NormedSpace ℂ F] {Ω : Set E}

lemma psh_norm {f : E → F} [CompleteSpace F] (hΩ : IsOpen Ω) (hf : DifferentiableOn ℂ f Ω) :
    PSH (fun z => ((‖f z‖ : ℝ) : EReal)) Ω := by
  refine psh_of_continuous hf.continuousOn.norm fun a b hab => ?_
  have hd : DiffContOnCl ℂ (fun ζ : ℂ => f (a + ζ • b)) (ball 0 |1|) := by
    refine DifferentiableOn.diffContOnCl fun ζ hζ => ?_
    have h1 : a + ζ • b ∈ Ω := hab ζ (by
      have := closure_ball_subset_closedBall hζ; rwa [abs_one] at this)
    exact ((hf _ h1).differentiableAt (hΩ.mem_nhds h1)).comp_differentiableWithinAt ζ (by fun_prop)
  have h1 := hd.circleAverage
  have h2 : f a = circleAverage (fun ζ : ℂ => f (a + ζ • b)) 0 1 := by
    rw [h1]; simp
  rw [h2]
  exact norm_circleAverage_le_circleAverage_norm

lemma psh_mul_real {f : E → ℝ} (h : PSH (fun z => (f z : EReal)) Ω) {c : ℝ} (hc : 0 < c) :
    PSH (fun z => ((c * f z : ℝ) : EReal)) Ω :=
  (h.const_mul hc).congr fun z _ => (EReal.coe_mul c (f z)).symm

lemma psh_max {f g : E → ℝ} (hf : PSH (fun z => (f z : EReal)) Ω)
    (hg : PSH (fun z => (g z : EReal)) Ω) : PSH (fun z => ((max (f z) (g z) : ℝ) : EReal)) Ω :=
  (hf.sup hg).congr fun _ _ => (EReal.coe_strictMono.monotone.map_max).symm

lemma psh_add_const {f : E → ℝ} (h : PSH (fun z => (f z : EReal)) Ω) (hf : ContinuousOn f Ω)
    (c : ℝ) : PSH (fun z => ((f z + c : ℝ) : EReal)) Ω := by
  refine psh_of_continuous (hf.add continuousOn_const) fun a b hab => ?_
  rw [circleAverage_add_const (continuousOn_disc hf hab)]
  linarith [h.le_average hf hab]

/-- The composition with `t ↦ 1 / (1 - t)`. -/
lemma psh_inv_one_sub {f : E → ℝ} (h : PSH (fun z => (f z : EReal)) Ω) (hf : ContinuousOn f Ω)
    (h1 : ∀ z ∈ Ω, f z < 1) : PSH (fun z => (((1 - f z)⁻¹ : ℝ) : EReal)) Ω := by
  have hc : ContinuousOn (fun z => (1 - f z)⁻¹) Ω :=
    (continuousOn_const.sub hf).inv₀ fun z hz => (sub_pos.2 (h1 z hz)).ne'
  refine psh_of_continuous hc fun a b hab => ?_
  set s := (1 - f a)⁻¹ with hs
  have ha : 0 < 1 - f a := sub_pos.2 (h1 a (mem_of_disc hab))
  -- the tangent line
  have hcl : ContinuousOn (fun ζ : ℂ => s ^ 2 * f (a + ζ • b)) (sphere 0 1) :=
    continuousOn_const.mul (continuousOn_disc hf hab)
  have h2 : circleAverage (fun ζ : ℂ => s ^ 2 * f (a + ζ • b) + (s - s ^ 2 * f a)) 0 1 ≤
      circleAverage (fun ζ : ℂ => (1 - f (a + ζ • b))⁻¹) 0 1 := by
    refine le_circleAverage (hcl.add continuousOn_const) (continuousOn_disc hc hab) fun ζ hζ => ?_
    have h3 : 0 < 1 - f (a + ζ • b) := sub_pos.2 (h1 _ (hab ζ (sphere_subset_closedBall hζ)))
    have h4 : (1 - f (a + ζ • b))⁻¹ - (s ^ 2 * f (a + ζ • b) + (s - s ^ 2 * f a)) =
        (f (a + ζ • b) - f a) ^ 2 * s ^ 2 * (1 - f (a + ζ • b))⁻¹ := by
      rw [hs]; field_simp; ring
    have h5 : 0 ≤ (f (a + ζ • b) - f a) ^ 2 * s ^ 2 * (1 - f (a + ζ • b))⁻¹ := by positivity
    linarith
  rw [circleAverage_add_const hcl] at h2
  have h6 : circleAverage (fun ζ : ℂ => s ^ 2 * f (a + ζ • b)) 0 1 =
      s ^ 2 * circleAverage (fun ζ : ℂ => f (a + ζ • b)) 0 1 := by
    simpa using circleAverage_fun_smul (a := s ^ 2) (f := fun ζ : ℂ => f (a + ζ • b)) (c := 0) (R := 1)
  rw [h6] at h2
  have h7 := mul_le_mul_of_nonneg_left (h.le_average hf hab) (sq_nonneg s)
  linarith

/-- `{ψ < 1}` is pseudoconvex for a continuous plurisubharmonic `ψ`. -/
lemma IsPseudoconvex.sublevel (hΩ : IsPseudoconvex Ω) {ψ : E → ℝ} (hψc : ContinuousOn ψ Ω)
    (hψ : PSH (fun z => (ψ z : EReal)) Ω) : IsPseudoconvex {z | z ∈ Ω ∧ ψ z < 1} := by
  obtain ⟨ho, φ, hφc, hφ, hφK⟩ := hΩ
  have hsub : {z | z ∈ Ω ∧ ψ z < 1} ⊆ Ω := fun z hz => hz.1
  have hinv : ContinuousOn (fun z => (1 - ψ z)⁻¹) {z | z ∈ Ω ∧ ψ z < 1} :=
    (continuousOn_const.sub (hψc.mono hsub)).inv₀ fun z hz => (sub_pos.2 hz.2).ne'
  refine ⟨hψc.isOpen_inter_preimage ho isOpen_Iio, fun z => max (φ z) (1 - ψ z)⁻¹,
    (hφc.mono hsub).sup hinv, psh_max (hφ.mono hsub) (psh_inv_one_sub (hψ.mono hsub)
      (hψc.mono hsub) fun z hz => hz.2), fun c => ?_⟩
  rcases le_or_gt c 0 with hc | hc
  · convert isCompact_empty
    refine eq_empty_of_forall_notMem fun z hz => ?_
    have h1 : 0 < (1 - ψ z)⁻¹ := inv_pos.2 (sub_pos.2 hz.1.2)
    exact absurd ((le_max_right _ _).trans hz.2) (not_le.2 (hc.trans_lt h1))
  · have h1 : {z | z ∈ {z | z ∈ Ω ∧ ψ z < 1} ∧ max (φ z) (1 - ψ z)⁻¹ ≤ c} =
        {z | z ∈ Ω ∧ φ z ≤ c} ∩ ψ ⁻¹' Iic (1 - c⁻¹) := by
      ext z
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨⟨h1, (le_max_left _ _).trans h3⟩, ?_⟩
        have h4 := inv_le_of_inv_le₀ (sub_pos.2 h2) ((le_max_right _ _).trans h3)
        change ψ z ≤ 1 - c⁻¹
        linarith
      · rintro ⟨⟨h1, h2⟩, h3⟩
        have h3' : ψ z ≤ 1 - c⁻¹ := h3
        have h4 : 0 < c⁻¹ := inv_pos.2 hc
        exact ⟨⟨h1, by linarith⟩, max_le h2 (inv_le_of_inv_le₀ hc (by linarith))⟩
    rw [h1]
    exact (hφK c).of_isClosed_subset ((hψc.mono fun z hz => hz.1).preimage_isClosed_of_isClosed
      (hφK c).isClosed isClosed_Iic) inter_subset_left

/-- The complement of the zero set of a holomorphic function is pseudoconvex. -/
lemma IsPseudoconvex.ne_zero (hΩ : IsPseudoconvex Ω) {g : E → ℂ} (hg : DifferentiableOn ℂ g Ω) :
    IsPseudoconvex {z | z ∈ Ω ∧ g z ≠ 0} := by
  obtain ⟨ho, φ, hφc, hφ, hφK⟩ := hΩ
  have hsub : {z | z ∈ Ω ∧ g z ≠ 0} ⊆ Ω := fun z hz => hz.1
  have hop : IsOpen {z | z ∈ Ω ∧ g z ≠ 0} :=
    hg.continuousOn.isOpen_inter_preimage ho isOpen_ne
  have hinv : DifferentiableOn ℂ (fun z => (g z)⁻¹) {z | z ∈ Ω ∧ g z ≠ 0} :=
    (hg.mono hsub).fun_inv fun z hz => hz.2
  refine ⟨hop, fun z => max (φ z) ‖(g z)⁻¹‖, (hφc.mono hsub).sup hinv.continuousOn.norm,
    psh_max (hφ.mono hsub) (psh_norm hop hinv), fun c => ?_⟩
  rcases le_or_gt c 0 with hc | hc
  · convert isCompact_empty
    refine eq_empty_of_forall_notMem fun z hz => ?_
    have h1 : 0 < ‖(g z)⁻¹‖ := norm_pos_iff.2 (inv_ne_zero hz.1.2)
    exact absurd ((le_max_right _ _).trans hz.2) (not_le.2 (hc.trans_lt h1))
  · have h1 : {z | z ∈ {z | z ∈ Ω ∧ g z ≠ 0} ∧ max (φ z) ‖(g z)⁻¹‖ ≤ c} =
        {z | z ∈ Ω ∧ φ z ≤ c} ∩ (fun z => ‖g z‖) ⁻¹' Ici c⁻¹ := by
      ext z
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨⟨h1, (le_max_left _ _).trans h3⟩, ?_⟩
        have h4 := (le_max_right _ _).trans h3
        rw [norm_inv] at h4
        exact inv_le_of_inv_le₀ (norm_pos_iff.2 h2) h4
      · rintro ⟨⟨h1, h2⟩, h3⟩
        have h3' : c⁻¹ ≤ ‖g z‖ := h3
        have h4 : 0 < ‖g z‖ := (inv_pos.2 hc).trans_le h3'
        refine ⟨⟨h1, norm_pos_iff.1 h4⟩, max_le h2 ?_⟩
        rw [norm_inv]; exact inv_le_of_inv_le₀ hc h3'
    rw [h1]
    exact (hφK c).of_isClosed_subset ((hg.continuousOn.norm.mono
      fun z hz => hz.1).preimage_isClosed_of_isClosed (hφK c).isClosed isClosed_Ici) inter_subset_left

/-- `D × ℂ` is pseudoconvex. -/
lemma IsPseudoconvex.prod_univ {D : Set E} (hD : IsPseudoconvex D) :
    IsPseudoconvex (D ×ˢ (univ : Set ℂ)) := by
  obtain ⟨ho, φ, hφc, hφ, hφK⟩ := hD
  have h1 : PSH (fun p : E × ℂ => (φ p.1 : EReal)) (D ×ˢ univ) := by
    have h := hφ.comp_affine (ContinuousLinearMap.fst ℂ E ℂ) 0
    simp only [ContinuousLinearMap.coe_fst', add_zero] at h
    exact h.mono fun p hp => hp.1
  have h2 : PSH (fun p : E × ℂ => ((‖p.2‖ : ℝ) : EReal)) (D ×ˢ univ) :=
    psh_norm (ho.prod isOpen_univ) (by fun_prop)
  refine ⟨ho.prod isOpen_univ, fun p => max (φ p.1) ‖p.2‖,
    (hφc.comp continuousOn_fst fun p hp => hp.1).sup (by fun_prop), psh_max h1 h2, fun c => ?_⟩
  convert (hφK c).prod (isCompact_closedBall (0 : ℂ) c) using 1
  ext p
  simp only [mem_ofPred_eq, mem_prod, mem_univ, and_true, max_le_iff, mem_closedBall_zero_iff,
    and_assoc]

/-- **Fact 3 of the written proof**, the part about pseudoconvex neighbourhoods. -/
lemma exists_pseudoconvex_nhd (hΩ : IsPseudoconvex Ω) {K ω : Set E} (hK : IsCompact K)
    (hKne : K.Nonempty) (hKΩ : K ⊆ Ω) (hconv : HolConvex K Ω) (hω : IsOpen ω) (hKω : K ⊆ ω) :
    ∃ W, IsPseudoconvex W ∧ K ⊆ W ∧ W ⊆ ω ∧ W ⊆ Ω := by
  have hΩ' := hΩ
  obtain ⟨ho, φ, hφc, hφ, hφK⟩ := hΩ
  obtain ⟨s, hs⟩ : ∃ s, ∀ z ∈ K, φ z < s := by
    obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn (hφc.mono hKΩ)
    exact ⟨B + 1, fun z hz => ((le_abs_self _).trans (hB z hz)).trans_lt (lt_add_one B)⟩
  -- the functions that separate
  have hsep : ∀ x ∈ {z | z ∈ Ω ∧ φ z ≤ s} \ ω, ∃ h : E → ℂ, DifferentiableOn ℂ h Ω ∧
      (∀ y ∈ K, ‖h y‖ < 1) ∧ 1 < ‖h x‖ := by
    intro x hx
    obtain ⟨h, hh, hhK⟩ := hconv x ⟨hx.1.1, fun h => hx.2 (hKω h)⟩
    obtain ⟨y₀, hy₀, hmax⟩ := hK.exists_isMaxOn hKne (hh.continuousOn.mono hKΩ).norm
    obtain ⟨t, ht1, ht2⟩ := exists_between (hhK y₀ hy₀)
    have ht0 : 0 < t := (norm_nonneg _).trans_lt ht1
    refine ⟨fun z => ((t⁻¹ : ℝ) : ℂ) * h z, hh.const_mul _, fun y hy => ?_, ?_⟩
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_mul_lt_iff₀ ht0,
        mul_one]
      exact (hmax hy).trans_lt ht1
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), lt_inv_mul_iff₀ ht0,
        mul_one]
      exact ht2
  choose! h hh hhK hhx using hsep
  have hC : IsCompact ({z | z ∈ Ω ∧ φ z ≤ s} \ ω) := (hφK s).diff hω
  obtain ⟨t, ht, hcov⟩ := hC.elim_nhds_subcover (fun x => {z | z ∈ Ω ∧ 1 < ‖h x z‖}) fun x hx =>
    ((hh x hx).continuousOn.norm.isOpen_inter_preimage ho isOpen_Ioi).mem_nhds ⟨hx.1.1, hhx x hx⟩
  -- the neighbourhood
  have hW : ∀ t' ⊆ t, IsPseudoconvex {z | (z ∈ Ω ∧ φ z + (1 - s) < 1) ∧ ∀ x ∈ t', ‖h x z‖ < 1} := by
    classical
    intro t'
    induction t' using Finset.induction_on with
    | empty =>
      intro _
      simpa using hΩ'.sublevel (hφc.add continuousOn_const) (psh_add_const hφ hφc (1 - s))
    | insert x t' _ ih =>
      intro ht'
      have h1 := ih ((Finset.subset_insert _ _).trans ht')
      have hx := ht x (ht' (Finset.mem_insert_self _ _))
      have hd := (hh x hx).mono fun z (hz : z ∈ {z | (z ∈ Ω ∧ φ z + (1 - s) < 1) ∧
        ∀ x ∈ t', ‖h x z‖ < 1}) => hz.1.1
      convert h1.sublevel hd.continuousOn.norm (psh_norm h1.1 hd) using 1
      ext z
      simp only [mem_ofPred_eq, Finset.forall_mem_insert]
      tauto
  refine ⟨_, hW t subset_rfl, fun z hz => ⟨⟨hKΩ hz, by linarith [hs z hz]⟩, fun x hx =>
    hhK x (ht x hx) z hz⟩, fun z hz => by_contra fun hzω => ?_, fun z hz => hz.1.1⟩
  obtain ⟨x, hx, hz'⟩ := mem_iUnion₂.1 (hcov ⟨⟨hz.1.1, by linarith [hz.1.2]⟩, hzω⟩)
  exact absurd (hz.2 x hx) (not_lt.2 hz'.2.le)

/-! ### Transfer to finite dimensional spaces -/

lemma IsPseudoconvex.equiv (e : E ≃L[ℂ] F) (hΩ : IsPseudoconvex Ω) :
    IsPseudoconvex (e.symm ⁻¹' Ω) := by
  obtain ⟨ho, φ, hφc, hφ, hφK⟩ := hΩ
  refine ⟨ho.preimage e.symm.continuous, fun z => φ (e.symm z),
    hφc.comp e.symm.continuous.continuousOn fun z hz => hz, ?_, fun c => ?_⟩
  · have h := hφ.comp_affine (e.symm : F →L[ℂ] E) 0
    simp only [add_zero] at h
    exact h
  · convert (hφK c).image e.continuous using 1
    ext z
    constructor
    · exact fun hz => ⟨e.symm z, hz, e.apply_symm_apply z⟩
    · rintro ⟨x, hx, rfl⟩
      simpa using hx

lemma HullTheoremOn.equiv (e : E ≃L[ℂ] F) (h : HullTheoremOn F) : HullTheoremOn E := by
  rintro Ω hΩ K hKΩ hK x hx ⟨ψ, hψ, hψx⟩
  obtain ⟨g, hg, hgx⟩ := h _ (hΩ.equiv e) (e '' K) (by rintro _ ⟨y, hy, rfl⟩; simpa using hKΩ hy)
    (hK.image e.continuous) (e x) (by simpa using hx) ⟨fun z => ψ (e.symm z), by
      have h := hψ.comp_affine (e.symm : F →L[ℂ] E) 0
      simp only [add_zero] at h
      exact h, by rintro _ ⟨y, hy, rfl⟩; simpa using hψx y hy⟩
  exact ⟨g ∘ e, hg.comp e.differentiable.differentiableOn fun z hz => by simpa using hz,
    fun y hy => hgx _ ⟨y, hy, rfl⟩⟩

lemma OkaWeilOn.equiv (e : E ≃L[ℂ] F) (h : OkaWeilOn F) : OkaWeilOn E := by
  intro Ω hΩ K hKΩ hK hconv U f hU hKU hf ε hε
  obtain ⟨g, hg, hgx⟩ := h _ (hΩ.equiv e) (e '' K) (by rintro _ ⟨y, hy, rfl⟩; simpa using hKΩ hy)
    (hK.image e.continuous) (fun x hx => by
      obtain ⟨g, hg, hgx⟩ := hconv (e.symm x) ⟨hx.1, fun h => hx.2 ⟨_, h, e.apply_symm_apply x⟩⟩
      exact ⟨g ∘ e.symm, hg.comp e.symm.differentiable.differentiableOn fun z hz => hz, by
        rintro _ ⟨y, hy, rfl⟩; simpa using hgx y hy⟩)
    (e.symm ⁻¹' U) (f ∘ e.symm) (hU.preimage e.symm.continuous)
    (by rintro _ ⟨y, hy, rfl⟩; simpa using hKU hy)
    (hf.comp e.symm.differentiable.differentiableOn fun z hz => hz) ε hε
  exact ⟨g ∘ e, hg.comp e.differentiable.differentiableOn fun z hz => by simpa using hz,
    fun y hy => by simpa using hgx _ ⟨y, hy, rfl⟩⟩

lemma CousinOneOn.equiv (e : E ≃L[ℂ] F) (h : CousinOneOn F) : CousinOneOn E := by
  intro A B hA hB hAB c hc
  obtain ⟨a, b, ha, hb, hab⟩ := h (e.symm ⁻¹' A) (e.symm ⁻¹' B) (hA.preimage e.symm.continuous)
    (hB.preimage e.symm.continuous) (hAB.equiv e) (c ∘ e.symm)
    (hc.comp e.symm.differentiable.differentiableOn fun z hz => hz)
  exact ⟨a ∘ e, b ∘ e, ha.comp e.differentiable.differentiableOn fun z hz => by simpa using hz,
    hb.comp e.differentiable.differentiableOn fun z hz => by simpa using hz,
    fun x hx => by simpa using hab (e x) (by simpa using hx)⟩

/-- Coordinates on a finite dimensional complex space. -/
noncomputable def coords (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] : E ≃L[ℂ] (Fin (Module.finrank ℂ E) → ℂ) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

/-! ### Sets in the plane -/

/-- Every open set in the plane is pseudoconvex. -/
theorem isPseudoconvex_plane {D : Set ℂ} (hD : IsOpen D) : IsPseudoconvex D := by
  have hn : ∀ U : Set ℂ, IsOpen U → PSH (fun z : ℂ => ((‖z‖ : ℝ) : EReal)) U := fun U hU =>
    psh_norm hU differentiableOn_id
  rcases (Dᶜ).eq_empty_or_nonempty with h | h
  · rw [compl_empty_iff] at h
    subst h
    refine ⟨isOpen_univ, fun z => ‖z‖, by fun_prop, hn _ isOpen_univ, fun c => ?_⟩
    convert isCompact_closedBall (0 : ℂ) c using 1
    ext z; simp
  have hcl : IsClosed Dᶜ := hD.isClosed_compl
  have hpos : ∀ z ∈ D, 0 < infDist z Dᶜ := fun z hz =>
    (hcl.notMem_iff_infDist_pos h).1 fun h => h hz
  have hc : ContinuousOn (fun z => (infDist z Dᶜ)⁻¹) D :=
    (continuous_infDist_pt _).continuousOn.inv₀ fun z hz => (hpos z hz).ne'
  refine ⟨hD, fun z => max ‖z‖ (infDist z Dᶜ)⁻¹, continuous_norm.continuousOn.sup hc,
    psh_max (hn D hD) (psh_of_continuous hc fun a b hab => ?_), fun c => ?_⟩
  · obtain ⟨w, hw, hwa⟩ := hcl.exists_infDist_eq_dist h a
    have hwd : DifferentiableOn ℂ (fun z => (z - w)⁻¹) D := DifferentiableOn.fun_inv (by fun_prop)
      fun z hz => sub_ne_zero.2 (by rintro rfl; exact hw hz)
    have h1 := (psh_norm hD hwd).le_average hwd.continuousOn.norm hab
    rw [hwa, dist_eq_norm, ← norm_inv]
    refine h1.trans (le_circleAverage (continuousOn_disc hwd.continuousOn.norm hab)
      (continuousOn_disc hc hab) fun ζ hζ => ?_)
    rw [norm_inv, ← dist_eq_norm]
    exact inv_anti₀ (hpos _ (hab ζ (sphere_subset_closedBall hζ))) (infDist_le_dist_of_mem hw)
  · rcases le_or_gt c 0 with hc0 | hc0
    · convert isCompact_empty
      refine eq_empty_of_forall_notMem fun z hz => ?_
      have h1 := inv_pos.2 (hpos z hz.1)
      exact absurd ((le_max_right _ _).trans hz.2) (not_le.2 (hc0.trans_lt h1))
    · have h1 : {z | z ∈ D ∧ max ‖z‖ (infDist z Dᶜ)⁻¹ ≤ c} =
          closedBall 0 c ∩ (fun z => infDist z Dᶜ) ⁻¹' Ici c⁻¹ := by
        ext z
        constructor
        · rintro ⟨h1, h3⟩
          exact ⟨mem_closedBall_zero_iff.2 ((le_max_left _ _).trans h3),
            inv_le_of_inv_le₀ (hpos z h1) ((le_max_right _ _).trans h3)⟩
        · rintro ⟨h1, h3⟩
          have h3' : c⁻¹ ≤ infDist z Dᶜ := h3
          refine ⟨by_contra fun hz => ?_, max_le (mem_closedBall_zero_iff.1 h1)
            (inv_le_of_inv_le₀ hc0 h3')⟩
          rw [infDist_zero_of_mem hz] at h3'
          exact absurd (inv_pos.2 hc0) (not_lt.2 h3')
      rw [h1]
      exact (isCompact_closedBall _ _).inter_right
        (isClosed_Ici.preimage (continuous_infDist_pt _))

end VolterraValues
