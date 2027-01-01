import Conjectures.PartialCubeProfiles.Cost

/-! # Dilations of profiles and the largest radius -/

open MeasureTheory Set Filter
open scoped ENNReal Topology NNReal

namespace PartialCubeProfiles

variable {d : ℕ}

lemma map_dil {s : ℝ} (hs : 0 < s) : Measure.map (fun x : Eu d => s • x) volume = ENNReal.ofReal ((s ^ d)⁻¹) • volume := by
  have := Measure.map_addHaar_smul (volume : Measure (Eu d)) hs.ne'
  rwa [finrank_euclideanSpace_fin, abs_of_pos (by positivity)] at this

lemma int_dil {s : ℝ} (hs : 0 < s) (f : Eu d → ℝ) : ∫ x, f (s • x) = (s ^ d)⁻¹ * ∫ x, f x := by
  have := Measure.integral_comp_smul (volume : Measure (Eu d)) f s
  rwa [finrank_euclideanSpace_fin, abs_of_pos (by positivity), smul_eq_mul] at this

lemma ae_dil {s : ℝ} (hs : 0 < s) {P : Eu d → Prop} (h : ∀ᵐ x, P x) : ∀ᵐ x, P (s • x) := by
  refine ae_of_ae_map (f := fun x : Eu d => s • x) (by fun_prop) ?_
  rw [map_dil hs]; exact Measure.ae_smul_measure h _

lemma memLp_dil {F : Type*} [NormedAddCommGroup F] {s : ℝ} (hs : 0 < s) {f : Eu d → F} {q : ℝ≥0∞} (hf : MemLp f q volume) : MemLp (fun x => f (s • x)) q volume := by
  have h1 : MemLp f q (Measure.map (fun x : Eu d => s • x) volume) := by
    rw [map_dil hs]; exact hf.smul_measure ENNReal.ofReal_ne_top
  exact (memLp_map_measure_iff h1.aestronglyMeasurable (by fun_prop)).1 h1

/-- Dilation of the energy and the mass. -/
lemma Prof.dil {h : Eu d → ℝ} {D : ℝ} {b : ℝ≥0∞} (H : Prof h D b) {s : ℝ} (hs : 0 < s) :
    Prof (fun x => h (s • x)) (s ^ 2 * (s ^ d)⁻¹ * D) (ENNReal.ofReal ((s ^ d)⁻¹) * b) := by
  have hm : Measurable fun x : Eu d => s • x := by fun_prop
  obtain ⟨h1, G, h2, h3, h4⟩ := H.hom
  refine ⟨H.meas.comp hm, fun x => H.nonneg _, ⟨memLp_dil hs h1, fun x => s • G (s • x), (memLp_dil hs h2).const_smul s, ?_, ?_⟩, ?_⟩
  · intro i φ hφ hc
    have a1 : Smooth fun x => φ (s⁻¹ • x) := hφ.comp (contDiff_const_smul s⁻¹)
    have a2 : HasCompactSupport fun x => φ (s⁻¹ • x) := hc.comp_smul (inv_ne_zero hs.ne')
    have a3 : ∀ x, pd i (fun x => φ (s⁻¹ • x)) x = s⁻¹ * pd i φ (s⁻¹ • x) := fun x => by
      have e1 : HasFDerivAt (fun x : Eu d => s⁻¹ • x) (s⁻¹ • ContinuousLinearMap.id ℝ (Eu d)) x := (hasFDerivAt_id x).const_smul s⁻¹
      have e2 := (hφ.differentiable (by simp) (s⁻¹ • x)).hasFDerivAt.comp x e1
      rw [pd, show (fun x => φ (s⁻¹ • x)) = φ ∘ fun x => s⁻¹ • x from rfl, e2.fderiv]
      simp [pd]
    have e := h3 i _ a1 a2
    simp only [a3] at e
    have e1 := int_dil (d := d) hs fun x => h x * (s⁻¹ * pd i φ (s⁻¹ • x))
    have e2 := int_dil (d := d) hs fun x => G x i * φ (s⁻¹ • x)
    simp only [inv_smul_smul₀ hs.ne'] at e1 e2
    have e3 : ∫ x, h (s • x) * pd i φ x = s * ∫ x, h (s • x) * (s⁻¹ * pd i φ x) := by
      rw [← integral_const_mul]; congr 1; funext x; field_simp
    have e4 : ∫ x, (s • G (s • x)) i * φ x = s * ∫ x, G (s • x) i * φ x := by
      rw [← integral_const_mul]; congr 1; funext x; rw [PiLp.smul_apply, smul_eq_mul]; ring
    rw [e3, e4, e1, e2, e]; ring
  · have e : ∀ x, ‖s • G (s • x)‖ ^ 2 = s ^ 2 * ‖G (s • x)‖ ^ 2 := fun x => by rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    simp only [e]
    rw [integral_const_mul, int_dil hs fun x => ‖G x‖ ^ 2, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left h4 (by positivity)
  · have := lintegral_map (μ := (volume : Measure (Eu d))) (H.meas.pow_const 2).ennreal_ofReal hm
    rw [map_dil hs, lintegral_smul_measure] at this
    rw [← this]; exact mul_le_mul_right H.mass _

variable [NeZero d]

lemma cov_dil (h : Eu d → ℝ) {s : ℝ} (hs : 0 < s) (a : ℝ) : cov a (fun x => h (s • x)) = (s ^ d)⁻¹ * cov (s * a) h := by
  rw [cov, cov, ← integral_indicator (Qb_closed _).measurableSet, ← integral_indicator (Qb_closed _).measurableSet, ← int_dil hs]
  congr 1; funext x
  have : s • x ∈ Qb d (s * a) ↔ x ∈ Qb d a := by
    simp only [Qb, mem_ofPred_eq, PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hs]
    exact forall_congr' fun i => mul_le_mul_iff_right₀ hs
  by_cases hx : x ∈ Qb d a
  · rw [indicator_of_mem hx, indicator_of_mem (this.2 hx)]; rfl
  · rw [indicator_of_notMem hx, indicator_of_notMem (fun h => hx (this.1 h))]

/-- **The constraints at radius `a`**: cost at most `c`, mass at most `b`, covering at least the fraction `p` of `[-a,a]^d`. -/
structure Fsb (p : ℝ) (b : ℝ≥0∞) (c a : ℝ) (H : Eu d → ℝ) : Prop where
  pr : Prof H (2 * d * c) b
  cv : p * (2 * a) ^ d ≤ cov a H

omit [NeZero d] in
lemma dil_mass {a : ℝ} (ha : 0 < a) (b : ℝ≥0∞) : ENNReal.ofReal ((a ^ d)⁻¹) * b = b / ENNReal.ofReal (a ^ d) := by
  rw [ENNReal.ofReal_inv_of_pos (by positivity), mul_comm, div_eq_mul_inv]

/-- Dilation to the unit cube. -/
lemma Fsb.cvr (hd : 3 ≤ d) {p : ℝ} {b : ℝ≥0∞} {c a : ℝ} (ha : 0 < a) {H : Eu d → ℝ} (h : Fsb p b c a H) :
    Cvr p (b / ENNReal.ofReal (a ^ d)) ((a ^ (d - 2))⁻¹ * c) fun x => H (a • x) := by
  refine ⟨(h.pr.dil ha).mono (le_of_eq ?_) (le_of_eq (dil_mass ha b)), ?_⟩
  · have : a ^ d = a ^ (d - 2) * a ^ 2 := by rw [← pow_add]; congr 1; omega
    rw [this]; field_simp
  · rw [cov_dil _ ha, mul_one]
    have := mul_le_mul_of_nonneg_left h.cv (show 0 ≤ (a ^ d)⁻¹ by positivity)
    refine le_trans (le_of_eq ?_) this
    rw [mul_pow]; field_simp

/-- Dilation from the unit cube. -/
lemma Cvr.fsb (hd : 3 ≤ d) {p : ℝ} {b : ℝ≥0∞} {c a : ℝ} (ha : 0 < a) {H : Eu d → ℝ} (h : Cvr p (b / ENNReal.ofReal (a ^ d)) c H) :
    Fsb p b (a ^ (d - 2) * c) a fun x => H (a⁻¹ • x) := by
  have had : 0 < a ^ d := by positivity
  refine ⟨(h.pr.dil (inv_pos.2 ha)).mono (le_of_eq ?_) (le_of_eq ?_), ?_⟩
  · have : a ^ d = a ^ (d - 2) * a ^ 2 := by rw [← pow_add]; congr 1; omega
    rw [inv_pow, inv_pow, inv_inv, this]; field_simp
  · rw [inv_pow, inv_inv]; exact ENNReal.mul_div_cancel (ENNReal.ofReal_pos.2 had).ne' ENNReal.ofReal_ne_top
  · rw [cov_dil _ (inv_pos.2 ha), inv_mul_cancel₀ ha.ne', inv_pow, inv_inv, mul_pow]
    have := mul_le_mul_of_nonneg_left h.cv had.le
    linarith

/-- **The cost at radius `a`**, `C_(p,b)(a) = a^(d-2) I_p(b/a^d)`. -/
noncomputable def Ca (d : ℕ) [NeZero d] (p : ℝ) (b : ℝ≥0∞) (a : ℝ) : ℝ≥0∞ := ENNReal.ofReal (a ^ (d - 2)) * Ip (d := d) p (b / ENNReal.ofReal (a ^ d))

lemma Ca_le (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p) {b : ℝ≥0∞} {c a : ℝ} (ha : 0 < a) {H : Eu d → ℝ} (h : Fsb p b c a H) : Ca d p b a ≤ ENNReal.ofReal c := by
  have h1 : 0 < a ^ (d - 2) := by positivity
  have := mul_le_mul_right (Ip_le hd hp (h.cvr hd ha)) (ENNReal.ofReal (a ^ (d - 2)))
  rwa [← ENNReal.ofReal_mul h1.le, mul_inv_cancel_left₀ h1.ne'] at this

/-- The cost at radius `a` is attained. -/
lemma Ca_attained (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {b : ℝ≥0∞} {c a : ℝ} (ha : 0 < a) (hc : 0 ≤ c) (h : Ca d p b a ≤ ENNReal.ofReal c) :
    ∃ H : Eu d → ℝ, Fsb p b c a H := by
  have h1 : 0 < a ^ (d - 2) := by positivity
  have h2 : ENNReal.ofReal (tz d p) < b / ENNReal.ofReal (a ^ d) := by
    by_contra hcon
    rw [Ca, (Ip_top hd hp hp1).2 (not_lt.1 hcon), ENNReal.mul_top (ENNReal.ofReal_pos.2 h1).ne'] at h
    exact ENNReal.ofReal_ne_top (top_le_iff.1 h)
  obtain ⟨I, H, hI, hH, hmin⟩ := exists_min hd hp hp1 h2
  rw [Ca, Ip_eq hd hp hH hmin, ← ENNReal.ofReal_mul h1.le, ENNReal.ofReal_le_ofReal_iff hc] at h
  have := hH.fsb hd ha
  exact ⟨_, this.pr.mono (mul_le_mul_of_nonneg_left h (by positivity)) le_rfl, this.cv⟩

/-- Below the critical cost both constraints hold with strict slack in the coverage. -/
lemma Ca_slack (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {b : ℝ≥0∞} {c a : ℝ} (ha : 0 < a) (h : Ca d p b a < ENNReal.ofReal c) :
    ∃ H : Eu d → ℝ, Prof H (2 * d * c) b ∧ p * (2 * a) ^ d < cov a H := by
  have h1 : 0 < a ^ (d - 2) := by positivity
  have h2 : ENNReal.ofReal (tz d p) < b / ENNReal.ofReal (a ^ d) := by
    by_contra hcon
    rw [Ca, (Ip_top hd hp hp1).2 (not_lt.1 hcon), ENNReal.mul_top (ENNReal.ofReal_pos.2 h1).ne'] at h
    exact not_top_lt h
  obtain ⟨I, H, hI, hH, hmin⟩ := exists_min hd hp hp1 h2
  rw [Ca, Ip_eq hd hp hH hmin, ← ENNReal.ofReal_mul h1.le, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (by positivity)] at h
  obtain ⟨H', t', h3, h4, h5⟩ := slack hd hp hp1 h2 hH (ε := (a ^ (d - 2))⁻¹ * (c - a ^ (d - 2) * I)) (mul_pos (by positivity) (by linarith))
  rw [show I + (a ^ (d - 2))⁻¹ * (c - a ^ (d - 2) * I) = (a ^ (d - 2))⁻¹ * c by field_simp; ring] at h4
  have h6 := (Cvr.mk (p := p) (h4.mono le_rfl h3.le) h5.le).fsb hd ha
  rw [mul_inv_cancel_left₀ h1.ne'] at h6
  refine ⟨_, h6.pr, ?_⟩
  rw [cov_dil _ (inv_pos.2 ha), inv_mul_cancel₀ ha.ne', inv_pow, inv_inv, mul_pow]
  have := mul_lt_mul_of_pos_left h5 (show 0 < a ^ d by positivity)
  linarith

lemma Ca_mono_b (p : ℝ) {b b' : ℝ≥0∞} (h : b ≤ b') (a : ℝ) : Ca d p b' a ≤ Ca d p b a :=
  mul_le_mul_right (Ip_anti p (ENNReal.div_le_div_right h _)) _

/-- The cost increases strictly with the radius where it is finite. -/
lemma Ca_strict (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {b : ℝ≥0∞} {a a' : ℝ} (ha : 0 < a) (haa : a < a') (hf : Ca d p b a < ∞) :
    Ca d p b a < Ca d p b a' := by
  have ha' := ha.trans haa
  have h1 : 0 < a ^ (d - 2) := by positivity
  have h2 : a ^ (d - 2) < a' ^ (d - 2) := pow_lt_pow_left₀ haa ha.le (by omega)
  have h3 : Ip (d := d) p (b / ENNReal.ofReal (a ^ d)) ≤ Ip (d := d) p (b / ENNReal.ofReal (a' ^ d)) :=
    Ip_anti p (ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ha.le haa.le d)) b)
  have h4 : Ip (d := d) p (b / ENNReal.ofReal (a ^ d)) ≠ ∞ := fun h => by
    rw [Ca, h, ENNReal.mul_top (ENNReal.ofReal_pos.2 h1).ne'] at hf; exact lt_irrefl _ hf
  refine lt_of_lt_of_le ?_ (mul_le_mul_right h3 _)
  rw [Ca, mul_comm, mul_comm (ENNReal.ofReal _)]
  exact ENNReal.mul_lt_mul_right (Ip_pos hd hp hp1 _).ne' h4 ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 h2)

lemma Ca_cont (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {b : ℝ≥0∞} : ContinuousOn (Ca d p b) (Ioi 0) := by
  intro a (ha : 0 < a)
  have h1 : Tendsto (fun a : ℝ => b / ENNReal.ofReal (a ^ d)) (𝓝 a) (𝓝 (b / ENNReal.ofReal (a ^ d))) :=
    ENNReal.Tendsto.div tendsto_const_nhds (Or.inr (ENNReal.ofReal_pos.2 (pow_pos ha d)).ne')
      (((ENNReal.continuous_ofReal.comp (continuous_pow d)).tendsto a)) (Or.inl ENNReal.ofReal_ne_top)
  have h2 := (Ip_cont hd (d := d) (p, b / ENNReal.ofReal (a ^ d)) ⟨⟨hp, hp1⟩, mem_univ _⟩).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨(tendsto_const_nhds (x := p)).prodMk_nhds h1, Eventually.of_forall fun a => ⟨⟨hp, hp1⟩, mem_univ _⟩⟩)
  refine ContinuousAt.continuousWithinAt ?_
  exact ENNReal.Tendsto.mul ((ENNReal.continuous_ofReal.comp (continuous_pow (d - 2))).tendsto a) (Or.inl (ENNReal.ofReal_pos.2 (pow_pos ha _)).ne')
    h2 (Or.inr ENNReal.ofReal_ne_top)

/-- **The radius `ρ(p,b)` exists and is unique.** -/
theorem exists_rho (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {b : ℝ≥0∞} (hb : 0 < b) : ∃! ρ : ℝ, 0 < ρ ∧ Ca d p b ρ = 1 := by
  have hdn : d - 2 ≠ 0 := by omega
  -- small radii
  obtain ⟨a₀, ha₀, h0⟩ : ∃ a₀ : ℝ, 0 < a₀ ∧ Ca d p b a₀ ≤ 1 := by
    have h1 : Tendsto (fun a : ℝ => b / ENNReal.ofReal (a ^ d)) (𝓝[>] 0) (𝓝 ∞) := by
      have h2 : Tendsto (fun a : ℝ => ENNReal.ofReal (a ^ d)) (𝓝[>] 0) (𝓝 0) := by
        have := ((ENNReal.continuous_ofReal.comp (continuous_pow d)).tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simpa [NeZero.ne d, Function.comp_def] using this
      have := ENNReal.Tendsto.div (tendsto_const_nhds (x := b)) (Or.inl hb.ne') h2 (Or.inl (by simp))
      rwa [ENNReal.div_zero hb.ne'] at this
    obtain ⟨a₁, h3, h4⟩ := ((h1.eventually_const_lt (ENNReal.ofReal_lt_top (r := tz d p))).and self_mem_nhdsWithin).exists
    have ha₁ : 0 < a₁ := h4
    have hfin : Ip (d := d) p (b / ENNReal.ofReal (a₁ ^ d)) ≠ ∞ := fun h => absurd h3 (not_lt.2 ((Ip_top hd hp hp1).1 h))
    have h5 : Tendsto (fun a : ℝ => ENNReal.ofReal (a ^ (d - 2)) * Ip (d := d) p (b / ENNReal.ofReal (a₁ ^ d))) (𝓝[>] 0) (𝓝 0) := by
      have h6 : Tendsto (fun a : ℝ => ENNReal.ofReal (a ^ (d - 2))) (𝓝[>] 0) (𝓝 0) := by
        have := ((ENNReal.continuous_ofReal.comp (continuous_pow (d - 2))).tendsto (0 : ℝ)).mono_left (nhdsWithin_le_nhds (s := Ioi 0))
        simpa [hdn, Function.comp_def] using this
      have := ENNReal.Tendsto.mul_const h6 (Or.inr hfin)
      rwa [zero_mul] at this
    obtain ⟨a, h7, h8, h9⟩ := ((h5.eventually_lt_const one_pos).and ((eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds ha₁)).and self_mem_nhdsWithin)).exists
    have ha : 0 < a := h9
    refine ⟨a, ha, le_trans (mul_le_mul_right (Ip_anti p ?_) _) h7.le⟩
    exact ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ha.le h8.le d)) b
  -- large radii
  obtain ⟨a₂, ha₂, h2⟩ : ∃ a₂ : ℝ, a₀ ≤ a₂ ∧ 1 ≤ Ca d p b a₂ := by
    obtain ⟨c, hc0, hc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (Ip_pos (d := d) hd hp hp1 ∞)
    have hc0' : (0 : ℝ) < c := by exact_mod_cast ENNReal.coe_pos.1 hc0
    have h3 : Tendsto (fun a : ℝ => a ^ (d - 2) * c) atTop atTop := (tendsto_pow_atTop hdn).atTop_mul_const hc0'
    obtain ⟨a, h4, h5, h6⟩ := ((h3.eventually_ge_atTop 1).and ((eventually_ge_atTop a₀).and (eventually_gt_atTop 0))).exists
    refine ⟨a, h5, ?_⟩
    calc (1 : ℝ≥0∞) ≤ ENNReal.ofReal (a ^ (d - 2) * c) := ENNReal.one_le_ofReal.2 h4
      _ = ENNReal.ofReal (a ^ (d - 2)) * c := by rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_coe_nnreal]
      _ ≤ _ := mul_le_mul_right (hc.le.trans (Ip_anti p le_top)) _
  obtain ⟨ρ, h3, h4⟩ := intermediate_value_Icc ha₂ ((Ca_cont hd hp hp1 (b := b)).mono fun x hx => lt_of_lt_of_le ha₀ hx.1) ⟨h0, h2⟩
  have hρ : 0 < ρ := ha₀.trans_le h3.1
  refine ⟨ρ, ⟨hρ, h4⟩, fun ρ' ⟨h5, h6⟩ => ?_⟩
  rcases lt_trichotomy ρ' ρ with h | h | h
  · have := Ca_strict hd hp hp1 h5 h (by rw [h6]; exact ENNReal.one_lt_top)
    rw [h6, h4] at this; exact absurd this (lt_irrefl _)
  · exact h
  · have := Ca_strict hd hp hp1 hρ h (by rw [h4]; exact ENNReal.one_lt_top)
    rw [h6, h4] at this; exact absurd this (lt_irrefl _)

/-- **The radius `ρ(p,b)`**, the solution of `C_(p,b)(ρ) = 1`. -/
noncomputable def rho (d : ℕ) [NeZero d] (p : ℝ) (b : ℝ≥0∞) : ℝ := by
  classical exact if h : ∃ ρ : ℝ, 0 < ρ ∧ Ca d p b ρ = 1 then h.choose else 0

lemma rho_spec (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {b : ℝ≥0∞} (hb : 0 < b) : 0 < rho d p b ∧ Ca d p b (rho d p b) = 1 := by
  have h := (exists_rho hd hp hp1 hb).exists
  rw [rho, dite_eq_left h]; exact h.choose_spec

/-- **The radius `ρ(p,b)` is the largest one at which the constraints can be met at cost one.** -/
theorem rho_iff (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {b : ℝ≥0∞} (hb : 0 < b) {a : ℝ} (ha : 0 < a) :
    (∃ H : Eu d → ℝ, Fsb p b 1 a H) ↔ a ≤ rho d p b := by
  obtain ⟨h1, h2⟩ := rho_spec hd hp hp1 hb
  constructor
  · rintro ⟨H, hH⟩
    have h3 := Ca_le hd hp ha hH
    rw [ENNReal.ofReal_one] at h3
    by_contra hcon
    have := Ca_strict hd hp hp1 h1 (not_le.1 hcon) (by rw [h2]; exact ENNReal.one_lt_top)
    rw [h2] at this; exact absurd h3 (not_le.2 this)
  · intro h
    refine Ca_attained hd hp hp1 ha zero_le_one ?_
    rw [ENNReal.ofReal_one]
    rcases h.eq_or_lt with h | h
    · rw [h, h2]
    · by_contra hcon
      by_cases hf : Ca d p b a < ∞
      · have := Ca_strict hd hp hp1 ha h hf
        rw [h2] at this; exact hcon this.le
      · have h3 : Ca d p b a = ∞ := not_lt_top_iff.1 hf
        have h4 : Ip (d := d) p (b / ENNReal.ofReal (a ^ d)) = ∞ := by
          by_contra hne; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hne h3
        have h5 := Ip_anti (d := d) p (ENNReal.div_le_div_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ ha.le h.le d)) b)
        rw [h4, top_le_iff] at h5
        rw [Ca, h5, ENNReal.mul_top (ENNReal.ofReal_pos.2 (pow_pos h1 _)).ne'] at h2
        exact ENNReal.top_ne_one h2

lemma Ca_lt (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {b : ℝ≥0∞} (hb : 0 < b) {a : ℝ} (ha : 0 < a) (h : a < rho d p b) : Ca d p b a < 1 := by
  obtain ⟨H, hH⟩ := (rho_iff hd hp hp1 hb ha).2 h.le
  have h3 := Ca_le hd hp ha hH
  have := Ca_strict hd hp hp1 ha h (h3.trans_lt ENNReal.ofReal_lt_top)
  rwa [(rho_spec hd hp hp1 hb).2] at this

/-- **At `ρ` the profile is unique.** That it uses all the energy is `rho_energy`. -/
theorem rho_unique (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {b : ℝ≥0∞} (hb : 0 < b) {H H' : Eu d → ℝ}
    (h : Fsb p b 1 (rho d p b) H) (h' : Fsb p b 1 (rho d p b) H') : ∀ᵐ x, H x = H' x := by
  obtain ⟨h1, h2⟩ := rho_spec hd hp hp1 hb
  have h3 : 0 < rho d p b ^ (d - 2) := by positivity
  have h4 := min_unique hd hp (h.cvr hd h1) (h'.cvr hd h1) fun a u hu => by
    have h5 := hu.fsb hd h1
    have h6 := Ca_le hd hp h1 h5
    rw [h2, ENNReal.one_le_ofReal] at h6
    rw [mul_one, inv_le_iff_one_le_mul₀ h3]; linarith
  have h5 := ae_dil (inv_pos.2 h1) h4
  simpa only [smul_inv_smul₀ h1.ne'] using h5

/-- No profile of less energy reaches `ρ`. -/
theorem rho_energy (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {b : ℝ≥0∞} (hb : 0 < b) {c : ℝ} {H : Eu d → ℝ}
    (h : Fsb p b c (rho d p b) H) : 1 ≤ c := by
  obtain ⟨h1, h2⟩ := rho_spec hd hp hp1 hb
  have h6 := Ca_le hd hp h1 h
  rwa [h2, ENNReal.one_le_ofReal] at h6

/-- **The optimal profile `H_(p,b)`.** -/
noncomputable def Hpb (d : ℕ) [NeZero d] (p : ℝ) (b : ℝ≥0∞) : Eu d → ℝ := by
  classical exact if h : ∃ H : Eu d → ℝ, Fsb p b 1 (rho d p b) H then h.choose else 0

lemma Hpb_spec (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {b : ℝ≥0∞} (hb : 0 < b) : Fsb p b 1 (rho d p b) (Hpb d p b) := by
  have h := (rho_iff hd hp hp1 hb (rho_spec hd hp hp1 hb).1).2 le_rfl
  rw [Hpb, dite_eq_left h]; exact h.choose_spec

/-- The radius is largest without a limit on the mass. -/
lemma rho_le_top (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {b : ℝ≥0∞} (hb : 0 < b) : rho d p b ≤ rho d p ∞ := by
  have h := Hpb_spec hd hp hp1 hb
  exact (rho_iff hd hp hp1 ENNReal.zero_lt_top (rho_spec hd hp hp1 hb).1).1 ⟨_, h.pr.mono le_rfl le_top, h.cv⟩

end PartialCubeProfiles
