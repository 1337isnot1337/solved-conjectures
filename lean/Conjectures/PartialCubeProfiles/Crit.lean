import Conjectures.PartialCubeProfiles.Dil

/-! # When the mass constraint ceases to matter -/

open MeasureTheory Set Filter
open scoped ENNReal Topology NNReal

namespace PartialCubeProfiles

variable {d : ℕ} [NeZero d]

/-- The mass `∫ h²`. -/
noncomputable def mass (h : Eu d → ℝ) : ℝ≥0∞ := ∫⁻ x, ENNReal.ofReal (h x ^ 2)

/-- `h` is the minimiser of `I_p(t)`, and its cost is `I`. -/
structure Mini (p : ℝ) (t : ℝ≥0∞) (I : ℝ) (h : Eu d → ℝ) : Prop where
  cvr : Cvr p t I h
  min : ∀ (a : ℝ) (h' : Eu d → ℝ), Cvr p t a h' → I ≤ a

lemma Mini.cost (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p) {t : ℝ≥0∞} {I : ℝ} {h : Eu d → ℝ} (H : Mini p t I h) : Ip (d := d) p t = ENNReal.ofReal I :=
  Ip_eq hd hp H.cvr H.min

/-- **Above the mass `t_*` of the minimiser without mass constraint the constraint does not matter, and below it does.** -/
theorem cost_top_iff (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {I : ℝ} {h : Eu d → ℝ} (H : Mini p ∞ I h) {t : ℝ≥0∞} :
    Ip (d := d) p t = Ip (d := d) p ∞ ↔ mass h ≤ t := by
  constructor
  · intro he
    have ht : ENNReal.ofReal (tz d p) < t := by
      by_contra hcon
      rw [(Ip_top hd hp hp1).2 (not_lt.1 hcon), H.cost hd hp] at he; exact ENNReal.ofReal_ne_top he.symm
    obtain ⟨J, u, hJ, hu, hmin⟩ := exists_min hd hp hp1 ht
    rw [Ip_eq hd hp hu hmin, H.cost hd hp, ENNReal.ofReal_eq_ofReal_iff hJ.le (H.cvr.pos hd hp).le] at he
    subst he
    have h1 := min_unique hd hp ⟨hu.pr.mono le_rfl le_top, hu.cv⟩ H.cvr H.min
    have e : mass h = mass u := lintegral_congr_ae (h1.mono fun x hx => by simp only [hx])
    rw [e]; exact hu.pr.mass
  · intro ht
    refine le_antisymm ?_ (Ip_anti p le_top)
    rw [H.cost hd hp]
    exact Ip_le hd hp ⟨⟨H.cvr.pr.meas, H.cvr.pr.nonneg, H.cvr.pr.hom, ht⟩, H.cvr.cv⟩

/-- A competitor of finite mass. -/
lemma finite_comp (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {I : ℝ} (hI : 0 < I) (hlt : Ip (d := d) p ∞ < ENNReal.ofReal I) :
    ∃ (T : ℝ≥0∞) (J : ℝ) (u : Eu d → ℝ), T ≠ ∞ ∧ J < I ∧ Cvr p T J u := by
  have h1 : ContinuousWithinAt (fun q : ℝ × ℝ≥0∞ => Ip (d := d) q.1 q.2) (Ioo 0 1 ×ˢ univ) (p, ∞) := Ip_cont hd _ ⟨⟨hp, hp1⟩, mem_univ _⟩
  have h3 : Tendsto (fun n : ℕ => (p, (n : ℝ≥0∞))) atTop (𝓝[Ioo 0 1 ×ˢ univ] (p, ∞)) :=
    tendsto_nhdsWithin_iff.2 ⟨(tendsto_const_nhds (x := p)).prodMk_nhds ENNReal.tendsto_nat_nhds_top, Eventually.of_forall fun n => ⟨⟨hp, hp1⟩, mem_univ _⟩⟩
  have h2 := h1.tendsto.comp h3
  obtain ⟨T, hT⟩ := (h2.eventually_lt_const hlt).exists
  change Ip (d := d) p (T : ℝ≥0∞) < _ at hT
  have hT2 : ENNReal.ofReal (tz d p) < T := by
    by_contra hcon; rw [(Ip_top hd hp hp1).2 (not_lt.1 hcon)] at hT; exact not_top_lt hT
  obtain ⟨J, u, hJ, hu, hJmin⟩ := exists_min hd hp hp1 hT2
  rw [Ip_eq hd hp hu hJmin, ENNReal.ofReal_lt_ofReal_iff hI] at hT
  exact ⟨T, J, u, ENNReal.natCast_ne_top T, hT, hu⟩

lemma small_part {m t' : ℝ≥0∞} (hmt : m < t') {T : ℝ≥0∞} (hT : T ≠ ∞) : ∃ s : ℝ, 0 < s ∧ s < 1 ∧ ENNReal.ofReal (1 - s) * m + ENNReal.ofReal s * T < t' := by
  have hm : m ≠ ∞ := (hmt.trans_le le_top).ne
  lift m to ℝ≥0 using hm
  lift T to ℝ≥0 using hT
  have h3 : Tendsto (fun s : ℝ => ENNReal.ofReal ((1 - s) * m + s * T)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal ((1 - 0) * m + 0 * T))) :=
    ((ENNReal.continuous_ofReal.comp (by fun_prop : Continuous fun s : ℝ => (1 - s) * (m : ℝ) + s * T)).tendsto 0).mono_left nhdsWithin_le_nhds
  rw [sub_zero, one_mul, zero_mul, add_zero, ENNReal.ofReal_coe_nnreal] at h3
  have h4 : ∀ᶠ s : ℝ in 𝓝[>] 0, s < 1 := eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds one_pos)
  obtain ⟨s, h5, h6, h7⟩ := ((h3.eventually_lt_const hmt).and (h4.and self_mem_nhdsWithin)).exists
  have h7' : 0 < s := h7
  refine ⟨s, h7', h6, lt_of_eq_of_lt ?_ h5⟩
  rw [ENNReal.ofReal_add (mul_nonneg (by linarith) m.coe_nonneg) (mul_nonneg h7'.le T.coe_nonneg), ENNReal.ofReal_mul (show 0 ≤ 1 - s by linarith), ENNReal.ofReal_mul h7'.le,
    ENNReal.ofReal_coe_nnreal, ENNReal.ofReal_coe_nnreal]

/-- A minimiser improves as soon as more mass is allowed, unless its cost is already the least one. -/
lemma improve (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {t : ℝ≥0∞} {I : ℝ} {h : Eu d → ℝ} (H : Mini p t I h) (hlt : Ip (d := d) p ∞ < Ip (d := d) p t)
    {m t' : ℝ≥0∞} (hm : mass h ≤ m) (hmt : m < t') : Ip (d := d) p t' < Ip (d := d) p t := by
  have hI := H.cvr.pos hd hp
  rw [H.cost hd hp] at hlt ⊢
  obtain ⟨T, J, u, hTf, hT, hu⟩ := finite_comp hd hp hp1 hI hlt
  obtain ⟨s, hs0, h6, h5⟩ := small_part hmt hTf
  have hP : Prof h (2 * d * I) m := ⟨H.cvr.pr.meas, H.cvr.pr.nonneg, H.cvr.pr.hom, hm⟩
  obtain ⟨v, v1, v2⟩ := mix hd hP hu.pr hs0.le h6.le
  have h8 := cov_mix hd v1.hom.meas hP.hom.meas hu.pr.hom.meas hs0.le h6.le v2 1
  have h9 : Cvr p t' ((1 - s) * I + s * J) v := ⟨v1.mono (le_of_eq (by ring)) h5.le, by nlinarith [H.cvr.cv, hu.cv]⟩
  exact (Ip_le hd hp h9).trans_lt ((ENNReal.ofReal_lt_ofReal_iff hI).2 (by nlinarith))

/-- **Below `t_*` the whole mass is used**, and the cost decreases strictly. -/
theorem mass_used (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {I₀ : ℝ} {h₀ : Eu d → ℝ} (H₀ : Mini p ∞ I₀ h₀) {t : ℝ≥0∞} (ht : t < mass h₀) :
    (∀ {I : ℝ} {h : Eu d → ℝ}, Mini p t I h → mass h = t) ∧ (ENNReal.ofReal (tz d p) < t → ∀ t' > t, Ip (d := d) p t' < Ip (d := d) p t) := by
  have hlt : Ip (d := d) p ∞ < Ip (d := d) p t := lt_of_le_of_ne (Ip_anti p le_top) fun h => absurd ((cost_top_iff hd hp hp1 H₀).1 h.symm) (not_le.2 ht)
  constructor
  · intro I h H
    by_contra hne
    exact absurd (improve hd hp hp1 H hlt le_rfl (lt_of_le_of_ne H.cvr.pr.mass hne)) (lt_irrefl _)
  · intro h1 t' ht'
    obtain ⟨I, h, hI, h2, h3⟩ := exists_min hd hp hp1 h1
    exact improve hd hp hp1 ⟨h2, h3⟩ hlt h2.pr.mass ht'

/-- **The radius is not reduced by the constraint exactly if `b ≥ ρ_∞^d t_*`.** -/
theorem rho_eq_top_iff (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {I : ℝ} {h : Eu d → ℝ} (H : Mini p ∞ I h) {b : ℝ≥0∞} (hb : 0 < b) :
    rho d p b = rho d p ∞ ↔ ENNReal.ofReal (rho d p ∞ ^ d) * mass h ≤ b := by
  obtain ⟨h1, h2⟩ := rho_spec hd hp hp1 ENNReal.zero_lt_top
  obtain ⟨h3, h4⟩ := rho_spec hd hp hp1 hb
  have hc : ENNReal.ofReal (rho d p ∞ ^ d) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have e : ENNReal.ofReal (rho d p ∞ ^ d) * mass h ≤ b ↔ mass h ≤ b / ENNReal.ofReal (rho d p ∞ ^ d) := by
    rw [ENNReal.le_div_iff_mul_le (Or.inl hc) (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  have hc2 : ENNReal.ofReal (rho d p ∞ ^ (d - 2)) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have e2 : ∞ / ENNReal.ofReal (rho d p ∞ ^ d) = ∞ := ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top
  rw [e, ← cost_top_iff hd hp hp1 H]
  rw [Ca, e2] at h2
  constructor
  · intro h5
    rw [h5, Ca, ← h2] at h4
    exact (ENNReal.mul_right_inj hc2 ENNReal.ofReal_ne_top).1 h4
  · intro h5
    exact (exists_rho hd hp hp1 hb).unique ⟨h3, h4⟩ ⟨h1, by rw [Ca, h5, h2]⟩

end PartialCubeProfiles
