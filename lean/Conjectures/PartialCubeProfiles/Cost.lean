import Conjectures.PartialCubeProfiles.Opt

/-! # Existence, uniqueness and continuity of the optimal cost -/

open MeasureTheory Set Filter
open scoped ENNReal Topology NNReal

namespace PartialCubeProfiles

variable {d : ℕ}

/-- The part of the cube within `s` of a face contains a slab of volume at least `s`. -/
lemma slab_vol (i₀ : Fin d) {s : ℝ} (hs : 0 < s) (hs1 : s < 1) : ENNReal.ofReal s ≤ volume {x : Eu d | x ∈ Qb d 1 ∧ 1 - s < x i₀} := by
  classical
  let J : Fin d → Set ℝ := fun i => if i = i₀ then Ioc (1 - s) 1 else Icc (-1) 1
  have hJ : ∀ i, MeasurableSet (J i) := fun i => by simp only [J]; split_ifs; exacts [measurableSet_Ioc, measurableSet_Icc]
  have e : (WithLp.ofLp : Eu d → (Fin d → ℝ)) ⁻¹' (Set.univ.pi J) ⊆ {x : Eu d | x ∈ Qb d 1 ∧ 1 - s < x i₀} := fun x hx => by
    have h1 : ∀ i, x i ∈ J i := fun i => hx i (mem_univ i)
    have h2 := h1 i₀
    simp only [J, ite_true] at h2
    refine ⟨fun i => ?_, h2.1⟩
    have h3 := h1 i
    simp only [J] at h3
    split_ifs at h3 with hi
    · rw [abs_le]; exact ⟨by linarith [h3.1], h3.2⟩
    · exact abs_le.2 h3
  refine le_trans ?_ (measure_mono e)
  rw [(PiLp.volume_preserving_ofLp (Fin d)).measure_preimage (MeasurableSet.univ_pi hJ).nullMeasurableSet, volume_pi_pi,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
  have h1 : volume (J i₀) = ENNReal.ofReal s := by simp only [J, ite_true, Real.volume_Ioc]; congr 1; ring
  have h2 : ∀ i ∈ Finset.univ.erase i₀, volume (J i) = ENNReal.ofReal 2 := fun i hi => by
    simp only [J, (Finset.mem_erase.1 hi).1, ite_false, Real.volume_Icc]; congr 1; norm_num
  rw [h1, Finset.prod_congr rfl h2, Finset.prod_const]
  refine le_mul_of_one_le_right' (one_le_pow₀ ?_)
  rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)

variable [NeZero d]

/-- **The constraints need more than the mass `-2^d g log(1-p)`.** -/
theorem tz_lt (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {t : ℝ≥0∞} {a : ℝ} {h : Eu d → ℝ} (H : Cvr p t a h) :
    ENNReal.ofReal (tz d p) < t := by
  by_contra hcon
  have ht := not_lt.1 hcon
  have hκ := ks_pos (d := d) hd
  have h2d : (0 : ℝ) < 2 ^ d := by positivity
  have htz := tz_pos hd hp hp1
  set c₀ := tz d p / 2 ^ d with hc₀
  have hc0 : 0 < c₀ := div_pos htz h2d
  have hc2 : c₀ * 2 ^ d = tz d p := by rw [hc₀]; field_simp
  have hc₀' : Real.exp (-(ks d * c₀)) = 1 - p := by
    rw [hc₀, tz, show -(ks d * (-(2 ^ d * Real.log (1 - p)) / ks d / 2 ^ d)) = Real.log (1 - p) by field_simp, Real.exp_log (by linarith)]
  have hm : Measurable fun x => h x ^ 2 := H.pr.meas.pow_const 2
  have hmass : ∫⁻ x, ENNReal.ofReal (h x ^ 2) ≤ ENNReal.ofReal (tz d p) := H.pr.mass.trans ht
  have hi : Integrable fun x => h x ^ 2 := ⟨hm.aestronglyMeasurable, by
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => sq_nonneg _)]; exact hmass.trans_lt ENNReal.ofReal_lt_top⟩
  have hI : ∫ x, h x ^ 2 ≤ tz d p := by
    rw [← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x => sq_nonneg _)] at hmass
    exact (ENNReal.ofReal_le_ofReal_iff htz.le).1 hmass
  -- the tangent line
  let T : Eu d → ℝ := fun x => (p + ks d * (1 - p) * (h x ^ 2 - c₀)) - dens h x
  have hT : ∀ x, T x = (1 - p) * (Real.exp (-(ks d * (h x ^ 2 - c₀))) - (-(ks d * (h x ^ 2 - c₀)) + 1)) := fun x => by
    have : Real.exp (-(ks d * h x ^ 2)) = (1 - p) * Real.exp (-(ks d * (h x ^ 2 - c₀))) := by
      rw [← hc₀', ← Real.exp_add]; congr 1; ring
    simp only [T, dens, this]; ring
  have hT0 : ∀ x, 0 ≤ T x := fun x => by
    rw [hT]; exact mul_nonneg (by linarith) (by linarith [Real.add_one_le_exp (-(ks d * (h x ^ 2 - c₀)))])
  have i1 : IntegrableOn (fun x => p + ks d * (1 - p) * (h x ^ 2 - c₀)) (Qb d 1) :=
    Integrable.add (integrableOn_const (Qb_fin 1).ne) (Integrable.const_mul (hi.integrableOn.sub (integrableOn_const (Qb_fin 1).ne)) _)
  have i2 : IntegrableOn T (Qb d 1) := i1.sub (dens_int H.pr.hom.meas 1)
  have e1 : ∫ x in Qb d 1, T x = p * 2 ^ d + ks d * (1 - p) * ((∫ x in Qb d 1, h x ^ 2) - tz d p) - cov 1 h := by
    have e0 : ∀ c : ℝ, ∫ _x in Qb d 1, c = c * 2 ^ d := fun c => by rw [setIntegral_const, Qb_real zero_le_one, smul_eq_mul, mul_one, mul_comm]
    simp only [T]
    have i3 : IntegrableOn (fun x => h x ^ 2 - c₀) (Qb d 1) := hi.integrableOn.sub (integrableOn_const (Qb_fin 1).ne)
    rw [integral_sub i1 (dens_int H.pr.hom.meas 1), integral_add (integrableOn_const (Qb_fin 1).ne) (Integrable.const_mul i3 _), integral_const_mul,
      integral_sub hi.integrableOn (integrableOn_const (Qb_fin 1).ne), e0, e0, hc2, cov]
  have e2 : ∫ x in Qb d 1, h x ^ 2 ≤ ∫ x, h x ^ 2 := setIntegral_le_integral hi (ae_of_all _ fun x => sq_nonneg _)
  have h0 : 0 ≤ ∫ x in Qb d 1, T x := integral_nonneg hT0
  have hcoef : 0 < ks d * (1 - p) := mul_pos hκ (by linarith)
  have hcv := H.cv
  have e3 : ∫ x in Qb d 1, h x ^ 2 = tz d p := by
    refine le_antisymm (e2.trans hI) ?_
    by_contra hlt; push Not at hlt
    have := mul_neg_of_pos_of_neg hcoef (sub_neg.2 hlt)
    linarith
  have e4 : ∫ x in Qb d 1, T x = 0 := le_antisymm (by rw [e1, e3, sub_self, mul_zero]; linarith) h0
  have hQ : ∀ᵐ x, x ∈ Qb d 1 → h x ^ 2 = c₀ := by
    have := (integral_eq_zero_iff_of_nonneg hT0 i2).1 e4
    rw [EventuallyEq, ae_restrict_iff' (Qb_closed 1).measurableSet] at this
    filter_upwards [this] with x hx hxQ
    have h5 : T x = 0 := hx hxQ
    by_contra hne
    have h6 : -(ks d * (h x ^ 2 - c₀)) ≠ 0 := neg_ne_zero.2 (mul_ne_zero hκ.ne' (sub_ne_zero.2 hne))
    rw [hT] at h5
    have := Real.add_one_lt_exp h6
    have := mul_pos (show 0 < 1 - p by linarith) (sub_pos.2 this)
    linarith
  have hQc : ∀ᵐ x, x ∉ Qb d 1 → h x = 0 := by
    have h5 := integral_add_compl (Qb_closed (d := d) 1).measurableSet hi
    have h6 : ∫ x in (Qb d 1)ᶜ, h x ^ 2 = 0 := le_antisymm (by linarith) (integral_nonneg fun x => sq_nonneg _)
    have := (integral_eq_zero_iff_of_nonneg (fun x => sq_nonneg (h x)) hi.integrableOn).1 h6
    rw [EventuallyEq, ae_restrict_iff' (Qb_closed 1).measurableSet.compl] at this
    filter_upwards [this] with x hx hxQ
    exact pow_eq_zero_iff two_ne_zero |>.1 (hx hxQ)
  -- a jump across a face
  let i₀ : Fin d := ⟨0, by omega⟩
  set D := 2 * (d : ℝ) * a
  have hD : 0 ≤ D := H.pr.hom.nonneg
  have key : ∀ s : ℝ, 0 < s → s < 1 → c₀ ≤ s * D := fun s hs hs1 => by
    have h7 := H.pr.hom.trans hd (s • ev i₀)
    have hv : ‖s • ev i₀‖ = s := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs, ev, PiLp.norm_single, norm_one, mul_one]
    rw [hv] at h7
    have hsh : ∀ᵐ x, x + s • ev i₀ ∉ Qb d 1 → h (x + s • ev i₀) = 0 :=
      (measurePreserving_add_right volume (s • ev i₀)).quasiMeasurePreserving.ae hQc
    have hms : MeasurableSet {x : Eu d | x ∈ Qb d 1 ∧ 1 - s < x i₀} :=
      (Qb_closed 1).measurableSet.inter (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) i₀ : Eu d →L[ℝ] ℝ).continuous).measurableSet
    have h8 : ENNReal.ofReal c₀ * ENNReal.ofReal s ≤ ENNReal.ofReal (s ^ 2 * D) := by
      refine le_trans ?_ h7
      calc _ ≤ ENNReal.ofReal c₀ * volume {x : Eu d | x ∈ Qb d 1 ∧ 1 - s < x i₀} := mul_le_mul_right (slab_vol i₀ hs hs1) _
        _ = ∫⁻ x in {x : Eu d | x ∈ Qb d 1 ∧ 1 - s < x i₀}, ENNReal.ofReal c₀ := (setLIntegral_const _ _).symm
        _ ≤ ∫⁻ x in {x : Eu d | x ∈ Qb d 1 ∧ 1 - s < x i₀}, ENNReal.ofReal ((h (x + s • ev i₀) - h x) ^ 2) := by
            refine lintegral_mono_ae ((ae_restrict_iff' hms).2 ?_)
            filter_upwards [hQ, hsh] with x x1 x2 hx
            have h9 : x + s • ev i₀ ∉ Qb d 1 := fun h => by
              have h10 := (le_abs_self _).trans (h i₀)
              have : (x + s • ev i₀) i₀ = x i₀ + s := by simp [ev]
              rw [this] at h10; linarith [hx.2]
            rw [x2 h9, zero_sub, neg_sq, x1 hx.1]
        _ ≤ _ := setLIntegral_le_lintegral _ _
    rw [← ENNReal.ofReal_mul hc0.le, ENNReal.ofReal_le_ofReal_iff (by positivity)] at h8
    nlinarith
  have h9 := key (min (1 / 2) (c₀ / (2 * (D + 1)))) (lt_min (by norm_num) (by positivity)) ((min_le_left _ _).trans_lt (by norm_num))
  have h10 := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (c₀ / (2 * (D + 1)))) hD
  have h11 : c₀ / (2 * (D + 1)) * D < c₀ := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  linarith

lemma Cvr.pos (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p) {t : ℝ≥0∞} {a : ℝ} {h : Eu d → ℝ} (H : Cvr p t a h) : 0 < a := by
  have hd0 := d_pos (d := d)
  have h1 := H.pr.hom.nonneg
  have h2 : 0 ≤ a := by by_contra hc; push Not at hc; nlinarith
  refine lt_of_le_of_ne h2 fun h0 => ?_
  subst h0
  have h3 := H.pr.hom
  rw [mul_zero] at h3
  have h4 : cov 1 h = 0 := by
    refine (integral_congr_ae (ae_restrict_of_ae ?_)).trans (integral_zero _ _)
    filter_upwards [h3.zero hd] with x hx
    simp [dens, hx]
  have := H.cv
  rw [h4] at this
  have : 0 < p * 2 ^ d := by positivity
  linarith

/-- Strict coverage leaves room for a smaller cost. -/
lemma Cvr.shrink (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p) {t : ℝ≥0∞} {a : ℝ} {h : Eu d → ℝ} (H : Prof h (2 * d * a) t) (hc : p * 2 ^ d < cov 1 h) :
    ∃ a' < a, ∃ h' : Eu d → ℝ, Cvr p t a' h' := by
  have ha := Cvr.pos hd hp ⟨H, hc.le⟩
  have h1 := ((cov_amp hd H one_pos).eventually_const_lt hc).filter_mono (nhdsWithin_le_nhds (s := Iio 1))
  have h2 : ∀ᶠ c : ℝ in 𝓝[<] 1, c < 1 := self_mem_nhdsWithin
  obtain ⟨c, h3, h4, h5⟩ := (h1.and (h2.and ((eventually_gt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds))).exists
  have h6 : c ^ 2 < 1 := by nlinarith
  refine ⟨c ^ 2 * a, by nlinarith, _, (H.const_mul h5.le).mono (le_of_eq (by ring)) ?_, h3.le⟩
  exact mul_le_of_le_one_left' (ENNReal.ofReal_le_one.2 h6.le)

/-- **Minimisers exist.** -/
theorem exists_min (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {t : ℝ≥0∞} (ht : ENNReal.ofReal (tz d p) < t) :
    ∃ (I : ℝ) (h : Eu d → ℝ), 0 < I ∧ Cvr p t I h ∧ ∀ (a : ℝ) (h' : Eu d → ℝ), Cvr p t a h' → I ≤ a := by
  have hd0 := d_pos (d := d)
  let S : Set ℝ := {a | ∃ h : Eu d → ℝ, Cvr p t a h}
  have hne : S.Nonempty := by
    obtain ⟨D, h, t', h1, h2, h3⟩ := feasible hd hp hp1 ht
    exact ⟨D / (2 * d), h, by rw [show 2 * (d : ℝ) * (D / (2 * d)) = D by field_simp]; exact h2.mono le_rfl h1.le, h3.le⟩
  have hbd : BddBelow S := ⟨0, by rintro a ⟨h, H⟩; exact (H.pos hd hp).le⟩
  obtain ⟨u, -, hu, huS⟩ := exists_seq_tendsto_sInf hne hbd
  choose h hh using huS
  have hyp : ((hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  have hI0 : 0 ≤ sInf S := Real.sInf_nonneg (by rintro a ⟨h, H⟩; exact (H.pos hd hp).le)
  obtain ⟨h', h1, h2⟩ := prof_limit hd (hyperfilter ℕ) (fun i => (hh i).pr) (A := sInf S) (b := t)
    (fun c hc => (hu.mono_left hyp).eventually_le_const hc) hI0 (fun c hc => Eventually.of_forall fun _ => le_of_lt hc)
  have H : Cvr p t (sInf S) h' := ⟨h1, ge_of_tendsto' (cov_lim (Eventually.of_forall fun i => (hh i).pr.hom.meas) h1.hom.meas h2 one_pos) fun i => (hh i).cv⟩
  exact ⟨_, h', H.pos hd hp, H, fun a h'' H' => csInf_le hbd ⟨h'', H'⟩⟩

/-- **Minimisers are unique.** -/
theorem min_unique (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p) {t : ℝ≥0∞} {I : ℝ} {h₀ h₁ : Eu d → ℝ} (H₀ : Cvr p t I h₀) (H₁ : Cvr p t I h₁)
    (hmin : ∀ (a : ℝ) (h' : Eu d → ℝ), Cvr p t a h' → I ≤ a) : ∀ᵐ x, h₀ x = h₁ x := by
  have hd0 := d_pos (d := d)
  have hQ : ∀ᵐ x, x ∈ Qb d 1 → h₀ x ^ 2 = h₁ x ^ 2 := by
    by_contra hne
    obtain ⟨u, u1, u2⟩ := mix hd H₀.pr H₁.pr (s := 1 / 2) (by norm_num) (by norm_num)
    have h1 := cov_mid_lt hd u1.hom.meas H₀.pr.hom.meas H₁.pr.hom.meas u2 hne
    have h2 : ENNReal.ofReal (1 - 1 / 2) * t + ENNReal.ofReal (1 / 2) * t = t := by
      rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    rw [h2, show (1 - 1 / 2) * (2 * (d : ℝ) * I) + 1 / 2 * (2 * d * I) = 2 * d * I by ring] at u1
    obtain ⟨a, ha, h', H'⟩ := Cvr.shrink hd hp u1 (by linarith [H₀.cv, H₁.cv])
    exact absurd (hmin a h' H') (not_le.2 ha)
  by_contra hne
  obtain ⟨D', h1, h2⟩ := mean_lt hd H₀.pr H₁.pr hne
  have h3 : cov 1 (fun x => 1 / 2 * (h₀ x + h₁ x)) = cov 1 h₀ := by
    refine integral_congr_ae ((ae_restrict_iff' (Qb_closed 1).measurableSet).2 ?_)
    filter_upwards [hQ] with x hx hxQ
    have : h₀ x = h₁ x := (pow_left_inj₀ (H₀.pr.nonneg x) (H₁.pr.nonneg x) two_ne_zero).1 (hx hxQ)
    simp only [dens, ← this]; congr 4; ring
  have h4 := hmin (D' / (2 * d)) _ ⟨by rw [show 2 * (d : ℝ) * (D' / (2 * d)) = D' by field_simp]; exact h2, h3 ▸ H₀.cv⟩
  rw [le_div_iff₀ (by positivity)] at h4; linarith

/-- A minimiser covers exactly the fraction `p`. -/
lemma min_cov (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p) {t : ℝ≥0∞} {I : ℝ} {h : Eu d → ℝ} (H : Cvr p t I h)
    (hmin : ∀ (a : ℝ) (h' : Eu d → ℝ), Cvr p t a h' → I ≤ a) : cov 1 h = p * 2 ^ d := by
  refine le_antisymm (not_lt.1 fun hlt => ?_) H.cv
  obtain ⟨a, ha, h', H'⟩ := Cvr.shrink hd hp H.pr hlt
  exact absurd (hmin a h' H') (not_le.2 ha)

/-- **The cost `I_p(t)`**, the infimum of `(1/(2d)) ∫ |∇h|²` over the nonnegative `h` of mass at most `t` that cover at least the
fraction `p` of `[-1,1]^d`. It is infinite if there are none. -/
noncomputable def Ip (p : ℝ) (t : ℝ≥0∞) : ℝ≥0∞ := ⨅ (a : ℝ≥0) (_ : ∃ h : Eu d → ℝ, Cvr p t a h), (a : ℝ≥0∞)

lemma Ip_le (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p) {t : ℝ≥0∞} {a : ℝ} {h : Eu d → ℝ} (H : Cvr p t a h) : Ip (d := d) p t ≤ ENNReal.ofReal a :=
  iInf₂_le (⟨a, (H.pos hd hp).le⟩ : ℝ≥0) ⟨h, H⟩ |>.trans (le_of_eq (ENNReal.ofReal_eq_coe_nnreal (H.pos hd hp).le).symm)

lemma Ip_eq (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p) {t : ℝ≥0∞} {I : ℝ} {h : Eu d → ℝ} (H : Cvr p t I h) (hmin : ∀ (a : ℝ) (h' : Eu d → ℝ), Cvr p t a h' → I ≤ a) :
    Ip (d := d) p t = ENNReal.ofReal I := by
  refine le_antisymm (Ip_le hd hp H) (le_iInf₂ fun a ⟨h', H'⟩ => ?_)
  rw [← ENNReal.ofReal_coe_nnreal]; exact ENNReal.ofReal_le_ofReal (hmin _ _ H')

/-- The cost is infinite exactly up to the mass `-2^d g log(1-p)`. -/
theorem Ip_top (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) {t : ℝ≥0∞} : Ip (d := d) p t = ∞ ↔ t ≤ ENNReal.ofReal (tz d p) := by
  constructor
  · intro h; by_contra ht
    obtain ⟨I, h', -, H, hmin⟩ := exists_min hd hp hp1 (not_le.1 ht)
    rw [Ip_eq hd hp H hmin] at h; exact ENNReal.ofReal_ne_top h
  · intro ht
    refine iInf₂_eq_top.2 fun a ⟨h, H⟩ => absurd (tz_lt hd hp hp1 H) (not_lt.2 ht)

lemma Ip_pos (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) (t : ℝ≥0∞) : 0 < Ip (d := d) p t := by
  rcases le_or_gt t (ENNReal.ofReal (tz d p)) with h | h
  · rw [(Ip_top hd hp hp1).2 h]; exact ENNReal.zero_lt_top
  · obtain ⟨I, h', hI, H, hmin⟩ := exists_min hd hp hp1 h
    rw [Ip_eq hd hp H hmin]; exact ENNReal.ofReal_pos.2 hI

lemma Ip_anti (p : ℝ) : Antitone (Ip (d := d) p) := fun _ _ ht =>
  le_iInf₂ fun a ⟨h, H⟩ => iInf₂_le a ⟨h, H.pr.mono le_rfl ht, H.cv⟩

/-- **The cost is jointly continuous** in the fraction and the mass, as a function with values in `[0,∞]`. -/
theorem Ip_cont (hd : 3 ≤ d) : ContinuousOn (fun q : ℝ × ℝ≥0∞ => Ip (d := d) q.1 q.2) (Ioo 0 1 ×ˢ univ) := by
  rintro ⟨p, t⟩ ⟨⟨hp, hp1⟩, -⟩
  change 0 < p at hp; change p < 1 at hp1
  refine tendsto_order.2 ⟨fun c hc => ?_, fun c hc => ?_⟩
  · by_contra hcon
    have hfr : ∃ᶠ q : ℝ × ℝ≥0∞ in 𝓝[Ioo 0 1 ×ˢ univ] (p, t), Ip (d := d) q.1 q.2 ≤ c ∧ q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ≥0∞) :=
      ((not_eventually.1 hcon).mono fun q h => not_lt.1 h).and_eventually self_mem_nhdsWithin
    have hct : c < ∞ := hc.trans_le le_top
    have hch : ∀ q : ℝ × ℝ≥0∞, ∃ (I : ℝ) (h : Eu d → ℝ), Ip (d := d) q.1 q.2 ≤ c ∧ q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ≥0∞) → I ≤ c.toReal ∧ Cvr q.1 q.2 I h := fun q => by
      by_cases hq : Ip (d := d) q.1 q.2 ≤ c ∧ q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ≥0∞)
      · obtain ⟨hq1, ⟨hq2, hq3⟩, -⟩ := hq
        have h1 : ENNReal.ofReal (tz d q.1) < q.2 := by
          by_contra h; rw [(Ip_top hd hq2 hq3).2 (not_lt.1 h)] at hq1; exact absurd hct (not_lt.2 hq1)
        obtain ⟨I, h, h0, H, hmin⟩ := exists_min hd hq2 hq3 h1
        refine ⟨I, h, fun _ => ⟨?_, H⟩⟩
        rw [Ip_eq hd hq2 H hmin] at hq1
        exact (ENNReal.ofReal_le_iff_le_toReal hct.ne).1 hq1
      · exact ⟨0, 0, fun h => absurd h hq⟩
    choose I h hI using hch
    have : (𝓝[Ioo 0 1 ×ˢ univ] (p, t) ⊓ 𝓟 {q : ℝ × ℝ≥0∞ | Ip (d := d) q.1 q.2 ≤ c ∧ q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ≥0∞)}).NeBot :=
      frequently_mem_iff_neBot.1 hfr
    set F := 𝓝[Ioo 0 1 ×ˢ univ] (p, t) ⊓ 𝓟 {q : ℝ × ℝ≥0∞ | Ip (d := d) q.1 q.2 ≤ c ∧ q ∈ Ioo (0 : ℝ) 1 ×ˢ (univ : Set ℝ≥0∞)}
    let L := Ultrafilter.of F
    have hL : (L : Filter _) ≤ F := Ultrafilter.of_le F
    have hL1 : Tendsto id (L : Filter (ℝ × ℝ≥0∞)) (𝓝 (p, t)) := hL.trans (inf_le_left.trans nhdsWithin_le_nhds)
    have hL2 : ∀ᶠ q in (L : Filter (ℝ × ℝ≥0∞)), I q ≤ c.toReal ∧ Cvr q.1 q.2 (I q) (h q) :=
      (show ∀ᶠ q in F, _ from eventually_inf_principal.2 (Eventually.of_forall hI)).filter_mono hL
    obtain ⟨q₀, -, hq₀⟩ := hL2.exists
    classical
    let h2 : ℝ × ℝ≥0∞ → Eu d → ℝ := fun q => if Cvr q.1 q.2 (I q) (h q) then h q else h q₀
    let I2 : ℝ × ℝ≥0∞ → ℝ := fun q => if Cvr q.1 q.2 (I q) (h q) then I q else I q₀
    let t2 : ℝ × ℝ≥0∞ → ℝ≥0∞ := fun q => if Cvr q.1 q.2 (I q) (h q) then q.2 else q₀.2
    have hP : ∀ q, Prof (h2 q) (2 * d * I2 q) (t2 q) := fun q => by
      simp only [h2, I2, t2]; split_ifs with hq
      exacts [hq.pr, hq₀.pr]
    obtain ⟨u, u1, u2⟩ := prof_limit hd L hP (A := c.toReal) (b := t) (fun c' hc' => hL2.mono fun q hq => by
        simp only [I2, hq.2, ite_true]; exact hq.1.trans (le_of_lt hc')) ENNReal.toReal_nonneg (fun c' hc' => by
        have := (continuous_snd.tendsto (p, t)).comp hL1
        filter_upwards [hL2, this.eventually_lt_const hc'] with q hq hq2
        simp only [t2, hq.2, ite_true]; exact hq2.le)
    have hcov : p * 2 ^ d ≤ cov 1 u := by
      refine le_of_tendsto_of_tendsto (((continuous_fst.tendsto (p, t)).comp hL1).mul_const _)
        (cov_lim (Eventually.of_forall fun q => (hP q).hom.meas) u1.hom.meas u2 one_pos) ?_
      filter_upwards [hL2] with q hq
      simp only [h2, hq.2, ite_true]; exact hq.2.cv
    have := Ip_le hd hp (⟨u1, hcov⟩ : Cvr p t c.toReal u)
    rw [ENNReal.ofReal_toReal hct.ne] at this
    exact absurd hc (not_lt.2 this)
  · have h1 : ENNReal.ofReal (tz d p) < t := by
      by_contra h
      have hc' : Ip (d := d) p t < c := hc
      rw [(Ip_top hd hp hp1).2 (not_lt.1 h)] at hc'; exact not_top_lt hc'
    obtain ⟨I, h, hI, H, hmin⟩ := exists_min hd hp hp1 h1
    have hc' : ENNReal.ofReal I < c := by rw [← Ip_eq hd hp H hmin]; exact hc
    obtain ⟨ε, hε1, hε⟩ : ∃ ε, ENNReal.ofReal (I + ε) < c ∧ 0 < ε := by
      have h2 : Tendsto (fun ε => ENNReal.ofReal (I + ε)) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (I + 0))) :=
        ((ENNReal.continuous_ofReal.comp (continuous_const.add continuous_id)).tendsto 0).mono_left nhdsWithin_le_nhds
      rw [add_zero] at h2
      exact ((h2.eventually_lt_const hc').and self_mem_nhdsWithin).exists
    obtain ⟨h', t', h3, h4, h5⟩ := slack hd hp hp1 h1 H hε
    have h6 : ∀ᶠ q : ℝ × ℝ≥0∞ in 𝓝[Ioo 0 1 ×ˢ univ] (p, t), q.1 * 2 ^ d < cov 1 h' :=
      (((continuous_fst.mul continuous_const).tendsto (p, t)).eventually_lt_const h5).filter_mono nhdsWithin_le_nhds
    have h7 : ∀ᶠ q : ℝ × ℝ≥0∞ in 𝓝[Ioo 0 1 ×ˢ univ] (p, t), t' < q.2 :=
      ((continuous_snd.tendsto (p, t)).eventually_const_lt h3).filter_mono nhdsWithin_le_nhds
    filter_upwards [h6, h7, self_mem_nhdsWithin] with q q1 q2 q3
    exact (Ip_le hd q3.1.1 ⟨h4.mono le_rfl q2.le, q1.le⟩).trans_lt hε1

end PartialCubeProfiles
