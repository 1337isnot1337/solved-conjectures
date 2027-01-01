import Conjectures.PartialCubeProfiles.Pot

/-! # The Newton potential of the minimiser and its decay -/

open MeasureTheory Set Filter Metric
open scoped ENNReal Topology NNReal

namespace PartialCubeProfiles

variable {d : ℕ} [NeZero d]

/-- **The potential representation.** -/
theorem potential (hd : 3 ≤ d) {h : Eu d → ℝ} {D : ℝ} (H : Prof h D ∞) {f : Eu d → ℝ} (hf : Integrable f) (hf0 : ∀ x, 0 ≤ f x)
    (hE : ∀ η : Eu d → ℝ, Smooth η → HasCompactSupport η → ∫ x, h x * -lap η x = ∫ x, f x * η x) :
    ∀ᵐ x, Integrable (fun y => f y * ker0 (x - y)) ∧ ∫ y, f y * ker0 (x - y) = ptI d * h x := by
  have hd' : (3 : ℝ) ≤ d := by exact_mod_cast hd
  filter_upwards [near_term (H.hom.locInt hd)] with x hx
  set K : ℝ := (1 / 2 : ℝ) ^ (1 - (d : ℝ) / 2)
  have hK : 0 ≤ K := by positivity
  have bd : ∀ {s : ℝ}, 0 < s → ∀ y, ‖f y * kers s (x - y)‖ ≤ s ^ (d - 2) * K * f y := fun {s} hs y => by
    rw [Real.norm_of_nonneg (mul_nonneg (hf0 y) (kers_nonneg hs _)), mul_comm]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (ker1_bdd hd _) (by positivity)) (hf0 y)
  have hi : ∀ {s : ℝ}, 0 < s → Integrable fun y => f y * kers s (x - y) := fun {s} hs =>
    (hf.const_mul _).mono' (hf.aestronglyMeasurable.mul (kers_smooth s x).continuous.aestronglyMeasurable) (ae_of_all _ (bd hs))
  have hs : ∀ n : ℕ, 0 < (n : ℝ) + 1 := fun n => by positivity
  have ht : ∀ n : ℕ, 0 < ((n : ℝ) + 1)⁻¹ ^ 2 := fun n => by positivity
  have e1 : ∀ n : ℕ, ∫ y, f y * kers ((n : ℝ) + 1) (x - y) = (∫ y, h y * (((n : ℝ) + 1) ^ d * ptm (((n : ℝ) + 1) • (x - y))))
      - (∫ y, h y * ((((n : ℝ) + 1)⁻¹ ^ 2) ^ d * ptm (((n : ℝ) + 1)⁻¹ ^ 2 • (x - y)))) + ∫ y, f y * kers (((n : ℝ) + 1)⁻¹ ^ 2) (x - y) := fun n => by
    rw [two_scales hd (H.hom.locInt hd) (F := fun η => ∫ x, f x * η x) hE (hs n) (ht n) x]
    simp only [mul_sub]
    rw [integral_sub (hi (hs n)) (hi (ht n))]; ring
  have l1 : Tendsto (fun n : ℕ => ∫ y, f y * kers (((n : ℝ) + 1)⁻¹ ^ 2) (x - y)) atTop (𝓝 0) := by
    have l0 : Tendsto (fun n : ℕ => (((n : ℝ) + 1)⁻¹ ^ 2) ^ (d - 2) * K * ∫ y, f y) atTop (𝓝 0) := by
      have h1 := ((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).pow 2).pow (d - 2)
      have h2 := (h1.mul_const K).mul_const (∫ y, f y)
      simpa [one_div, zero_pow (show d - 2 ≠ 0 by omega)] using h2
    refine squeeze_zero_norm (fun n => ?_) l0
    refine (norm_integral_le_of_norm_le (hf.const_mul _) (ae_of_all _ (bd (ht n)))).trans (le_of_eq ?_)
    rw [integral_const_mul]
  have l2 : Tendsto (fun n : ℕ => ∫ y, f y * kers ((n : ℝ) + 1) (x - y)) atTop (𝓝 (ptI d * h x)) := by
    have := (hx.sub (far_term hd H x)).add l1
    rw [sub_zero, add_zero] at this
    exact this.congr fun n => (e1 n).symm
  have hne : ∀ᵐ y : Eu d, y ≠ x := by
    rw [ae_iff]; simp
  have l3 : ∀ᵐ y, Tendsto (fun n : ℕ => f y * kers ((n : ℝ) + 1) (x - y)) atTop (𝓝 (f y * ker0 (x - y))) := by
    filter_upwards [hne] with y hy
    have h0 : 0 < ‖x - y‖ := norm_pos_iff.2 (sub_ne_zero.2 hy.symm)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (1 / ‖x - y‖)] with n hn
    rw [kers_eq hd (hs n) ?_]
    rw [div_le_iff₀ h0] at hn; nlinarith
  have i0 := (fatou_real (fun n y => mul_nonneg (hf0 y) (kers_nonneg (hs n) _)) (fun n => hi (hs n)) l3 l2 (Eventually.of_forall fun n => le_rfl)).1
  refine ⟨i0, tendsto_nhds_unique (tendsto_integral_of_dominated_convergence _ (fun n => (hi (hs n)).aestronglyMeasurable) i0 (fun n => ae_of_all _ fun y => ?_) l3) l2⟩
  rw [Real.norm_of_nonneg (mul_nonneg (hf0 y) (kers_nonneg (hs n) _))]
  exact mul_le_mul_of_nonneg_left (kers_le hd (hs n) _) (hf0 y)

omit [NeZero d] in
lemma ker0_sq (x : Eu d) : ker0 x ^ 2 = (‖x‖ ^ 2) ^ (2 - (d : ℝ)) := by
  rw [ker0, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; congr 1; push_cast; ring

/-- The potential of a nonzero source in the unit cube: positivity and comparison with `|x|^(2-d)`. -/
theorem decay (hd : 3 ≤ d) {h : Eu d → ℝ} (h0 : ∀ x, 0 ≤ h x) {f : Eu d → ℝ} (hf : Integrable f) (hf0 : ∀ x, 0 ≤ f x) (hfs : ∀ x, x ∉ Qb d 1 → f x = 0)
    (hm : 0 < ∫ x, f x) (hP : ∀ᵐ x, Integrable (fun y => f y * ker0 (x - y)) ∧ ∫ y, f y * ker0 (x - y) = ptI d * h x) :
    0 < ptI d ∧ (∀ᵐ x, 0 < h x) ∧ ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ᵐ x, 2 * (d : ℝ) ≤ ‖x‖ → c₁ * ker0 x ≤ h x ∧ h x ≤ c₂ * ker0 x := by
  have hd0 := d_pos (d := d)
  have hpos : ∀ᵐ x, 0 < ptI d * h x := by
    filter_upwards [hP] with x ⟨i, e⟩
    rw [← e]
    refine (integral_pos_iff_support_of_nonneg (fun y => mul_nonneg (hf0 y) (ker0_nonneg _)) i).2 ?_
    have h1 := (integral_pos_iff_support_of_nonneg hf0 hf).1 hm
    have h2 : Function.support f ⊆ (Function.support fun y => f y * ker0 (x - y)) ∪ {x} := fun y hy => by
      by_cases hxy : y = x
      · exact Or.inr hxy
      · exact Or.inl (mul_ne_zero hy (ker0_pos (sub_ne_zero.2 (Ne.symm hxy))).ne')
    have h3 := measure_mono (μ := volume) h2
    have h4 := h3.trans (measure_union_le _ _)
    rw [measure_singleton, add_zero] at h4
    exact h1.trans_le h4
  obtain ⟨x, hx⟩ := hpos.exists
  have hc : 0 < ptI d := pos_of_mul_pos_left hx (h0 x)
  refine ⟨hc, hpos.mono fun x hx => pos_of_mul_pos_right hx hc.le, ?_⟩
  set m := ∫ x, f x
  set k₁ : ℝ := ((2 : ℝ) ^ 2) ^ (1 - (d : ℝ) / 2)
  set k₂ : ℝ := ((1 / 2 : ℝ) ^ 2) ^ (1 - (d : ℝ) / 2)
  have hk₁ : 0 < k₁ := by positivity
  have hk₂ : 0 < k₂ := by positivity
  refine ⟨k₁ * m / ptI d, k₂ * m / ptI d, by positivity, by positivity, ?_⟩
  filter_upwards [hP] with x ⟨i, e⟩ hx
  have hx0 : x ≠ 0 := norm_pos_iff.1 (by linarith)
  have hy : ∀ y, f y ≠ 0 → ‖y‖ ≤ ‖x‖ / 2 := fun y hy => by
    have : y ∈ Qb d 1 := by by_contra hc; exact hy (hfs y hc)
    have := Qb_norm zero_le_one this; linarith
  have a1 : ∀ y, f y * (k₁ * ker0 x) ≤ f y * ker0 (x - y) := fun y => by
    by_cases hz : f y = 0
    · simp [hz]
    have h1 := hy y hz
    refine mul_le_mul_of_nonneg_left ?_ (hf0 y)
    rw [← ker0_smul (by norm_num)]
    have h2 := norm_sub_norm_le x y
    refine ker0_anti hd (norm_pos_iff.1 (by linarith)) ?_
    rw [norm_smul]; have := norm_sub_le x y; norm_num; linarith
  have a2 : ∀ y, f y * ker0 (x - y) ≤ f y * (k₂ * ker0 x) := fun y => by
    by_cases hz : f y = 0
    · simp [hz]
    have h1 := hy y hz
    refine mul_le_mul_of_nonneg_left ?_ (hf0 y)
    rw [← ker0_smul (by norm_num)]
    have h2 := norm_sub_norm_le x y
    refine ker0_anti hd (smul_ne_zero (by norm_num) hx0) ?_
    rw [norm_smul, Real.norm_of_nonneg (by norm_num)]; linarith
  have b1 := integral_mono (hf.mul_const _) i a1
  have b2 := integral_mono i (hf.mul_const _) a2
  rw [integral_mul_const, e] at b1 b2
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ hc]; linarith
  · rw [div_mul_eq_mul_div, le_div_iff₀ hc]; linarith

/-- **A function comparable to `|x|^(2-d)` at infinity is square integrable exactly in dimension at least five.** -/
theorem sq_int_iff (hd : 3 ≤ d) {h : Eu d → ℝ} {D : ℝ} (H : Prof h D ∞) {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hh : ∀ᵐ x, 2 * (d : ℝ) ≤ ‖x‖ → c₁ * ker0 x ≤ h x ∧ h x ≤ c₂ * ker0 x) : Integrable (fun x => h x ^ 2) ↔ 5 ≤ d := by
  have hd0 := d_pos (d := d)
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  set S := {x : Eu d | 2 * (d : ℝ) ≤ ‖x‖}
  have hS : MeasurableSet S := measurableSet_le measurable_const measurable_norm
  have hkm : Measurable (ker0 (d := d)) := (measurable_norm.pow_const 2).pow_const _
  constructor
  · intro hi
    have h1 : IntegrableOn (fun x : Eu d => ker0 x ^ 2) S := by
      refine ((hi.const_mul (c₁ ^ 2)⁻¹).integrableOn (s := S)).mono' (hkm.pow_const 2).aestronglyMeasurable ?_
      refine (ae_restrict_iff' hS).2 (hh.mono fun x hx hxS => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg _), inv_mul_eq_div, le_div_iff₀ (by positivity)]
      have := pow_le_pow_left₀ (mul_nonneg hc₁.le (ker0_nonneg x)) (hx hxS).1 2
      rw [mul_pow] at this; linarith
    let g : ℝ → ℝ := (Ici (2 * (d : ℝ))).indicator fun r => r ^ (4 - 2 * (d : ℝ))
    have h2 : Integrable (fun x : Eu d => g ‖x‖) := by
      refine ((integrable_indicator_iff hS).2 h1).congr (ae_of_all _ fun x => ?_)
      by_cases hx : x ∈ S
      · have hx' : ‖x‖ ∈ Ici (2 * (d : ℝ)) := hx
        simp only [g]
        rw [indicator_of_mem hx, indicator_of_mem hx', ker0_sq, ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul (norm_nonneg _)]
        congr 1; push_cast; ring
      · have hx' : ‖x‖ ∉ Ici (2 * (d : ℝ)) := hx
        simp only [g]
        rw [indicator_of_notMem hx, indicator_of_notMem hx']
    have h3 := (integrable_fun_norm_addHaar (volume : Measure (Eu d)) (f := g)).1 h2
    have h4 : IntegrableOn (fun r : ℝ => r ^ (3 - (d : ℝ))) (Ioi (2 * (d : ℝ))) := by
      refine (h3.mono_set (Ioi_subset_Ioi (by positivity))).congr_fun (fun r hr => ?_) measurableSet_Ioi
      have hr' : 2 * (d : ℝ) < r := hr
      have hr0 : 0 < r := by linarith
      simp only [g, finrank_euclideanSpace, Fintype.card_fin, smul_eq_mul]
      rw [indicator_of_mem (show r ∈ Ici (2 * (d : ℝ)) from hr'.le), ← Real.rpow_natCast, ← Real.rpow_add hr0, Nat.cast_sub (by omega)]
      congr 1; push_cast; ring
    have h5 := (integrableOn_Ioi_rpow_iff (by positivity)).1 h4
    have : (4 : ℝ) < d := by linarith
    exact_mod_cast this
  · intro h5
    have h5' : (5 : ℝ) ≤ d := by exact_mod_cast h5
    have a1 : IntegrableOn (fun x => h x ^ 2) Sᶜ := by
      refine (H.hom.ball hd 0 (show 0 < 2 * (d : ℝ) by positivity)).1.mono_set fun x hx => ?_
      rw [mem_ball_zero_iff]; exact not_le.1 hx
    have a2 : IntegrableOn (fun x => h x ^ 2) S := by
      have hr : (Module.finrank ℝ (Eu d) : ℝ) < 2 * d - 4 := by rw [finrank_euclideanSpace, Fintype.card_fin]; linarith
      have i := (integrable_one_add_norm (E := Eu d) (μ := volume) hr).const_mul (c₂ ^ 2 * 2 ^ (2 * (d : ℝ) - 4))
      refine i.integrableOn.mono' (H.meas.pow_const 2).aestronglyMeasurable ((ae_restrict_iff' hS).2 (hh.mono fun x hx hxS => ?_))
      have hxS' : 2 * (d : ℝ) ≤ ‖x‖ := hxS
      have hx0 : 0 < ‖x‖ := by linarith
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have b1 := pow_le_pow_left₀ (H.nonneg x) (hx hxS).2 2
      rw [mul_pow, ker0_sq, ← Real.rpow_natCast ‖x‖ 2, ← Real.rpow_mul hx0.le] at b1
      refine b1.trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have b2 : ‖x‖ ^ (-(2 * (d : ℝ) - 4)) ≤ ((1 + ‖x‖) / 2) ^ (-(2 * (d : ℝ) - 4)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      rw [Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul] at b2
      refine le_trans (le_of_eq ?_) (b2.trans (le_of_eq (mul_comm _ _)))
      congr 1; push_cast; ring
    have := a1.union a2
    rwa [compl_union_self, integrableOn_univ] at this

/-- The unrestricted minimiser is a.e. a positive multiple of a Newton potential of its bounded source in the cube. -/
theorem mini_potential (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p) {I : ℝ} {h : Eu d → ℝ} (H : Mini p ∞ I h) :
    ∃ C : ℝ, 0 < C ∧ (∀ η : Eu d → ℝ, Smooth η → HasCompactSupport η → ∫ x, h x * -lap η x = C * ∫ x in Qb d 1, src h x * η x) ∧
      (∀ᵐ x, IntegrableOn (fun y => src h y * ker0 (x - y)) (Qb d 1) ∧ ptI d * h x = C * ∫ y in Qb d 1, src h y * ker0 (x - y)) ∧
      0 < ptI d ∧ (∀ᵐ x, 0 < h x) ∧ ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ᵐ x, 2 * (d : ℝ) ≤ ‖x‖ → c₁ * ker0 x ≤ h x ∧ h x ≤ c₂ * ker0 x := by
  obtain ⟨C, hC, hE⟩ := euler hd hp H
  have hκ := ks_pos (d := d) hd
  have hQ : MeasurableSet (Qb d 1) := (Qb_closed 1).measurableSet
  have hQf : volume (Qb d 1) < ∞ := (Qb_compact 1).measure_lt_top
  have hsm : Measurable (src h) := H.cvr.pr.meas.mul (Real.measurable_exp.comp ((H.cvr.pr.meas.pow_const 2).const_mul _).neg)
  have hs0 : ∀ x, 0 ≤ src h x := fun x => mul_nonneg (H.cvr.pr.nonneg x) (Real.exp_pos _).le
  have hsi : IntegrableOn (src h) (Qb d 1) := by
    refine ((H.cvr.pr.hom.locInt hd).integrableOn_isCompact (Qb_compact 1)).mono' hsm.aestronglyMeasurable (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (hs0 x)]
    exact mul_le_of_le_one_right (H.cvr.pr.nonneg x) (Real.exp_le_one_iff.2 (by nlinarith [mul_nonneg hκ.le (sq_nonneg (h x))]))
  have hpos : 0 < ∫ x in Qb d 1, src h x := by
    refine lt_of_le_of_ne (integral_nonneg hs0) fun hz => ?_
    have h5 := (integral_eq_zero_iff_of_nonneg hs0 hsi).1 hz.symm
    have h6 : cov 1 h = 0 := by
      refine (integral_congr_ae (h5.mono fun x hx => ?_)).trans (integral_zero _ _)
      have h7 : h x = 0 := (mul_eq_zero.1 hx).resolve_right (Real.exp_pos _).ne'
      simp [dens, h7]
    have := H.cvr.cv
    rw [h6] at this
    have : 0 < p * 2 ^ d := by positivity
    linarith
  set f := (Qb d 1).indicator fun x => C * src h x
  have hf : Integrable f := (integrable_indicator_iff hQ).2 (hsi.const_mul C)
  have hf0 : ∀ x, 0 ≤ f x := fun x => indicator_nonneg (fun x _ => mul_nonneg hC.le (hs0 x)) x
  have e : ∀ g : Eu d → ℝ, (fun x => f x * g x) = (Qb d 1).indicator fun x => C * (src h x * g x) := fun g => by
    funext x
    by_cases hx : x ∈ Qb d 1
    · simp only [f]; rw [indicator_of_mem hx, indicator_of_mem hx]; ring
    · simp only [f]; rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]
  have hP := potential hd H.cvr.pr hf hf0 fun η h1 h2 => by rw [hE η h1 h2, e, integral_indicator hQ, integral_const_mul]
  refine ⟨C, hC, hE, hP.mono fun x ⟨i, j⟩ => ?_, decay hd H.cvr.pr.nonneg hf hf0 (fun x hx => indicator_of_notMem hx _) ?_ hP⟩
  · rw [e, integrable_indicator_iff hQ] at i
    rw [e, integral_indicator hQ, integral_const_mul] at j
    refine ⟨(i.const_mul C⁻¹).congr (ae_of_all _ fun y => ?_), j.symm⟩
    change C⁻¹ * (C * _) = _
    rw [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul]
  · simp only [f]; rw [integral_indicator hQ, integral_const_mul]; positivity

/-- **The unrestricted minimiser has finite mass exactly in dimension at least five.** -/
theorem mass_lt_top_iff (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p) {I : ℝ} {h : Eu d → ℝ} (H : Mini p ∞ I h) : mass h < ∞ ↔ 5 ≤ d := by
  obtain ⟨-, -, -, -, -, -, c₁, c₂, h1, h2, h3⟩ := mini_potential hd hp H
  rw [← sq_int_iff hd H.cvr.pr h1 h2 h3]
  have hm := (H.cvr.pr.meas.pow_const 2).aestronglyMeasurable (μ := volume)
  constructor
  · intro h; exact ⟨hm, (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => sq_nonneg _)).2 h⟩
  · intro h; exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun x => sq_nonneg _)).1 h.2

/-- **The unrestricted constant is attained at a finite budget exactly in dimension at least five.** -/
theorem rho_top_iff (hd : 3 ≤ d) {p : ℝ} (hp : 0 < p) (hp1 : p < 1) :
    (∃ b : ℝ≥0∞, 0 < b ∧ b < ∞ ∧ rho d p b = rho d p ∞) ↔ 5 ≤ d := by
  obtain ⟨I, h, -, h1, h2⟩ := exists_min (d := d) hd hp hp1 (t := ∞) ENNReal.ofReal_lt_top
  have H : Mini p ∞ I h := ⟨h1, h2⟩
  have hr := (rho_spec hd hp hp1 ENNReal.zero_lt_top).1
  have hc : ENNReal.ofReal (rho d p ∞ ^ d) ≠ 0 := (ENNReal.ofReal_pos.2 (by positivity)).ne'
  rw [← mass_lt_top_iff hd hp H]
  constructor
  · rintro ⟨b, hb, hb2, e⟩
    have := ((rho_eq_top_iff hd hp hp1 H hb).1 e).trans_lt hb2
    by_contra hn
    rw [not_lt_top_iff.1 hn, ENNReal.mul_top hc] at this
    exact lt_irrefl _ this
  · intro hm
    have h3 : ENNReal.ofReal (rho d p ∞ ^ d) * mass h < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hm
    refine ⟨ENNReal.ofReal (rho d p ∞ ^ d) * mass h + 1, by positivity, ENNReal.add_lt_top.2 ⟨h3, ENNReal.one_lt_top⟩, ?_⟩
    exact (rho_eq_top_iff hd hp hp1 H (by positivity)).2 le_self_add

end PartialCubeProfiles
