import Conjectures.TaylorSeriesCentre.Univalent

/-!
# Absolutely convergent Taylor series and the choice of the centre

For `w` in the unit disc let `φ_w(z) = (z - w) / (1 - conj w * z)`. The set `centers f` (`W_f` in
the text) contains all `w` in the disc for which the Taylor series of `f ∘ φ_w` at `0` is absolutely
summable. Problem 5.21 of Hayman and Lingham asks whether `W_f` is the whole disc if it is dense, or
uncountable, or of positive measure, and whether `W_f` is always empty or the whole disc if `f` is
univalent. The answers are no.

* `exists_centers_eq_compl_finite` (Theorem 1): every nonempty finite subset `E` of the disc is the
  complement of some `W_f` in the disc.
* `exists_univalent_centers_null` (Theorem 2): there is a bounded univalent `f` with `0 ∈ W_f` such
  that `W_f` has area `0`.
* `circleNorm_wave_tendsto`, `exists_packet`, `exists_null_set`, `liminf_stage_ge`: Lemmas 1 to 4.
* `centers_comp_mob`: formula (5) of the text.

The proof of Theorem 2 uses a more direct construction than the text. The stages have constant
amplitudes, and univalence follows from the sign of the real part of the derivative.
-/

namespace TaylorSeriesCentre

open MeasureTheory

/-- The first question of Problem 5.21 has the answer no in all three versions: there is an analytic
function `f` for which `W_f` is dense in the disc, uncountable and of positive area, but not the
whole disc. -/
theorem exists_centers_large_ne_disc : ∃ f : ℂ → ℂ, DifferentiableOn ℂ f disc ∧
    disc ⊆ closure (centers f) ∧ ¬(centers f).Countable ∧ 0 < volume (centers f) ∧
      centers f ≠ disc := by
  obtain ⟨f, hf, h⟩ := exists_centers_eq_compl_finite {0} (Finset.singleton_nonempty 0)
    (by simpa using zero_mem_disc)
  rw [Finset.coe_singleton] at h
  have hpos : 0 < volume (centers f) := by
    rw [h, measure_sdiff_null (measure_singleton 0)]
    exact isOpen_disc.measure_pos volume ⟨0, zero_mem_disc⟩
  refine ⟨f, hf, ?_, fun hc => hpos.ne' (hc.measure_zero _), hpos, fun he => ?_⟩
  · rw [h, Set.sdiff_eq]
    have hd : Dense ({0}ᶜ : Set ℂ) := dense_compl_singleton 0
    exact hd.open_subset_closure_inter isOpen_disc
  · have h0 : (0 : ℂ) ∈ centers f := he ▸ zero_mem_disc
    rw [h] at h0
    exact h0.2 rfl

/-- The second question of Problem 5.21 has the answer no: there is a univalent function `f` for
which `W_f` is neither empty nor the whole disc. -/
theorem exists_univalent_centers_ne : ∃ f : ℂ → ℂ, DifferentiableOn ℂ f disc ∧
    Set.InjOn f disc ∧ (centers f).Nonempty ∧ centers f ≠ disc := by
  obtain ⟨f, hf, hinj, -, h0, hv⟩ := exists_univalent_centers_null
  refine ⟨f, hf, hinj, ⟨0, h0⟩, fun he => ?_⟩
  rw [he] at hv
  exact (isOpen_disc.measure_pos volume ⟨0, zero_mem_disc⟩).ne' hv

open MeasureTheory ComplexConjugate

/-- The numbers `model ξ b n` are the Taylor coefficients of `1 / (1 + b⁻¹ (1 - z conj ξ))`. -/
theorem hasSum_model {ξ z : ℂ} {b : ℝ} (hb : 0 < b) (hξ : ‖ξ‖ = 1) (hz : ‖z‖ ≤ 1) :
    HasSum (fun n => model ξ b n * z ^ n) (1 / (1 + (b : ℂ)⁻¹ * (1 - z * conj ξ))) := by
  have hb0 : (b : ℂ) ≠ 0 := by exact_mod_cast hb.ne'
  have h1 : (1 + b : ℂ) ≠ 0 := by exact_mod_cast (by positivity : (1 + b : ℝ) ≠ 0)
  have hn1 : ‖(1 + b : ℂ)‖ = 1 + b := by
    rw [show (1 + b : ℂ) = ((1 + b : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hw : ‖z * conj ξ‖ ≤ 1 := by rwa [norm_mul, Complex.norm_conj, hξ, mul_one]
  have hq : ‖z * conj ξ / (1 + b : ℂ)‖ < 1 := by
    rw [norm_div, hn1, div_lt_one (by positivity)]; linarith
  have h2 : (1 + b - z * conj ξ : ℂ) ≠ 0 := by
    intro h
    have h3 : (1 + b : ℂ) = z * conj ξ := sub_eq_zero.1 h
    rw [← h3, hn1] at hw; linarith
  have h := (hasSum_geometric_of_norm_lt_one hq).mul_left ((b : ℂ) / (1 + b))
  convert h using 1
  · funext n
    simp only [model]
    push_cast
    rw [div_pow, mul_pow, pow_succ]
    field_simp
  · have e1 : 1 + (b : ℂ)⁻¹ * (1 - z * conj ξ) = (1 + b - z * conj ξ) / b := by
      field_simp; ring
    have e2 : 1 - z * conj ξ / (1 + b : ℂ) = (1 + b - z * conj ξ) / (1 + b) := by
      field_simp
    rw [e1, e2]
    field_simp

/-- `pois a ζ` is the reciprocal of the number `P = (1 - |a|²) / |1 - conj a ξ|²` of the text,
where `ξ = φ_{-a}(ζ)`. -/
theorem pois_eq_inv {a ζ : ℂ} (ha : a ∈ disc) (hζ : ‖ζ‖ = 1) :
    pois a ζ = ((1 - ‖a‖ ^ 2) / ‖1 - conj a * mob (-a) ζ‖ ^ 2)⁻¹ := by
  have hd : 1 + conj a * ζ ≠ 0 := by simpa using den_ne_zero (neg_mem_disc ha) hζ.le
  have hp := one_sub_sq_pos ha
  have e1 : 1 - conj a * mob (-a) ζ = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) / (1 + conj a * ζ) := by
    have h3 : conj a * a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [mob, map_neg, neg_mul, sub_neg_eq_add, sub_neg_eq_add, eq_div_iff hd, sub_mul,
      mul_assoc, div_mul_cancel₀ _ hd]
    push_cast at h3 ⊢
    linear_combination -h3
  have e2 : ‖ζ + a‖ = ‖1 + conj a * ζ‖ := by
    have h := norm_mob_of_norm_one (neg_mem_disc ha) hζ
    rw [mob, map_neg, neg_mul, sub_neg_eq_add, sub_neg_eq_add, norm_div,
      div_eq_one_iff_eq (norm_ne_zero_iff.2 hd)] at h
    exact h
  have h4 : ‖1 + conj a * ζ‖ ≠ 0 := norm_ne_zero_iff.2 hd
  rw [e1, pois, e2, norm_div, Complex.norm_real, Real.norm_of_nonneg hp.le]
  field_simp

/-- **Formula (6)** as it stands in the text, for the two functions and with the number `P` of the
text. -/
theorem kernel_norm_le {a ζ : ℂ} (ha : a ∈ disc) (hζ : ‖ζ‖ = 1) : ∃ C : ℝ, 0 < C ∧
    ∀ σ : ℝ, 0 ≤ σ → taylorNorm (fun z =>
      1 / (1 + (Real.exp σ : ℂ) * (1 - mob a z * conj ζ)) -
      1 / (1 + (Real.exp σ : ℂ) * ((1 - ‖a‖ ^ 2) / ‖1 - conj a * mob (-a) ζ‖ ^ 2 : ℝ) *
        (1 - z * conj (mob (-a) ζ)))) ≤ ENNReal.ofReal (C * Real.exp (-σ)) := by
  obtain ⟨C, hC, h⟩ := kernel_compare ha hζ
  refine ⟨C, hC, fun σ hσ => ?_⟩
  have hx := Real.exp_pos (-σ)
  have hx1 : Real.exp (-σ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith)
  have hξ := norm_mob_of_norm_one (neg_mem_disc ha) hζ
  have hs : ∀ z ∈ Metric.ball (0 : ℂ) 1, HasSum (fun n => (kcoeff a ζ (Real.exp (-σ)) n -
      model (mob (-a) ζ) (pois a ζ * Real.exp (-σ)) n) * z ^ n)
      (1 / (1 + (Real.exp σ : ℂ) * (1 - mob a z * conj ζ)) -
      1 / (1 + (Real.exp σ : ℂ) * ((1 - ‖a‖ ^ 2) / ‖1 - conj a * mob (-a) ζ‖ ^ 2 : ℝ) *
        (1 - z * conj (mob (-a) ζ)))) := by
    intro z hz
    have hz1 : ‖z‖ ≤ 1 := by simpa using (Metric.mem_ball.1 hz).le
    have h1 := hasSum_kcoeff ha hζ hx hx1 hz1
    have h2 := hasSum_model (mul_pos (pois_pos ha hζ) hx) hξ hz1
    have e1 : ((Real.exp (-σ) : ℝ) : ℂ)⁻¹ = (Real.exp σ : ℂ) := by
      rw [← Complex.ofReal_inv, Real.exp_neg, inv_inv]
    have e2 : ((pois a ζ * Real.exp (-σ) : ℝ) : ℂ)⁻¹ = (Real.exp σ : ℂ) *
        ((1 - ‖a‖ ^ 2) / ‖1 - conj a * mob (-a) ζ‖ ^ 2 : ℝ) := by
      rw [← Complex.ofReal_inv, pois_eq_inv ha hζ, mul_inv, inv_inv, Real.exp_neg, inv_inv,
        mul_comm, Complex.ofReal_mul]
    rw [e1] at h1
    rw [e2] at h2
    simpa only [sub_mul] using h1.sub h2
  rw [taylorNorm]
  refine ENNReal.tsum_le_of_sum_range_le fun N => ?_
  simp_rw [tc_eq_of_hasSum one_pos hs, ← ofReal_norm]
  rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ => norm_nonneg _]
  exact ENNReal.ofReal_le_ofReal (h _ hx hx1 N)

end TaylorSeriesCentre
