import Conjectures.ExcursionCoverage.Binom
import Conjectures.ExcursionCoverage.Transforms
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Measure.Sub

/-! # Smoothing by a binomial component

The tilted law of `u⁻²`, `u` uniform, dominates a fixed multiple of Lebesgue measure on `(1, 3)`.
It therefore contains an independent fair choice between a point and its translate by one. -/

open MeasureTheory Set
open scoped ENNReal

namespace ExcursionCoverage

/-- The image of `exp(-θ u⁻²) du` on `(0,1)` under `u ↦ u⁻²`. -/
noncomputable def T (θ : ℝ) : Measure ℝ :=
  (lam.withDensity fun u => ENNReal.ofReal (Real.exp (-(θ * J u)))).map J

lemma measurable_J : Measurable J := by unfold J; fun_prop

lemma measurable_tilt (θ : ℝ) : Measurable fun u => ENNReal.ofReal (Real.exp (-(θ * J u))) := by
  have := measurable_J; fun_prop

lemma lintegral_tilt {θ : ℝ} (hθ : 0 ≤ θ) :
    ∫⁻ u, ENNReal.ofReal (Real.exp (-(θ * J u))) ∂lam = ENNReal.ofReal (F θ) := by
  have h := intble_F hθ
  rw [F, ofReal_integral_eq_lintegral_ofReal h (Filter.Eventually.of_forall fun u =>
    (Real.exp_pos _).le), lam]
  refine lintegral_congr fun u => ?_
  rw [neg_div_sq]; rfl

lemma isFinite_tilt {θ : ℝ} (hθ : 0 ≤ θ) : IsFiniteMeasure (lam.withDensity fun u =>
    ENNReal.ofReal (Real.exp (-(θ * J u)))) :=
  isFiniteMeasure_withDensity (by rw [lintegral_tilt hθ]; exact ENNReal.ofReal_ne_top)

lemma isFinite_T {θ : ℝ} (hθ : 0 ≤ θ) : IsFiniteMeasure (T θ) := by
  have := isFinite_tilt hθ
  unfold T; infer_instance

lemma T_univ {θ : ℝ} (hθ : 0 ≤ θ) : T θ univ = ENNReal.ofReal (F θ) := by
  rw [T, Measure.map_apply measurable_J MeasurableSet.univ, preimage_univ,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_tilt hθ]

/-- The tilted law dominates a multiple of Lebesgue measure on `(1, 3)`. -/
lemma dens_le {θ θ1 : ℝ} (hθ1 : θ ≤ θ1) (h0 : 0 ≤ θ) :
    ENNReal.ofReal (Real.exp (-(3 * θ1)) / 18) • volume.restrict (Ioo (1 : ℝ) 3) ≤ T θ := by
  refine Measure.le_iff.2 fun A hA => ?_
  set s := J ⁻¹' (A ∩ Ioo 1 3) ∩ Ioo (0 : ℝ) 1 with hs
  have hsm : MeasurableSet s := (measurable_J (hA.inter measurableSet_Ioo)).inter measurableSet_Ioo
  have himg : J '' s = A ∩ Ioo 1 3 := by
    ext y; constructor
    · rintro ⟨u, hu, rfl⟩; exact hu.1
    · intro hy
      have hy0 : 0 < y := one_pos.trans hy.2.1
      have hsy : 1 < √y := by rw [Real.lt_sqrt (by norm_num)]; simpa using hy.2.1
      have e : J (√y)⁻¹ = y := by rw [J, inv_pow, inv_inv, Real.sq_sqrt hy0.le]
      refine ⟨(√y)⁻¹, ⟨by rw [mem_preimage, e]; exact hy, by positivity, inv_lt_one_of_one_lt₀ hsy⟩, e⟩
  have hinj : InjOn J s := by
    intro u hu v hv h
    have h1 := inv_injective h
    exact (pow_left_inj₀ hu.2.1.le hv.2.1.le two_ne_zero).1 h1
  have hder : ∀ u ∈ s, HasDerivWithinAt J (-(2 * u) / (u ^ 2) ^ 2) s u := by
    intro u hu
    have h1 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * u) u := by simpa using hasDerivAt_pow 2 u
    exact (h1.inv (pow_pos hu.2.1 2).ne').hasDerivWithinAt
  have h1 := lintegral_image_eq_lintegral_abs_deriv_mul hsm hder hinj (fun _ => 1)
  simp only [himg, lintegral_one, Measure.restrict_apply_univ, mul_one] at h1
  have h2 : volume (A ∩ Ioo (1 : ℝ) 3) ≤ ENNReal.ofReal 18 * volume s := by
    rw [h1, ← setLIntegral_const]
    refine setLIntegral_mono measurable_const fun u hu => ENNReal.ofReal_le_ofReal ?_
    have hu0 := hu.2.1
    have hj := hu.1.2.2
    have hu2 : 0 < u ^ 2 := pow_pos hu0 2
    have h3 : 1 < 3 * u ^ 2 := by
      have : (u ^ 2)⁻¹ < 3 := hj
      rw [inv_lt_iff_one_lt_mul₀ hu2] at this; linarith
    rw [abs_div, abs_neg, abs_of_pos (by positivity : 0 < 2 * u), abs_of_pos (by positivity),
      div_le_iff₀ (by positivity)]
    nlinarith [hu.2.2]
  rw [Measure.smul_apply, Measure.restrict_apply hA, smul_eq_mul, T,
    Measure.map_apply measurable_J hA, withDensity_apply _ (measurable_J hA), lam,
    Measure.restrict_restrict (measurable_J hA)]
  calc _ ≤ ENNReal.ofReal (Real.exp (-(3 * θ1)) / 18) * (ENNReal.ofReal 18 * volume s) := by gcongr
    _ = ∫⁻ _ in s, ENNReal.ofReal (Real.exp (-(3 * θ1))) := by
        rw [setLIntegral_const, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2; ring
    _ ≤ ∫⁻ u in s, ENNReal.ofReal (Real.exp (-(θ * J u))) := by
        refine setLIntegral_mono (measurable_tilt θ) fun u hu => ENNReal.ofReal_le_ofReal
          (Real.exp_le_exp.2 ?_)
        have h1 := hu.1.2.1; have h2 := hu.1.2.2
        nlinarith
    _ ≤ _ := lintegral_mono_set (show s ⊆ J ⁻¹' A ∩ Ioo 0 1 from fun u hu => ⟨hu.1.1, hu.2⟩)

lemma meas_sh : Measurable fun x : ℝ => x + 1 := by fun_prop

/-- The translate by one. -/
noncomputable def sh (κ : Measure ℝ) : Measure ℝ := κ.map (· + 1)

instance (κ : Measure ℝ) [IsFiniteMeasure κ] : IsFiniteMeasure (sh κ) := by
  unfold sh; infer_instance

/-- The constant `η` of the decomposition. -/
noncomputable def eta (θ1 : ℝ) : ℝ := Real.exp (-(3 * θ1)) / 18

lemma eta_pos (θ1 : ℝ) : 0 < eta θ1 := by unfold eta; positivity

lemma decomp {θ θ1 : ℝ} (hθ1 : θ ≤ θ1) (h0 : 0 ≤ θ) : ∃ κ ϑ : Measure ℝ,
    IsFiniteMeasure κ ∧ IsFiniteMeasure ϑ ∧ T θ = (κ + sh κ) + ϑ ∧
    κ univ = ENNReal.ofReal (eta θ1) ∧ 0 ≤ F θ - 2 * eta θ1 ∧
    ϑ univ = ENNReal.ofReal (F θ - 2 * eta θ1) := by
  have hT := isFinite_T h0
  set c := ENNReal.ofReal (eta θ1) with hc
  have hcfin : c ≠ ∞ := ENNReal.ofReal_ne_top
  set κ : Measure ℝ := c • volume.restrict (Ioo 1 2) with hκ
  have hκf : IsFiniteMeasure κ := Measure.smul_finite _ hcfin
  have hle : κ + sh κ ≤ T θ := by
    refine le_trans ?_ (dens_le hθ1 h0)
    refine Measure.le_iff.2 fun A hA => ?_
    have h1 : sh κ A = c * volume (A ∩ Ioo 2 3) := by
      rw [sh, Measure.map_apply meas_sh hA, hκ, Measure.smul_apply, smul_eq_mul,
        Measure.restrict_apply (meas_sh hA)]
      congr 1
      rw [← measure_preimage_add_right volume (1 : ℝ) (A ∩ Ioo 2 3)]
      congr 1; ext y
      simp only [mem_inter_iff, mem_preimage, mem_Ioo]
      refine and_congr_right fun _ => ⟨fun h => ⟨?_, ?_⟩, fun h => ⟨?_, ?_⟩⟩ <;> linarith [h.1, h.2]
    rw [Measure.add_apply, h1, hκ, Measure.smul_apply, Measure.smul_apply, smul_eq_mul, smul_eq_mul,
      Measure.restrict_apply hA, Measure.restrict_apply hA, ← mul_add]
    refine mul_le_mul_right ?_ c
    rw [← measure_union _ (hA.inter measurableSet_Ioo)]
    · refine measure_mono ?_
      rintro y (h | h)
      · exact ⟨h.1, h.2.1, h.2.2.trans (by norm_num)⟩
      · exact ⟨h.1, lt_trans (by norm_num) h.2.1, h.2.2⟩
    · rw [Set.disjoint_left]; intro y h h'; exact lt_asymm h.2.2 h'.2.1
  have hκu : κ univ = c := by rw [hκ]; simp; norm_num
  have hshu : sh κ univ = c := by
    rw [sh, Measure.map_apply meas_sh MeasurableSet.univ, preimage_univ, hκu]
  have h2c : c + c = ENNReal.ofReal (2 * eta θ1) := by
    rw [hc, ← ENNReal.ofReal_add (eta_pos _).le (eta_pos _).le]; congr 1; ring
  have h3 : ENNReal.ofReal (2 * eta θ1) ≤ ENNReal.ofReal (F θ) := by
    rw [← T_univ h0, ← h2c]
    have := hle univ
    rwa [Measure.add_apply, hκu, hshu] at this
  rw [ENNReal.ofReal_le_ofReal_iff (F_pos h0).le] at h3
  refine ⟨κ, T θ - (κ + sh κ), hκf, inferInstance, ?_, hκu, by linarith, ?_⟩
  · rw [add_comm]; exact (Measure.sub_add_cancel_of_le hle).symm
  · rw [Measure.sub_apply MeasurableSet.univ hle, T_univ h0, Measure.add_apply, hκu, hshu, h2c,
      ENNReal.ofReal_sub _ (by have := eta_pos θ1; positivity)]

lemma measurable_sum_ms (q : ℕ) : Measurable fun u : Fin q → ℝ => (ms u).sum := by
  have : ∀ u : Fin q → ℝ, (ms u).sum = ∑ i, u i := fun u => rfl
  simp only [this]; fun_prop

lemma mm_sum {φ : ℝ → ℝ≥0∞} (h : Measurable φ) : Mm fun s : Multiset ℝ => φ s.sum :=
  fun q => h.comp (measurable_sum_ms q)

lemma mm_sum_int {φ : ℝ → ℝ≥0∞} (h : Measurable φ) (ϑ : Measure ℝ) [IsFiniteMeasure ϑ] (j : ℕ) :
    Mm fun s : Multiset ℝ => G ϑ j fun t => φ (s.sum + t.sum) := by
  refine mm_sum (φ := fun y => G ϑ j fun t => φ (y + t.sum)) ?_
  refine Measurable.lintegral_prod_right' (f := fun p : ℝ × (Fin j → ℝ) => φ (p.1 + (ms p.2).sum)) ?_
  exact h.comp (measurable_fst.add ((measurable_sum_ms j).comp measurable_snd))

/-- The binomial representation of a sum of points with law `(κ + sh κ) + ϑ`. -/
lemma G_smooth (κ ϑ : Measure ℝ) [IsFiniteMeasure κ] [IsFiniteMeasure ϑ] (q : ℕ) {φ : ℝ → ℝ≥0∞}
    (h : Measurable φ) :
    G ((κ + sh κ) + ϑ) q (fun s => φ s.sum) = ∑ x ∈ Finset.antidiagonal q, (q.choose x.1 : ℝ≥0∞) *
      G κ x.1 (fun s => G ϑ x.2 fun t =>
        ∑ i ∈ Finset.range (x.1 + 1), (x.1.choose i : ℝ≥0∞) * φ (s.sum + t.sum + i)) := by
  rw [G_add_measure _ _ q (mm_sum h)]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 1
  obtain ⟨j, k⟩ := x
  dsimp only
  have hφ : ∀ i : ℕ, Measurable fun y => φ (y + i) := fun i => h.comp (measurable_id.add_const _)
  simp only [Multiset.sum_add]
  have e1 : ∀ s : Multiset ℝ, (G ϑ k fun t => ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ≥0∞) *
      φ (s.sum + t.sum + i)) = ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ≥0∞) *
      G ϑ k fun t => φ (s.sum + t.sum + i) := by
    intro s
    have hmm : ∀ i : ℕ, Mm fun t : Multiset ℝ => φ (s.sum + t.sum + i) := fun i =>
      mm_sum (φ := fun y => φ (s.sum + y + i)) (h.comp (by fun_prop))
    rw [G_sum ϑ k _ fun i q => (hmm i q).const_mul _]
    exact Finset.sum_congr rfl fun i _ => G_const_mul ϑ k _ (hmm i)
  simp only [e1]
  have hmi : ∀ i : ℕ, Mm fun s : Multiset ℝ => G ϑ k fun t => φ (s.sum + t.sum + i) :=
    fun i => mm_sum_int (hφ i) ϑ k
  rw [G_sum κ j _ fun i q => (hmi i q).const_mul _, G_add_measure κ (sh κ) j (mm_sum_int h ϑ k),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ j := by simpa [Nat.lt_succ_iff] using hi
  rw [G_const_mul κ j _ (hmi i)]
  have e2 : j + 1 - 1 - i = j - i := by omega
  have e3 : j - (j - i) = i := by omega
  simp only [e2, e3, Nat.choose_symm hi']
  congr 1
  have e4 : j = (j - i) + i := by omega
  conv_rhs => rw [e4, ← G_append κ (j - i) i (hmi i)]
  refine G_congr _ _ fun s _ => ?_
  rw [sh, G_map κ meas_sh i (by
    have := mm_sum (φ := fun y => G ϑ k fun t => φ (s.sum + y + t.sum)) (by
      refine Measurable.lintegral_prod_right'
        (f := fun p : ℝ × (Fin k → ℝ) => φ (s.sum + p.1 + (ms p.2).sum)) ?_
      exact h.comp ((measurable_const.add measurable_fst).add
        ((measurable_sum_ms k).comp measurable_snd)))
    simpa only [Multiset.sum_add] using this)]
  refine G_congr _ _ fun t ht => G_congr _ _ fun r _ => ?_
  have : (t.map fun x => x + 1).sum = t.sum + i := by
    rw [Multiset.sum_map_add, Multiset.map_id', Multiset.map_const', Multiset.sum_replicate, ht]; simp
  congr 1
  simp only [Multiset.sum_add]
  rw [show (t.map (· + 1)).sum = t.sum + i from this]
  ring

lemma G_const (ν : Measure ℝ) [IsFiniteMeasure ν] (q : ℕ) (c : ℝ≥0∞) :
    G ν q (fun _ => c) = c * (ν univ) ^ q := by
  have := G_const_mul ν q c (Φ := fun _ => 1) (fun _ => measurable_const)
  rw [G_one] at this; simpa using this

/-- Each translate by integers of a bounded total mass is seen with probability `O(q^{-1/2})`. -/
lemma smooth_upper (θ1 : ℝ) : ∃ C > 0, ∀ θ, 0 ≤ θ → θ ≤ θ1 → ∀ (q : ℕ) (φ : ℝ → ℝ≥0∞) (N : ℝ≥0∞),
    Measurable φ → (∀ (z : ℝ) (n : ℕ), ∑ i ∈ Finset.range n, φ (z + i) ≤ N) →
    G (T θ) q (fun s => φ s.sum) ≤ N * ENNReal.ofReal (C * (F θ ^ q / √(q + 1))) := by
  have hη := eta_pos θ1
  refine ⟨2 * (1 / (2 * eta θ1) + 1), by positivity, fun θ h0 hθ q φ N hφ hN => ?_⟩
  obtain ⟨κ, ϑ, hκf, hϑf, hT, hκ, hr, hϑ⟩ := decomp hθ h0
  rw [hT, G_smooth κ ϑ q hφ]
  have step : ∀ x ∈ Finset.antidiagonal q, (q.choose x.1 : ℝ≥0∞) *
      G κ x.1 (fun s => G ϑ x.2 fun t =>
        ∑ i ∈ Finset.range (x.1 + 1), (x.1.choose i : ℝ≥0∞) * φ (s.sum + t.sum + i)) ≤
      N * ENNReal.ofReal (2 * ((q.choose x.1 : ℝ) * (2 * eta θ1) ^ x.1 * (F θ - 2 * eta θ1) ^ x.2 *
        (1 / √(x.1 + 1)))) := by
    intro x _
    have hin : ∀ s t : Multiset ℝ,
        ∑ i ∈ Finset.range (x.1 + 1), (x.1.choose i : ℝ≥0∞) * φ (s.sum + t.sum + i) ≤
        ENNReal.ofReal (2 ^ x.1 * (2 / √(x.1 + 1))) * N := by
      intro s t
      calc _ ≤ ∑ i ∈ Finset.range (x.1 + 1), ENNReal.ofReal (2 ^ x.1 * (2 / √(x.1 + 1))) *
            φ (s.sum + t.sum + i) := by
            refine Finset.sum_le_sum fun i _ => ?_
            gcongr
            rw [← ENNReal.ofReal_natCast]
            exact ENNReal.ofReal_le_ofReal (choose_le _ _)
        _ ≤ _ := by rw [← Finset.mul_sum]; gcongr; exact hN _ _
    calc _ ≤ (q.choose x.1 : ℝ≥0∞) * G κ x.1 (fun _ => G ϑ x.2 fun _ =>
          ENNReal.ofReal (2 ^ x.1 * (2 / √(x.1 + 1))) * N) := by
          gcongr
          exact G_mono _ _ fun s _ => G_mono _ _ fun t _ => hin s t
      _ = _ := by
          rw [G_const, G_const, hκ, hϑ, ← ENNReal.ofReal_pow hη.le, ← ENNReal.ofReal_pow hr,
            ← ENNReal.ofReal_natCast]
          rw [show ∀ a b c d e : ℝ≥0∞, a * (b * c * d * e) = c * (a * b * d * e) by intros; ring]
          rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          congr 2; rw [mul_pow]; ring
  refine (Finset.sum_le_sum step).trans ?_
  have hnn : ∀ x ∈ Finset.antidiagonal q, 0 ≤ 2 * ((q.choose x.1 : ℝ) * (2 * eta θ1) ^ x.1 *
      (F θ - 2 * eta θ1) ^ x.2 * (1 / √(x.1 + 1))) := fun x _ => by positivity
  rw [← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg hnn, ← Finset.mul_sum]
  refine mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) N
  have h2 := mix_sqrt (p := 2 * eta θ1) (by positivity) hr q
  rw [add_sub_cancel] at h2
  have h3 : F θ / (2 * eta θ1) + 1 ≤ 1 / (2 * eta θ1) + 1 := by gcongr; exact F_le_one h0
  have h4 : 0 ≤ F θ ^ q / √((q : ℝ) + 1) := by have := F_pos h0; positivity
  nlinarith

lemma meas_box (A : ℝ) : Measurable fun y : ℝ => if |y| ≤ A then (1 : ℝ≥0∞) else 0 :=
  Measurable.ite (measurableSet_le (by fun_prop) measurable_const) measurable_const measurable_const

lemma meas_win : Measurable fun y : ℝ => if 0 < y ∧ y ≤ 1 then (1 : ℝ≥0∞) else 0 :=
  Measurable.ite measurableSet_Ioc measurable_const measurable_const

/-- Concentration in a window of width `√k` forces mass `k^{-1/2}` in a unit window. -/
lemma smooth_lower {θ1 A : ℝ} (hA : 0 < A) : ∃ c > 0, ∃ k0 : ℕ, ∀ θ, 0 ≤ θ → θ ≤ θ1 →
    ∀ q : ℕ, k0 ≤ q → ∀ ρ : Measure ℝ, IsFiniteMeasure ρ →
      ENNReal.ofReal (3 / 4) * (ρ univ * ENNReal.ofReal (F θ ^ q)) ≤
        ∫⁻ z, G (T θ) q (fun s => if |z - s.sum| ≤ A * √(q + 1) then 1 else 0) ∂ρ →
      ENNReal.ofReal (c / √(q + 1)) * (ρ univ * ENNReal.ofReal (F θ ^ q)) ≤
        ∫⁻ z, G (T θ) q (fun s => if 0 < z - s.sum ∧ z - s.sum ≤ 1 then 1 else 0) ∂ρ := by
  have hη := eta_pos θ1
  obtain ⟨K, hK, k0, hwin⟩ := binom_window A (eta θ1 / 2) hA (by positivity)
  refine ⟨1 / (4 * K), by positivity, k0, fun θ h0 hθ q hq ρ hρ hyp => ?_⟩
  obtain ⟨κ, ϑ, hκf, hϑf, hT, hκ, hr, hϑ⟩ := decomp hθ h0
  have hF0 := F_pos h0
  have hF1 := F_le_one h0
  have hq0 : (0 : ℝ) < q + 1 := by positivity
  have hsq : 0 < √((q : ℝ) + 1) := Real.sqrt_pos.2 hq0
  have key : ∀ z : ℝ, G (T θ) q (fun s => if |z - s.sum| ≤ A * √(q + 1) then 1 else 0) ≤
      ENNReal.ofReal (1 / 2) * ENNReal.ofReal (F θ ^ q) + ENNReal.ofReal (K * √(q + 1)) *
      G (T θ) q (fun s => if 0 < z - s.sum ∧ z - s.sum ≤ 1 then 1 else 0) := by
    intro z
    have m1 : Measurable fun y : ℝ => if |z - y| ≤ A * √(q + 1) then (1 : ℝ≥0∞) else 0 :=
      (meas_box _).comp (measurable_const.sub measurable_id)
    have m2 : Measurable fun y : ℝ => if 0 < z - y ∧ z - y ≤ 1 then (1 : ℝ≥0∞) else 0 :=
      meas_win.comp (measurable_const.sub measurable_id)
    rw [hT, G_smooth κ ϑ q m1, G_smooth κ ϑ q m2]
    -- the pointwise binomial estimate
    have pt : ∀ x ∈ Finset.antidiagonal q, ∀ y : ℝ,
        ∑ i ∈ Finset.range (x.1 + 1), (x.1.choose i : ℝ≥0∞) *
          (if |z - (y + i)| ≤ A * √(q + 1) then 1 else 0) ≤
        ENNReal.ofReal (2 ^ x.1 / 4 + 2 ^ x.1 * (eta θ1 / 2 * (q + 1) * (1 / (x.1 + 1)))) +
        ENNReal.ofReal (K * √(q + 1)) * ∑ i ∈ Finset.range (x.1 + 1), (x.1.choose i : ℝ≥0∞) *
          (if 0 < z - (y + i) ∧ z - (y + i) ≤ 1 then 1 else 0) := by
      intro x hx y
      have hx' : x.1 < q + 1 := by have := Finset.mem_antidiagonal.1 hx; omega
      have h := hwin (q + 1) (by omega) x.1 hx' (z - y)
      have cv : ∀ (p : ℕ → Prop) [DecidablePred p],
          ∑ i ∈ Finset.range (x.1 + 1), (x.1.choose i : ℝ≥0∞) * (if p i then 1 else 0) =
          ENNReal.ofReal (∑ i ∈ Finset.range (x.1 + 1), (x.1.choose i : ℝ) * (if p i then 1 else 0)) := by
        intro p _
        rw [ENNReal.ofReal_sum_of_nonneg fun i _ => by split_ifs <;> simp]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> simp
      rw [cv, cv, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity)
        (mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => by split_ifs <;> simp))]
      refine ENNReal.ofReal_le_ofReal ?_
      simp only [sub_sub] at h
      push_cast at h
      have h5 : (if (x.1 : ℝ) + 1 ≤ eta θ1 / 2 * (q + 1) then (1 : ℝ) else 0) ≤
          eta θ1 / 2 * (q + 1) * (1 / (x.1 + 1)) := by
        split_ifs with h6
        · rw [mul_one_div, le_div_iff₀ (by positivity), one_mul]; exact h6
        · positivity
      have h7 : (2 : ℝ) ^ x.1 * (if (x.1 : ℝ) + 1 ≤ eta θ1 / 2 * (q + 1) then (1 : ℝ) else 0) ≤
          2 ^ x.1 * (eta θ1 / 2 * (q + 1) * (1 / (x.1 + 1))) := by gcongr
      linarith
    have m3 : ∀ j : ℕ, Measurable fun y : ℝ => ∑ i ∈ Finset.range (j + 1), (j.choose i : ℝ≥0∞) *
          (if 0 < z - (y + i) ∧ z - (y + i) ≤ 1 then 1 else 0) := fun j =>
      Finset.measurable_sum _ fun i _ => (m2.comp (measurable_id.add_const (i : ℝ))).const_mul _
    have step : ∀ x ∈ Finset.antidiagonal q, (q.choose x.1 : ℝ≥0∞) *
        G κ x.1 (fun s => G ϑ x.2 fun t => ∑ i ∈ Finset.range (x.1 + 1), (x.1.choose i : ℝ≥0∞) *
          (if |z - (s.sum + t.sum + i)| ≤ A * √(q + 1) then 1 else 0)) ≤
        ENNReal.ofReal (1 / 4 * ((q.choose x.1 : ℝ) * (2 * eta θ1) ^ x.1 * (F θ - 2 * eta θ1) ^ x.2) +
          eta θ1 / 2 * (q + 1) * ((q.choose x.1 : ℝ) * (2 * eta θ1) ^ x.1 *
            (F θ - 2 * eta θ1) ^ x.2 * (1 / (x.1 + 1)))) +
        ENNReal.ofReal (K * √(q + 1)) * ((q.choose x.1 : ℝ≥0∞) *
        G κ x.1 (fun s => G ϑ x.2 fun t => ∑ i ∈ Finset.range (x.1 + 1), (x.1.choose i : ℝ≥0∞) *
          (if 0 < z - (s.sum + t.sum + i) ∧ z - (s.sum + t.sum + i) ≤ 1 then 1 else 0))) := by
      intro x hx
      have e1 : ∀ s : Multiset ℝ, G ϑ x.2 (fun t => ∑ i ∈ Finset.range (x.1 + 1),
          (x.1.choose i : ℝ≥0∞) * (if |z - (s.sum + t.sum + i)| ≤ A * √(q + 1) then 1 else 0)) ≤
          ENNReal.ofReal (2 ^ x.1 / 4 + 2 ^ x.1 * (eta θ1 / 2 * (q + 1) * (1 / (x.1 + 1)))) *
            (ϑ univ) ^ x.2 +
          ENNReal.ofReal (K * √(q + 1)) * G ϑ x.2 fun t => ∑ i ∈ Finset.range (x.1 + 1),
          (x.1.choose i : ℝ≥0∞) *
            (if 0 < z - (s.sum + t.sum + i) ∧ z - (s.sum + t.sum + i) ≤ 1 then 1 else 0) := by
        intro s
        refine (G_mono ϑ x.2 fun t _ => pt x hx (s.sum + t.sum)).trans (le_of_eq ?_)
        rw [G_add ϑ x.2 (fun _ => measurable_const), G_const,
          G_const_mul ϑ x.2 _ (mm_sum (φ := fun y => ∑ i ∈ Finset.range (x.1 + 1),
            (x.1.choose i : ℝ≥0∞) * (if 0 < z - (s.sum + y + i) ∧ z - (s.sum + y + i) ≤ 1 then 1
              else 0)) ((m3 x.1).comp (measurable_const.add measurable_id)))]
      have e2 := G_mono κ x.1 fun s _ => e1 s
      rw [G_add κ x.1 (fun _ => measurable_const), G_const,
        G_const_mul κ x.1 _ (mm_sum_int (m3 x.1) ϑ x.2), hκ, hϑ] at e2
      refine (mul_le_mul_right e2 _).trans (le_of_eq ?_)
      rw [mul_add]
      congr 1
      · rw [← ENNReal.ofReal_pow hη.le, ← ENNReal.ofReal_pow hr, ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1; rw [mul_pow]; ring
      · ring
    refine (Finset.sum_le_sum step).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg
      fun x _ => by positivity, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
      mix_total, add_sub_cancel]
    gcongr
    rw [← ENNReal.ofReal_mul (by norm_num)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h2 := mix_sum (p := 2 * eta θ1) (by positivity) hr q
    rw [add_sub_cancel] at h2
    have h3 : eta θ1 / 2 * (q + 1) * (F θ ^ (q + 1) / ((q + 1) * (2 * eta θ1))) ≤ 1 / 4 * F θ ^ q := by
      have : eta θ1 / 2 * (q + 1) * (F θ ^ (q + 1) / ((q + 1) * (2 * eta θ1))) =
          1 / 4 * (F θ ^ q * F θ) := by rw [pow_succ]; field_simp; norm_num
      rw [this]
      have : F θ ^ q * F θ ≤ F θ ^ q * 1 := by gcongr
      linarith
    have h4 : eta θ1 / 2 * (q + 1) * (∑ x ∈ Finset.antidiagonal q, (q.choose x.1 : ℝ) *
        (2 * eta θ1) ^ x.1 * (F θ - 2 * eta θ1) ^ x.2 * (1 / (x.1 + 1))) ≤
        eta θ1 / 2 * (q + 1) * (F θ ^ (q + 1) / ((q + 1) * (2 * eta θ1))) := by gcongr
    linarith
  -- integrate over `z`
  set I := ∫⁻ z, G (T θ) q (fun s => if 0 < z - s.sum ∧ z - s.sum ≤ 1 then 1 else 0) ∂ρ with hI
  set m := ρ univ * ENNReal.ofReal (F θ ^ q) with hm
  have hmfin : m ≠ ∞ := ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top
  have h1 := hyp.trans (lintegral_mono key)
  rw [lintegral_add_left measurable_const, lintegral_const, lintegral_const_mul' _ _
    ENNReal.ofReal_ne_top] at h1
  have h2 : ENNReal.ofReal (1 / 4) * m ≤ ENNReal.ofReal (K * √(q + 1)) * I := by
    have e : ENNReal.ofReal (3 / 4) * m = ENNReal.ofReal (1 / 2) * m + ENNReal.ofReal (1 / 4) * m := by
      rw [← add_mul, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]; norm_num
    have e' : ENNReal.ofReal (1 / 2) * ENNReal.ofReal (F θ ^ q) * ρ univ = ENNReal.ofReal (1 / 2) * m := by
      rw [hm]; ring
    rw [e, e'] at h1
    exact (ENNReal.add_le_add_iff_left (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hmfin)).1 h1
  have hpos : 0 < K * √((q : ℝ) + 1) := by positivity
  calc ENNReal.ofReal (1 / (4 * K) / √(q + 1)) * m =
        ENNReal.ofReal (1 / (K * √((q : ℝ) + 1))) * (ENNReal.ofReal (1 / 4) * m) := by
        rw [← mul_assoc (ENNReal.ofReal (1 / (K * √((q : ℝ) + 1)))),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 2; field_simp
    _ ≤ ENNReal.ofReal (1 / (K * √((q : ℝ) + 1))) * (ENNReal.ofReal (K * √(q + 1)) * I) := by gcongr
    _ = I := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), one_div_mul_cancel hpos.ne']; simp

end ExcursionCoverage
