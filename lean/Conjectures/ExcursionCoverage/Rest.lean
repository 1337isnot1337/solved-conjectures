import Conjectures.ExcursionCoverage.Smooth
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # The law of the small pieces, given the size of the `k`th largest -/

open MeasureTheory Set
open scoped ENNReal

namespace ExcursionCoverage

/-- Uniform points beyond `τ`. -/
noncomputable def big (τ : ℝ) : Measure ℝ := volume.restrict (Ioo τ 1)

instance (τ : ℝ) : IsFiniteMeasure (big τ) := by unfold big; infer_instance

/-- The weight of `j` points beyond the `k`th smallest. -/
noncomputable def nb (k : ℕ) (τ : ℝ) (j : ℕ) : ℝ := ((j + (k - 1)).choose (k - 1) : ℝ) * τ ^ k

lemma nb_nonneg {k : ℕ} {τ : ℝ} (hτ : 0 ≤ τ) (j : ℕ) : 0 ≤ nb k τ j := by unfold nb; positivity

lemma measurable_sumJ (q : ℕ) : Measurable fun u : Fin q → ℝ => ((ms u).map J).sum := by
  simp only [sum_map_ms]
  exact Finset.measurable_sum _ fun i _ => measurable_J.comp (measurable_pi_apply i)

/-- The law of the normalized sum of the small pieces. -/
noncomputable def rest (k : ℕ) (τ : ℝ) : Measure ℝ :=
  Measure.sum fun j => ENNReal.ofReal (nb k τ j) •
    (Measure.pi fun _ : Fin j => big τ).map fun u => τ ^ 2 * ((ms u).map J).sum

lemma lintegral_rest (k : ℕ) (τ : ℝ) {φ : ℝ → ℝ≥0∞} (h : Measurable φ) :
    ∫⁻ y, φ y ∂rest k τ = ∑' j, ENNReal.ofReal (nb k τ j) *
      G (big τ) j fun s => φ (τ ^ 2 * (s.map J).sum) := by
  rw [rest, lintegral_sum_measure]
  refine tsum_congr fun j => ?_
  rw [lintegral_smul_measure, lintegral_map h ((measurable_sumJ j).const_mul _)]; rfl

/-- The part of `B` below `1/τ`. -/
noncomputable def Bt (τ s : ℝ) : ℝ := B s - ∫ v in Ioi (1 / τ), (Real.exp (s / v ^ 2) - 1)

lemma Bt_bounds {τ s : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) (hs : 0 ≤ s) :
    Bt τ s ≤ B s ∧ B s - s * Real.exp s * τ ≤ Bt τ s := by
  have h := B_tail (c := 1 / τ) ((one_le_div hτ).2 hτ1.le) hs
  rw [one_div_one_div] at h
  unfold Bt; constructor <;> linarith

lemma int_big {τ s : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) (hs : 0 ≤ s) :
    ∫⁻ u, ENNReal.ofReal (Real.exp (s * (τ ^ 2 * J u))) ∂big τ =
      ENNReal.ofReal (1 - τ * (1 - Bt τ s)) := by
  have hpt : ∀ u : ℝ, s * (τ ^ 2 * J u) = s / (τ⁻¹ * u) ^ 2 := fun u => by
    unfold J; rw [mul_pow, inv_pow]; field_simp
  have hcont : ContinuousOn (fun u : ℝ => Real.exp (s / (τ⁻¹ * u) ^ 2)) (Icc τ 1) := by
    refine Real.continuous_exp.comp_continuousOn (ContinuousOn.div continuousOn_const (by fun_prop) ?_)
    intro u hu; have : 0 < u := hτ.trans_le hu.1; positivity
  have hint : IntegrableOn (fun u : ℝ => Real.exp (s / (τ⁻¹ * u) ^ 2)) (Ioo τ 1) :=
    (hcont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  simp only [hpt]
  rw [big, ← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun u => (Real.exp_pos _).le)]
  congr 1
  have h1τ : 1 ≤ 1 / τ := (one_le_div hτ).2 hτ1.le
  have i1 := intble_B (c := 1) le_rfl hs
  -- `Bt` as an integral over a bounded interval
  have e1 : Bt τ s = ∫ v in (1 : ℝ)..(1 / τ), (Real.exp (s / v ^ 2) - 1) := by
    rw [Bt, B, intervalIntegral.integral_Ioi_sub_Ioi i1 h1τ]
  have i2 : IntervalIntegrable (fun v : ℝ => Real.exp (s / v ^ 2) - 1) volume 1 (1 / τ) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h1τ]; exact i1.mono_set Ioc_subset_Ioi_self
  have e2 : ∫ v in (1 : ℝ)..(1 / τ), Real.exp (s / v ^ 2) = Bt τ s + (1 / τ - 1) := by
    have := intervalIntegral.integral_add i2 (intervalIntegrable_const (c := (1 : ℝ)) (μ := volume)
      (a := 1) (b := 1 / τ))
    simp only [sub_add_cancel, intervalIntegral.integral_const, smul_eq_mul, mul_one] at this
    rw [this, e1]
  have e3 := intervalIntegral.integral_comp_mul_left (a := τ) (b := 1)
    (fun v : ℝ => Real.exp (s / v ^ 2)) (inv_ne_zero hτ.ne')
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hτ1.le, e3,
    inv_mul_cancel₀ hτ.ne', mul_one, inv_inv, ← one_div, e2, smul_eq_mul]
  field_simp; ring

/-- The transform of the law of the small pieces. -/
lemma rest_mgf {k : ℕ} (hk : 1 ≤ k) {τ s : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) (hs : 0 ≤ s) (hB : B s < 1) :
    ∫⁻ y, ENNReal.ofReal (Real.exp (s * y)) ∂rest k τ = ENNReal.ofReal ((1 / (1 - Bt τ s)) ^ k) := by
  have hm : ∀ c : ℝ, Measurable fun u => ENNReal.ofReal (Real.exp (c * (τ ^ 2 * J u))) := fun c => by
    have := measurable_J; fun_prop
  rw [lintegral_rest k τ (by fun_prop)]
  have hBt := (Bt_bounds hτ hτ1 hs).1
  set r := 1 - τ * (1 - Bt τ s) with hr
  have hr1 : r < 1 := by have : 0 < τ * (1 - Bt τ s) := mul_pos hτ (by linarith); linarith
  have hr0 : 0 ≤ r := by
    have h1 := int_big hτ hτ1 hs
    have h2 : ENNReal.ofReal (1 - τ) ≤ ENNReal.ofReal r := by
      rw [← h1]
      calc _ = ∫⁻ _, 1 ∂big τ := by rw [lintegral_one, big]; simp
        _ ≤ _ := lintegral_mono fun u => by
          rw [← ENNReal.ofReal_one]
          refine ENNReal.ofReal_le_ofReal (Real.one_le_exp ?_)
          have : 0 ≤ J u := by unfold J; positivity
          positivity
    by_contra h; push Not at h
    rw [ENNReal.ofReal_of_nonpos h.le] at h2
    have := ENNReal.ofReal_pos.2 (show 0 < 1 - τ by linarith)
    exact absurd h2 (not_le.2 this)
  have e1 : ∀ j, G (big τ) j (fun t => ENNReal.ofReal (Real.exp (s * (τ ^ 2 * (t.map J).sum)))) =
      ENNReal.ofReal (r ^ j) := by
    intro j
    have h1 : ∀ t : Multiset ℝ, ENNReal.ofReal (Real.exp (s * (τ ^ 2 * (t.map J).sum))) =
        (t.map fun u => ENNReal.ofReal (Real.exp (s * (τ ^ 2 * J u)))).prod := by
      intro t
      induction t using Multiset.induction with
      | empty => simp
      | cons a t ih =>
        rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.prod_cons, ← ih,
          ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
        congr 2; ring
    simp only [h1]
    rw [G_prod _ j (hm s), int_big hτ hτ1 hs, ENNReal.ofReal_pow hr0]
  simp only [e1]
  have hs1 := hasSum_choose_mul_geometric_of_norm_lt_one (k - 1) (r := r) (by
    rw [Real.norm_eq_abs, abs_of_nonneg hr0]; exact hr1)
  have hs2 := hs1.mul_left (τ ^ k)
  have e2 : ∀ j, ENNReal.ofReal (nb k τ j) * ENNReal.ofReal (r ^ j) =
      ENNReal.ofReal (τ ^ k * (((j + (k - 1)).choose (k - 1) : ℝ) * r ^ j)) := fun j => by
    rw [← ENNReal.ofReal_mul (nb_nonneg hτ.le j), nb]; congr 1; ring
  simp only [e2]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hs2.summable, hs2.tsum_eq,
    Nat.sub_add_cancel hk]
  congr 1
  rw [show 1 - r = τ * (1 - Bt τ s) by rw [hr]; ring, mul_pow, div_pow, one_pow]
  have h3 : 0 < 1 - Bt τ s := by linarith
  field_simp

lemma J_nonneg (u : ℝ) : 0 ≤ J u := by unfold J; positivity

/-- The normalized joint law: `y` is the sum of the small pieces, `s` are the `k - 1` large ones. -/
noncomputable def E (k : ℕ) (τ : ℝ) (Ψ : ℝ → ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ y, G lam (k - 1) (fun s => Ψ y (1 + (s.map J).sum)) ∂rest k τ

lemma E_mono (k : ℕ) (τ : ℝ) {Ψ Ψ' : ℝ → ℝ → ℝ≥0∞} (h : ∀ y H, Ψ y H ≤ Ψ' y H) :
    E k τ Ψ ≤ E k τ Ψ' := lintegral_mono fun _ => G_mono _ _ fun _ _ => h _ _

instance (k : ℕ) (τ : ℝ) : SFinite (rest k τ) := by unfold rest; infer_instance

lemma E_inner_meas (q : ℕ) {Ψ : ℝ → ℝ → ℝ≥0∞} (h : Measurable (Function.uncurry Ψ)) :
    Measurable fun y => G lam q (fun s => Ψ y (1 + (s.map J).sum)) := by
  refine Measurable.lintegral_prod_right'
    (f := fun p : ℝ × (Fin q → ℝ) => Ψ p.1 (1 + ((ms p.2).map J).sum)) ?_
  exact h.comp (measurable_fst.prodMk (((measurable_sumJ q).comp measurable_snd).const_add 1))

lemma mm_sumJ {φ : ℝ → ℝ≥0∞} (h : Measurable φ) :
    Mm fun s : Multiset ℝ => φ (1 + (s.map J).sum) :=
  fun q => h.comp ((measurable_sumJ q).const_add 1)

lemma E_add (k : ℕ) (τ : ℝ) {Ψ Ψ' : ℝ → ℝ → ℝ≥0∞} (h : Measurable (Function.uncurry Ψ)) :
    E k τ (fun y H => Ψ y H + Ψ' y H) = E k τ Ψ + E k τ Ψ' := by
  rw [E, E, E, ← lintegral_add_left (E_inner_meas _ h)]
  refine lintegral_congr fun y => ?_
  exact G_add lam _ (mm_sumJ (h.comp measurable_prodMk_left))

lemma E_const_mul (k : ℕ) (τ : ℝ) (c : ℝ≥0∞) {Ψ : ℝ → ℝ → ℝ≥0∞} (h : Measurable (Function.uncurry Ψ)) :
    E k τ (fun y H => c * Ψ y H) = c * E k τ Ψ := by
  rw [E, E, ← lintegral_const_mul _ (E_inner_meas _ h)]
  refine lintegral_congr fun y => ?_
  exact G_const_mul lam _ _ (mm_sumJ (h.comp measurable_prodMk_left))

/-- Tilting the large pieces. -/
lemma G_tilt (q : ℕ) {θ : ℝ} (hθ : 0 ≤ θ) {φ : ℝ → ℝ≥0∞} (h : Measurable φ) :
    G lam q (fun s => ENNReal.ofReal (Real.exp (-(θ * (s.map J).sum))) * φ (s.map J).sum) =
      G (T θ) q fun s => φ s.sum := by
  have := isFinite_tilt hθ
  have := isFinite_T hθ
  rw [T] at *
  have hm : Mm fun s : Multiset ℝ => φ (s.map J).sum := fun q => h.comp (measurable_sumJ q)
  rw [G_map _ measurable_J q (mm_sum h), G_withDensity lam q (measurable_tilt θ) hm]
  refine G_congr _ _ fun s hs => ?_
  clear hs
  congr 1
  induction s using Multiset.induction with
  | empty => simp
  | cons a t ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.prod_cons, ← ih,
      ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2; ring

/-- The joint transform. -/
lemma E_exp {k : ℕ} (hk : 1 ≤ k) {τ s θ : ℝ} (hτ : 0 < τ) (hτ1 : τ < 1) (hs : 0 ≤ s) (hB : B s < 1)
    (hθ : 0 ≤ θ) : E k τ (fun y H => ENNReal.ofReal (Real.exp (s * y - θ * H))) =
      ENNReal.ofReal ((1 / (1 - Bt τ s)) ^ k * (F θ ^ (k - 1) * Real.exp (-θ))) := by
  have h1 : ∀ y : ℝ, G lam (k - 1) (fun t => ENNReal.ofReal (Real.exp (s * y - θ * (1 + (t.map J).sum)))) =
      ENNReal.ofReal (F θ ^ (k - 1) * Real.exp (-θ)) * ENNReal.ofReal (Real.exp (s * y)) := by
    intro y
    have h2 : ∀ t : Multiset ℝ, ENNReal.ofReal (Real.exp (s * y - θ * (1 + (t.map J).sum))) =
        ENNReal.ofReal (Real.exp (-(θ * (t.map J).sum))) *
          (fun _ => ENNReal.ofReal (Real.exp (s * y) * Real.exp (-θ))) (t.map J).sum := fun t => by
      dsimp only
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← Real.exp_add]; congr 2; ring
    have := isFinite_T hθ
    simp only [h2]
    rw [G_tilt (k - 1) hθ (φ := fun _ => ENNReal.ofReal (Real.exp (s * y) * Real.exp (-θ)))
      measurable_const, G_const, T_univ hθ, ← ENNReal.ofReal_pow (F_pos hθ).le,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by have := F_pos hθ; positivity)]
    congr 1; ring
  simp only [E, h1]
  rw [lintegral_const_mul _ (by fun_prop), rest_mgf hk hτ hτ1 hs hB,
    ← ENNReal.ofReal_mul (by have := F_pos hθ; positivity)]
  congr 1; ring

end ExcursionCoverage
