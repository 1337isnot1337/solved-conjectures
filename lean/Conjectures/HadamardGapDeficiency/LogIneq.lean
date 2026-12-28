import Conjectures.HadamardGapDeficiency.Poisson
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# `log |F(z)|` is at most the Poisson mean of `log |F|`

For `F(z) = p(e^{iz})` with a polynomial `p`, the inequality is proved for each linear factor.
A zero outside the unit circle gives an equality, a zero inside is reflected, and a zero on the
circle is a limit case that uses Fatou's lemma.
-/

open MeasureTheory Real Complex Filter Topology
open scoped ENNReal NNReal

namespace HadamardGapDeficiency

/-- The point `e^{iz}` at `z = u + yx`, where `x` is real. -/
noncomputable def bd (u y x : ℝ) : ℂ := cexp ((u + y * x : ℝ) * I)

/-- The point `e^{iz}` at `z = u + iy`. -/
noncomputable def pt (u y : ℝ) : ℂ := (rexp (-y) : ℂ) * cexp (u * I)

lemma norm_bd (u y x : ℝ) : ‖bd u y x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

lemma continuous_bd (u y : ℝ) : Continuous (bd u y) := by unfold bd; fun_prop

lemma norm_pt (u y : ℝ) : ‖pt u y‖ = rexp (-y) := by
  rw [pt, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]

lemma integral_bd_pow (u : ℝ) {y : ℝ} (hy : 0 < y) (n : ℕ) :
    ∫ x, bd u y x ^ n ∂P = pt u y ^ n := by
  have h : ∀ x, bd u y x ^ n = cexp (n * u * I) * cexp ((n * y : ℝ) * x * I) := by
    intro x
    rw [bd, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
  simp only [h]
  rw [integral_const_mul, integral_exp_P, abs_of_nonneg (by positivity), pt, mul_pow]
  simp only [Complex.ofReal_exp]
  rw [← Complex.exp_nat_mul, ← Complex.exp_nat_mul, mul_comm]
  congr 2 <;> push_cast <;> ring

/-- The mean value property for `log |1 - a e^{iz}|` with `|a| < 1`. -/
lemma integral_log_one_sub (u : ℝ) {y : ℝ} (hy : 0 < y) {a : ℂ} (ha : ‖a‖ < 1) :
    Integrable (fun x => Real.log ‖1 - a * bd u y x‖) P ∧
    ∫ x, Real.log ‖1 - a * bd u y x‖ ∂P = Real.log ‖1 - a * pt u y‖ := by
  have hn : ∀ x, ‖a * bd u y x‖ < 1 := fun x => by rwa [norm_mul, norm_bd, mul_one]
  have hc : Continuous fun x => Complex.log (1 - a * bd u y x) := by
    refine Continuous.clog ?_ fun x => ?_
    · have := continuous_bd u y; fun_prop
    · have := hn x
      left
      have h2 := (abs_le.1 (Complex.abs_re_le_norm (a * bd u y x))).2
      simp only [Complex.sub_re, Complex.one_re]; linarith
  have hs : ∀ x, HasSum (fun n : ℕ => (a * bd u y x) ^ n / n) (-Complex.log (1 - a * bd u y x)) :=
    fun x => Complex.hasSum_taylorSeries_neg_log (hn x)
  have hpt : ‖a * pt u y‖ < 1 := by
    rw [norm_mul, norm_pt]
    calc ‖a‖ * rexp (-y) ≤ ‖a‖ * 1 := by gcongr; exact Real.exp_le_one_iff.2 (by linarith)
      _ < 1 := by simpa
  have hbound : ∀ (n : ℕ) x, ‖(a * bd u y x) ^ n / n‖ ≤ ‖a‖ ^ n := by
    intro n x
    rw [norm_div, norm_pow, norm_mul, norm_bd, mul_one, Complex.norm_natCast]
    rcases Nat.eq_zero_or_pos n with h | h
    · simp [h]
    · exact div_le_self (by positivity) (by exact_mod_cast h)
  have hsum : Summable fun n : ℕ => ‖a‖ ^ n := summable_geometric_of_lt_one (norm_nonneg _) ha
  have hcb := continuous_bd u y
  have key : HasSum (fun n : ℕ => ∫ x, (a * bd u y x) ^ n / n ∂P)
      (∫ x, -Complex.log (1 - a * bd u y x) ∂P) := by
    refine hasSum_integral_of_dominated_convergence (fun n _ => ‖a‖ ^ n) (fun n => ?_)
      (fun n => Eventually.of_forall (hbound n)) (Eventually.of_forall fun _ => hsum)
      (integrable_const _) (Eventually.of_forall hs)
    exact (Continuous.aestronglyMeasurable (by fun_prop))
  have hterm : ∀ n : ℕ, ∫ x, (a * bd u y x) ^ n / n ∂P = (a * pt u y) ^ n / n := by
    intro n
    simp only [mul_pow, mul_div_assoc]
    rw [integral_const_mul, integral_div, integral_bd_pow u hy]
  simp only [hterm] at key
  have h1 := key.unique (Complex.hasSum_taylorSeries_neg_log hpt)
  rw [integral_neg, neg_inj] at h1
  have hint : Integrable (fun x => Complex.log (1 - a * bd u y x)) P := by
    refine Integrable.of_bound hc.aestronglyMeasurable (∑' n : ℕ, ‖a‖ ^ n)
      (Eventually.of_forall fun x => ?_)
    rw [← norm_neg, ← (hs x).tsum_eq]
    exact tsum_of_norm_bounded hsum.hasSum fun n => hbound n x
  refine ⟨by simpa only [RCLike.re_eq_complex_re, Complex.log_re] using hint.re, ?_⟩
  have h2 := congrArg Complex.re h1
  rw [Complex.log_re, ← RCLike.re_eq_complex_re, ← integral_re hint] at h2
  simpa only [RCLike.re_eq_complex_re, Complex.log_re] using h2

/-- The inequality for `1 - a e^{iz}` with `|a| = 1`. -/
lemma log_one_sub_unit (u : ℝ) {y : ℝ} (hy : 0 < y) {a : ℂ} (ha : ‖a‖ = 1) :
    Integrable (fun x => Real.log ‖1 - a * bd u y x‖) P ∧
    Real.log ‖1 - a * pt u y‖ ≤ ∫ x, Real.log ‖1 - a * bd u y x‖ ∂P := by
  let r : ℕ → ℝ := fun n => 1 - 1 / ((n : ℝ) + 1)
  have hr0 : ∀ n, 0 ≤ r n := fun n => by
    have : 1 / ((n : ℝ) + 1) ≤ 1 := by rw [div_le_one (by positivity)]; linarith [n.cast_nonneg (α := ℝ)]
    simp only [r]; linarith
  have hr1 : ∀ n, r n < 1 := fun n => by
    have : 0 < 1 / ((n : ℝ) + 1) := by positivity
    simp only [r]; linarith
  have hrt : Tendsto r atTop (𝓝 1) := by
    simpa [r] using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_sub 1
  have hna : ∀ n, ‖(r n : ℂ) * a‖ < 1 := fun n => by
    rw [norm_mul, ha, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hr0 n)]
    exact hr1 n
  have hcb := continuous_bd u y
  have hle : ∀ w : ℂ, ‖w‖ ≤ 1 → Real.log ‖1 - w‖ ≤ Real.log 2 := by
    intro w hw
    rcases (norm_nonneg (1 - w)).eq_or_lt with h | h
    · rw [← h, Real.log_zero]; positivity
    · apply Real.log_le_log h
      calc ‖1 - w‖ ≤ ‖(1 : ℂ)‖ + ‖w‖ := norm_sub_le _ _
        _ ≤ 2 := by rw [norm_one]; linarith
  have hconv : ∀ w : ℂ, ‖w‖ ≤ 1 → 1 - a * w ≠ 0 →
      Tendsto (fun n => ENNReal.ofReal (Real.log 2 - Real.log ‖1 - r n * a * w‖)) atTop
        (𝓝 (ENNReal.ofReal (Real.log 2 - Real.log ‖1 - a * w‖))) := by
    intro w _ h0
    apply ENNReal.tendsto_ofReal
    apply Tendsto.const_sub
    apply (Real.continuousAt_log (norm_ne_zero_iff.2 h0)).tendsto.comp
    apply Tendsto.norm
    have := ((Complex.continuous_ofReal.tendsto 1).comp hrt)
    simpa using ((this.mul_const a).mul_const w).const_sub 1
  have hwb : ∀ x, ‖a * bd u y x‖ ≤ 1 := fun x => by rw [norm_mul, ha, norm_bd, one_mul]
  have hwp : ‖pt u y‖ < 1 := by rw [norm_pt]; exact Real.exp_lt_one_iff.2 (by linarith)
  have hp0 : 1 - a * pt u y ≠ 0 := by
    intro h
    have h2 : ‖a * pt u y‖ = 1 := by rw [← sub_eq_zero.1 h, norm_one]
    rw [norm_mul, ha, one_mul] at h2; linarith
  have hfatou : ∫⁻ x, ENNReal.ofReal (Real.log 2 - Real.log ‖1 - a * bd u y x‖) ∂P
      ≤ ENNReal.ofReal (Real.log 2 - Real.log ‖1 - a * pt u y‖) := by
    calc _ ≤ ∫⁻ x, liminf (fun n => ENNReal.ofReal
            (Real.log 2 - Real.log ‖1 - r n * a * bd u y x‖)) atTop ∂P := by
          apply lintegral_mono
          intro x
          by_cases h0 : 1 - a * bd u y x = 0
          · refine le_liminf_of_le (by isBoundedDefault) (Eventually.of_forall fun n => ?_)
            apply ENNReal.ofReal_le_ofReal
            rw [h0, norm_zero, Real.log_zero]
            have : 1 - r n * a * bd u y x = ((1 - r n : ℝ) : ℂ) := by
              rw [mul_assoc, ← sub_eq_zero.1 h0]; push_cast; ring
            rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [hr1 n])]
            have := Real.log_nonpos (x := 1 - r n) (by linarith [hr1 n]) (by linarith [hr0 n])
            linarith
          · exact (hconv _ (norm_bd u y x).le h0).liminf_eq.ge
      _ ≤ liminf (fun n => ∫⁻ x, ENNReal.ofReal
            (Real.log 2 - Real.log ‖1 - r n * a * bd u y x‖) ∂P) atTop := by
          apply lintegral_liminf_le
          intro n
          have : Measurable fun x => 1 - r n * a * bd u y x := by fun_prop
          fun_prop
      _ = liminf (fun n => ENNReal.ofReal (Real.log 2 - Real.log ‖1 - r n * a * pt u y‖))
            atTop := by
          congr 1; ext n
          obtain ⟨hi, he⟩ := integral_log_one_sub u hy (hna n)
          have hi' : Integrable (fun x => Real.log 2 - Real.log ‖1 - r n * a * bd u y x‖) P :=
            (integrable_const _).sub hi
          rw [← ofReal_integral_eq_lintegral_ofReal hi'
            (Eventually.of_forall fun x => sub_nonneg.2 (hle _ ?_)),
            integral_sub (integrable_const _) hi, he]
          · simp
          · rw [norm_mul, norm_bd, mul_one]; exact (hna n).le
      _ = _ := (hconv _ hwp.le hp0).liminf_eq
  have hm : Measurable fun x => Real.log 2 - Real.log ‖1 - a * bd u y x‖ := by
    have : Measurable fun x => 1 - a * bd u y x := by fun_prop
    fun_prop
  have hnn : ∀ x, 0 ≤ Real.log 2 - Real.log ‖1 - a * bd u y x‖ :=
    fun x => sub_nonneg.2 (hle _ (hwb x))
  have hi : Integrable (fun x => Real.log 2 - Real.log ‖1 - a * bd u y x‖) P := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Eventually.of_forall hnn)]
    exact hfatou.trans_lt ENNReal.ofReal_lt_top
  have hi2 : Integrable (fun x => Real.log ‖1 - a * bd u y x‖) P := by
    refine ((integrable_const (Real.log 2)).sub hi).congr (Eventually.of_forall fun x => ?_)
    simp
  refine ⟨hi2, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall hnn),
    ENNReal.ofReal_le_ofReal_iff (sub_nonneg.2 (hle _ (by rw [norm_mul, ha, one_mul]; exact hwp.le))),
    integral_sub (integrable_const _) hi2] at hfatou
  simp at hfatou
  linarith

/-- The inequality for one linear factor `e^{iz} - ρ`. -/
lemma log_linear (u : ℝ) {y : ℝ} (hy : 0 < y) (ρ : ℂ) :
    Integrable (fun x => Real.log ‖bd u y x - ρ‖) P ∧
    (pt u y - ρ ≠ 0 → Real.log ‖pt u y - ρ‖ ≤ ∫ x, Real.log ‖bd u y x - ρ‖ ∂P) := by
  have hwp : ‖pt u y‖ < 1 := by rw [norm_pt]; exact Real.exp_lt_one_iff.2 (by linarith)
  rcases le_or_gt ‖ρ‖ 1 with h | h
  · -- reflect the zero
    have key : Integrable (fun x => Real.log ‖1 - starRingEnd ℂ ρ * bd u y x‖) P ∧
        Real.log ‖1 - starRingEnd ℂ ρ * pt u y‖
          ≤ ∫ x, Real.log ‖1 - starRingEnd ℂ ρ * bd u y x‖ ∂P := by
      rcases h.lt_or_eq with h | h
      · obtain ⟨h1, h2⟩ := integral_log_one_sub u hy (a := starRingEnd ℂ ρ) (by simpa using h)
        exact ⟨h1, h2.ge⟩
      · exact log_one_sub_unit u hy (by simpa using h)
    have hsq : ∀ w : ℂ, ‖1 - starRingEnd ℂ ρ * w‖ ^ 2 - ‖w - ρ‖ ^ 2
        = (1 - ‖w‖ ^ 2) * (1 - ‖ρ‖ ^ 2) := by
      intro w
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.one_re,
        Complex.one_im]
      ring
    have e : ∀ x, ‖bd u y x - ρ‖ = ‖1 - starRingEnd ℂ ρ * bd u y x‖ := by
      intro x
      have := hsq (bd u y x)
      rw [norm_bd] at this
      exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 (by linarith)
    simp only [e]
    refine ⟨key.1, fun h0 => le_trans (Real.log_le_log (norm_pos_iff.2 h0) ?_) key.2⟩
    refine (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    have h1 := hsq (pt u y)
    have h2 : 0 ≤ (1 - ‖pt u y‖ ^ 2) * (1 - ‖ρ‖ ^ 2) := by
      apply mul_nonneg <;> nlinarith [norm_nonneg ρ, norm_nonneg (pt u y)]
    linarith
  · have hρ : ρ ≠ 0 := norm_pos_iff.1 (by linarith)
    have hρ1 : ‖ρ⁻¹‖ < 1 := by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h
    obtain ⟨h1, h2⟩ := integral_log_one_sub u hy hρ1
    have e : ∀ w : ℂ, ‖w‖ ≤ 1 →
        Real.log ‖w - ρ‖ = Real.log ‖ρ‖ + Real.log ‖1 - ρ⁻¹ * w‖ := by
      intro w hw
      have h3 : 1 - ρ⁻¹ * w ≠ 0 := by
        intro h4
        have h5 : ‖ρ⁻¹ * w‖ = 1 := by rw [← sub_eq_zero.1 h4, norm_one]
        rw [norm_mul] at h5
        nlinarith [norm_nonneg w, norm_nonneg ρ⁻¹]
      rw [← Real.log_mul (norm_ne_zero_iff.2 hρ) (norm_ne_zero_iff.2 h3), ← norm_mul, ← norm_neg]
      congr 2; field_simp; ring
    have e2 : (fun x => Real.log ‖bd u y x - ρ‖)
        = fun x => Real.log ‖ρ‖ + Real.log ‖1 - ρ⁻¹ * bd u y x‖ :=
      funext fun x => e _ (norm_bd u y x).le
    rw [e2]
    refine ⟨(integrable_const _).add h1, fun _ => ?_⟩
    rw [integral_add (integrable_const _) h1, h2, e _ hwp.le]
    simp

lemma countable_bd (u : ℝ) {y : ℝ} (hy : 0 < y) {s : Set ℂ} (hs : s.Countable) :
    {x | bd u y x ∈ s}.Countable := by
  have h : {x | bd u y x ∈ s} = (fun x : ℝ => ((u + y * x : ℝ) * I : ℂ)) ⁻¹' (cexp ⁻¹' s) := rfl
  rw [h]
  refine hs.preimage_cexp.preimage fun a b hab => ?_
  have h1 := mul_right_cancel₀ Complex.I_ne_zero hab
  have h2 : u + y * a = u + y * b := by exact_mod_cast h1
  exact mul_left_cancel₀ hy.ne' (add_left_cancel h2)

lemma P_ac : P ≪ volume := by rw [P_eq]; exact withDensity_absolutelyContinuous _ _

lemma ae_bd_notMem (u : ℝ) {y : ℝ} (hy : 0 < y) {s : Set ℂ} (hs : s.Countable) :
    ∀ᵐ x ∂P, bd u y x ∉ s := by
  apply P_ac.ae_le
  rw [mem_ae_iff]
  convert (countable_bd u hy hs).measure_zero volume using 2
  ext x; simp

lemma ae_eval_ne_zero (u : ℝ) {y : ℝ} (hy : 0 < y) {p : Polynomial ℂ} (hp : p ≠ 0) :
    ∀ᵐ x ∂P, p.eval (bd u y x) ≠ 0 := by
  filter_upwards [ae_bd_notMem u hy (p.roots.toFinset.countable_toSet)] with x hx h
  exact hx (by simp [hp, h])

/-- `log |p(e^{iz})| ≤ E_z log |p(e^{i·})|` for a nonzero polynomial `p`, with the integrability of
the right side, and with `z = u + iy`. -/
lemma log_poly (u : ℝ) {y : ℝ} (hy : 0 < y) {p : Polynomial ℂ} (hp : p ≠ 0) :
    Integrable (fun x => Real.log ‖p.eval (bd u y x)‖) P ∧
    (p.eval (pt u y) ≠ 0 →
      Real.log ‖p.eval (pt u y)‖ ≤ ∫ x, Real.log ‖p.eval (bd u y x)‖ ∂P) := by
  have hs := (IsAlgClosed.splits p).eq_prod_roots
  have hprod : ∀ s : Multiset ℂ,
      Integrable (fun x => Real.log ‖((s.map (Polynomial.X - Polynomial.C ·)).prod).eval
        (bd u y x)‖) P ∧
      (((s.map (Polynomial.X - Polynomial.C ·)).prod).eval (pt u y) ≠ 0 →
        Real.log ‖((s.map (Polynomial.X - Polynomial.C ·)).prod).eval (pt u y)‖
          ≤ ∫ x, Real.log ‖((s.map (Polynomial.X - Polynomial.C ·)).prod).eval (bd u y x)‖ ∂P) := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons ρ s ih =>
      obtain ⟨l1, l2⟩ := log_linear u hy ρ
      have hae : (fun x => Real.log ‖(((ρ ::ₘ s).map (Polynomial.X - Polynomial.C ·)).prod).eval
          (bd u y x)‖) =ᵐ[P] fun x => Real.log ‖bd u y x - ρ‖ +
            Real.log ‖((s.map (Polynomial.X - Polynomial.C ·)).prod).eval (bd u y x)‖ := by
        filter_upwards [ae_bd_notMem u hy (Set.countable_singleton ρ), ae_eval_ne_zero u hy
          (Polynomial.monic_multiset_prod_of_monic s _
            fun ρ _ => Polynomial.monic_X_sub_C ρ).ne_zero] with x hx hx2
        simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul,
          Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]
        rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 (sub_ne_zero.2 hx))
          (norm_ne_zero_iff.2 hx2)]
      rw [integrable_congr hae, integral_congr_ae hae]
      refine ⟨l1.add ih.1, fun h0 => ?_⟩
      rw [integral_add l1 ih.1]
      simp only [Multiset.map_cons, Multiset.prod_cons, Polynomial.eval_mul, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C] at h0 ⊢
      rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 (left_ne_zero_of_mul h0))
        (norm_ne_zero_iff.2 (right_ne_zero_of_mul h0))]
      exact add_le_add (l2 (left_ne_zero_of_mul h0)) (ih.2 (right_ne_zero_of_mul h0))
  obtain ⟨h1, h2⟩ := hprod p.roots
  have hl : p.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.2 hp
  set r := (p.roots.map (Polynomial.X - Polynomial.C ·)).prod with hr
  have he : ∀ w, p.eval w = p.leadingCoeff * r.eval w := fun w => by
    conv_lhs => rw [hs]
    simp [hr]
  have hr0 : r ≠ 0 := (Polynomial.monic_multiset_prod_of_monic p.roots _
    fun ρ _ => Polynomial.monic_X_sub_C ρ).ne_zero
  have hae : (fun x => Real.log ‖p.eval (bd u y x)‖) =ᵐ[P]
      fun x => Real.log ‖p.leadingCoeff‖ + Real.log ‖r.eval (bd u y x)‖ := by
    filter_upwards [ae_eval_ne_zero u hy hr0] with x hx
    rw [he, norm_mul, Real.log_mul (norm_ne_zero_iff.2 hl) (norm_ne_zero_iff.2 hx)]
  rw [integrable_congr hae, integral_congr_ae hae]
  refine ⟨(integrable_const _).add h1, fun h0 => ?_⟩
  rw [integral_add (integrable_const _) h1]
  rw [he] at h0 ⊢
  rw [norm_mul, Real.log_mul (norm_ne_zero_iff.2 hl)
    (norm_ne_zero_iff.2 (right_ne_zero_of_mul h0))]
  simpa using h2 (right_ne_zero_of_mul h0)

end HadamardGapDeficiency
