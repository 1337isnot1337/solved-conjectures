import Conjectures.HadamardGapDeficiency.Bound

/-!
# The bound for absolutely convergent sums

Theorem 1 of the written proof for infinite sums follows from the finite case by Fatou's lemma.
The integrand is first taken with the value `∞` at the zeros, so that the bound also shows that
the zeros form a null set.
-/

open MeasureTheory Real Complex Filter Topology Finset
open scoped ENNReal

namespace HadamardGapDeficiency

/-- `log⁺ (s / |w|)` with the value `∞` at `w = 0`. -/
noncomputable def logInv (s : ℝ) (w : ℂ) : ℝ≥0∞ :=
  if w = 0 then ⊤ else ENNReal.ofReal (log⁺ (s * ‖w‖⁻¹))

/-- The coefficients of a partial sum. -/
noncomputable def trunc (c : ℕ → ℂ) (N k : ℕ) : ℂ := if k < N then c k else 0

variable {q : ℝ} {n : ℕ → ℕ} {c : ℕ → ℂ}

lemma Fv_trunc (A : ℂ) (c : ℕ → ℂ) (n : ℕ → ℕ) (N : ℕ) (θ : ℝ) :
    Fv A (trunc c N) n N 0 θ = A + ∑ k ∈ range N, c k * cexp (n k * θ * I) := by
  simp only [Fv, poly, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_finsetSum,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  rw [trunc, ite_eq_left (mem_range.1 hk), pt, neg_zero, Real.exp_zero, Complex.ofReal_one, one_mul,
    ← Complex.exp_nat_mul]
  congr 2; ring

lemma T_trunc (c : ℕ → ℂ) (N : ℕ) : T (trunc c N) N 0 = ∑ k ∈ range N, ‖c k‖ ^ 2 := by
  rw [T, ← range_eq_Ico]
  exact sum_congr rfl fun k hk => by rw [trunc, ite_eq_left (mem_range.1 hk)]

lemma poly_trunc_ne_zero (H : Gap q n) {k₀ : ℕ} (hk : c k₀ ≠ 0) (A : ℂ) {N : ℕ} (hN : k₀ < N) :
    poly A (trunc c N) n N ≠ 0 := by
  intro h
  have h1 := congrArg (fun p => p.coeff (n k₀)) h
  have h0 : n k₀ ≠ 0 := by
    have := H.cpos k₀
    intro h; rw [h] at this; simp at this
  simp only [poly, Polynomial.coeff_add, Polynomial.coeff_C, h0, ite_false, zero_add,
    Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow,
    Polynomial.coeff_zero] at h1
  rw [sum_eq_single k₀] at h1
  · simp [trunc, hN, hk] at h1
  · intro j _ hj
    have : n k₀ ≠ n j := fun h => hj (H.strictMono.injective h).symm
    simp [this]
  · intro h; exact absurd (mem_range.2 hN) h

lemma summable_sq (hc : Summable fun k => ‖c k‖) : Summable fun k => ‖c k‖ ^ 2 := by
  refine Summable.of_norm_bounded_eventually_nat (g := fun k => ‖c k‖) hc ?_
  filter_upwards [hc.tendsto_atTop_zero.eventually_le_const zero_lt_one] with k hk
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  nlinarith [norm_nonneg (c k)]

lemma summable_exp (hc : Summable fun k => ‖c k‖) (n : ℕ → ℕ) (θ : ℝ) :
    Summable fun k => c k * cexp (n k * θ * I) := by
  refine Summable.of_norm (hc.congr fun k => ?_)
  rw [norm_mul, show (n k * θ * I : ℂ) = ((n k * θ : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

lemma continuous_tsum_exp (hc : Summable fun k => ‖c k‖) (n : ℕ → ℕ) (A : ℂ) :
    Continuous fun θ : ℝ => A + ∑' k, c k * cexp (n k * θ * I) := by
  refine continuous_const.add (continuous_tsum (fun k => by fun_prop) hc fun k θ => ?_)
  rw [norm_mul, show (n k * θ * I : ℂ) = ((n k * θ : ℝ) : ℂ) * I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

lemma tendsto_logInv {s : ℝ} (hs : 0 < s) {s' : ℕ → ℝ} {w : ℂ} {w' : ℕ → ℂ}
    (h1 : Tendsto s' atTop (𝓝 s)) (h2 : Tendsto w' atTop (𝓝 w)) (h3 : ∀ᶠ N in atTop, w' N ≠ 0) :
    Tendsto (fun N => ENNReal.ofReal (log⁺ (s' N * ‖w' N‖⁻¹))) atTop (𝓝 (logInv s w)) := by
  unfold logInv
  split_ifs with h
  · subst h
    have h4 : Tendsto (fun N => ‖w' N‖⁻¹) atTop atTop := by
      apply tendsto_inv_nhdsGT_zero.comp
      refine tendsto_nhdsWithin_iff.2 ⟨by simpa using h2.norm, ?_⟩
      filter_upwards [h3] with N hN using norm_pos_iff.2 hN
    have h5 := Real.tendsto_log_atTop.comp (h1.pos_mul_atTop hs h4)
    refine ENNReal.tendsto_ofReal_nhds_top.2 (tendsto_atTop_mono (fun N => ?_) h5)
    exact le_max_right (0 : ℝ) (Real.log (s' N * ‖w' N‖⁻¹))
  · apply ENNReal.tendsto_ofReal
    apply (Real.continuous_posLog.tendsto _).comp
    exact h1.mul (h2.norm.inv₀ (norm_ne_zero_iff.2 h))

/-- Theorem 1 with values in `[0, ∞]`. -/
lemma limit_bound (hq : 1 < q) : ∃ B : ℝ, 0 ≤ B ∧ ∀ (n : ℕ → ℕ) (c : ℕ → ℂ) (A : ℂ), Gap q n →
    (Summable fun k => ‖c k‖) → c ≠ 0 →
    ∫⁻ θ in Set.Ioc 0 (2 * π), logInv √(∑' k, ‖c k‖ ^ 2) (A + ∑' k, c k * cexp (n k * θ * I))
      ≤ ENNReal.ofReal (2 * π * B) := by
  obtain ⟨B, hB, h⟩ := finite_bound hq
  refine ⟨B, hB, fun n c A H hc hc0 => ?_⟩
  obtain ⟨k₀, hk₀⟩ := Function.ne_iff.1 hc0
  have hs : 0 < √(∑' k, ‖c k‖ ^ 2) := Real.sqrt_pos.2
    ((summable_sq hc).tsum_pos (fun _ => by positivity) k₀ (by
      have := norm_pos_iff.2 hk₀; positivity))
  have hbd : ∀ θ : ℝ, bd 0 1 θ = pt θ 0 := fun θ => by simp [bd_eq_pt]
  have hae : ∀ᵐ θ : ℝ, ∀ N, k₀ < N → Fv A (trunc c N) n N 0 θ ≠ 0 := by
    rw [ae_all_iff]
    intro N
    by_cases hN : k₀ < N
    · have hp := poly_trunc_ne_zero H hk₀ A hN
      have hcount := countable_bd 0 one_pos
        ((poly A (trunc c N) n N).roots.toFinset.countable_toSet)
      filter_upwards [hcount.ae_notMem volume] with θ hθ _ h0
      apply hθ
      rw [hbd]
      simpa [hp, Fv] using h0
    · exact Eventually.of_forall fun θ h => absurd h hN
  calc _ ≤ ∫⁻ θ in Set.Ioc 0 (2 * π), liminf (fun N => ENNReal.ofReal
          (log⁺ (√(T (trunc c N) N 0) * ‖Fv A (trunc c N) n N 0 θ‖⁻¹))) atTop := by
        refine lintegral_mono_ae ((ae_restrict_of_ae hae).mono fun θ hθ => ?_)
        refine (Tendsto.liminf_eq (tendsto_logInv hs ?_ ?_ ?_)).ge
        · simp only [T_trunc]
          exact ((summable_sq hc).hasSum.tendsto_sum_nat).sqrt
        · simp only [Fv_trunc]
          exact ((summable_exp hc n θ).hasSum.tendsto_sum_nat).const_add A
        · filter_upwards [eventually_gt_atTop k₀] with N hN using hθ N hN
    _ ≤ liminf (fun N => ∫⁻ θ in Set.Ioc 0 (2 * π), ENNReal.ofReal
          (log⁺ (√(T (trunc c N) N 0) * ‖Fv A (trunc c N) n N 0 θ‖⁻¹))) atTop :=
        lintegral_liminf_le fun N => measurable_logF _ _ _ _ _
    _ ≤ _ := by
        refine liminf_le_of_le (by isBoundedDefault) fun b hb => ?_
        obtain ⟨N, hN⟩ := hb.exists
        refine hN.trans (h n (trunc c N) N A H fun k hk => ?_)
        rw [trunc, ite_eq_right (by omega)]

end HadamardGapDeficiency
