import Conjectures.PisotRajchmanNormality.Example
import Mathlib.NumberTheory.Real.GoldenRatio
import Mathlib.Tactic.TFAE

/-!
# Rajchman self-similar measures and normality in Pisot bases

A formalization of the results in `results/pisot-rajchman-normality`. For `b > 1` the greedy map
is `greedy b x = b x - ⌊b x⌋`, and `parry b` is its Rényi–Parry probability. A number `x` is
normal in base `b` (`IsNormal b x`) if the points `(greedy b)^[n] x`, `n ≥ 1`, equidistribute for
`parry b`.

* `joint_normality_tfae`: for an atomless self-similar probability and distinct Pisot bases, the
  condition on each base (Rajchman, or an irrational `log_b |r j|`) is equivalent to almost sure
  joint equidistribution of the greedy orbits after all `C¹` changes of variables, and also after
  all invertible affine maps.
* `pointwise_normal`: the answer to Algom's Problem 4.3.
* `isPisot_iff_universal`: Pisot numbers are exactly the bases in which all atomless Rajchman
  self-similar probabilities are pointwise normal.
* `exists_counterexample`: the counterexamples of dimension arbitrarily close to one.
* `product_criterion`, `powers_average`, `exists_bad_scale`: the three supporting theorems.

No theorem from the literature is assumed. Pisot's square-summability theorem
(`isPisot_of_summable`) and the case of equal ratios of Brémont's theorem
(`isRajchman_of_not_isPisot`) are proved here.
-/

open MeasureTheory Filter Topology

namespace PisotRajchmanNormality

variable {m : ℕ}

/-- **Theorem 1.** A criterion for joint normality under changes of variables. -/
theorem joint_normality_tfae {μ : Measure ℝ} {p r t : Fin m → ℝ} (h : IsSelfSimilar μ p r t)
    [NullSingletonClass μ] {ι : Type*} [Fintype ι] {b : ι → ℝ} (hb : ∀ i, IsPisot (b i))
    (hinj : Function.Injective b) :
    List.TFAE [
      ∀ i, IsRajchman μ ∨ ∃ j, Irrational (Real.logb (b i) |r j|),
      ∀ f : ι → ℝ → ℝ, (∀ i, IsChange μ (f i)) →
        ∀ᵐ x ∂μ, Equidistributes (greedySeq b fun i => f i x) (parryPi b),
      ∀ a c : ι → ℝ, (∀ i, a i ≠ 0) →
        ∀ᵐ x ∂μ, Equidistributes (greedySeq b fun i => a i * x + c i) (parryPi b)] := by
  classical
  tfae_have 1 → 2 := fun hgood f hf => joint_normality h hb hinj hgood hf
  tfae_have 2 → 3 := fun h2 a c ha =>
    h2 (fun i x => a i * x + c i) fun i => isChange_affine μ (ha i) (c i)
  tfae_have 3 → 1 := by
    intro h3 i₀
    by_contra hbad
    obtain ⟨a, ha, -, hy⟩ := exists_bad_scale h (hb i₀) hbad
    obtain ⟨y, hy⟩ := nonempty_of_measure_ne_zero hy.ne'
    have h4 := h3 (fun i => if i = i₀ then a else 1) (fun i => if i = i₀ then -(a * y) else 0)
      fun i => by split_ifs; exacts [ha.ne', one_ne_zero]
    refine (ne_of_gt hy) (measure_mono_null (fun x hx => ?_) (ae_iff.1 h4))
    intro h5
    have h6 := Equidistributes.marginal (fun i => (hb i).2.1) h5 i₀
    simp only [ite_true] at h6
    refine hx ?_
    rwa [show a * (x - y) = a * x + -(a * y) by ring]
  tfae_finish

/-- **Theorem 2.** The Pisot numbers are the universal bases. -/
theorem isPisot_iff_universal {b : ℝ} (hb : 1 < b) :
    IsPisot b ↔ ∀ (m : ℕ) (μ : Measure ℝ) (p r t : Fin m → ℝ), IsSelfSimilar μ p r t →
      NullSingletonClass μ → IsRajchman μ → ∀ᵐ x ∂μ, IsNormal b x := by
  refine ⟨fun hP m μ p r t h _ hR => pointwise_normal h hP (Or.inl hR), fun h => ?_⟩
  by_contra hnp
  obtain ⟨M, μ, p, t, ρ, -, hS, hA, hR, -, -, -, -, hno⟩ :=
    exists_counterexample hb hnp (d := 1 / 2) (by norm_num) (by norm_num)
  have h1 := h M μ p _ t hS hA hR
  have h2 := hS.prob
  have h3 : ∀ᵐ x ∂μ, x ∈ μ.support := Measure.support_mem_ae
  obtain ⟨x, hx, hx'⟩ := (h1.and h3).exists
  exact hno x hx' hx

/-! ### The examples in the introduction -/

/-- A quadratic criterion for Pisot numbers. -/
lemma isPisot_of_quadratic {x y : ℝ} (a c : ℤ) (hx : 1 < x) (hy : |y| < 1) (h1 : x + y = a)
    (h2 : x * y = c) : IsPisot x := by
  have hroot : ∀ z : ℂ, Polynomial.aeval z (minpoly ℚ x) = 0 → (z - x) * (z - y) = 0 := by
    intro z hz
    have h3 : minpoly ℚ x ∣ Polynomial.X ^ 2 - Polynomial.C (a : ℚ) * Polynomial.X
        + Polynomial.C (c : ℚ) := by
      refine minpoly.dvd ℚ x ?_
      simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
        eq_ratCast, Rat.cast_intCast, ← h1, ← h2]
      ring
    obtain ⟨q, hq⟩ := h3
    have h4 := congrArg (Polynomial.aeval z) hq
    rw [map_mul, hz, zero_mul] at h4
    simp only [map_add, map_sub, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
      eq_ratCast, Rat.cast_intCast] at h4
    have h5 : (x : ℂ) + y = a := by exact_mod_cast h1
    have h6 : (x : ℂ) * y = c := by exact_mod_cast h2
    linear_combination h4 - z * h5 + h6
  refine ⟨⟨Polynomial.X ^ 2 - Polynomial.C a * Polynomial.X + Polynomial.C c, ?_, ?_⟩, hx,
    fun z hz hzx => ?_⟩
  · monicity!
  · simp only [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul,
      Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_C]
    rw [algebraMap_int_eq, eq_intCast, eq_intCast, ← h1, ← h2]
    ring
  · have h3 := (mul_eq_zero.1 (hroot z hz)).resolve_left (sub_ne_zero.2 hzx)
    rw [sub_eq_zero.1 h3, Complex.norm_real]
    exact hy

/-- Almost every point has jointly generic orbits for the golden ratio and its square. -/
theorem golden_joint_normality {μ : Measure ℝ} {p r t : Fin m → ℝ} (h : IsSelfSimilar μ p r t)
    [NullSingletonClass μ] (hR : IsRajchman μ) :
    ∀ᵐ x ∂μ, Equidistributes
      (greedySeq ![Real.goldenRatio, Real.goldenRatio ^ 2] fun _ => x)
      (parryPi ![Real.goldenRatio, Real.goldenRatio ^ 2]) := by
  have g1 := Real.one_lt_goldenRatio
  have g2 := Real.goldenRatio_add_goldenConj
  have g3 := Real.goldenRatio_mul_goldenConj
  have g4 := Real.neg_one_lt_goldenConj
  have g5 := Real.goldenConj_neg
  have hψ : |Real.goldenConj| < 1 := abs_lt.2 ⟨g4, by linarith⟩
  have P1 : IsPisot Real.goldenRatio :=
    isPisot_of_quadratic 1 (-1) g1 hψ (by push_cast; linarith) (by push_cast; linarith)
  have P2 : IsPisot (Real.goldenRatio ^ 2) := by
    refine isPisot_of_quadratic (y := Real.goldenConj ^ 2) 3 1 (one_lt_pow₀ g1 two_ne_zero) ?_ ?_ ?_
    · rw [abs_pow]; exact pow_lt_one₀ (abs_nonneg _) hψ two_ne_zero
    · push_cast
      linear_combination (Real.goldenRatio + Real.goldenConj + 1) * g2 - 2 * g3
    · push_cast
      linear_combination (Real.goldenRatio * Real.goldenConj - 1) * g3
  have h1 := joint_normality h (b := ![Real.goldenRatio, Real.goldenRatio ^ 2])
    (fun i => by fin_cases i <;> assumption) (fun i j hij => ?_) (fun _ => Or.inl hR)
    (f := fun _ x => 1 * x + 0) fun _ => isChange_affine μ one_ne_zero 0
  · simpa only [one_mul, add_zero] using h1
  · have h2 : Real.goldenRatio < Real.goldenRatio ^ 2 := by nlinarith
    fin_cases i <;> fin_cases j <;> simp_all

/-- The square root of two is not a Pisot number, so `exists_counterexample` applies to it. -/
theorem not_isPisot_sqrt_two : ¬ IsPisot √2 := by
  intro h
  have hs : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hint : IsIntegral ℚ √2 := h.1.tower_top
  have h1 : minpoly ℚ √2 ∣ Polynomial.X ^ 2 - Polynomial.C (2 : ℚ) :=
    minpoly.dvd ℚ _ (by simp)
  have hm : (Polynomial.X ^ 2 - Polynomial.C (2 : ℚ)).Monic :=
    Polynomial.monic_X_pow_sub_C _ two_ne_zero
  have h2 : 2 ≤ (minpoly ℚ √2).natDegree := by
    rw [minpoly.two_le_natDegree_iff hint]
    rintro ⟨q, hq⟩
    exact irrational_sqrt_two ⟨q, by simpa using hq⟩
  have h3 : Polynomial.X ^ 2 - Polynomial.C (2 : ℚ) = minpoly ℚ √2 :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hint) hm h1
      (by rw [Polynomial.natDegree_X_pow_sub_C]; exact h2)
  have hs' : ((√2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast hs
  have h4 := h.2.2 (-(√2 : ℝ) : ℂ) (by rw [← h3]; simp [hs']) fun h5 => by
    have h6 : -√2 = √2 := by exact_mod_cast h5
    have : 0 < √2 := by positivity
    linarith
  rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2)] at h4
  linarith [h.2.1]

/-- Every integer greater than one is a Pisot number. -/
theorem isPisot_natCast {n : ℕ} (hn : 2 ≤ n) : IsPisot (n : ℝ) :=
  isPisot_of_quadratic (y := 0) n 0 (by exact_mod_cast hn) (by simp) (by simp) (by simp)

/-- For a natural number as base the Rényi–Parry probability is Lebesgue measure on `[0,1]`. -/
theorem parry_natCast (n : ℕ) :
    parry (n : ℝ) = volume.restrict (Set.Icc (0 : ℝ) 1) := by
  have h1 : greedy (n : ℝ) 1 = 0 := by simp [greedy_eq_fract]
  have h0 : greedy (n : ℝ) 0 = 0 := by simp [greedy_eq_fract]
  have h2 : ∀ j : ℕ, (greedy (n : ℝ))^[j + 1] 1 = 0 := by
    intro j
    induction j with
    | zero => simpa using h1
    | succ j ih => rw [Function.iterate_succ_apply', ih, h0]
  have h3 : ∀ x, parryDensity (n : ℝ) x = (Set.Ico (0 : ℝ) 1).indicator 1 x := by
    intro x
    unfold parryDensity
    rw [tsum_eq_single 0]
    · simp
    · intro j hj
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
      simp [h2 k]
  have h4 : parryDensity (n : ℝ) =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] fun _ => 1 := by
    rw [← restrict_Ico_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ico] with x hx
    rw [h3, Set.indicator_of_mem hx]; rfl
  have h5 : ∫ y in Set.Icc (0 : ℝ) 1, parryDensity (n : ℝ) y = 1 := by
    rw [integral_congr_ae h4]; simp
  unfold parry
  rw [h5]
  have h6 : (fun x => ENNReal.ofReal (parryDensity (n : ℝ) x / 1))
      =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] 1 := by
    filter_upwards [h4] with x hx
    simp [hx]
  rw [withDensity_congr_ae h6, withDensity_one]

/-- In base `√2` there are atomless Rajchman self-similar probabilities of dimension arbitrarily
close to one without a normal point in their supports. -/
theorem sqrt_two_counterexample {d : ℝ} (hd : 0 < d) (hd1 : d < 1) :
    ∃ (M : ℕ) (μ : Measure ℝ) (p r t : Fin M → ℝ), IsSelfSimilar μ p r t ∧
      NullSingletonClass μ ∧ IsRajchman μ ∧ ENNReal.ofReal d < lawDim μ ∧
      ∀ x ∈ μ.support, ¬ IsNormal √2 x := by
  have h2 : (1 : ℝ) < √2 := Real.lt_sqrt_of_sq_lt (by norm_num)
  obtain ⟨M, μ, p, t, ρ, -, hS, hA, hR, -, hdim, -, -, hno⟩ :=
    exists_counterexample h2 not_isPisot_sqrt_two hd hd1
  exact ⟨M, μ, p, _, t, hS, hA, hR, hdim, hno⟩

/-- Formula (1) of the affine converse in one statement: if all ratios are powers of `1/B` and `μ`
is not Rajchman, the quadratic averages of its Fourier transform along the powers of `B`, from some
scale, have a positive lower limit. -/
theorem IsSelfSimilar.exists_liminf {m : ℕ} {μ : Measure ℝ} {p r t : Fin m → ℝ}
    (h : IsSelfSimilar μ p r t) {B : ℝ} (hB : 1 < B) {l : Fin m → ℕ} (hl : ∀ j, 0 < l j)
    (hr : ∀ j, |r j| = (B ^ l j)⁻¹) (hnR : ¬ IsRajchman μ) :
    ∃ (L : ℕ) (ε s : ℝ), 0 < L ∧ 0 < ε ∧ 0 < s ∧
      ε ^ 2 / L ≤ liminf (avg fun j => ‖ft μ (s * B ^ j)‖ ^ 2) atTop := by
  have := h.prob
  obtain ⟨L, ε, s, hL, hε, hs, hb⟩ := h.exists_blocks hB hl hr hnR
  exact ⟨L, ε, s, hL, hε, hs, liminf_ft_sq hL hε hb⟩

end PisotRajchmanNormality
