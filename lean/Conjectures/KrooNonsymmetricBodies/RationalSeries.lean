import Conjectures.KrooNonsymmetricBodies.Basic
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Series of rational functions that converge geometrically

The derivative estimates of Section 4 of the written proof. Consider a series `∑ W n / B n` of
rational functions on a ball, where the degrees grow at most linearly, `|W n| ≤ C ρ ^ n |B n|` with
`ρ < 1`, and `B n` changes by a bounded factor at distance `1 / (n + 1)`. By Markov's inequality the
partial derivatives of the terms have the same form on every smaller ball. So the sum has continuous
partial derivatives of every order.
-/

open Filter Topology Set MvPolynomial

namespace KrooNonsymmetricBodies

variable {d : ℕ}

/-! ## Derivatives of polynomials in several variables -/

lemma hasFDerivAt_eval (P : MvPolynomial (Fin d) ℝ) (x : Fin d → ℝ) :
    HasFDerivAt (fun x ↦ eval x P)
      (∑ i, eval x (pderiv i P) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i)
      x := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using hasFDerivAt_const a x
  | add p q hp hq => simpa [add_smul, Finset.sum_add_distrib] using hp.fun_add hq
  | mul_X p j hp =>
    have h1 : HasFDerivAt (fun x : Fin d → ℝ ↦ x j)
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j) x := hasFDerivAt_apply j x
    simp only [map_mul, eval_X]
    refine (hp.mul h1).congr_fderiv ?_
    ext k
    have h2 : ∀ i, eval x (if j = i then p else 0) = if j = i then eval x p else 0 := by
      intro i; split_ifs <;> simp
    simp [pderiv_X, Pi.single_apply, h2, add_mul, Finset.sum_add_distrib, Finset.mul_sum,
      mul_assoc]

lemma contDiff_eval (P : MvPolynomial (Fin d) ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n fun x ↦ eval x P := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p j hp => simpa using hp.mul (contDiff_apply ℝ (fun _ : Fin d ↦ ℝ) j)

lemma totalDegree_pderiv_le (i : Fin d) (P : MvPolynomial (Fin d) ℝ) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  conv_lhs => rw [P.as_sum, map_sum]
  refine totalDegree_finsetSum_le fun s hs ↦ ?_
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree hs))
  exact Finsupp.degree_mono tsub_le_self

/-- Markov's inequality for a partial derivative: if `|P| ≤ M` on the segment from `x - s e_i` to
`x`, then the derivative at `x` is at most `2 m ^ 2 M / s`, where `m` bounds the degree. -/
lemma abs_eval_pderiv_le {P : MvPolynomial (Fin d) ℝ} {m : ℕ} (hP : P.totalDegree ≤ m)
    (i : Fin d) {x : Fin d → ℝ} {M s : ℝ} (hM : 0 < M) (hs : 0 < s)
    (hb : ∀ t, -s ≤ t → t ≤ 0 → |eval (x + t • Pi.single i 1) P| ≤ M) :
    |eval x (pderiv i P)| ≤ 2 * m ^ 2 * M / s := by
  obtain ⟨Q, hQ, hQe⟩ := exists_line_restriction hP x (Pi.single i 1)
  have h1 := abs_derivative_eval_zero_le hQ hM hs fun t h1 h2 ↦ by rw [hQe]; exact hb t h1 h2
  have h2 : HasDerivAt (fun t : ℝ ↦ x + t • (Pi.single i 1 : Fin d → ℝ)) (Pi.single i 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Pi.single i 1 : Fin d → ℝ)).const_add x
  have h3 : HasFDerivAt (fun x ↦ eval x P) _ (x + (0 : ℝ) • (Pi.single i 1 : Fin d → ℝ)) :=
    hasFDerivAt_eval P _
  have h4 := h3.comp_hasDerivAt (0 : ℝ) h2
  have h5 : (fun x ↦ eval x P) ∘ (fun t : ℝ ↦ x + t • (Pi.single i 1 : Fin d → ℝ)) =
      fun t ↦ Q.eval t := by
    funext t; simp [hQe]
  rw [h5] at h4
  have h6 := h4.unique (Q.hasDerivAt 0)
  rw [← h6] at h1
  simpa [Pi.single_apply] using h1

/-! ## The class of series -/

/-- The conditions on numerators `W n` and denominators `B n` on the ball of radius `r` around
`v`. -/
def IsFast (v : Fin d → ℝ) (r : ℝ) (W B : ℕ → MvPolynomial (Fin d) ℝ) : Prop :=
  (∀ n, ∀ x ∈ Metric.ball v r, eval x (B n) ≠ 0) ∧ ∃ (A : ℕ) (C ρ : ℝ), 0 < C ∧ 0 < ρ ∧ ρ < 1 ∧
    (∀ n, (W n).totalDegree ≤ A * (n + 1)) ∧ (∀ n, (B n).totalDegree ≤ A * (n + 1)) ∧
    (∀ n, ∀ x ∈ Metric.ball v r, |eval x (W n)| ≤ C * ρ ^ n * |eval x (B n)|) ∧
    ∀ n : ℕ, ∀ x ∈ Metric.ball v r, ∀ y ∈ Metric.ball v r, dist y x ≤ 1 / (n + 1) →
      |eval y (B n)| ≤ C * |eval x (B n)|

lemma IsFast.exists_summable {v : Fin d → ℝ} {r : ℝ} {W B : ℕ → MvPolynomial (Fin d) ℝ}
    (h : IsFast v r W B) : ∃ u : ℕ → ℝ, Summable u ∧
      ∀ n, ∀ x ∈ Metric.ball v r, |eval x (W n) / eval x (B n)| ≤ u n := by
  obtain ⟨hB, A, C, ρ, hC, hρ0, hρ1, -, -, hW, -⟩ := h
  refine ⟨fun n ↦ C * ρ ^ n, (summable_geometric_of_lt_one hρ0.le hρ1).mul_left C,
    fun n x hx ↦ ?_⟩
  rw [abs_div, div_le_iff₀ (abs_pos.2 (hB n x hx))]
  exact hW n x hx

lemma exists_cubic_mul_pow_le {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) : ∃ C ρ' : ℝ, 0 < C ∧ 0 < ρ' ∧
    ρ' < 1 ∧ ∀ n : ℕ, ((n : ℝ) + 1) ^ 3 * ρ ^ n ≤ C * ρ' ^ n := by
  set ρ' : ℝ := (1 + ρ) / 2 with hρ'
  have h2 : ρ < ρ' := by rw [hρ']; linarith
  have h3 : 0 < ρ' := h0.trans h2
  set q : ℝ := ρ / ρ' with hq
  have hq0 : 0 < q := div_pos h0 h3
  have hq1 : q < 1 := (div_lt_one h3).2 h2
  have h4 := (tendsto_pow_const_mul_const_pow_of_abs_lt_one 3
    (by rwa [abs_of_pos hq0] : |q| < 1)).comp (tendsto_add_atTop_nat 1)
  obtain ⟨M, hM⟩ := h4.bddAbove_range
  have hM' : ∀ n : ℕ, ((n : ℝ) + 1) ^ 3 * q ^ (n + 1) ≤ M := fun n ↦ by
    simpa using hM (mem_range_self n)
  have hM0 : 0 < M := lt_of_lt_of_le (by positivity) (hM' 0)
  refine ⟨M / q, ρ', by positivity, h3, by rw [hρ']; linarith, fun n ↦ ?_⟩
  have h5 : ρ = q * ρ' := by rw [hq]; field_simp
  rw [div_mul_eq_mul_div, le_div_iff₀ hq0]
  calc ((n : ℝ) + 1) ^ 3 * ρ ^ n * q = ((n : ℝ) + 1) ^ 3 * q ^ (n + 1) * ρ' ^ n := by
        rw [h5, mul_pow]; ring
    _ ≤ M * ρ' ^ n := by gcongr; exact hM' n

/-- The partial derivatives of the terms are of the same form on a smaller ball. -/
lemma IsFast.partialDeriv {v : Fin d → ℝ} {r r' : ℝ} {W B : ℕ → MvPolynomial (Fin d) ℝ}
    (h : IsFast v r W B) (hr : r' < r) (i : Fin d) :
    IsFast v r' (fun n ↦ pderiv i (W n) * B n - W n * pderiv i (B n)) fun n ↦ B n ^ 2 := by
  obtain ⟨hB, A, C, ρ, hC, hρ0, hρ1, hdW, hdB, hW, hosc⟩ := h
  have hsub : Metric.ball v r' ⊆ Metric.ball v r := Metric.ball_subset_ball hr.le
  obtain ⟨C₁, ρ₁, hC₁, hρ₁0, hρ₁1, hcub⟩ := exists_cubic_mul_pow_le hρ0 hρ1
  set δ : ℝ := min 1 (r - r') with hδ
  have hδ0 : 0 < δ := lt_min one_pos (sub_pos.2 hr)
  set E : ℝ := 2 * (A : ℝ) ^ 2 / δ with hE
  have hE0 : 0 ≤ E := by positivity
  -- the derivative of a polynomial that is controlled by `B n`
  have key : ∀ n : ℕ, ∀ P : MvPolynomial (Fin d) ℝ, P.totalDegree ≤ A * (n + 1) → ∀ c : ℝ, 0 < c →
      (∀ y ∈ Metric.ball v r, |eval y P| ≤ c * |eval y (B n)|) → ∀ x ∈ Metric.ball v r',
      |eval x (pderiv i P)| ≤ E * ((n : ℝ) + 1) ^ 3 * (c * C) * |eval x (B n)| := by
    intro n P hP c hc hPb x hx
    have hn : (0 : ℝ) < n + 1 := by positivity
    have hBx := abs_pos.2 (hB n x (hsub hx))
    have h1 := abs_eval_pderiv_le hP i (x := x) (M := c * (C * |eval x (B n)|))
      (s := δ / (n + 1)) (by positivity) (by positivity) (fun t ht0 ht ↦ by
        have hd : dist (x + t • (Pi.single i 1 : Fin d → ℝ)) x ≤ δ / (n + 1) := by
          rw [dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonpos ht,
            Pi.norm_single, norm_one, mul_one]
          linarith
        have hd1 : δ / (n + 1) ≤ r - r' := by
          rw [div_le_iff₀ hn]
          have h2 : δ ≤ r - r' := min_le_right _ _
          nlinarith [mul_nonneg (sub_nonneg.2 hr.le) (n.cast_nonneg (α := ℝ))]
        have hd2 : δ / (n + 1) ≤ 1 / (n + 1) := by gcongr; exact min_le_left _ _
        have hy : x + t • (Pi.single i 1 : Fin d → ℝ) ∈ Metric.ball v r := by
          rw [Metric.mem_ball] at hx ⊢
          linarith [dist_triangle (x + t • (Pi.single i 1 : Fin d → ℝ)) x v]
        exact (hPb _ hy).trans (mul_le_mul_of_nonneg_left
          (hosc n x (hsub hx) _ hy (hd.trans hd2)) hc.le))
    refine h1.trans (le_of_eq ?_)
    rw [hE]
    push_cast
    field_simp
  refine ⟨fun n x hx ↦ ?_, 2 * A, max (2 * E * C ^ 2 * C₁ + 1) (C ^ 2), ρ₁,
    lt_max_of_lt_right (by positivity), hρ₁0, hρ₁1, fun n ↦ ?_, fun n ↦ ?_, fun n x hx ↦ ?_,
    fun n x hx y hy hxy ↦ ?_⟩
  · rw [map_pow]; exact pow_ne_zero 2 (hB n x (hsub hx))
  · refine (totalDegree_sub _ _).trans (max_le ?_ ?_)
    · refine (totalDegree_mul _ _).trans ?_
      have := (totalDegree_pderiv_le i (W n)).trans (hdW n)
      have := hdB n
      linarith
    · refine (totalDegree_mul _ _).trans ?_
      have := (totalDegree_pderiv_le i (B n)).trans (hdB n)
      have := hdW n
      linarith
  · refine (totalDegree_pow _ _).trans ?_
    have := hdB n
    linarith
  · have h1 := key n (W n) (hdW n) (C * ρ ^ n) (by positivity) (hW n) x hx
    have h2 := key n (B n) (hdB n) 1 one_pos (fun y _ ↦ by rw [one_mul]) x hx
    have h3 := hW n x (hsub hx)
    set b := |eval x (B n)| with hb
    have hb0 : 0 ≤ b := abs_nonneg _
    have h4 : |eval x (pderiv i (W n) * B n - W n * pderiv i (B n))| ≤
        2 * E * C ^ 2 * (((n : ℝ) + 1) ^ 3 * ρ ^ n) * b ^ 2 := by
      rw [map_sub, map_mul, map_mul]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, ← hb]
      calc _ ≤ E * ((n : ℝ) + 1) ^ 3 * (C * ρ ^ n * C) * b * b +
            C * ρ ^ n * b * (E * ((n : ℝ) + 1) ^ 3 * (1 * C) * b) := by gcongr
        _ = _ := by ring
    refine h4.trans ?_
    rw [map_pow, abs_pow, ← hb]
    calc _ ≤ 2 * E * C ^ 2 * (C₁ * ρ₁ ^ n) * b ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hcub n) (by positivity))
          (by positivity)
      _ = 2 * E * C ^ 2 * C₁ * ρ₁ ^ n * b ^ 2 := by ring
      _ ≤ _ := by
        gcongr
        exact (le_add_of_nonneg_right zero_le_one).trans (le_max_left _ _)
  · have h1 := hosc n x (hsub hx) y (hsub hy) hxy
    rw [map_pow, map_pow, abs_pow, abs_pow]
    calc _ ≤ (C * |eval x (B n)|) ^ 2 := by gcongr
      _ = C ^ 2 * |eval x (B n)| ^ 2 := by ring
      _ ≤ _ := by gcongr; exact le_max_right _ _

/-- The sum of such a series is `k` times continuously differentiable on every smaller ball. -/
theorem IsFast.contDiffOn_tsum {v : Fin d → ℝ} (k : ℕ) : ∀ {r r' : ℝ}
    {W B : ℕ → MvPolynomial (Fin d) ℝ}, IsFast v r W B → r' < r →
    ContDiffOn ℝ k (fun x ↦ ∑' n, eval x (W n) / eval x (B n)) (Metric.ball v r') := by
  induction k with
  | zero =>
    intro r r' W B h hr
    obtain ⟨u, hu, hub⟩ := h.exists_summable
    have hsub : Metric.ball v r' ⊆ Metric.ball v r := Metric.ball_subset_ball hr.le
    rw [Nat.cast_zero, contDiffOn_zero]
    refine continuousOn_tsum (fun n ↦ ?_) hu fun n x hx ↦ hub n x (hsub hx)
    exact (continuous_eval _).continuousOn.div (continuous_eval _).continuousOn
      fun x hx ↦ h.1 n x (hsub hx)
  | succ k ih =>
    intro r r' W B h hr
    have hsub : Metric.ball v r' ⊆ Metric.ball v r := Metric.ball_subset_ball hr.le
    set p : Fin d → (Fin d → ℝ) →L[ℝ] ℝ :=
      fun i ↦ ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) i with hp
    set D : Fin d → ℕ → (Fin d → ℝ) → ℝ := fun i n x ↦
      eval x (pderiv i (W n) * B n - W n * pderiv i (B n)) /
        eval x (B n ^ 2) with hD
    have hDs : ∀ i, ∃ u : ℕ → ℝ, Summable u ∧ ∀ n, ∀ x ∈ Metric.ball v r', |D i n x| ≤ u n :=
      fun i ↦ (h.partialDeriv hr i).exists_summable
    choose u hu hub using hDs
    have hderiv : ∀ n, ∀ x ∈ Metric.ball v r',
        HasFDerivAt (fun x ↦ eval x (W n) / eval x (B n)) (∑ i, D i n x • p i) x := by
      intro n x hx
      have hne := h.1 n x (hsub hx)
      have h1 := (hasFDerivAt_eval (W n) x).fun_mul
        ((hasDerivAt_inv hne).comp_hasFDerivAt x (hasFDerivAt_eval (B n) x))
      simp only [Function.comp_apply, ← div_eq_mul_inv] at h1
      refine h1.congr_fderiv ?_
      ext j
      simp only [hD, hp, map_sub, map_mul, map_pow]
      simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      field_simp
      ring
    have hsumD : ∀ i, ∀ x ∈ Metric.ball v r', Summable fun n ↦ D i n x := fun i x hx ↦
      (hu i).of_norm_bounded fun n ↦ hub i n x hx
    have hsum : ∀ x ∈ Metric.ball v r',
        HasFDerivAt (fun x ↦ ∑' n, eval x (W n) / eval x (B n))
          (∑ i, (∑' n, D i n x) • p i) x := by
      intro x hx
      obtain ⟨u₀, hu₀, hub₀⟩ := h.exists_summable
      have h1 := hasFDerivAt_tsum_of_isPreconnected (u := fun n ↦ ∑ i, u i n * ‖p i‖)
        (summable_sum fun i _ ↦ (hu i).mul_right _) Metric.isOpen_ball
        (convex_ball v r').isPreconnected hderiv (fun n y hy ↦ by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [norm_smul]
          gcongr
          exact hub i n y hy) hx
        (hu₀.of_norm_bounded fun n ↦ hub₀ n x (hsub hx)) hx
      refine h1.congr_fderiv ?_
      rw [Summable.tsum_finsetSum fun i _ ↦ (hsumD i x hx).smul_const _]
      exact Finset.sum_congr rfl fun i _ ↦ ((hsumD i x hx).tsum_smul_const _)
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen Metric.isOpen_ball]
    refine ⟨fun x hx ↦ (hsum x hx).differentiableAt.differentiableWithinAt, by simp, ?_⟩
    refine ContDiffOn.congr (f := fun x ↦ ∑ i, (∑' n, D i n x) • p i) ?_
      fun x hx ↦ (hsum x hx).fderiv
    refine ContDiffOn.sum fun i _ ↦ ContDiffOn.fun_smul ?_ contDiffOn_const
    exact ih (h.partialDeriv (r' := (r + r') / 2) (by linarith) i) (by linarith)

end KrooNonsymmetricBodies
