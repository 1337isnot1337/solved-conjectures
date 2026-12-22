import Conjectures.EdgePolytopeEhrhart.Coefficient
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Integral bounds for the linear coefficient functional
-/

namespace EdgePolytopeEhrhart

open Polynomial intervalIntegral

/-- The Beta integral `∫₀¹ uʲ(1-u)ᵏ du` with natural exponents. -/
noncomputable def beta (j k : ℕ) : ℝ := ∫ u in (0 : ℝ)..1, u ^ j * (1 - u) ^ k

theorem beta_zero (k : ℕ) : beta 0 k = 1 / (k + 1) := by
  unfold beta
  have := intervalIntegral.integral_comp_sub_left (a := 0) (b := 1) (fun x : ℝ => x ^ k) 1
  simp only [pow_zero, one_mul]
  rw [this]; simp

theorem beta_succ (j k : ℕ) : (k + 1) * beta (j + 1) k = (j + 1) * beta j (k + 1) := by
  have h : ∫ u in (0 : ℝ)..1, ((j + 1) * (u ^ j * (1 - u) ^ (k + 1)) -
      (k + 1) * (u ^ (j + 1) * (1 - u) ^ k)) = 0 := by
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun u : ℝ => u ^ (j + 1) * (1 - u) ^ (k + 1))
        ((j + 1) * (u ^ j * (1 - u) ^ (k + 1)) - (k + 1) * (u ^ (j + 1) * (1 - u) ^ k)) u := by
      intro u _
      have h1 := hasDerivAt_pow (j + 1) u
      have h2 := (((hasDerivAt_id u).const_sub 1).pow (k + 1))
      refine (h1.mul h2).congr_deriv ?_
      simp only [Pi.pow_apply, id, Nat.add_sub_cancel]
      push_cast; ring
    rw [integral_eq_sub_of_hasDerivAt hd (by apply Continuous.intervalIntegrable; fun_prop)]
    simp
  rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop)
    (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul] at h
  unfold beta
  linarith

theorem beta_eq (j k : ℕ) : beta j k = (j.factorial * k.factorial : ℕ) / (j + k + 1).factorial := by
  induction j generalizing k with
  | zero =>
    rw [beta_zero, zero_add, Nat.factorial_succ]
    have : (k.factorial : ℝ) ≠ 0 := by positivity
    push_cast; field_simp; simp
  | succ j ih =>
    have h := beta_succ j k
    rw [ih, show j + (k + 1) + 1 = j + 1 + k + 1 by ring] at h
    have hk : (k + 1 : ℝ) ≠ 0 := by positivity
    apply mul_left_cancel₀ hk
    rw [h, Nat.factorial_succ j, Nat.factorial_succ k]
    push_cast; ring

theorem beta_one (k : ℕ) : beta 1 k = 1 / ((k + 1) * (k + 2)) := by
  have h := beta_succ 0 k
  rw [beta_zero] at h
  have hk : (k + 1 : ℝ) ≠ 0 := by positivity
  have hk : (k + 2 : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ (show (k + 1 : ℝ) ≠ 0 by positivity)
  rw [h]; push_cast; field_simp; ring

theorem beta_two (k : ℕ) : beta 2 k = 2 / ((k + 1) * (k + 2) * (k + 3)) := by
  have h := beta_succ 1 k
  rw [beta_one] at h
  apply mul_left_cancel₀ (show (k + 1 : ℝ) ≠ 0 by positivity)
  rw [h]; push_cast; field_simp; ring

theorem wt_eq {d j : ℕ} (hj : j < d) : (wt d j : ℝ) = beta j (d - (j + 1)) := by
  rw [beta_eq, wt, show j + (d - (j + 1)) + 1 = d by omega]
  push_cast; rfl

/-- The polynomial integrand representing `lin d S`. -/
noncomputable def integrand (d : ℕ) (S : ℚ[X]) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range d, (-1) ^ j * (S.coeff (2 * (j + 1)) : ℝ) * (u ^ j * (1 - u) ^ (d - (j + 1)))

theorem lin_eq_integral (d : ℕ) (S : ℚ[X]) :
    (lin d S : ℝ) = ∫ u in (0 : ℝ)..1, integrand d S u := by
  unfold integrand
  rw [intervalIntegral.integral_finsetSum
    (fun j _ => by apply Continuous.intervalIntegrable; fun_prop), lin]
  push_cast
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [intervalIntegral.integral_const_mul, wt_eq (Finset.mem_range.1 hj)]
  rfl

theorem integrand_eq {d : ℕ} {S : ℚ[X]} (hS : S.natDegree < 2 * (d + 1)) (h0 : S.coeff 0 = 0)
    {u c : ℝ} (hc : 0 < c) (hcu : c ^ 2 = 1 - u) {s : ℝ} (hsu : s ^ 2 = u) :
    u * integrand d S u = -((c : ℂ) ^ (2 * d) * aeval (Complex.I * s / c) S).re := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have h1u : 1 - u ≠ 0 := by rw [← hcu]; positivity
  have hZ2 : (Complex.I * s / c) ^ 2 = ((-(u / (1 - u)) : ℝ) : ℂ) := by
    rw [div_pow, mul_pow, Complex.I_sq, ← hcu, ← hsu]; push_cast; ring
  rw [aeval_eq_sum_range' hS, sum_range_double, Finset.mul_sum, Complex.re_sum]
  have term : ∀ j ∈ Finset.range (d + 1), ((c : ℂ) ^ (2 * d) *
      (S.coeff (2 * j) • (Complex.I * s / c) ^ (2 * j) +
        S.coeff (2 * j + 1) • (Complex.I * s / c) ^ (2 * j + 1))).re =
      (S.coeff (2 * j) : ℝ) * ((-1) ^ j * (u ^ j * (1 - u) ^ (d - j))) := by
    intro j hj
    have hj : j ≤ d := by simpa [Nat.lt_succ_iff] using hj
    have e1 : (c : ℂ) ^ (2 * d) * (S.coeff (2 * j) • (Complex.I * s / c) ^ (2 * j) +
        S.coeff (2 * j + 1) • (Complex.I * s / c) ^ (2 * j + 1)) =
        (((S.coeff (2 * j) : ℝ) * ((1 - u) ^ d * (-(u / (1 - u))) ^ j) : ℝ) : ℂ) +
        (((S.coeff (2 * j + 1) : ℝ) * ((1 - u) ^ d * (-(u / (1 - u))) ^ j) * (s / c) : ℝ) : ℂ) *
          Complex.I := by
      rw [pow_succ (Complex.I * s / c), pow_mul (Complex.I * s / c), hZ2, pow_mul (c : ℂ),
        ← Complex.ofReal_pow c 2, hcu, Rat.smul_def, Rat.smul_def]
      push_cast
      ring
    rw [e1]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero,
      add_zero]
    congr 1
    rw [neg_eq_neg_one_mul, mul_pow, div_pow]
    have : (1 - u) ^ d = (1 - u) ^ (d - j) * (1 - u) ^ j := by rw [← pow_add]; congr 1; omega
    rw [this]; field_simp
  rw [Finset.sum_congr rfl term, Finset.sum_range_succ', mul_zero, h0]
  simp only [Rat.cast_zero, zero_mul, add_zero, integrand, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- A pointwise bound on the homogenized polynomial bounds the functional. -/
theorem abs_lin_le {d : ℕ} {S : ℚ[X]} (hS : S.natDegree < 2 * (d + 1)) (h0 : S.coeff 0 = 0)
    {g : ℝ → ℝ} (hg : Continuous g)
    (h : ∀ s c : ℝ, 0 < s → 0 < c → s ^ 2 + c ^ 2 = 1 →
      |((c : ℂ) ^ (2 * d) * aeval (Complex.I * s / c) S).re| ≤ s ^ 2 * g (s ^ 2)) :
    |(lin d S : ℝ)| ≤ ∫ u in (0 : ℝ)..1, g u := by
  have hci : Continuous (integrand d S) := by unfold integrand; fun_prop
  have key : ∀ u ∈ Set.Ioo (0 : ℝ) 1, |integrand d S u| ≤ g u := by
    rintro u ⟨hu0, hu1⟩
    have hs := Real.sq_sqrt hu0.le
    have hc := Real.sq_sqrt (sub_pos.2 hu1).le
    have h1 := h (√u) (√(1 - u)) (Real.sqrt_pos.2 hu0) (Real.sqrt_pos.2 (sub_pos.2 hu1))
      (by rw [hs, hc]; ring)
    have h2 := integrand_eq hS h0 (Real.sqrt_pos.2 (sub_pos.2 hu1)) hc hs
    rw [← abs_neg, ← h2, hs, abs_mul, abs_of_pos hu0] at h1
    exact le_of_mul_le_mul_left h1 hu0
  rw [lin_eq_integral, abs_le, ← intervalIntegral.integral_neg]
  constructor
  · exact intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
      (hg.neg.intervalIntegrable _ _) (hci.intervalIntegrable _ _) fun u hu => (abs_le.1 (key u hu)).1
  · exact intervalIntegral.integral_mono_on_of_le_Ioo zero_le_one
      (hci.intervalIntegrable _ _) (hg.intervalIntegrable _ _) fun u hu => (abs_le.1 (key u hu)).2

/-- The monomial-type polynomials `zʳ(α+βz)^q(1+z)^m` in the binomial expansions. -/
noncomputable def mono (r q m : ℕ) (α β : ℚ) : ℚ[X] := X ^ r * (C α + C β * X) ^ q * (1 + X) ^ m

theorem natDegree_mono (r q m : ℕ) (α β : ℚ) : (mono r q m α β).natDegree ≤ r + q + m := by
  unfold mono
  have h1 : ((C α + C β * X : ℚ[X]) ^ q).natDegree ≤ q * 1 :=
    natDegree_pow_le_of_le _ (by compute_degree)
  have h2 : ((1 + X : ℚ[X]) ^ m).natDegree ≤ m * 1 :=
    natDegree_pow_le_of_le _ (by compute_degree)
  have h3 := natDegree_mul_le (p := X ^ r * (C α + C β * X : ℚ[X]) ^ q) (q := (1 + X) ^ m)
  have h4 := natDegree_mul_le (p := (X : ℚ[X]) ^ r) (q := (C α + C β * X : ℚ[X]) ^ q)
  have h5 : ((X : ℚ[X]) ^ r).natDegree = r := natDegree_X_pow r
  omega

theorem coeff_mono_zero {r : ℕ} (hr : 0 < r) (q m : ℕ) (α β : ℚ) : (mono r q m α β).coeff 0 = 0 := by
  unfold mono
  rw [coeff_zero_eq_eval_zero]
  simp [hr.ne']

theorem homog_mono {r q m p d : ℕ} (hd : r + q + m + p = 2 * d) (α β : ℚ) {s c : ℝ} (hc : 0 < c) :
    (c : ℂ) ^ (2 * d) * aeval (Complex.I * s / c) (mono r q m α β) =
      (Complex.I * s) ^ r * ((α * c : ℝ) + (β * s : ℝ) * Complex.I) ^ q *
        (c + s * Complex.I) ^ m * (c : ℂ) ^ p := by
  have hc' : (c : ℂ) ≠ 0 := by exact_mod_cast hc.ne'
  have e1 : ((α * c : ℝ) + (β * s : ℝ) * Complex.I : ℂ) = (α + β * (Complex.I * s / c)) * c := by
    push_cast; field_simp
  have e2 : (c + s * Complex.I : ℂ) = (1 + Complex.I * s / c) * c := by field_simp
  have e3 : (Complex.I * s : ℂ) ^ r = (Complex.I * s / c) ^ r * c ^ r := by
    rw [← mul_pow, div_mul_cancel₀ _ hc']
  rw [← hd, e1, e2, e3, mono]
  simp only [map_mul, map_pow, map_add, aeval_X, aeval_C, map_one, eq_ratCast]
  rw [mul_pow, mul_pow, pow_add, pow_add, pow_add]
  ring

theorem norm_le_of_sq {x y A : ℝ} (hA : 0 ≤ A) (h : x ^ 2 + y ^ 2 ≤ A ^ 2) :
    ‖((x : ℂ) + (y : ℂ) * Complex.I)‖ ≤ A := by
  rw [Complex.norm_add_mul_I]
  exact Real.sqrt_le_iff.2 ⟨hA, h⟩

theorem abs_im_mul_le (z w : ℂ) : |(z * w).im| ≤ ‖z‖ * |w.im| + |z.im| * ‖w‖ := by
  rw [Complex.mul_im]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have := Complex.abs_re_le_norm z
  have := Complex.abs_re_le_norm w
  gcongr

theorem abs_im_pow_le {z : ℂ} {A s : ℝ} (hA : 0 ≤ A) (hz : ‖z‖ ≤ A) (hi : |z.im| ≤ A * s) (n : ℕ) :
    |(z ^ n).im| ≤ n * A ^ n * s := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hs : 0 ≤ A * s := (abs_nonneg _).trans hi
    rw [pow_succ]
    refine (abs_im_mul_le _ _).trans ?_
    have h1 : ‖z ^ n‖ ≤ A ^ n := by rw [norm_pow]; gcongr
    calc ‖z ^ n‖ * |z.im| + |(z ^ n).im| * ‖z‖ ≤ A ^ n * (A * s) + n * A ^ n * s * A := by
          have := (abs_nonneg _).trans ih
          gcongr
      _ = _ := by push_cast; ring

section Bounds

variable {q m d M : ℕ} {α β : ℚ} {A : ℝ}

theorem cpow_le {c : ℝ} (hc : 0 < c) (hc1 : c ≤ 1) {s : ℝ} (hsc : s ^ 2 + c ^ 2 = 1) {p M : ℕ}
    (h : 2 * M ≤ p) : c ^ p ≤ (1 - s ^ 2) ^ M := by
  rw [show 1 - s ^ 2 = c ^ 2 by linarith, ← pow_mul]
  exact pow_le_pow_of_le_one hc.le hc1 h

theorem lin_factor_bounds (hA : 0 ≤ A) (hα : |(α : ℝ)| ≤ A) (hβ : |(β : ℝ)| ≤ A) {s c : ℝ}
    (hs : 0 < s) (hsc : s ^ 2 + c ^ 2 = 1) :
    ‖((α * c : ℝ) + (β * s : ℝ) * Complex.I : ℂ)‖ ≤ A ∧
      |((α * c : ℝ) + (β * s : ℝ) * Complex.I : ℂ).im| ≤ A * s := by
  constructor
  · apply norm_le_of_sq hA
    have h1 : (α : ℝ) ^ 2 ≤ A ^ 2 := sq_le_sq' (abs_le.1 hα).1 (abs_le.1 hα).2
    have h2 : (β : ℝ) ^ 2 ≤ A ^ 2 := sq_le_sq' (abs_le.1 hβ).1 (abs_le.1 hβ).2
    calc (α * c) ^ 2 + (β * s) ^ 2 = (α : ℝ) ^ 2 * c ^ 2 + (β : ℝ) ^ 2 * s ^ 2 := by ring
      _ ≤ A ^ 2 * c ^ 2 + A ^ 2 * s ^ 2 := by gcongr
      _ = A ^ 2 * (s ^ 2 + c ^ 2) := by ring
      _ = A ^ 2 := by rw [hsc, mul_one]
  · simp only [Complex.add_im, Complex.ofReal_im, Complex.im_ofReal_mul, Complex.I_im, mul_one,
      zero_add, abs_mul, abs_of_pos hs]
    gcongr

theorem one_factor_bounds {s c : ℝ} (hs : 0 < s) (hsc : s ^ 2 + c ^ 2 = 1) :
    ‖(c + s * Complex.I : ℂ)‖ ≤ 1 ∧ |(c + s * Complex.I : ℂ).im| ≤ 1 * s := by
  constructor
  · exact norm_le_of_sq zero_le_one (by linarith)
  · simp [abs_of_pos hs]

theorem norm_homog_le (hA : 0 ≤ A) (hα : |(α : ℝ)| ≤ A) (hβ : |(β : ℝ)| ≤ A) {s c : ℝ}
    (hs : 0 < s) (hc : 0 < c) (hsc : s ^ 2 + c ^ 2 = 1) (r p : ℕ) :
    ‖(Complex.I * s) ^ r * ((α * c : ℝ) + (β * s : ℝ) * Complex.I) ^ q *
        (c + s * Complex.I) ^ m * (c : ℂ) ^ p‖ ≤ s ^ r * A ^ q * c ^ p := by
  have h1 := (lin_factor_bounds hA hα hβ hs hsc).1
  have h2 := (one_factor_bounds hs hsc).1
  rw [norm_mul, norm_mul, norm_mul, norm_pow, norm_pow, norm_pow, norm_pow, norm_mul, Complex.norm_I,
    one_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos hs, abs_of_pos hc]
  calc _ ≤ s ^ r * A ^ q * 1 ^ m * c ^ p := by gcongr
    _ = _ := by rw [one_pow, mul_one]

/-- Bound for `r = 1`. -/
theorem lin_mono_one (hA : 0 ≤ A) (hα : |(α : ℝ)| ≤ A) (hβ : |(β : ℝ)| ≤ A)
    (hd : 1 + q + m + 2 * M ≤ 2 * d) :
    |(lin d (mono 1 q m α β) : ℝ)| ≤ (q + m) * A ^ q / (M + 1) := by
  have hdeg := natDegree_mono 1 q m α β
  have h := abs_lin_le (S := mono 1 q m α β) (d := d) (by omega) (coeff_mono_zero one_pos _ _ _ _)
    (g := fun u => (q + m) * A ^ q * (u ^ 0 * (1 - u) ^ M)) (by fun_prop) ?_
  · rw [intervalIntegral.integral_const_mul] at h
    change _ ≤ _ * beta 0 M at h
    rwa [beta_zero, mul_one_div] at h
  · intro s c hs hc hsc
    have hc1 : c ≤ 1 := by nlinarith
    obtain ⟨p, hp⟩ : ∃ p, 1 + q + m + p = 2 * d := ⟨2 * d - (1 + q + m), by omega⟩
    rw [homog_mono hp α β hc]
    obtain ⟨h1, h2⟩ := lin_factor_bounds hA hα hβ hs hsc
    obtain ⟨h3, h4⟩ := one_factor_bounds hs hsc
    have h5 := abs_im_pow_le hA h1 h2 q
    have h6 := abs_im_pow_le zero_le_one h3 h4 m
    set z := ((α * c : ℝ) + (β * s : ℝ) * Complex.I : ℂ)
    set w := (c + s * Complex.I : ℂ)
    have e : (Complex.I * s) ^ 1 * z ^ q * w ^ m * (c : ℂ) ^ p =
        ((s * c ^ p : ℝ) : ℂ) * (Complex.I * (z ^ q * w ^ m)) := by push_cast; ring
    rw [e, Complex.re_ofReal_mul, Complex.I_mul_re, abs_mul, abs_neg,
      abs_of_pos (by positivity : 0 < s * c ^ p)]
    have h7 : |(z ^ q * w ^ m).im| ≤ (q + m) * A ^ q * s := by
      refine (abs_im_mul_le _ _).trans ?_
      have h8 : ‖z ^ q‖ ≤ A ^ q := by rw [norm_pow]; gcongr
      have h9 : ‖w ^ m‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) h3
      calc _ ≤ A ^ q * (m * 1 ^ m * s) + q * A ^ q * s * 1 := by gcongr
        _ = _ := by rw [one_pow]; ring
    calc s * c ^ p * |(z ^ q * w ^ m).im| ≤ s * (1 - s ^ 2) ^ M * ((q + m) * A ^ q * s) := by
          have := cpow_le hc hc1 hsc (p := p) (M := M) (by omega)
          have : 0 ≤ 1 - s ^ 2 := by nlinarith
          gcongr
      _ = _ := by ring

/-- Bound for even `r = 2k+2`. -/
theorem lin_mono_even (hA : 0 ≤ A) (hα : |(α : ℝ)| ≤ A) (hβ : |(β : ℝ)| ≤ A) {k : ℕ}
    (hd : 2 * k + 2 + q + m + 2 * M ≤ 2 * d) :
    |(lin d (mono (2 * k + 2) q m α β) : ℝ)| ≤ A ^ q * beta k M := by
  have hdeg := natDegree_mono (2 * k + 2) q m α β
  have h := abs_lin_le (S := mono (2 * k + 2) q m α β) (d := d) (by omega)
    (coeff_mono_zero (by omega) _ _ _ _)
    (g := fun u => A ^ q * (u ^ k * (1 - u) ^ M)) (by fun_prop) ?_
  · rwa [intervalIntegral.integral_const_mul] at h
  · intro s c hs hc hsc
    have hc1 : c ≤ 1 := by nlinarith
    obtain ⟨p, hp⟩ : ∃ p, 2 * k + 2 + q + m + p = 2 * d := ⟨2 * d - (2 * k + 2 + q + m), by omega⟩
    rw [homog_mono hp α β hc]
    refine (Complex.abs_re_le_norm _).trans ((norm_homog_le hA hα hβ hs hc hsc _ _).trans ?_)
    calc _ ≤ s ^ (2 * k + 2) * A ^ q * (1 - s ^ 2) ^ M := by
          have := cpow_le hc hc1 hsc (p := p) (M := M) (by omega)
          gcongr
      _ = _ := by rw [← pow_mul, pow_add]; ring

/-- Bound for odd `r = 2k+3`, with a free parameter `L`. -/
theorem lin_mono_odd (hA : 0 ≤ A) (hα : |(α : ℝ)| ≤ A) (hβ : |(β : ℝ)| ≤ A) {k : ℕ}
    {L : ℝ} (hL : 0 < L) (hd : 2 * k + 3 + q + m + 2 * M ≤ 2 * d) :
    |(lin d (mono (2 * k + 3) q m α β) : ℝ)| ≤
      A ^ q * ((L * beta (k + 1) M + beta k M / L) / 2) := by
  have hdeg := natDegree_mono (2 * k + 3) q m α β
  have h := abs_lin_le (S := mono (2 * k + 3) q m α β) (d := d) (by omega)
    (coeff_mono_zero (by omega) _ _ _ _)
    (g := fun u => A ^ q * L / 2 * (u ^ (k + 1) * (1 - u) ^ M) +
      A ^ q / (2 * L) * (u ^ k * (1 - u) ^ M)) (by fun_prop) ?_
  · rw [intervalIntegral.integral_add (by apply Continuous.intervalIntegrable; fun_prop)
      (by apply Continuous.intervalIntegrable; fun_prop), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul] at h
    refine h.trans (le_of_eq ?_)
    unfold beta
    field_simp
  · intro s c hs hc hsc
    have hc1 : c ≤ 1 := by nlinarith
    obtain ⟨p, hp⟩ : ∃ p, 2 * k + 3 + q + m + p = 2 * d := ⟨2 * d - (2 * k + 3 + q + m), by omega⟩
    rw [homog_mono hp α β hc]
    refine (Complex.abs_re_le_norm _).trans ((norm_homog_le hA hα hβ hs hc hsc _ _).trans ?_)
    have h1 := cpow_le hc hc1 hsc (p := p) (M := M) (by omega)
    have h2 : 0 ≤ 1 - s ^ 2 := by nlinarith
    have h3 : s ≤ L / 2 * s ^ 2 + 1 / (2 * L) := by
      have : L / 2 * s ^ 2 + 1 / (2 * L) - s = (L * s - 1) ^ 2 / (2 * L) := by field_simp; ring
      have : 0 ≤ (L * s - 1) ^ 2 / (2 * L) := by positivity
      linarith
    calc _ ≤ s ^ (2 * k + 3) * A ^ q * (1 - s ^ 2) ^ M := by gcongr
      _ = s ^ (2 * k + 2) * A ^ q * (1 - s ^ 2) ^ M * s := by ring
      _ ≤ s ^ (2 * k + 2) * A ^ q * (1 - s ^ 2) ^ M * (L / 2 * s ^ 2 + 1 / (2 * L)) := by gcongr
      _ = _ := by rw [← pow_mul, ← pow_mul]; field_simp; ring

end Bounds

end EdgePolytopeEhrhart
