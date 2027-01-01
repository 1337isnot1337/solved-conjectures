import Conjectures.SphericalCapDiscrepancy.Basic
import Conjectures.SphericalCapDiscrepancy.Multiplier
import Conjectures.SphericalCapDiscrepancy.Fourier
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Removing a band of coefficients

For a polynomial with weighted maximum at most one, multiplying its coefficients by
`1 - ρ(k)` changes the weighted value at area fraction `t` by the first order terms at
`j = n t`, with an error `O((n / w²) ρ(j)²)`.
-/

namespace SphericalCapDiscrepancy

open Real Polynomial

/-- The `k`-th term of the weighted value. -/
noncomputable def term (n : ℕ) (p : ℂ[X]) (t φ : ℝ) (k : ℕ) : ℂ :=
  p.coeff k * ((√t : ℂ) ^ k * (√(1 - t) : ℂ) ^ (n - k)) * Complex.exp (φ * Complex.I) ^ k

lemma ws_eq_sum_term (n : ℕ) (p : ℂ[X]) (t φ : ℝ) :
    ws n p t φ = ∑ k ∈ Finset.range (n + 1), term n p t φ k := rfl

/-- The modulated weighted value `g(y)`. -/
noncomputable def gfun (n : ℕ) (p : ℂ[X]) (t φ : ℝ) (y : ℂ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    term n p t φ k * Complex.exp (Complex.I * ((k : ℝ) - n * t : ℝ) * y)

/-- The area fraction after moving the logarithmic radius by `u`. -/
noncomputable def Tt (t u : ℝ) : ℝ := t * exp (2 * u) / (1 - t + t * exp (2 * u))

/-- `F(s + u) - F(s) - n t u`. -/
noncomputable def Gam (n : ℕ) (t u : ℝ) : ℝ :=
  n / 2 * log (1 - t + t * exp (2 * u)) - n * t * u

lemma Tt_den_pos {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (u : ℝ) :
    0 < 1 - t + t * exp (2 * u) := by
  have := exp_pos (2 * u)
  rcases eq_or_lt_of_le h1 with h | h
  · subst h; simpa using this
  · have := mul_nonneg h0 this.le
    linarith

lemma Tt_mem {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (u : ℝ) : Tt t u ∈ Set.Icc (0 : ℝ) 1 := by
  have hd := Tt_den_pos h0 h1 u
  have := exp_pos (2 * u)
  refine ⟨div_nonneg (mul_nonneg h0 this.le) hd.le, ?_⟩
  unfold Tt
  rw [div_le_one hd]
  linarith

lemma Gam_nonneg (n : ℕ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (u : ℝ) : 0 ≤ Gam n t u := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (2 * u)) (sub_nonneg.2 h1) h0
    (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at h
  have h2 := log_le_log (exp_pos _) h
  rw [log_exp] at h2
  have := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ n / 2 by positivity)
  unfold Gam
  linarith

/-- Hoeffding's inequality for a two-point variable. -/
lemma log_two_point_le {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (u : ℝ) :
    log (1 - t + t * exp (2 * u)) - 2 * t * u ≤ u ^ 2 / 2 := by
  set f : ℝ → ℝ := fun u => u ^ 2 / 2 + 2 * t * u - log (1 - t + t * exp (2 * u)) with hf
  set f' : ℝ → ℝ := fun u => u + 2 * t - 2 * Tt t u with hf'
  have d0 : ∀ u : ℝ, HasDerivAt (fun u => 1 - t + t * exp (2 * u)) (t * (exp (2 * u) * 2)) u := by
    intro u
    have : HasDerivAt (fun u : ℝ => exp (2 * u)) (exp (2 * u) * 2) u := by
      simpa using ((hasDerivAt_id u).const_mul 2).exp
    exact (this.const_mul t).const_add _
  have d1 : ∀ u, HasDerivAt f (f' u) u := by
    intro u
    have a := (((hasDerivAt_pow 2 u).div_const 2).add ((hasDerivAt_id u).const_mul (2 * t))).sub
      ((d0 u).log (Tt_den_pos h0 h1 u).ne')
    refine a.congr_deriv ?_
    simp only [hf', Tt]
    push_cast
    ring
  have d2 : ∀ u, HasDerivAt f' (1 - 4 * Tt t u * (1 - Tt t u)) u := by
    intro u
    have hd := (Tt_den_pos h0 h1 u).ne'
    have b : HasDerivAt (fun u => t * exp (2 * u)) (t * (exp (2 * u) * 2)) u := by
      have : HasDerivAt (fun u : ℝ => exp (2 * u)) (exp (2 * u) * 2) u := by
        simpa using ((hasDerivAt_id u).const_mul 2).exp
      exact this.const_mul t
    have c : HasDerivAt (Tt t) (2 * Tt t u * (1 - Tt t u)) u := by
      refine (b.div (d0 u) hd).congr_deriv ?_
      unfold Tt
      field_simp
    have a := ((hasDerivAt_id u).add_const (2 * t)).sub (c.const_mul 2)
    exact a.congr_deriv (by ring)
  have mono : Monotone f' := monotone_of_hasDerivAt_nonneg d2 fun u => by
    have := sq_nonneg (2 * Tt t u - 1)
    simp only [Pi.zero_apply]
    nlinarith
  have conv : ConvexOn ℝ Set.univ f := by
    have e : deriv f = f' := funext fun u => (d1 u).deriv
    refine Monotone.convexOn_univ_of_deriv (fun u => (d1 u).differentiableAt) ?_
    rw [e]; exact mono
  have f0 : f 0 = 0 := by simp [hf]
  have f'0 : f' 0 = 0 := by simp [hf', Tt]
  have : f 0 ≤ f u := by
    rcases lt_trichotomy u 0 with h | h | h
    · have := conv.slope_le_of_hasDerivAt (Set.mem_univ u) (Set.mem_univ 0) h (d1 0)
      rw [f'0, slope_def_field, div_le_iff₀ (by linarith), zero_mul] at this
      linarith
    · rw [h]
    · have := conv.le_slope_of_hasDerivAt (Set.mem_univ 0) (Set.mem_univ u) h (d1 0)
      rw [f'0, slope_def_field, le_div_iff₀ (by linarith), zero_mul] at this
      linarith
  rw [f0] at this
  simp only [hf] at this
  linarith

lemma Gam_le (n : ℕ) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (u : ℝ) :
    Gam n t u ≤ n * u ^ 2 / 4 := by
  have h := mul_le_mul_of_nonneg_left (log_two_point_le h0 h1 u)
    (show (0 : ℝ) ≤ n / 2 by positivity)
  unfold Gam
  linarith

lemma norm_gfun (n : ℕ) (p : ℂ[X]) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (φ : ℝ) (y : ℂ) :
    ‖gfun n p t φ y‖ = exp (Gam n t (-y.im)) * ‖ws n p (Tt t (-y.im)) (φ + y.re)‖ := by
  set u := -y.im with hu
  set D := 1 - t + t * exp (2 * u) with hD
  have hD0 : 0 < D := Tt_den_pos h0 h1 u
  have hsD : (√D : ℂ) ≠ 0 := by
    rw [Ne, Complex.ofReal_eq_zero]
    exact (sqrt_pos.2 hD0).ne'
  have a : √(Tt t u) = √t * exp u / √D := by
    unfold Tt
    rw [← hD, sqrt_div (mul_nonneg h0 (exp_pos _).le), sqrt_mul h0]
    congr 2
    rw [show exp (2 * u) = exp u ^ 2 by rw [← exp_nat_mul]; norm_num]
    exact sqrt_sq (exp_pos _).le
  have b : √(1 - Tt t u) = √(1 - t) / √D := by
    have e : 1 - Tt t u = (1 - t) / D := by
      unfold Tt
      rw [← hD]
      field_simp
      rw [hD]; ring
    rw [e, sqrt_div (sub_nonneg.2 h1)]
  have key : gfun n p t φ y = Complex.exp (((-(n * t) * y.re : ℝ) : ℂ) * Complex.I)
      * (exp (-(n * t * u)) : ℂ) * ((√D : ℂ) ^ n * ws n p (Tt t u) (φ + y.re)) := by
    unfold gfun
    rw [ws_eq_sum_term, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    unfold term
    rw [a, b]
    have eD : (√D : ℂ) ^ n = (√D : ℂ) ^ (n - k) * (√D : ℂ) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkn]
    have ee : Complex.exp (φ * Complex.I) ^ k
        * Complex.exp (Complex.I * (((k : ℝ) - n * t : ℝ) : ℂ) * y)
        = Complex.exp (((-(n * t) * y.re : ℝ) : ℂ) * Complex.I) * (exp (-(n * t * u)) : ℂ)
          * ((exp u : ℂ) ^ k * Complex.exp (((φ + y.re : ℝ) : ℂ) * Complex.I) ^ k) := by
      rw [Complex.ofReal_exp, Complex.ofReal_exp, ← Complex.exp_nat_mul,
        ← Complex.exp_nat_mul, ← Complex.exp_nat_mul]
      simp only [← Complex.exp_add]
      congr 1
      conv_lhs => rw [← Complex.re_add_im y]
      rw [show y.im = -u by rw [hu, neg_neg]]
      simp only [Complex.ofReal_neg, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_natCast, Complex.ofReal_add]
      linear_combination (-(((k : ℂ) - (n : ℂ) * (t : ℂ)) * (u : ℂ))) * Complex.I_sq
    have h1' := pow_ne_zero k hsD
    have h2' := pow_ne_zero (n - k) hsD
    rw [eD]
    generalize Complex.exp (φ * Complex.I) ^ k = e1 at ee ⊢
    generalize Complex.exp (Complex.I * (((k : ℝ) - n * t : ℝ) : ℂ) * y) = e2 at ee ⊢
    generalize Complex.exp (((-(n * t) * y.re : ℝ) : ℂ) * Complex.I) = e3 at ee ⊢
    generalize Complex.exp (((φ + y.re : ℝ) : ℂ) * Complex.I) ^ k = e4 at ee ⊢
    rw [Complex.ofReal_div, Complex.ofReal_div, Complex.ofReal_mul, div_pow, div_pow, mul_pow]
    generalize (√D : ℂ) ^ (n - k) = d1 at h2' ⊢
    generalize (√D : ℂ) ^ k = d2 at h1' ⊢
    field_simp
    rw [show t * (n : ℝ) * u = n * t * u by ring]
    linear_combination (p.coeff k * (√t : ℂ) ^ k * (√(1 - t) : ℂ) ^ (n - k)) * ee
  rw [key, norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
    Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (sqrt_nonneg _), ← mul_assoc]
  congr 1
  have e1 : √D ^ n = exp (n / 2 * log D) := by
    rw [show (n : ℝ) / 2 * log D = (n : ℕ) * (log D / 2) by ring, exp_nat_mul,
      ← log_sqrt hD0.le, exp_log (sqrt_pos.2 hD0)]
  rw [e1, ← exp_add]
  congr 1
  unfold Gam
  rw [← hD]; ring

lemma norm_gfun_le (n : ℕ) (p : ℂ[X]) (hp : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ φ, ‖ws n p t φ‖ ≤ 1)
    {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) (φ : ℝ) (y : ℂ) :
    ‖gfun n p t φ y‖ ≤ exp (n * y.im ^ 2 / 4) := by
  rw [norm_gfun n p h0 h1]
  refine le_trans (mul_le_of_le_one_right (exp_pos _).le (hp _ (Tt_mem h0 h1 _) _))
    (exp_le_exp.2 ?_)
  exact (Gam_le n h0 h1 _).trans_eq (by ring)

/-! ## The derivatives of `g` -/

lemma differentiable_gfun (n : ℕ) (p : ℂ[X]) (t φ : ℝ) : Differentiable ℂ (gfun n p t φ) := by
  unfold gfun
  fun_prop

/-- `∑ (k - n t) b_k`, so that `g'(0) = i` times this. -/
noncomputable def mom (n : ℕ) (p : ℂ[X]) (t φ : ℝ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), (((k : ℝ) - n * t : ℝ) : ℂ) * term n p t φ k

lemma gfun_zero (n : ℕ) (p : ℂ[X]) (t φ : ℝ) : gfun n p t φ 0 = ws n p t φ := by
  simp [gfun, ws_eq_sum_term]

lemma deriv_gfun_zero (n : ℕ) (p : ℂ[X]) (t φ : ℝ) :
    deriv (gfun n p t φ) 0 = Complex.I * mom n p t φ := by
  have h : HasDerivAt (gfun n p t φ)
      (∑ k ∈ Finset.range (n + 1),
        term n p t φ k * (Complex.I * (((k : ℝ) - n * t : ℝ) : ℂ))) 0 := by
    unfold gfun
    refine HasDerivAt.fun_sum fun k _ => ?_
    have := (((hasDerivAt_id (0 : ℂ)).const_mul
      (Complex.I * (((k : ℝ) - n * t : ℝ) : ℂ))).cexp).const_mul (term n p t φ k)
    simpa using this
  rw [h.deriv, mom, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

section
variable {n : ℕ} {p : ℂ[X]} {t φ : ℝ}

lemma sqrt_n_pos (hn : 1 ≤ n) : (0 : ℝ) < √n := by
  have : (1 : ℝ) ≤ n := by exact_mod_cast hn
  exact sqrt_pos.2 (by linarith)

lemma norm_gfun_small (hn : 1 ≤ n) (hp : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ φ, ‖ws n p t φ‖ ≤ 1)
    (h0 : 0 ≤ t) (h1 : t ≤ 1) {y : ℂ} {a : ℝ} (ha : |y.im| ≤ a / √n) :
    ‖gfun n p t φ y‖ ≤ exp (a ^ 2 / 4) := by
  refine (norm_gfun_le n p hp h0 h1 φ y).trans (exp_le_exp.2 ?_)
  have hs := sqrt_n_pos hn
  have h := pow_le_pow_left₀ (abs_nonneg _) ha 2
  rw [sq_abs, div_pow, sq_sqrt (Nat.cast_nonneg n)] at h
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [le_div_iff₀ hn'] at h
  linarith

lemma norm_mom_le (hn : 1 ≤ n) (hp : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ φ, ‖ws n p t φ‖ ≤ 1)
    (h0 : 0 ≤ t) (h1 : t ≤ 1) : ‖mom n p t φ‖ ≤ 2 * √n := by
  have hs := sqrt_n_pos hn
  have h := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (c := 0) (R := 1 / √n)
    (C := 2) (f := gfun n p t φ) (by positivity)
    (differentiable_gfun n p t φ).diffContOnCl fun z hz => by
      have hz' : ‖z‖ = 1 / √n := by simpa using hz
      refine (norm_gfun_small hn hp h0 h1 (a := 1) (hz' ▸ Complex.abs_im_le_norm z)).trans ?_
      have := exp_bound_div_one_sub_of_interval (x := 1 / 4) (by norm_num) (by norm_num)
      norm_num at this ⊢
      linarith
  rw [deriv_gfun_zero, norm_mul, Complex.norm_I, one_mul] at h
  refine h.trans_eq ?_
  field_simp

lemma norm_taylor_le (hn : 1 ≤ n) (hp : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ φ, ‖ws n p t φ‖ ≤ 1)
    (h0 : 0 ≤ t) (h1 : t ≤ 1) {z : ℂ} (hz : ‖z‖ ≤ 1 / √n) :
    ‖gfun n p t φ z - gfun n p t φ 0 - z * deriv (gfun n p t φ) 0‖ ≤ 6 * n * ‖z‖ ^ 2 := by
  have hs := sqrt_n_pos hn
  set g := gfun n p t φ with hg
  have dg : Differentiable ℂ g := differentiable_gfun n p t φ
  have dg' : Differentiable ℂ (deriv g) :=
    fun w => (dg.analyticAt w).deriv.differentiableAt
  have second : ∀ w ∈ Metric.closedBall (0 : ℂ) (1 / √n), ‖deriv (deriv g) w‖ ≤ 6 * n := by
    intro w hw
    rw [mem_closedBall_zero_iff] at hw
    have h := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (c := w) (R := 1 / √n)
      (C := 3) (f := g) 2 (by positivity) dg.diffContOnCl fun v hv => by
        have hv' : ‖v - w‖ = 1 / √n := by simpa [dist_eq_norm] using hv
        have : ‖v‖ ≤ 2 / √n := by
          have := norm_le_norm_add_norm_sub' v w
          rw [show (2 : ℝ) / √n = 1 / √n + 1 / √n by ring]
          linarith
        refine (norm_gfun_small hn hp h0 h1 (a := 2)
          ((Complex.abs_im_le_norm v).trans this)).trans ?_
        have := exp_one_lt_d9
        norm_num
        linarith
    rw [iteratedDeriv_succ, iteratedDeriv_one] at h
    refine h.trans_eq ?_
    rw [div_pow, sq_sqrt (Nat.cast_nonneg n)]
    norm_num [Nat.factorial]
  have sub : Metric.closedBall (0 : ℂ) ‖z‖ ⊆ Metric.closedBall 0 (1 / √n) :=
    Metric.closedBall_subset_closedBall hz
  have first : ∀ w ∈ Metric.closedBall (0 : ℂ) ‖z‖, ‖deriv g w - deriv g 0‖ ≤ 6 * n * ‖z‖ := by
    intro w hw
    have h := (convex_closedBall (0 : ℂ) ‖z‖).norm_image_sub_le_of_norm_deriv_le
      (f := deriv g) (C := 6 * n) (fun v _ => dg' v) (fun v hv => second v (sub hv))
      (Metric.mem_closedBall_self (norm_nonneg z)) hw
    rw [sub_zero] at h
    exact h.trans (mul_le_mul_of_nonneg_left (mem_closedBall_zero_iff.1 hw) (by positivity))
  have d : ∀ w : ℂ, HasDerivAt (fun w => g w - w * deriv g 0) (deriv g w - deriv g 0) w := by
    intro w
    have := (dg w).hasDerivAt.sub ((hasDerivAt_id w).mul_const (deriv g 0))
    rw [one_mul] at this
    exact this
  have h := (convex_closedBall (0 : ℂ) ‖z‖).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun w => g w - w * deriv g 0) (C := 6 * n * ‖z‖)
    (fun w _ => (d w).hasDerivWithinAt) first
    (Metric.mem_closedBall_self (norm_nonneg z)) (mem_closedBall_zero_iff.2 le_rfl)
  simp only [zero_mul, sub_zero] at h
  refine le_of_eq_of_le ?_ (h.trans_eq (by ring))
  congr 1; ring

end

/-! ## Estimate (12) -/

/-- The polynomial with coefficients `(1 - ρ k) p_k`. -/
noncomputable def Qpoly {w : ℝ} (M : Mult w) (n : ℕ) (p : ℂ[X]) : ℂ[X] :=
  ∑ k ∈ Finset.range (n + 1), monomial k (((1 - M.ρ k : ℝ) : ℂ) * p.coeff k)

lemma coeff_Qpoly {w : ℝ} (M : Mult w) (n : ℕ) (p : ℂ[X]) (k : ℕ) :
    (Qpoly M n p).coeff k = if k ≤ n then ((1 - M.ρ k : ℝ) : ℂ) * p.coeff k else 0 := by
  rw [Qpoly, finsetSum_coeff]
  simp only [coeff_monomial]
  rw [Finset.sum_ite_eq' (Finset.range (n + 1)) k]
  simp

lemma ws_Qpoly {w : ℝ} (M : Mult w) (n : ℕ) (p : ℂ[X]) (t φ : ℝ) :
    ws n (Qpoly M n p) t φ
      = ∑ k ∈ Finset.range (n + 1), ((1 - M.ρ k : ℝ) : ℂ) * term n p t φ k := by
  rw [ws_eq_sum_term]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  simp only [term, coeff_Qpoly, ite_eq_left hkn]
  ring

lemma summable_weights :
    Summable fun m : ℤ => (2 + |(m : ℝ)|) ^ 6 * exp (-|(m : ℝ)|) := by
  have h : Summable fun m : ℕ => (2 + (m : ℝ)) ^ 6 * exp (-(m : ℝ)) := by
    have a := Real.summable_pow_mul_exp_neg_nat_mul 6 (r := 1) one_pos
    have b := Real.summable_pow_mul_exp_neg_nat_mul 0 (r := 1) one_pos
    simp only [neg_mul, one_mul, pow_zero] at a b
    refine Summable.of_nonneg_of_le (fun m => by positivity) (fun m => ?_)
      ((a.mul_left (3 ^ 6)).add (b.mul_left (2 ^ 6)))
    have : (2 + (m : ℝ)) ^ 6 ≤ 3 ^ 6 * (m : ℝ) ^ 6 + 2 ^ 6 := by
      rcases Nat.eq_zero_or_pos m with h | h
      · simp [h]
      have h1 : (1 : ℝ) ≤ m := by exact_mod_cast h
      have := pow_le_pow_left₀ (by positivity) (show 2 + (m : ℝ) ≤ 3 * m by linarith) 6
      rw [mul_pow] at this
      linarith [show (0 : ℝ) ≤ 2 ^ 6 by positivity]
    have := mul_le_mul_of_nonneg_right this (exp_pos (-(m : ℝ))).le
    linarith
  refine Summable.of_nat_of_neg ?_ ?_
  · simpa using h
  · simpa using h

lemma deriv_chi_zero : ∀ x : ℝ, 1 ≤ |x| → deriv chi x = 0 ∧ deriv (deriv chi) x = 0 := by
  have h2 : ContDiff ℝ (1 + 1) chi := by
    rw [one_add_one_eq_two]; exact contDiff_chi
  have h3 := (contDiff_succ_iff_deriv.1 h2).2.2
  have open_ : IsOpen {x : ℝ | 1 < |x|} := isOpen_lt continuous_const continuous_abs
  have e0 : Set.EqOn chi 0 {x : ℝ | 1 < |x|} := fun x hx => by
    have hx' : 1 < |x| := hx
    exact chi_eq_zero hx'.le
  have e1 : Set.EqOn (deriv chi) 0 {x : ℝ | 1 < |x|} := fun x hx => by
    rw [e0.deriv open_ hx]; simp
  have e2 : Set.EqOn (deriv (deriv chi)) 0 {x : ℝ | 1 < |x|} := fun x hx => by
    rw [e1.deriv open_ hx]; simp
  have cl : ∀ x : ℝ, 1 ≤ |x| → x ∈ closure {x : ℝ | 1 < |x|} := by
    intro x hx
    rcases le_abs.1 hx with h | h
    · have : x ∈ closure (Set.Ioi (1 : ℝ)) := by rw [closure_Ioi]; exact h
      exact closure_mono (fun y (hy : 1 < y) => lt_of_lt_of_le hy (le_abs_self y)) this
    · have : x ∈ closure (Set.Iio (-1 : ℝ)) := by rw [closure_Iio]; exact le_neg.1 h
      refine closure_mono (fun y (hy : y < -1) => ?_) this
      exact lt_of_lt_of_le (lt_neg.1 hy) (neg_le_abs y)
  intro x hx
  exact ⟨e1.closure h3.continuous continuous_const (cl x hx),
    e2.closure (h3.continuous_deriv le_rfl) continuous_const (cl x hx)⟩

lemma hasDerivAt_chi_shift (m x : ℝ) :
    HasDerivAt (fun x => chi (x - m)) (deriv chi (x - m)) x ∧
    HasDerivAt (fun x => deriv chi (x - m)) (deriv (deriv chi) (x - m)) x := by
  have h2 : ContDiff ℝ (1 + 1) chi := by
    rw [one_add_one_eq_two]; exact contDiff_chi
  have h3 := (contDiff_succ_iff_deriv.1 h2).2.2
  exact ⟨((contDiff_chi.differentiable two_ne_zero) _).hasDerivAt.comp_sub_const x m,
    ((h3.differentiable one_ne_zero) _).hasDerivAt.comp_sub_const x m⟩

/-- Estimate (12), with an absolute constant. -/
lemma exists_estimate12 : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → ∀ p : ℂ[X],
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ φ, ‖ws n p t φ‖ ≤ 1) → ∀ w : ℝ, √n ≤ w → ∀ M : Mult w,
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ φ,
      ‖ws n (Qpoly M n p) t φ - (((1 - M.ρ (n * t) : ℝ) : ℂ) * ws n p t φ
        + ((-M.ρ₁ (n * t) : ℝ) : ℂ) * mom n p t φ)‖
        ≤ C * ((n : ℝ) / w ^ 2 * M.ρ (n * t) ^ 2) := by
  obtain ⟨K, K0, K1, K2⟩ := exists_chi_bounds
  set S := ∑' m : ℤ, (2 + |(m : ℝ)|) ^ 6 * exp (-|(m : ℝ)|) with hS
  have S0 : 0 ≤ S := tsum_nonneg fun m => by positivity
  refine ⟨4 * π * (162 * (4 + 5 * K) * exp 1) * 2 * S, by positivity, ?_⟩
  intro n hn p hp w hw M t ht φ
  have hs := sqrt_n_pos hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hw0 : 0 < w := lt_of_lt_of_le hs hw
  set j := (n : ℝ) * t with hj
  set μ := M.ρ j with hμ
  have μ0 : 0 < μ := M.pos j
  set E := (n : ℝ) / w ^ 2 * μ ^ 2 with hE
  have E0 : 0 ≤ E := by positivity
  set x : ℕ → ℝ := fun k => ((k : ℝ) - j) / √n with hx
  set R : ℝ → ℝ := fun y => μ - M.ρ (j + √n * y) + M.ρ₁ j * (√n * y) with hR
  set R1 : ℝ → ℝ := fun y => -(√n * M.ρ₁ (j + √n * y)) + M.ρ₁ j * √n with hR1
  set R2 : ℝ → ℝ := fun y => -((n : ℝ) * M.ρ₂ (j + √n * y)) with hR2
  have inner : ∀ y : ℝ, HasDerivAt (fun y => j + √n * y) (√n) y := fun y => by
    simpa using ((hasDerivAt_id y).const_mul (√n)).const_add j
  have dR : ∀ y, HasDerivAt R (R1 y) y := by
    intro y
    have a := (((M.der1 _).comp y (inner y)).const_sub μ).add
      (((hasDerivAt_id y).const_mul (√n)).const_mul (M.ρ₁ j))
    refine a.congr_deriv ?_
    simp only [hR1]; ring
  have dR1 : ∀ y, HasDerivAt R1 (R2 y) y := by
    intro y
    have a := ((((M.der2 _).comp y (inner y)).const_mul (√n)).neg).add_const (M.ρ₁ j * √n)
    refine a.congr_deriv ?_
    have : √(n : ℝ) * √n = n := mul_self_sqrt (Nat.cast_nonneg n)
    simp only [hR2]
    linear_combination -(M.ρ₂ (j + √n * y)) * this
  have bR2 : ∀ y, |R2 y| ≤ 162 * E * (1 + |y|) ^ 4 := by
    intro y
    have g := M.growth (j + √n * y) j
    rw [add_sub_cancel_left, ← hμ] at g
    have g1 : |√n * y| / w ≤ |y| := by
      rw [abs_mul, abs_of_pos hs, div_le_iff₀ hw0, mul_comm |y|]
      exact mul_le_mul_of_nonneg_right hw (abs_nonneg _)
    have g2 : M.ρ (j + √n * y) ≤ 3 * μ * (1 + |y|) ^ 2 :=
      g.trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith) 2) (by positivity))
    have g3 := pow_le_pow_left₀ (M.pos _).le g2 2
    simp only [hR2, abs_neg, abs_mul, Nat.abs_cast]
    refine (mul_le_mul_of_nonneg_left (M.bound2 _) (Nat.cast_nonneg n)).trans ?_
    have g4 : (n : ℝ) / w ^ 2 * (18 * M.ρ (j + √n * y) ^ 2)
        ≤ (n : ℝ) / w ^ 2 * (18 * (3 * μ * (1 + |y|) ^ 2) ^ 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    calc (n : ℝ) * (18 * M.ρ (j + √n * y) ^ 2 / w ^ 2)
        = (n : ℝ) / w ^ 2 * (18 * M.ρ (j + √n * y) ^ 2) := by ring
      _ ≤ (n : ℝ) / w ^ 2 * (18 * (3 * μ * (1 + |y|) ^ 2) ^ 2) := g4
      _ = 162 * E * (1 + |y|) ^ 4 := by rw [hE]; ring
  -- integrate twice from zero
  have step : ∀ (f f' : ℝ → ℝ) (k : ℕ), (∀ y, HasDerivAt f (f' y) y) → f 0 = 0 →
      (∀ y, |f' y| ≤ 162 * E * (1 + |y|) ^ k) → ∀ y, |f y| ≤ 162 * E * (1 + |y|) ^ (k + 1) := by
    intro f f' k d f0 b y
    have h := (convex_closedBall (0 : ℝ) |y|).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := f) (C := 162 * E * (1 + |y|) ^ k) (fun z _ => (d z).hasDerivWithinAt)
      (fun z hz => by
        rw [mem_closedBall_zero_iff, Real.norm_eq_abs] at hz
        rw [Real.norm_eq_abs]
        refine (b z).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (by linarith) k) (by positivity)))
      (Metric.mem_closedBall_self (abs_nonneg y))
      (mem_closedBall_zero_iff.2 (Real.norm_eq_abs y).le)
    rw [f0, sub_zero, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h
    refine h.trans ?_
    have hy : |y| ≤ 1 + |y| := by linarith [abs_nonneg y]
    refine (mul_le_mul_of_nonneg_left hy (by positivity)).trans_eq ?_
    ring
  have bR1 := step R1 R2 4 dR1 (by simp [hR1, mul_comm]) bR2
  have bR := step R R1 5 dR (by simp [hR, hμ]) bR1
  set I := Finset.range (2 * n + 1) with hI
  have hxN : ∀ k ∈ Finset.range (n + 1), |x k| ≤ n := by
    intro k hk
    have hkn : (k : ℝ) ≤ n := by exact_mod_cast Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    have hj0 : 0 ≤ j := mul_nonneg (Nat.cast_nonneg n) ht.1
    have hjn : j ≤ n := mul_le_of_le_one_right (Nat.cast_nonneg n) ht.2
    have a : |(k : ℝ) - j| ≤ n := by
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k]
    simp only [hx, abs_div, abs_of_pos hs]
    rw [div_le_iff₀ hs]
    refine a.trans (le_mul_of_one_le_right (Nat.cast_nonneg n) (one_le_sqrt.2 hn'))
  have split : ws n (Qpoly M n p) t φ - (((1 - μ : ℝ) : ℂ) * ws n p t φ
        + ((-M.ρ₁ j : ℝ) : ℂ) * mom n p t φ)
      = ∑ i ∈ I, ∑ k ∈ Finset.range (n + 1),
          ((R (x k) * chi (x k - ((i : ℝ) - n)) : ℝ) : ℂ) * term n p t φ k := by
    rw [ws_Qpoly, ws_eq_sum_term, mom, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.sum_comm]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.mul_sum, sum_chi n (hxN k hk), mul_one]
    have e : √n * x k = (k : ℝ) - j := mul_div_cancel₀ _ hs.ne'
    have e2 : R (x k) = (1 - M.ρ k) - (1 - μ) - (-M.ρ₁ j) * ((k : ℝ) - j) := by
      simp only [hR, e]
      rw [add_sub_cancel]
      ring
    rw [e2, ← hj]
    push_cast
    ring
  rw [split]
  set A : ℕ → ℝ := fun i => 162 * (4 + 5 * K) * exp 1 * E *
    ((2 + |(((i : ℤ) - n : ℤ) : ℝ)|) ^ 6 * exp (-|(((i : ℤ) - n : ℤ) : ℝ)|)) with hA
  have piece : ∀ i ∈ I, ‖∑ k ∈ Finset.range (n + 1),
      ((R (x k) * chi (x k - ((i : ℝ) - n)) : ℝ) : ℂ) * term n p t φ k‖ ≤ 4 * π * A i * 2 := by
    intro i _
    set z : ℤ := (i : ℤ) - n with hz
    have hzc : (i : ℝ) - n = (z : ℝ) := by rw [hz]; push_cast; ring
    set m : ℝ := (z : ℝ) with hm
    set ε : ℝ := (z.sign : ℝ) with hε
    have hε1 : |ε| ≤ 1 := by
      rcases lt_trichotomy z 0 with h | h | h
      · simp [hε, Int.sign_eq_neg_one_of_neg h]
      · simp [hε, h]
      · simp [hε, Int.sign_eq_one_of_pos h]
    have hεm : ε * m = |m| := by
      rw [hε, hm, ← Int.cast_mul, ← Int.cast_abs, Int.sign_mul_self_eq_natAbs, Int.natCast_natAbs]
    set P : ℝ → ℝ := fun y => R y * chi (y - m) with hP
    set P1 : ℝ → ℝ := fun y => R1 y * chi (y - m) + R y * deriv chi (y - m) with hP1
    set P2 : ℝ → ℝ := fun y => R2 y * chi (y - m) + 2 * (R1 y * deriv chi (y - m))
      + R y * deriv (deriv chi) (y - m) with hP2
    have dP : ∀ y, HasDerivAt P (P1 y) y := fun y => (dR y).mul (hasDerivAt_chi_shift m y).1
    have dP1 : ∀ y, HasDerivAt P1 (P2 y) y := fun y => by
      refine (((dR1 y).mul (hasDerivAt_chi_shift m y).1).add
        ((dR y).mul (hasDerivAt_chi_shift m y).2)).congr_deriv ?_
      simp only [hP2]; ring
    have dX : ∀ y : ℝ, HasDerivAt (fun y => exp (-(ε * y))) (-ε * exp (-(ε * y))) y := fun y => by
      refine (((hasDerivAt_id y).const_mul ε).neg.exp).congr_deriv ?_
      simp only [Pi.neg_apply, id_eq]; ring
    set f : ℝ → ℝ := fun y => P y * exp (-(ε * y)) with hf
    set f1 : ℝ → ℝ := fun y => (P1 y - ε * P y) * exp (-(ε * y)) with hf1
    set f2 : ℝ → ℝ := fun y => (P2 y - 2 * ε * P1 y + ε ^ 2 * P y) * exp (-(ε * y)) with hf2
    have df : ∀ y, HasDerivAt f (f1 y) y := fun y => by
      refine ((dP y).mul (dX y)).congr_deriv ?_
      simp only [hf1]; ring
    have df1 : ∀ y, HasDerivAt f1 (f2 y) y := fun y => by
      refine (((dP1 y).sub ((dP y).const_mul ε)).mul (dX y)).congr_deriv ?_
      simp only [hf2, Pi.sub_apply]; ring
    have cf2 : Continuous f2 := by
      have h2 : ContDiff ℝ (1 + 1) chi := by
        rw [one_add_one_eq_two]; exact contDiff_chi
      have h3 := (contDiff_succ_iff_deriv.1 h2).2.2
      have c0 : Continuous chi := contDiff_chi.continuous
      have c1 : Continuous (deriv chi) := h3.continuous
      have c2 : Continuous (deriv (deriv chi)) := h3.continuous_deriv le_rfl
      have cR : Continuous R := continuous_iff_continuousAt.2 fun y => (dR y).continuousAt
      have cR1 : Continuous R1 := continuous_iff_continuousAt.2 fun y => (dR1 y).continuousAt
      have cρ2 : Continuous M.ρ₂ := M.cont2
      have cR2 : Continuous R2 := by simp only [hR2]; fun_prop
      simp only [hf2, hP2, hP1, hP]
      fun_prop
    have vanish : ∀ y, 1 ≤ |y - m| → f y = 0 ∧ f2 y = 0 := by
      intro y hy
      have a := chi_eq_zero hy
      have b := deriv_chi_zero _ hy
      simp [hf, hf2, hP, hP1, hP2, a, b.1, b.2]
    have bound : ∀ y, |f y| ≤ A i ∧ |f2 y| ≤ A i := by
      intro y
      have A0 : 0 ≤ A i := by
        have : 0 ≤ 4 + 5 * K := by linarith
        simp only [hA]; positivity
      rcases le_or_gt 1 |y - m| with hy | hy
      · rw [(vanish y hy).1, (vanish y hy).2, abs_zero]
        exact ⟨A0, A0⟩
      set Rb := 162 * E * (2 + |m|) ^ 6 with hRb
      have hym : |y| ≤ |m| + 1 := by
        have := abs_sub_abs_le_abs_sub y m
        linarith
      have up : ∀ k : ℕ, k ≤ 6 → 162 * E * (1 + |y|) ^ k ≤ Rb := by
        intro k hk
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine le_trans (pow_le_pow_left₀ (by positivity) (by linarith) k)
          (pow_le_pow_right₀ ?_ hk)
        linarith [abs_nonneg m]
      have r0 : |R y| ≤ Rb := (bR y).trans (up 6 le_rfl)
      have r1 : |R1 y| ≤ Rb := (bR1 y).trans (up 5 (by norm_num))
      have r2 : |R2 y| ≤ Rb := (bR2 y).trans (up 4 (by norm_num))
      have Rb0 : 0 ≤ Rb := by positivity
      have mul2 : ∀ {a b c d : ℝ}, |a| ≤ c → |b| ≤ d → |a * b| ≤ c * d := by
        intro a b c d h1 h2
        rw [abs_mul]
        exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)
      have c0 := abs_chi_le (y - m)
      have c1 := K1 (y - m)
      have c2 := K2 (y - m)
      have p0 : |P y| ≤ Rb := (mul2 r0 c0).trans_eq (mul_one _)
      have p1 : |P1 y| ≤ Rb * (1 + K) := by
        refine (abs_add_le _ _).trans ?_
        have := add_le_add (mul2 r1 c0) (mul2 r0 c1)
        linarith
      have p2 : |P2 y| ≤ Rb * (1 + 3 * K) := by
        refine (abs_add_le _ _).trans ?_
        refine (add_le_add (abs_add_le _ _) le_rfl).trans ?_
        rw [abs_mul 2, abs_two]
        have := add_le_add (mul2 r2 c0) (mul2 r0 c2)
        have := mul2 r1 c1
        linarith
      have ex : exp (-(ε * y)) ≤ exp 1 * exp (-|m|) := by
        rw [← exp_add, exp_le_exp]
        have : |ε * (y - m)| ≤ 1 := by
          rw [abs_mul]
          exact (mul_le_of_le_one_left (abs_nonneg _) hε1).trans hy.le
        have := (abs_le.1 this).1
        rw [mul_sub, hεm] at this
        linarith
      have tot : ∀ v : ℝ, |v| ≤ Rb * (4 + 5 * K) → |v * exp (-(ε * y))| ≤ A i := by
        intro v hv
        rw [abs_mul, abs_of_pos (exp_pos _)]
        refine (mul_le_mul hv ex (exp_pos _).le
          (mul_nonneg Rb0 (by linarith))).trans_eq ?_
        simp only [hA, hRb, hm, hz]; ring
      constructor
      · refine tot _ (p0.trans (le_mul_of_one_le_right Rb0 (by linarith)))
      · refine tot _ ?_
        refine (abs_add_le _ _).trans ?_
        refine (add_le_add (abs_sub _ _) le_rfl).trans ?_
        have e1 : |2 * ε * P1 y| ≤ 2 * (Rb * (1 + K)) := by
          rw [abs_mul, abs_mul, abs_two]
          have := mul_le_mul hε1 p1 (abs_nonneg _) zero_le_one
          linarith
        have e2 : |ε ^ 2 * P y| ≤ Rb := by
          rw [abs_mul, abs_pow]
          exact (mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hε1)).trans p0
        linarith
    have four := norm_sum_le_of_fourier (Finset.range (n + 1)) x
      (fun k => term n p t φ k * (exp (ε * x k) : ℂ))
      (f := fun y => (f y : ℂ)) (f1 := fun y => (f1 y : ℂ)) (f2 := fun y => (f2 y : ℂ))
      (fun y => (df y).ofReal_comp) (fun y => (df1 y).ofReal_comp)
      (Complex.continuous_ofReal.comp cf2) (m := m) (A := A i) (G := 2)
      (fun y hy => by simp [(vanish y hy).1])
      (fun y => by rw [Complex.norm_real]; exact (bound y).1)
      (fun y => by rw [Complex.norm_real]; exact (bound y).2)
      (fun ξ => by
        set y : ℂ := (((2 * π * ξ / √n : ℝ)) : ℂ) - ((ε / √n : ℝ) : ℂ) * Complex.I with hy
        have e : ∑ k ∈ Finset.range (n + 1), term n p t φ k * (exp (ε * x k) : ℂ)
            * Complex.exp (((2 * π * ξ * x k : ℝ) : ℂ) * Complex.I) = gfun n p t φ y := by
          unfold gfun
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [mul_assoc, Complex.ofReal_exp, ← Complex.exp_add]
          congr 2
          have hsc : (√(n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hs.ne'
          simp only [hy, hx, ← hj]
          push_cast
          field_simp
          linear_combination ((k : ℂ) - (j : ℂ)) * (ε : ℂ) * Complex.I_sq
        rw [e]
        have him : y.im = -(ε / √n) := by
          simp only [hy, Complex.sub_im, Complex.ofReal_im, Complex.mul_I_im, Complex.ofReal_re,
            zero_sub]
        refine (norm_gfun_small hn hp ht.1 ht.2 (a := 1) ?_).trans ?_
        · rw [him, abs_neg, abs_div, abs_of_pos hs]
          exact div_le_div_of_nonneg_right hε1 hs.le
        · have := exp_bound_div_one_sub_of_interval (x := 1 / 4) (by norm_num) (by norm_num)
          norm_num at this ⊢
          linarith)
    refine le_of_eq_of_le ?_ four
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have e : f (x k) * exp (ε * x k) = R (x k) * chi (x k - ((i : ℝ) - n)) := by
      simp only [hf, hP, hzc]
      rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
    rw [← e]
    push_cast
    ring
  refine (norm_sum_le_of_le I piece).trans ?_
  have tot : ∑ i ∈ I, (2 + |(((i : ℤ) - n : ℤ) : ℝ)|) ^ 6 * exp (-|(((i : ℤ) - n : ℤ) : ℝ)|)
      ≤ S := by
    have inj : Set.InjOn (fun i : ℕ => (i : ℤ) - n) I := fun a _ b _ h => by
      simpa using h
    rw [← Finset.sum_image (f := fun m : ℤ => (2 + |(m : ℝ)|) ^ 6 * exp (-|(m : ℝ)|)) inj]
    exact summable_weights.sum_le_tsum _ fun m _ => by positivity
  have e : ∑ i ∈ I, 4 * π * A i * 2 = 4 * π * (162 * (4 + 5 * K) * exp 1) * 2 * E *
      ∑ i ∈ I, (2 + |(((i : ℤ) - n : ℤ) : ℝ)|) ^ 6 * exp (-|(((i : ℤ) - n : ℤ) : ℝ)|) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp only [hA]; ring
  rw [e]
  have : 0 ≤ 4 + 5 * K := by linarith
  refine (mul_le_mul_of_nonneg_left tot (by positivity)).trans_eq ?_
  ring

/-! ## Estimates (13) and (14) -/

/-- Estimates (13) and (14). -/
lemma exists_estimate13 : ∃ C K : ℝ, 0 ≤ C ∧ 16 ≤ K ∧ ∀ n : ℕ, 1 ≤ n → ∀ p : ℂ[X],
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ φ, ‖ws n p t φ‖ ≤ 1) → ∀ w : ℝ, K * √n ≤ w → ∀ M : Mult w,
    ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ φ,
      ‖ws n (Qpoly M n p) t φ‖ ≤ 1 - M.ρ (n * t) / 2 ∧
      (M.ρ (n * t) ≤ 1 / 2 →
        (1 - M.ρ (n * t)) * ‖ws n p (Tt t (-M.ρ₁ (n * t) / (1 - M.ρ (n * t)))) φ‖
          ≤ ‖ws n (Qpoly M n p) t φ‖ + C * ((n : ℝ) / w ^ 2 * M.ρ (n * t) ^ 2)) := by
  obtain ⟨C, C0, h12⟩ := exists_estimate12
  refine ⟨C + 96, max 16 (C + 1) * 2, by linarith, by
    have := le_max_left (16 : ℝ) (C + 1)
    linarith, ?_⟩
  intro n hn p hp w hw M t ht φ
  have hs := sqrt_n_pos hn
  set K₀ := max 16 (C + 1) with hK0
  have k16 : 16 ≤ K₀ := le_max_left _ _
  have kC : C + 1 ≤ K₀ := le_max_right _ _
  have hw1 : K₀ * √n ≤ w := le_trans (by nlinarith) hw
  have hw16 : 16 * √n ≤ w := le_trans (mul_le_mul_of_nonneg_right k16 hs.le) hw1
  have hw0 : 0 < w := lt_of_lt_of_le (by positivity) hw16
  have hsw : √n ≤ w := le_trans (by linarith) hw16
  set μ := M.ρ (n * t) with hμ
  have μ0 : 0 < μ := M.pos _
  have μ1 : μ ≤ 1 := M.le_one _
  set E := (n : ℝ) / w ^ 2 * μ ^ 2 with hE
  have E0 : 0 ≤ E := by positivity
  have h := h12 n hn p hp w hsw M t ht φ
  rw [← hμ, ← hE] at h
  have hρ1 : |M.ρ₁ (n * t)| ≤ 2 * μ / w := M.bound1 _
  constructor
  · have m := norm_mom_le (φ := φ) hn hp ht.1 ht.2
    have g := hp t ht φ
    have t1 : ‖ws n (Qpoly M n p) t φ‖ ≤ (1 - μ) * 1 + 2 * μ / w * (2 * √n) + C * E := by
      have a := norm_le_norm_add_norm_sub' (ws n (Qpoly M n p) t φ)
        (((1 - μ : ℝ) : ℂ) * ws n p t φ + ((-M.ρ₁ (n * t) : ℝ) : ℂ) * mom n p t φ)
      refine a.trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) h)
      · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sub_nonneg.2 μ1)]
        exact mul_le_mul_of_nonneg_left g (sub_nonneg.2 μ1)
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_neg]
        exact mul_le_mul hρ1 m (norm_nonneg _) (by positivity)
    have q : √n / w ≤ 1 / K₀ := by
      rw [div_le_div_iff₀ hw0 (by linarith)]
      linarith
    have a1 : 2 * μ / w * (2 * √n) ≤ μ / 4 := by
      have e : 2 * μ / w * (2 * √n) = 4 * μ * (√n / w) := by ring
      have q' : √n / w ≤ 1 / 16 := q.trans (one_div_le_one_div_of_le (by norm_num) k16)
      rw [e]
      have := mul_le_mul_of_nonneg_left q' (show 0 ≤ 4 * μ by positivity)
      linarith
    have a2 : C * E ≤ μ / 4 := by
      have e : E = (√n / w) ^ 2 * μ ^ 2 := by
        rw [hE, div_pow, sq_sqrt (Nat.cast_nonneg n)]
      have q2 := pow_le_pow_left₀ (by positivity) q 2
      have μ2 : μ ^ 2 ≤ μ := by nlinarith
      have E1 : E ≤ (1 / K₀) ^ 2 * μ := by
        rw [e]
        exact mul_le_mul q2 μ2 (sq_nonneg _) (sq_nonneg _)
      have c4 : C * (1 / K₀) ^ 2 ≤ 1 / 4 := by
        rw [div_pow, one_pow, mul_one_div, div_le_iff₀ (by positivity)]
        nlinarith
      have := mul_le_mul_of_nonneg_left E1 C0
      have := mul_le_mul_of_nonneg_right c4 μ0.le
      linarith
    linarith
  · intro hhalf
    set a := 1 - μ with ha
    have a0 : 0 < a := by rw [ha]; linarith
    set u := -M.ρ₁ (n * t) / a with hu
    have hau : a * u = -M.ρ₁ (n * t) := by rw [hu]; field_simp
    have hub : |u| ≤ 4 * μ / w := by
      rw [hu, abs_div, abs_neg, abs_of_pos a0, div_le_iff₀ a0]
      refine hρ1.trans ?_
      have : 1 / 2 ≤ a := by rw [ha]; linarith
      have := mul_le_mul_of_nonneg_left this (show 0 ≤ 4 * μ / w by positivity)
      have e : 4 * μ / w * (1 / 2) = 2 * μ / w := by ring
      linarith
    set z : ℂ := -(u : ℂ) * Complex.I with hz
    have hzn : ‖z‖ = |u| := by simp [hz]
    have hzs : ‖z‖ ≤ 1 / √n := by
      rw [hzn]
      refine hub.trans ?_
      rw [div_le_div_iff₀ hw0 hs, one_mul]
      have : 4 * μ * √n ≤ 2 * √n := mul_le_mul_of_nonneg_right (by linarith) hs.le
      linarith
    have tay := norm_taylor_le (φ := φ) hn hp ht.1 ht.2 hzs
    rw [gfun_zero, deriv_gfun_zero, hzn, sq_abs] at tay
    have e1 : z * (Complex.I * mom n p t φ) = (u : ℂ) * mom n p t φ := by
      rw [hz]
      linear_combination (-(u : ℂ) * mom n p t φ) * Complex.I_sq
    rw [e1] at tay
    have low : ‖ws n p (Tt t u) φ‖ ≤ ‖gfun n p t φ z‖ := by
      rw [norm_gfun n p ht.1 ht.2]
      have him : -z.im = u := by simp [hz]
      have hre : z.re = 0 := by simp [hz]
      rw [him, hre, add_zero]
      exact le_mul_of_one_le_left (norm_nonneg _)
        (one_le_exp (Gam_nonneg n ht.1 ht.2 u))
    have main : ‖(a : ℂ) * gfun n p t φ z - ((a : ℂ) * ws n p t φ
        + ((-M.ρ₁ (n * t) : ℝ) : ℂ) * mom n p t φ)‖ ≤ a * (6 * n * u ^ 2) := by
      rw [← hau]
      have e2 : (a : ℂ) * gfun n p t φ z - ((a : ℂ) * ws n p t φ
          + ((a * u : ℝ) : ℂ) * mom n p t φ)
          = (a : ℂ) * (gfun n p t φ z - ws n p t φ - (u : ℂ) * mom n p t φ) := by
        push_cast; ring
      rw [e2, norm_mul, Complex.norm_real, Real.norm_of_nonneg a0.le]
      exact mul_le_mul_of_nonneg_left tay a0.le
    have small : a * (6 * n * u ^ 2) ≤ 96 * E := by
      have u2 := pow_le_pow_left₀ (abs_nonneg _) hub 2
      rw [sq_abs] at u2
      have a1 : a ≤ 1 := by rw [ha]; linarith
      refine (mul_le_of_le_one_left (by positivity) a1).trans ?_
      refine (mul_le_mul_of_nonneg_left u2 (by positivity)).trans_eq ?_
      rw [hE]; ring
    have d1 := norm_sub_le_norm_sub_add_norm_sub ((a : ℂ) * gfun n p t φ z)
      ((a : ℂ) * ws n p t φ + ((-M.ρ₁ (n * t) : ℝ) : ℂ) * mom n p t φ)
      (ws n (Qpoly M n p) t φ)
    rw [norm_sub_rev ((a : ℂ) * ws n p t φ + _)] at d1
    have d2 := norm_le_norm_add_norm_sub' ((a : ℂ) * gfun n p t φ z) (ws n (Qpoly M n p) t φ)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg a0.le] at d2
    have := mul_le_mul_of_nonneg_left low a0.le
    linarith

end SphericalCapDiscrepancy
