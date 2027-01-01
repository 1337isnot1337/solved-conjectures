import Conjectures.SphericalCapDiscrepancy.Basic
import Conjectures.SphericalCapDiscrepancy.Multiplier
import Conjectures.SphericalCapDiscrepancy.Cap
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Weighted monomials

`em n k t` is the weighted modulus at area fraction `t` of the monomial of degree `k`
normalised to have maximum one.  This file bounds it above and below and proves that
about `√n` suitably spaced monomials reproduce a multiplier.
-/

namespace SphericalCapDiscrepancy

open Real Polynomial Set

/-- The maximum of `t^{k/2} (1-t)^{(n-k)/2}`, attained at `t = k/n`. -/
noncomputable def Nk (n k : ℕ) : ℝ := √((k : ℝ) / n) ^ k * √(1 - (k : ℝ) / n) ^ (n - k)

/-- The weighted modulus of the normalised monomial. -/
noncomputable def em (n k : ℕ) (t : ℝ) : ℝ := √t ^ k * √(1 - t) ^ (n - k) / Nk n k

/-- The normalised monomial. -/
noncomputable def Emono (n k : ℕ) : ℂ[X] := monomial k (((Nk n k)⁻¹ : ℝ) : ℂ)

variable {n k : ℕ}

lemma frac_mem (hk : k ≤ n) : (k : ℝ) / n ∈ Icc (0 : ℝ) 1 := by
  refine ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hk) (Nat.cast_nonneg n)⟩

lemma Nk_pos (hk : k ≤ n) : 0 < Nk n k := by
  unfold Nk
  refine mul_pos ?_ ?_
  · rcases Nat.eq_zero_or_pos k with h | h
    · simp [h]
    have : 0 < n := lt_of_lt_of_le h hk
    exact pow_pos (sqrt_pos.2 (div_pos (by exact_mod_cast h) (by exact_mod_cast this))) _
  · rcases Nat.eq_zero_or_pos (n - k) with h | h
    · simp [h]
    have hkn : k < n := by omega
    have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    refine pow_pos (sqrt_pos.2 ?_) _
    rw [sub_pos, div_lt_one hn]
    exact_mod_cast hkn

lemma em_nonneg (hk : k ≤ n) (t : ℝ) : 0 ≤ em n k t :=
  div_nonneg (by positivity) (Nk_pos hk).le

lemma norm_ws_monomial (hk : k ≤ n) (c : ℂ) (t φ : ℝ) :
    ‖ws n (monomial k c) t φ‖ = ‖c‖ * (√t ^ k * √(1 - t) ^ (n - k)) := by
  unfold ws
  rw [Finset.sum_eq_single_of_mem k (Finset.mem_range.2 (Nat.lt_succ_of_le hk))]
  · rw [coeff_monomial_same, norm_mul, norm_mul, norm_pow, Complex.norm_exp_ofReal_mul_I,
      one_pow, mul_one, norm_mul, norm_pow, norm_pow, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (sqrt_nonneg _), Real.norm_of_nonneg (sqrt_nonneg _)]
  · intro j _ hj
    rw [coeff_monomial, ite_eq_right (Ne.symm hj), zero_mul, zero_mul]

lemma norm_ws_Emono (hk : k ≤ n) (t φ : ℝ) : ‖ws n (Emono n k) t φ‖ = em n k t := by
  rw [Emono, norm_ws_monomial hk, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.2 (Nk_pos hk).le), em, inv_mul_eq_div]

lemma em_symm (hk : k ≤ n) (t : ℝ) : em n (n - k) (1 - t) = em n k t := by
  rcases Nat.eq_zero_or_pos n with h | hn
  · subst h
    obtain rfl : k = 0 := by omega
    simp [em, Nk]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have e : ((n - k : ℕ) : ℝ) / n = 1 - (k : ℝ) / n := by
    rw [Nat.cast_sub hk, sub_div, div_self hn']
  unfold em Nk
  rw [e, Nat.sub_sub_self hk, sub_sub_cancel, sub_sub_cancel, mul_comm,
    mul_comm (√(1 - (k : ℝ) / n) ^ (n - k))]

lemma sin_arcsin_sqrt {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    sin (arcsin √t) = √t ∧ cos (arcsin √t) = √(1 - t) := by
  have h1 : √t ≤ 1 := sqrt_le_one.2 ht.2
  refine ⟨sin_arcsin (by linarith [sqrt_nonneg t]) h1, ?_⟩
  rw [cos_arcsin, sq_sqrt ht.1]

lemma arcsin_sqrt_mem (t : ℝ) : arcsin √t ∈ Icc (0 : ℝ) (π / 2) :=
  ⟨arcsin_nonneg.2 (sqrt_nonneg _), arcsin_le_pi_div_two _⟩

/-- The angle bound `e_k(t) ≤ cos^n(α - β) ≤ exp (-n (α - β)² / 5)`. -/
lemma em_le_angle (hn : 1 ≤ n) (hk : k ≤ n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    em n k t ≤ exp (-(n * (arcsin √t - arcsin √((k : ℝ) / n)) ^ 2 / 5)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  set r := (k : ℝ) / n with hr
  have hrm := frac_mem hk
  rw [← hr] at hrm
  set α := arcsin √t with hα
  set β := arcsin √r with hβ
  have r1 : 0 ≤ 1 - r := by linarith [hrm.2]
  have amgm := geom_mean_le_arith_mean2_weighted (w₁ := r) (w₂ := 1 - r)
    (p₁ := √t / √r) (p₂ := √(1 - t) / √(1 - r)) hrm.1 r1 (by positivity) (by positivity)
    (by ring)
  have e1 : r * (√t / √r) = √r * √t := by
    rw [mul_div_assoc', mul_comm, mul_div_assoc, div_sqrt, mul_comm]
  have e2 : (1 - r) * (√(1 - t) / √(1 - r)) = √(1 - r) * √(1 - t) := by
    rw [mul_div_assoc', mul_comm, mul_div_assoc, div_sqrt, mul_comm]
  have ecos : √r * √t + √(1 - r) * √(1 - t) = cos (α - β) := by
    rw [cos_sub, (sin_arcsin_sqrt ht).1, (sin_arcsin_sqrt ht).2, (sin_arcsin_sqrt hrm).1,
      (sin_arcsin_sqrt hrm).2]
    ring
  rw [e1, e2, ecos] at amgm
  have hpow := pow_le_pow_left₀ (by positivity) amgm n
  have eL : ((√t / √r) ^ r * (√(1 - t) / √(1 - r)) ^ (1 - r)) ^ n = em n k t := by
    have a1 : r * n = k := by rw [hr]; field_simp
    have a2 : (1 - r) * n = ((n - k : ℕ) : ℝ) := by
      rw [Nat.cast_sub hk, sub_mul, one_mul, a1]
    rw [mul_pow, ← rpow_natCast, ← rpow_mul (by positivity), a1, rpow_natCast,
      ← rpow_natCast ((√(1 - t) / √(1 - r)) ^ (1 - r)), ← rpow_mul (by positivity), a2,
      rpow_natCast, div_pow, div_pow, em, Nk, ← hr, div_mul_div_comm]
  rw [eL] at hpow
  refine hpow.trans ?_
  have hab : |α - β| ≤ π / 2 := by
    have a := arcsin_sqrt_mem t
    have b := arcsin_sqrt_mem r
    rw [← hα] at a
    rw [← hβ] at b
    rw [abs_le]
    constructor <;> linarith [a.1, a.2, b.1, b.2]
  have c0 : 0 ≤ cos (α - β) := cos_nonneg_of_mem_Icc ⟨(abs_le.1 hab).1, (abs_le.1 hab).2⟩
  have c1 := cos_le_one_sub_mul_cos_sq (x := α - β) (by linarith [pi_pos])
  have c2 : cos (α - β) ≤ exp (-(2 / π ^ 2 * (α - β) ^ 2)) :=
    c1.trans (by
      have := add_one_le_exp (-(2 / π ^ 2 * (α - β) ^ 2))
      linarith)
  refine (pow_le_pow_left₀ c0 c2 n).trans ?_
  rw [← exp_nat_mul, exp_le_exp]
  have : 1 / 5 ≤ 2 / π ^ 2 := by
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [pi_lt_d2, pi_pos]
  have := mul_le_mul_of_nonneg_right this (mul_nonneg hn'.le (sq_nonneg (α - β)))
  linarith

lemma abs_sub_le_angle {t r : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) :
    |r - t| ≤ |arcsin √t - arcsin √r| := by
  set α := arcsin √t with hα
  set β := arcsin √r with hβ
  have a : sin α ^ 2 = t := by rw [hα, (sin_arcsin_sqrt ht).1, sq_sqrt ht.1]
  have b : sin β ^ 2 = r := by rw [hβ, (sin_arcsin_sqrt hr).1, sq_sqrt hr.1]
  have e : r - t = sin (β - α) * sin (β + α) := by
    rw [← a, ← b, sin_sub, sin_add]
    linear_combination sin α ^ 2 * sin_sq_add_cos_sq β - sin β ^ 2 * sin_sq_add_cos_sq α
  rw [e, abs_mul, abs_sub_comm α β]
  refine (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans ?_
  exact abs_sin_le_abs

/-- `e_k(t) ≤ exp (-(k - n t)² / (5 n))`. -/
lemma em_le_gauss (hn : 1 ≤ n) (hk : k ≤ n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    em n k t ≤ exp (-(((k : ℝ) - n * t) ^ 2 / (5 * n))) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine (em_le_angle hn hk ht).trans (exp_le_exp.2 (neg_le_neg ?_))
  have h := abs_sub_le_angle ht (frac_mem hk)
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [sq_abs, sq_abs] at h2
  have e : ((k : ℝ) - n * t) ^ 2 / (5 * n) = n * ((k : ℝ) / n - t) ^ 2 / 5 := by field_simp
  rw [e]
  have := mul_le_mul_of_nonneg_left h2 hn'.le
  linarith

/-! ## Lower bounds through the relative entropy -/

/-- `r log (r/t) + (1-r) log ((1-r)/(1-t))`. -/
noncomputable def Ient (r t : ℝ) : ℝ :=
  r * log r - r * log t + (1 - r) * log (1 - r) - (1 - r) * log (1 - t)

lemma em_eq_exp (hn : 1 ≤ n) (hk : k ≤ n) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    em n k t = exp (-(n / 2 * Ient ((k : ℝ) / n) t)) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have t1 : 0 < 1 - t := by linarith [ht.2]
  have hpos : 0 < em n k t :=
    div_pos (mul_pos (pow_pos (sqrt_pos.2 ht.1) _) (pow_pos (sqrt_pos.2 t1) _)) (Nk_pos hk)
  rw [← exp_log hpos]
  congr 1
  set r := (k : ℝ) / n with hr
  have hrm := frac_mem hk
  rw [← hr] at hrm
  have a1 : (k : ℝ) = n * r := by rw [hr]; field_simp
  have a2 : ((n - k : ℕ) : ℝ) = n * (1 - r) := by rw [Nat.cast_sub hk, a1]; ring
  have N := Nk_pos hk
  unfold Nk at N
  rw [← hr] at N
  have f1 := left_ne_zero_of_mul N.ne'
  have f2 := right_ne_zero_of_mul N.ne'
  unfold em Nk
  rw [← hr, log_div (mul_pos (pow_pos (sqrt_pos.2 ht.1) _) (pow_pos (sqrt_pos.2 t1) _)).ne' N.ne',
    log_mul (pow_pos (sqrt_pos.2 ht.1) _).ne' (pow_pos (sqrt_pos.2 t1) _).ne',
    log_mul f1 f2, log_pow, log_pow, log_pow, log_pow, log_sqrt ht.1.le, log_sqrt t1.le,
    log_sqrt hrm.1, log_sqrt (sub_nonneg.2 hrm.2), a1, a2]
  unfold Ient
  ring

lemma mul_log_sub_le {r t : ℝ} (hr : 0 ≤ r) (ht : 0 < t) :
    r * log r - r * log t ≤ r * (r / t - 1) := by
  rcases eq_or_lt_of_le hr with h | h
  · rw [← h]; simp
  rw [← mul_sub, ← log_div h.ne' ht.ne']
  exact mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos h ht)) hr

lemma em_ge_crude (hn : 1 ≤ n) (hk : k ≤ n) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    exp (-(((k : ℝ) - n * t) ^ 2 / (2 * n * (t * (1 - t))))) ≤ em n k t := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have t0 := ht.1
  have t1 : 0 < 1 - t := by linarith [ht.2]
  rw [em_eq_exp hn hk ht, exp_le_exp, neg_le_neg_iff]
  set r := (k : ℝ) / n with hr
  have hrm := frac_mem hk
  rw [← hr] at hrm
  have a := mul_log_sub_le hrm.1 t0
  have b := mul_log_sub_le (r := 1 - r) (sub_nonneg.2 hrm.2) t1
  have h : Ient r t ≤ (r - t) ^ 2 / (t * (1 - t)) := by
    have e : r * (r / t - 1) + (1 - r) * ((1 - r) / (1 - t) - 1) = (r - t) ^ 2 / (t * (1 - t)) := by
      have := t0.ne'
      have := t1.ne'
      field_simp
      ring
    unfold Ient
    linarith
  have e : ((k : ℝ) - n * t) ^ 2 / (2 * n * (t * (1 - t)))
      = n / 2 * ((r - t) ^ 2 / (t * (1 - t))) := by
    rw [hr]
    have := t0.ne'
    have := t1.ne'
    field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left h (by positivity)

lemma hasDerivAt_Ient {t r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun r => Ient r t) (log r - log t - log (1 - r) + log (1 - t)) r := by
  have r1 : 0 < 1 - r := by linarith [hr.2]
  have d0 : HasDerivAt (fun r : ℝ => 1 - r) (-1) r := by
    simpa using (hasDerivAt_id r).const_sub 1
  have a := (hasDerivAt_mul_log hr.1.ne')
  have b := (hasDerivAt_mul_log r1.ne').comp r d0
  have c := (hasDerivAt_id r).mul_const (log t)
  have d := d0.mul_const (log (1 - t))
  refine (((a.sub c).add b).sub d).congr_deriv ?_
  ring

lemma hasDerivAt_Ient' {t r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun r => log r - log t - log (1 - r) + log (1 - t)) (1 / (r * (1 - r))) r := by
  have r1 : 0 < 1 - r := by linarith [hr.2]
  have d0 : HasDerivAt (fun r : ℝ => 1 - r) (-1) r := by
    simpa using (hasDerivAt_id r).const_sub 1
  have a := (((hasDerivAt_log hr.1.ne').sub_const (log t)).sub (d0.log r1.ne')).add_const
    (log (1 - t))
  refine a.congr_deriv ?_
  have := hr.1.ne'
  have := r1.ne'
  field_simp
  ring

/-- A convex or concave comparison of the entropy with a parabola: if `g = ±(I - c (r - t)²)`
has non-negative second derivative on `[a, b] ∋ t` then its minimum is at `t`. -/
lemma min_at_of_deriv2 {f f' f'' : ℝ → ℝ} {a b t x : ℝ} (ht : t ∈ Icc a b) (hx : x ∈ Icc a b)
    (d1 : ∀ y ∈ Icc a b, HasDerivAt f (f' y) y) (d2 : ∀ y ∈ Icc a b, HasDerivAt f' (f'' y) y)
    (h0 : f' t = 0) (h2 : ∀ y ∈ Icc a b, 0 ≤ f'' y) : f t ≤ f x := by
  have conv : ConvexOn ℝ (Icc a b) f :=
    convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
      (fun y hy => (d1 y hy).continuousAt.continuousWithinAt)
      (fun y hy => (d1 y (interior_subset hy)).hasDerivWithinAt)
      (fun y hy => (d2 y (interior_subset hy)).hasDerivWithinAt)
      (fun y hy => h2 y (interior_subset hy))
  rcases lt_trichotomy x t with h | h | h
  · have := conv.slope_le_of_hasDerivAt hx ht h (d1 t ht)
    rw [h0, slope_def_field, div_le_iff₀ (by linarith), zero_mul] at this
    linarith
  · rw [h]
  · have := conv.le_slope_of_hasDerivAt ht hx h (d1 t ht)
    rw [h0, slope_def_field, le_div_iff₀ (by linarith), zero_mul] at this
    linarith

/-- Near the equator, `I(r,t) ≤ 2 (r - t)² / (1 - 4 δ²)`. -/
lemma Ient_le_near {δ r t : ℝ} (hδ : δ < 1 / 2) (hr : |r - 1 / 2| ≤ δ) (ht : |t - 1 / 2| ≤ δ) :
    Ient r t ≤ 2 * (r - t) ^ 2 / (1 - 4 * δ ^ 2) := by
  have δ0 : 0 ≤ δ := (abs_nonneg _).trans hr
  set c := 2 / (1 - 4 * δ ^ 2) with hc
  have den : 0 < 1 - 4 * δ ^ 2 := by nlinarith
  have mem : ∀ y, |y - 1 / 2| ≤ δ → y ∈ Icc (1 / 2 - δ) (1 / 2 + δ) := fun y hy => by
    rw [abs_le] at hy
    constructor <;> linarith [hy.1, hy.2]
  have sub : Icc (1 / 2 - δ) (1 / 2 + δ) ⊆ Ioo (0 : ℝ) 1 := fun y hy =>
    ⟨by linarith [hy.1], by linarith [hy.2]⟩
  have h := min_at_of_deriv2 (f := fun y => c * (y - t) ^ 2 - Ient y t)
    (f' := fun y => 2 * c * (y - t) - (log y - log t - log (1 - y) + log (1 - t)))
    (f'' := fun y => 2 * c - 1 / (y * (1 - y))) (mem t ht) (mem r hr)
    (fun y hy => by
      have a := (((hasDerivAt_id y).sub_const t).pow 2).const_mul c
      refine (a.sub (hasDerivAt_Ient (t := t) (sub hy))).congr_deriv ?_
      simp only [id_eq]; push_cast; ring)
    (fun y hy => by
      have a := ((hasDerivAt_id y).sub_const t).const_mul (2 * c)
      refine (a.sub (hasDerivAt_Ient' (t := t) (sub hy))).congr_deriv ?_
      ring)
    (by ring) (fun y hy => by
      have y0 := (sub hy).1
      have y1 : 0 < 1 - y := by linarith [(sub hy).2]
      have hv : (1 - 4 * δ ^ 2) / 4 ≤ y * (1 - y) := by
        have : |y - 1 / 2| ≤ δ := by
          rw [abs_le]; constructor <;> linarith [hy.1, hy.2]
        have := pow_le_pow_left₀ (abs_nonneg _) this 2
        rw [sq_abs] at this
        nlinarith
      have := one_div_le_one_div_of_le (by positivity) hv
      have e : 1 / ((1 - 4 * δ ^ 2) / 4) = 2 * c := by
        rw [hc, one_div_div]; ring
      rw [e] at this
      linarith)
  have t0 : Ient t t = 0 := by unfold Ient; ring
  have e : 2 * (r - t) ^ 2 / (1 - 4 * δ ^ 2) = c * (r - t) ^ 2 := by rw [hc]; ring
  rw [e]
  simp only [t0, sub_self] at h
  linarith

/-- Concavity of `κ ↦ log e_κ(t)`: on either side of `n t` it drops at least like a parabola. -/
lemma em_ratio_le (hn : 1 ≤ n) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) {a b : ℕ}
    (ha : 0 < a) (ha' : a < n) (hb : 0 < b) (hb' : b < n)
    (hab : (n : ℝ) * t ≤ a ∧ a ≤ b ∨ (a : ℝ) ≤ n * t ∧ b ≤ a) :
    em n b t ≤ em n a t * exp (-((((b : ℝ) - n * t) ^ 2 - ((a : ℝ) - n * t) ^ 2) / n)) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have frac : ∀ m : ℕ, 0 < m → m < n → (m : ℝ) / n ∈ Ioo (0 : ℝ) 1 := fun m h0 h1 =>
    ⟨div_pos (by exact_mod_cast h0) hn', (div_lt_one hn').2 (by exact_mod_cast h1)⟩
  set f : ℝ → ℝ := fun r => Ient r t - 2 * (r - t) ^ 2 with hf
  set f' : ℝ → ℝ := fun r => log r - log t - log (1 - r) + log (1 - t) - 4 * (r - t) with hf'
  have d1 : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt f (f' y) y := fun y hy => by
    have q := (((hasDerivAt_id y).sub_const t).pow 2).const_mul 2
    refine ((hasDerivAt_Ient (t := t) hy).sub q).congr_deriv ?_
    simp only [hf', id_eq]; push_cast; ring
  have d2 : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt f' (1 / (y * (1 - y)) - 4) y := fun y hy => by
    have q := ((hasDerivAt_id y).sub_const t).const_mul 4
    exact ((hasDerivAt_Ient' (t := t) hy).sub q).congr_deriv (by ring)
  have h2 : ∀ y ∈ Ioo (0 : ℝ) 1, 0 ≤ 1 / (y * (1 - y)) - 4 := fun y hy => by
    have y1 : 0 < 1 - y := by linarith [hy.2]
    have := one_div_le_one_div_of_le (mul_pos hy.1 y1)
      (show y * (1 - y) ≤ 1 / 4 by nlinarith [sq_nonneg (y - 1 / 2)])
    norm_num at this ⊢
    linarith
  have f't : f' t = 0 := by simp only [hf']; ring
  have mono : MonotoneOn f' (Ioo (0 : ℝ) 1) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ioo _ _)
      (fun y hy => (d2 y hy).continuousAt.continuousWithinAt)
      (fun y hy => (d2 y (interior_subset hy)).hasDerivWithinAt)
      (fun y hy => h2 y (interior_subset hy))
  have key : f ((a : ℝ) / n) ≤ f ((b : ℝ) / n) := by
    have am := frac a ha ha'
    have bm := frac b hb hb'
    rcases hab with ⟨h1, h3⟩ | ⟨h1, h3⟩
    · have ta : t ≤ (a : ℝ) / n := by rw [le_div_iff₀ hn']; linarith
      have ab : (a : ℝ) / n ≤ (b : ℝ) / n :=
        div_le_div_of_nonneg_right (by exact_mod_cast h3) hn'.le
      have sub : Icc ((a : ℝ) / n) ((b : ℝ) / n) ⊆ Ioo (0 : ℝ) 1 := fun y hy =>
        ⟨lt_of_lt_of_le am.1 hy.1, lt_of_le_of_lt hy.2 bm.2⟩
      refine (monotoneOn_of_hasDerivWithinAt_nonneg (f := f) (f' := f') (convex_Icc _ _)
        (fun y hy => (d1 y (sub hy)).continuousAt.continuousWithinAt)
        (fun y hy => (d1 y (sub (interior_subset hy))).hasDerivWithinAt)
        (fun y hy => ?_)) (left_mem_Icc.2 ab) (right_mem_Icc.2 ab) ab
      have hy' := interior_subset hy
      exact f't ▸ mono ht (sub hy') (ta.trans hy'.1)
    · have ta : (a : ℝ) / n ≤ t := by rw [div_le_iff₀ hn']; linarith
      have ab : (b : ℝ) / n ≤ (a : ℝ) / n :=
        div_le_div_of_nonneg_right (by exact_mod_cast h3) hn'.le
      have sub : Icc ((b : ℝ) / n) ((a : ℝ) / n) ⊆ Ioo (0 : ℝ) 1 := fun y hy =>
        ⟨lt_of_lt_of_le bm.1 hy.1, lt_of_le_of_lt hy.2 am.2⟩
      refine (antitoneOn_of_hasDerivWithinAt_nonpos (f := f) (f' := f') (convex_Icc _ _)
        (fun y hy => (d1 y (sub hy)).continuousAt.continuousWithinAt)
        (fun y hy => (d1 y (sub (interior_subset hy))).hasDerivWithinAt)
        (fun y hy => ?_)) (left_mem_Icc.2 ab) (right_mem_Icc.2 ab) ab
      have hy' := interior_subset hy
      exact f't ▸ mono (sub hy') ht (hy'.2.trans ta)
  rw [em_eq_exp hn hb'.le ht, em_eq_exp hn ha'.le ht, ← exp_add, exp_le_exp]
  simp only [hf] at key
  have e : (((b : ℝ) - n * t) ^ 2 - ((a : ℝ) - n * t) ^ 2) / n
      = n / 2 * (2 * ((b : ℝ) / n - t) ^ 2 - 2 * ((a : ℝ) / n - t) ^ 2) := by
    field_simp
  rw [e]
  have := mul_le_mul_of_nonneg_left key (show (0 : ℝ) ≤ n / 2 by positivity)
  linarith

/-! ## The grid -/

/-- The number of grid steps, `⌈√n⌉`. -/
noncomputable def gridm (n : ℕ) : ℕ := ⌈√(n : ℝ)⌉₊

/-- The grid degree `k_i`, a nearest integer to `n sin² (i π / (2 m))`. -/
noncomputable def gridk (n i : ℕ) : ℕ := ⌊(n : ℝ) * sin (i * π / (2 * gridm n)) ^ 2 + 1 / 2⌋₊

lemma gridk_le (n i : ℕ) : gridk n i ≤ n := by
  unfold gridk
  refine Nat.le_of_lt_succ ((Nat.floor_lt (by positivity)).2 ?_)
  have := sin_sq_le_one (i * π / (2 * gridm n))
  have := mul_le_of_le_one_right (Nat.cast_nonneg (α := ℝ) n) this
  push_cast
  linarith

lemma gridk_near (n i : ℕ) :
    |(gridk n i : ℝ) - n * sin (i * π / (2 * gridm n)) ^ 2| ≤ 1 / 2 := by
  unfold gridk
  set x := (n : ℝ) * sin (i * π / (2 * gridm n)) ^ 2 with hx
  have x0 : 0 ≤ x := by positivity
  have a := Nat.floor_le (show 0 ≤ x + 1 / 2 by positivity)
  have b := Nat.lt_floor_add_one (x + 1 / 2)
  rw [abs_le]
  constructor <;> linarith

lemma sum_exp_abs_le (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    ∑ i ∈ Finset.range m, exp (-(3 / 4 * |(i : ℝ) - x|)) ≤ 4 := by
  have half : ∀ (j : ℕ) (y : ℝ), (j : ℝ) ≤ y → exp (-(3 / 4 * y)) ≤ (1 / 2 : ℝ) ^ j := by
    intro j y h
    have e : exp (-(3 / 4 : ℝ)) ≤ 1 / 2 := by
      rw [exp_neg]
      have h1 := quadratic_le_exp_of_nonneg (show (0 : ℝ) ≤ 3 / 4 by norm_num)
      rw [inv_le_comm₀ (exp_pos _) (by norm_num)]
      norm_num at h1 ⊢
      linarith
    calc exp (-(3 / 4 * y)) ≤ exp ((j : ℝ) * -(3 / 4)) := by
          rw [exp_le_exp]; linarith
      _ = exp (-(3 / 4)) ^ j := exp_nat_mul _ _
      _ ≤ (1 / 2) ^ j := pow_le_pow_left₀ (exp_pos _).le e j
  set f := ⌊x⌋₊ with hf
  have f1 : (f : ℝ) ≤ x := Nat.floor_le hx
  have f2 : x < f + 1 := Nat.lt_floor_add_one x
  have geo : ∀ (s : Finset ℕ) (g : ℕ → ℕ), Set.InjOn g s →
      ∑ i ∈ s, (1 / 2 : ℝ) ^ g i ≤ 2 := by
    intro s g hg
    rw [← Finset.sum_image (f := fun j => (1 / 2 : ℝ) ^ j) hg]
    exact summable_geometric_two.sum_le_tsum _ (fun _ _ => by positivity)
      |>.trans_eq tsum_geometric_two
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range m) (fun i => i ≤ f)]
  have A : ∑ i ∈ (Finset.range m).filter (fun i => i ≤ f), exp (-(3 / 4 * |(i : ℝ) - x|)) ≤ 2 := by
    refine le_trans (Finset.sum_le_sum (g := fun i => (1 / 2 : ℝ) ^ (f - i)) fun i hi => ?_)
      (geo _ _ fun a ha b hb h => ?_)
    · have h := (Finset.mem_filter.1 hi).2
      refine half _ _ ?_
      have h' : (i : ℝ) ≤ f := by exact_mod_cast h
      rw [Nat.cast_sub h, abs_sub_comm, abs_of_nonneg (by linarith)]
      linarith
    · have a' := (Finset.mem_filter.1 ha).2
      have b' := (Finset.mem_filter.1 hb).2
      omega
  have B : ∑ i ∈ (Finset.range m).filter (fun i => ¬i ≤ f), exp (-(3 / 4 * |(i : ℝ) - x|)) ≤ 2 := by
    refine le_trans (Finset.sum_le_sum (g := fun i => (1 / 2 : ℝ) ^ (i - (f + 1))) fun i hi => ?_)
      (geo _ _ fun a ha b hb h => ?_)
    · have h := (Finset.mem_filter.1 hi).2
      have h1 : f + 1 ≤ i := by omega
      refine half _ _ ?_
      have h' : (f : ℝ) + 1 ≤ i := by exact_mod_cast h1
      rw [Nat.cast_sub h1, abs_of_nonneg (by linarith)]
      push_cast
      linarith
    · have a' := (Finset.mem_filter.1 ha).2
      have b' := (Finset.mem_filter.1 hb).2
      omega
  linarith

lemma abs_angle_sub_le {β γ : ℝ} (hβ : β ∈ Icc (0 : ℝ) (π / 2)) (hγ : γ ∈ Icc (0 : ℝ) (π / 2)) :
    sin |β - γ| ^ 2 ≤ |sin β ^ 2 - sin γ ^ 2| := by
  have key : ∀ β γ : ℝ, β ∈ Icc (0 : ℝ) (π / 2) → γ ∈ Icc (0 : ℝ) (π / 2) → γ ≤ β →
      sin (β - γ) ^ 2 ≤ sin β ^ 2 - sin γ ^ 2 := by
    intro β γ hβ hγ h
    have e : sin β ^ 2 - sin γ ^ 2 = sin (β - γ) * sin (β + γ) := by
      rw [sin_sub, sin_add]
      linear_combination sin γ ^ 2 * sin_sq_add_cos_sq β - sin β ^ 2 * sin_sq_add_cos_sq γ
    have s0 : 0 ≤ sin (β - γ) :=
      sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [hβ.2, hγ.1, pi_pos])
    have s1 : sin (β - γ) ≤ sin (β + γ) := by
      have d : sin (β + γ) - sin (β - γ) = 2 * cos β * sin γ := by
        rw [sin_add, sin_sub]; ring
      have c0 : 0 ≤ cos β := cos_nonneg_of_mem_Icc ⟨by linarith [hβ.1, pi_pos], hβ.2⟩
      have g0 : 0 ≤ sin γ := sin_nonneg_of_nonneg_of_le_pi hγ.1 (by linarith [hγ.2, pi_pos])
      have := mul_nonneg c0 g0
      linarith
    rw [e, sq]
    exact mul_le_mul_of_nonneg_left s1 s0
  rcases le_total γ β with h | h
  · rw [abs_of_nonneg (sub_nonneg.2 h)]
    exact (key β γ hβ hγ h).trans (le_abs_self _)
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 h), abs_sub_comm]
    exact (key γ β hγ hβ h).trans (le_abs_self _)

lemma sqrt_le_gridm (n : ℕ) : √(n : ℝ) ≤ gridm n := Nat.le_ceil _

lemma gridm_le (hn : 1 ≤ n) : (gridm n : ℝ) ≤ 2 * √n := by
  have h1 : (1 : ℝ) ≤ √n := one_le_sqrt.2 (by exact_mod_cast hn)
  have := Nat.ceil_lt_add_one (sqrt_nonneg (n : ℝ))
  unfold gridm
  linarith

/-- The first half of (18). -/
lemma sum_grid_le (hn : 1 ≤ n) {w : ℝ} (hw : √n ≤ w) (M : Mult w) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ∑ i ∈ Finset.range (gridm n + 1), M.ρ (gridk n i) * em n (gridk n i) t
      ≤ 12 * exp 14 * M.ρ (n * t) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := sqrt_pos.2 hn'
  have hsq : √(n : ℝ) * √n = n := mul_self_sqrt hn'.le
  have hw0 : 0 < w := lt_of_lt_of_le hs hw
  have hm0 : (0 : ℝ) < gridm n := lt_of_lt_of_le hs (sqrt_le_gridm n)
  set α := arcsin √t with hα
  set δ : ℝ := √n * π / (2 * gridm n) with hδ
  have δ34 : 3 / 4 ≤ δ := by
    rw [hδ, le_div_iff₀ (by positivity)]
    have a := gridm_le hn
    have b := pi_gt_three
    have := mul_le_mul_of_nonneg_left b.le hs.le
    linarith
  have δ0 : 0 < δ := by linarith
  set x := √n * α / δ with hx
  have x0 : 0 ≤ x := by
    have := (arcsin_sqrt_mem t).1
    rw [← hα] at this
    positivity
  have each : ∀ i ∈ Finset.range (gridm n + 1),
      M.ρ (gridk n i) * em n (gridk n i) t
        ≤ 3 * exp 14 * M.ρ (n * t) * exp (-(3 / 4 * |(i : ℝ) - x|)) := by
    intro i hi
    have him : i ≤ gridm n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
    set k := gridk n i with hk
    have hkn : k ≤ n := gridk_le n i
    set r := (k : ℝ) / n with hr
    have hrm := frac_mem hkn
    rw [← hr] at hrm
    set β := arcsin √r with hβ
    set y := √n * (β - α) with hy
    have ek : (k : ℝ) = n * r := by rw [hr]; field_simp
    have d1 : |(k : ℝ) - n * t| / w ≤ |y| := by
      have a := abs_sub_le_angle ht hrm
      rw [← hα, ← hβ, abs_sub_comm α] at a
      rw [div_le_iff₀ hw0, ek, ← mul_sub, abs_mul, abs_of_pos hn', hy, abs_mul, abs_of_pos hs]
      refine (mul_le_mul_of_nonneg_left a hn'.le).trans ?_
      have := mul_le_mul_of_nonneg_left hw (mul_nonneg hs.le (abs_nonneg (β - α)))
      have e : (n : ℝ) * |β - α| = √n * |β - α| * √n := by
        linear_combination -|β - α| * hsq
      linarith
    have gr := M.growth k (n * t)
    have e2 : em n k t ≤ exp (-(y ^ 2 / 5)) := by
      refine (em_le_angle hn hkn ht).trans_eq ?_
      congr 1
      rw [hy, mul_pow, sq_sqrt hn'.le, ← hr, ← hα, ← hβ]
      ring
    -- grid angle
    set γ := (i : ℝ) * π / (2 * gridm n) with hγ
    have γm : γ ∈ Icc (0 : ℝ) (π / 2) := by
      refine ⟨by positivity, ?_⟩
      rw [hγ, div_le_iff₀ (by positivity)]
      have : (i : ℝ) ≤ gridm n := by exact_mod_cast him
      have := mul_le_mul_of_nonneg_right this pi_pos.le
      linarith
    have βm := arcsin_sqrt_mem r
    rw [← hβ] at βm
    have bg : |β - γ| ≤ 2 / √n := by
      have a := abs_angle_sub_le βm γm
      have eβ : sin β ^ 2 = r := by rw [hβ, (sin_arcsin_sqrt hrm).1, sq_sqrt hrm.1]
      have near := gridk_near n i
      rw [← hk, ← hγ] at near
      have b : |sin β ^ 2 - sin γ ^ 2| ≤ 1 / (2 * n) := by
        rw [eβ, le_div_iff₀ (by positivity)]
        rw [ek, ← mul_sub, abs_mul, abs_of_pos hn'] at near
        linarith
      have dle : |β - γ| ≤ π / 2 := by
        rw [abs_le]
        constructor <;> linarith [βm.1, βm.2, γm.1, γm.2]
      have j := mul_le_sin (abs_nonneg (β - γ)) dle
      have j2 := pow_le_pow_left₀ (by positivity) j 2
      have c := j2.trans (a.trans b)
      rw [le_div_iff₀ hs]
      have c' : (|β - γ| * √n) ^ 2 ≤ π ^ 2 / 8 := by
        rw [mul_pow, sq_sqrt hn'.le]
        rw [mul_pow, div_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at c
        have := mul_le_mul_of_nonneg_left c hn'.le
        have e : (n : ℝ) * (1 / (2 * n) * π ^ 2) = π ^ 2 / 2 := by field_simp
        rw [e] at this
        linarith
      have : π ^ 2 / 8 ≤ 2 ^ 2 := by nlinarith [pi_lt_d2, pi_pos]
      exact (sq_le_sq₀ (by positivity) (by norm_num)).1 (c'.trans this)
    have yi : δ * |(i : ℝ) - x| - 2 ≤ |y| := by
      have e : √n * (γ - α) = δ * ((i : ℝ) - x) := by
        rw [hx, mul_sub δ, mul_div_cancel₀ _ δ0.ne', hγ, hδ]; ring
      have a : |√n * (γ - α)| ≤ |y| + |√n * (β - γ)| := by
        have : √n * (γ - α) = y - √n * (β - γ) := by rw [hy]; ring
        rw [this]
        exact abs_sub _ _
      have b : |√n * (β - γ)| ≤ 2 := by
        rw [abs_mul, abs_of_pos hs]
        rw [le_div_iff₀ hs] at bg
        linarith
      rw [e, abs_mul, abs_of_pos δ0] at a
      linarith
    have gauss : (1 + |y|) ^ 2 * exp (-(y ^ 2 / 5)) ≤ exp 12 * exp (-|y|) := by
      have a : (1 + |y|) ^ 2 ≤ exp (2 * |y|) := by
        have := add_one_le_exp |y|
        have h := pow_le_pow_left₀ (by positivity) (show 1 + |y| ≤ exp |y| by linarith) 2
        rw [← exp_nat_mul] at h
        exact_mod_cast h
      refine (mul_le_mul_of_nonneg_right a (exp_pos _).le).trans ?_
      rw [← exp_add, ← exp_add, exp_le_exp, ← sq_abs y]
      nlinarith [sq_nonneg (|y| - 15 / 2)]
    have dec : exp (-|y|) ≤ exp 2 * exp (-(3 / 4 * |(i : ℝ) - x|)) := by
      rw [← exp_add, exp_le_exp]
      have := mul_le_mul_of_nonneg_right δ34 (abs_nonneg ((i : ℝ) - x))
      linarith
    have gr' : M.ρ k ≤ 3 * M.ρ (n * t) * (1 + |y|) ^ 2 :=
      gr.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2)
        (mul_nonneg (by norm_num) (M.pos _).le))
    have ρ0 := M.pos (n * t)
    calc M.ρ k * em n k t ≤ (3 * M.ρ (n * t) * (1 + |y|) ^ 2) * exp (-(y ^ 2 / 5)) :=
          mul_le_mul gr' e2 (em_nonneg hkn t) (by positivity)
      _ = 3 * M.ρ (n * t) * ((1 + |y|) ^ 2 * exp (-(y ^ 2 / 5))) := by ring
      _ ≤ 3 * M.ρ (n * t) * (exp 12 * (exp 2 * exp (-(3 / 4 * |(i : ℝ) - x|)))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact gauss.trans (mul_le_mul_of_nonneg_left dec (exp_pos _).le)
      _ = 3 * exp 14 * M.ρ (n * t) * exp (-(3 / 4 * |(i : ℝ) - x|)) := by
          rw [show (14 : ℝ) = 12 + 2 by norm_num, exp_add]; ring
  refine (Finset.sum_le_sum each).trans ?_
  rw [← Finset.mul_sum]
  have ρ0 := M.pos (n * t)
  refine (mul_le_mul_of_nonneg_left (sum_exp_abs_le _ x0) (by positivity)).trans_eq ?_
  ring

/-- The second half of (18): some grid monomial near `n t` is as large as the multiplier. -/
lemma exists_grid_ge (hn : 1 ≤ n) {w : ℝ} (hw : √n ≤ w) (M : Mult w) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ i ∈ Finset.range (gridm n + 1), |(gridk n i : ℝ) - n * t| ≤ 4 * √n ∧
      M.ρ (n * t) ≤ 75 * exp 5 * (M.ρ (gridk n i) * em n (gridk n i) t) := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hs : 0 < √(n : ℝ) := sqrt_pos.2 hn'
  have hs1 : 1 ≤ √(n : ℝ) := one_le_sqrt.2 hn1
  have hsq : √(n : ℝ) * √n = n := mul_self_sqrt hn'.le
  have hw0 : 0 < w := lt_of_lt_of_le hs hw
  have hm0 : (0 : ℝ) < gridm n := lt_of_lt_of_le hs (sqrt_le_gridm n)
  -- it suffices to find a near index with a large monomial
  have finish : ∀ i ∈ Finset.range (gridm n + 1), |(gridk n i : ℝ) - n * t| ≤ 4 * √n →
      exp (-5) ≤ em n (gridk n i) t →
      ∃ i ∈ Finset.range (gridm n + 1), |(gridk n i : ℝ) - n * t| ≤ 4 * √n ∧
        M.ρ (n * t) ≤ 75 * exp 5 * (M.ρ (gridk n i) * em n (gridk n i) t) := by
    intro i hi near big
    refine ⟨i, hi, near, ?_⟩
    have gr := M.growth (n * t) (gridk n i)
    have q : |n * t - gridk n i| / w ≤ 4 := by
      rw [abs_sub_comm, div_le_iff₀ hw0]
      linarith
    have gr' : M.ρ (n * t) ≤ 75 * M.ρ (gridk n i) := by
      refine gr.trans ?_
      have := pow_le_pow_left₀ (by positivity) (show 1 + |n * t - gridk n i| / w ≤ 5 by linarith) 2
      refine (mul_le_mul_of_nonneg_left this (mul_nonneg (by norm_num) (M.pos _).le)).trans_eq ?_
      ring
    refine gr'.trans ?_
    have ρ0 := M.pos (gridk n i)
    have e : (1 : ℝ) ≤ exp 5 * em n (gridk n i) t := by
      have := mul_le_mul_of_nonneg_left big (exp_pos 5).le
      rwa [← exp_add, add_neg_cancel, exp_zero] at this
    have := mul_le_mul_of_nonneg_left e (show 0 ≤ 75 * M.ρ (gridk n i) by positivity)
    linarith
  have zero_mem : 0 ∈ Finset.range (gridm n + 1) := by simp
  have top_mem : gridm n ∈ Finset.range (gridm n + 1) := by simp
  have k0 : gridk n 0 = 0 := by
    unfold gridk
    rw [Nat.floor_eq_zero]
    norm_num
  have ktop : gridk n (gridm n) = n := by
    unfold gridk
    have : (gridm n : ℝ) * π / (2 * gridm n) = π / 2 := by
      have := hm0.ne'
      field_simp
    rw [this, sin_pi_div_two, one_pow, mul_one, Nat.floor_eq_iff (by positivity)]
    constructor <;> linarith
  by_cases hv : 1 / (n : ℝ) ≤ t * (1 - t)
  · have vpos : 0 < t * (1 - t) := lt_of_lt_of_le (by positivity) hv
    have tI : t ∈ Ioo (0 : ℝ) 1 := by
      refine ⟨lt_of_le_of_ne ht.1 fun h => ?_, lt_of_le_of_ne ht.2 fun h => ?_⟩
      · rw [← h] at vpos; simp at vpos
      · rw [h] at vpos; simp at vpos
    set α := arcsin √t with hα
    have αm := arcsin_sqrt_mem t
    rw [← hα] at αm
    set h := π / (2 * gridm n) with hh
    have h0 : 0 < h := by positivity
    set i := ⌊α / h + 1 / 2⌋₊ with hi
    have a0 : 0 ≤ α / h := div_nonneg αm.1 h0.le
    have fl1 := Nat.floor_le (show 0 ≤ α / h + 1 / 2 by positivity)
    have fl2 := Nat.lt_floor_add_one (α / h + 1 / 2)
    rw [← hi] at fl1 fl2
    have im : i ≤ gridm n := by
      have a : α / h ≤ gridm n := by
        rw [div_le_iff₀ h0]
        have : (gridm n : ℝ) * h = π / 2 := by
          have := hm0.ne'
          rw [hh]; field_simp
        linarith [αm.2]
      have : (i : ℝ) < gridm n + 1 := by linarith
      exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast this)
    set γ := (i : ℝ) * π / (2 * gridm n) with hγ
    have eγ : γ = i * h := by rw [hγ, hh]; ring
    set d := π / 4 / √n with hd
    have gα : |γ - α| ≤ d := by
      have a : |(i : ℝ) - α / h| ≤ 1 / 2 := by
        rw [abs_le]; constructor <;> linarith
      have e : γ - α = h * (i - α / h) := by
        rw [eγ, mul_sub, mul_div_cancel₀ _ h0.ne']; ring
      rw [e, abs_mul, abs_of_pos h0]
      refine (mul_le_mul_of_nonneg_left a h0.le).trans ?_
      rw [hh, hd]
      have := sqrt_le_gridm n
      have e2 : π / (2 * gridm n) * (1 / 2) = π / 4 / gridm n := by ring
      rw [e2]
      exact div_le_div_of_nonneg_left (by positivity) hs this
    have d0 : 0 ≤ d := by positivity
    set v := √(t * (1 - t)) with hvd
    have vv : v * v = t * (1 - t) := mul_self_sqrt vpos.le
    have sv : 1 ≤ √n * v := by
      rw [hvd, ← sqrt_mul hn'.le, one_le_sqrt]
      rw [div_le_iff₀ hn'] at hv
      linarith
    have s2 : |sin (γ + α)| ≤ 2 * v + d := by
      have e : γ + α = 2 * α + (γ - α) := by ring
      have s2α : sin (2 * α) = 2 * v := by
        rw [sin_two_mul, hα, (sin_arcsin_sqrt ht).1, (sin_arcsin_sqrt ht).2, hvd,
          sqrt_mul ht.1]
        ring
      have v0 : 0 ≤ v := sqrt_nonneg _
      rw [e, sin_add]
      refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [abs_mul, s2α, abs_of_nonneg (by linarith : 0 ≤ 2 * v)]
        exact mul_le_of_le_one_right (by linarith) (abs_cos_le_one _)
      · rw [abs_mul]
        exact (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _)).trans
          (abs_sin_le_abs.trans gα)
    have diff : |sin γ ^ 2 - t| ≤ d * (2 * v + d) := by
      have a : sin α ^ 2 = t := by rw [hα, (sin_arcsin_sqrt ht).1, sq_sqrt ht.1]
      have e : sin γ ^ 2 - t = sin (γ - α) * sin (γ + α) := by
        rw [← a, sin_sub, sin_add]
        linear_combination sin α ^ 2 * sin_sq_add_cos_sq γ - sin γ ^ 2 * sin_sq_add_cos_sq α
      rw [e, abs_mul]
      exact mul_le_mul (abs_sin_le_abs.trans gα) s2 (abs_nonneg _) d0
    have near3 : |(gridk n i : ℝ) - n * t| ≤ 3 * (√n * v) := by
      have a := gridk_near n i
      rw [← hγ] at a
      have b : |(n : ℝ) * sin γ ^ 2 - n * t| ≤ n * (d * (2 * v + d)) := by
        rw [← mul_sub, abs_mul, abs_of_pos hn']
        exact mul_le_mul_of_nonneg_left diff hn'.le
      have e : (n : ℝ) * (d * (2 * v + d)) = π / 2 * (√n * v) + π ^ 2 / 16 := by
        have e1 : (n : ℝ) * d = √n * (π / 4) := by
          rw [hd]
          have := hs.ne'
          field_simp
          rw [sq_sqrt hn'.le]
        have e2 : √(n : ℝ) * d = π / 4 := by
          rw [hd]; exact mul_div_cancel₀ _ hs.ne'
        calc (n : ℝ) * (d * (2 * v + d)) = (n * d) * (2 * v) + (n * d) * d := by ring
          _ = √n * (π / 4) * (2 * v) + (π / 4) * (√n * d) := by rw [e1]; ring
          _ = π / 2 * (√n * v) + π ^ 2 / 16 := by rw [e2]; ring
      have tri := abs_sub_le ((gridk n i : ℝ)) (n * sin γ ^ 2) (n * t)
      have p1 := pi_lt_d2
      have p0 := pi_pos
      have p2 : π ^ 2 / 16 ≤ 63 / 100 := by nlinarith
      have p3 : π / 2 * (√n * v) ≤ 8 / 5 * (√n * v) :=
        mul_le_mul_of_nonneg_right (by linarith) (by linarith)
      linarith
    refine finish i (Finset.mem_range.2 (Nat.lt_succ_of_le im)) ?_ ?_
    · refine near3.trans ?_
      have : v ≤ 1 / 2 := by
        rw [hvd, sqrt_le_left (by norm_num)]
        nlinarith [sq_nonneg (t - 1 / 2)]
      have := mul_le_mul_of_nonneg_left this hs.le
      linarith
    · refine le_trans ?_ (em_ge_crude hn (gridk_le n i) tI)
      rw [exp_le_exp, neg_le_neg_iff, div_le_iff₀ (mul_pos (by positivity) vpos)]
      have a := pow_le_pow_left₀ (abs_nonneg _) near3 2
      rw [sq_abs, mul_pow, mul_pow, sq_sqrt hn'.le, sq v, vv] at a
      have := mul_pos hn' vpos
      linarith
  · rw [not_le] at hv
    have small : ∀ s ∈ Icc (0 : ℝ) 1, s ≤ 1 / 2 → s * (1 - s) < 1 / n →
        (n : ℝ) * s ≤ 2 ∧ exp (-5) ≤ em n 0 s := by
      intro s hs' h12 hv'
      have a : s / 2 ≤ s * (1 - s) := by
        have := mul_le_mul_of_nonneg_left (show 1 / 2 ≤ 1 - s by linarith) hs'.1
        linarith
      have ns : (n : ℝ) * s ≤ 2 := by
        have := mul_lt_mul_of_pos_left (lt_of_le_of_lt a hv') hn'
        rw [mul_one_div_cancel hn'.ne'] at this
        linarith
      refine ⟨ns, ?_⟩
      rcases eq_or_lt_of_le hs'.1 with h | h
      · have : em n 0 s = 1 := by rw [← h]; simp [em, Nk]
        rw [this]
        exact exp_le_one_iff.2 (by norm_num)
      have sI : s ∈ Ioo (0 : ℝ) 1 := ⟨h, by linarith⟩
      refine le_trans ?_ (em_ge_crude hn (Nat.zero_le n) sI)
      have s1 : 0 < 1 - s := by linarith
      rw [exp_le_exp, neg_le_neg_iff, div_le_iff₀ (mul_pos (by positivity) (mul_pos h s1))]
      rw [Nat.cast_zero, zero_sub, neg_sq]
      have := mul_le_mul_of_nonneg_left (show (n : ℝ) * s ≤ 10 * (1 - s) by linarith)
        (show 0 ≤ (n : ℝ) * s by positivity)
      linarith
    rcases le_total t (1 / 2) with h12 | h12
    · obtain ⟨ns, big⟩ := small t ht h12 hv
      refine finish 0 zero_mem ?_ (by rw [k0]; exact big)
      rw [k0, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (mul_nonneg hn'.le ht.1)]
      linarith
    · have ht' : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
      obtain ⟨ns, big⟩ := small (1 - t) ht' (by linarith)
          (by rw [sub_sub_cancel, mul_comm]; exact hv)
      have e : em n n t = em n 0 (1 - t) := by
        have := em_symm (n := n) (k := n) le_rfl t
        rw [Nat.sub_self] at this
        exact this.symm
      refine finish _ top_mem ?_ (by rw [ktop, e]; exact big)
      have : (n : ℝ) - n * t = n * (1 - t) := by ring
      rw [ktop, this, abs_of_nonneg (mul_nonneg hn'.le ht'.1)]
      linarith

end SphericalCapDiscrepancy
