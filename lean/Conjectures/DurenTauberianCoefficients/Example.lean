import Conjectures.DurenTauberianCoefficients.Waves
import Conjectures.DurenTauberianCoefficients.Transform

/-!
# The functions `Φ(1/(1-z))/Φ'(1)` belong to the class `S`

This is Lemma 3 of the proof, together with the expansion on the radius.
-/

namespace DurenTauberianCoefficients
open Metric Set Filter
open scoped Topology ComplexConjugate
noncomputable section

variable {σ χ η δ : ℝ} {v : ℂ → ℂ}

/-- The factor `(1+b)/(H+b)`. -/
def damp (b : ℝ) (H : ℂ) : ℂ := (1 + b) / (H + b)

/-- `Φ = q² - q(1)² ((1+b)/(H+b))^m`. -/
def phi (σ χ : ℝ) (v : ℂ → ℂ) (b : ℝ) (m : ℕ) (H : ℂ) : ℂ :=
  qfun σ χ v H ^ 2 - qfun σ χ v 1 ^ 2 * damp b H ^ m

private theorem norm_mul_pow_le (c d : ℂ) (m : ℕ) {B : ℝ} (h : ‖d‖ ≤ B) :
    ‖c * d ^ m‖ ≤ ‖c‖ * B ^ m := by
  rw [norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h m) (norm_nonneg _)

private theorem halfPlane_add (b : ℝ) {H : ℂ} (hH : H ∈ halfPlane) :
    b + 1 / 2 ≤ ‖H + b‖ := by
  refine le_trans ?_ (Complex.re_le_norm _)
  have : 1 / 2 < H.re := hH
  rw [Complex.add_re, Complex.ofReal_re]; linarith

theorem norm_damp_le {b : ℝ} (hb : 0 ≤ b) {H : ℂ} (hH : H ∈ halfPlane) : ‖damp b H‖ ≤ 2 := by
  have h := halfPlane_add b hH
  have h1 : ‖(1 : ℂ) + b‖ = 1 + b := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_of_nonneg (by linarith)]
  rw [damp, norm_div, h1, div_le_iff₀ (by linarith)]
  linarith

private theorem hasDerivAt_damp {b : ℝ} (hb : 0 ≤ b) {H : ℂ} (hH : H ∈ halfPlane) :
    HasDerivAt (damp b) (-(damp b H) / (H + b)) H := by
  have h0 : H + b ≠ 0 := norm_pos_iff.1 (by linarith [halfPlane_add b hH])
  have h := (hasDerivAt_const H ((1 : ℂ) + b)).fun_div ((hasDerivAt_id' H).add_const (b : ℂ)) h0
  refine HasDerivAt.congr_deriv (f := damp b) h ?_
  rw [damp]
  field_simp
  ring

private theorem deriv_damp_pow_le {b : ℝ} (hb : 0 < b) (m : ℕ) (c : ℂ) {H : ℂ}
    (hH : H ∈ halfPlane) :
    DifferentiableAt ℂ (fun H => c * damp b H ^ m) H ∧
      ‖deriv (fun H => c * damp b H ^ m) H‖ ≤ ‖c‖ * (m * 2 ^ m) / b := by
  have h := ((hasDerivAt_damp hb.le hH).fun_pow m).const_mul c
  refine ⟨h.differentiableAt, ?_⟩
  have h1 := norm_damp_le hb.le hH
  have h2 := halfPlane_add b hH
  rw [h.deriv, norm_mul, norm_mul, norm_mul, norm_pow, norm_div, norm_neg, Complex.norm_natCast]
  rcases m with _ | m
  · simp
  · rw [Nat.add_sub_cancel]
    calc _ ≤ ‖c‖ * (((m + 1 : ℕ) : ℝ) * 2 ^ m * (2 / b)) := by
          gcongr; linarith
      _ = _ := by rw [pow_succ]; ring

/-- **Lemma 3.** -/
theorem exists_phi_injOn (ha : Admissible σ χ) (hv : Wave σ η v) (hη : η ≤ 1 / 32)
    (hη2 : 8 * η ^ 2 ≤ Real.sin (Real.pi * σ)) (m : ℕ) :
    ∃ b : ℝ, 0 < b ∧ InjOn (phi σ χ v b m) halfPlane := by
  set c := qfun σ χ v 1 ^ 2 with hc
  set A := ‖c‖ * (m * 2 ^ m) with hA
  have hA0 : 0 ≤ A := by positivity
  have hb : 0 < 128 * A + 128 := by positivity
  refine ⟨128 * A + 128, hb, fun H hH K hK he => ?_⟩
  by_contra hne
  have hD : 0 < ‖H - K‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  have h1 := norm_mean_value convex_halfPlane isOpen_halfPlane
    (g := fun H => c * damp (128 * A + 128) H ^ m)
    (fun w hw => (deriv_damp_pow_le hb m c hw).1.differentiableWithinAt)
    (fun w hw => (deriv_damp_pow_le hb m c hw).2) hH hK
  have h2 : qfun σ χ v H ^ 2 - qfun σ χ v K ^ 2 =
      c * damp (128 * A + 128) H ^ m - c * damp (128 * A + 128) K ^ m := by
    rw [phi, phi] at he
    linear_combination he
  rw [← h2, sq_sub_sq, norm_mul] at h1
  have h3 := qfun_sub_ge ha hv hη hH hK
  have h4 := qfun_add_ge ha hv hη hη2 hH hK
  have h5 : 1 / 64 * (1 / 2 * ‖H - K‖) ≤ A / (128 * A + 128) * ‖H - K‖ :=
    (mul_le_mul h4 h3 (by positivity) (norm_nonneg _)).trans h1
  have h6 : A / (128 * A + 128) < 1 / 128 := by
    rw [div_lt_div_iff₀ hb (by norm_num)]; linarith
  nlinarith

/-! ### The function in the disc -/

theorem inv_mem_halfPlane {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 1 / (1 - z) ∈ halfPlane := by
  have h0 := norm_pos_iff.2 (one_sub_ne_zero hz)
  have h1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have h2 : 0 < Complex.normSq (1 - z) := by rw [Complex.normSq_eq_norm_sq]; positivity
  have h4 : (1 / (1 - z)).re = (1 - z).re / Complex.normSq (1 - z) := by
    rw [one_div (1 - z), Complex.inv_re]
  show 1 / 2 < (1 / (1 - z)).re
  rw [h4, div_lt_div_iff₀ two_pos h2]
  have h3 : z.re * z.re + z.im * z.im < 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq]
    nlinarith [norm_nonneg z]
  rw [Complex.normSq_apply]
  simp
  nlinarith

/-- The unnormalised function `Φ(1/(1-z))`. -/
def pull (σ χ : ℝ) (v : ℂ → ℂ) (b : ℝ) (m : ℕ) (z : ℂ) : ℂ := phi σ χ v b m (1 / (1 - z))

theorem exists_isS (hv : Wave σ η v) {b : ℝ} (hb : 0 < b) {m : ℕ}
    (hinj : InjOn (phi σ χ v b m) halfPlane) :
    ∃ lam : ℂ, lam ≠ 0 ∧ IsS fun z => lam * pull σ χ v b m z := by
  have hb1 : (1 : ℂ) + b ≠ 0 := by exact_mod_cast (by linarith : (0 : ℝ) < 1 + b).ne'
  have hd : DifferentiableOn ℂ (pull σ χ v b m) (ball 0 1) := fun z hz => by
    have h1 := inv_mem_halfPlane hz
    have d1 : DifferentiableAt ℂ (phi σ χ v b m) (1 / (1 - z)) :=
      ((hasDerivAt_qfun hv (halfPlane_re h1)).differentiableAt.pow 2).sub
        (deriv_damp_pow_le hb m _ h1).1
    have d2 : DifferentiableAt ℂ (fun z : ℂ => 1 / (1 - z)) z :=
      (differentiableAt_const _).div (by fun_prop) (one_sub_ne_zero hz)
    exact (d1.comp z d2).differentiableWithinAt
  have hi : InjOn (pull σ χ v b m) (ball 0 1) := fun z hz w hw h => by
    have h1 := hinj (inv_mem_halfPlane hz) (inv_mem_halfPlane hw) h
    rw [one_div, one_div, inv_inj] at h1
    linear_combination -h1
  have hz0 : pull σ χ v b m 0 = 0 := by
    rw [pull, sub_zero, div_one, phi, damp, div_self hb1, one_pow, mul_one, sub_self]
  have hr : deriv (pull σ χ v b m) 0 ≠ 0 :=
    (Grinshpan.Flow.Radial.Loewner.DiskMap.mk hd hi).regular (mem_ball_self one_pos)
  refine ⟨(deriv (pull σ χ v b m) 0)⁻¹, inv_ne_zero hr, hd.const_mul _,
    fun z hz w hw h => hi hz hw (mul_left_cancel₀ (inv_ne_zero hr) h), by simp [hz0], ?_⟩
  rw [deriv_const_mul _ (hd.differentiableAt (isOpen_ball.mem_nhds (mem_ball_self one_pos)))]
  exact inv_mul_cancel₀ hr

/-- The expansion on the radius. -/
theorem radial_rate (ha : Admissible σ χ) (hδ : 0 < δ) (hχ : χ = 1 → 2 * σ = δ)
    {b C : ℝ} (hb : 0 < b) (hC : 0 ≤ C) {m N : ℕ} (hm : δ ≤ m + 2) (hN : δ ≤ N + 1)
    (hvr : ∀ x : ℝ, 1 ≤ x → ‖v x‖ ≤ C * (x ^ N)⁻¹) (lam : ℂ) :
    RadialRate (fun z => lam * pull σ χ v b m z) lam δ := by
  set c := qfun σ χ v 1 ^ 2 with hc
  refine Asymptotics.IsBigO.of_bound (‖lam‖ * ((1 + C) * (3 + C) + ‖c‖ * (1 + b) ^ m)) ?_
  filter_upwards [Ioo_mem_nhdsLT (show (0 : ℝ) < 1 by norm_num)] with r hr
  set s := 1 - r with hs
  have hs0 : 0 < s := by linarith [hr.2]
  have hs1 : s ≤ 1 := by linarith [hr.1]
  set x := 1 / s with hx
  have hx1 : 1 ≤ x := by rw [hx, le_div_iff₀ hs0]; linarith
  have hx0 : 0 < x := by linarith
  have hsx : s * x = 1 := by rw [hx]; field_simp
  have hsxC : (s : ℂ) * x = 1 := by exact_mod_cast hsx
  have hsd : 0 < s ^ δ := Real.rpow_pos_of_pos hs0 _
  have hsd1 : s ^ δ ≤ 1 := Real.rpow_le_one hs0.le hs1 hδ.le
  have hinv : (1 : ℂ) / (1 - r) = x := by rw [hx, hs]; push_cast; rfl
  have hpow {k : ℕ} (hk : δ ≤ k) : s ^ k ≤ s ^ δ := by
    rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_ge hs0 hs1 hk
  -- the two small terms
  have h1 : ‖(s : ℂ) * corr σ χ x‖ ≤ s ^ δ := by
    rw [corr, norm_mul, norm_mul, Complex.norm_cpow_real, Complex.norm_real, Complex.norm_real,
      Complex.norm_real, Real.norm_of_nonneg hs0.le, Real.norm_of_nonneg ha.chi_nonneg,
      Real.norm_of_nonneg hx0.le]
    rcases ha.2 with ⟨-, h⟩ | ⟨-, h⟩
    · rw [h, one_mul, hx, one_div, Real.inv_rpow hs0.le, ← Real.rpow_neg hs0.le,
        ← Real.rpow_one_add' hs0.le (by have := ha.1; linarith), ← hχ h]
      refine le_of_eq ?_; congr 1; ring
    · rw [h]; simpa using hsd.le
  have h2 : ‖(s : ℂ) * (Complex.I * v x)‖ ≤ C * s ^ δ := by
    rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
    calc _ ≤ s * (C * (x ^ N)⁻¹) := mul_le_mul_of_nonneg_left (hvr x hx1) hs0.le
      _ = C * s ^ (N + 1) := by rw [hx, one_div, inv_pow, inv_inv, pow_succ]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hpow (by push_cast; exact hN)) hC
  set u := (s : ℂ) * corr σ χ x + s * (Complex.I * v x) with hu
  have hu1 : ‖u‖ ≤ (1 + C) * s ^ δ := (norm_add_le _ _).trans (by linarith)
  have hu2 : ‖u‖ ≤ 1 + C := hu1.trans (mul_le_of_le_one_right (by linarith) hsd1)
  have h3 : ‖(s : ℂ) ^ 2 * (c * damp b x ^ m)‖ ≤ ‖c‖ * (1 + b) ^ m * s ^ δ := by
    have e : ‖damp b x‖ ≤ (1 + b) * s := by
      rw [damp, show ((1 : ℂ) + b) / (x + b) = (((1 + b) / (x + b) : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
      calc 1 + b = (1 + b) * (s * x) := by rw [hsx, mul_one]
        _ ≤ (1 + b) * (s * (x + b)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) hs0.le) (by linarith)
        _ = _ := by ring
    have e' := norm_mul_pow_le c (damp b x) m e
    have e'' : ‖(s : ℂ) ^ 2‖ = s ^ 2 := by
      rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg hs0.le]
    rw [norm_mul, e'']
    calc _ ≤ s ^ 2 * (‖c‖ * ((1 + b) * s) ^ m) := mul_le_mul_of_nonneg_left e' (by positivity)
      _ = ‖c‖ * (1 + b) ^ m * s ^ (m + 2) := by rw [mul_pow, pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hpow (by push_cast; exact hm)) (by positivity)
  have hmain : (1 - (r : ℂ)) ^ 2 * (lam * pull σ χ v b m r) - lam =
      lam * (u * (2 + u) - s ^ 2 * (c * damp b x ^ m)) := by
    have e1 : (1 : ℂ) - r = s := by rw [hs]; push_cast; rfl
    rw [pull, hinv, phi, qfun, ← hc, e1, hu]
    have e2 : (s : ℂ) ^ 2 * ((x : ℂ) + corr σ χ x + Complex.I * v x) ^ 2 =
        (1 + (s * corr σ χ x + s * (Complex.I * v x))) ^ 2 := by
      rw [← hsxC]; ring
    linear_combination lam * e2
  rw [hmain, norm_mul, Real.norm_of_nonneg hsd.le, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  refine (norm_sub_le _ _).trans ?_
  have h4 : ‖u * (2 + u)‖ ≤ (1 + C) * s ^ δ * (3 + C) := by
    rw [norm_mul]
    refine mul_le_mul hu1 ((norm_add_le _ _).trans ?_) (norm_nonneg _) (by positivity)
    rw [Complex.norm_ofNat]; linarith
  calc _ ≤ (1 + C) * s ^ δ * (3 + C) + ‖c‖ * (1 + b) ^ m * s ^ δ := add_le_add h4 h3
    _ = _ := by ring

/-- The remainder near the circle. -/
theorem remainder_le (ha : Admissible σ χ) (hv : Wave σ η v) (hη : η ≤ 1 / 32) {b : ℝ}
    (hb : 0 ≤ b) (m : ℕ) {H : ℂ} (hH : H ∈ halfPlane) (h1 : 1 ≤ ‖H‖) :
    ‖phi σ χ v b m H - (H ^ 2 - H) - 2 * Complex.I * H * v H‖ ≤
      (7 + ‖qfun σ χ v 1 ^ 2‖ * 2 ^ m) * ‖H‖ ^ (2 - 2 * σ) := by
  set c := qfun σ χ v 1 ^ 2 with hc
  set y := ‖H‖ with hy
  have hy0 : 0 < y := by linarith
  have hσ0 := ha.1
  have hσ1 := ha.le_half
  have hU : ‖corr σ χ H‖ ≤ y ^ (1 - 2 * σ) := by
    rw [corr, norm_mul, Complex.norm_cpow_real, Complex.norm_real, Real.norm_of_nonneg ha.chi_nonneg]
    exact mul_le_of_le_one_left (Real.rpow_nonneg hy0.le _) ha.chi_le_one
  have hV : ‖v H‖ ≤ y ^ (1 - σ) := (hv.bound H (halfPlane_re hH)).trans
    (mul_le_of_le_one_left (Real.rpow_nonneg hy0.le _) (by linarith))
  have mono {a : ℝ} (h : a ≤ 2 - 2 * σ) : y ^ a ≤ y ^ (2 - 2 * σ) :=
    Real.rpow_le_rpow_of_exponent_le h1 h
  have prod {p q : ℂ} {a a' : ℝ} (hp : ‖p‖ ≤ y ^ a) (hq : ‖q‖ ≤ y ^ a') (h : a + a' ≤ 2 - 2 * σ) :
      ‖p * q‖ ≤ y ^ (2 - 2 * σ) := by
    rw [norm_mul]
    refine (mul_le_mul hp hq (norm_nonneg _) (Real.rpow_nonneg hy0.le _)).trans ?_
    rw [← Real.rpow_add hy0]; exact mono h
  have hH1 : ‖H‖ ≤ y ^ (1 : ℝ) := by rw [Real.rpow_one]
  have t1 := prod hH1 hU (by linarith)
  have t2 := prod hU hU (by linarith)
  have t3 := prod hU hV (by linarith)
  have t4 := prod hV hV (by linarith)
  have t5 : ‖H‖ ≤ y ^ (2 - 2 * σ) := hH1.trans (mono (by linarith))
  have t6 : ‖c * damp b H ^ m‖ ≤ ‖c‖ * 2 ^ m * y ^ (2 - 2 * σ) := by
    calc _ ≤ ‖c‖ * 2 ^ m * 1 := by
          rw [mul_one]; exact norm_mul_pow_le c _ m (norm_damp_le hb hH)
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.one_le_rpow h1 (by linarith)) (by positivity)
  have e : phi σ χ v b m H - (H ^ 2 - H) - 2 * Complex.I * H * v H =
      2 * (H * corr σ χ H) + corr σ χ H * corr σ χ H + 2 * (Complex.I * (corr σ χ H * v H)) -
        v H * v H + H - c * damp b H ^ m := by
    rw [phi, qfun, ← hc]
    linear_combination v H ^ 2 * Complex.I_sq
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  refine (add_le_add ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
    (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)) le_rfl))
    le_rfl)) le_rfl).trans ?_
  rw [norm_mul 2 (H * _), norm_mul 2 (Complex.I * _), norm_mul Complex.I, Complex.norm_I,
    Complex.norm_ofNat]
  linarith

end
end DurenTauberianCoefficients
