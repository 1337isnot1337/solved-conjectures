import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Gamma.Digamma
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Partial fractions of the digamma function

For `Re s > -1/2` the series `ψ(1+s) = -γ + ∑_{n ≥ 1} (1/n - 1/(n+s))` and
`ψ'(1+s) = ∑_{n ≥ 1} 1/(n+s)²` are derived from Gauss's limit formula for `Γ`. They give
equations (12)–(13) of the written proof, with the tail bounds (14)–(15), and the estimate
`Re ψ(3/2 + iy) = o(|y|)`.
-/

namespace ChaudharyKhmiriMazhouda

open Complex Filter Topology Set

/-- The half plane `Re s > -1/2` cut to a disk. -/
def dom (B : ℝ) : Set ℂ := {s | -1 / 2 < s.re} ∩ Metric.ball 0 B

lemma isOpen_dom (B : ℝ) : IsOpen (dom B) :=
  (isOpen_lt continuous_const continuous_re).inter Metric.isOpen_ball

lemma isPreconnected_dom (B : ℝ) : IsPreconnected (dom B) :=
  ((convex_halfSpace_re_gt _).inter (convex_ball _ _)).isPreconnected

lemma half_le_norm {s : ℂ} (hs : -1 / 2 < s.re) (k : ℕ) :
    ((k : ℝ) + 1) / 2 ≤ ‖(k : ℂ) + 1 + s‖ := by
  refine le_trans ?_ (re_le_norm _)
  simp only [add_re, natCast_re, one_re]
  have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  linarith

lemma add_ne_zero' {s : ℂ} (hs : -1 / 2 < s.re) (k : ℕ) : (k : ℂ) + 1 + s ≠ 0 := by
  have := half_le_norm hs k
  have h : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [← norm_pos_iff]; linarith

/-- One factor of the logarithm of Gauss's product. -/
noncomputable def phi (k : ℕ) (s : ℂ) : ℂ :=
  s * (Real.log (1 + 1 / ((k : ℝ) + 1)) : ℝ) - log (1 + s / ((k : ℂ) + 1))

lemma cast_ne (k : ℕ) : (k : ℂ) + 1 ≠ 0 := Nat.cast_add_one_ne_zero k

lemma slit {s : ℂ} (hs : -1 / 2 < s.re) (k : ℕ) : 1 + s / ((k : ℂ) + 1) ∈ slitPlane := by
  left
  have e : s / ((k : ℂ) + 1) = s / (((k : ℝ) + 1 : ℝ) : ℂ) := by push_cast; rfl
  rw [e, add_re, div_ofReal_re, one_re]
  have h : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have : -1 / 2 ≤ s.re / ((k : ℝ) + 1) := by
    rw [le_div_iff₀ (by positivity)]; nlinarith
  linarith

lemma hasDerivAt_phi {s : ℂ} (hs : -1 / 2 < s.re) (k : ℕ) :
    HasDerivAt (phi k) ((Real.log (1 + 1 / ((k : ℝ) + 1)) : ℝ) - 1 / ((k : ℂ) + 1 + s)) s := by
  have h1 : HasDerivAt (fun s : ℂ => 1 + s / ((k : ℂ) + 1)) (1 / ((k : ℂ) + 1)) s :=
    ((hasDerivAt_id s).div_const _).const_add 1
  have h2 := ((hasDerivAt_id s).mul_const ((Real.log (1 + 1 / ((k : ℝ) + 1)) : ℝ) : ℂ)).sub
    (h1.clog (slit hs k))
  refine h2.congr_deriv ?_
  have := add_ne_zero' hs k
  have h3 := cast_ne k
  have h4 : 1 + s / ((k : ℂ) + 1) ≠ 0 := slitPlane_ne_zero (slit hs k)
  rw [one_mul]; congr 1
  rw [div_div, show ((k : ℂ) + 1) * (1 + s / ((k : ℂ) + 1)) = (k : ℂ) + 1 + s by field_simp]

lemma log_bound (k : ℕ) :
    |Real.log (1 + 1 / ((k : ℝ) + 1)) - 1 / ((k : ℝ) + 1)| ≤ 1 / ((k : ℝ) + 1) ^ 2 := by
  have h : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  have h0 : (0 : ℝ) < 1 + 1 / ((k : ℝ) + 1) := by positivity
  have h1 := Real.log_le_sub_one_of_pos h0
  have h2 := Real.one_sub_inv_le_log_of_pos h0
  have h3 : 1 - (1 + 1 / ((k : ℝ) + 1))⁻¹ = 1 / ((k : ℝ) + 2) := by field_simp; ring
  rw [h3] at h2
  have h4 : 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) ≤ 1 / ((k : ℝ) + 1) ^ 2 := by
    rw [div_sub_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity)
      (by positivity)]
    nlinarith
  rw [abs_le]; constructor <;> linarith [show 0 ≤ 1 / ((k : ℝ) + 1) ^ 2 by positivity]

lemma diff_bound {s : ℂ} (hs : -1 / 2 < s.re) (k : ℕ) :
    ‖1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + 1 + s)‖ ≤ 2 * ‖s‖ * (1 / ((k : ℝ) + 1) ^ 2) := by
  have h1 := add_ne_zero' hs k
  have h2 := half_le_norm hs k
  have h3 : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
    have : (k : ℂ) + 1 = ((k + 1 : ℕ) : ℂ) := by push_cast; rfl
    rw [this, norm_natCast]; push_cast; rfl
  have h : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  rw [div_sub_div _ _ (cast_ne k) h1, norm_div, norm_mul, h3]
  rw [show 1 * ((k : ℂ) + 1 + s) - ((k : ℂ) + 1) * 1 = s by ring]
  calc ‖s‖ / (((k : ℝ) + 1) * ‖(k : ℂ) + 1 + s‖) ≤ ‖s‖ / (((k : ℝ) + 1) * (((k : ℝ) + 1) / 2)) := by
        gcongr
    _ = _ := by field_simp

lemma summable_sq_nat : Summable (fun k : ℕ => 1 / ((k : ℝ) + 1) ^ 2) := by
  have := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 (one_lt_two))
  simpa using this

lemma deriv_phi_bound {B : ℝ} {s : ℂ} (hs : s ∈ dom B) (k : ℕ) :
    ‖((Real.log (1 + 1 / ((k : ℝ) + 1)) : ℝ) : ℂ) - 1 / ((k : ℂ) + 1 + s)‖ ≤
      (1 + 2 * B) * (1 / ((k : ℝ) + 1) ^ 2) := by
  have h1 : ‖((Real.log (1 + 1 / ((k : ℝ) + 1)) : ℝ) : ℂ) - 1 / ((k : ℂ) + 1)‖ ≤
      1 / ((k : ℝ) + 1) ^ 2 := by
    have := log_bound k
    rw [← Real.norm_eq_abs, ← norm_real] at this
    simpa using this
  have h2 := diff_bound hs.1 k
  have h3 : ‖s‖ ≤ B := by have := hs.2; rw [mem_ball_zero_iff] at this; exact this.le
  calc _ = ‖(((Real.log (1 + 1 / ((k : ℝ) + 1)) : ℝ) : ℂ) - 1 / ((k : ℂ) + 1)) +
        (1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + 1 + s))‖ := by congr 1; ring
    _ ≤ _ := norm_add_le _ _
    _ ≤ 1 / ((k : ℝ) + 1) ^ 2 + 2 * B * (1 / ((k : ℝ) + 1) ^ 2) := by
      gcongr; exact h2.trans (by gcongr)
    _ = _ := by ring

lemma phi_zero (k : ℕ) : phi k 0 = 0 := by simp [phi]

lemma mem_dom {s : ℂ} (hs : -1 / 2 < s.re) : s ∈ dom (‖s‖ + 1) := ⟨hs, by simp⟩
lemma zero_mem_dom (s : ℂ) : (0 : ℂ) ∈ dom (‖s‖ + 1) := ⟨by norm_num, by simp; positivity⟩

lemma summable_phi {s : ℂ} (hs : -1 / 2 < s.re) : Summable (fun k => phi k s) :=
  summable_of_summable_hasDerivAt_of_isPreconnected (t := dom (‖s‖ + 1)) (y₀ := 0)
    (summable_sq_nat.mul_left (1 + 2 * (‖s‖ + 1))) (isOpen_dom _) (isPreconnected_dom _)
    (fun k _ hy => hasDerivAt_phi hy.1 k) (fun k _ hy => deriv_phi_bound hy k)
    (zero_mem_dom s) (by simp [phi_zero]) (mem_dom hs)

lemma hasDerivAt_sum_phi {s : ℂ} (hs : -1 / 2 < s.re) :
    HasDerivAt (fun z => ∑' k, phi k z)
      (∑' k : ℕ, (((Real.log (1 + 1 / ((k : ℝ) + 1)) : ℝ) : ℂ) - 1 / ((k : ℂ) + 1 + s))) s :=
  hasDerivAt_tsum_of_isPreconnected (t := dom (‖s‖ + 1)) (y₀ := 0)
    (summable_sq_nat.mul_left (1 + 2 * (‖s‖ + 1))) (isOpen_dom _) (isPreconnected_dom _)
    (fun k _ hy => hasDerivAt_phi hy.1 k) (fun k _ hy => deriv_phi_bound hy k)
    (zero_mem_dom s) (by simp [phi_zero]) (mem_dom hs)

lemma exp_partial {s : ℂ} (hs : -1 / 2 < s.re) (n : ℕ) :
    exp (∑ k ∈ Finset.range n, phi k s) =
      exp (s * (Real.log ((n : ℝ) + 1) : ℝ)) * n.factorial /
        ∏ k ∈ Finset.range n, (s + 1 + k) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, exp_add, ih, Finset.prod_range_succ, phi, exp_sub,
      exp_log (slitPlane_ne_zero (slit hs n))]
    have h1 : Real.log (((n + 1 : ℕ) : ℝ) + 1) =
        Real.log ((n : ℝ) + 1) + Real.log (1 + 1 / ((n : ℝ) + 1)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1; push_cast; field_simp
    rw [h1, ofReal_add, mul_add, exp_add]
    have h2 : ∏ k ∈ Finset.range n, (s + 1 + k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => by
      have := add_ne_zero' hs k
      rwa [show s + 1 + (k : ℂ) = (k : ℂ) + 1 + s by ring]
    have h3 := add_ne_zero' hs n
    have h4 := cast_ne n
    have h5 : 1 + s / ((n : ℂ) + 1) = ((n : ℂ) + 1 + s) / ((n : ℂ) + 1) := by field_simp
    rw [h5, show s + 1 + (n : ℂ) = (n : ℂ) + 1 + s by ring, Nat.factorial_succ]
    push_cast
    field_simp

/-- Gauss's product in logarithmic form. -/
lemma exp_sum_phi {s : ℂ} (hs : -1 / 2 < s.re) : exp (∑' k, phi k s) = Gamma (1 + s) := by
  have h1 : Tendsto (fun n : ℕ => exp (∑ k ∈ Finset.range n, phi k s)) atTop
      (𝓝 (exp (∑' k, phi k s))) :=
    (continuous_exp.tendsto _).comp (summable_phi hs).hasSum.tendsto_sum_nat
  have h2 : Tendsto (fun n : ℕ => GammaSeq (s + 1) n *
      (exp (s * (Real.log (1 + 1 / (n : ℝ)) : ℝ)) * (1 + (s + 1) / n))) atTop
      (𝓝 (Gamma (s + 1) * (exp (s * (Real.log (1 + 0) : ℝ)) * (1 + 0)))) := by
    refine (GammaSeq_tendsto_Gamma _).mul (Tendsto.mul ?_ ?_)
    · refine (continuous_exp.tendsto _).comp (Tendsto.const_mul _ ?_)
      refine (continuous_ofReal.tendsto _).comp ?_
      refine (Real.continuousAt_log (by norm_num)).tendsto.comp ?_
      exact tendsto_one_div_atTop_nhds_zero_nat.const_add 1
    · refine Tendsto.const_add 1 ?_
      exact tendsto_const_div_atTop_nhds_zero_nat _
  have h3 : (fun n : ℕ => GammaSeq (s + 1) n *
      (exp (s * (Real.log (1 + 1 / (n : ℝ)) : ℝ)) * (1 + (s + 1) / n))) =ᶠ[atTop]
      fun n : ℕ => exp (∑ k ∈ Finset.range n, phi k s) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    have hnr : (0 : ℝ) < n := by exact_mod_cast hn
    rw [exp_partial hs, GammaSeq, Finset.prod_range_succ]
    have h4 : Real.log ((n : ℝ) + 1) = Real.log n + Real.log (1 + 1 / (n : ℝ)) := by
      rw [← Real.log_mul (by positivity) (by positivity)]
      congr 1; field_simp
    have h2 : ∏ k ∈ Finset.range n, (s + 1 + k) ≠ 0 := Finset.prod_ne_zero_iff.2 fun k _ => by
      have := add_ne_zero' hs k
      rwa [show s + 1 + (k : ℂ) = (k : ℂ) + 1 + s by ring]
    have h5 := add_ne_zero' hs n
    have h7 : exp (s * (Real.log ((n : ℝ) + 1) : ℝ)) =
        exp (s * (Real.log n : ℝ)) * exp (s * (Real.log (1 + 1 / (n : ℝ)) : ℝ)) := by
      rw [h4, ofReal_add, mul_add, exp_add]
    rw [h7, cpow_add _ _ hn', cpow_one,
      cpow_def_of_ne_zero hn', ← natCast_log, mul_comm (s : ℂ) ((Real.log n : ℝ) : ℂ)]
    rw [show s + 1 + (n : ℂ) = (n : ℂ) + 1 + s by ring] at *
    have h6 : 1 + (s + 1) / (n : ℂ) = ((n : ℂ) + 1 + s) / n := by field_simp; ring
    rw [h6]; field_simp
  have h4 := tendsto_nhds_unique (h2.congr' h3) h1
  rw [← h4]; simp [add_comm]

lemma digamma_aux {s : ℂ} (hs : -1 / 2 < s.re) : digamma (1 + s) =
    ∑' k : ℕ, (((Real.log (1 + 1 / ((k : ℝ) + 1)) : ℝ) : ℂ) - 1 / ((k : ℂ) + 1 + s)) := by
  have h1 := (hasDerivAt_sum_phi hs).cexp
  have h2 : (fun z => exp (∑' k, phi k z)) =ᶠ[𝓝 s] fun z => Gamma (1 + z) := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs] with z hz
    exact exp_sum_phi hz
  have h3 := (h2.hasDerivAt_iff.1 h1).deriv
  rw [deriv_comp_const_add, exp_sum_phi hs] at h3
  have h4 : Gamma (1 + s) ≠ 0 := by rw [← exp_sum_phi hs]; exact exp_ne_zero _
  rw [digamma_def, logDeriv_apply, h3]
  field_simp

lemma summable_aux {s : ℂ} (hs : -1 / 2 < s.re) :
    Summable (fun k : ℕ => ((Real.log (1 + 1 / ((k : ℝ) + 1)) : ℝ) : ℂ) - 1 / ((k : ℂ) + 1 + s)) :=
  Summable.of_norm_bounded (summable_sq_nat.mul_left (1 + 2 * (‖s‖ + 1)))
    fun k => deriv_phi_bound (mem_dom hs) k

/-- Partial fractions of `ψ(1+s)`. -/
theorem hasSum_digamma {s : ℂ} (hs : -1 / 2 < s.re) :
    HasSum (fun k : ℕ => 1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + 1 + s))
      (digamma (1 + s) + Real.eulerMascheroniConstant) := by
  have h0 : (-1 / 2 : ℝ) < (0 : ℂ).re := by norm_num
  have h1 := (summable_aux hs).hasSum.sub (summable_aux h0).hasSum
  rw [← digamma_aux hs, ← digamma_aux h0, add_zero, digamma_one, sub_neg_eq_add] at h1
  refine h1.congr_fun fun k => ?_
  simp

/-- Partial fractions of `ψ'(1+s)`. -/
theorem hasSum_deriv_digamma {s : ℂ} (hs : -1 / 2 < s.re) :
    HasSum (fun k : ℕ => 1 / ((k : ℂ) + 1 + s) ^ 2) (deriv digamma (1 + s)) := by
  have hb : ∀ (k : ℕ) (y : ℂ), y ∈ dom (‖s‖ + 1) →
      ‖1 / ((k : ℂ) + 1 + y) ^ 2‖ ≤ 4 * (1 / ((k : ℝ) + 1) ^ 2) := by
    intro k y hy
    have h1 := half_le_norm hy.1 k
    have h : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [norm_div, norm_pow, norm_one]
    calc 1 / ‖(k : ℂ) + 1 + y‖ ^ 2 ≤ 1 / (((k : ℝ) + 1) / 2) ^ 2 := by gcongr
      _ = _ := by field_simp; norm_num
  have h1 := hasDerivAt_tsum_of_isPreconnected (t := dom (‖s‖ + 1)) (y₀ := 0)
    (g := fun (k : ℕ) (z : ℂ) => 1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + 1 + z))
    (g' := fun k z => 1 / ((k : ℂ) + 1 + z) ^ 2)
    (summable_sq_nat.mul_left 4) (isOpen_dom _) (isPreconnected_dom _)
    (fun k y hy => by
      have h2 := add_ne_zero' hy.1 k
      have := ((hasDerivAt_const y (1 : ℂ)).fun_div ((hasDerivAt_id y).const_add ((k : ℂ) + 1)) h2)
      refine (this.const_sub (1 / ((k : ℂ) + 1))).congr_deriv ?_
      simp; ring)
    hb (zero_mem_dom s) (by simp) (mem_dom hs)
  have h2 : (fun z => ∑' k : ℕ, (1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + 1 + z))) =ᶠ[𝓝 s]
      fun z => digamma (1 + z) + Real.eulerMascheroniConstant := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hs] with z hz
    exact (hasSum_digamma hz).tsum_eq
  have h3 := (h2.hasDerivAt_iff.1 h1).deriv
  rw [deriv_add_const, deriv_comp_const_add] at h3
  rw [h3]
  exact (Summable.of_norm_bounded (summable_sq_nat.mul_left 4)
    fun k => hb k s (mem_dom hs)).hasSum

/-- Equation (12). -/
theorem hasSum_re_digamma : HasSum
    (fun k : ℕ => (16 : ℝ) / (((k : ℝ) + 1) * (((k : ℝ) + 1) ^ 2 + 16)))
    ((digamma (1 + 4 * I)).re + Real.eulerMascheroniConstant) := by
  have h := Complex.hasSum_re (hasSum_digamma (s := 4 * I) (by norm_num))
  rw [add_re, ofReal_re] at h
  refine h.congr_fun fun k => ?_
  have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have e1 : 1 / ((k : ℂ) + 1) = ((1 / ((k : ℝ) + 1) : ℝ) : ℂ) := by push_cast; rfl
  rw [sub_re, e1, ofReal_re, one_div, one_div, inv_re, normSq_apply]
  simp; field_simp; ring

/-- Equation (13). -/
theorem hasSum_re_deriv_digamma : HasSum
    (fun k : ℕ => (((k : ℝ) + 1) ^ 2 - 16) / (((k : ℝ) + 1) ^ 2 + 16) ^ 2)
    (deriv digamma (1 + 4 * I)).re := by
  have h := Complex.hasSum_re (hasSum_deriv_digamma (s := 4 * I) (by norm_num))
  refine h.congr_fun fun k => ?_
  have e : (((k : ℂ) + 1 + 4 * I) ^ 2) =
      ((((k : ℝ) + 1) ^ 2 - 16 : ℝ) : ℂ) + ((8 * ((k : ℝ) + 1) : ℝ) : ℂ) * I := by
    push_cast; linear_combination 16 * I_sq
  rw [e, one_div, inv_re, normSq_add_mul_I]
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im, mul_one, sub_self,
    add_zero]
  congr 1; ring

/-- Integral comparison for a decreasing function, with `-G` an antiderivative of `f`. -/
lemma tail_bounds {f G : ℝ → ℝ} {K : ℕ}
    (hG : ∀ x : ℝ, (K : ℝ) ≤ x → HasDerivAt G (-f x) x)
    (hf : ∀ x y : ℝ, (K : ℝ) ≤ x → x ≤ y → f y ≤ f x) (hlim : Tendsto G atTop (𝓝 0)) {a : ℝ}
    (ha : HasSum (fun k : ℕ => f ((k : ℝ) + 1)) a) :
    ∑ k ∈ Finset.range K, f ((k : ℝ) + 1) + G ((K : ℝ) + 1) ≤ a ∧
      a ≤ ∑ k ∈ Finset.range K, f ((k : ℝ) + 1) + G K := by
  have step : ∀ x : ℝ, (K : ℝ) ≤ x → f (x + 1) ≤ G x - G (x + 1) ∧ G x - G (x + 1) ≤ f x := by
    intro x hx
    obtain ⟨c, hc, hc'⟩ := exists_hasDerivAt_eq_slope G (fun x => -f x)
      (show x < x + 1 by linarith)
      (fun y hy => (hG y (hx.trans hy.1)).continuousAt.continuousWithinAt)
      (fun y hy => hG y (hx.trans hy.1.le))
    have h1 := hf x c hx hc.1.le
    have h2 := hf c (x + 1) (hx.trans hc.1.le) hc.2.le
    rw [add_sub_cancel_left, div_one] at hc'
    constructor <;> linarith
  have hpart := ha.tendsto_sum_nat
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have b1 : ∀ n : ℕ, K ≤ n → ∑ k ∈ Finset.range K, f ((k : ℝ) + 1) + G ((K : ℝ) + 1) -
      G ((n : ℝ) + 1) ≤ ∑ k ∈ Finset.range n, f ((k : ℝ) + 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [Finset.sum_range_succ]
      have hn' : (K : ℝ) ≤ n := by exact_mod_cast hn
      have := (step ((n : ℝ) + 1) (by linarith)).2
      push_cast; linarith
  have b2 : ∀ n : ℕ, K ≤ n → ∑ k ∈ Finset.range n, f ((k : ℝ) + 1) ≤
      ∑ k ∈ Finset.range K, f ((k : ℝ) + 1) + G K - G n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [Finset.sum_range_succ]
      have hn' : (K : ℝ) ≤ n := by exact_mod_cast hn
      have := (step (n : ℝ) hn').1
      push_cast; linarith
  constructor
  · have h1 : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range K, f ((k : ℝ) + 1) + G ((K : ℝ) + 1) -
        G ((n : ℝ) + 1)) atTop (𝓝 (∑ k ∈ Finset.range K, f ((k : ℝ) + 1) + G ((K : ℝ) + 1) - 0)) :=
      (hlim.comp (tendsto_atTop_add_const_right _ 1 hnat)).const_sub _
    rw [sub_zero] at h1
    exact le_of_tendsto_of_tendsto h1 hpart ((eventually_ge_atTop K).mono b1)
  · have h1 : Tendsto (fun n : ℕ => ∑ k ∈ Finset.range K, f ((k : ℝ) + 1) + G K - G n) atTop
        (𝓝 (∑ k ∈ Finset.range K, f ((k : ℝ) + 1) + G K - 0)) :=
      (hlim.comp hnat).const_sub _
    rw [sub_zero] at h1
    exact le_of_tendsto_of_tendsto hpart h1 ((eventually_ge_atTop K).mono b2)

/-- Equations (12) and (14): the partial sums of `Re ψ(1+4i) + γ` with the two tail bounds. -/
theorem re_digamma_bounds {K : ℕ} (hK : 0 < K) :
    ∑ k ∈ Finset.range K, (16 : ℝ) / (((k : ℝ) + 1) * (((k : ℝ) + 1) ^ 2 + 16)) +
        1 / 2 * Real.log (1 + 16 / ((K : ℝ) + 1) ^ 2) ≤
      (digamma (1 + 4 * I)).re + Real.eulerMascheroniConstant ∧
    (digamma (1 + 4 * I)).re + Real.eulerMascheroniConstant ≤
      ∑ k ∈ Finset.range K, (16 : ℝ) / (((k : ℝ) + 1) * (((k : ℝ) + 1) ^ 2 + 16)) +
        1 / 2 * Real.log (1 + 16 / (K : ℝ) ^ 2) := by
  have hKr : (0 : ℝ) < K := by exact_mod_cast hK
  refine tail_bounds (f := fun x => 16 / (x * (x ^ 2 + 16)))
    (G := fun x => 1 / 2 * Real.log (1 + 16 / x ^ 2)) ?_ ?_ ?_ hasSum_re_digamma
  · intro x hx
    have hx0 : 0 < x := by linarith
    have h1 : HasDerivAt (fun x : ℝ => 1 + 16 / x ^ 2) ((0 * x ^ 2 - 16 * (2 * x)) / (x ^ 2) ^ 2)
        x := by
      have := ((hasDerivAt_const x (16 : ℝ)).fun_div (hasDerivAt_pow 2 x)
        (by positivity)).const_add 1
      simpa using this
    refine ((h1.log (by positivity)).const_mul (1 / 2)).congr_deriv ?_
    field_simp; ring
  · intro x y hx hxy
    have hx0 : 0 < x := by linarith
    have : 0 < y := by linarith
    gcongr
  · have h1 : Tendsto (fun x : ℝ => 1 + 16 / x ^ 2) atTop (𝓝 (1 + 0)) :=
      (Tendsto.div_atTop tendsto_const_nhds (tendsto_pow_atTop two_ne_zero)).const_add 1
    have h2 := ((Real.continuousAt_log (by norm_num)).tendsto.comp h1).const_mul (1 / 2)
    simpa [Function.comp_def] using h2

/-- Equations (13) and (15): the partial sums of `Re ψ'(1+4i)` with the two tail bounds. -/
theorem re_deriv_digamma_bounds {K : ℕ} (hK : 7 ≤ K) :
    ∑ k ∈ Finset.range K, (((k : ℝ) + 1) ^ 2 - 16) / (((k : ℝ) + 1) ^ 2 + 16) ^ 2 +
        ((K : ℝ) + 1) / (((K : ℝ) + 1) ^ 2 + 16) ≤ (deriv digamma (1 + 4 * I)).re ∧
    (deriv digamma (1 + 4 * I)).re ≤
      ∑ k ∈ Finset.range K, (((k : ℝ) + 1) ^ 2 - 16) / (((k : ℝ) + 1) ^ 2 + 16) ^ 2 +
        (K : ℝ) / ((K : ℝ) ^ 2 + 16) := by
  have hKr : (7 : ℝ) ≤ K := by exact_mod_cast hK
  refine tail_bounds (f := fun x => (x ^ 2 - 16) / (x ^ 2 + 16) ^ 2)
    (G := fun x => x / (x ^ 2 + 16)) ?_ ?_ ?_ hasSum_re_deriv_digamma
  · intro x hx
    have := (hasDerivAt_id x).fun_div ((hasDerivAt_pow 2 x).add_const 16)
      (by positivity : x ^ 2 + 16 ≠ 0)
    refine this.congr_deriv ?_
    simp only [id]; push_cast; field_simp; ring
  · intro x y hx hxy
    have hx0 : 7 ≤ x := by linarith
    have hu : 49 ≤ x ^ 2 := by nlinarith
    have hv : x ^ 2 ≤ y ^ 2 := by gcongr
    have key : ∀ u v : ℝ, 49 ≤ u → u ≤ v → (v - 16) / (v + 16) ^ 2 ≤ (u - 16) / (u + 16) ^ 2 := by
      intro u v h1 h2
      have hu0 : 0 < u + 16 := by linarith
      have hv0 : 0 < v + 16 := by linarith
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have h3 : 0 ≤ (v - u) * (u * v - 16 * (u + v) - 768) := by
        refine mul_nonneg (by linarith) ?_
        nlinarith
      nlinarith
    exact key _ _ hu hv
  · refine squeeze_zero' ((eventually_ge_atTop 0).mono fun x hx => by positivity) ?_
      tendsto_inv_atTop_zero
    filter_upwards [eventually_gt_atTop 0] with x hx
    rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) hx]; nlinarith

/-- `Re ψ(3/2 + iy)` is `o(|y|)`. -/
theorem re_digamma_small : ∀ ε > 0, ∃ Y : ℝ, ∀ y : ℝ, Y ≤ |y| →
    ‖digamma (3 / 2 + y * I)‖ ≤ ε * |y| := by
  intro ε hε
  have hsre : ∀ y : ℝ, (-1 / 2 : ℝ) < (1 / 2 + y * I : ℂ).re := by intro y; norm_num
  set l : Filter ℝ := comap (fun y => |y|) atTop
  have h1 : Tendsto (fun y : ℝ => ∑' k : ℕ,
      1 / (((k : ℝ) + 1) * ‖(k : ℂ) + 1 + (1 / 2 + y * I)‖)) l (𝓝 (∑' _ : ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence (summable_sq_nat.mul_left 2) ?_ ?_
    · intro k
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hl : Tendsto (fun y : ℝ => |y|) l atTop := tendsto_comap
      refine squeeze_zero' (Eventually.of_forall fun y => by positivity) ?_
        (tendsto_inv_atTop_zero.comp hl)
      filter_upwards [hl.eventually (eventually_gt_atTop 0)] with y hy
      have h2 : |y| ≤ ‖(k : ℂ) + 1 + (1 / 2 + y * I)‖ := by
        refine le_trans (le_of_eq ?_) (abs_im_le_norm _); simp
      simp only [Function.comp]
      rw [inv_eq_one_div]
      refine one_div_le_one_div_of_le hy ?_
      have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      nlinarith
    · refine Eventually.of_forall fun y k => ?_
      have h2 := half_le_norm (hsre y) k
      have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      rw [Real.norm_of_nonneg (by positivity)]
      calc _ ≤ 1 / (((k : ℝ) + 1) * (((k : ℝ) + 1) / 2)) := by gcongr
        _ = _ := by field_simp
  rw [tsum_zero] at h1
  have h2 := h1.eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by positivity))
  obtain ⟨Y, hY⟩ := (eventually_atTop.1 (eventually_comap.1 h2))
  refine ⟨max Y (max 1 (2 * |Real.eulerMascheroniConstant| / ε)), fun y hy => ?_⟩
  have hy1 : Y ≤ |y| := (le_max_left _ _).trans hy
  have hy2 : 1 ≤ |y| := ((le_max_left _ _).trans (le_max_right _ _)).trans hy
  have hy3 : 2 * |Real.eulerMascheroniConstant| / ε ≤ |y| :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hy
  rw [div_le_iff₀ hε] at hy3
  have h3 := hY _ hy1 y rfl
  have h4 := hasSum_digamma (hsre y)
  have hterm : ∀ k : ℕ, ‖1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + 1 + (1 / 2 + y * I))‖ =
      ‖(1 / 2 + y * I : ℂ)‖ * (1 / (((k : ℝ) + 1) * ‖(k : ℂ) + 1 + (1 / 2 + y * I)‖)) := by
    intro k
    have h5 := add_ne_zero' (hsre y) k
    have h6 : ‖(k : ℂ) + 1‖ = (k : ℝ) + 1 := by
      have : (k : ℂ) + 1 = ((k + 1 : ℕ) : ℂ) := by push_cast; rfl
      rw [this, norm_natCast]; push_cast; rfl
    rw [div_sub_div _ _ (cast_ne k) h5, norm_div, norm_mul, h6, mul_one_div]
    congr 2; ring
  have hsum : Summable (fun k : ℕ => 1 / (((k : ℝ) + 1) * ‖(k : ℂ) + 1 + (1 / 2 + y * I)‖)) := by
    refine (summable_sq_nat.mul_left 2).of_nonneg_of_le (fun k => by positivity) fun k => ?_
    have h2 := half_le_norm (hsre y) k
    have hk : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    calc _ ≤ 1 / (((k : ℝ) + 1) * (((k : ℝ) + 1) / 2)) := by gcongr
      _ = _ := by field_simp
  have h5 : ‖digamma (1 + (1 / 2 + y * I)) + Real.eulerMascheroniConstant‖ ≤
      ‖(1 / 2 + y * I : ℂ)‖ * ∑' k : ℕ, 1 / (((k : ℝ) + 1) * ‖(k : ℂ) + 1 + (1 / 2 + y * I)‖) := by
    rw [← h4.tsum_eq, ← tsum_mul_left]
    have h6 : Summable fun k : ℕ => ‖1 / ((k : ℂ) + 1) - 1 / ((k : ℂ) + 1 + (1 / 2 + y * I))‖ := by
      simp only [hterm]; exact hsum.mul_left _
    refine (norm_tsum_le_tsum_norm h6).trans (le_of_eq ?_)
    exact tsum_congr hterm
  have h6 : ‖(1 / 2 + y * I : ℂ)‖ ≤ 2 * |y| := by
    refine (norm_add_le _ _).trans ?_
    simp; linarith
  have h7 : (3 / 2 + y * I : ℂ) = 1 + (1 / 2 + y * I) := by ring
  have hS0 : 0 ≤ ∑' k : ℕ, 1 / (((k : ℝ) + 1) * ‖(k : ℂ) + 1 + (1 / 2 + y * I)‖) :=
    tsum_nonneg fun k => by positivity
  rw [h7]
  calc ‖digamma (1 + (1 / 2 + y * I))‖
      = ‖(digamma (1 + (1 / 2 + y * I)) + Real.eulerMascheroniConstant) -
          Real.eulerMascheroniConstant‖ := by rw [add_sub_cancel_right]
    _ ≤ 2 * |y| * (ε / 4) + |Real.eulerMascheroniConstant| := by
        refine (norm_sub_le _ _).trans (add_le_add (h5.trans (by gcongr)) ?_)
        rw [norm_real, Real.norm_eq_abs]
    _ ≤ ε * |y| := by linarith

end ChaudharyKhmiriMazhouda
