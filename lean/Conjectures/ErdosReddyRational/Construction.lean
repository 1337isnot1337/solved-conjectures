import Conjectures.ErdosReddyRational.Obstruction
import Conjectures.ErdosReddyRational.Growth
import Mathlib.Analysis.Complex.HasPrimitives
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.JapaneseBracket
import Mathlib.Analysis.Normed.Group.Tannery

/-!
# Theorem 1: arbitrarily slow approximation at order one half

`theorem1` is Theorem 1. The function is `1 + ∑ 2^{-(j+1)} G_{a_j} / M_{a_j}`, where
`G_a' (z) = (K(√z - a) + K(√z + a)) / (2a)` and `K z = (S(z+i) S(z-i))²` with
`S z = sin z / z`.
-/

open Complex Set Filter Topology MeasureTheory
open scoped ComplexConjugate Real ENNReal

namespace ErdosReddyRational

/-- `sin z / z`, continued by `1` at the origin. -/
noncomputable def S : ℂ → ℂ := dslope Complex.sin 0

lemma differentiable_S : Differentiable ℂ S := fun z =>
  (((differentiableOn_dslope (f := Complex.sin) (s := univ) (c := (0 : ℂ)) univ_mem).2
    differentiable_sin.differentiableOn).differentiableAt univ_mem : DifferentiableAt ℂ _ z)

lemma S_of_ne {z : ℂ} (hz : z ≠ 0) : S z = Complex.sin z / z := by
  rw [S, dslope_of_ne _ hz, slope_def_field, Complex.sin_zero, sub_zero, sub_zero]

lemma S_zero : S 0 = 1 := by
  rw [S, dslope_same, Complex.deriv_sin, Complex.cos_zero]

lemma S_neg (z : ℂ) : S (-z) = S z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [S_of_ne hz, S_of_ne (neg_ne_zero.2 hz), Complex.sin_neg, neg_div_neg_eq]

lemma S_eq_integral (z : ℂ) : S z = ∫ t in (0 : ℝ)..1, Complex.cos (t * z) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [S_zero]
  · have h : ∀ t : ℝ, HasDerivAt (fun t : ℝ => Complex.sin (t * z) / z)
        (Complex.cos (t * z)) t := by
      intro t
      have h1 : HasDerivAt (fun w : ℂ => Complex.sin (w * z) / z)
          (Complex.cos (t * z)) (t : ℂ) := by
        have := (((hasDerivAt_id (t : ℂ)).mul_const z).csin).div_const z
        simpa [hz] using this
      exact h1.comp_ofReal
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
      (Continuous.intervalIntegrable (by fun_prop) _ _), S_of_ne hz]
    simp

lemma norm_cos_le_exp (w : ℂ) : ‖Complex.cos w‖ ≤ Real.exp |w.im| := by
  rw [Complex.cos, norm_div, Complex.norm_ofNat, div_le_iff₀ two_pos]
  refine (norm_add_le _ _).trans ?_
  rw [norm_exp, norm_exp]
  have h1 : (w * I).re = -w.im := by simp
  have h2 : (-w * I).re = w.im := by simp
  rw [h1, h2]
  have h3 : Real.exp (-w.im) ≤ Real.exp |w.im| := Real.exp_le_exp.2 (neg_le_abs _)
  have h4 : Real.exp w.im ≤ Real.exp |w.im| := Real.exp_le_exp.2 (le_abs_self _)
  linarith

lemma norm_S_le_exp (z : ℂ) : ‖S z‖ ≤ Real.exp |z.im| := by
  rw [S_eq_integral]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (f := fun t : ℝ => Complex.cos (t * z)) (C := Real.exp |z.im|) fun t ht => by
      rw [uIoc_of_le zero_le_one] at ht
      refine (norm_cos_le_exp _).trans (Real.exp_le_exp.2 ?_)
      rw [im_ofReal_mul, abs_mul, abs_of_pos ht.1]
      exact mul_le_of_le_one_left (abs_nonneg _) ht.2
  simpa using this

lemma norm_S_le (z : ℂ) : ‖S z‖ ≤ 6 * Real.exp |z.im| / (1 + ‖z‖) := by
  have h0 : (0 : ℝ) < 1 + ‖z‖ := by positivity
  rw [le_div_iff₀ h0]
  have hb := norm_S_le_exp z
  have he := Real.exp_pos |z.im|
  rcases le_total ‖z‖ 1 with h | h
  · nlinarith [norm_nonneg (S z)]
  · have hz : z ≠ 0 := norm_pos_iff.1 (lt_of_lt_of_le one_pos h)
    have h1 : ‖S z‖ * ‖z‖ = ‖Complex.sin z‖ := by
      rw [S_of_ne hz, norm_div, div_mul_cancel₀ _ (norm_ne_zero_iff.2 hz)]
    have h2 : ‖Complex.sin z‖ ≤ Real.exp |z.im| := by
      rw [Complex.sin, norm_div, norm_mul, norm_I, mul_one, Complex.norm_ofNat,
        div_le_iff₀ two_pos]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_exp, norm_exp]
      have e1 : (-z * I).re = z.im := by simp
      have e2 : (z * I).re = -z.im := by simp
      rw [e1, e2]
      have h3 : Real.exp (-z.im) ≤ Real.exp |z.im| := Real.exp_le_exp.2 (neg_le_abs _)
      have h4 : Real.exp z.im ≤ Real.exp |z.im| := Real.exp_le_exp.2 (le_abs_self _)
      linarith
    nlinarith

/-- The bump `K z = (S(z+i) S(z-i))²`. -/
noncomputable def K (z : ℂ) : ℂ := (S (z + I) * S (z - I)) ^ 2

lemma differentiable_K : Differentiable ℂ K :=
  ((differentiable_S.comp (differentiable_id.add_const I)).mul
    (differentiable_S.comp (differentiable_id.sub_const I))).pow 2

lemma K_neg (z : ℂ) : K (-z) = K z := by
  rw [K, K, show -z + I = -(z - I) by ring, show -z - I = -(z + I) by ring, S_neg, S_neg,
    mul_comm]

/-- The constant in the decay estimate for `K`. -/
noncomputable def CK : ℝ := (12 * Real.exp 1) ^ 4

lemma CK_pos : 0 < CK := by unfold CK; positivity

lemma norm_K_le (z : ℂ) : ‖K z‖ ≤ CK * Real.exp (4 * |z.im|) / (1 + ‖z‖) ^ 4 := by
  have h0 : (0 : ℝ) < 1 + ‖z‖ := by positivity
  have key : ∀ w : ℂ, ‖w - z‖ = 1 → |w.im| ≤ |z.im| + 1 →
      ‖S w‖ ≤ 12 * Real.exp 1 * Real.exp |z.im| / (1 + ‖z‖) := by
    intro w hw him
    refine (norm_S_le w).trans ?_
    have h1 : (1 + ‖z‖) / 2 ≤ 1 + ‖w‖ := by
      have := norm_sub_norm_le z w
      rw [norm_sub_rev, hw] at this
      linarith [norm_nonneg w]
    have h2 : Real.exp |w.im| ≤ Real.exp 1 * Real.exp |z.im| := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.2 (by linarith)
    calc 6 * Real.exp |w.im| / (1 + ‖w‖)
        ≤ 6 * (Real.exp 1 * Real.exp |z.im|) / ((1 + ‖z‖) / 2) :=
          div_le_div₀ (by positivity) (by linarith) (by positivity) h1
      _ = _ := by field_simp; ring
  have h1 := key (z + I) (by simp) (by
    rw [add_im, I_im]
    refine (abs_add_le _ _).trans ?_
    simp)
  have h2 := key (z - I) (by simp) (by
    rw [sub_im, I_im]
    refine (abs_sub _ _).trans ?_
    simp)
  rw [K, norm_pow, norm_mul]
  refine (pow_le_pow_left₀ (by positivity) (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
    2).trans (le_of_eq ?_)
  have : Real.exp (4 * |z.im|) = Real.exp |z.im| ^ 4 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [this, CK]
  field_simp

/-- `K` on the real axis. -/
noncomputable def k (x : ℝ) : ℝ := (K x).re

lemma K_ofReal (x : ℝ) : K x = (Complex.normSq (S (x + I)) : ℂ) ^ 2 := by
  have h : S (x - I) = conj (S (x + I)) := by
    have hr : ∀ y : ℝ, (S y).im = 0 := by
      intro y
      rcases eq_or_ne y 0 with rfl | hy
      · simp [S_zero]
      · rw [S_of_ne (by exact_mod_cast hy), ← ofReal_sin, ← ofReal_div, ofReal_im]
    rw [← conj_apply_of_real differentiable_S hr]
    simp [sub_eq_add_neg]
  rw [K, h, mul_conj]

lemma K_ofReal_eq (x : ℝ) : K x = (k x : ℂ) := by
  rw [k, K_ofReal, ← ofReal_pow, ofReal_re]

lemma k_pos (x : ℝ) : 0 < k x := by
  rw [k, K_ofReal, ← ofReal_pow, ofReal_re]
  refine pow_pos (normSq_pos.2 ?_) 2
  have h0 : (x : ℂ) + I ≠ 0 := fun h => by
    simpa using congrArg Complex.im h
  rw [S_of_ne h0]
  refine div_ne_zero (fun h => ?_) h0
  obtain ⟨m, hm⟩ := Complex.sin_eq_zero_iff.1 h
  simpa using congrArg Complex.im hm

lemma continuous_k : Continuous k :=
  continuous_re.comp (differentiable_K.continuous.comp continuous_ofReal)

lemma k_le (x : ℝ) : k x ≤ CK / (1 + |x|) ^ 4 := by
  have h := (re_le_norm (K x)).trans (norm_K_le x)
  simpa [k] using h

lemma integrable_weight_k : Integrable fun v : ℝ => (1 + |v|) * k v := by
  have h2 : Integrable fun v : ℝ => CK * (1 + ‖v‖) ^ (-(3 : ℝ)) :=
    (integrable_one_add_norm (E := ℝ) (μ := volume) (r := 3) (by simp)).const_mul CK
  refine h2.mono' ((continuous_const.add continuous_abs).mul continuous_k).aestronglyMeasurable
    (ae_of_all _ fun v => ?_)
  have h0 : (0 : ℝ) < 1 + |v| := by positivity
  have := k_pos v
  rw [Real.norm_of_nonneg (by positivity), Real.norm_eq_abs, Real.rpow_neg h0.le]
  refine (mul_le_mul_of_nonneg_left (k_le v) h0.le).trans (le_of_eq ?_)
  rw [show (3 : ℝ) = (3 : ℕ) by norm_num, Real.rpow_natCast]
  field_simp

/-- The lower bound `m₀ = ∫₀¹ K` for the total increase. -/
noncomputable def m0 : ℝ := ∫ v in (0 : ℝ)..1, k v

/-- The upper bound `M₀ = 2 ∫ (1+|v|) K(v)` for the total increase. -/
noncomputable def M0 : ℝ := 2 * ∫ v : ℝ, (1 + |v|) * k v

lemma m0_pos : 0 < m0 :=
  intervalIntegral.intervalIntegral_pos_of_pos (continuous_k.intervalIntegrable _ _) k_pos one_pos

/-- The entire function `h` with `h(w²) = K(w-a) + K(w+a)`. -/
lemma exists_bump (a : ℝ) : ∃ h : ℂ → ℂ, Differentiable ℂ h ∧
    ∀ w, h (w ^ 2) = K (w - a) + K (w + a) := by
  refine exists_comp_sq ?_ fun w => ?_
  · exact (differentiable_K.comp (differentiable_id.sub_const _)).add
      (differentiable_K.comp (differentiable_id.add_const _))
  · rw [show -w - (a : ℂ) = -(w + a) by ring, show -w + (a : ℂ) = -(w - a) by ring,
      K_neg, K_neg, add_comm]

/-- A single increase: the entire function `G_a` and its properties, for `a > 2`. -/
lemma exists_increase {a : ℝ} (ha : 2 < a) : ∃ (G : ℂ → ℂ) (M : ℝ),
    Differentiable ℂ G ∧ G 0 = 0 ∧ (∀ x : ℝ, (G x).im = 0) ∧
    m0 ≤ M ∧ M ≤ M0 ∧
    (∀ x : ℝ, 0 ≤ x → ∃ d : ℝ, 0 < d ∧ deriv G x = d) ∧
    MonotoneOn (fun x : ℝ => (G x).re) (Ici 0) ∧
    Tendsto (fun x : ℝ => (G x).re) atTop (𝓝 M) ∧
    (∀ x : ℝ, 0 ≤ x → (G x).re ∈ Icc 0 M) ∧
    m0 ≤ (G (((a + 1) ^ 2 : ℝ))).re - (G (((a - 1) ^ 2 : ℝ))).re ∧
    (∀ z, ‖G z‖ ≤ ‖z‖ * (CK * Real.exp (4 * √‖z‖) / a)) := by
  obtain ⟨h, hd, hsq⟩ := exists_bump a
  have ha0 : (0 : ℝ) < a := by linarith
  have haC : (a : ℂ) ≠ 0 := by exact_mod_cast ha0.ne'
  obtain ⟨G0, hG0⟩ := (show Differentiable ℂ fun z => h z / (2 * a) from
    hd.div_const _).isExactOn_univ
  set G : ℂ → ℂ := fun z => G0 z - G0 0 with hG
  have hGd : ∀ z, HasDerivAt G (h z / (2 * a)) z := fun z => (hG0 z (mem_univ _)).sub_const _
  have hGdiff : Differentiable ℂ G := fun z => (hGd z).differentiableAt
  have hG00 : G 0 = 0 := by simp [hG]
  set ka : ℝ → ℝ := fun u => k (u - a) + k (u + a) with hka
  have hkac : Continuous ka := by
    exact (continuous_k.comp (continuous_id.sub continuous_const)).add
      (continuous_k.comp (continuous_id.add continuous_const))
  have hkap : ∀ u, 0 < ka u := fun u => add_pos (k_pos _) (k_pos _)
  have hhu : ∀ u : ℝ, h ((u : ℂ) ^ 2) = (ka u : ℂ) := by
    intro u
    rw [hsq, hka]
    push_cast
    rw [← ofReal_sub, ← ofReal_add, K_ofReal_eq, K_ofReal_eq]
  set w : ℝ → ℝ := fun u => u * ka u / a with hw
  have hwc : Continuous w := (continuous_id.mul hkac).div_const a
  set P : ℝ → ℝ := fun u => ∫ t in (0 : ℝ)..u, w t with hP
  have hGP : ∀ u : ℝ, G ((u : ℂ) ^ 2) = (P u : ℂ) := by
    intro u
    have hD : ∀ t : ℝ, HasDerivAt (fun t : ℝ => G ((t : ℂ) ^ 2)) (w t : ℂ) t := by
      intro t
      have h1 := (hGd ((t : ℂ) ^ 2)).comp (t : ℂ) (hasDerivAt_pow 2 (t : ℂ))
      refine h1.comp_ofReal.congr_deriv ?_
      rw [hhu, hw]
      push_cast
      field_simp

    have := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := u)
      (fun t _ => hD t) ((continuous_ofReal.comp hwc).intervalIntegrable _ _)
    rw [intervalIntegral.integral_ofReal] at this
    rw [hP]
    simpa [hG00] using this.symm
  have hGx : ∀ x : ℝ, 0 ≤ x → G x = (P (√x) : ℂ) := by
    intro x hx
    rw [← hGP, ← ofReal_pow, Real.sq_sqrt hx]
  have hreal : ∀ x : ℝ, (G x).im = 0 := by
    intro x
    rcases le_total 0 x with hx | hx
    · rw [hGx x hx, ofReal_im]
    · have h1 : (x : ℂ) = ((√(-x) : ℝ) * I) ^ 2 := by
        rw [mul_pow, I_sq, ← ofReal_pow, Real.sq_sqrt (neg_nonneg.2 hx)]
        push_cast; ring
      have hD : ∀ t : ℝ, HasDerivAt (fun t : ℝ => (G (((t : ℂ) * I) ^ 2)).im) 0 t := by
        intro t
        have h2 := (hGd (((t : ℂ) * I) ^ 2)).comp (t : ℂ)
          ((hasDerivAt_pow 2 ((t : ℂ) * I)).comp (t : ℂ) ((hasDerivAt_id (t : ℂ)).mul_const I))
        have h3 := imCLM.hasFDerivAt.comp_hasDerivAt t h2.comp_ofReal
        refine h3.congr_deriv ?_
        have h4 : (h (((t : ℂ) * I) ^ 2)).im = 0 := by
          rw [hsq]
          have : (t : ℂ) * I - a = -(a - t * I) := by ring
          rw [this, K_neg]
          have e : (a : ℂ) - t * I = conj ((t : ℂ) * I + a) := by
            simp [sub_eq_add_neg, add_comm]
          have hKr : ∀ y : ℝ, (K y).im = 0 := fun y => by rw [K_ofReal_eq, ofReal_im]
          rw [e, conj_apply_of_real differentiable_K hKr, add_im, conj_im, neg_add_cancel]
        have h5 : h (((t : ℂ) * I) ^ 2) = ((h (((t : ℂ) * I) ^ 2)).re : ℂ) :=
          (Complex.ext (by simp) (by simpa using h4))
        show (h (((t : ℂ) * I) ^ 2) / (2 * a)
            * ((2 : ℕ) * ((t : ℂ) * I) ^ (2 - 1) * (1 * I))).im = 0
        rw [h5]
        have e : ((h (((t : ℂ) * I) ^ 2)).re : ℂ) / (2 * a)
            * ((2 : ℕ) * ((t : ℂ) * I) ^ (2 - 1) * (1 * I))
            = ((-((h (((t : ℂ) * I) ^ 2)).re * t / a) : ℝ) : ℂ) := by
          push_cast
          field_simp
          rw [I_sq]
          ring
        rw [e, ofReal_im]
      have := is_const_of_deriv_eq_zero (fun t => (hD t).differentiableAt)
        (fun t => (hD t).deriv) (√(-x)) 0
      rw [h1]
      simpa [hG00] using this
  have hw0 : ∀ u, 0 ≤ u → 0 ≤ w u := fun u hu =>
    div_nonneg (mul_nonneg hu (hkap u).le) ha0.le
  have hPadd : ∀ u v : ℝ, P v - P u = ∫ t in u..v, w t := fun u v =>
    intervalIntegral.integral_interval_sub_left (hwc.intervalIntegrable _ _)
      (hwc.intervalIntegrable _ _)
  have hPmono : MonotoneOn P (Ici 0) := by
    intro u hu v _ huv
    have h1 := hPadd u v
    have h2 : 0 ≤ ∫ t in u..v, w t :=
      intervalIntegral.integral_nonneg huv fun t ht => hw0 t (le_trans hu ht.1)
    linarith
  have hP0 : P 0 = 0 := by simp [hP]
  have hweight := integrable_weight_k
  have hPle : ∀ u, 0 ≤ u → P u ≤ M0 := by
    intro u hu
    have key : ∀ b : ℝ, |b| = a → ∫ t in (0 : ℝ)..u, t * k (t - b) / a
        ≤ ∫ v : ℝ, (1 + |v|) * k v := by
      intro b hb
      have e : ∫ t in (0 : ℝ)..u, t * k (t - b) / a
          = ∫ v in (0 - b)..(u - b), (v + b) * k v / a := by
        rw [← intervalIntegral.integral_comp_sub_right (fun v => (v + b) * k v / a) b]
        simp
      rw [e, intervalIntegral.integral_of_le (by linarith)]
      have hpt : ∀ v : ℝ, |(v + b) * k v / a| ≤ (1 + |v|) * k v := by
        intro v
        have hk := k_pos v
        rw [abs_div, abs_mul, abs_of_pos hk, abs_of_pos ha0, div_le_iff₀ ha0]
        have h1 : |v + b| ≤ (1 + |v|) * a := by
          refine (abs_add_le _ _).trans ?_
          rw [hb]
          nlinarith [abs_nonneg v]
        calc |v + b| * k v ≤ (1 + |v|) * a * k v := mul_le_mul_of_nonneg_right h1 hk.le
          _ = _ := by ring
      have hint : Integrable fun v => (v + b) * k v / a :=
        hweight.mono' ((((continuous_id.add continuous_const).mul continuous_k).div_const
          a).aestronglyMeasurable) (ae_of_all _ fun v => hpt v)
      refine (integral_mono hint.restrict hweight.restrict
        fun v => (le_abs_self _).trans (hpt v)).trans ?_
      exact setIntegral_le_integral hweight (ae_of_all _ fun v => by
        have := k_pos v
        positivity)
    have h1 := key a (abs_of_pos ha0)
    have h2 := key (-a) (by rw [abs_neg, abs_of_pos ha0])
    have e : P u = (∫ t in (0 : ℝ)..u, t * k (t - a) / a)
        + ∫ t in (0 : ℝ)..u, t * k (t - -a) / a := by
      have hi : ∀ b : ℝ, IntervalIntegrable (fun t => t * k (t - b) / a) volume 0 u :=
        fun b => ((continuous_id.mul (continuous_k.comp
          (continuous_id.sub continuous_const))).div_const a).intervalIntegrable _ _
      rw [← intervalIntegral.integral_add (hi _) (hi _)]
      refine intervalIntegral.integral_congr fun t _ => ?_
      simp only [hw, hka, sub_neg_eq_add]
      ring
    rw [e, M0]
    linarith
  have hrise : m0 ≤ P (a + 1) - P a := by
    rw [hPadd]
    have e : m0 = ∫ t in a..(a + 1), k (t - a) := by
      rw [intervalIntegral.integral_comp_sub_right k a, m0]
      simp
    rw [e]
    refine intervalIntegral.integral_mono_on (by linarith)
      ((continuous_k.comp (continuous_id.sub continuous_const)).intervalIntegrable _ _)
      (hwc.intervalIntegrable _ _) fun t ht => ?_
    simp only [hw, hka]
    rw [le_div_iff₀ ha0]
    have h1 := k_pos (t - a)
    have h2 := k_pos (t + a)
    have h3 : a ≤ t := ht.1
    nlinarith
  have hrise' : m0 ≤ P (a + 1) - P (a - 1) := by
    have h1 : P (a - 1) ≤ P a :=
      hPmono (show (0 : ℝ) ≤ a - 1 by linarith) (show (0 : ℝ) ≤ a from ha0.le) (by linarith)
    linarith
  set Q : ℝ → ℝ := fun u => P (max u 0) with hQ
  have hQmono : Monotone Q := fun u v huv =>
    hPmono (show (0 : ℝ) ≤ max u 0 from le_max_right _ _)
      (show (0 : ℝ) ≤ max v 0 from le_max_right _ _) (max_le_max_right _ huv)
  have hQbdd : BddAbove (range Q) := ⟨M0, by
    rintro _ ⟨u, rfl⟩; exact hPle _ (le_max_right _ _)⟩
  set M := ⨆ u, Q u with hM
  have hQlim : Tendsto Q atTop (𝓝 M) := tendsto_atTop_ciSup hQmono hQbdd
  have hPM : ∀ u, 0 ≤ u → P u ≤ M := by
    intro u hu
    have := le_ciSup hQbdd u
    simpa [hQ, max_eq_left hu] using this
  have hPnn : ∀ u, 0 ≤ u → 0 ≤ P u := fun u hu =>
    hP0 ▸ hPmono (show (0 : ℝ) ≤ 0 from le_rfl) hu hu
  have hMm : m0 ≤ M := by
    have h1 := hPM (a + 1) (by linarith)
    have h2 := hPnn (a - 1) (by linarith)
    linarith
  have hMM : M ≤ M0 := ciSup_le fun u => hPle _ (le_max_right _ _)
  refine ⟨G, M, hGdiff, hG00, hreal, hMm, hMM, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    refine ⟨ka (√x) / (2 * a), div_pos (hkap _) (by positivity), ?_⟩
    rw [(hGd _).deriv]
    have : (x : ℂ) = ((√x : ℝ) : ℂ) ^ 2 := by rw [← ofReal_pow, Real.sq_sqrt hx]
    rw [this, hhu]
    push_cast; ring
  · intro x hx y hy hxy
    show (G x).re ≤ (G y).re
    rw [hGx x hx, hGx y hy, ofReal_re, ofReal_re]
    exact hPmono (Real.sqrt_nonneg _) (Real.sqrt_nonneg _) (Real.sqrt_le_sqrt hxy)
  · refine (hQlim.comp Real.tendsto_sqrt_atTop).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
    simp only [Function.comp, hQ, max_eq_left (Real.sqrt_nonneg x), hGx x hx, ofReal_re]
  · intro x hx
    rw [hGx x hx, ofReal_re]
    exact ⟨hPnn _ (Real.sqrt_nonneg _), hPM _ (Real.sqrt_nonneg _)⟩
  · have h1 : (0 : ℝ) ≤ a + 1 := by linarith
    have h2 : (0 : ℝ) ≤ a - 1 := by linarith
    rw [hGx _ (sq_nonneg _), hGx _ (sq_nonneg _), Real.sqrt_sq h1, Real.sqrt_sq h2,
      ofReal_re, ofReal_re]
    exact hrise'
  · intro z
    have hb : ∀ y ∈ Metric.closedBall (0 : ℂ) ‖z‖,
        ‖h y / (2 * a)‖ ≤ CK * Real.exp (4 * √‖z‖) / a := by
      intro y hy
      rw [mem_closedBall_zero_iff] at hy
      set s : ℂ := y ^ ((2 : ℂ)⁻¹) with hs
      have hs2 : s ^ 2 = y := cpow_ofNat_inv_pow y 2
      have hsn : ‖s‖ ≤ √‖z‖ := by
        have : ‖s‖ ^ 2 = ‖y‖ := by rw [← norm_pow, hs2]
        rw [← Real.sqrt_sq (norm_nonneg s), this]
        exact Real.sqrt_le_sqrt hy
      have hK : ∀ b : ℝ, ‖K (s + b)‖ ≤ CK * Real.exp (4 * √‖z‖) := by
        intro b
        refine (norm_K_le _).trans ?_
        refine (div_le_self (by have := CK_pos; positivity)
          (one_le_pow₀ (by linarith [norm_nonneg (s + b)]))).trans ?_
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) CK_pos.le
        rw [add_im, ofReal_im, add_zero]
        have := (abs_im_le_norm s).trans hsn
        linarith
      rw [← hs2, hsq, norm_div, norm_mul, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg ha0.le, div_le_div_iff₀ (by positivity) ha0]
      have h1 := hK (-a)
      rw [ofReal_neg, ← sub_eq_add_neg] at h1
      have h3 := (norm_add_le _ _).trans (add_le_add h1 (hK a))
      calc ‖K (s - a) + K (s + a)‖ * a
          ≤ (CK * Real.exp (4 * √‖z‖) + CK * Real.exp (4 * √‖z‖)) * a :=
            mul_le_mul_of_nonneg_right h3 ha0.le
        _ = _ := by ring
    have := (convex_closedBall (0 : ℂ) ‖z‖).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun y _ => (hGd y).hasDerivWithinAt) hb
      (Metric.mem_closedBall_self (norm_nonneg z))
      (mem_closedBall_zero_iff.2 le_rfl)
    rw [hG00, sub_zero, sub_zero] at this
    rw [mul_comm]
    exact this

/-- **Theorem 1.** For every `τ > 0` and every positive sequence `η` tending to zero there is a
real entire `F` of order `1/2` and type `τ` whose restriction `f` to the reals increases strictly
(positive derivative on `[0, ∞)`) from `f 0 = 1` to `2`, such that for all large `n` each of
`R n (1/f)`, `R n f`, `R n (1/(3-f))`, `R n (3-f)` is at least `η n`. -/
theorem theorem1 (τ : ℝ) (hτ : 0 < τ) (η : ℕ → ℝ) (_hη : ∀ n, 0 < η n)
    (hη0 : Tendsto η atTop (𝓝 0)) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ (∀ x : ℝ, (F x).im = 0) ∧ HasOrderType F (1 / 2) τ ∧
      (F 0).re = 1 ∧ (∀ x : ℝ, 0 ≤ x → 0 < deriv (fun t : ℝ => (F t).re) x) ∧
      Tendsto (fun x : ℝ => (F x).re) atTop (𝓝 2) ∧
      ∀ᶠ n in atTop,
        ENNReal.ofReal (η n) ≤ R n (fun x => ((F x).re)⁻¹) ∧
        ENNReal.ofReal (η n) ≤ R n (fun x => (F x).re) ∧
        ENNReal.ofReal (η n) ≤ R n (fun x => (3 - (F x).re)⁻¹) ∧
        ENNReal.ofReal (η n) ≤ R n (fun x => 3 - (F x).re) := by
  classical
  set d : ℕ → ℝ := fun j => m0 / M0 / 2 ^ (j + 1) with hd
  have hm0 := m0_pos
  have hM00 : m0 ≤ M0 := by
    obtain ⟨_, M, _, _, _, h1, h2, _⟩ := exists_increase (a := 3) (by norm_num)
    exact h1.trans h2
  have hM0 : 0 < M0 := hm0.trans_le hM00
  have hd0 : ∀ j, 0 < d j := fun j => by simp only [hd]; positivity
  have hd1 : ∀ j, d j ≤ 1 := by
    intro j
    simp only [hd]
    rw [div_le_one (by positivity)]
    exact ((div_le_one hM0).2 hM00).trans (one_le_pow₀ one_le_two)
  -- the degrees `N j`
  have hev : ∀ j, ∃ N, ∀ n ≥ N, η n ≤ d j / 16 := fun j =>
    eventually_atTop.1 (hη0.eventually_le_const (div_pos (hd0 j) (by norm_num)))
  choose N0 hN0 using hev
  set N : ℕ → ℕ := fun j => Nat.rec (N0 0 + 1) (fun j p => max (p + 1) (N0 (j + 1))) j with hN
  have hNsucc : ∀ j, N (j + 1) = max (N j + 1) (N0 (j + 1)) := fun j => rfl
  have hNmono : StrictMono N := strictMono_nat_of_lt_succ fun j => by
    rw [hNsucc]; exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have hNge : ∀ j, N0 j ≤ N j := by
    rintro (_ | j)
    · exact Nat.le_succ _
    · rw [hNsucc]; exact le_max_right _ _
  have hNη : ∀ j n, N j ≤ n → η n ≤ d j / 16 := fun j n hn => hN0 j n ((hNge j).trans hn)
  -- the positions `a j`
  have haex : ∀ j, ∃ a : ℝ, 2 < a ∧ 24 * π ^ 2 * N (j + 1) / d j < Real.log (a / 2) := by
    intro j
    set L := 24 * π ^ 2 * N (j + 1) / d j with hL
    have hL0 : 0 ≤ L := by rw [hL]; have := hd0 j; positivity
    refine ⟨2 * Real.exp (L + 1), ?_, ?_⟩
    · have := Real.add_one_le_exp (L + 1)
      linarith
    · rw [mul_div_cancel_left₀ _ two_ne_zero, Real.log_exp]
      linarith
  choose a ha2 halog using haex
  choose G M hGd hG0 hGr hMm hMM hGder hGmono hGlim hGrange hGrise hGbd using
    fun j => exists_increase (ha2 j)
  have hM : ∀ j, 0 < M j := fun j => hm0.trans_le (hMm j)
  set c : ℕ → ℂ := fun j => ((1 / 2 ^ (j + 1) / M j : ℝ) : ℂ) with hc
  set T : ℕ → ℂ → ℂ := fun j z => c j * G j z with hT
  have hcn : ∀ j, ‖c j‖ = 1 / 2 ^ (j + 1) / M j := fun j => by
    rw [hc, Complex.norm_real, Real.norm_of_nonneg]
    have := hM j; positivity
  have hsumhalf : Summable fun j : ℕ => (1 : ℝ) / 2 ^ (j + 1) := by
    refine summable_geometric_two.mul_left (1 / 2) |>.congr fun j => ?_
    rw [pow_succ, div_pow, one_pow]
    ring
  have htsumhalf : ∑' j : ℕ, (1 : ℝ) / 2 ^ (j + 1) = 1 := by
    have : (fun j : ℕ => (1 : ℝ) / 2 ^ (j + 1)) = fun j => 1 / 2 * (1 / 2) ^ j := by
      funext j
      rw [pow_succ, div_pow, one_pow]
      ring
    rw [this, tsum_mul_left, tsum_geometric_two]
    norm_num
  set B : ℝ → ℝ := fun r => r * (CK * Real.exp (4 * √r) / m0) with hB
  have hBnn : ∀ r, 0 ≤ r → 0 ≤ B r := fun r hr => by
    have := CK_pos
    simp only [hB]; positivity
  have hTb : ∀ j z, ‖T j z‖ ≤ 1 / 2 ^ (j + 1) * B ‖z‖ := by
    intro j z
    have hMj := hM j
    have ha0 : 0 < a j := lt_trans two_pos (ha2 j)
    have hCK := CK_pos
    have h1 : ‖G j z‖ / M j ≤ B ‖z‖ := by
      rw [div_le_iff₀ hMj]
      refine (hGbd j z).trans ?_
      have e : B ‖z‖ * M j = ‖z‖ * (CK * Real.exp (4 * √‖z‖) * (M j / m0)) := by
        simp only [hB]; ring
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg z)
      refine (div_le_self (by positivity) (le_trans one_le_two (ha2 j).le)).trans ?_
      exact le_mul_of_one_le_right (by positivity) ((one_le_div hm0).2 (hMm j))
    rw [hT]
    simp only
    rw [norm_mul, hcn]
    calc 1 / 2 ^ (j + 1) / M j * ‖G j z‖ = 1 / 2 ^ (j + 1) * (‖G j z‖ / M j) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have hBmono : ∀ r s, 0 ≤ r → r ≤ s → B r ≤ B s := by
    intro r s hr hrs
    have := CK_pos
    simp only [hB]
    exact mul_le_mul hrs (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hrs) (by norm_num)))
      CK_pos.le) hm0.le) (by positivity) (hr.trans hrs)
  have hsum : ∀ z, Summable fun j => T j z := fun z =>
    Summable.of_norm_bounded (hsumhalf.mul_right (B ‖z‖)) fun j => hTb j z
  set F : ℂ → ℂ := fun z => 1 + ∑' j, T j z with hF
  have hTd : ∀ j, Differentiable ℂ (T j) := fun j => (hGd j).const_mul _
  have hball : ∀ z : ℂ, ∀ j, ∀ w ∈ Metric.ball (0 : ℂ) (‖z‖ + 1),
      ‖T j w‖ ≤ 1 / 2 ^ (j + 1) * B (‖z‖ + 1) := by
    intro z j w hw
    rw [mem_ball_zero_iff] at hw
    exact (hTb j w).trans (mul_le_mul_of_nonneg_left (hBmono _ _ (norm_nonneg _) hw.le)
      (by positivity))
  have hderiv : ∀ z, HasSum (fun j => deriv (T j) z) (deriv F z) ∧ DifferentiableAt ℂ F z := by
    intro z
    have hz : z ∈ Metric.ball (0 : ℂ) (‖z‖ + 1) := by simp
    have h1 := Complex.hasSum_deriv_of_summable_norm (F := T)
      (hsumhalf.mul_right (B (‖z‖ + 1))) (fun j => (hTd j).differentiableOn)
      Metric.isOpen_ball (hball z) hz
    have h2 := Complex.differentiableOn_tsum_of_summable_norm (F := T)
      (hsumhalf.mul_right (B (‖z‖ + 1))) (fun j => (hTd j).differentiableOn)
      Metric.isOpen_ball (hball z)
    have h3 : DifferentiableAt ℂ (fun w => ∑' j, T j w) z :=
      h2.differentiableAt (Metric.isOpen_ball.mem_nhds hz)
    refine ⟨?_, h3.const_add 1⟩
    rw [hF]
    rwa [deriv_const_add]
  have hFd : Differentiable ℂ F := fun z => (hderiv z).2
  have hFx : ∀ x : ℝ, F x = ((1 + ∑' j, 1 / 2 ^ (j + 1) / M j * (G j x).re : ℝ) : ℂ) := by
    intro x
    rw [hF]
    simp only
    rw [ofReal_add, ofReal_one, ofReal_tsum]
    congr 1
    refine tsum_congr fun j => ?_
    have : G j x = ((G j x).re : ℂ) := Complex.ext (by simp) (by simpa using hGr j x)
    rw [hT, hc]
    simp only
    rw [ofReal_mul, ← this]
  set f : ℝ → ℝ := fun x => (F x).re with hf
  have hfx : ∀ x : ℝ, f x = 1 + ∑' j, 1 / 2 ^ (j + 1) / M j * (G j x).re := fun x => by
    rw [hf]; simp only; rw [hFx, ofReal_re]
  have hterm : ∀ x : ℝ, 0 ≤ x → ∀ j, 0 ≤ 1 / 2 ^ (j + 1) / M j * (G j x).re ∧
      1 / 2 ^ (j + 1) / M j * (G j x).re ≤ 1 / 2 ^ (j + 1) := by
    intro x hx j
    have hMj := hM j
    obtain ⟨h1, h2⟩ := hGrange j x hx
    refine ⟨mul_nonneg (by positivity) h1, ?_⟩
    calc 1 / 2 ^ (j + 1) / M j * (G j x).re ≤ 1 / 2 ^ (j + 1) / M j * M j :=
          mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = 1 / 2 ^ (j + 1) := div_mul_cancel₀ _ hMj.ne'
  have hsx : ∀ x : ℝ, 0 ≤ x → Summable fun j => 1 / 2 ^ (j + 1) / M j * (G j x).re :=
    fun x hx => Summable.of_nonneg_of_le (fun j => (hterm x hx j).1)
      (fun j => (hterm x hx j).2) hsumhalf
  have hf0 : f 0 = 1 := by
    rw [hfx]; simp [hG0]
  have hfrange : ∀ x, 0 ≤ x → f x ∈ Icc (1 : ℝ) 2 := by
    intro x hx
    rw [hfx]
    have h1 : 0 ≤ ∑' j, 1 / 2 ^ (j + 1) / M j * (G j x).re :=
      tsum_nonneg fun j => (hterm x hx j).1
    have h2 := (hsx x hx).tsum_le_tsum (fun j => (hterm x hx j).2) hsumhalf
    rw [htsumhalf] at h2
    exact ⟨by linarith, by linarith⟩
  have hfinc : ∀ (j : ℕ) (x y : ℝ), 0 ≤ x → x ≤ y →
      1 / 2 ^ (j + 1) / M j * ((G j y).re - (G j x).re) ≤ f y - f x := by
    intro j x y hx hxy
    have hy := hx.trans hxy
    rw [hfx, hfx, add_sub_add_left_eq_sub, ← (hsx y hy).tsum_sub (hsx x hx), mul_sub]
    refine ((hsx y hy).sub (hsx x hx)).le_tsum j fun i _ => ?_
    have hMi := hM i
    rw [← mul_sub]
    exact mul_nonneg (by positivity) (sub_nonneg.2 (hGmono i hx hy hxy))
  have hfmono : MonotoneOn f (Ici 0) := by
    intro x hx y _ hxy
    have h1 := hfinc 0 x y hx hxy
    have hM0' := hM 0
    have h2 : 0 ≤ 1 / 2 ^ (0 + 1) / M 0 * ((G 0 y).re - (G 0 x).re) :=
      mul_nonneg (by positivity) (sub_nonneg.2 (hGmono 0 hx (le_trans hx hxy) hxy))
    linarith
  have hfder : ∀ x : ℝ, 0 ≤ x → 0 < deriv f x := by
    intro x hx
    have h1 : HasDerivAt f (deriv F x).re x := ((hFd x).hasDerivAt).real_of_complex
    rw [h1.deriv]
    have h2 := Complex.reCLM.hasSum (hderiv x).1
    simp only [reCLM_apply] at h2
    have h3 : ∀ j, 0 < (deriv (T j) x).re := by
      intro j
      obtain ⟨e, he, he'⟩ := hGder j x hx
      have h4 : deriv (T j) x = c j * deriv (G j) x := deriv_const_mul _ (hGd j x)
      rw [h4, he', hc]
      simp only
      rw [← ofReal_mul, ofReal_re]
      have := hM j
      positivity
    rw [← h2.tsum_eq]
    exact h2.summable.tsum_pos (fun j => (h3 j).le) 0 (h3 0)
  have hflim : Tendsto f atTop (𝓝 2) := by
    have h1 : Tendsto (fun x : ℝ => ∑' j, 1 / 2 ^ (j + 1) / M j * (G j x).re) atTop
        (𝓝 (∑' j : ℕ, (1 : ℝ) / 2 ^ (j + 1))) := by
      refine tendsto_tsum_of_dominated_convergence (bound := fun j : ℕ => (1 : ℝ) / 2 ^ (j + 1))
        hsumhalf (fun j => ?_) ?_
      · have := (hGlim j).const_mul (1 / 2 ^ (j + 1) / M j)
        rwa [div_mul_cancel₀ _ (hM j).ne'] at this
      · filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx j
        rw [Real.norm_of_nonneg (hterm x hx j).1]
        exact (hterm x hx j).2
    rw [htsumhalf] at h1
    have h2 := h1.const_add 1
    rw [show (1 : ℝ) + 1 = 2 by norm_num] at h2
    exact h2.congr fun x => (hfx x).symm
  have hfim : ∀ x : ℝ, (F x).im = 0 := fun x => by rw [hFx, ofReal_im]
  -- the lower bounds
  have hlow : ∀ h : ℝ → ℝ, (MonotoneOn h (Ici 0) ∨ AntitoneOn h (Ici 0)) →
      (∀ x, 0 ≤ x → h x ∈ Icc (1 / 2 : ℝ) 2) →
      (∀ x y, 0 ≤ x → x ≤ y → (f y - f x) / 4 ≤ |h y - h x|) →
      ∀ n, N 0 ≤ n → ENNReal.ofReal (η n) ≤ R n h := by
    intro h hmono hrange hchange n hn
    have hex : ∃ j, n < N (j + 1) := ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (hNmono.id_le _)⟩
    set j := Nat.find hex with hj
    have hjn : n < N (j + 1) := Nat.find_spec hex
    have hNj : N j ≤ n := by
      rcases Nat.eq_zero_or_pos j with h0 | h0
      · rw [h0]; exact hn
      · have := Nat.find_min hex (show j - 1 < j by omega)
        rw [show j - 1 + 1 = j by omega] at this
        exact not_lt.1 this
    refine le_trans (ENNReal.ofReal_le_ofReal (hNη j n hNj)) (le_of_not_gt fun hR => ?_)
    have haj := ha2 j
    have hx1 : (0 : ℝ) ≤ (a j - 1) ^ 2 := sq_nonneg _
    have hxy : (a j - 1) ^ 2 ≤ (a j + 1) ^ 2 := by nlinarith
    have hinc : d j / 4 ≤ |h ((a j + 1) ^ 2) - h ((a j - 1) ^ 2)| := by
      refine le_trans ?_ (hchange _ _ hx1 hxy)
      refine div_le_div_of_nonneg_right (le_trans ?_ (hfinc j _ _ hx1 hxy)) (by norm_num)
      have hMj := hM j
      have h1 := hGrise j
      have h2 : m0 / M0 ≤ ((G j (((a j + 1) ^ 2 : ℝ))).re - (G j (((a j - 1) ^ 2 : ℝ))).re)
          / M j := div_le_div₀ (hm0.le.trans h1) h1 hMj (hMM j)
      have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 / 2 ^ (j + 1) by positivity)
      refine le_trans (le_of_eq ?_) (h3.trans (le_of_eq ?_))
      · simp only [hd]; ring
      · ring
    have hob := obstruction hmono hrange haj (hd0 j) (hd1 j) hinc hR
    have hlog := halog j
    have hdj := hd0 j
    rw [div_lt_iff₀ hdj] at hlog
    have hNn : (n : ℝ) ≤ N (j + 1) := by exact_mod_cast hjn.le
    have h1 := mul_le_mul_of_nonneg_left hNn (show (0 : ℝ) ≤ π ^ 2 by positivity)
    nlinarith
  -- growth
  have hFbd : ∀ z, ‖F z‖ ≤ 1 + B ‖z‖ := by
    intro z
    rw [hF]
    refine (norm_add_le _ _).trans (add_le_add (by simp) ?_)
    refine (tsum_of_norm_bounded (hsumhalf.mul_right (B ‖z‖)).hasSum fun j => hTb j z).trans ?_
    rw [tsum_mul_right, htsumhalf, one_mul]
  have hFne : ∃ z, F z ≠ F 0 := by
    obtain ⟨x, hx, hx0⟩ := ((hflim.eventually_const_lt (show (3 / 2 : ℝ) < 2 by norm_num)).and
      (eventually_ge_atTop (0 : ℝ))).exists
    refine ⟨x, fun h => ?_⟩
    have : f x = f 0 := by rw [hf]; simp only [ofReal_zero]; rw [h]
    linarith
  have hFray : ∃ A, ∀ x : ℝ, 0 ≤ x → ‖F x‖ ≤ A := ⟨2, fun x hx => by
    rw [hFx, Complex.norm_real, Real.norm_eq_abs, ← hfx]
    have := hfrange x hx
    rw [abs_of_nonneg (by linarith [this.1])]
    exact this.2⟩
  have hup : ∀ᶠ r in atTop, Real.log (maxMod F r) ≤ 5 * r ^ (1 / 2 : ℝ) := by
    set C := 1 + CK / m0 with hC
    have hCK := CK_pos
    have hC1 : 1 ≤ C := by rw [hC]; have : 0 ≤ CK / m0 := by positivity
                           linarith
    have hsm : ∀ᶠ r : ℝ in atTop, Real.log C + Real.log r ≤ √r := by
      have h1 : Tendsto (fun r : ℝ => Real.log r / √r) atTop (𝓝 0) := by
        have := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).tendsto_div_nhds_zero
        refine this.congr fun r => ?_
        rw [Real.sqrt_eq_rpow]
      filter_upwards [h1.eventually_le_const (show (0 : ℝ) < 1 / 2 by norm_num),
        Real.tendsto_sqrt_atTop.eventually_ge_atTop (2 * Real.log C),
        eventually_gt_atTop (0 : ℝ)] with r h2 h3 h4
      rw [div_le_iff₀ (Real.sqrt_pos.2 h4)] at h2
      linarith
    filter_upwards [hsm, eventually_ge_atTop (1 : ℝ)] with r h1 h2
    have hr0 : 0 < r := by linarith
    have hE : 1 ≤ Real.exp (4 * √r) := Real.one_le_exp (by positivity)
    have h3 : maxMod F r ≤ C * r * Real.exp (4 * √r) := by
      refine maxMod_le (by positivity) fun z hz => (hFbd z).trans ?_
      rw [hz, hC]
      have h4 : (1 : ℝ) ≤ r * Real.exp (4 * √r) := one_le_mul_of_one_le_of_one_le h2 hE
      have e : B r = CK / m0 * (r * Real.exp (4 * √r)) := by simp only [hB]; ring
      rw [e]
      nlinarith
    rw [← Real.sqrt_eq_rpow]
    rcases (maxMod_nonneg F r).eq_or_lt with h0 | h0
    · rw [← h0, Real.log_zero]; positivity
    refine (Real.log_le_log h0 h3).trans ?_
    rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul (by positivity) hr0.ne',
      Real.log_exp]
    linarith
  obtain ⟨b, hb, hfreq⟩ := exists_frequently_sqrt_le_log hFd hFray hFne
  obtain ⟨σ, hσ, hot⟩ := exists_hasOrderType hup hb hfreq
  -- dilation to the prescribed type
  set s : ℝ := (τ / σ) ^ 2 with hs
  have hs0 : 0 < s := by rw [hs]; positivity
  have hsr : s ^ (1 / 2 : ℝ) = τ / σ := by
    rw [hs, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
  have hgf : (fun t : ℝ => (F (s * t)).re) = fun t => f (s * t) := by
    funext t
    rw [hf]
    simp only [ofReal_mul]
  refine ⟨fun z => F (s * z), hFd.comp (differentiable_id.const_mul _), fun x => ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · show (F (s * x)).im = 0
    rw [← ofReal_mul]; exact hfim _
  · have := hot.comp_mul hs0
    rwa [hsr, mul_div_cancel₀ _ hσ.ne'] at this
  · simpa [hf] using hf0
  · intro x hx
    rw [hgf]
    have h1 : HasDerivAt f (deriv f (s * x)) (s * x) :=
      (((hFd _).hasDerivAt).real_of_complex).differentiableAt.hasDerivAt
    have h2 := h1.comp x ((hasDerivAt_id x).const_mul s)
    have h3 : deriv (fun t => f (s * t)) x = deriv f (s * x) * s := by
      simpa [Function.comp_def] using h2.deriv
    rw [h3]
    exact mul_pos (hfder _ (mul_nonneg hs0.le hx)) hs0
  · rw [hgf]
    exact hflim.comp (tendsto_id.const_mul_atTop hs0)
  · filter_upwards [eventually_ge_atTop (N 0)] with n hn
    have e : ∀ x : ℝ, (F (s * x)).re = f (s * x) := fun x => congrFun hgf x
    simp only [e]
    rw [R_comp_mul n hs0 (fun y => (f y)⁻¹), R_comp_mul n hs0 f,
      R_comp_mul n hs0 (fun y => (3 - f y)⁻¹), R_comp_mul n hs0 (fun y => 3 - f y)]
    have hmem : ∀ x : ℝ, 0 ≤ x → x ∈ Ici (0 : ℝ) := fun _ h => h
    have hinv : ∀ u v : ℝ, u ∈ Icc (1 : ℝ) 2 → v ∈ Icc (1 : ℝ) 2 → u ≤ v →
        (v - u) / 4 ≤ u⁻¹ - v⁻¹ := by
      intro u v hu hv huv
      have hu0 : 0 < u := by linarith [hu.1]
      have hv0 : 0 < v := by linarith [hv.1]
      rw [inv_sub_inv hu0.ne' hv0.ne']
      exact div_le_div_of_nonneg_left (by linarith) (by positivity)
        (by nlinarith [hu.2, hv.2])
    have hfi : ∀ x y, 0 ≤ x → x ≤ y → f x ≤ f y := fun x y hx hxy =>
      hfmono (hmem x hx) (hmem y (hx.trans hxy)) hxy
    have h3m : ∀ x, 0 ≤ x → 3 - f x ∈ Icc (1 : ℝ) 2 := fun x hx =>
      ⟨by linarith [(hfrange x hx).2], by linarith [(hfrange x hx).1]⟩
    have hw : ∀ u : ℝ, u ∈ Icc (1 : ℝ) 2 → u ∈ Icc (1 / 2 : ℝ) 2 := fun u hu =>
      ⟨le_trans (by norm_num) hu.1, hu.2⟩
    have hiv : ∀ u : ℝ, u ∈ Icc (1 : ℝ) 2 → u⁻¹ ∈ Icc (1 / 2 : ℝ) 2 := by
      intro u hu
      have hu0 : 0 < u := by linarith [hu.1]
      refine ⟨?_, (inv_le_one_of_one_le₀ hu.1).trans one_le_two⟩
      rw [one_div]
      exact inv_anti₀ hu0 hu.2
    refine ⟨?_, ?_, ?_, ?_⟩
    · refine hlow _ (Or.inr fun x hx y hy hxy => ?_) (fun x hx => hiv _ (hfrange x hx))
        (fun x y hx hxy => ?_) n hn
      · exact inv_anti₀ (by linarith [(hfrange x hx).1]) (hfi x y hx hxy)
      · rw [abs_sub_comm]
        exact (hinv _ _ (hfrange x hx) (hfrange y (hx.trans hxy)) (hfi x y hx hxy)).trans
          (le_abs_self _)
    · refine hlow _ (Or.inl hfmono) (fun x hx => hw _ (hfrange x hx)) (fun x y hx hxy => ?_) n hn
      have := hfi x y hx hxy
      rw [abs_of_nonneg (by linarith)]
      linarith
    · refine hlow _ (Or.inl fun x hx y hy hxy => ?_) (fun x hx => hiv _ (h3m x hx))
        (fun x y hx hxy => ?_) n hn
      · exact inv_anti₀ (by linarith [(h3m y hy).1]) (by linarith [hfi x y hx hxy])
      · have hy := hx.trans hxy
        have := hinv _ _ (h3m y hy) (h3m x hx) (by linarith [hfi x y hx hxy])
        refine le_trans (le_of_eq (by ring)) (this.trans (le_abs_self _))
    · refine hlow _ (Or.inr fun x hx y hy hxy => ?_) (fun x hx => hw _ (h3m x hx))
        (fun x y hx hxy => ?_) n hn
      · show 3 - f y ≤ 3 - f x
        linarith [hfi x y hx hxy]
      · have := hfi x y hx hxy
        rw [abs_of_nonpos (by linarith)]
        linarith

end ErdosReddyRational
