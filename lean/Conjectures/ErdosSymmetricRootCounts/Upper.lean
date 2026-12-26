import Conjectures.ErdosSymmetricRootCounts.Basic
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

/-!
# The upper bound at densities `d ≥ 1`, at every degree

`‖P (cos θ)‖ ≤ sqrt ((t₁ + 1/κ) / R) · exp (d t₁ - K(d) R) · ‖P‖`, `κ = 2d/π`,
`K(d) = κ log cot (π / (4 d))`.
-/

namespace ErdosSymmetricRootCounts

open Polynomial Real MeasureTheory Metric
open scoped Classical

/-- The exponential rate. -/
noncomputable def rate (d : ℝ) : ℝ :=
  2 * d / π * Real.log (Real.cos (π / (4 * d)) / Real.sin (π / (4 * d)))

/-- Averaging `1 - {u}` against `du/u` costs at most one half. -/
lemma integral_half_sub_fract_nonneg {a X : ℝ} {m : ℕ} (hm : 1 ≤ m) (hX : (m : ℝ) ≤ X)
    (_ha : a = m) : 0 ≤ ∫ u in a..X, (1 / 2 - Int.fract u) / u := by
  subst a
  have hint : ∀ b c : ℝ, 0 < b → b ≤ c →
      IntervalIntegrable (fun u : ℝ => (1 / 2 - Int.fract u) / u) volume b c := by
    intro b c hb hbc
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hbc]
    refine Measure.integrableOn_of_bounded (M := 2 / b) measure_Ioc_lt_top.ne ?_ ?_
    · exact ((measurable_const.sub measurable_fract).div measurable_id).aestronglyMeasurable
    · refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu => ?_
      have hu0 : 0 < u := hb.trans hu.1
      rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hu0]
      refine div_le_div₀ (by norm_num) ?_ hb hu.1.le
      have h1 := Int.fract_nonneg u
      have h2 := Int.fract_lt_one u
      exact abs_le.2 ⟨by linarith, by linarith⟩
  have piece : ∀ k : ℕ, 1 ≤ k → ∀ y : ℝ, 0 ≤ y → y ≤ 1 →
      0 ≤ ∫ u in (k : ℝ)..(k + y), (1 / 2 - Int.fract u) / u := by
    intro k hk y hy0 hy1
    have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
    have hle : (k : ℝ) ≤ k + y := by linarith
    have e : ∫ u in (k : ℝ)..(k + y), (1 / 2 - (u - k)) / (k + 1 / 2) = y * (1 - y) / 2 / (k + 1 / 2) := by
      rw [intervalIntegral.integral_div, intervalIntegral.integral_sub intervalIntegrable_const
        (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const,
        intervalIntegral.integral_sub intervalIntegral.intervalIntegrable_id
          intervalIntegrable_const, integral_id, intervalIntegral.integral_const]
      simp only [smul_eq_mul]
      ring
    have h0 : 0 ≤ y * (1 - y) / 2 / (k + 1 / 2) :=
      div_nonneg (div_nonneg (mul_nonneg hy0 (by linarith)) (by norm_num)) (by positivity)
    rw [← e] at h0
    refine h0.trans (intervalIntegral.integral_mono_on_of_le_Ioo hle
      (Continuous.intervalIntegrable (by fun_prop) _ _) (hint _ _ hk0 hle) fun u hu => ?_)
    have hfr : Int.fract u = u - k := by
      rw [Int.fract_eq_iff]
      exact ⟨by linarith [hu.1], by linarith [hu.2], k, by push_cast; ring⟩
    have hu0 : 0 < u := hk0.trans hu.1
    rw [hfr, div_le_div_iff₀ (by positivity) hu0]
    nlinarith [sq_nonneg (u - k - 1 / 2)]
  have full : ∀ j : ℕ, 0 ≤ ∫ u in (m : ℝ)..(m + j : ℕ), (1 / 2 - Int.fract u) / u := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have h1 : (0 : ℝ) < m := by exact_mod_cast hm
      have h2 : (m : ℝ) ≤ (m + j : ℕ) := by exact_mod_cast Nat.le_add_right m j
      have h3 : ((m + j : ℕ) : ℝ) ≤ (m + (j + 1) : ℕ) := by exact_mod_cast (by omega)
      rw [← intervalIntegral.integral_add_adjacent_intervals (hint _ _ h1 h2)
        (hint _ _ (h1.trans_le h2) h3)]
      refine add_nonneg ih ?_
      have e : ((m + (j + 1) : ℕ) : ℝ) = ((m + j : ℕ) : ℝ) + 1 := by push_cast; ring
      rw [e]
      exact piece (m + j) (by omega) 1 zero_le_one le_rfl
  set j := ⌊X - m⌋₊ with hj
  have hj1 : (j : ℝ) ≤ X - m := Nat.floor_le (by linarith)
  have hj2 : X - m < j + 1 := Nat.lt_floor_add_one _
  have h1 : (0 : ℝ) < m := by exact_mod_cast hm
  have h2 : (m : ℝ) ≤ (m + j : ℕ) := by exact_mod_cast Nat.le_add_right m j
  have h3 : ((m + j : ℕ) : ℝ) ≤ X := by push_cast; linarith
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint _ _ h1 h2)
    (hint _ _ (h1.trans_le h2) h3)]
  refine add_nonneg (full j) ?_
  have e : X = ((m + j : ℕ) : ℝ) + (X - m - j) := by push_cast; ring
  have := piece (m + j) (by omega) (X - m - j) (by linarith) (by linarith)
  rwa [← e] at this

/-- The rounding term. -/
lemma log_le_integral_rounding {κ t₁ R : ℝ} (hκ : 0 < κ) (ht₁ : 0 < t₁) (hR : t₁ < R) :
    1 / 2 * Real.log (R / (t₁ + 1 / κ)) ≤ ∫ t in t₁..R, (1 - Int.fract (κ * t)) / t := by
  have hR0 : 0 < R := ht₁.trans hR
  have hm : 1 ≤ ⌈κ * t₁⌉₊ := Nat.one_le_iff_ne_zero.2 (by
    have : 0 < κ * t₁ := mul_pos hκ ht₁
    exact (Nat.ceil_pos.2 this).ne')
  set m := ⌈κ * t₁⌉₊ with hmd
  have hm1 : κ * t₁ ≤ m := Nat.le_ceil _
  have hm2 : (m : ℝ) < κ * t₁ + 1 := Nat.ceil_lt_add_one (mul_pos hκ ht₁).le
  have hq : R / (t₁ + 1 / κ) = κ * R / (κ * t₁ + 1) := by field_simp
  have hint : ∀ b c : ℝ, 0 < b → b ≤ c →
      IntervalIntegrable (fun u : ℝ => (1 - Int.fract u) / u) volume b c := by
    intro b c hb hbc
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hbc]
    refine Measure.integrableOn_of_bounded (M := 1 / b) measure_Ioc_lt_top.ne ?_ ?_
    · exact ((measurable_const.sub measurable_fract).div measurable_id).aestronglyMeasurable
    · refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu => ?_
      have hu0 : 0 < u := hb.trans hu.1
      rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hu0]
      refine div_le_div₀ (by norm_num) ?_ hb hu.1.le
      have h1 := Int.fract_nonneg u
      have h2 := Int.fract_lt_one u
      exact abs_le.2 ⟨by linarith, by linarith⟩
  have hsub : ∫ t in t₁..R, (1 - Int.fract (κ * t)) / t =
      ∫ u in κ * t₁..κ * R, (1 - Int.fract u) / u := by
    have h := intervalIntegral.integral_comp_mul_left (a := t₁) (b := R)
      (fun u : ℝ => (1 - Int.fract u) / u) hκ.ne'
    have e : (fun t : ℝ => (1 - Int.fract (κ * t)) / t) =
        fun t => κ * ((1 - Int.fract (κ * t)) / (κ * t)) := by
      funext t
      rcases eq_or_ne t 0 with rfl | ht
      · simp
      · field_simp
    rw [e, intervalIntegral.integral_const_mul, h, smul_eq_mul, mul_inv_cancel_left₀ hκ.ne']
  have hnonneg : ∀ b c : ℝ, 0 ≤ b → b ≤ c → 0 ≤ ∫ u in b..c, (1 - Int.fract u) / u := by
    intro b c hb hbc
    refine intervalIntegral.integral_nonneg hbc fun u hu => ?_
    exact div_nonneg (by linarith [Int.fract_lt_one u]) (hb.trans hu.1)
  rw [hsub, hq]
  have hκt : 0 < κ * t₁ := mul_pos hκ ht₁
  have hκR : κ * t₁ ≤ κ * R := mul_le_mul_of_nonneg_left hR.le hκ.le
  have hκR0 : 0 < κ * R := mul_pos hκ hR0
  rcases le_or_gt (κ * R) m with h | h
  · have h1 : Real.log (κ * R / (κ * t₁ + 1)) ≤ 0 := by
      refine Real.log_nonpos (by positivity) ?_
      rw [div_le_one (by positivity)]
      linarith
    linarith [hnonneg _ _ hκt.le hκR]
  have hm0 : (0 : ℝ) < m := hκt.trans_le hm1
  rw [← intervalIntegral.integral_add_adjacent_intervals (hint _ _ hκt hm1) (hint _ _ hm0 h.le)]
  have h1 := hnonneg _ _ hκt.le hm1
  have h2 := integral_half_sub_fract_nonneg hm h.le rfl
  have h3 : ∫ u in (m : ℝ)..κ * R, (1 - Int.fract u) / u =
      (∫ u in (m : ℝ)..κ * R, (1 / 2 - Int.fract u) / u) +
        1 / 2 * Real.log (κ * R / m) := by
    have hinv : IntervalIntegrable (fun u : ℝ => u⁻¹) volume m (κ * R) := by
      refine intervalIntegral.intervalIntegrable_inv (fun u hu => ?_) continuousOn_id
      rw [Set.uIcc_of_le h.le] at hu
      exact (hm0.trans_le hu.1).ne'
    have hhalf : IntervalIntegrable (fun u : ℝ => (1 / 2 - Int.fract u) / u) volume m (κ * R) := by
      have := (hint _ _ hm0 h.le).sub (hinv.const_mul (1 / 2))
      refine this.congr fun u _ => ?_
      ring
    rw [← integral_inv_of_pos hm0 hκR0, ← intervalIntegral.integral_const_mul,
      ← intervalIntegral.integral_add hhalf (hinv.const_mul _)]
    exact intervalIntegral.integral_congr fun u _ => by ring
  have h4 : Real.log (κ * R / (κ * t₁ + 1)) ≤ Real.log (κ * R / m) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_left hκR0.le hm0 hm2.le)
  linarith

/-- The upper bound, under the count of lifted roots. -/
theorem upper_bound {P : ℂ[X]} {n : ℕ} (hn : 1 ≤ n) (hP0 : P ≠ 0)
    (hP : P.natDegree ≤ n) {θ d t₁ R : ℝ} (hd : 1 ≤ d) (ht₁ : 0 < t₁) (hR : t₁ < R)
    (hcount : ∀ t, t₁ < t → t < R → 2 * d * t / π < (liftCount P n θ t : ℝ)) :
    ‖P.eval (Real.cos θ : ℂ)‖ ≤ Real.sqrt ((t₁ + 1 / (2 * d / π)) / R) *
      Real.exp (d * t₁ - rate d * R) * intervalNorm P := by
  have hM := intervalNorm_pos hP0
  have hR0 : 0 < R := ht₁.trans hR
  set F : ℂ → ℂ := fun z => P.eval (Complex.cos (θ + z / n)) with hF
  have hF0 : F 0 = P.eval (Real.cos θ : ℂ) := by simp [hF]
  rw [← hF0]
  rcases eq_or_ne (F 0) 0 with h0 | h0
  · rw [h0, norm_zero]
    positivity
  set α : ℝ := π / (2 * d) with hα
  have hpi := pi_pos
  have hd0 : 0 < d := by linarith
  have hα0 : 0 < α := by positivity
  have hα1 : α ≤ π / 2 := by
    rw [hα]
    exact div_le_div_of_nonneg_left hpi.le two_pos (by linarith)
  have hsin : 0 < Real.sin α := Real.sin_pos_of_pos_of_lt_pi hα0 (by linarith)
  set T : ℝ := R / Real.sin α with hT
  have hT0 : 0 < T := div_pos hR0 hsin
  have hRT : R ≤ T := by
    rw [hT, le_div_iff₀ hsin]
    exact mul_le_of_le_one_right hR0.le (Real.sin_le_one _)
  set g : ℂ → ℂ → ℂ := fun a z => Complex.cos (θ + z / n) - a with hg
  have hprod : ∀ z, F z = P.leadingCoeff * (P.roots.map fun a => g a z).prod := by
    intro z
    have h := (IsAlgClosed.splits P).eq_prod_roots
    simp only [hF]
    conv_lhs => rw [h]
    rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map]
    simp [hg]
  set τ : ℂ → ℝ := fun a => |minLift n θ a| with hτ
  set p : ℂ → Prop := fun a => a ∈ lifted P n θ ∧ τ a < R with hp
  set S := P.roots.filter p with hS
  set w : ℂ → ℝ := fun a => minLift n θ a / (T + Real.sqrt (T ^ 2 - minLift n θ a ^ 2)) with hw
  set Z : ℂ → ℂ := fun v => 2 * T * v / (1 + v ^ 2) with hZ
  set H : ℂ → ℂ := fun v => T * (1 - v ^ 2) / (1 + v ^ 2) with hH
  have hne : ∀ v : ℂ, ‖v‖ < 1 → 1 + v ^ 2 ≠ 0 := by
    intro v hv h
    have : ‖v ^ 2‖ = 1 := by
      rw [show v ^ 2 = -1 by linear_combination h, norm_neg, norm_one]
    rw [norm_pow] at this
    exact (pow_lt_one₀ (norm_nonneg v) hv two_ne_zero).ne this
  have hdiff : ∀ v : ℂ, ‖v‖ < 1 → DifferentiableAt ℂ Z v ∧ DifferentiableAt ℂ H v := by
    intro v hv
    have := hne v hv
    exact ⟨by simp only [hZ]; fun_prop (disch := assumption),
      by simp only [hH]; fun_prop (disch := assumption)⟩
  have hgZ : ∀ a, DifferentiableOn ℂ (fun v => g a (Z v)) (ball 0 1) := by
    intro a v hv
    rw [mem_ball_zero_iff] at hv
    have := (hdiff v hv).1
    refine DifferentiableAt.differentiableWithinAt ?_
    simp only [hg]
    fun_prop
  have hfacts : ∀ a ∈ S, |w a| < 1 ∧ w a ≠ 0 ∧ g a (Z (w a)) = 0 ∧
      0 < τ a ∧ τ a < R ∧ |w a| = (Real.exp (Real.log ((T + Real.sqrt (T ^ 2 - τ a ^ 2)) / τ a)))⁻¹ := by
    intro a ha
    obtain ⟨har, hal, haR⟩ := Multiset.mem_filter.1 ha
    set s := minLift n θ a with hs
    have hsl := minLift_spec hal
    rw [← hs] at hsl
    have hs0 : s ≠ 0 := by
      intro hz
      rw [hz] at hsl
      apply h0
      have hga : g a 0 = 0 := by
        simp only [hg, sub_eq_zero]
        conv_rhs => rw [hsl]
        push_cast
        ring_nf
      rw [hprod, Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨a, har, hga⟩), mul_zero]
    have hsR : |s| < R := haR
    have hsT : |s| < T := hsR.trans_le hRT
    have hs2 : 0 ≤ T ^ 2 - s ^ 2 := by
      have := sq_le_sq' (abs_lt.1 hsT).1.le (abs_lt.1 hsT).2.le
      linarith
    set q := Real.sqrt (T ^ 2 - s ^ 2) with hq
    have hq0 : 0 ≤ q := Real.sqrt_nonneg _
    have hq2 : q ^ 2 = T ^ 2 - s ^ 2 := Real.sq_sqrt hs2
    have hTq : 0 < T + q := by linarith
    have hwa : w a = s / (T + q) := rfl
    have habs : |w a| = |s| / (T + q) := by rw [hwa, abs_div, abs_of_pos hTq]
    have hw1 : |w a| < 1 := by
      rw [habs, div_lt_one hTq]
      linarith
    have hw0 : w a ≠ 0 := by
      rw [hwa]
      exact div_ne_zero hs0 hTq.ne'
    have hZw : Z (w a) = (s : ℂ) := by
      have h1 : (w a) * 2 * T = s * (1 + (w a) ^ 2) := by
        rw [hwa]
        field_simp
        linear_combination (-1) * hq2
      have h2 : (1 : ℂ) + (w a : ℂ) ^ 2 ≠ 0 := by
        have : (0 : ℝ) < 1 + (w a) ^ 2 := by positivity
        exact_mod_cast this.ne'
      simp only [hZ]
      rw [div_eq_iff h2]
      have := congrArg (fun x : ℝ => (x : ℂ)) h1
      push_cast at this
      linear_combination this
    refine ⟨hw1, hw0, ?_, abs_pos.2 hs0, hsR, ?_⟩
    · rw [hZw]
      simp only [hg, sub_eq_zero]
      conv_rhs => rw [hsl]
      push_cast
      rfl
    · have hτs : τ a = |s| := rfl
      rw [habs, hτs, sq_abs, ← hq, Real.exp_log (div_pos hTq (abs_pos.2 hs0)), inv_div]
  set k : ℂ → ℂ → ℂ := fun a => dslope (fun v => g a (Z v)) (w a) with hk
  have hkd : ∀ a ∈ S, DifferentiableOn ℂ (k a) (ball 0 1) := by
    intro a ha
    refine (Complex.differentiableOn_dslope (isOpen_ball.mem_nhds ?_)).2 (hgZ a)
    rw [mem_ball_zero_iff, Complex.norm_real, Real.norm_eq_abs]
    exact (hfacts a ha).1
  have hkey : ∀ a ∈ S, ∀ v : ℂ, g a (Z v) = (v - w a) * k a v := by
    intro a ha v
    have h := sub_smul_dslope (fun v => g a (Z v)) (w a : ℂ) v
    rw [(hfacts a ha).2.2.1, sub_zero, smul_eq_mul] at h
    exact h.symm
  set Q : ℂ → ℂ := fun v => Complex.exp (-H v) * P.leadingCoeff *
    ((P.roots.filter fun a => ¬ p a).map fun a => g a (Z v)).prod *
    (S.map fun a => k a v * (1 - w a * v)).prod with hQ
  have hmprod : ∀ (m : Multiset ℂ) (f : ℂ → ℂ → ℂ), (∀ a ∈ m, DifferentiableOn ℂ (f a) (ball 0 1)) →
      DifferentiableOn ℂ (fun v => (m.map fun a => f a v).prod) (ball 0 1) := by
    intro m f
    induction m using Multiset.induction with
    | empty => simp
    | cons a m ih =>
      intro h
      simp only [Multiset.map_cons, Multiset.prod_cons]
      exact (h a (Multiset.mem_cons_self _ _)).mul (ih fun b hb => h b (Multiset.mem_cons_of_mem hb))
  have hQd : DifferentiableOn ℂ Q (ball 0 1) := by
    refine ((DifferentiableOn.mul (fun v hv => ?_) (hmprod _ _ fun a _ => hgZ a))).mul
      (hmprod _ (fun a v => k a v * (1 - w a * v)) fun a ha => (hkd a ha).mul (by fun_prop))
    rw [mem_ball_zero_iff] at hv
    have := (hdiff v hv).2
    exact DifferentiableAt.differentiableWithinAt (by fun_prop)
  set B : ℂ → ℂ := fun v => (S.map fun a => (v - w a) / (1 - w a * v)).prod with hB
  have hden : ∀ a ∈ S, ∀ v : ℂ, ‖v‖ < 1 → (1 : ℂ) - w a * v ≠ 0 := by
    intro a ha v hv h
    have h1 : ‖(w a : ℂ) * v‖ = 1 := by
      rw [show (w a : ℂ) * v = 1 by linear_combination -h, norm_one]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
    have := mul_le_of_le_one_right (abs_nonneg (w a)) hv.le
    linarith [(hfacts a ha).1]
  have hfac : ∀ v : ℂ, ‖v‖ < 1 → Complex.exp (-H v) * F (Z v) = Q v * B v := by
    intro v hv
    have h1 : (S.map fun a => g a (Z v)) =
        S.map fun a => (k a v * (1 - w a * v)) * ((v - w a) / (1 - w a * v)) := by
      refine Multiset.map_congr rfl fun a ha => ?_
      rw [hkey a ha v, mul_assoc (k a v), mul_div_cancel₀ _ (hden a ha v hv), mul_comm]
    have h2 : (P.roots.map fun a => g a (Z v)).prod =
        (S.map fun a => g a (Z v)).prod * ((P.roots.filter fun a => ¬ p a).map fun a => g a (Z v)).prod := by
      rw [← Multiset.prod_add, ← Multiset.map_add, hS, Multiset.filter_add_not]
    rw [hprod, h2, h1, Multiset.prod_map_mul]
    simp only [hQ, hB]
    ring
  have hHre : ∀ v : ℂ, ‖v‖ < 1 → |(Z v).im| ≤ (H v).re := by
    intro v hv
    have h1 := hne v hv
    have hv2 : v.re ^ 2 + v.im ^ 2 < 1 := by
      have := pow_lt_one₀ (norm_nonneg v) hv two_ne_zero
      rw [Complex.sq_norm, Complex.normSq_apply] at this
      nlinarith
    have key : ∀ e : ℂ, e ^ 2 = -1 → e.re = 0 → |e.im| = 1 → 0 ≤ (H v + e * Z v).re := by
      intro e he hre him
      have h3 : (1 : ℂ) - e * v ≠ 0 := by
        intro h
        apply h1
        linear_combination (1 + e * v) * h + v ^ 2 * he
      have h4 : H v + e * Z v = T * ((1 + e * v) / (1 - e * v)) := by
        simp only [hH, hZ]
        rw [mul_div_assoc', ← add_div, mul_div_assoc', div_eq_div_iff h1 h3]
        linear_combination (-2 * (T : ℂ) * v ^ 2) * he
      rw [h4, Complex.re_ofReal_mul]
      refine mul_nonneg hT0.le ?_
      rw [Complex.div_re, ← add_div]
      refine div_nonneg ?_ (Complex.normSq_nonneg _)
      have he2 : e.im ^ 2 = 1 := by
        rw [← sq_abs, him, one_pow]
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, hre, zero_mul, zero_sub,
        Complex.sub_re, Complex.add_im, Complex.one_im, Complex.mul_im, zero_add, Complex.sub_im]
      nlinarith [congrArg (fun x => x * (v.re ^ 2 + v.im ^ 2)) he2]
    have h5 := key Complex.I Complex.I_sq Complex.I_re (by simp)
    have h6 := key (-Complex.I) (by rw [neg_sq, Complex.I_sq]) (by simp) (by simp)
    simp only [Complex.add_re, neg_mul, Complex.neg_re, Complex.I_mul_re] at h5 h6
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have hGle : ∀ v : ℂ, ‖v‖ < 1 → ‖Complex.exp (-H v) * F (Z v)‖ ≤ intervalNorm P := by
    intro v hv
    have h1 := norm_angular_le P hn hP θ (Z v)
    rw [norm_mul, Complex.norm_exp, Complex.neg_re]
    calc Real.exp (-(H v).re) * ‖F (Z v)‖
        ≤ Real.exp (-(H v).re) * (Real.exp (H v).re * intervalNorm P) := by
          refine mul_le_mul_of_nonneg_left (h1.trans ?_) (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (hHre v hv)) hM.le
      _ = intervalNorm P := by
          rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
  have hQ0 : ‖Q 0‖ ≤ intervalNorm P := by
    set c : ℝ → ℝ := fun ρ => (S.map fun a => 1 - (1 - w a ^ 2) * (1 - ρ ^ 2) / (1 - |w a|) ^ 2).prod
      with hc
    have hcont : Continuous c := by
      simp only [hc]
      refine continuous_multiset_prod _ fun a _ => ?_
      fun_prop
    have hc1 : c 1 = 1 := by
      simp [hc]
    have hev : ∀ᶠ ρ in nhdsWithin (1 : ℝ) (Set.Iio 1), ‖Q 0‖ ^ 2 * c ρ ≤ intervalNorm P ^ 2 := by
      have h1 : ∀ᶠ ρ in nhdsWithin (1 : ℝ) (Set.Iio 1), ∀ a ∈ S.toFinset,
          0 < 1 - (1 - w a ^ 2) * (1 - ρ ^ 2) / (1 - |w a|) ^ 2 := by
        rw [Filter.eventually_all_finset]
        intro a _
        refine nhdsWithin_le_nhds ?_
        have : Continuous fun ρ : ℝ => 1 - (1 - w a ^ 2) * (1 - ρ ^ 2) / (1 - |w a|) ^ 2 := by
          fun_prop
        exact this.tendsto 1 |>.eventually_const_lt (by simp)
      have h2 : ∀ᶠ ρ in nhdsWithin (1 : ℝ) (Set.Iio 1), 0 < ρ :=
        nhdsWithin_le_nhds (lt_mem_nhds one_pos)
      filter_upwards [h1, h2, self_mem_nhdsWithin] with ρ hpos hρ0 hρ1
      change ρ < 1 at hρ1
      have hcpos : 0 < c ρ := by
        refine Multiset.prod_pos fun x hx => ?_
        obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hx
        exact hpos a (Multiset.mem_toFinset.2 ha)
      have hsph : ∀ v : ℂ, ‖v‖ = ρ → ‖Q v‖ ≤ intervalNorm P / Real.sqrt (c ρ) := by
        intro v hv
        have hv1 : ‖v‖ < 1 := hv ▸ hρ1
        have hBge : c ρ ≤ ‖B v‖ ^ 2 := by
          have e : ‖B v‖ ^ 2 = (S.map fun a => ‖(v - w a) / (1 - w a * v)‖ ^ 2).prod := by
            have := map_multiset_prod (normHom : ℂ →*₀ ℝ) (S.map fun a => (v - w a) / (1 - w a * v))
            simp only [Multiset.map_map] at this
            rw [Multiset.prod_map_pow]
            exact congrArg (· ^ 2) this
          rw [e]
          refine Multiset.prod_map_le_prod_map₀ _ _ (fun a ha => ?_) fun a ha => ?_
          · exact (hpos a (Multiset.mem_toFinset.2 ha)).le
          have hwa := (hfacts a ha).1
          have hd1 := hden a ha v hv1
          have hn1 : 0 < ‖1 - (w a : ℂ) * v‖ := norm_pos_iff.2 hd1
          have hlow : 1 - |w a| ≤ ‖1 - (w a : ℂ) * v‖ := by
            have h1 := norm_sub_norm_le (1 : ℂ) ((w a : ℂ) * v)
            rw [norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs] at h1
            have h2 := mul_le_of_le_one_right (abs_nonneg (w a)) hv1.le
            linarith
          have hid : ‖1 - (w a : ℂ) * v‖ ^ 2 - ‖v - w a‖ ^ 2 = (1 - w a ^ 2) * (1 - ρ ^ 2) := by
            rw [← hv]
            simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
              Complex.one_re, Complex.one_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
              Complex.ofReal_im]
            ring
          rw [norm_div, div_pow ‖v - (w a : ℂ)‖, show ‖v - w a‖ ^ 2 =
            ‖1 - (w a : ℂ) * v‖ ^ 2 - (1 - w a ^ 2) * (1 - ρ ^ 2) by linarith, sub_div,
            div_self (pow_ne_zero 2 hn1.ne')]
          have hnum : 0 ≤ (1 - w a ^ 2) * (1 - ρ ^ 2) := by
            refine mul_nonneg ?_ ?_
            · have := (abs_lt.1 hwa)
              nlinarith
            · nlinarith
          refine sub_le_sub_left (div_le_div_of_nonneg_left hnum (by
            have : 0 < 1 - |w a| := by linarith
            positivity) (pow_le_pow_left₀ (by linarith) hlow 2)) _
        have h3 := hGle v hv1
        rw [hfac v hv1, norm_mul] at h3
        rw [le_div_iff₀ (Real.sqrt_pos.2 hcpos)]
        refine le_trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)) h3
        exact Real.sqrt_le_iff.2 ⟨norm_nonneg _, hBge⟩
      have hmax : ‖Q 0‖ ≤ intervalNorm P / Real.sqrt (c ρ) := by
        refine Complex.norm_le_of_forall_mem_frontier_norm_le (U := ball (0 : ℂ) ρ) (f := Q)
          isBounded_ball ?_ ?_ (subset_closure (mem_ball_self hρ0))
        · refine DifferentiableOn.diffContOnCl ?_
          rw [closure_ball _ hρ0.ne']
          exact hQd.mono (closedBall_subset_ball hρ1)
        · intro v hv
          rw [frontier_ball _ hρ0.ne', mem_sphere_zero_iff_norm] at hv
          exact hsph v hv
      rw [le_div_iff₀ (Real.sqrt_pos.2 hcpos)] at hmax
      have := pow_le_pow_left₀ (by positivity) hmax 2
      rwa [mul_pow, Real.sq_sqrt hcpos.le] at this
    have hlim : Filter.Tendsto (fun ρ => ‖Q 0‖ ^ 2 * c ρ) (nhdsWithin (1 : ℝ) (Set.Iio 1))
        (nhds (‖Q 0‖ ^ 2)) := by
      have := ((continuous_const.mul hcont).tendsto (f := fun ρ => ‖Q 0‖ ^ 2 * c ρ) 1)
      simp only [hc1, mul_one] at this
      exact tendsto_nhdsWithin_of_tendsto_nhds this
    have := le_of_tendsto hlim hev
    exact le_of_sq_le_sq this hM.le
  set A : ℝ → ℝ := fun t => Real.log ((T + Real.sqrt (T ^ 2 - t ^ 2)) / t) with hA
  have hblaschke : Real.log ‖F 0‖ + (S.map fun a => A (τ a)).sum ≤ T + Real.log (intervalNorm P) := by
    have h1 := hfac 0 (by simp)
    have hH0 : H 0 = T := by simp [hH]
    have hZ0 : Z 0 = 0 := by simp [hZ]
    rw [hH0, hZ0] at h1
    have h2 := congrArg (‖·‖) h1
    simp only [norm_mul, Complex.norm_exp, Complex.neg_re, Complex.ofReal_re] at h2
    have h3 : ‖B 0‖ = (Real.exp (S.map fun a => A (τ a)).sum)⁻¹ := by
      have := map_multiset_prod (normHom : ℂ →*₀ ℝ)
        (S.map fun a => ((0 : ℂ) - w a) / (1 - w a * 0))
      simp only [Multiset.map_map] at this
      refine this.trans ?_
      rw [Real.exp_multiset_sum, ← Multiset.prod_map_inv, Multiset.map_map]
      refine congrArg _ (Multiset.map_congr rfl fun a ha => ?_)
      change ‖((0 : ℂ) - w a) / (1 - w a * 0)‖ = (Real.exp (A (τ a)))⁻¹
      rw [mul_zero, sub_zero, div_one, zero_sub, norm_neg, Complex.norm_real, Real.norm_eq_abs]
      exact (hfacts a ha).2.2.2.2.2
    have h4 : Real.exp (-T) * ‖F 0‖ ≤
        intervalNorm P * (Real.exp (S.map fun a => A (τ a)).sum)⁻¹ := by
      rw [h2, h3]
      exact mul_le_mul_of_nonneg_right hQ0 (by positivity)
    have h5 := Real.log_le_log (mul_pos (Real.exp_pos _) (norm_pos_iff.2 h0)) h4
    rw [Real.log_mul (Real.exp_ne_zero _) (norm_ne_zero_iff.2 h0), Real.log_exp,
      Real.log_mul hM.ne' (inv_ne_zero (Real.exp_ne_zero _)), Real.log_inv, Real.log_exp] at h5
    linarith
  -- the weight
  set wt : ℝ → ℝ := fun t => T / (t * Real.sqrt (T ^ 2 - t ^ 2)) with hwt
  have hsq : ∀ t, 0 < t → t < R → 0 < T ^ 2 - t ^ 2 := by
    intro t h1 h2
    have := pow_lt_pow_left₀ (h2.trans_le hRT) h1.le two_ne_zero
    linarith
  have hAder : ∀ t, 0 < t → t < R → HasDerivAt A (-wt t) t := by
    intro t h1 h2
    have h3 := hsq t h1 h2
    set q := Real.sqrt (T ^ 2 - t ^ 2) with hq
    have hq0 : 0 < q := Real.sqrt_pos.2 h3
    have hq2 : q ^ 2 = T ^ 2 - t ^ 2 := Real.sq_sqrt h3.le
    have hTq : 0 < T + q := by linarith
    have hd1 : HasDerivAt (fun t => T + Real.sqrt (T ^ 2 - t ^ 2)) (-(2 * t) / (2 * q)) t := by
      have h4 : HasDerivAt (fun t => T ^ 2 - t ^ 2) (-(2 * t)) t := by
        simpa using (hasDerivAt_pow 2 t).const_sub (T ^ 2)
      exact (h4.sqrt h3.ne').const_add T
    have hd2 := (hd1.div (hasDerivAt_id t) h1.ne').log (div_pos hTq h1).ne'
    refine hd2.congr_deriv ?_
    simp only [hwt, id_eq, ← hq, Pi.div_apply]
    field_simp
    linear_combination (-1) * hq2
  have hAc : ∀ a b : ℝ, 0 < a → b ≤ R → ContinuousOn A (Set.Icc a b) := by
    intro a b ha hb
    refine ContinuousOn.log ?_ fun t ht => ?_
    · exact ContinuousOn.div (by fun_prop) continuousOn_id fun t ht => (ha.trans_le ht.1).ne'
    · exact (div_pos (add_pos_of_pos_of_nonneg hT0 (Real.sqrt_nonneg _)) (ha.trans_le ht.1)).ne'
  have hwt0 : ∀ t, 0 < t → 0 ≤ wt t := fun t ht =>
    div_nonneg hT0.le (mul_nonneg ht.le (Real.sqrt_nonneg _))
  have hAint : ∀ a b : ℝ, 0 < a → a ≤ b → b ≤ R →
      IntervalIntegrable wt volume a b ∧ ∫ t in a..b, wt t = A a - A b := by
    intro a b ha hab hb
    have hder : ∀ t ∈ Set.Ioo a b, HasDerivAt (fun t => -A t) (wt t) t := by
      intro t ht
      exact (hAder t (ha.trans ht.1) (ht.2.trans_le hb)).fun_neg.congr_deriv (neg_neg _)
    have hint : IntervalIntegrable wt volume a b := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      exact intervalIntegral.integrableOn_deriv_of_nonneg (hAc a b ha hb).neg hder
        fun t ht => hwt0 t (ha.trans ht.1)
    refine ⟨hint, ?_⟩
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab (hAc a b ha hb).neg hder hint]
    simp only [Pi.neg_apply]
    ring
  set κ : ℝ := 2 * d / π with hκ
  have hκ0 : 0 < κ := by positivity
  have hcard : ∀ t, t₁ < t → t < R → κ * t < ((S.filter fun a => τ a ≤ t).card : ℝ) := by
    intro t h1 h2
    have h := hcount t h1 h2
    have e : liftCount P n θ t = (S.filter fun a => τ a ≤ t).card := by
      have e3 : S = P.roots.filter fun a =>
          (∃ s : ℝ, a = (Real.cos (θ + s / n) : ℂ)) ∧ τ a < R := by
        refine Multiset.filter_congr fun a ha => ?_
        simp only [hp, lifted, Multiset.mem_filter, ha, true_and]
      have e4 : liftCount P n θ t = (((P.roots.filter fun z =>
          ∃ s : ℝ, z = (Real.cos (θ + s / n) : ℂ)).filter fun a => τ a ≤ t)).card :=
        liftCount_eq P n θ t
      rw [e4, e3, Multiset.filter_filter, Multiset.filter_filter]
      refine congrArg _ (Multiset.filter_congr fun a _ => ?_)
      exact ⟨fun h => ⟨h.1, h.2, h.1.trans_lt h2⟩, fun h => ⟨h.1, h.2.1⟩⟩
    rw [e] at h
    refine lt_of_eq_of_lt ?_ h
    rw [hκ]
    ring
  have hN : κ * R ≤ (S.card : ℝ) := by
    by_contra h
    push Not at h
    have h1 : max t₁ ((S.card : ℝ) / κ) < R := max_lt hR (by rwa [div_lt_iff₀ hκ0, mul_comm])
    obtain ⟨t, ht1, ht2⟩ := exists_between h1
    have h3 := hcard t ((le_max_left _ _).trans_lt ht1) ht2
    have h4 : ((S.filter fun a => τ a ≤ t).card : ℝ) ≤ S.card := by
      exact_mod_cast Multiset.card_le_card (Multiset.filter_le _ _)
    have h5 := (le_max_right _ _).trans_lt ht1
    rw [div_lt_iff₀ hκ0, mul_comm] at h5
    linarith
  have hwint := (hAint t₁ R ht₁ hR.le le_rfl).1
  obtain ⟨hCi, hCe⟩ := integral_count S τ wt hR.le hwint
  have hsumA : (S.card : ℝ) * A R + ∫ t in t₁..R, ((S.filter fun a => τ a ≤ t).card : ℝ) * wt t ≤
      (S.map fun a => A (τ a)).sum := by
    have e : (S.card : ℝ) * A R = (S.map fun _ => A R).sum := by
      rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
    rw [hCe, e, ← Multiset.sum_map_add]
    refine Multiset.sum_map_le_sum_map _ _ fun a ha => ?_
    obtain ⟨_, _, _, hτ0, hτR, _⟩ := hfacts a ha
    have hm : 0 < max (τ a) t₁ := lt_max_of_lt_left hτ0
    have hmR : max (τ a) t₁ ≤ R := max_le hτR.le hR.le
    rw [ite_eq_left hτR.le, (hAint _ _ hm hmR le_rfl).2]
    have h1 := (hAint _ _ hτ0 (le_max_left (τ a) t₁) hmR).2
    have h2 : 0 ≤ ∫ t in τ a..max (τ a) t₁, wt t :=
      intervalIntegral.integral_nonneg (le_max_left _ _) fun t ht => hwt0 t (hτ0.trans_le ht.1)
    linarith
  have hmain : κ * T * (Real.arcsin (R / T) - Real.arcsin (t₁ / T)) +
      1 / 2 * Real.log (R / (t₁ + 1 / κ)) ≤
      ∫ t in t₁..R, ((S.filter fun a => τ a ≤ t).card : ℝ) * wt t := by
    have hder : ∀ t ∈ Set.Ioo t₁ R, HasDerivAt (fun t => T * Real.arcsin (t / T)) (t * wt t) t := by
      intro t ht
      have ht0 : 0 < t := ht₁.trans ht.1
      have htT : t / T < 1 := (div_lt_one hT0).2 (ht.2.trans_le hRT)
      have htT0 : 0 ≤ t / T := by positivity
      have h1 := (Real.hasDerivAt_arcsin (by linarith : t / T ≠ -1) htT.ne).comp t
        ((hasDerivAt_id t).div_const T)
      refine (h1.const_mul T).congr_deriv ?_
      have h2 := hsq t ht0 ht.2
      have h3 : Real.sqrt (1 - (t / T) ^ 2) = Real.sqrt (T ^ 2 - t ^ 2) / T := by
        rw [show 1 - (t / T) ^ 2 = (T ^ 2 - t ^ 2) / T ^ 2 by field_simp,
          Real.sqrt_div h2.le, Real.sqrt_sq hT0.le]
      have h4 := Real.sqrt_pos.2 h2
      simp only [hwt, h3]
      field_simp
    have hc : ContinuousOn (fun t => T * Real.arcsin (t / T)) (Set.Icc t₁ R) := by fun_prop
    have hint : IntervalIntegrable (fun t => t * wt t) volume t₁ R := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le]
      exact intervalIntegral.integrableOn_deriv_of_nonneg hc hder fun t ht =>
        mul_nonneg (ht₁.trans ht.1).le (hwt0 t (ht₁.trans ht.1))
    have h1 : ∫ t in t₁..R, t * wt t = T * Real.arcsin (R / T) - T * Real.arcsin (t₁ / T) :=
      intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hR.le hc hder hint
    have h2 := log_le_integral_rounding hκ0 ht₁ hR
    have hfi : IntervalIntegrable (fun t => (1 - Int.fract (κ * t)) / t) volume t₁ R := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le]
      refine Measure.integrableOn_of_bounded (M := 1 / t₁) measure_Ioc_lt_top.ne ?_ ?_
      · exact ((measurable_const.sub (measurable_fract.comp (measurable_const_mul κ))).div
          measurable_id).aestronglyMeasurable
      · refine (ae_restrict_mem measurableSet_Ioc).mono fun u hu => ?_
        have hu0 : 0 < u := ht₁.trans hu.1
        rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hu0]
        refine div_le_div₀ (by norm_num) ?_ ht₁ hu.1.le
        have h1 := Int.fract_nonneg (κ * u)
        have h2 := Int.fract_lt_one (κ * u)
        exact abs_le.2 ⟨by linarith, by linarith⟩
    have h3 : ∫ t in t₁..R, (κ * (t * wt t) + (1 - Int.fract (κ * t)) / t) ≤
        ∫ t in t₁..R, ((S.filter fun a => τ a ≤ t).card : ℝ) * wt t := by
      refine intervalIntegral.integral_mono_on_of_le_Ioo hR.le ((hint.const_mul κ).add hfi) hCi
        fun t ht => ?_
      have ht0 : 0 < t := ht₁.trans ht.1
      have h4 := hcard t ht.1 ht.2
      set N := (S.filter fun a => τ a ≤ t).card with hNt
      have h5 : κ * t + (1 - Int.fract (κ * t)) ≤ N := by
        have h6 : ⌊κ * t⌋ < (N : ℤ) := Int.floor_lt.2 (by exact_mod_cast h4)
        have h7 : ((⌊κ * t⌋ + 1 : ℤ) : ℝ) ≤ N := by exact_mod_cast (by omega : ⌊κ * t⌋ + 1 ≤ (N : ℤ))
        have h8 := Int.floor_add_fract (κ * t)
        push_cast at h7
        linarith
      have h9 : 1 / t ≤ wt t := by
        have hs := hsq t ht0 ht.2
        have hs0 := Real.sqrt_pos.2 hs
        have hsT : Real.sqrt (T ^ 2 - t ^ 2) ≤ T :=
          Real.sqrt_le_iff.2 ⟨hT0.le, by nlinarith [sq_nonneg t]⟩
        simp only [hwt]
        rw [div_le_div_iff₀ ht0 (mul_pos ht0 hs0), one_mul, mul_comm T]
        exact mul_le_mul_of_nonneg_left hsT ht0.le
      have h10 : 0 ≤ 1 - Int.fract (κ * t) := by linarith [Int.fract_lt_one (κ * t)]
      have h11 := mul_le_mul_of_nonneg_left h9 h10
      rw [mul_one_div] at h11
      have h12 := mul_le_mul_of_nonneg_right h5 (hwt0 t ht0)
      linarith
    rw [intervalIntegral.integral_add (hint.const_mul κ) hfi, intervalIntegral.integral_const_mul,
      h1] at h3
    linarith
  have hAR : A R = Real.log (Real.cos (π / (4 * d)) / Real.sin (π / (4 * d))) := by
    have hcos : 0 ≤ Real.cos α := Real.cos_nonneg_of_mem_Icc ⟨by linarith, hα1⟩
    have h1 : Real.sqrt (T ^ 2 - R ^ 2) = T * Real.cos α := by
      have hRs : R = T * Real.sin α := by
        rw [hT]
        field_simp
      have h2 : T ^ 2 - R ^ 2 = (T * Real.cos α) ^ 2 := by
        rw [hRs]
        linear_combination (-(T ^ 2)) * Real.sin_sq_add_cos_sq α
      rw [h2, Real.sqrt_sq (mul_nonneg hT0.le hcos)]
    have h3 : π / (4 * d) = α / 2 := by
      rw [hα]
      ring
    have h4 : 0 < Real.sin (α / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    have h5 : 0 < Real.cos (α / 2) := Real.cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
    simp only [hA]
    rw [h1, h3]
    congr 1
    have h6 : Real.sin α = 2 * Real.sin (α / 2) * Real.cos (α / 2) := by
      rw [← Real.sin_two_mul]
      ring_nf
    have h7 : 1 + Real.cos α = 2 * Real.cos (α / 2) ^ 2 := by
      rw [Real.cos_sq]
      ring_nf
    rw [show T + T * Real.cos α = T * (1 + Real.cos α) by ring, h7, hT, h6]
    field_simp
  have harc : Real.arcsin (R / T) = α := by
    have : R / T = Real.sin α := by
      rw [hT]
      field_simp
    rw [this, Real.arcsin_sin (by linarith) hα1]
  have harc1 : κ * T * Real.arcsin (t₁ / T) ≤ d * t₁ := by
    have h1 : t₁ / T ≤ 1 := (div_le_one hT0).2 (hR.le.trans hRT)
    have h0' : 0 ≤ t₁ / T := by positivity
    have h2 : Real.arcsin (t₁ / T) ≤ π / 2 * (t₁ / T) := by
      have h3 := Real.mul_le_sin (Real.arcsin_nonneg.2 h0') (Real.arcsin_le_pi_div_two _)
      rw [Real.sin_arcsin (by linarith) h1] at h3
      have h4 := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ π / 2)
      have e : π / 2 * (2 / π * Real.arcsin (t₁ / T)) = Real.arcsin (t₁ / T) := by field_simp
      rwa [e] at h4
    refine (mul_le_mul_of_nonneg_left h2 (mul_pos hκ0 hT0).le).trans_eq ?_
    rw [hκ]
    field_simp
  have hκα : κ * T * α = T := by
    rw [hκ, hα]
    field_simp
  have hAR0 : 0 ≤ A R := by
    refine Real.log_nonneg ?_
    rw [one_le_div hR0]
    exact hRT.trans (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  have hrate : rate d * R = κ * R * A R := by
    rw [hAR, rate, ← hκ]
    ring
  have key : Real.log ‖F 0‖ ≤
      -(1 / 2 * Real.log (R / (t₁ + 1 / κ))) + (d * t₁ - rate d * R) + Real.log (intervalNorm P) := by
    have h1 := mul_le_mul_of_nonneg_right hN hAR0
    have e : κ * T * (Real.arcsin (R / T) - Real.arcsin (t₁ / T)) =
        T - κ * T * Real.arcsin (t₁ / T) := by
      rw [harc, mul_sub, hκα]
    rw [e] at hmain
    linarith
  have hq : 0 < R / (t₁ + 1 / κ) := div_pos hR0 (by positivity)
  have hs : Real.exp (-(1 / 2 * Real.log (R / (t₁ + 1 / κ)))) =
      Real.sqrt ((t₁ + 1 / κ) / R) := by
    rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos (by positivity) hR0),
      show (t₁ + 1 / κ) / R = (R / (t₁ + 1 / κ))⁻¹ by rw [inv_div], Real.log_inv]
    ring_nf
  have := Real.exp_le_exp.2 key
  rwa [Real.exp_add, Real.exp_add, Real.exp_log (norm_pos_iff.2 h0), Real.exp_log hM, hs] at this

end ErdosSymmetricRootCounts
