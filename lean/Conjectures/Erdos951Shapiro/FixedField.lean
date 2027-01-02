import Conjectures.Erdos951Shapiro.Box
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Elementary estimates for a fixed field

This file formalizes the elementary parts of the section "What happens in a fixed field" of
`UNIFORM.md`. The prime ideal theorem, Mitsui's prime element theorem and the regulator lower
bound `R ≥ (d a / 2)^r / r!` are not formalized; the last one enters only as an explicit
hypothesis of `higher_degree_proportions`.

* `quadratic_unit_log_bound`: in a real quadratic field other than `ℚ(√5)` (no root of
  `x² = x + 1`), every unit `u` with `|τ u| ≠ 1` has `|log |τ u|| ≥ log (1 + √2)`; applied to a
  fundamental unit this is the note's bound `R ≥ log (1 + √2)` (Mathlib's regulator is not
  used).
* `integralI`: `I_r = ∫_0^{log 2} (e^{-s} - 1/2) s^{r-1} / (r-1)! ds`; `integralI_one` computes
  `I_1 = (1 - log 2) / 2` and `integralI_le_chord` proves the chord bound
  `I_r ≤ (log 2)^r / (2 (r+1)!)`.
* `quadratic_proportions`: for `d = 2`, `h ≥ 1` and `R ≥ log (1 + √2)`,
  `1/2 + I_1/(hR) < 0.675` and `1/2 + I_1/(2hR) < 0.588`.
* `higher_degree_proportions`: for `d ≥ 3`, `h ≥ 1` and `R ≥ (d a/2)^r/r!`, `I_r/(hR) ≤ 1/6`,
  hence `1/2 + I_r/(hR) < 0.675` and `1/2 + I_r/(2^r h R) < 0.588`.
* `prod_eq_norm` and `sum_eq_trace`: norm and trace as product and sum over real embeddings.
-/

noncomputable section

namespace Erdos951Shapiro

open NumberField Real Finset Module

open scoped goldenRatio

variable {K : Type*} [Field K] [NumberField K] [IsTotallyReal K]

/-- The norm is the product of the real embeddings. -/
theorem prod_eq_norm (x : K) : ∏ τ : K →+* ℝ, τ x = ((Algebra.norm ℚ x : ℚ) : ℝ) := by
  have h := Algebra.norm_eq_prod_embeddings ℚ ℂ x
  rw [← Fintype.prod_equiv (RingHom.equivRatAlgHom K ℂ) (fun f => f x) (fun g => g x)
    fun _ => by simp [RingHom.equivRatAlgHom_apply]] at h
  rw [← Fintype.prod_equiv (realToComplex K) (fun τ => ((τ x : ℝ) : ℂ)) (fun g => g x)
    fun τ => rfl] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_prod, ← h]
  simp

/-- The trace is the sum of the real embeddings. -/
theorem sum_eq_trace (x : K) : ∑ τ : K →+* ℝ, τ x = ((Algebra.trace ℚ K x : ℚ) : ℝ) := by
  have h := trace_eq_sum_embeddings (E := ℂ) (K := ℚ) (x := x)
  rw [← Fintype.sum_equiv (RingHom.equivRatAlgHom K ℂ) (fun f => f x) (fun g => g x)
    fun _ => by simp [RingHom.equivRatAlgHom_apply]] at h
  rw [← Fintype.sum_equiv (realToComplex K) (fun τ => ((τ x : ℝ) : ℂ)) (fun g => g x)
    fun τ => rfl] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, ← h]
  simp

/-- The real part of the quadratic unit bound, for `|t| > 1`. -/
theorem quad_real_core {t t' : ℝ} {T N : ℤ} (hsum : t + t' = T) (hprod : t * t' = N)
    (hN : N = 1 ∨ N = -1) (hexc : ¬ (N = -1 ∧ (T = 1 ∨ T = -1))) (ht : 1 < |t|) :
    log (1 + √2) ≤ log |t| := by
  have hs2 : √2 < 1.415 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hs2' : 0 ≤ √2 := Real.sqrt_nonneg 2
  have hsq : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set a := |t| with ha
  have ha0 : 0 < a := by linarith
  -- `|T| a = a² + N`
  have hTa : |(T : ℝ)| * a = a ^ 2 + N := by
    have h1 : (T : ℝ) * t = t ^ 2 + N := by rw [← hsum, ← hprod]; ring
    have h2 : |(T : ℝ) * t| = |t ^ 2 + (N : ℝ)| := by rw [h1]
    rw [abs_mul] at h2
    rw [h2, ← sq_abs t]
    apply abs_of_nonneg
    rcases hN with h | h <;> rw [h] <;> push_cast <;> nlinarith
  refine Real.log_le_log (by positivity) ?_
  rcases hN with h | h
  · rw [h] at hTa
    push_cast at hTa
    have hT2 : 2 < |(T : ℝ)| := by
      by_contra hc; push Not at hc; nlinarith
    have hT3 : (3 : ℝ) ≤ |(T : ℝ)| := by
      rw [← Int.cast_abs] at hT2 ⊢
      have : (2 : ℤ) < |T| := by exact_mod_cast hT2
      exact_mod_cast (show (3 : ℤ) ≤ |T| by omega)
    nlinarith
  · rw [h] at hTa
    push_cast at hTa
    have hT0 : 0 < |(T : ℝ)| := by nlinarith
    have hT1 : |T| ≠ 1 := by
      intro h1
      apply hexc
      refine ⟨h, ?_⟩
      rcases abs_eq (zero_le_one) |>.mp h1 with h2 | h2
      · exact Or.inl h2
      · exact Or.inr h2
    have hT2 : (2 : ℝ) ≤ |(T : ℝ)| := by
      rw [← Int.cast_abs] at hT0 ⊢
      have : (0 : ℤ) < |T| := by exact_mod_cast hT0
      exact_mod_cast (show (2 : ℤ) ≤ |T| by omega)
    nlinarith [sq_nonneg (a - 1 - √2)]

/-- The real part of the quadratic unit bound. -/
theorem quad_real {t t' : ℝ} {T N : ℤ} (hsum : t + t' = T) (hprod : t * t' = N)
    (hN : N = 1 ∨ N = -1) (hexc : ¬ (N = -1 ∧ (T = 1 ∨ T = -1))) (ht : |t| ≠ 1) :
    log (1 + √2) ≤ |log (|t|)| := by
  have hN1 : |(N : ℝ)| = 1 := by rcases hN with h | h <;> rw [h] <;> simp
  rcases lt_or_gt_of_ne ht with h | h
  · -- `|t| < 1`, so `|t'| = 1 / |t| > 1`
    have ht0 : t ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hprod
      rw [← hprod] at hN1; simp at hN1
    have htt : |t| * |t'| = 1 := by rw [← abs_mul, hprod, hN1]
    have ht'1 : 1 < |t'| := by
      have : 0 < |t| := abs_pos.mpr ht0
      nlinarith
    have hcore := quad_real_core (t := t') (t' := t) (by linarith) (by linarith) hN hexc ht'1
    have hlog : log |t| = -log |t'| := by
      rw [← Real.log_inv]; congr 1
      field_simp
      linarith
    rw [hlog, abs_neg, abs_of_pos (Real.log_pos ht'1)]
    exact hcore
  · rw [abs_of_pos (Real.log_pos h)]
    exact quad_real_core hsum hprod hN hexc h

/-- **The real quadratic regulator bound.** In a real quadratic field with no root of
`x² = x + 1` (that is, not `ℚ(√5)`), every unit `u` with `|τ u| ≠ 1` satisfies
`|log |τ u|| ≥ log (1 + √2)`. -/
theorem quadratic_unit_log_bound (hd : finrank ℚ K = 2) (hK5 : ∀ x : K, x ^ 2 ≠ x + 1)
    (u : (𝓞 K)ˣ) (τ : K →+* ℝ) (hu : |τ ((u : 𝓞 K) : K)| ≠ 1) :
    log (1 + √2) ≤ |log (|τ ((u : 𝓞 K) : K)|)| := by
  classical
  set x : K := ((u : 𝓞 K) : K)
  -- the two real embeddings
  have hcard : (univ : Finset (K →+* ℝ)).card = 2 := by
    rw [card_univ, card_realEmbeddings K, hd]
  obtain ⟨τ', hτ'⟩ : ∃ τ', univ = ({τ, τ'} : Finset (K →+* ℝ)) ∧ τ ≠ τ' := by
    obtain ⟨a, b, hab, he⟩ := Finset.card_eq_two.mp hcard
    have hτ : τ ∈ ({a, b} : Finset _) := he ▸ mem_univ τ
    rcases Finset.mem_insert.mp hτ with h | h
    · exact ⟨b, by rw [he, h], h ▸ hab⟩
    · rw [Finset.mem_singleton] at h
      exact ⟨a, by rw [he, h, Finset.pair_comm], h ▸ hab.symm⟩
  obtain ⟨huniv, hne⟩ := hτ'
  set T : ℤ := Algebra.trace ℤ (𝓞 K) (u : 𝓞 K)
  set N : ℤ := Algebra.norm ℤ (u : 𝓞 K)
  have hsum : τ x + τ' x = T := by
    have := sum_eq_trace x
    rw [huniv, Finset.sum_pair hne] at this
    rw [this, ← Algebra.coe_trace_int]; simp [T]
  have hprod : τ x * τ' x = N := by
    have := prod_eq_norm x
    rw [huniv, Finset.prod_pair hne] at this
    rw [this, ← Algebra.coe_norm_int]; simp [N]
  have hN : N = 1 ∨ N = -1 := by
    have h1 := Units.norm K u
    rw [← Algebra.coe_norm_int] at h1
    have : |N| = 1 := by exact_mod_cast h1
    rcases abs_eq zero_le_one |>.mp this with h | h
    · exact Or.inl h
    · exact Or.inr h
  -- `x² - T x + N = 0` in `K`
  have hquad : x ^ 2 - T * x + N = 0 := by
    apply τ.injective
    rw [map_zero, map_add, map_sub, map_mul, map_pow, map_intCast, map_intCast]
    rw [← hsum, ← hprod]; ring
  have hexc : ¬ (N = -1 ∧ (T = 1 ∨ T = -1)) := by
    rintro ⟨hN1, hT | hT⟩
    · apply hK5 x
      rw [hN1, hT] at hquad; push_cast at hquad; linear_combination hquad
    · apply hK5 (-x)
      rw [hN1, hT] at hquad; push_cast at hquad; linear_combination hquad
  exact quad_real hsum hprod hN hexc hu

/-- `I_r = ∫_0^{log 2} (e^{-s} - 1/2) s^{r-1} / (r-1)! ds`. -/
def integralI (r : ℕ) : ℝ :=
  ∫ s in (0 : ℝ)..log 2, (exp (-s) - 1 / 2) * (s ^ (r - 1) / ((r - 1).factorial : ℝ))

/-- `I_1 = (1 - log 2) / 2`. -/
theorem integralI_one : integralI 1 = (1 - log 2) / 2 := by
  unfold integralI
  simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _)]
  rw [intervalIntegral.integral_comp_neg (fun s => exp s), integral_exp]
  simp only [neg_zero, exp_zero, intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  rw [Real.exp_neg, Real.exp_log (by norm_num)]
  ring

/-- `I_r ≥ 0`, since `e^{-s} ≥ 1/2` on `[0, log 2]`. -/
theorem integralI_nonneg (r : ℕ) : 0 ≤ integralI r := by
  unfold integralI
  refine intervalIntegral.integral_nonneg (Real.log_pos (by norm_num)).le fun s hs => ?_
  have h1 : 1 / 2 ≤ exp (-s) := by
    rw [← Real.exp_log (show (0 : ℝ) < 1 / 2 by norm_num)]
    apply Real.exp_le_exp.mpr
    rw [one_div, Real.log_inv]; linarith [hs.2]
  have : 0 ≤ s := hs.1
  have : 0 ≤ s ^ (r - 1) / ((r - 1).factorial : ℝ) := by positivity
  nlinarith

/-- The chord bound `e^{-s} - 1/2 ≤ (1 - s / log 2) / 2` on `[0, log 2]`. -/
theorem exp_neg_le_chord {s : ℝ} (h0 : 0 ≤ s) (h1 : s ≤ log 2) :
    exp (-s) - 1 / 2 ≤ (1 - s / log 2) / 2 := by
  have hc : 0 < log 2 := Real.log_pos (by norm_num)
  set θ := s / log 2
  have hθ0 : 0 ≤ θ := div_nonneg h0 hc.le
  have hθ1 : θ ≤ 1 := (div_le_one hc).mpr h1
  have := convexOn_exp.2 (Set.mem_univ 0) (Set.mem_univ (-log 2)) (sub_nonneg.mpr hθ1) hθ0
    (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at this
  rw [Real.exp_neg, Real.exp_log (by norm_num)] at this
  have hs : θ * -log 2 = -s := by simp only [θ]; field_simp
  rw [hs] at this
  linarith

/-- The chord bound `I_r ≤ (log 2)^r / (2 (r+1)!)` for `r ≥ 1`. -/
theorem integralI_le_chord {r : ℕ} (hr : 1 ≤ r) :
    integralI r ≤ (log 2) ^ r / (2 * ((r + 1).factorial : ℝ)) := by
  have hc : 0 < log 2 := Real.log_pos (by norm_num)
  set c := log 2
  set F : ℝ := ((r - 1).factorial : ℝ)
  have hF : 0 < F := by positivity
  have hmono : integralI r ≤ ∫ s in (0 : ℝ)..c, (1 - s / c) / 2 * (s ^ (r - 1) / F) := by
    unfold integralI
    refine intervalIntegral.integral_mono_on hc.le (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _) fun s hs => ?_
    have := exp_neg_le_chord hs.1 hs.2
    have hp : 0 ≤ s ^ (r - 1) / F := by have := hs.1; positivity
    exact mul_le_mul_of_nonneg_right this hp
  refine hmono.trans (le_of_eq ?_)
  have hexp : ∀ s : ℝ, (1 - s / c) / 2 * (s ^ (r - 1) / F) =
      1 / (2 * F) * s ^ (r - 1) - 1 / (2 * F * c) * s ^ (r - 1 + 1) := by
    intro s; rw [pow_succ]; field_simp
  simp_rw [hexp]
  rw [intervalIntegral.integral_sub (Continuous.intervalIntegrable (by fun_prop) _ _)
    (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_pow,
    integral_pow]
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at *
  simp only [F, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    Nat.add_sub_cancel]
  have hk : (0 : ℝ) < k.factorial := by positivity
  field_simp
  ring

/-- The real quadratic proportions: `1/2 + I_1/(hR) < 0.675` and `1/2 + I_1/(2hR) < 0.588`
when `h ≥ 1` and `R ≥ log (1 + √2)`. -/
theorem quadratic_proportions {h R : ℝ} (hh : 1 ≤ h) (hR : log (1 + √2) ≤ R) :
    1 / 2 + integralI 1 / (h * R) < 0.675 ∧ 1 / 2 + integralI 1 / (2 * h * R) < 0.588 := by
  have hL := log_one_add_sqrt2_gt
  have hl2 := Real.log_two_lt_d9
  have hR0 : 0 < R := by linarith
  have hI : 0 ≤ (1 - log 2) / 2 := by linarith
  rw [integralI_one]
  have hhR : log (1 + √2) ≤ h * R := by nlinarith
  constructor
  · have h1 : (1 - log 2) / 2 / (h * R) ≤ (1 - log 2) / (2 * log (1 + √2)) := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith [quadratic_signed_bound]
  · have h1 : (1 - log 2) / 2 / (2 * h * R) ≤ (1 - log 2) / (4 * log (1 + √2)) := by
      rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
      exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    linarith [quadratic_positive_bound]

/-- The higher-degree proportions: for `d ≥ 3` with `r = d - 1`, the chord bound and the
regulator bound `R ≥ (d a / 2)^r / r!` (an explicit hypothesis here) give `I_r/(hR) ≤ 1/6`,
hence `1/2 + I_r/(hR) < 0.675` and `1/2 + I_r/(2^r h R) < 0.588`. -/
theorem higher_degree_proportions {d : ℕ} (hd : 3 ≤ d) {h R : ℝ} (hh : 1 ≤ h)
    (hR : ((d : ℝ) * log φ / 2) ^ (d - 1) / ((d - 1).factorial : ℝ) ≤ R) :
    integralI (d - 1) / (h * R) ≤ 1 / 6 ∧
      1 / 2 + integralI (d - 1) / (h * R) < 0.675 ∧
      1 / 2 + integralI (d - 1) / (2 ^ (d - 1) * h * R) < 0.588 := by
  obtain ⟨r, rfl⟩ : ∃ r, d = r + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hR ⊢
  have hr : 2 ≤ r := by omega
  have ha := log_gold_gt'
  have hl2 := Real.log_two_gt_d9
  have hl2' := Real.log_two_lt_d9
  set a := log φ
  set c := log 2
  have hfac : (0 : ℝ) < r.factorial := by positivity
  have hx : 0 < ((r + 1 : ℕ) : ℝ) * a / 2 := by positivity
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
  have hchord := integralI_le_chord (r := r) (by omega)
  -- `q = 2c / ((r+1) a) ≤ 1`
  set q := 2 * c / (((r + 1 : ℕ) : ℝ) * a)
  have hq0 : 0 ≤ q := by positivity
  have hq1 : q ≤ 1 := by
    rw [div_le_one (by positivity)]
    have : (3 : ℝ) ≤ ((r + 1 : ℕ) : ℝ) := by exact_mod_cast (show 3 ≤ r + 1 by omega)
    nlinarith [two_log_two_lt]
  -- `I_r / R ≤ q ^ r / (2 (r+1))`
  have hIR : integralI r / R ≤ q ^ r / (2 * ((r : ℝ) + 1)) := by
    rw [div_le_iff₀ hR0]
    refine hchord.trans ?_
    have hR' : ((((r + 1 : ℕ) : ℝ) * a / 2) ^ r / (r.factorial : ℝ)) *
        (q ^ r / (2 * ((r : ℝ) + 1))) = c ^ r / (2 * ((r + 1).factorial : ℝ)) := by
      simp only [q, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, div_pow,
        mul_pow]
      field_simp
    rw [← hR', mul_comm (q ^ r / (2 * ((r : ℝ) + 1))) R]
    exact mul_le_mul_of_nonneg_right hR (by positivity)
  have hqr : q ^ r / (2 * ((r : ℝ) + 1)) ≤ 1 / 6 := by
    rw [div_le_iff₀ (by positivity)]
    have : q ^ r ≤ 1 := pow_le_one₀ hq0 hq1
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    nlinarith
  have hInn := integralI_nonneg r
  have hI0 : integralI r / (h * R) ≤ integralI r / R :=
    div_le_div_of_nonneg_left hInn hR0 (by nlinarith)
  have h6 : integralI r / (h * R) ≤ 1 / 6 := (hI0.trans hIR).trans hqr
  refine ⟨h6, by linarith, ?_⟩
  have h2r : (4 : ℝ) ≤ 2 ^ r := by
    calc (4 : ℝ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ r := pow_le_pow_right₀ (by norm_num) hr
  have : integralI r / (2 ^ r * h * R) ≤ 1 / 24 := by
    have e : integralI r / (2 ^ r * h * R) = integralI r / (h * R) / 2 ^ r := by
      field_simp
    rw [e, div_le_iff₀ (by positivity)]
    have : 0 ≤ integralI r / (h * R) := div_nonneg hInn (by positivity)
    nlinarith
  linarith

end Erdos951Shapiro

end
