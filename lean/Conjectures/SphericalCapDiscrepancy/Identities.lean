import Conjectures.SphericalCapDiscrepancy.Construction

/-!
# Identities stated along the way

The displays (3), (6), (10) and (15) of the written proof in the form given there.
The theorem itself uses weaker forms of (10) and (15) and an integrated form of (6).
-/

namespace SphericalCapDiscrepancy

open Real Polynomial Set MeasureTheory Filter Topology

variable {n : ℕ}

/-! ### (3): `-M_n` is the largest mean of `log |p_*|` -/

theorem isGreatest_J (n : ℕ) : IsGreatest
    {J | ∃ p : ℂ[X], p ≠ 0 ∧ p.natDegree ≤ n ∧ (∀ t ∈ Icc (0 : ℝ) 1, ∀ φ, ‖ws n p t φ‖ ≤ 1) ∧
      J = ∫ t in (0 : ℝ)..1, Jt n p t} (-Mn n) := by
  constructor
  · obtain ⟨X, hX⟩ := exists_Pmax_eq_Amin n
    obtain ⟨p, pdeg, p0, h1, hJ⟩ := exists_poly_of_tuple X
    refine ⟨p, p0, pdeg, h1, ?_⟩
    have a := integral_Hp_total hJ
    unfold Hp at a
    rw [intervalIntegral.integral_neg, hX] at a
    rw [Mn, ← a, neg_neg]
  · rintro J ⟨p, p0, pdeg, h1, rfl⟩
    have := Mn_le_of_poly p0 pdeg h1
    linarith

/-! ### (6): the right derivative of the circular mean in the log radius -/

lemma hasDerivWithinAt_gg {τ : ℝ} (hτ : τ ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    HasDerivWithinAt (gg τ) (if τ ≤ tof s then 1 else 0) (Ioi s) s := by
  have e1 : ∀ r : ℝ, τ ≤ tof r ↔ τ ≤ exp (2 * r) * (1 - τ) := by
    intro r
    have h := exp_pos (2 * r)
    unfold tof
    rw [le_div_iff₀ (by linarith)]
    constructor <;> intro <;> linarith
  have mono : ∀ r, s ≤ r → exp (2 * s) * (1 - τ) ≤ exp (2 * r) * (1 - τ) := fun r hr =>
    mul_le_mul_of_nonneg_right (exp_le_exp.2 (by linarith)) (by linarith [hτ.2])
  split_ifs with h
  · have τ1 : τ < 1 := lt_of_le_of_lt h (tof_mem s).2
    have d : HasDerivAt (fun r => log (exp (2 * r) * (1 - τ)) / 2) 1 s := by
      have a : HasDerivAt (fun r : ℝ => exp (2 * r) * (1 - τ)) (exp (2 * s) * 2 * (1 - τ)) s := by
        have := ((hasDerivAt_id s).const_mul (2 : ℝ)).exp.mul_const (1 - τ)
        simpa using this
      have pos : 0 < exp (2 * s) * (1 - τ) := mul_pos (exp_pos _) (by linarith)
      refine ((a.log pos.ne').div_const 2).congr_deriv ?_
      have := (exp_pos (2 * s)).ne'
      have : 1 - τ ≠ 0 := by linarith
      field_simp
    have le : ∀ r, s ≤ r → gg τ r = log (exp (2 * r) * (1 - τ)) / 2 := fun r hr => by
      unfold gg
      rw [max_eq_left (((e1 s).1 h).trans (mono r hr))]
    exact d.hasDerivWithinAt.congr (fun r hr => le r (le_of_lt hr)) (le s le_rfl)
  · have lt : exp (2 * s) * (1 - τ) < τ := not_le.1 fun c => h ((e1 s).2 c)
    have ev : ∀ᶠ r in 𝓝 s, exp (2 * r) * (1 - τ) < τ := by
      have c : Continuous fun r : ℝ => exp (2 * r) * (1 - τ) := by fun_prop
      exact c.continuousAt.eventually_lt_const lt
    have eq : gg τ =ᶠ[𝓝 s] fun _ => log τ / 2 := by
      filter_upwards [ev] with r hr
      unfold gg
      rw [max_eq_right hr.le]
    exact ((hasDerivAt_const s (log τ / 2)).congr_of_eventuallyEq eq).hasDerivWithinAt

/-- `G(s) = -H(t(s))` has right derivative `N(t(s)) - n t(s)`, the points on the circle
included. -/
theorem hasDerivWithinAt_G {τ : Fin n → ℝ} (hτ : ∀ i, τ i ∈ Icc (0 : ℝ) 1) (c s : ℝ) :
    HasDerivWithinAt (fun r => -Hf τ c (tof r))
      (((Finset.univ.filter fun i => τ i ≤ tof s).card : ℝ) - n * tof s) (Ioi s) s := by
  have form : (fun r => -Hf τ c (tof r))
      = fun r => -(n / 2 * log (1 + exp (2 * r))) + (∑ i, gg (τ i) r) - c := by
    funext r
    have sr : sof (tof r) = r := by
      have h := one_sub_tof r
      unfold sof
      rw [h]
      unfold tof
      rw [div_inv_eq_mul, div_mul_cancel₀ _ (by positivity), log_exp]
      ring
    have e : ∀ i, chordMean (tof r) (τ i)
        = -(log (1 + exp (2 * r)) / 2) + gg (τ i) r := by
      intro i
      rw [chordMean_eq (tof_mem r) (hτ i), sr, one_sub_tof, log_inv]
      ring
    unfold Hf
    rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  rw [form]
  have a : HasDerivAt (fun r : ℝ => -(n / 2 * log (1 + exp (2 * r)))) (-(n * tof s)) s := by
    have b : HasDerivAt (fun r : ℝ => 1 + exp (2 * r)) (exp (2 * s) * 2) s := by
      have := ((hasDerivAt_id s).const_mul (2 : ℝ)).exp.const_add 1
      simpa using this
    refine (((b.log (by positivity)).const_mul (n / 2 : ℝ)).neg).congr_deriv ?_
    unfold tof
    field_simp
  have d := (a.hasDerivWithinAt.add (HasDerivWithinAt.fun_sum (u := Finset.univ)
    fun i _ => hasDerivWithinAt_gg (hτ i) s)).sub_const c
  refine d.congr_deriv ?_
  rw [Finset.sum_boole]
  ring

/-! ### (10) and (15) with the exponent `3/2` -/

lemma abs_hp1_le_sharp (y : ℝ) : |hp1 y| ≤ 2 * (hp y * √(hp y)) := by
  have h0 := pp_nonneg y
  have h := hp_pos y
  have a : pp y ^ 4 * hp y ^ 2 ≤ 1 := by
    have b : hp y ^ 2 * (1 + pp y ^ 4) = 1 := hp_sq y
    have d := sq_nonneg (hp y)
    linarith
  have s : pp y ^ 3 * (hp y * √(hp y)) ≤ 1 := by
    have e : (pp y ^ 3 * (hp y * √(hp y))) ^ 4 = (pp y ^ 4 * hp y ^ 2) ^ 3 := by
      have r : √(hp y) ^ 4 = hp y ^ 2 := by
        rw [show 4 = 2 * 2 by norm_num, pow_mul, sq_sqrt h.le]
      rw [mul_pow, mul_pow, r]; ring
    have le : (pp y ^ 3 * (hp y * √(hp y))) ^ 4 ≤ 1 ^ 4 := by
      rw [e, one_pow]
      exact pow_le_one₀ (by positivity) a
    exact le_of_pow_le_pow_left₀ (by norm_num) zero_le_one le
  have e : |hp1 y| = 2 * (pp y ^ 3 * (hp y * √(hp y))) * (hp y * √(hp y)) := by
    have r : √(hp y) ^ 2 = hp y := sq_sqrt h.le
    rw [hp1, abs_mul, abs_mul, abs_neg, abs_two, abs_of_nonneg (pow_nonneg h0 3),
      abs_of_nonneg (pow_nonneg h.le 3)]
    have : hp y ^ 3 = (hp y * √(hp y)) * (hp y * √(hp y)) := by
      rw [mul_mul_mul_comm, ← sq (√(hp y)), r]; ring
    rw [this]; ring
  rw [e]
  have := mul_le_mul_of_nonneg_right s (show 0 ≤ hp y * √(hp y) by positivity)
  linarith

/-- The first bound of (10) for the multiplier of the band. -/
theorem abs_twoSided_ρ₁_le {w : ℝ} (hw : 0 < w) (c ℓ : ℝ) (hℓ : 0 ≤ ℓ) (z : ℝ) :
    |(twoSided hw c ℓ hℓ).ρ₁ z|
      ≤ 2 * ((twoSided hw c ℓ hℓ).ρ z * √((twoSided hw c ℓ hℓ).ρ z)) / w := by
  have one : ∀ (ε : ℝ) (hε : |ε| = 1) (z : ℝ), |(oneSided hw ε c ℓ hε).ρ₁ z|
      ≤ 2 * ((oneSided hw ε c ℓ hε).ρ z * √((oneSided hw ε c ℓ hε).ρ z)) / w := by
    intro ε hε z
    show |hp1 _ * (ε / w)| ≤ 2 * (hp _ * √(hp _)) / w
    rw [abs_mul, abs_div, hε, abs_of_pos hw, mul_one_div]
    exact div_le_div_of_nonneg_right (abs_hp1_le_sharp _) hw.le
  have val : (twoSided hw c ℓ hℓ).ρ z
      = (oneSided hw 1 c ℓ abs_one).ρ z + (oneSided hw (-1) c ℓ (by simp)).ρ z - 1 := rfl
  have der : (twoSided hw c ℓ hℓ).ρ₁ z
      = (oneSided hw 1 c ℓ abs_one).ρ₁ z + (oneSided hw (-1) c ℓ (by simp)).ρ₁ z := rfl
  rcases le_total c z with h | h
  · have a : (-1 * (z - c) - ℓ) / w ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le
    have e : (oneSided hw (-1) c ℓ (by simp)).ρ z = 1 := hp_of_nonpos a
    have e' : (oneSided hw (-1) c ℓ (by simp)).ρ₁ z = 0 := by
      show hp1 _ * _ = 0
      rw [hp1_of_nonpos a, zero_mul]
    rw [val, der, e, e', add_zero, add_sub_cancel_right]
    exact one 1 abs_one z
  · have a : (1 * (z - c) - ℓ) / w ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hw.le
    have e : (oneSided hw 1 c ℓ abs_one).ρ z = 1 := hp_of_nonpos a
    have e' : (oneSided hw 1 c ℓ abs_one).ρ₁ z = 0 := by
      show hp1 _ * _ = 0
      rw [hp1_of_nonpos a, zero_mul]
    rw [val, der, e, e', zero_add, add_sub_cancel_left]
    exact one (-1) (by simp) z

/-- Estimate (15). -/
theorem change_of_radius_sharp {w : ℝ} (hw0 : 0 < w) (c ℓ : ℝ) (hℓ : 0 ≤ ℓ) (hn : 1 ≤ n)
    (hw : 100 * √n ≤ w) (hwn : w ≤ n) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hμ : (twoSided hw0 c ℓ hℓ).ρ (n * t) ≤ 1 / 2) :
    let M := twoSided hw0 c ℓ hℓ
    let μ := M.ρ (n * t)
    |n * Tfun M n t - n * t| ≤ 12 * n * (μ * √μ) / w ∧
      |Tfun' M n t - 1| ≤ 52 * ((n / w ^ 2) * μ ^ 2 + μ * √μ / w) := by
  intro M μ
  have μ0 : 0 < μ := M.pos _
  have h := change_of_radius M hn hw hwn ht hμ
  have a0 : 0 < 1 - μ := by have : μ ≤ 1 / 2 := hμ; linarith
  have ub : |ufun M n t| ≤ 4 * (μ * √μ) / w := by
    have h1 : |M.ρ₁ (n * t)| ≤ 2 * (μ * √μ) / w := abs_twoSided_ρ₁_le hw0 c ℓ hℓ _
    change |-M.ρ₁ (n * t) / (1 - μ)| ≤ _
    rw [abs_div, abs_neg, abs_of_pos a0, div_le_iff₀ a0]
    refine h1.trans ?_
    have half : 1 / 2 ≤ 1 - μ := by have : μ ≤ 1 / 2 := hμ; linarith
    have := mul_le_mul_of_nonneg_left half
      (show 0 ≤ 4 * (μ * √μ) / w by positivity)
    have e : 4 * (μ * √μ) / w * (1 / 2) = 2 * (μ * √μ) / w := by ring
    linarith
  have small : 24 * |ufun M n t| ≤ 1 := by
    have s : √μ ≤ 1 := sqrt_le_one.2 (M.le_one _)
    have p : μ * √μ ≤ 1 := (mul_le_of_le_one_left (sqrt_nonneg _) (M.le_one _)).trans s
    have w100 : 100 ≤ w := by
      have : 1 ≤ √(n : ℝ) := one_le_sqrt.2 (by exact_mod_cast hn)
      linarith
    have : 4 * (μ * √μ) / w ≤ 4 / 100 :=
      div_le_div₀ (by norm_num) (by linarith) (by norm_num) w100
    linarith
  constructor
  · refine (abs_Tt_sub_le ht small).trans ?_
    have := mul_le_mul_of_nonneg_left ub (show (0 : ℝ) ≤ 3 * n by positivity)
    refine this.trans_eq ?_
    ring
  · refine h.2.2.2.2.2.trans ?_
    have a : 12 * |ufun M n t| ≤ 48 * (μ * √μ / w) := by
      refine (mul_le_mul_of_nonneg_left ub (by norm_num)).trans_eq ?_
      ring
    have p : 0 ≤ μ * √μ / w := by positivity
    have q : 0 ≤ (n : ℝ) / w ^ 2 * μ ^ 2 := by positivity
    change 12 * |ufun M n t| + 52 * (n / w ^ 2) * μ ^ 2 ≤ _
    rw [mul_add]
    linarith

end SphericalCapDiscrepancy
