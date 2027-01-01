import Conjectures.ChaudharyKhmiriMazhouda.Character
import Conjectures.ChaudharyKhmiriMazhouda.DigammaSeries
import Conjectures.ChaudharyKhmiriMazhouda.LiExistence
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup

/-!
# The completed function and its symmetries

`Lam w = (3/π)^((w+1)/2) Γ((w+1)/2) L(w, χ)` is entire, satisfies `Lam w = Lam (1-w)` and
`conj (Lam (conj w)) = Lam w`, and has growth `exp(o(|w|²))`. Its vertical shifts are therefore
`StripFunction`s, and their complex Li coefficients exist.
-/

namespace ChaudharyKhmiriMazhouda

open Complex Filter Topology DirichletCharacter ComplexConjugate

/-- The completed Dirichlet function of section 2, as an entire function. -/
noncomputable def Lam (w : ℂ) : ℂ := (3 : ℂ) ^ ((w + 1) / 2) * completedLFunction chi w

theorem differentiable_Lam : Differentiable ℂ Lam := by
  have h1 : Differentiable ℂ (fun w : ℂ => (3 : ℂ) ^ ((w + 1) / 2)) := fun w =>
    (((differentiable_id.add_const 1).div_const 2) w).const_cpow (Or.inl (by norm_num))
  exact h1.mul (differentiable_completedLFunction chi_ne_one)

lemma completed_eq {w : ℂ} (hw : Gammaℝ (w + 1) ≠ 0) :
    completedLFunction chi w = Gammaℝ (w + 1) * Lchi w := by
  rw [Lchi, LFunction_eq_completed_div_gammaFactor chi w (Or.inr (by norm_num)),
    chi_odd.gammaFactor_def]
  field_simp

/-- The product formula for the completed function away from the poles of the gamma factor. -/
theorem Lam_eq {w : ℂ} (hw : ∀ n : ℕ, w ≠ -(2 * n + 1)) :
    Lam w = ((3 / Real.pi : ℝ) : ℂ) ^ ((w + 1) / 2) * Gamma ((w + 1) / 2) * Lchi w := by
  have h1 : Gammaℝ (w + 1) ≠ 0 := by
    rw [Ne, Gammaℝ_eq_zero_iff]
    rintro ⟨n, hn⟩
    exact hw n (by linear_combination hn)
  rw [Lam, completed_eq h1, Gammaℝ_def, ofReal_div,
    div_cpow_ofReal_nonneg (by norm_num) Real.pi_pos.le, neg_div, cpow_neg]
  push_cast; ring

lemma Lam_eq_of_re {w : ℂ} (hw : 0 < w.re) :
    Lam w = ((3 / Real.pi : ℝ) : ℂ) ^ ((w + 1) / 2) * Gamma ((w + 1) / 2) * Lchi w :=
  Lam_eq fun n h => by
    rw [h] at hw; simp at hw
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]

lemma gaussSum_chi : gaussSum chi ZMod.stdAddChar = I * (3 : ℂ) ^ (1 / 2 : ℂ) := by
  have h0 : ∀ f : ZMod 3 → ℂ, ∑ a, f a = f 0 + f 1 + f 2 := fun f => Fin.sum_univ_three f
  rw [gaussSum, h0, chi_zero, chi_one, chi_two]
  have e1 : ZMod.stdAddChar (1 : ZMod 3) = exp (2 * Real.pi * I * (1 : ℤ) / (3 : ℕ)) := by
    rw [← ZMod.stdAddChar_coe]; simp
  have e2 : ZMod.stdAddChar (2 : ZMod 3) = exp (2 * Real.pi * I * (-1 : ℤ) / (3 : ℕ)) := by
    rw [← ZMod.stdAddChar_coe]; congr 1
  have h3 : ((3 : ℂ)) ^ (1 / 2 : ℂ) = (√3 : ℝ) := by
    rw [Real.sqrt_eq_rpow, ofReal_cpow (by norm_num)]; norm_num
  have a1 : (2 * Real.pi * I * (1 : ℤ) / (3 : ℕ) : ℂ) = ((Real.pi - Real.pi / 3 : ℝ) : ℂ) * I := by
    push_cast; ring
  have a2 : (2 * Real.pi * I * (-1 : ℤ) / (3 : ℕ) : ℂ) =
      ((-(Real.pi - Real.pi / 3) : ℝ) : ℂ) * I := by push_cast; ring
  rw [e1, e2, h3, a1, a2, exp_mul_I, exp_mul_I, ← ofReal_cos, ← ofReal_sin, ← ofReal_cos,
    ← ofReal_sin, Real.cos_neg, Real.sin_neg, Real.sin_pi_sub, Real.sin_pi_div_three]
  push_cast; ring

lemma rootNumber_chi : rootNumber chi = 1 := by
  rw [rootNumber, gaussSum_chi, ite_eq_right chi_odd.not_even, pow_one]
  have h3 : (3 : ℂ) ^ (1 / 2 : ℂ) ≠ 0 := by simp [cpow_eq_zero_iff]
  have := I_ne_zero
  push_cast
  field_simp

/-- The functional equation `Lam (1 - w) = Lam w`. -/
theorem Lam_one_sub (w : ℂ) : Lam (1 - w) = Lam w := by
  rw [Lam, Lam, chi_primitive.completedLFunction_one_sub, rootNumber_chi, chi_inv, mul_one,
    ← mul_assoc]
  congr 1
  push_cast
  rw [← cpow_add _ _ (by norm_num)]; congr 1; ring

lemma conj_cpow_real {x : ℝ} (hx : 0 ≤ x) (z : ℂ) :
    conj ((x : ℂ) ^ z) = (x : ℂ) ^ (conj z) := by
  rw [cpow_conj _ _ (by rw [arg_ofReal_of_nonneg hx]; exact Real.pi_ne_zero.symm), conj_ofReal]

lemma conj_LSeries {s : ℂ} (hs : 1 < s.re) : conj (Lchi (conj s)) = Lchi s := by
  have hs' : 0 < s.re := by linarith
  have h1 := hasSum_pair hs'
  have h2 := hasSum_pair (s := conj s) (by simpa using hs')
  have h3 := (hasSum_conj' (f := fun k => pairTerm k (conj s))).2 h2
  refine h3.unique ?_
  refine h1.congr_fun fun k => ?_
  have hc : ∀ x : ℝ, 0 ≤ x → conj ((x : ℂ) ^ (-conj s)) = (x : ℂ) ^ (-s) := by
    intro x hx
    rw [conj_cpow_real hx]; simp
  rw [pairTerm, map_sub, hc _ (by positivity), hc _ (by positivity)]; rfl

/-- The completed function is real on the real axis. -/
theorem conj_Lam (w : ℂ) : conj (Lam (conj w)) = Lam w := by
  have hd : Differentiable ℂ (fun w => conj (Lam (conj w))) := by
    intro w
    have := (differentiable_Lam (conj w)).conj_conj
    simpa [Function.comp_def] using this
  have h1 : AnalyticOnNhd ℂ (fun w => conj (Lam (conj w))) Set.univ := fun z _ => hd.analyticAt z
  have h2 : AnalyticOnNhd ℂ Lam Set.univ := fun z _ => differentiable_Lam.analyticAt z
  have h3 : (fun w => conj (Lam (conj w))) =ᶠ[𝓝 2] Lam := by
    filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
      (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
    have hz1 : 1 < z.re := hz
    rw [Lam_eq_of_re (w := z) (by linarith), Lam_eq_of_re (w := conj z) (by simp; linarith),
      map_mul, map_mul, conj_LSeries hz1]
    congr 2
    · rw [conj_cpow_real (by positivity)]; simp [StripFunction.conj_two]
    · rw [← Gamma_conj]; simp [StripFunction.conj_two]
  exact congrFun (h1.eq_of_eventuallyEq h2 h3) w

lemma Lam_ne_zero {w : ℂ} (hw : 1 ≤ w.re) : Lam w ≠ 0 := by
  rw [Lam_eq_of_re (by linarith)]
  refine mul_ne_zero (mul_ne_zero ?_ ?_)
    (LFunction_ne_zero_of_one_le_re chi (Or.inl chi_ne_one) hw)
  · have : (3 / Real.pi : ℝ) ≠ 0 := by positivity
    simp [cpow_eq_zero_iff, Real.pi_ne_zero]
  · apply Gamma_ne_zero_of_re_pos
    have : ((w + 1) / 2).re = (w.re + 1) / 2 := by simp
    rw [this]; linarith

/-- All zeros of the completed function lie in the open critical strip. -/
theorem Lam_strip {w : ℂ} (h : Lam w = 0) : 0 < w.re ∧ w.re < 1 := by
  constructor
  · by_contra h1
    refine Lam_ne_zero (w := 1 - w) (by simp; linarith) ?_
    rw [Lam_one_sub, h]
  · by_contra h1
    exact Lam_ne_zero (by linarith) h

/-! ### Growth -/

lemma norm_Gamma_le {z : ℂ} (hz : 0 < z.re) : ‖Gamma z‖ ≤ Real.Gamma z.re := by
  rw [Gamma_eq_integral hz, GammaIntegral, Real.Gamma_eq_integral hz]
  refine (MeasureTheory.norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
  have hx' : 0 < x := hx
  rw [norm_mul, norm_real, norm_cpow_eq_rpow_re_of_pos hx', Real.norm_of_nonneg (Real.exp_pos _).le]
  simp

lemma Gamma_growth {x y : ℝ} (hx : 3 / 4 ≤ x) (hxy : x + 2 ≤ y) :
    Real.Gamma x ≤ 2 * Real.exp (y * Real.log y) := by
  have h1 : Real.Gamma (x + 1 + 1) = (x + 1) * (x * Real.Gamma x) := by
    rw [Real.Gamma_add_one (by linarith), Real.Gamma_add_one (by linarith)]
  have hG : 0 < Real.Gamma x := Real.Gamma_pos_of_pos (by linarith)
  have h2 : Real.Gamma x ≤ 2 * Real.Gamma (x + 1 + 1) := by
    rw [h1]; nlinarith [mul_pos hG (by linarith : 0 < x)]
  set n := ⌊y⌋₊ with hn
  have hy2 : 2 ≤ y := by linarith
  have hny : (n : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hyn : y < n + 1 := Nat.lt_floor_add_one y
  have hn2 : 2 ≤ n := Nat.le_floor (by exact_mod_cast hy2)
  have h3 : Real.Gamma (x + 1 + 1) ≤ Real.Gamma ((n : ℝ) + 1) :=
    Real.Gamma_strictMonoOn_Ici.monotoneOn (Set.mem_Ici.2 (by linarith))
      (Set.mem_Ici.2 (by linarith)) (by linarith)
  rw [Real.Gamma_nat_eq_factorial] at h3
  have h4 : (n.factorial : ℝ) ≤ (n : ℝ) ^ n := by exact_mod_cast Nat.factorial_le_pow n
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have h5 : (n : ℝ) ^ n = Real.exp (n * Real.log n) := by
    rw [← Real.rpow_natCast, Real.rpow_def_of_pos hn0, mul_comm]
  have h6 : (n : ℝ) * Real.log n ≤ y * Real.log y := by
    have : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
    have := Real.log_le_log hn0 hny
    gcongr
  have := Real.exp_le_exp.2 h6
  linarith

lemma growth_elementary (A : ℝ) : ∀ ε > 0, ∃ R₀ : ℝ, 1 ≤ R₀ ∧ ∀ r : ℝ, R₀ ≤ r →
    A * r + A + (r + 4) * Real.log (r + 4) ≤ ε * r ^ 2 := by
  intro ε hε
  have hl : (fun r : ℝ => A * r + A + (r + 4) * Real.log (r + 4)) =o[atTop]
      fun r : ℝ => r ^ 2 := by
    have h0 : (fun r : ℝ => r) =o[atTop] fun r : ℝ => r ^ 2 := by
      simpa using Asymptotics.isLittleO_pow_pow_atTop_of_lt (𝕜 := ℝ) (show 1 < 2 by norm_num)
    have h1 : (fun _ : ℝ => A) =o[atTop] fun r : ℝ => r ^ 2 :=
      Asymptotics.isLittleO_const_left.2 (Or.inr
        (tendsto_norm_atTop_atTop.comp (tendsto_pow_atTop two_ne_zero)))
    have ht : Tendsto (fun r : ℝ => r + 4) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_id
    have h2 : (fun r : ℝ => Real.log (r + 4)) =o[atTop] fun r : ℝ => r + 4 :=
      Real.isLittleO_log_id_atTop.comp_tendsto ht
    have h4 : (fun r : ℝ => r + 4) =O[atTop] fun r : ℝ => r := by
      refine Asymptotics.IsBigO.of_bound 5 ?_
      filter_upwards [eventually_ge_atTop 1] with r hr
      rw [Real.norm_of_nonneg (by linarith), Real.norm_of_nonneg (by linarith)]; linarith
    have h5 := h4.mul_isLittleO (h2.trans_isBigO h4)
    have h6 : (fun r : ℝ => (r + 4) * Real.log (r + 4)) =o[atTop] fun r : ℝ => r ^ 2 := by
      simpa [sq] using h5
    exact ((h0.const_mul_left A).add h1).add h6
  obtain ⟨R, hR⟩ := eventually_atTop.1 (hl.bound hε)
  refine ⟨max R 1, le_max_right _ _, fun r hr => ?_⟩
  have h1 := hR r ((le_max_left _ _).trans hr)
  rw [Real.norm_of_nonneg (sq_nonneg r)] at h1
  exact (le_abs_self _).trans h1

lemma exists_Lam_bound : ∃ A : ℝ, 0 ≤ A ∧ ∀ w : ℂ, 1 / 2 ≤ w.re → ∀ r : ℝ, ‖w‖ ≤ r →
    ‖Lam w‖ ≤ Real.exp (A * r + A + (r + 4) * Real.log (r + 4)) := by
  obtain ⟨C, hC, hL⟩ := exists_Lchi_bound
  refine ⟨C + 1, by linarith, fun w hw r hr => ?_⟩
  have hr0 : 0 ≤ r := (norm_nonneg w).trans hr
  have hre : w.re ≤ r := (re_le_norm w).trans hr
  have e : ((w + 1) / 2).re = (w.re + 1) / 2 := by simp
  rw [Lam_eq_of_re (by linarith), norm_mul, norm_mul]
  have hpi := Real.pi_gt_three
  have h1 : ‖((3 / Real.pi : ℝ) : ℂ) ^ ((w + 1) / 2)‖ ≤ 1 := by
    rw [norm_cpow_eq_rpow_re_of_pos (by positivity), e]
    exact Real.rpow_le_one (by positivity) ((div_le_one Real.pi_pos).2 hpi.le) (by linarith)
  have h2 : ‖Gamma ((w + 1) / 2)‖ ≤ 2 * Real.exp ((r + 4) * Real.log (r + 4)) := by
    refine (norm_Gamma_le (by rw [e]; linarith)).trans ?_
    rw [e]; exact Gamma_growth (by linarith) (by linarith)
  have h3 : ‖Lchi w‖ ≤ C * r := (hL w hw).trans (by gcongr)
  have h4 : 2 * (C * r) ≤ Real.exp ((C + 1) * r + (C + 1)) := by
    have h5 := Real.add_one_le_exp (C * r)
    have h6 : Real.exp (C * r + 1) ≤ Real.exp ((C + 1) * r + (C + 1)) :=
      Real.exp_le_exp.2 (by nlinarith)
    have h7 : 2 * Real.exp (C * r) ≤ Real.exp (C * r + 1) := by
      rw [Real.exp_add, mul_comm]
      have := Real.add_one_le_exp (1 : ℝ)
      gcongr; linarith
    linarith
  calc _ ≤ 1 * (2 * Real.exp ((r + 4) * Real.log (r + 4))) * (C * r) := by gcongr
    _ = 2 * (C * r) * Real.exp ((r + 4) * Real.log (r + 4)) := by ring
    _ ≤ Real.exp ((C + 1) * r + (C + 1)) * Real.exp ((r + 4) * Real.log (r + 4)) := by gcongr
    _ = _ := by rw [← Real.exp_add]

/-- The shifted completed function `F(s) = Lam (s + it)`. -/
noncomputable def shifted (t : ℝ) (s : ℂ) : ℂ := Lam (s + t * I)

lemma shifted_growth (t : ℝ) : SubGaussian (shifted t) := by
  obtain ⟨A, -, hb⟩ := exists_Lam_bound
  intro ε hε
  obtain ⟨R₀, hR1, hR⟩ := growth_elementary A (ε / 4) (by positivity)
  refine ⟨max R₀ (1 + |t|), fun z hz => ?_⟩
  have hz1 : R₀ ≤ ‖z‖ := (le_max_left _ _).trans hz
  have hz2 : 1 + |t| ≤ ‖z‖ := (le_max_right _ _).trans hz
  have hT : ‖(t : ℂ) * I‖ = |t| := by simp
  have key : ∀ w : ℂ, 1 / 2 ≤ w.re → ‖w‖ ≤ 2 * ‖z‖ → ‖Lam w‖ ≤ Real.exp (ε * ‖z‖ ^ 2) := by
    intro w hw hwz
    refine (hb w hw _ hwz).trans (Real.exp_le_exp.2 ?_)
    refine (hR (2 * ‖z‖) (by linarith)).trans (le_of_eq ?_)
    ring
  unfold shifted
  rcases le_total (1 / 2) (z + t * I).re with h | h
  · refine key _ h ((norm_add_le _ _).trans ?_)
    rw [hT]; linarith
  · rw [← Lam_one_sub]
    refine key _ (by rw [sub_re, one_re]; linarith) ?_
    refine (norm_sub_le _ _).trans ?_
    have := norm_add_le z (t * I)
    rw [hT] at this
    rw [norm_one]; linarith

theorem shifted_strip (t : ℝ) : StripFunction (shifted t) 1 where
  diff := differentiable_Lam.comp (differentiable_id.add_const _)
  growth := shifted_growth t
  strip ρ h := by simpa using Lam_strip h
  unit := one_ne_zero
  symm s := by
    have h : 1 - conj s + t * I = conj (1 - (s + t * I)) := by simp; ring
    rw [shifted, shifted, one_mul, h, conj_Lam, Lam_one_sub]

lemma shifted_conj (t : ℝ) (s : ℂ) :
    shifted t s = conj (shifted t (conj s - 2 * t * I)) := by
  have h : conj s - 2 * t * I + t * I = conj (s + t * I) := by simp; ring
  rw [shifted, shifted, h, conj_Lam]

/-! ### The logarithmic derivative -/

lemma logDeriv_Lam {w : ℂ} (hw : 0 < w.re) (hL : Lchi w ≠ 0) : logDeriv Lam w =
    ((1 / 2 * Real.log (3 / Real.pi) : ℝ) : ℂ) + 1 / 2 * digamma ((w + 1) / 2) +
      logDeriv Lchi w := by
  have hev : Lam =ᶠ[𝓝 w] fun w => ((3 / Real.pi : ℝ) : ℂ) ^ ((w + 1) / 2) *
      Gamma ((w + 1) / 2) * Lchi w := by
    filter_upwards [isOpen_right.mem_nhds hw] with z hz using Lam_eq_of_re hz
  have hpos : (0 : ℝ) < 3 / Real.pi := by positivity
  have hbase : ((3 / Real.pi : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hpos.ne'
  have hlin : HasDerivAt (fun w : ℂ => (w + 1) / 2) (1 / 2) w :=
    ((hasDerivAt_id w).add_const 1).div_const 2
  have hre : 0 < ((w + 1) / 2).re := by
    have : ((w + 1) / 2).re = (w.re + 1) / 2 := by simp
    rw [this]; linarith
  have hG0 := Gamma_ne_zero_of_re_pos hre
  have hGd : DifferentiableAt ℂ Gamma ((w + 1) / 2) := differentiableAt_Gamma _ fun m h => by
    rw [h] at hre; simp at hre
    linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have h1 := hlin.const_cpow (c := ((3 / Real.pi : ℝ) : ℂ)) (Or.inl hbase)
  have h2 : HasDerivAt (fun w : ℂ => Gamma ((w + 1) / 2)) (deriv Gamma ((w + 1) / 2) * (1 / 2)) w :=
    hGd.hasDerivAt.comp w hlin
  have h3 := (h1.mul h2).mul (differentiable_Lchi w).hasDerivAt
  have hc0 : ((3 / Real.pi : ℝ) : ℂ) ^ ((w + 1) / 2) ≠ 0 := by
    rw [Ne, cpow_eq_zero_iff]; exact fun h => hbase h.1
  rw [(logDeriv_congr_nhds hev).eq_of_nhds, logDeriv_apply]
  rw [show (fun w : ℂ => ((3 / Real.pi : ℝ) : ℂ) ^ ((w + 1) / 2) * Gamma ((w + 1) / 2) * Lchi w) =
    ((fun w : ℂ => ((3 / Real.pi : ℝ) : ℂ) ^ ((w + 1) / 2)) * (fun w => Gamma ((w + 1) / 2))) *
      Lchi from rfl, h3.deriv, digamma_def, logDeriv_apply, logDeriv_apply, ofReal_mul,
    ofReal_log hpos.le]
  simp only [Pi.mul_apply]
  push_cast
  field_simp

/-- The derivative of the previous formula. -/
lemma deriv_logDeriv_Lam {w : ℂ} (hw : 0 < w.re) (hL : Lchi w ≠ 0) : deriv (logDeriv Lam) w =
    1 / 4 * deriv digamma ((w + 1) / 2) +
      (iteratedDeriv 2 Lchi w / Lchi w - (deriv Lchi w / Lchi w) ^ 2) := by
  have hev : logDeriv Lam =ᶠ[𝓝 w] fun w => ((1 / 2 * Real.log (3 / Real.pi) : ℝ) : ℂ) +
      1 / 2 * digamma ((w + 1) / 2) + logDeriv Lchi w := by
    filter_upwards [isOpen_right.mem_nhds hw,
      differentiable_Lchi.continuous.continuousAt.eventually_ne hL] with z hz hz2
    exact logDeriv_Lam hz hz2
  have hlin : HasDerivAt (fun w : ℂ => (w + 1) / 2) (1 / 2) w :=
    ((hasDerivAt_id w).add_const 1).div_const 2
  have hre : 0 < ((w + 1) / 2).re := by
    have : ((w + 1) / 2).re = (w.re + 1) / 2 := by simp
    rw [this]; linarith
  have hdig : DifferentiableAt ℂ digamma ((w + 1) / 2) := by
    have hU : IsOpen {z : ℂ | 0 < z.re} := isOpen_right
    have hG : DifferentiableOn ℂ Gamma {z : ℂ | 0 < z.re} := fun z hz =>
      (differentiableAt_Gamma _ fun m h => by
        have hz' : 0 < z.re := hz
        rw [h] at hz'; simp at hz'
        linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]).differentiableWithinAt
    exact ((hG.deriv hU).div hG fun z hz => Gamma_ne_zero_of_re_pos hz).differentiableAt
      (hU.mem_nhds hre)
  have h1 : HasDerivAt (fun w : ℂ => digamma ((w + 1) / 2))
      (deriv digamma ((w + 1) / 2) * (1 / 2)) w := hdig.hasDerivAt.comp w hlin
  have hd2 : DifferentiableAt ℂ (deriv Lchi) w :=
    ((differentiable_Lchi.analyticAt w).deriv).differentiableAt
  have h2 := hd2.hasDerivAt.div (differentiable_Lchi w).hasDerivAt hL
  have h3 := ((h1.const_mul (1 / 2)).const_add
    ((1 / 2 * Real.log (3 / Real.pi) : ℝ) : ℂ)).add h2
  rw [hev.deriv_eq]
  refine h3.deriv.trans ?_
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  field_simp; ring

lemma logDeriv_shifted (t : ℝ) (s : ℂ) : logDeriv (shifted t) s = logDeriv Lam (s + t * I) := by
  rw [logDeriv_apply, logDeriv_apply]
  unfold shifted
  rw [deriv_comp_add_const]

lemma deriv_logDeriv_shifted (t : ℝ) (s : ℂ) :
    deriv (logDeriv (shifted t)) s = deriv (logDeriv Lam) (s + t * I) := by
  have : logDeriv (shifted t) = fun s => logDeriv Lam (s + t * I) := funext (logDeriv_shifted t)
  rw [this, deriv_comp_add_const]

/-- The logarithmic derivative of `L` is bounded on `Re s = 2`. -/
lemma exists_logDeriv_bound : ∃ C : ℝ, ∀ y : ℝ, ‖logDeriv Lchi (2 + y * I)‖ ≤ C := by
  set f : ℕ → ℂ := fun n => chi n * (ArithmeticFunction.vonMangoldt n : ℂ)
  refine ⟨∑' n, ‖LSeries.term f 2 n‖, fun y => ?_⟩
  have hs : (1 : ℝ) < (2 + y * I : ℂ).re := by norm_num
  have h1 := LSeries_twist_vonMangoldt_eq chi hs
  have h2 : logDeriv Lchi (2 + y * I) = -LSeries f (2 + y * I) := by
    have h3 : LSeries f (2 + y * I) = _ := h1
    rw [h3, logDeriv_apply, deriv_LFunction_eq_deriv_LSeries chi hs,
      show Lchi (2 + y * I) = _ from LFunction_eq_LSeries chi hs, neg_div, neg_neg]
  have hsum : Summable fun n => ‖LSeries.term f 2 n‖ :=
    (LSeriesSummable_twist_vonMangoldt chi (show (1 : ℝ) < (2 : ℂ).re by norm_num)).norm
  rw [h2, norm_neg]
  refine tsum_of_norm_bounded hsum.hasSum fun n => le_of_eq ?_
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq]; norm_num

theorem shifted_small (t : ℝ) : ∀ ε > 0, ∃ T₀ : ℝ, ∀ u : ℝ, T₀ ≤ |u| →
    (logDeriv (shifted t) (2 + u * I)).re ≤ ε * |u| := by
  intro ε hε
  obtain ⟨C, hC⟩ := exists_logDeriv_bound
  obtain ⟨Y, hY⟩ := re_digamma_small ε hε
  set D := |1 / 2 * Real.log (3 / Real.pi)| + |C|
  refine ⟨max (2 * |Y| + |t|) (|t| + 4 * D / ε), fun u hu => ?_⟩
  have hu1 : 2 * |Y| + |t| ≤ |u| := (le_max_left _ _).trans hu
  have hu2 : |t| + 4 * D / ε ≤ |u| := (le_max_right _ _).trans hu
  have hut : |u| - |t| ≤ |u + t| := by
    have := abs_sub (u + t) t; rw [add_sub_cancel_right] at this; linarith
  have hut' : |u + t| ≤ |u| + |t| := abs_add_le u t
  have hD : 0 ≤ D := by positivity
  have hDe : 4 * D ≤ ε * (|u| - |t|) := by
    have : 4 * D / ε ≤ |u| - |t| := by linarith
    rw [div_le_iff₀ hε] at this; linarith
  have e : (2 + u * I + t * I : ℂ) = 2 + ((u + t : ℝ) : ℂ) * I := by push_cast; ring
  have hre : (2 + ((u + t : ℝ) : ℂ) * I).re = 2 := by simp
  rw [logDeriv_shifted, e, logDeriv_Lam (by rw [hre]; norm_num)
    (LFunction_ne_zero_of_one_le_re chi (Or.inl chi_ne_one) (by rw [hre]; norm_num))]
  have e2 : (2 + ((u + t : ℝ) : ℂ) * I + 1) / 2 = 3 / 2 + (((u + t) / 2 : ℝ) : ℂ) * I := by
    push_cast; ring
  have ha : |(u + t) / 2| = |u + t| / 2 := by rw [abs_div, abs_two]
  have h1 := hY ((u + t) / 2) (by rw [ha]; linarith [le_abs_self Y])
  refine (re_le_norm _).trans ((norm_add₃_le).trans ?_)
  rw [e2, norm_mul, norm_real, Real.norm_eq_abs]
  have h2 := hC (u + t)
  have h3 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  rw [h3]
  rw [ha] at h1
  have h4 : ε * (|u + t| / 2) ≤ ε * ((|u| + |t|) / 2) := by gcongr
  have h5 : |t| ≤ |u| := by linarith [abs_nonneg Y]
  have h6 : ε * ((|u| + |t|) / 2) ≤ ε * |u| := by gcongr; linarith
  have h7 := le_abs_self C
  have h8 : 0 ≤ ε * |t| := by positivity
  have h9 : 0 ≤ ε * |u| := by positivity
  calc _ ≤ |1 / 2 * Real.log (3 / Real.pi)| + 1 / 2 * (ε * |u|) + |C| := by
        gcongr <;> linarith
    _ = 1 / 2 * (ε * |u|) + D := by ring
    _ ≤ _ := by nlinarith

end ChaudharyKhmiriMazhouda
