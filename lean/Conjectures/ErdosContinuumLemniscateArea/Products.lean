import Conjectures.ErdosContinuumLemniscateArea.Energy

/-!
# Potentials of products of linear factors

For `q z = c ∏ (z - x i)` with `m` factors, `(1/m) log |q|` and its smooth substitute are
logarithmic at infinity. We prove the two integral identities that the lower bound uses.
-/

open MeasureTheory Set Metric Filter Topology
open scoped ComplexConjugate

namespace ErdosContinuumLemniscateArea

noncomputable section

/-- The polynomial function `c ∏ (z - x i)`. -/
def prodFun {m : ℕ} (c : ℂ) (x : Fin m → ℂ) (z : ℂ) : ℂ := c * ∏ i, (z - x i)

variable {m : ℕ} {c : ℂ} {x : Fin m → ℂ} {ε : ℝ}

lemma differentiable_prodFun (c : ℂ) (x : Fin m → ℂ) : Differentiable ℂ (prodFun c x) := by
  unfold prodFun; fun_prop

lemma prodFun_eq_zero_iff (hc : c ≠ 0) {z : ℂ} : prodFun c x z = 0 ↔ ∃ i, z = x i := by
  simp [prodFun, hc, Finset.prod_eq_zero_iff, sub_eq_zero]

lemma log_prodFun (hc : c ≠ 0) {z : ℂ} (hz : ∀ i, z ≠ x i) :
    Real.log ‖prodFun c x z‖ = Real.log ‖c‖ + ∑ i, Real.log ‖z - x i‖ := by
  have h : ∀ i, ‖z - x i‖ ≠ 0 := fun i => norm_ne_zero_iff.2 (sub_ne_zero.2 (hz i))
  rw [prodFun, norm_mul, norm_prod, Real.log_mul (norm_ne_zero_iff.2 hc)
    (Finset.prod_ne_zero_iff.2 fun i _ => h i), Real.log_prod fun i _ => h i]

lemma deriv_prodFun (hc : c ≠ 0) {z : ℂ} (hz : ∀ i, z ≠ x i) :
    deriv (prodFun c x) z / prodFun c x z = ∑ i, 1 / (z - x i) := by
  have h1 : logDeriv (prodFun c x) z = logDeriv (∏ i, fun w => w - x i) z := by
    have e : prodFun c x = fun w => c * (∏ i, fun w => w - x i) w := by
      funext w; simp [prodFun, Finset.prod_apply]
    rw [e, logDeriv_const_mul z c hc]
  have h2 := logDeriv_prod (s := Finset.univ) (f := fun i => fun w : ℂ => w - x i) (x := z)
    (fun i _ => sub_ne_zero.2 (hz i)) (fun i _ => by fun_prop)
  rw [← logDeriv_apply, h1, h2]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [logDeriv_apply, deriv_sub_const, deriv_id'']

lemma term_end {M : ℝ} (hM : 1 ≤ M) {a z : ℂ} (ha : ‖a‖ ≤ M) (hz : 2 * M ≤ ‖z‖) :
    |Real.log ‖z - a‖ - Real.log ‖z‖| ≤ 2 * M / ‖z‖ ∧
      ‖1 / (z - a) - 1 / z‖ ≤ 2 * M / ‖z‖ ^ 2 := by
  have hr : 0 < ‖z‖ := by linarith
  have h1 : ‖z‖ - M ≤ ‖z - a‖ := by linarith [norm_sub_norm_le z a]
  have h2 : ‖z - a‖ ≤ ‖z‖ + M := (norm_sub_le _ _).trans (by linarith)
  have h3 : ‖z‖ / 2 ≤ ‖z - a‖ := by linarith
  have h4 : 0 < ‖z - a‖ := by linarith
  have hz0 : z ≠ 0 := norm_pos_iff.1 hr
  have hza : z - a ≠ 0 := norm_pos_iff.1 h4
  constructor
  · rw [abs_le]
    constructor
    · have h5 := Real.log_le_sub_one_of_pos (div_pos hr h4)
      rw [Real.log_div hr.ne' h4.ne'] at h5
      have h6 : ‖z‖ / ‖z - a‖ - 1 ≤ 2 * M / ‖z‖ := by
        rw [div_sub_one h4.ne', div_le_div_iff₀ h4 hr]
        nlinarith [mul_le_mul_of_nonneg_left h3 (show 0 ≤ 2 * M by linarith)]
      linarith
    · have h5 := Real.log_le_sub_one_of_pos (div_pos h4 hr)
      rw [Real.log_div h4.ne' hr.ne'] at h5
      have h6 : ‖z - a‖ / ‖z‖ - 1 ≤ 2 * M / ‖z‖ := by
        rw [div_sub_one hr.ne']; gcongr; linarith
      linarith
  · have e : 1 / (z - a) - 1 / z = a / ((z - a) * z) := by field_simp; ring
    rw [e, norm_div, norm_mul]
    calc ‖a‖ / (‖z - a‖ * ‖z‖) ≤ M / (‖z‖ / 2 * ‖z‖) := by gcongr
      _ = _ := by field_simp

/-- The logarithm of the product at infinity. -/
lemma logEnd_log (hm : 0 < m) (hc : c ≠ 0) :
    LogEnd (fun z => (1 / m) * Real.log ‖prodFun c x z‖)
      (fun z => (1 / m : ℝ) * deriv (prodFun c x) z / (2 * prodFun c x z))
      (1 / m * Real.log ‖c‖) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set M : ℝ := 1 + ∑ i, ‖x i‖ with hM
  have hM1 : 1 ≤ M := by linarith [Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => norm_nonneg (x i)]
  have hx : ∀ i, ‖x i‖ ≤ M := fun i => by
    have := Finset.single_le_sum (fun i _ => norm_nonneg (x i)) (Finset.mem_univ i)
    linarith
  refine ⟨2 * M, 2 * M, by positivity, by linarith, fun z hz => ?_⟩
  have hr : 0 < ‖z‖ := by linarith
  have hz0 : z ≠ 0 := norm_pos_iff.1 hr
  have hne : ∀ i, z ≠ x i := fun i h => by
    have := hx i; rw [← h] at this; linarith
  constructor
  · beta_reduce
    rw [log_prodFun hc hne]
    have e : 1 / (m : ℝ) * (Real.log ‖c‖ + ∑ i, Real.log ‖z - x i‖) - Real.log ‖z‖ -
        1 / m * Real.log ‖c‖ = 1 / m * ∑ i, (Real.log ‖z - x i‖ - Real.log ‖z‖) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      field_simp; ring
    rw [e, abs_mul, abs_of_pos (by positivity)]
    calc 1 / (m : ℝ) * |∑ i, (Real.log ‖z - x i‖ - Real.log ‖z‖)|
        ≤ 1 / m * ∑ _i : Fin m, 2 * M / ‖z‖ := by
          gcongr
          exact (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun i _ => (term_end hM1 (hx i) hz).1)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp
  · have hmC : (m : ℂ) ≠ 0 := by exact_mod_cast hm.ne'
    have e : ((1 / m : ℝ) : ℂ) * deriv (prodFun c x) z / (2 * prodFun c x z) - 1 / (2 * z) =
        ((1 / m : ℝ) : ℂ) / 2 * ∑ i, (1 / (z - x i) - 1 / z) := by
      rw [Finset.sum_sub_distrib, ← deriv_prodFun hc hne, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      have := (prodFun_eq_zero_iff (c := c) (x := x) hc (z := z)).not.2 (by simpa using hne)
      field_simp
    rw [e, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Complex.norm_ofNat]
    calc 1 / (m : ℝ) / 2 * ‖∑ i, (1 / (z - x i) - 1 / z)‖
        ≤ 1 / m / 1 * ∑ _i : Fin m, 2 * M / ‖z‖ ^ 2 := by
          gcongr
          · norm_num
          · exact (norm_sum_le _ _).trans
              (Finset.sum_le_sum fun i _ => (term_end hM1 (hx i) hz).2)
      _ = _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; field_simp

/-- The product is large at infinity. -/
lemma exists_large (hm : 0 < m) (hc : c ≠ 0) (T : ℝ) :
    ∃ ρ₀ : ℝ, 1 ≤ ρ₀ ∧ ∀ z : ℂ, ρ₀ ≤ ‖z‖ → T ≤ ‖prodFun c x z‖ := by
  obtain ⟨C, r, hC, hr, h⟩ := logEnd_log (x := x) hm hc
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set a := 1 / (m : ℝ) * Real.log ‖c‖ with ha
  set l := |Real.log (max T 1)| with hl
  refine ⟨max r (Real.exp (C + |a| + l + 1)), hr.trans (le_max_left _ _), fun z hz => ?_⟩
  have h1 := (h z ((le_max_left _ _).trans hz)).1
  have hr1 : 1 ≤ ‖z‖ := hr.trans ((le_max_left _ _).trans hz)
  have h2 : C + |a| + l + 1 ≤ Real.log ‖z‖ := by
    rw [Real.le_log_iff_exp_le (by linarith)]; exact (le_max_right _ _).trans hz
  have h3 : C / ‖z‖ ≤ C := div_le_self hC hr1
  have h4 := (abs_le.1 h1).1
  have h5 := neg_abs_le a
  have hl0 : 0 ≤ l := abs_nonneg _
  have h6 : l + 1 ≤ 1 / m * Real.log ‖prodFun c x z‖ := by linarith
  have h7 : l + 1 ≤ Real.log ‖prodFun c x z‖ := by
    have h8 : 0 ≤ Real.log ‖prodFun c x z‖ := by
      by_contra hneg
      push Not at hneg
      have : 1 / (m : ℝ) * Real.log ‖prodFun c x z‖ < 0 := mul_neg_of_pos_of_neg (by positivity) hneg
      linarith
    exact h6.trans (mul_le_of_le_one_left h8 (by rw [div_le_one (by linarith)]; exact hm'))
  have hpos : 0 < ‖prodFun c x z‖ := by
    by_contra h0
    have : ‖prodFun c x z‖ = 0 := le_antisymm (not_lt.1 h0) (norm_nonneg _)
    rw [this, Real.log_zero] at h7; linarith
  have hT : 0 < max T 1 := by positivity
  refine (le_max_left T 1).trans ((Real.log_le_log_iff hT hpos).1 ?_)
  linarith [le_abs_self (Real.log (max T 1))]

lemma logEnd_pot (hm : 0 < m) (hc : c ≠ 0) (hε : 0 < ε) :
    LogEnd (pot (1 / m) ε (prodFun c x)) (dpot (1 / m) ε (prodFun c x))
      (1 / m * Real.log ‖c‖ - 1 / m * defect ε) := by
  obtain ⟨C, r, hC, hr, h⟩ := logEnd_log (x := x) hm hc
  obtain ⟨r', hr', h'⟩ := exists_large (x := x) hm hc (1 + ε)
  refine ⟨C, max r r', hC, hr.trans (le_max_left _ _), fun z hz => ?_⟩
  have h1 := h z ((le_max_left _ _).trans hz)
  have h2 := h' z ((le_max_right _ _).trans hz)
  have h3 : 1 + ε ≤ ‖prodFun c x z‖ ^ 2 := by nlinarith
  have hq : prodFun c x z ≠ 0 := norm_pos_iff.1 (by linarith)
  constructor
  · rw [pot_eq hε h3]
    refine le_trans (le_of_eq ?_) h1.1
    congr 1; ring
  · rw [dpot_eq hq, ramp_one hε h3, Complex.ofReal_one, one_mul]
    exact h1.2

lemma hasCompactSupport_dens (hm : 0 < m) (hc : c ≠ 0) (hε : 0 < ε) (k : ℝ) :
    HasCompactSupport (dens k ε (prodFun c x)) := by
  obtain ⟨r', hr', h'⟩ := exists_large (x := x) hm hc (1 + ε)
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) r') fun z hz => ?_
  have hz' : r' < ‖z‖ := by simpa using hz
  have h2 := h' z hz'.le
  exact dens_eq_zero hε (Or.inr (by nlinarith))

lemma smoothPot_pot (hm : 0 < m) (hc : c ≠ 0) (hε : 0 < ε) (k : ℝ) :
    SmoothPot (pot k ε (prodFun c x)) (dpot k ε (prodFun c x)) (dens k ε (prodFun c x)) :=
  have hq := differentiable_prodFun c x
  ⟨hasWirt_pot hε hq, hasWirt_dpot hε hq, contDiff_pot hε hq, contDiff_dpot hε hq,
    continuous_dens hq, hasCompactSupport_dens hm hc hε k⟩

/-- Green's identity for a smooth potential and the logarithm of a product whose zeros lie where
the potential vanishes. -/
theorem integral_log_dens {n : ℕ} {y : Fin n → ℂ} {c' : ℂ} (hm : 0 < m) (hn : 0 < n)
    (hc : c ≠ 0) (hc' : c' ≠ 0) (hε : 0 < ε) (hy : ∀ j, ‖prodFun c x (y j)‖ < 1) :
    ∫ z, (1 / n * Real.log ‖prodFun c' y z‖) * dens (1 / m) ε (prodFun c x) z =
      (1 / n * Real.log ‖c'‖ - (1 / m * Real.log ‖c‖ - 1 / m * defect ε)) * flux / 2 := by
  set G := pot (1 / m) ε (prodFun c x) with hG
  set dG := dpot (1 / m) ε (prodFun c x) with hdG
  set w := dens (1 / m) ε (prodFun c x) with hw
  set Q := prodFun c' y with hQ
  have hs : SmoothPot G dG w := smoothPot_pot hm hc hε _
  have hQd : Differentiable ℂ Q := differentiable_prodFun c' y
  have hQ' : Differentiable ℂ (deriv Q) := fun u =>
    ((hQd.differentiableOn (s := univ)).deriv isOpen_univ).differentiableAt univ_mem
  set U : ℂ → ℝ := fun z => 1 / n * Real.log ‖Q z‖ with hU
  set dU : ℂ → ℂ := fun z => ((1 / n : ℝ) : ℂ) * deriv Q z / (2 * Q z) with hdU
  have hnear : ∀ z, Q z = 0 → ∀ᶠ u in 𝓝 z, G u = 0 ∧ dG u = 0 ∧ w u = 0 := by
    intro z hz
    obtain ⟨j, rfl⟩ := (prodFun_eq_zero_iff hc').1 hz
    have hcont : ContinuousAt (fun u => ‖prodFun c x u‖) (y j) :=
      (differentiable_prodFun c x).continuous.norm.continuousAt
    filter_upwards [hcont.eventually_lt continuousAt_const (hy j)] with u hu
    have hu1 : ‖prodFun c x u‖ ≤ 1 := le_of_lt hu
    exact ⟨pot_eq_zero hε hu1, dpot_eq_zero hε hu1,
      dens_eq_zero hε (Or.inl (by nlinarith [norm_nonneg (prodFun c x u)]))⟩
  let X : ℂ → ℂ := fun z => U z * conj (dG z) - G z * conj (dU z)
  have hXz : ∀ z, Q z = 0 → X =ᶠ[𝓝 z] fun _ => 0 := fun z hz => by
    filter_upwards [hnear z hz] with u hu
    simp [X, hu.1, hu.2.1]
  have hUw : ∀ z, Q z ≠ 0 → HasWirt (fun u => (U u : ℂ)) (dU z) (conj (dU z)) z := by
    intro z hz
    have hzn : ‖Q z‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hz)
    have h1 := ((hQd z).hasDerivAt.hasWirt.sq_norm.real_comp
      (φ := fun t => 1 / (2 * n) * Real.log t) ((Real.hasDerivAt_log hzn).const_mul _))
    have hzc : conj (Q z) ≠ 0 := by simpa using hz
    have h2 : ((‖Q z‖ : ℝ) : ℂ) ^ 2 = Q z * conj (Q z) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring
    refine (h1.congr (Eventually.of_forall fun u => ?_)).congr_vals ?_ ?_
    · simp only [hU, Real.log_pow]; push_cast; ring
    · simp only [hdU, map_zero]; push_cast; rw [h2]; field_simp; ring
    · simp only [hdU, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal]
      push_cast; rw [h2]; field_simp; ring
  have hdUd : ∀ z, Q z ≠ 0 → ∃ a, HasDerivAt dU a z := fun z hz =>
    ⟨_, (((hQ' z).hasDerivAt.const_mul _).div ((hQd z).hasDerivAt.const_mul 2) (by simpa using hz))⟩
  have hwirt : ∀ z, ∃ A B, HasWirt X A B z ∧ A.re = U z * w z := by
    intro z
    by_cases hz : Q z = 0
    · exact ⟨0, 0, (hasWirt_const 0 z).congr (hXz z hz),
        by rw [(hnear z hz).self_of_nhds.2.2]; simp⟩
    · obtain ⟨a, ha⟩ := hs.wirt' z
      obtain ⟨b, hb⟩ := hdUd z hz
      refine ⟨_, _, ((hUw z hz).mul ha.conj).sub ((hs.wirt z).mul hb.hasWirt.conj), ?_⟩
      simp; ring
  choose A B hAB hre using hwirt
  have hre' : (fun z => (A z).re) = fun z => U z * w z := funext hre
  have hXc : ContDiff ℝ 1 X := by
    rw [contDiff_iff_contDiffAt]
    intro z
    by_cases hz : Q z = 0
    · exact contDiffAt_const.congr_of_eventuallyEq (hXz z hz)
    · have c1 : ContDiffAt ℝ 1 (fun u => (U u : ℂ)) z := by
        refine Complex.ofRealCLM.contDiff.contDiffAt.comp z (contDiffAt_const.mul ?_)
        exact (((contDiff_real hQd 1).contDiffAt).norm ℝ hz).log (norm_ne_zero_iff.2 hz)
      have c2 : ContDiffAt ℝ 1 dU z := by
        have := (contDiffAt_const (c := ((1 / n : ℝ) : ℂ))).mul (contDiff_real hQ' 1).contDiffAt
          |>.mul (((contDiffAt_const (c := (2 : ℂ))).mul (contDiff_real hQd 1).contDiffAt).inv
            (x := z) (by simpa using hz))
        exact this.congr_of_eventuallyEq (Eventually.of_forall fun u => by
          simp [hdU, div_eq_mul_inv])
      exact (c1.mul (contDiff_conj hs.smooth').contDiffAt).sub
        ((contDiff_ofReal hs.smooth).contDiffAt.mul (Complex.conjCLE.contDiff.contDiffAt.comp z c2))
  have hcU : Continuous fun z => U z * w z := by
    rw [continuous_iff_continuousAt]
    intro z
    by_cases hz : Q z = 0
    · refine (continuousAt_const (y := (0 : ℝ))).congr ?_
      filter_upwards [hnear z hz] with u hu
      rw [hu.2.2, mul_zero]
    · exact (continuousAt_const.mul (hQd.continuous.norm.continuousAt.log
        (norm_ne_zero_iff.2 hz))).mul hs.cont.continuousAt
  have h := integral_div_end hXc hAB (by rw [hre']; exact hcU)
    (by rw [hre']; exact hs.supp.mul_left)
    (fieldEnd_cross (logEnd_log hn hc') (logEnd_pot (x := x) hm hc hε))
  rw [hre'] at h
  exact h

end

end ErdosContinuumLemniscateArea
