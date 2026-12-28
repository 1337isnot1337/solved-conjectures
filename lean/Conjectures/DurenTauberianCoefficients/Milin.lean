import Conjectures.GrinshpanUnconditional
import Conjectures.DurenTauberianCoefficients.Series
import Mathlib.RingTheory.PowerSeries.Derivative

/-!
# Milin's inequalities for the class `S`

The modules on Grinshpan's coefficient theorem prove Milin's inequalities for terminal maps of
Löwner chains, and that every function of the class `S` is a coefficientwise limit of such maps.
Here the inequalities are passed to the limit and expressed by the Taylor coefficients of
`log (f(z)/z)`.
-/

namespace DurenTauberianCoefficients
open Metric Set Filter PowerSeries MeasureTheory
open scoped Topology PowerSeries
open Grinshpan Grinshpan.Flow.Milin Grinshpan.Flow.Radial Grinshpan.Flow.Radial.Loewner
open Grinshpan.Flow Grinshpan.Flow.Generating
noncomputable section

/-- The class `S`: analytic and univalent in the unit disc, `f(0) = 0`, `f'(0) = 1`. -/
structure IsS (f : ℂ → ℂ) : Prop where
  hol : DifferentiableOn ℂ f (ball 0 1)
  inj : InjOn f (ball 0 1)
  zero : f 0 = 0
  one : deriv f 0 = 1

private theorem flow_balance {f : ℝ → PowerSeries ℂ} (h : DirectFlow f) (n : ℕ) :
    0 ≤ balance (logCoeff (f 0)) n := by
  have hf := Grinshpan.Flow.Milin.uniform h.ac h.approx
  have reg {g : ℝ → PowerSeries ℂ} (hg : SeriesAC g) :
      ∀ᵐ t ∂volume, t ≤ (0 : ℝ) → Regular g t := LocallyAC.regular (fun j => (hg j).ac)
  have hn : ∀ᵐ x ∂volume, x ≠ (0 : ℝ) := by simp [ae_iff, measure_singleton]
  apply milin (R := fun x => logCoeff (f x)) (fun j => logarithm_ac hf (j + 1)) _ n
  filter_upwards [h.pde, reg (root_ac hf), reg (reciprocal_ac hf), reg (logarithm_ac hf), hn]
    with t he hc hr hl hn ht
  obtain ⟨l, hu, hp⟩ := he ht
  obtain ⟨⟨z, hz, hd⟩, _⟩ := root_equations (hc ht) (hr ht) (hl ht) (by
    filter_upwards [Iio_mem_nhds (lt_of_le_of_ne ht hn)] with x hx
    exact h.normalized hx.le) hu hp
  exact ⟨z, l, hz, hd⟩

private theorem root_limit {F : ℕ → PowerSeries ℂ} {f : PowerSeries ℂ}
    (hF : ∀ n, Tendsto (fun i => coeff n (F i)) atTop (𝓝 (coeff n f)))
    (h1 : ∀ i, coeff 1 (F i) = 1) (hf : coeff 1 f = 1) (n : ℕ) :
    Tendsto (fun i => coeff n (root (F i))) atTop (𝓝 (coeff n (root f))) := by
  have hrec (G : PowerSeries ℂ) (hG : coeff 1 G = 1) (m : ℕ) :
      coeff (m + 1) (root G) = (coeff (m + 2) G -
        ∑ k ∈ Finset.range m, coeff (k + 1) (root G) * coeff (m - k) (root G)) / 2 := by
    have h := congrArg (coeff (m + 1)) (root_sq hG)
    rw [sq, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.sum_range_succ,
      Finset.sum_range_succ', quotient, coeff_mk] at h
    simp only [Nat.add_sub_add_right, Nat.sub_self, Nat.sub_zero, root_zero, one_mul,
      mul_one] at h
    linear_combination h / 2
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [root_zero]
    | succ m =>
      rw [hrec _ hf, funext fun i => hrec _ (h1 i) m]
      refine Tendsto.div_const (Tendsto.sub (hF _) ?_) _
      refine tendsto_finsetSum _ fun k hk => ?_
      have := Finset.mem_range.1 hk
      exact (ih _ (by omega)).mul (ih _ (by omega))

private theorem log_limit {F : ℕ → PowerSeries ℂ} {f : PowerSeries ℂ}
    (hF : ∀ n, Tendsto (fun i => coeff n (F i)) atTop (𝓝 (coeff n f)))
    (h0 : ∀ i, constantCoeff (F i) = 0) (hf0 : constantCoeff f = 0)
    (h1 : ∀ i, coeff 1 (F i) = 1) (hf : coeff 1 f = 1) (n : ℕ) :
    Tendsto (fun i => logCoeff (F i) n) atTop (𝓝 (logCoeff f n)) := by
  have hrec (G : PowerSeries ℂ) (hG0 : constantCoeff G = 0) (hG : coeff 1 G = 1) (m : ℕ) :
      logCoeff G m = ((m : ℂ) + 1) * coeff (m + 1) (root G) -
        ∑ k ∈ Finset.range m, logCoeff G k * coeff (m - k) (root G) := by
    have h := logarithmic hG0 hG m
    rw [Finset.sum_range_succ, Nat.sub_self, root_zero] at h
    linear_combination -h
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rw [hrec f hf0 hf, funext fun i => hrec _ (h0 i) (h1 i) n]
    refine Tendsto.sub (tendsto_const_nhds.mul (root_limit hF h1 hf _)) ?_
    refine tendsto_finsetSum _ fun k hk => ?_
    exact (ih k (Finset.mem_range.1 hk)).mul (root_limit hF h1 hf _)

variable {f : ℂ → ℂ}

theorem IsS.taylor_zero (h : IsS f) : constantCoeff (taylor f) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply]; simp [taylor_coeff, h.zero]

theorem IsS.taylor_one (h : IsS f) : coeff 1 (taylor f) = 1 := by simp [taylor_coeff, h.one]

theorem IsS.balance_nonneg (h : IsS f) (n : ℕ) : 0 ≤ balance (logCoeff (taylor f)) n := by
  obtain ⟨G, d, ha⟩ := approximable ⟨h.hol, h.inj⟩ h.zero h.one
  have hd (i : ℕ) := (ha.direct i).flow
  have he (i : ℕ) : slitFlow (G i) 0 = reflect (G i 1) := slitFlow_zero (ha.direct i)
  have hb (i : ℕ) : 0 ≤ balance (logCoeff (reflect (G i 1))) n := by
    rw [← he i]; exact flow_balance (hd i) n
  have hn (i : ℕ) := (hd i).normalized le_rfl
  simp only [he] at hn
  have hl := log_limit ha.terminal (fun i => (hn i).1) ha.normalized.1 (fun i => (hn i).2)
    ha.normalized.2
  refine ge_of_tendsto' (x := atTop)
    (f := fun i => balance (logCoeff (reflect (G i 1))) n) ?_ hb
  unfold balance deficit
  refine tendsto_finsetSum _ fun j _ => Tendsto.div_const (Tendsto.const_mul _ ?_) _
  exact tendsto_const_nhds.sub ((hl j).norm.pow 2)

/-- De Branges' theorem `|aₙ| ≤ n` (the Bieberbach conjecture). -/
theorem IsS.norm_coef_le (h : IsS f) (n : ℕ) : ‖coef f n‖ ≤ n := by
  cases n with
  | zero => simp [coef_zero, h.zero]
  | succ n =>
    have hr := (robertson (root_zero _) (logarithmic h.taylor_zero h.taylor_one)
      h.balance_nonneg).2 n
    rw [root_sq h.taylor_one, quotient, coeff_mk, taylor_coeff, kernel_coeff] at hr
    simpa [coef] using hr

/-- `f(z)/z`, with the value `1` at the origin. -/
def quot (f : ℂ → ℂ) (z : ℂ) : ℂ := if z = 0 then 1 else f z / z

theorem IsS.ser_quot (h : IsS f) : Ser (fun n => coef f (n + 1)) (quot f) := by
  intro z hz
  by_cases h0 : z = 0
  · subst h0
    have := hasSum_single (f := fun n => coef f (n + 1) * (0 : ℂ) ^ n) 0
      (fun n hn => by simp [hn])
    simpa [quot, coef_one, h.one] using this
  · have h1 := (hasSum_nat_add_iff' 1).2 (ser_coef h.hol z hz)
    simp only [Finset.range_one, Finset.sum_singleton, pow_zero, mul_one, coef_zero, h.zero,
      sub_zero] at h1
    rw [quot, ite_eq_right h0]
    refine (h1.div_const z).congr_fun fun n => ?_
    rw [pow_succ]; field_simp

theorem IsS.quot_ne_zero (h : IsS f) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : quot f z ≠ 0 := by
  unfold quot
  split_ifs with h0
  · exact one_ne_zero
  · refine div_ne_zero (fun h1 => h0 ?_) h0
    exact h.inj hz (mem_ball_self one_pos) (h1.trans h.zero.symm)

/-- The logarithm of `f(z)/z` and Milin's inequalities for its coefficients. The weights are
those of the Cesàro sums of `(4/(j+1) - (j+1)|A_{j+1}|²)/4`. -/
theorem IsS.exists_log (h : IsS f) : ∃ L : ℂ → ℂ, DifferentiableOn ℂ L (ball 0 1) ∧ L 0 = 0 ∧
    (∀ z ∈ ball (0 : ℂ) 1, f z = z * Complex.exp (L z)) ∧
    ∀ n : ℕ, 0 ≤ ∑ j ∈ Finset.range n, ((n - j : ℕ) : ℝ) *
      (1 / ((j : ℝ) + 1) - ((j : ℝ) + 1) * ‖coef L (j + 1)‖ ^ 2 / 4) := by
  have hq := h.ser_quot
  obtain ⟨L, hL, hL0, he⟩ := DurenTauberianCoefficients.exists_log hq.differentiableOn
    (fun z hz => h.quot_ne_zero hz) (by simp [quot])
  refine ⟨L, hL, hL0, fun z hz => ?_, fun n => ?_⟩
  · rw [← he z hz, quot]
    split_ifs with h0
    · simp [h0, h.zero]
    · field_simp
  -- the coefficients of `L'` are twice the logarithmic coefficients of the square root
  have hder : EqOn (deriv (quot f)) (fun z => deriv L z * quot f z) (ball 0 1) := by
    intro z hz
    have hev : quot f =ᶠ[𝓝 z] fun w => Complex.exp (L w) := by
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw using he w hw
    rw [hev.deriv_eq]
    beta_reduce
    rw [he z hz]
    have := ((hL.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt).cexp
    rw [this.deriv]; ring
  have hc (m : ℕ) : ((m : ℂ) + 1) * coef f (m + 2) =
      ∑ k ∈ Finset.range (m + 1), coef (deriv L) k * coef f (m - k + 1) := by
    have h1 := congrFun (coef_congr (deriv_differentiableOn hq.differentiableOn) hder) m
    rw [coef_deriv, coef_mul (deriv_differentiableOn hL) hq.differentiableOn,
      ← hq.eq_coef] at h1
    exact h1
  set r := logCoeff (taylor f) with hr
  have hlog : PowerSeries.derivative (root (taylor f)) = PowerSeries.mk r * root (taylor f) := by
    ext m
    rw [coeff_derivative, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have := logarithmic h.taylor_zero h.taylor_one m
    simp only [coeff_mk]
    rw [← this]; ring
  have hc' (m : ℕ) : ((m : ℂ) + 1) * coef f (m + 2) =
      ∑ k ∈ Finset.range (m + 1), (2 * r k) * coef f (m - k + 1) := by
    have h1 : PowerSeries.derivative (quotient (taylor f)) = PowerSeries.mk (fun k => 2 * r k) *
        quotient (taylor f) := by
      rw [← root_sq h.taylor_one, sq, Derivation.leibniz, hlog]
      have : PowerSeries.mk (fun k => 2 * r k) = 2 * PowerSeries.mk r := by
        ext k; rw [two_mul, map_add, coeff_mk, coeff_mk, two_mul]
      rw [this]; simp only [smul_eq_mul]; ring
    have h2 := congrArg (coeff m) h1
    rw [coeff_derivative, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at h2
    simp only [quotient, coeff_mk, taylor_coeff] at h2
    simp only [coef]
    rw [← h2]; ring
  have hkey (m : ℕ) : coef (deriv L) m = 2 * r m := by
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      have h1 := (hc m).symm.trans (hc' m)
      rw [Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_congr rfl fun k hk => by rw [ih k (Finset.mem_range.1 hk)]] at h1
      simpa [coef_one, h.one] using add_left_cancel h1
  refine (h.balance_nonneg n).trans_eq ?_
  unfold balance deficit
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 := hkey j
  rw [coef_deriv] at h1
  have h2 : ‖r j‖ = ((j : ℝ) + 1) * ‖coef L (j + 1)‖ / 2 := by
    have h3 := congrArg norm h1
    rw [norm_mul, norm_mul, show ‖(j : ℂ) + 1‖ = (j : ℝ) + 1 by
      simpa using Complex.norm_natCast (j + 1)] at h3
    simp at h3
    linarith
  have h4 : ((j : ℝ) + 1) ≠ 0 := by positivity
  rw [← hr, h2]
  field_simp
  ring

end
end DurenTauberianCoefficients
