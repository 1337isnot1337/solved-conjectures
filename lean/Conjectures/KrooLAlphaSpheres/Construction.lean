import Conjectures.KrooLAlphaSpheres.Basic
import Conjectures.KrooLAlphaSpheres.Peaks

/-!
# Limits that are positive away from the coordinate hyperplanes

Let `lpSphere d α` be the set `∑ i, |x i| ^ α = 1` in `ℝ ^ d`. For every `α > 0` and `d ≥ 1` this
file constructs homogeneous polynomials of degree `2 n` that converge uniformly on `lpSphere d α`
to a function that is positive at all points without zero coordinate (`exists_positive_limit`).

The construction is by induction on `d`. If `h m` are the polynomials for `d` variables, then the
polynomials for `d + 1` variables are the sums of `h m` times `x₀ ^ (2 (n - m))` over `m ≤ n`, with
the coefficients that turn them into the sums of peaks of `Peaks.lean`.
-/

open Filter Topology Set MvPolynomial

namespace KrooLAlphaSpheres

variable {d : ℕ}

/-- The set `∑ i, |x i| ^ α = 1` in `ℝ ^ d`. -/
def lpSphere (d : ℕ) (α : ℝ) : Set (Fin d → ℝ) := {x | ∑ i, |x i| ^ α = 1}

lemma isCompact_lpSphere (d : ℕ) {α : ℝ} (hα : 0 < α) : IsCompact (lpSphere d α) := by
  have h0 := isCompact_univ_pi fun _ : Fin d ↦ isCompact_Icc (a := (-1 : ℝ)) (b := 1)
  refine h0.of_isClosed_subset ?_ fun x hx i _ ↦ ?_
  · have : Continuous fun x : Fin d → ℝ ↦ ∑ i, |x i| ^ α :=
      continuous_finsetSum _ fun i _ ↦
        (Real.continuous_rpow_const hα.le).comp (continuous_apply i).abs
    exact isClosed_eq this continuous_const
  · have h1 : |x i| ^ α ≤ 1 := by
      rw [← show ∑ i, |x i| ^ α = 1 from hx]
      exact Finset.single_le_sum (f := fun i ↦ |x i| ^ α)
        (fun j _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ i)
    exact abs_le.1 (not_lt.1 fun h2 ↦ absurd (Real.one_lt_rpow h2 hα) (not_lt.2 h1))

lemma eval_smul_of_isHomogeneous {n : ℕ} {h : MvPolynomial (Fin d) ℝ} (hh : h.IsHomogeneous n)
    (r : ℝ) (x : Fin d → ℝ) : eval (r • x) h = r ^ n * eval x h := by
  rw [eval_eq', eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hd : ∑ i, m i = n := by
    rw [← Finsupp.degree_eq_sum, Finsupp.degree_eq_weight_one]
    exact hh (mem_support_iff.1 hm)
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
  rw [Finset.prod_pow_eq_pow_sum, hd]
  ring

lemma sum_abs_smul_rpow {α : ℝ} {r : ℝ} (hr : 0 ≤ r) (x : Fin d → ℝ) :
    ∑ i, |(r • x) i| ^ α = r ^ α * ∑ i, |x i| ^ α := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hr, Real.mul_rpow hr (abs_nonneg _)]

/-- The gauge of `lpSphere d α`. -/
noncomputable def lpGauge (α : ℝ) (x : Fin d → ℝ) : ℝ := (∑ i, |x i| ^ α) ^ (1 / α)

lemma lpGauge_rpow {α : ℝ} (hα : 0 < α) (x : Fin d → ℝ) :
    lpGauge α x ^ α = ∑ i, |x i| ^ α := by
  rw [lpGauge, ← Real.rpow_mul (Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
    one_div_mul_cancel hα.ne', Real.rpow_one]

lemma inv_lpGauge_smul_mem {α : ℝ} (hα : 0 < α) {x : Fin d → ℝ} (hx : 0 < ∑ i, |x i| ^ α) :
    (lpGauge α x)⁻¹ • x ∈ lpSphere d α := by
  have h1 : 0 < lpGauge α x := Real.rpow_pos_of_pos hx _
  change ∑ i, |((lpGauge α x)⁻¹ • x) i| ^ α = 1
  rw [sum_abs_smul_rpow (inv_nonneg.2 h1.le), Real.inv_rpow h1.le, lpGauge_rpow hα,
    inv_mul_cancel₀ hx.ne']

lemma eval_eq_gauge_pow_mul {α : ℝ} {n : ℕ} {h : MvPolynomial (Fin d) ℝ}
    (hh : h.IsHomogeneous n) {x : Fin d → ℝ} (hx : 0 < ∑ i, |x i| ^ α) :
    eval x h = lpGauge α x ^ n * eval ((lpGauge α x)⁻¹ • x) h := by
  have h1 : 0 < lpGauge α x := Real.rpow_pos_of_pos hx _
  rw [← eval_smul_of_isHomogeneous hh, smul_smul, mul_inv_cancel₀ h1.ne', one_smul]

/-! ## The induction step -/

/-- The coefficient with index `m` of the polynomial of degree `2 n`. -/
noncomputable def stepCoeff (c : ℝ) (n m : ℕ) : ℝ :=
  (√n)⁻¹ * (bump (m / n) *
    (((m / n : ℝ) ^ (m / n : ℝ) * (1 - m / n : ℝ) ^ (1 - m / n : ℝ))⁻¹) ^ (c * n))

/-- The polynomial of degree `2 n` in `d + 1` variables. -/
noncomputable def stepPoly (α : ℝ) (h : ℕ → MvPolynomial (Fin d) ℝ) (n : ℕ) :
    MvPolynomial (Fin (d + 1)) ℝ :=
  ∑ m ∈ Finset.range (n + 1),
    C (stepCoeff (2 / α) n m) * (rename Fin.succ (h m) * X 0 ^ (2 * (n - m)))

lemma stepPoly_isHomogeneous (α : ℝ) {h : ℕ → MvPolynomial (Fin d) ℝ}
    (hh : ∀ n, (h n).IsHomogeneous (2 * n)) (n : ℕ) :
    (stepPoly α h n).IsHomogeneous (2 * n) := by
  refine IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
  have hm' := Finset.mem_range.1 hm
  have h1 := (isHomogeneous_C (Fin (d + 1)) (stepCoeff (2 / α) n m)).mul
    (((hh m).rename_isHomogeneous (f := Fin.succ)).mul
      ((isHomogeneous_X ℝ (0 : Fin (d + 1))).pow (2 * (n - m))))
  rwa [show 0 + (2 * m + 1 * (2 * (n - m))) = 2 * n by omega] at h1

lemma eval_stepPoly (α : ℝ) (h : ℕ → MvPolynomial (Fin d) ℝ) (n : ℕ) (x : Fin (d + 1) → ℝ) :
    eval x (stepPoly α h n) = ∑ m ∈ Finset.range (n + 1),
      stepCoeff (2 / α) n m * (eval (Fin.tail x) (h m) * x 0 ^ (2 * (n - m))) := by
  simp only [stepPoly, map_sum, map_mul, eval_C, eval_rename, map_pow, eval_X]
  rfl

lemma stepCoeff_mul {α : ℝ} (hα : 0 < α) {n m : ℕ} (hn : 0 < n) (hm : m ≤ n) {ρ r t : ℝ}
    (hρ : ρ ∈ Icc (0 : ℝ) 1) (hr : 0 ≤ r) (hrρ : r ^ α = ρ) (ht : |t| ^ α = 1 - ρ) :
    stepCoeff (2 / α) n m * (r ^ (2 * m) * t ^ (2 * (n - m))) =
      (√n)⁻¹ * (bump (m / n) * peak (m / n) ρ ^ (2 / α * n)) := by
  have h0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hθ0 : (0 : ℝ) ≤ m / n := by positivity
  have hθ1 : (0 : ℝ) ≤ 1 - m / n := by
    rw [sub_nonneg, div_le_one h0]; exact_mod_cast hm
  have hρ1 : 0 ≤ 1 - ρ := sub_nonneg.2 hρ.2
  have hp : peak (m / n) ρ = ((m / n : ℝ) ^ (m / n : ℝ) * (1 - m / n : ℝ) ^ (1 - m / n : ℝ))⁻¹ *
      (ρ ^ (m / n : ℝ) * (1 - ρ) ^ (1 - m / n : ℝ)) := by
    rw [peak, Real.div_rpow hρ.1 hθ0, Real.div_rpow hρ1 hθ1, mul_inv]
    ring
  have e1 : (ρ ^ (m / n : ℝ)) ^ (2 / α * n) = r ^ (2 * m) := by
    rw [← Real.rpow_mul hρ.1, ← hrρ, ← Real.rpow_mul hr, ← Real.rpow_natCast]
    congr 1
    push_cast
    field_simp
  have e2 : ((1 - ρ) ^ (1 - m / n : ℝ)) ^ (2 / α * n) = t ^ (2 * (n - m)) := by
    rw [← Real.rpow_mul hρ1, ← ht, ← Real.rpow_mul (abs_nonneg _), pow_mul, ← sq_abs, ← pow_mul,
      ← Real.rpow_natCast]
    congr 1
    push_cast [Nat.cast_sub hm]
    field_simp
  rw [hp, Real.mul_rpow (by positivity) (by have := hρ.1; positivity),
    Real.mul_rpow (Real.rpow_nonneg hρ.1 _) (Real.rpow_nonneg hρ1 _), e1, e2, stepCoeff]
  ring

/-- The data of a point of `lpSphere (d + 1) α`. -/
lemma tail_data {α : ℝ} {x : Fin (d + 1) → ℝ} (hx : x ∈ lpSphere (d + 1) α) :
    (∑ i, |Fin.tail x i| ^ α) ∈ Icc (0 : ℝ) 1 ∧ |x 0| ^ α = 1 - ∑ i, |Fin.tail x i| ^ α := by
  have h1 : |x 0| ^ α + ∑ i, |Fin.tail x i| ^ α = 1 := by
    have : ∑ i, |x i| ^ α = 1 := hx
    rwa [Fin.sum_univ_succ] at this
  have h2 : 0 ≤ |x 0| ^ α := Real.rpow_nonneg (abs_nonneg _) _
  have h3 : 0 ≤ ∑ i, |Fin.tail x i| ^ α :=
    Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  exact ⟨⟨h3, by linarith⟩, by linarith⟩

lemma eval_stepPoly_of_pos {α : ℝ} (hα : 0 < α) {h : ℕ → MvPolynomial (Fin d) ℝ}
    (hh : ∀ n, (h n).IsHomogeneous (2 * n)) {n : ℕ} (hn : 0 < n) {x : Fin (d + 1) → ℝ}
    (hx : x ∈ lpSphere (d + 1) α) (hρ : 0 < ∑ i, |Fin.tail x i| ^ α) :
    eval x (stepPoly α h n) = (√n)⁻¹ * ∑ m ∈ Finset.range (n + 1),
      bump (m / n) * peak (m / n) (∑ i, |Fin.tail x i| ^ α) ^ (2 / α * n) *
        eval ((lpGauge α (Fin.tail x))⁻¹ • Fin.tail x) (h m) := by
  obtain ⟨h1, h2⟩ := tail_data hx
  rw [eval_stepPoly, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm' : m ≤ n := by have := Finset.mem_range.1 hm; omega
  rw [eval_eq_gauge_pow_mul (hh m) hρ, ← mul_assoc (√n)⁻¹,
    ← stepCoeff_mul (r := lpGauge α (Fin.tail x)) hα hn hm' h1
      (Real.rpow_nonneg h1.1 _) (lpGauge_rpow hα _) h2]
  ring

lemma eval_stepPoly_of_zero {α : ℝ} (hα : 0 < α) {h : ℕ → MvPolynomial (Fin d) ℝ}
    (hh : ∀ n, (h n).IsHomogeneous (2 * n)) (n : ℕ) {x : Fin (d + 1) → ℝ}
    (hρ : ∑ i, |Fin.tail x i| ^ α = 0) : eval x (stepPoly α h n) = 0 := by
  have h1 : Fin.tail x = 0 := by
    funext i
    have := (Finset.sum_eq_zero_iff_of_nonneg
      fun i _ ↦ Real.rpow_nonneg (abs_nonneg (Fin.tail x i)) α).1 hρ i (Finset.mem_univ i)
    exact abs_eq_zero.1 ((Real.rpow_eq_zero (abs_nonneg _) hα.ne').1 this)
  rw [eval_stepPoly]
  refine Finset.sum_eq_zero fun m _ ↦ ?_
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [stepCoeff, bump]
  · have h2 := eval_smul_of_isHomogeneous (hh m) 0 (0 : Fin d → ℝ)
    rw [smul_zero, zero_pow (by omega), zero_mul] at h2
    rw [h1, h2, zero_mul, mul_zero]

/-- Uniform convergence is kept under averages with the weights `bump (m / n)`. -/
lemma weighted_error {Y : Type*} {T : Set Y} {a : ℕ → Y → ℝ} {φ : Y → ℝ} {B : ℝ}
    (ha : TendstoUniformlyOn a φ atTop T) (hB : ∀ n, ∀ y ∈ T, |a n y| ≤ B)
    (hφ : ∀ y ∈ T, |φ y| ≤ B) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ y ∈ T, ∀ m : ℕ, bump (m / n) * |a m y - φ y| ≤ ε := by
  obtain ⟨M, hM⟩ := eventually_atTop.1 (Metric.tendstoUniformlyOn_iff.1 ha ε hε)
  have h1 : Tendsto (fun n : ℕ ↦ (M : ℝ) / n * (2 * B)) atTop (𝓝 0) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (M : ℝ)).mul_const (2 * B)
  filter_upwards [h1.eventually_le_const hε] with n hn y hy m
  rcases le_total M m with hm | hm
  · have h2 := hM m hm y hy
    rw [dist_comm, Real.dist_eq] at h2
    exact (mul_le_of_le_one_left (abs_nonneg _) (bump_le_one _)).trans h2.le
  · have h2 : bump (m / n) ≤ M / n := (bump_le_self (by positivity)).trans (by gcongr)
    have h3 : |a m y - φ y| ≤ 2 * B := by
      have := abs_sub (a m y) (φ y)
      linarith [hB m y hy, hφ y hy]
    exact (mul_le_mul h2 h3 (abs_nonneg _) (by positivity)).trans hn

/-- For every `α > 0` and `d ≥ 1` there are homogeneous polynomials of degree `2 n` that converge
uniformly on `lpSphere d α` to a function that is positive at all points without zero
coordinate. -/
theorem exists_positive_limit {α : ℝ} (hα : 0 < α) (hd : 1 ≤ d) :
    ∃ (h : ℕ → MvPolynomial (Fin d) ℝ) (φ : (Fin d → ℝ) → ℝ),
      (∀ n, (h n).IsHomogeneous (2 * n)) ∧
      (∃ B, ∀ n, ∀ x ∈ lpSphere d α, |eval x (h n)| ≤ B) ∧
      TendstoUniformlyOn (fun n x ↦ eval x (h n)) φ atTop (lpSphere d α) ∧
      ∀ x ∈ lpSphere d α, (∀ i, x i ≠ 0) → 0 < φ x := by
  induction d, hd using Nat.le_induction with
  | base =>
    have h1 : ∀ n : ℕ, ∀ x ∈ lpSphere 1 α, eval x (X 0 ^ (2 * n) : MvPolynomial (Fin 1) ℝ) = 1 := by
      intro n x hx
      have h2 : |x 0| ^ α = 1 := by
        have : ∑ i, |x i| ^ α = 1 := hx
        simpa using this
      have h3 : |x 0| = 1 :=
        (Real.rpow_left_inj (abs_nonneg _) zero_le_one hα.ne').1 (by rw [h2, Real.one_rpow])
      rw [map_pow, eval_X, pow_mul, ← sq_abs, h3, one_pow, one_pow]
    refine ⟨fun n ↦ X 0 ^ (2 * n), fun _ ↦ 1, fun n ↦ ?_, ⟨1, fun n x hx ↦ ?_⟩, ?_,
      fun _ _ _ ↦ one_pos⟩
    · simpa using (isHomogeneous_X ℝ (0 : Fin 1)).pow (2 * n)
    · rw [h1 n x hx, abs_one]
    · refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ Eventually.of_forall fun n x hx ↦ ?_
      rwa [h1 n x hx, dist_self]
  | succ d _ ih =>
    obtain ⟨h, φ, hh, ⟨B₀, hB₀⟩, hlim, hpos⟩ := ih
    have hc : 0 < 2 / α := by positivity
    obtain ⟨K, hK0, hK⟩ := peakSum_le hc
    -- a positive bound for the polynomials and their limit
    set B := |B₀| + 1 with hBdef
    have hBpos : 0 < B := by positivity
    have hB : ∀ n, ∀ x ∈ lpSphere d α, |eval x (h n)| ≤ B := fun n x hx ↦
      (hB₀ n x hx).trans ((le_abs_self _).trans (by linarith))
    have hφB : ∀ x ∈ lpSphere d α, |φ x| ≤ B := fun x hx ↦
      le_of_tendsto (hlim.tendsto_at hx).abs (Eventually.of_forall fun n ↦ hB n x hx)
    set y : (Fin (d + 1) → ℝ) → Fin d → ℝ := fun x ↦ (lpGauge α (Fin.tail x))⁻¹ • Fin.tail x with hy
    set ρ : (Fin (d + 1) → ℝ) → ℝ := fun x ↦ ∑ i, |Fin.tail x i| ^ α with hρdef
    have hweight : ∀ (n m : ℕ), m ∈ Finset.range (n + 1) → 0 < n → ∀ x ∈ lpSphere (d + 1) α,
        0 ≤ peak (m / n) (ρ x) ^ (2 / α * n) := fun n m hm hn x hx ↦ by
      have h0 : (0 : ℝ) < n := by exact_mod_cast hn
      have : m ≤ n := by have := Finset.mem_range.1 hm; omega
      exact Real.rpow_nonneg (peak_nonneg
        ⟨by positivity, (div_le_one h0).2 (by exact_mod_cast this)⟩ (tail_data hx).1) _
    refine ⟨stepPoly α h, fun x ↦ φ (y x) * peakLimit (2 / α) (ρ x), stepPoly_isHomogeneous α hh,
      ⟨B * K, fun n x hx ↦ ?_⟩, ?_, fun x hx hne ↦ ?_⟩
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp only [eval_stepPoly, stepCoeff]
        simp only [CharP.cast_eq_zero, Real.sqrt_zero, inv_zero, zero_mul, Finset.sum_const_zero,
          abs_zero]
        positivity
      rcases (tail_data hx).1.1.eq_or_lt with h0 | h0
      · rw [eval_stepPoly_of_zero hα hh n h0.symm, abs_zero]; positivity
      rw [eval_stepPoly_of_pos hα hh hn hx h0, abs_mul, abs_of_nonneg (by positivity)]
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (hK n hn _ (tail_data hx).1) hBpos.le)
      rw [peakSum, mul_left_comm]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
      have hw := hweight n m hm hn x hx
      rw [abs_mul, abs_of_nonneg (mul_nonneg (bump_nonneg _) hw), mul_comm]
      exact mul_le_mul (hB m _ (inv_lpGauge_smul_mem hα h0))
        (mul_le_mul_of_nonneg_right (bump_le_one _) hw) (mul_nonneg (bump_nonneg _) hw) hBpos.le
    · refine Metric.tendstoUniformlyOn_iff.2 fun ε hε ↦ ?_
      have hη : 0 < ε / (2 * K) := by positivity
      have hη' : 0 < ε / (2 * B) := by positivity
      filter_upwards [weighted_error hlim hB hφB hη,
        Metric.tendstoUniformlyOn_iff.1 (tendstoUniformlyOn_peakSum hc) _ hη',
        eventually_gt_atTop 0] with n h1 h2 hn x hx
      rcases (tail_data hx).1.1.eq_or_lt with h0 | h0
      · have : ρ x = 0 := h0.symm
        rw [eval_stepPoly_of_zero hα hh n h0.symm, this]
        simpa [peakLimit, bump] using hε
      have hyx : y x ∈ lpSphere d α := inv_lpGauge_smul_mem hα h0
      have h3 := h2 (ρ x) (tail_data hx).1
      rw [Real.dist_eq] at h3
      rw [dist_comm, Real.dist_eq, eval_stepPoly_of_pos hα hh hn hx h0]
      have h4 : (√n)⁻¹ * ∑ m ∈ Finset.range (n + 1),
            bump (m / n) * peak (m / n) (ρ x) ^ (2 / α * n) * eval (y x) (h m) -
            φ (y x) * peakLimit (2 / α) (ρ x) =
          (√n)⁻¹ * ∑ m ∈ Finset.range (n + 1),
            peak (m / n) (ρ x) ^ (2 / α * n) * (bump (m / n) * (eval (y x) (h m) - φ (y x))) -
            φ (y x) * (peakLimit (2 / α) (ρ x) - peakSum bump (2 / α) n (ρ x)) := by
        rw [peakSum, mul_sub, sub_sub_eq_add_sub, ← mul_assoc (φ (y x)), mul_comm (φ (y x)) (√n)⁻¹,
          mul_assoc, ← mul_add, Finset.mul_sum _ _ (φ (y x)), ← Finset.sum_add_distrib]
        congr 2
        exact Finset.sum_congr rfl fun m _ ↦ by ring
      have h5 : |(√n)⁻¹ * ∑ m ∈ Finset.range (n + 1),
            peak (m / n) (ρ x) ^ (2 / α * n) * (bump (m / n) * (eval (y x) (h m) - φ (y x)))| ≤
          ε / 2 := by
        have h6 : ε / 2 = ε / (2 * K) * K := by field_simp
        rw [h6, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (√n)⁻¹)]
        refine le_trans ?_ (mul_le_mul_of_nonneg_left (hK n hn _ (tail_data hx).1) hη.le)
        rw [peakSum, mul_left_comm (ε / (2 * K))]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [Finset.mul_sum]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
        have hw := hweight n m hm hn x hx
        rw [abs_mul, abs_of_nonneg hw, abs_mul, abs_of_nonneg (bump_nonneg _), one_mul, mul_comm]
        exact mul_le_mul_of_nonneg_right (h1 _ hyx m) hw
      have h7 : |φ (y x) * (peakLimit (2 / α) (ρ x) - peakSum bump (2 / α) n (ρ x))| < ε / 2 := by
        have h6 : ε / 2 = B * (ε / (2 * B)) := by field_simp
        rw [h6, abs_mul]
        exact mul_lt_mul' (hφB _ hyx) h3 (abs_nonneg _) hBpos
      change |(√n)⁻¹ * ∑ m ∈ Finset.range (n + 1),
            bump (m / n) * peak (m / n) (ρ x) ^ (2 / α * n) * eval (y x) (h m) -
            φ (y x) * peakLimit (2 / α) (ρ x)| < ε
      rw [h4]
      exact (abs_sub _ _).trans_lt (by linarith)
    · have hd0 : 0 < d := by omega
      have h0 : 0 < ρ x := Finset.sum_pos
        (fun i _ ↦ Real.rpow_pos_of_pos (abs_pos.2 (hne i.succ)) _) ⟨⟨0, hd0⟩, Finset.mem_univ _⟩
      have h1 : 0 < |x 0| ^ α := Real.rpow_pos_of_pos (abs_pos.2 (hne 0)) _
      have h2 : ρ x < 1 := by
        have : |x 0| ^ α = 1 - ρ x := (tail_data hx).2
        linarith
      refine mul_pos (hpos _ (inv_lpGauge_smul_mem hα h0) fun i ↦ ?_) (peakLimit_pos hc ⟨h0, h2⟩)
      exact mul_ne_zero (inv_ne_zero (Real.rpow_pos_of_pos h0 _).ne') (hne i.succ)

end KrooLAlphaSpheres
