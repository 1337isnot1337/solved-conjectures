import Conjectures.KrooNonsymmetricBodies.RationalSeries
import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Smoothness

Section 4 of the written proof: Theorem 3. If the constant `1` is a limit of sums `h n + g n` on the
boundary of a convex body `K`, and `v` is a boundary point with `-v ∉ K`, then the gauge of `K` is
smooth near `v`. As a consequence, a body with a corner at such a point does not have the
homogeneous approximation property.
-/

open Filter Topology Set
open scoped ContDiff

namespace KrooNonsymmetricBodies

variable {d : ℕ} {K : Set (Fin d → ℝ)}

/-- `S` is a `C^∞` hypersurface near its point `v`: in an open neighbourhood `U` of `v` it is the
zero set of a `C^∞` function whose derivative does not vanish on `U`. -/
def IsSmoothHypersurfaceNear (S : Set (Fin d → ℝ)) (v : Fin d → ℝ) : Prop :=
  v ∈ S ∧ ∃ U : Set (Fin d → ℝ), IsOpen U ∧ v ∈ U ∧ ∃ φ : (Fin d → ℝ) → ℝ,
    ContDiffOn ℝ ∞ φ U ∧ (∀ x ∈ U, fderiv ℝ φ x ≠ 0) ∧ ∀ x ∈ U, x ∈ S ↔ φ x = 0

/-- The estimates (5) and the bound for `p h + g`, for one pair of polynomials. Here `ρ` bounds
the quotient `p (x) / p (-x)`. -/
private lemma pair_bounds (hc : Convex ℝ K) (hK : IsCompact K)
    (h0 : (0 : Fin d → ℝ) ∈ interior K) {n : ℕ} {h g : MvPolynomial (Fin d) ℝ}
    (hh : h.IsHomogeneous n) (hg : g.IsHomogeneous (n + 1))
    (hF : ∀ z ∈ frontier K, |1 - (MvPolynomial.eval z h + MvPolynomial.eval z g)| < 1 / 2)
    {ρ : ℝ} (hρ : ρ ^ (n + 1) ≤ 1 / 6) {x : Fin d → ℝ} (hx : 0 < gauge K (-x))
    (hxρ : gauge K x ≤ ρ * gauge K (-x)) (hx1 : gauge K x ≤ gauge K (-x)) :
    gauge K (-x) ^ n ≤ 8 * |MvPolynomial.eval x h| ∧
      |MvPolynomial.eval x h| ≤ 3 * gauge K (-x) ^ n ∧
      |MvPolynomial.eval x g + gauge K x * MvPolynomial.eval x h| ≤
        3 / 2 * (ρ * gauge K (-x)) ^ (n + 1) := by
  have hx0 : x ≠ 0 := by rintro rfl; simp at hx
  set P := gauge K (-x) with hP
  set p := gauge K x with hp
  have hp0 : 0 ≤ p := gauge_nonneg _
  have hb : ∀ z ∈ frontier K, 1 / 2 ≤ |MvPolynomial.eval z h + MvPolynomial.eval z g| ∧
      |MvPolynomial.eval z h + MvPolynomial.eval z g| ≤ 3 / 2 := by
    intro z hz
    obtain ⟨h1, h2⟩ := abs_lt.1 (hF z hz)
    rw [abs_of_pos (by linarith)]
    constructor <;> linarith
  obtain ⟨-, a2⟩ := hb _ (inv_gauge_smul_mem_frontier hc hK h0 hx0)
  obtain ⟨b1, b2⟩ := hb _ (inv_gauge_smul_mem_frontier hc hK h0 (neg_ne_zero.2 hx0))
  have e1 := gauge_identity hK h0 hx0 hh hg
  have e3 := gauge_identity_sub hK h0 hx0 hh hg
  rw [← hp, ← hP] at e3
  rw [← hp] at e1 a2
  rw [← hP] at b1 b2
  set F₁ := MvPolynomial.eval (p⁻¹ • x) h + MvPolynomial.eval (p⁻¹ • x) g
  set F₂ := MvPolynomial.eval (P⁻¹ • -x) h + MvPolynomial.eval (P⁻¹ • -x) g
  set H := MvPolynomial.eval x h
  have hpow : p ^ (n + 1) ≤ (ρ * P) ^ (n + 1) := pow_le_pow_left₀ hp0 hxρ _
  have t1 : |p ^ (n + 1) * F₁| ≤ 3 / 2 * p ^ (n + 1) := by
    rw [abs_mul, abs_of_nonneg (pow_nonneg hp0 _), mul_comm]; gcongr
  have t2 : |(-1) ^ n * P ^ (n + 1) * F₂| = P ^ (n + 1) * |F₂| := by
    rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos (pow_pos hx _)]
  have hPp := pow_pos hx (n + 1)
  have t3 : |(p + P) * H| = (p + P) * |H| := by rw [abs_mul, abs_of_nonneg (by positivity)]
  have hpow' : p ^ (n + 1) ≤ 1 / 6 * P ^ (n + 1) := by
    refine hpow.trans ?_
    rw [mul_pow]; gcongr
  refine ⟨?_, ?_, ?_⟩
  · have h1 : P ^ (n + 1) * |F₂| ≤ (p + P) * |H| + 3 / 2 * p ^ (n + 1) := by
      have h2 : (-1) ^ n * P ^ (n + 1) * F₂ = (p + P) * H - p ^ (n + 1) * F₁ := by
        linear_combination -e3
      rw [← t2, h2, ← t3]
      exact (abs_sub _ _).trans (by linarith)
    have h3 : P ^ (n + 1) * (1 / 2) ≤ P ^ (n + 1) * |F₂| := by gcongr
    have h4 : (p + P) * |H| ≤ 2 * P * |H| := by gcongr; linarith
    have h5 : P * P ^ n ≤ P * (8 * |H|) := by
      rw [← pow_succ']; linarith
    exact le_of_mul_le_mul_left h5 hx
  · have h1 : P * |H| ≤ (p + P) * |H| := by gcongr; linarith
    have h2 : (p + P) * |H| ≤ 3 / 2 * p ^ (n + 1) + P ^ (n + 1) * |F₂| := by
      rw [← t3, e3, ← t2]
      exact (abs_add_le _ _).trans (by linarith)
    have h3 : P ^ (n + 1) * |F₂| ≤ P ^ (n + 1) * (3 / 2) := by gcongr
    have h5 : P * |H| ≤ P * (3 * P ^ n) := by
      rw [show P * (3 * P ^ n) = 3 * P ^ (n + 1) by ring]; linarith
    exact le_of_mul_le_mul_left h5 hx
  · rw [e1]
    exact t1.trans (by gcongr)

/-- The main step of Theorem 3: if the constant `1` is a limit of sums `h n + g n` on the boundary
of `K` and `-v ∉ K` for a boundary point `v`, then the gauge of `K` is `C^∞` near `v`. -/
theorem exists_contDiffOn_gauge (hc : Convex ℝ K) (hK : IsCompact K)
    (h0 : (0 : Fin d → ℝ) ∈ interior K) (h1 : IsPairLimit (frontier K) (fun n ↦ n) fun _ ↦ 1)
    {v : Fin d → ℝ} (hv : v ∈ frontier K) (hv' : -v ∉ K) :
    ∃ r : ℝ, 0 < r ∧ ContDiffOn ℝ ∞ (gauge K) (Metric.ball v r) := by
  obtain ⟨h, g, hh, hg, hu⟩ := h1
  have hp : Continuous (gauge K) := continuous_gauge hc (mem_interior_iff_mem_nhds.1 h0)
  have hv1 : gauge K v = 1 := (mem_frontier_iff_gauge hc h0).1 hv
  have ha : 1 < gauge K (-v) := (one_lt_gauge_iff hc hK h0).2 hv'
  set a : ℝ := gauge K (-v) with hadef
  set a₁ : ℝ := (2 + a) / 3 with ha₁
  set a₂ : ℝ := (1 + 2 * a) / 3 with ha₂
  have h01 : 1 < a₁ := by rw [ha₁]; linarith
  have h12 : a₁ < a₂ := by rw [ha₁, ha₂]; linarith
  have h02 : 0 < a₂ := by linarith
  set ρ : ℝ := a₁ / a₂ with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ < 1 := (div_lt_one h02).2 h12
  set M : ℝ := a + 1 with hM
  have hM1 : 1 ≤ M := by rw [hM]; linarith
  -- the ball around `v`
  have e1 : ∀ᶠ x in 𝓝 v, gauge K x < a₁ :=
    hp.continuousAt.eventually_lt_const (by rw [hv1]; exact h01)
  have hpn : Continuous fun x ↦ gauge K (-x) := hp.comp continuous_neg
  have e2 : ∀ᶠ x in 𝓝 v, a₂ < gauge K (-x) :=
    hpn.continuousAt.eventually_const_lt (by change a₂ < a; rw [ha₂]; linarith)
  have e3 : ∀ᶠ x in 𝓝 v, gauge K (-x) < M :=
    hpn.continuousAt.eventually_lt_const (by change a < M; rw [hM]; linarith)
  obtain ⟨r, hr0, hball⟩ := Metric.eventually_nhds_iff_ball.1 (e1.and (e2.and e3))
  have hquot : ∀ x ∈ Metric.ball v r, gauge K x ≤ ρ * gauge K (-x) := by
    intro x hx
    obtain ⟨b1, b2, -⟩ := hball x hx
    have : a₁ = ρ * a₂ := by rw [hρ]; field_simp
    calc gauge K x ≤ ρ * a₂ := by rw [← this]; exact b1.le
      _ ≤ _ := by gcongr
  -- the first index
  have hev : ∀ᶠ n : ℕ in atTop, ρ ^ (n + 1) ≤ 1 / 6 ∧
      ∀ z ∈ frontier K, |1 - (MvPolynomial.eval z (h n) + MvPolynomial.eval z (g n))| < 1 / 2 :=
    ((((tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).comp
      (tendsto_add_atTop_nat 1)).eventually_le_const (by norm_num)).and
      (Metric.tendstoUniformlyOn_iff.1 hu (1 / 2) (by norm_num)))
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 hev
  have hpair : ∀ m : ℕ, ∀ x ∈ Metric.ball v r, _ := fun m x hx ↦
    pair_bounds hc hK h0 (hh (n₀ + m)) (hg (n₀ + m)) (hn₀ _ (Nat.le_add_right _ _)).2
      (hn₀ _ (Nat.le_add_right _ _)).1 (h02.trans (hball x hx).2.1) (hquot x hx)
      ((hball x hx).1.trans (h12.trans (hball x hx).2.1)).le
  set H : ℕ → MvPolynomial (Fin d) ℝ := fun m ↦ h (n₀ + m) with hHdef
  set G : ℕ → MvPolynomial (Fin d) ℝ := fun m ↦ g (n₀ + m) with hGdef
  have hHne : ∀ m, ∀ x ∈ Metric.ball v r, MvPolynomial.eval x (H m) ≠ 0 := by
    intro m x hx h2
    have h3 := (hpair m x hx).1
    have h4 := pow_pos (h02.trans (hball x hx).2.1) (n₀ + m)
    rw [show MvPolynomial.eval x (h (n₀ + m)) = 0 from h2, abs_zero, mul_zero] at h3
    linarith
  -- the error of the rational approximation
  have herr : ∀ m, ∀ x ∈ Metric.ball v r,
      |MvPolynomial.eval x (G m) + gauge K x * MvPolynomial.eval x (H m)| ≤
        12 * M * ρ ^ m * |MvPolynomial.eval x (H m)| := by
    intro m x hx
    obtain ⟨b1, -, b3⟩ := hpair m x hx
    have hP0 := h02.trans (hball x hx).2.1
    refine b3.trans ?_
    set P := gauge K (-x)
    have h2 : ρ ^ (n₀ + m + 1) ≤ ρ ^ m := pow_le_pow_of_le_one hρ0.le hρ1.le (by omega)
    calc 3 / 2 * (ρ * P) ^ (n₀ + m + 1)
        = 3 / 2 * ρ ^ (n₀ + m + 1) * (P * P ^ (n₀ + m)) := by rw [mul_pow, pow_succ' P]; ring
      _ ≤ 3 / 2 * ρ ^ m * (M * (8 * |MvPolynomial.eval x (H m)|)) := by
          gcongr
          exact (hball x hx).2.2.le
      _ = _ := by ring
  obtain ⟨L, hL⟩ := hc.lipschitz_gauge (mem_interior_iff_mem_nhds.1 h0)
  set E : ℝ := Real.exp (L * (n₀ + 1)) with hE
  have hE1 : 1 ≤ E := Real.one_le_exp (by positivity)
  -- `h` changes by a bounded factor at distance `1 / (m + 1)`
  have hosc : ∀ m k : ℕ, k ≤ m + 1 → ∀ x ∈ Metric.ball v r, ∀ y ∈ Metric.ball v r,
      dist y x ≤ 1 / ((m : ℝ) + 1) →
      |MvPolynomial.eval y (H k)| ≤ 24 * E * |MvPolynomial.eval x (H k)| := by
    intro m k hk x hx y hy hxy
    obtain ⟨b1, -, -⟩ := hpair k x hx
    obtain ⟨-, b2, -⟩ := hpair k y hy
    have hP1 : 1 ≤ gauge K (-x) := by linarith [(hball x hx).2.1]
    have hm : (0 : ℝ) < m + 1 := by positivity
    have h2 : gauge K (-y) ≤ gauge K (-x) * (1 + L / (m + 1)) := by
      have h3 := hL.dist_le_mul (-y) (-x)
      rw [dist_neg_neg, Real.dist_eq] at h3
      have h4 : (L : ℝ) * dist y x ≤ L * (1 / (m + 1)) := by gcongr
      have h5 : (L : ℝ) * (1 / (m + 1)) = L / (m + 1) := by ring
      have h6 : (L : ℝ) / (m + 1) ≤ gauge K (-x) * (L / (m + 1)) :=
        le_mul_of_one_le_left (by positivity) hP1
      linarith [le_abs_self (gauge K (-y) - gauge K (-x))]
    have h3 : (1 + (L : ℝ) / (m + 1)) ^ (n₀ + k) ≤ E := by
      calc (1 + (L : ℝ) / (m + 1)) ^ (n₀ + k) ≤ Real.exp (L / (m + 1)) ^ (n₀ + k) := by
            gcongr
            linarith [Real.add_one_le_exp ((L : ℝ) / (m + 1))]
        _ = Real.exp (((n₀ + k : ℕ) : ℝ) * (L / (m + 1))) := (Real.exp_nat_mul _ _).symm
        _ ≤ E := by
            refine Real.exp_le_exp.2 ?_
            rw [mul_div_assoc', div_le_iff₀ hm]
            have h4 : ((n₀ + k : ℕ) : ℝ) ≤ (n₀ + 1) * (m + 1) := by
              have : n₀ + k ≤ (n₀ + 1) * (m + 1) := by nlinarith [Nat.zero_le (n₀ * m)]
              exact_mod_cast this
            nlinarith [L.coe_nonneg]
    calc |MvPolynomial.eval y (H k)| ≤ 3 * gauge K (-y) ^ (n₀ + k) := b2
      _ ≤ 3 * (gauge K (-x) * (1 + L / (m + 1))) ^ (n₀ + k) :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (gauge_nonneg _) h2 _) (by norm_num)
      _ = 3 * (gauge K (-x) ^ (n₀ + k) * (1 + (L : ℝ) / (m + 1)) ^ (n₀ + k)) := by rw [mul_pow]
      _ ≤ 3 * (8 * |MvPolynomial.eval x (H k)| * E) := by
          gcongr
      _ = _ := by ring
  -- the series
  set W : ℕ → MvPolynomial (Fin d) ℝ := fun m ↦ G m * H (m + 1) - G (m + 1) * H m with hW
  set B : ℕ → MvPolynomial (Fin d) ℝ := fun m ↦ H m * H (m + 1) with hB
  have hdH : ∀ m, (H m).totalDegree ≤ n₀ + m := fun m ↦ (hh _).totalDegree_le
  have hdG : ∀ m, (G m).totalDegree ≤ n₀ + m + 1 := fun m ↦ (hg _).totalDegree_le
  have hfast : IsFast v r W B := by
    refine ⟨fun m x hx ↦ ?_, 2 * n₀ + 4, max (24 * M) ((24 * E) ^ 2), ρ,
      lt_max_of_lt_left (by positivity), hρ0, hρ1, fun m ↦ ?_, fun m ↦ ?_, fun m x hx ↦ ?_,
      fun m x hx y hy hxy ↦ ?_⟩
    · rw [hB, map_mul]
      exact mul_ne_zero (hHne m x hx) (hHne (m + 1) x hx)
    · have := hdH m
      have := hdH (m + 1)
      have := hdG m
      have := hdG (m + 1)
      have h2 : 2 * (n₀ + m + 2) ≤ (2 * n₀ + 4) * (m + 1) := by nlinarith [Nat.zero_le (n₀ * m)]
      refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_) <;>
        refine (MvPolynomial.totalDegree_mul _ _).trans ?_ <;> omega
    · have := hdH m
      have := hdH (m + 1)
      have h2 : 2 * (n₀ + m + 2) ≤ (2 * n₀ + 4) * (m + 1) := by nlinarith [Nat.zero_le (n₀ * m)]
      refine (MvPolynomial.totalDegree_mul _ _).trans ?_
      omega
    · have h2 := herr m x hx
      have h3 := herr (m + 1) x hx
      have h4 : ρ ^ (m + 1) ≤ ρ ^ m := pow_le_pow_of_le_one hρ0.le hρ1.le (by omega)
      have h5 : MvPolynomial.eval x (W m) =
          (MvPolynomial.eval x (G m) + gauge K x * MvPolynomial.eval x (H m)) *
            MvPolynomial.eval x (H (m + 1)) -
          (MvPolynomial.eval x (G (m + 1)) + gauge K x * MvPolynomial.eval x (H (m + 1))) *
            MvPolynomial.eval x (H m) := by
        simp only [hW, map_sub, map_mul]; ring
      rw [h5, hB, map_mul, abs_mul]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul]
      set b₁ := |MvPolynomial.eval x (H m)|
      set b₂ := |MvPolynomial.eval x (H (m + 1))|
      calc _ ≤ 12 * M * ρ ^ m * b₁ * b₂ + 12 * M * ρ ^ m * b₂ * b₁ := by
            gcongr
            exact h3.trans (by gcongr)
        _ = 24 * M * ρ ^ m * (b₁ * b₂) := by ring
        _ ≤ _ := by gcongr; exact le_max_left _ _
    · have h2 := hosc m m (by omega) x hx y hy hxy
      have h3 := hosc m (m + 1) le_rfl x hx y hy hxy
      rw [hB, map_mul, map_mul, abs_mul, abs_mul]
      set b₁ := |MvPolynomial.eval x (H m)|
      set b₂ := |MvPolynomial.eval x (H (m + 1))|
      calc _ ≤ 24 * E * b₁ * (24 * E * b₂) := by gcongr
        _ = (24 * E) ^ 2 * (b₁ * b₂) := by ring
        _ ≤ _ := by gcongr; exact le_max_right _ _
  -- the sum of the series
  set R : ℕ → (Fin d → ℝ) → ℝ :=
    fun m x ↦ -(MvPolynomial.eval x (G m) / MvPolynomial.eval x (H m)) with hR
  have hsum : ∀ x ∈ Metric.ball v r,
      gauge K x = R 0 x + ∑' m, MvPolynomial.eval x (W m) / MvPolynomial.eval x (B m) := by
    intro x hx
    obtain ⟨u, hu1, hu2⟩ := hfast.exists_summable
    have h2 : Summable fun m ↦ MvPolynomial.eval x (W m) / MvPolynomial.eval x (B m) :=
      hu1.of_norm_bounded fun m ↦ hu2 m x hx
    have h3 : ∀ m, MvPolynomial.eval x (W m) / MvPolynomial.eval x (B m) =
        R (m + 1) x - R m x := by
      intro m
      have b1 := hHne m x hx
      have b2 := hHne (m + 1) x hx
      simp only [hW, hB, hR, map_sub, map_mul]
      field_simp
      ring
    have h4 : Tendsto (fun m ↦ R m x) atTop (𝓝 (gauge K x)) := by
      rw [tendsto_iff_norm_sub_tendsto_zero]
      have h5 : Tendsto (fun m : ℕ ↦ 12 * M * ρ ^ m) atTop (𝓝 0) := by
        simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).const_mul (12 * M)
      refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_) h5
      have b1 := hHne m x hx
      have h6 : R m x - gauge K x = -((MvPolynomial.eval x (G m) +
          gauge K x * MvPolynomial.eval x (H m)) / MvPolynomial.eval x (H m)) := by
        simp only [hR]; field_simp; ring
      rw [h6, norm_neg, Real.norm_eq_abs, abs_div, div_le_iff₀ (abs_pos.2 b1)]
      exact herr m x hx
    have h5 := h2.hasSum.tendsto_sum_nat
    simp only [h3, Finset.sum_range_sub (fun m ↦ R m x)] at h5
    have h6 := tendsto_nhds_unique h5 (h4.sub_const (R 0 x))
    simp only [h3]
    linarith
  refine ⟨r / 2, by positivity, contDiffOn_infty.2 fun k ↦ ?_⟩
  have hsub : Metric.ball v (r / 2) ⊆ Metric.ball v r := Metric.ball_subset_ball (by linarith)
  refine ContDiffOn.congr ?_ fun x hx ↦ hsum x (hsub hx)
  refine ContDiffOn.add ?_ (hfast.contDiffOn_tsum k (by linarith))
  exact ((contDiff_eval _).contDiffOn.fun_div (contDiff_eval _).contDiffOn
    fun x hx ↦ hHne 0 x (hsub hx)).neg

/-- By homogeneity the derivative of the gauge at `x` in the direction of `x` is the gauge. -/
lemma fderiv_gauge_apply_self {x : Fin d → ℝ} (hx : DifferentiableAt ℝ (gauge K) x) :
    fderiv ℝ (gauge K) x x = gauge K x := by
  have h1 : HasDerivAt (fun t : ℝ ↦ t • x) x 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).smul_const x
  have h2 : HasDerivAt (gauge K ∘ fun t : ℝ ↦ t • x) (fderiv ℝ (gauge K) x x) 1 := by
    refine HasFDerivAt.comp_hasDerivAt (1 : ℝ) ?_ h1
    simpa using hx.hasFDerivAt
  have h3 : HasDerivAt (gauge K ∘ fun t : ℝ ↦ t • x) (gauge K x) 1 := by
    have h4 : HasDerivAt (fun t : ℝ ↦ t * gauge K x) (gauge K x) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).mul_const (gauge K x)
    refine h4.congr_of_eventuallyEq ?_
    filter_upwards [eventually_gt_nhds (zero_lt_one (α := ℝ))] with t ht
    simp only [Function.comp_apply, gauge_smul_of_nonneg ht.le, smul_eq_mul]
  exact h2.unique h3

/-- Theorem 3: let `K` be a convex body with the origin in its interior whose boundary has the
homogeneous approximation property. If `v` is a boundary point and `-v ∉ K`, then the boundary is a
`C^∞` hypersurface near `v`. -/
theorem isSmoothHypersurfaceNear (hc : Convex ℝ K) (hK : IsCompact K)
    (h0 : (0 : Fin d → ℝ) ∈ interior K) (happrox : HasHomogeneousApproximation (frontier K))
    {v : Fin d → ℝ} (hv : v ∈ frontier K) (hv' : -v ∉ K) :
    IsSmoothHypersurfaceNear (frontier K) v := by
  obtain ⟨r, hr, hsm⟩ := exists_contDiffOn_gauge hc hK h0 (happrox _ continuousOn_const) hv hv'
  have hopen : IsOpen (Metric.ball v r ∩ {0}ᶜ) := Metric.isOpen_ball.inter isOpen_compl_singleton
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact hv' (by simpa using interior_subset h0)
  refine ⟨hv, Metric.ball v r ∩ {0}ᶜ, hopen, ⟨Metric.mem_ball_self hr, hv0⟩,
    fun x ↦ gauge K x - 1, (hsm.mono inter_subset_left).sub contDiffOn_const, fun x hx h1 ↦ ?_,
    fun x _ ↦ by rw [mem_frontier_iff_gauge hc h0, sub_eq_zero]⟩
  have hd : DifferentiableAt ℝ (gauge K) x :=
    (hsm.contDiffAt (Metric.isOpen_ball.mem_nhds hx.1)).differentiableAt (by simp)
  rw [fderiv_sub_const] at h1
  have h2 := fderiv_gauge_apply_self hd
  rw [h1] at h2
  exact (gauge_pos_of_ne hK h0 hx.2).ne h2

/-- If two different linear functionals attain their maximum over `K` at `v`, with value one, and
`-v ∉ K`, then the constant `1` is not a limit of sums `h n + g n` on the boundary of `K`. -/
theorem not_isPairLimit_one_of_corner (hc : Convex ℝ K) (hK : IsCompact K)
    (h0 : (0 : Fin d → ℝ) ∈ interior K) {v : Fin d → ℝ} (hvK : v ∈ K) (hv' : -v ∉ K)
    {l₁ l₂ : (Fin d → ℝ) →L[ℝ] ℝ} (hne : l₁ ≠ l₂) (h1 : l₁ v = 1) (h2 : l₂ v = 1)
    (hl₁ : ∀ x ∈ K, l₁ x ≤ 1) (hl₂ : ∀ x ∈ K, l₂ x ≤ 1) :
    ¬ IsPairLimit (frontier K) (fun n ↦ n) fun _ ↦ 1 := by
  intro hlim
  have hv1 : gauge K v = 1 := le_antisymm (gauge_le_one_of_mem hvK)
    (h1 ▸ le_gauge_of_le_one h0 hl₁ v)
  obtain ⟨r, hr, hsm⟩ := exists_contDiffOn_gauge hc hK h0 hlim
    ((mem_frontier_iff_gauge hc h0).2 hv1) hv'
  have hd : DifferentiableAt ℝ (gauge K) v :=
    (hsm.contDiffAt (Metric.ball_mem_nhds v hr)).differentiableAt (by simp)
  have key : ∀ l : (Fin d → ℝ) →L[ℝ] ℝ, l v = 1 → (∀ x ∈ K, l x ≤ 1) →
      fderiv ℝ (gauge K) v = l := by
    intro l hlv hl
    have hmin : IsLocalMin (fun x ↦ gauge K x - l x) v := Eventually.of_forall fun x ↦ by
      simp only [hv1, hlv, sub_self, sub_nonneg]
      exact le_gauge_of_le_one h0 hl x
    exact sub_eq_zero.1 (hmin.hasFDerivAt_eq_zero (hd.hasFDerivAt.fun_sub l.hasFDerivAt))
  exact hne ((key l₁ h1 hl₁).symm.trans (key l₂ h2 hl₂))

end KrooNonsymmetricBodies
