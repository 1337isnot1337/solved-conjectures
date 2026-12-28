import Mathlib.MeasureTheory.Integral.PeakFunction
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Conjectures.KrooNonconvexPolytopes.Dent

/-!
# The centre of the dent is not in the exceptional zero set

The quadratic forms `q_s`, Lemma 3 of the written proof, the averaged powers, and Theorem 1.
-/

open Set Filter Topology MeasureTheory

namespace KrooNonconvexPolytopes

variable {k : ℕ}

/-! ## The quadratic forms -/

/-- The quadratic form `q_s(x) = x₁ ^ 2 - |x' - x₁ s| ^ 2 / (4 (d - 1))`. -/
noncomputable def quad (s : Fin (k + 1) → ℝ) (x : Fin (k + 2) → ℝ) : ℝ :=
  x 0 ^ 2 - slope k * ∑ i, (Fin.tail x i - x 0 * s i) ^ 2

lemma slope_mul_sum_le {y : Fin (k + 1) → ℝ} {b : ℝ} (h : ∀ i, |y i| ≤ b) :
    slope k * ∑ i, y i ^ 2 ≤ b ^ 2 / 4 := by
  have h1 : ∑ i, y i ^ 2 ≤ (k + 1) * b ^ 2 := by
    calc ∑ i, y i ^ 2 ≤ ∑ _i : Fin (k + 1), b ^ 2 := Finset.sum_le_sum fun i _ ↦ by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (h i) 2
      _ = _ := by simp
  calc _ ≤ slope k * ((k + 1) * b ^ 2) := mul_le_mul_of_nonneg_left h1 (slope_pos k).le
    _ = (slope k * (k + 1)) * b ^ 2 := by ring
    _ = _ := by rw [slope_mul]; ring

lemma sq_le_sum (y : Fin (k + 1) → ℝ) (i : Fin (k + 1)) : y i ^ 2 ≤ ∑ i, y i ^ 2 :=
  Finset.single_le_sum (f := fun i ↦ y i ^ 2) (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)

/-- Away from the two facets `x₁ = ±1` the forms `q_s` with small `s` are bounded away from `±1`. -/
lemma abs_quad_le {s : Fin (k + 1) → ℝ} (hs : ‖s‖ ≤ 1 / 8) {x : Fin (k + 2) → ℝ}
    (hx : x ∈ dentBox k) (h1 : 1 ≤ ‖Fin.tail x‖) : |quad s x| ≤ 1 - slope k / 2 := by
  have hm := slope_pos k
  have hm' := slope_le k
  have hr := hx.1
  have h2 := hx.2
  rw [profile_of_ge h1] at h2
  obtain ⟨i, hi⟩ := exists_norm_le (Fin.tail x)
  have hle : ∀ j, |Fin.tail x j| ≤ ‖Fin.tail x‖ := fun j ↦ norm_le_pi_norm (Fin.tail x) j
  generalize ‖Fin.tail x‖ = r at *
  have h3 : |x 0| ≤ 9 / 8 := by nlinarith
  have h4 : ∀ j, |x 0 * s j| ≤ 9 / 64 := by
    intro j
    rw [abs_mul]
    calc |x 0| * |s j| ≤ 9 / 8 * (1 / 8) :=
          mul_le_mul h3 ((norm_le_pi_norm s j).trans hs) (abs_nonneg _) (by norm_num)
      _ = 9 / 64 := by norm_num
  have h5 := slope_mul_sum_le (y := fun j ↦ Fin.tail x j - x 0 * s j) (b := r + 9 / 64)
    fun j ↦ (abs_sub _ _).trans (add_le_add (hle j) (h4 j))
  have h6 := sq_le_sum (fun j ↦ Fin.tail x j - x 0 * s j) i
  have h7 : r - 9 / 64 ≤ |Fin.tail x i - x 0 * s i| := by
    have := abs_sub_abs_le_abs_sub (Fin.tail x i) (x 0 * s i)
    linarith [h4 i]
  have h8 : (r - 9 / 64) ^ 2 ≤ ∑ j, (Fin.tail x j - x 0 * s j) ^ 2 := by
    refine le_trans ?_ h6
    rw [← sq_abs (Fin.tail x i - _)]
    exact pow_le_pow_left₀ (by linarith) h7 2
  have h9 : x 0 ^ 2 ≤ (1 + slope k * (r - 1)) ^ 2 := by
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
  have h10 := mul_le_mul_of_nonneg_left h8 hm.le
  rw [abs_le, quad]
  constructor
  · nlinarith [sq_nonneg (x 0)]
  · have h11 : (1 + slope k * (r - 1)) ^ 2 - slope k * (r - 9 / 64) ^ 2 ≤ 1 - slope k / 2 := by
      have h12 : 2 * (r - 1) + slope k * (r - 1) ^ 2 - (r - 9 / 64) ^ 2 + 1 / 2 ≤ 0 := by
        nlinarith [mul_nonneg (sub_nonneg.2 hm') (sq_nonneg (r - 1))]
      nlinarith [mul_nonneg hm.le (neg_nonneg.2 h12)]
    linarith

/-- **Lemma 3.** `|q₀| < 1` on the boundary of `K` except at the two points `± e₁`, where
`q₀ = 1`. -/
theorem quad_zero_lt_one {x : Fin (k + 2) → ℝ} (hx : x ∈ frontier (dentBox k)) :
    (x = centre k ∨ x = -centre k → quad 0 x = 1) ∧
      (x ≠ centre k → x ≠ -centre k → |quad 0 x| < 1) := by
  constructor
  · rintro (rfl | rfl)
    · simp [quad, centre_zero, tail_centre]
    · have : Fin.tail (-centre k) = 0 := by
        change -Fin.tail (centre k) = 0
        rw [tail_centre, neg_zero]
      simp [quad, centre_zero, this]
  · intro h1 h2
    have hm := slope_pos k
    rcases frontier_cases hx with h | ⟨h, h0⟩
    · have := abs_quad_le (s := 0) (by simp) (isClosed_dentBox.frontier_subset hx) h
      linarith
    have ht : Fin.tail x ≠ 0 := by
      intro ht
      rcases h0 with h0 | h0
      · exact h1 (by rw [← cons_tail h0, ht]; rfl)
      · refine h2 ?_
        rw [← cons_tail h0, ht]
        ext j
        refine Fin.cases ?_ (fun j ↦ ?_) j <;> simp [centre]
    have h3 : 0 < ∑ i, Fin.tail x i ^ 2 := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 ht
      exact (pow_pos (abs_pos.2 hi) 2).trans_le ((sq_abs _).le.trans (sq_le_sum _ i))
    have h4 := slope_mul_sum_le (y := Fin.tail x) (b := 1)
      fun j ↦ (norm_le_pi_norm (Fin.tail x) j).trans h
    have h5 : x 0 ^ 2 = 1 := by rcases h0 with h0 | h0 <;> rw [h0] <;> norm_num
    have h6 := mul_pos hm h3
    simp only [quad, Pi.zero_apply, mul_zero, sub_zero, h5, abs_lt]
    constructor <;> linarith

/-! ## Averages of powers are homogeneous polynomials -/

/-- The integral over a compact set of parameters of a homogeneous polynomial whose coefficients
are polynomials in the parameters is a homogeneous polynomial. -/
lemma exists_integral_poly {d e N : ℕ} (Q : MvPolynomial (Fin d) (MvPolynomial (Fin e) ℝ))
    (hQ : Q.IsHomogeneous N) (w : (Fin e → ℝ) → ℝ) (hw : Continuous w) (T : Set (Fin e → ℝ))
    (hT : IsCompact T) :
    ∃ h : MvPolynomial (Fin d) ℝ, h.IsHomogeneous N ∧ ∀ x, MvPolynomial.eval x h =
      ∫ s in T, w s * MvPolynomial.eval x (MvPolynomial.map (MvPolynomial.eval s) Q) := by
  refine ⟨∑ m ∈ Q.support, MvPolynomial.monomial m (∫ s in T, w s *
    MvPolynomial.eval s (Q.coeff m)), ?_, fun x ↦ ?_⟩
  · refine MvPolynomial.IsHomogeneous.sum _ _ _ fun m hm ↦ ?_
    apply MvPolynomial.isHomogeneous_monomial
    rw [Finsupp.degree_eq_weight_one]
    exact hQ (MvPolynomial.mem_support_iff.1 hm)
  · have h1 : ∀ s, w s * MvPolynomial.eval x (MvPolynomial.map (MvPolynomial.eval s) Q) =
        ∑ m ∈ Q.support, w s * MvPolynomial.eval s (Q.coeff m) * ∏ i, x i ^ m i := by
      intro s
      rw [MvPolynomial.eval_map, MvPolynomial.eval₂_eq', Finset.mul_sum]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    simp only [h1]
    rw [integral_finsetSum, map_sum]
    · refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [integral_mul_const, MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (by simp)]
    · intro m _
      exact (((hw.mul (continuous_eval _)).mul continuous_const).continuousOn).integrableOn_compact
        hT

/-- The form `q_s` as a polynomial in `x` with coefficients that are polynomials in `s`. -/
noncomputable def quadPoly (k : ℕ) :
    MvPolynomial (Fin (k + 2)) (MvPolynomial (Fin (k + 1)) ℝ) :=
  MvPolynomial.X 0 ^ 2 - MvPolynomial.C (MvPolynomial.C (slope k)) *
    ∑ i : Fin (k + 1), (MvPolynomial.X i.succ -
      MvPolynomial.C (MvPolynomial.X i) * MvPolynomial.X 0) ^ 2

lemma isHomogeneous_quadPoly (k : ℕ) : (quadPoly k).IsHomogeneous 2 := by
  unfold quadPoly
  have hX := fun i : Fin (k + 2) ↦
    MvPolynomial.isHomogeneous_X (MvPolynomial (Fin (k + 1)) ℝ) i
  refine MvPolynomial.IsHomogeneous.sub (by simpa using (hX 0).pow 2) ?_
  refine MvPolynomial.IsHomogeneous.C_mul (MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ ?_) _
  simpa using ((hX i.succ).sub ((hX 0).C_mul (MvPolynomial.X i))).pow 2

lemma eval_quadPoly (s : Fin (k + 1) → ℝ) (x : Fin (k + 2) → ℝ) :
    MvPolynomial.eval x (MvPolynomial.map (MvPolynomial.eval s) (quadPoly k)) = quad s x := by
  simp only [quadPoly, quad, map_sub, map_mul, map_pow, map_sum, MvPolynomial.map_X,
    MvPolynomial.map_C, MvPolynomial.eval_X, MvPolynomial.eval_C, Fin.tail]
  congr 2
  exact Finset.sum_congr rfl fun i _ ↦ by ring

/-! ## The kernels -/

/-- The weight `ψ`, a bump supported in `‖s‖ ≤ 1 / 8`. -/
noncomputable def bump (s : Fin (k + 1) → ℝ) : ℝ := max (1 / 8 - ‖s‖) 0

lemma continuous_bump : Continuous (bump (k := k)) := by unfold bump; fun_prop

lemma bump_eq_zero {s : Fin (k + 1) → ℝ} (h : 1 / 8 ≤ ‖s‖) : bump s = 0 :=
  max_eq_right (by linarith)

lemma bump_nonneg (s : Fin (k + 1) → ℝ) : 0 ≤ bump s := le_max_right _ _

lemma bump_neg (s : Fin (k + 1) → ℝ) : bump (-s) = bump s := by simp [bump]

/-- The kernel `1 - |u| ^ 2 / (4 (d - 1))`. -/
noncomputable def kernel (u : Fin (k + 1) → ℝ) : ℝ := 1 - slope k * ∑ i, u i ^ 2

lemma continuous_kernel : Continuous (kernel (k := k)) := by unfold kernel; fun_prop

lemma kernel_nonneg {u : Fin (k + 1) → ℝ} (hu : ‖u‖ ≤ 9 / 8) : 0 ≤ kernel u := by
  have := slope_mul_sum_le (y := u) fun i ↦ (norm_le_pi_norm u i).trans hu
  unfold kernel; linarith

lemma kernel_zero : kernel (0 : Fin (k + 1) → ℝ) = 1 := by simp [kernel]

lemma kernel_lt {u : Fin (k + 1) → ℝ} (hu : u ≠ 0) : kernel u < kernel (0 : Fin (k + 1) → ℝ) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hu
  have h1 : 0 < ∑ i, u i ^ 2 :=
    (pow_pos (abs_pos.2 hi) 2).trans_le ((sq_abs _).le.trans (sq_le_sum _ i))
  rw [kernel_zero, kernel]
  linarith [mul_pos (slope_pos k) h1]

/-- The normalizing integral. -/
noncomputable def mass (k n : ℕ) : ℝ :=
  ∫ u in Metric.closedBall (0 : Fin (k + 1) → ℝ) (9 / 8), kernel u ^ n

/-- The mass decays more slowly than `(1 - m / 2) ^ n`. -/
lemma exists_mass_ge (k : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ n, c * (1 - slope k / 4) ^ n ≤ mass k n := by
  have hm := slope_pos k
  have hm' := slope_le k
  set ρ := √(slope k) with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 hm
  have hρ1 : ρ ≤ 9 / 8 := by rw [hρ, Real.sqrt_le_left (by norm_num)]; linarith
  have hsub : Metric.closedBall (0 : Fin (k + 1) → ℝ) ρ ⊆ Metric.closedBall 0 (9 / 8) :=
    Metric.closedBall_subset_closedBall hρ1
  have hfin : volume (Metric.closedBall (0 : Fin (k + 1) → ℝ) ρ) ≠ ⊤ :=
    (isCompact_closedBall _ _).measure_lt_top.ne
  refine ⟨volume.real (Metric.closedBall (0 : Fin (k + 1) → ℝ) ρ),
    ENNReal.toReal_pos (Metric.measure_closedBall_pos volume _ hρ0).ne' hfin, fun n ↦ ?_⟩
  have hint : IntegrableOn (fun u : Fin (k + 1) → ℝ ↦ kernel u ^ n)
      (Metric.closedBall 0 (9 / 8)) :=
    (continuous_kernel.pow n).continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  calc _ = ∫ _u in Metric.closedBall (0 : Fin (k + 1) → ℝ) ρ, (1 - slope k / 4) ^ n := by
        rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ u in Metric.closedBall (0 : Fin (k + 1) → ℝ) ρ, kernel u ^ n := by
        refine setIntegral_mono_on (integrableOn_const hfin) (hint.mono_set hsub)
          measurableSet_closedBall fun u hu ↦ ?_
        rw [mem_closedBall_zero_iff] at hu
        have := slope_mul_sum_le (y := u) fun i ↦ (norm_le_pi_norm u i).trans hu
        rw [hρ, Real.sq_sqrt hm.le] at this
        refine pow_le_pow_left₀ (by linarith) ?_ n
        unfold kernel; linarith
    _ ≤ mass k n := by
        refine setIntegral_mono_set hint ?_ hsub.eventuallyLE
        rw [EventuallyLE, ae_restrict_iff' measurableSet_closedBall]
        refine Eventually.of_forall fun u hu ↦ ?_
        exact pow_nonneg (kernel_nonneg (mem_closedBall_zero_iff.1 hu)) n

/-- The averaged powers at the point `(1, y)` of the facet. -/
lemma integral_facet (n : ℕ) {y : Fin (k + 1) → ℝ} (hy : ‖y‖ ≤ 1) :
    ∫ s in Metric.closedBall (0 : Fin (k + 1) → ℝ) (1 / 8), bump s *
        quad s (Fin.cons 1 y) ^ n =
      ∫ u in Metric.closedBall (0 : Fin (k + 1) → ℝ) (9 / 8), kernel u ^ n * bump (y - u) := by
  have h1 : ∀ s, quad s (Fin.cons 1 y : Fin (k + 2) → ℝ) = kernel (y - s) := by
    intro s; simp [quad, kernel]
  simp only [h1]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · rw [← integral_sub_left_eq_self _ volume y]
    refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
    simp only [sub_sub_cancel]
    ring
  · intro u hu
    rw [mem_closedBall_zero_iff, not_le] at hu
    have := norm_sub_norm_le u y
    rw [norm_sub_rev] at this
    rw [bump_eq_zero (by linarith), mul_zero]
  · intro s hs
    rw [mem_closedBall_zero_iff, not_le] at hs
    rw [bump_eq_zero hs.le, zero_mul]

/-- The approximate identity: the averages converge to `ψ` uniformly on the facet. -/
lemma tendsto_average (k : ℕ) : ∀ ε > 0, ∀ᶠ n in atTop, ∀ y : Fin (k + 1) → ℝ, ‖y‖ ≤ 1 →
    |(mass k n)⁻¹ * (∫ u in Metric.closedBall (0 : Fin (k + 1) → ℝ) (9 / 8),
      kernel u ^ n * bump (y - u)) - bump y| < ε := by
  intro ε hε
  let X := Metric.closedBall (0 : Fin (k + 1) → ℝ) 1
  have : CompactSpace X := isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  let g : C(Fin (k + 1) → ℝ, C(X, ℝ)) := ContinuousMap.curry
    ⟨fun p : (Fin (k + 1) → ℝ) × X ↦ bump ((p.2 : Fin (k + 1) → ℝ) - p.1),
      continuous_bump.comp ((continuous_subtype_val.comp continuous_snd).sub continuous_fst)⟩
  have hg : ∀ u y, g u y = bump ((y : Fin (k + 1) → ℝ) - u) := fun u y ↦ rfl
  have h := tendsto_setIntegral_pow_smul_of_unique_maximum_of_isCompact_of_continuousOn
    (μ := volume) (x₀ := (0 : Fin (k + 1) → ℝ)) (g := g)
    (isCompact_closedBall (0 : Fin (k + 1) → ℝ) (9 / 8))
    continuous_kernel.continuousOn (fun y _ hy ↦ kernel_lt hy)
    (fun u hu ↦ kernel_nonneg (mem_closedBall_zero_iff.1 hu)) (by rw [kernel_zero]; exact one_pos)
    (subset_closure (by
      rw [mem_interior_iff_mem_nhds]; exact Metric.closedBall_mem_nhds _ (by norm_num)))
    g.continuous.continuousOn
  filter_upwards [Metric.tendsto_nhds.1 h ε hε] with n hn y hy
  have h1 := (ContinuousMap.dist_lt_iff hε).1 hn ⟨y, mem_closedBall_zero_iff.2 hy⟩
  rw [Real.dist_eq, ContinuousMap.smul_apply, ContinuousMap.integral_apply, hg, sub_zero] at h1
  · simpa only [ContinuousMap.smul_apply, hg, smul_eq_mul, mass] using h1
  · exact (((continuous_kernel.pow n).smul g.continuous).continuousOn).integrableOn_compact
      (isCompact_closedBall _ _)

/-- Homogeneous polynomials of degree `2 n` that converge on the boundary of `K` to the bump. -/
lemma exists_even_polys (k : ℕ) : ∃ H : ℕ → MvPolynomial (Fin (k + 2)) ℝ,
    (∀ n, (H n).IsHomogeneous (2 * n)) ∧
    TendstoUniformlyOn (fun n x ↦ MvPolynomial.eval x (H n)) (fun x ↦ bump (Fin.tail x)) atTop
      (frontier (dentBox k)) := by
  have hT : IsCompact (Metric.closedBall (0 : Fin (k + 1) → ℝ) (1 / 8)) := isCompact_closedBall _ _
  choose h hh he using fun n ↦ exists_integral_poly (quadPoly k ^ n)
    ((isHomogeneous_quadPoly k).pow n) bump continuous_bump _ hT
  simp only [map_pow, eval_quadPoly] at he
  have hhom : ∀ n, (MvPolynomial.C (mass k n)⁻¹ * h n).IsHomogeneous (2 * n) :=
    fun n ↦ (hh n).C_mul _
  refine ⟨fun n ↦ MvPolynomial.C (mass k n)⁻¹ * h n, hhom, ?_⟩
  have hm := slope_pos k
  have hm' := slope_le k
  obtain ⟨c, hc0, hc⟩ := exists_mass_ge k
  set A := volume.real (Metric.closedBall (0 : Fin (k + 1) → ℝ) (1 / 8)) with hA
  -- the bound away from the facets
  set q : ℝ := (1 - slope k / 2) / (1 - slope k / 4) with hq
  have hq0 : 0 ≤ q := div_nonneg (by linarith) (by linarith)
  have hq1 : q < 1 := by rw [hq, div_lt_one (by linarith)]; linarith
  have hlim : Tendsto (fun n : ℕ ↦ c⁻¹ * A * q ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).const_mul (c⁻¹ * A)
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  filter_upwards [tendsto_average k ε hε, hlim.eventually_lt_const hε] with n hn1 hn2 x hx
  have hfacet : ∀ z : Fin (k + 2) → ℝ, z 0 = 1 → ‖Fin.tail z‖ ≤ 1 →
      |MvPolynomial.eval z (MvPolynomial.C (mass k n)⁻¹ * h n) - bump (Fin.tail z)| < ε := by
    intro z hz0 hz
    rw [map_mul, MvPolynomial.eval_C, he, ← cons_tail hz0, integral_facet n hz, Fin.tail_cons]
    exact hn1 _ hz
  rw [dist_comm, Real.dist_eq]
  rcases frontier_cases hx with h1 | ⟨h1, h0 | h0⟩
  · rw [bump_eq_zero (by linarith), sub_zero, map_mul, MvPolynomial.eval_C, he, abs_mul]
    refine lt_of_le_of_lt ?_ hn2
    have h2 : |∫ s in Metric.closedBall (0 : Fin (k + 1) → ℝ) (1 / 8), bump s * quad s x ^ n| ≤
        (1 - slope k / 2) ^ n * A := by
      rw [← Real.norm_eq_abs]
      refine norm_setIntegral_le_of_norm_le_const hT.measure_lt_top fun s hs ↦ ?_
      rw [mem_closedBall_zero_iff] at hs
      have h3 : bump s ≤ 1 := max_le (by linarith [norm_nonneg s]) zero_le_one
      rw [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_nonneg (bump_nonneg s)]
      calc _ ≤ 1 * (1 - slope k / 2) ^ n := by
            gcongr
            exact abs_quad_le hs (isClosed_dentBox.frontier_subset hx) h1
        _ = _ := one_mul _
    have hp : 0 < (1 - slope k / 4) ^ n := pow_pos (by linarith) n
    have hM : 0 < mass k n := (mul_pos hc0 hp).trans_le (hc n)
    rw [abs_of_pos (inv_pos.2 hM)]
    calc _ ≤ (c * (1 - slope k / 4) ^ n)⁻¹ * ((1 - slope k / 2) ^ n * A) := by
          gcongr
          exact hc n
      _ = _ := by rw [hq, div_pow]; field_simp
  · exact hfacet x h0 h1
  · have h2 := hfacet (-x) (by simp [h0]) (by
      change ‖-Fin.tail x‖ ≤ 1
      rwa [norm_neg])
    have h3 : Fin.tail (-x) = -Fin.tail x := rfl
    rw [h3, bump_neg, ← neg_one_smul ℝ x, eval_smul_homogeneous (hhom n), pow_mul] at h2
    simpa using h2

/-- The bump is in `𝒜(K)`. -/
lemma bump_mem_limitFunctions (k : ℕ) :
    (fun x ↦ bump (Fin.tail x)) ∈ limitFunctions (dentBox k) := by
  obtain ⟨H, hH, hlim⟩ := exists_even_polys k
  refine ⟨fun n ↦ if Even n then H (n / 2) else 0, fun n ↦ if Even n then 0 else H ((n + 1) / 2),
    fun n ↦ ?_, fun n ↦ ?_, ?_⟩
  · dsimp only
    split_ifs with h
    · have := hH (n / 2)
      rwa [Nat.mul_div_cancel' h.two_dvd] at this
    · exact MvPolynomial.isHomogeneous_zero _ _ _
  · dsimp only
    split_ifs with h
    · exact MvPolynomial.isHomogeneous_zero _ _ _
    · have := hH ((n + 1) / 2)
      rwa [Nat.mul_div_cancel' (by rw [Nat.not_even_iff_odd] at h; exact h.add_one.two_dvd)]
        at this
  · have ht : Tendsto (fun n : ℕ ↦ (n + 1) / 2) atTop atTop :=
      (Nat.tendsto_div_const_atTop two_ne_zero).comp (tendsto_add_atTop_nat 1)
    rw [Metric.tendstoUniformlyOn_iff] at hlim ⊢
    intro ε hε
    filter_upwards [ht.eventually (hlim ε hε)] with n hn x hx
    refine lt_of_eq_of_lt ?_ (hn x hx)
    congr 1
    split_ifs with h
    · have : n / 2 = (n + 1) / 2 := by obtain ⟨j, hj⟩ := h; omega
      rw [map_zero, add_zero, this]
    · rw [map_zero, zero_add]

/-- The centre of the dent is not in the exceptional zero set. -/
lemma centre_notMem_zeroSet (k : ℕ) : centre k ∉ zeroSet (dentBox k) := by
  intro h
  have := h.2 _ (bump_mem_limitFunctions k)
  simp [tail_centre, bump] at this

/-- **Theorem 1.** For every `d ≥ 2` there is a star-like polytope `K = -K` in `ℝ ^ d` that is not
convex, with a facet `F` in the interior of its convex hull that has a relative interior point
outside `Z(K)`. -/
theorem exists_innerFacet_point_notMem_zeroSet (d : ℕ) (hd : 2 ≤ d) :
    ∃ K F : Set (Fin d → ℝ), IsStarLike K ∧ IsPolytope K ∧ ¬ Convex ℝ K ∧ IsInteriorFacet K F ∧
      ∃ x ∈ intrinsicInterior ℝ F, x ∉ zeroSet K := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hd
  exact ⟨dentBox k, dentFacet k, isStarLike_dentBox k, isPolytope_dentBox k,
    not_convex_dentBox k, isInteriorFacet_dentFacet k, centre k, centre_mem_intrinsicInterior k,
    centre_notMem_zeroSet k⟩

/-- **The answer to Problem 6 is no**, in every dimension `d ≥ 2`: it is not true that `Z(K)` is
the union of the inner facets for every star-like polytope `K = -K` that is not convex. -/
theorem kroo_problem_six (d : ℕ) (hd : 2 ≤ d) :
    ¬ ∀ K : Set (Fin d → ℝ), IsStarLike K → IsPolytope K → ¬ Convex ℝ K →
      zeroSet K = ⋃₀ {F | IsInnerFacet K F} := by
  intro h
  obtain ⟨K, F, h1, h2, h3, h4, x, hx, hxZ⟩ := exists_innerFacet_point_notMem_zeroSet d hd
  apply hxZ
  rw [h K h1 h2 h3]
  exact mem_sUnion_of_mem (intrinsicInterior_subset hx) h4.isInnerFacet

/-- The union of the inner facets is not even contained in `Z(K)` for every such `K`. -/
theorem not_forall_sUnion_innerFacet_subset (d : ℕ) (hd : 2 ≤ d) :
    ¬ ∀ K : Set (Fin d → ℝ), IsStarLike K → IsPolytope K → ¬ Convex ℝ K →
      ⋃₀ {F | IsInnerFacet K F} ⊆ zeroSet K := by
  intro h
  obtain ⟨K, F, h1, h2, h3, h4, x, hx, hxZ⟩ := exists_innerFacet_point_notMem_zeroSet d hd
  exact hxZ (h K h1 h2 h3 (mem_sUnion_of_mem (intrinsicInterior_subset hx) h4.isInnerFacet))

end KrooNonconvexPolytopes
