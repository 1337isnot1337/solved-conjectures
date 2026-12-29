import Conjectures.BukhGraphMultiplicity.Family
import Conjectures.BukhGraphMultiplicity.Quadratic
import Conjectures.BukhGraphMultiplicity.RankOne

/-!
# Multiplicity of a fixed eigenvalue in simple graphs

Let `μ` be a totally real algebraic integer of degree `d = deg μ`, and let `Es n μ` be its largest
multiplicity as an adjacency eigenvalue of a simple graph on `n` vertices. The development proves,
without assuming any published theorem:

* `exists_matrix`, `isGreatest_mult_of_not_representable`: symmetric integer matrices of order
  `4 d m` with multiplicity at least `4 m - 1` at `μ`, which is the maximum if `μ` is not
  representable.
* `tendsto_Es_div`: `Es n μ / n → 1 / d` (Bukh's Conjecture 5).
* `Es_lower`: `Es n μ ≥ n / d - C n / log n` for all `n ≥ 2`.
* `exceptional_lower`, `exponential_entries`, `deficit_isTheta_log`: if `f' / d` is outside the
  convex hull of the interlacing polynomials of the minimal polynomial `f`, then
  `n / d - Es n μ` has order exactly `n / log n`; there is a version for integer matrices.
* `interlacers_cosNum_of_squarefree`, `deficit_cosNum_isTheta`, `Es_cos_21`: the numbers
  `2 cos (2π / Q)`.
* `bukh_question`, `infinite_deficit_isTheta_log`: a gap larger than every multiple of `√n`.
* `deficit_lower_sqrt`, `deficit_isTheta_sqrt`: the trace obstruction of order `√n`.
* `representable_of_deg_two`, `deficit_bounded`, `deficit_isTheta_of_deg_two`: the quadratic case.
* `rank_one_correction`, `rounding_isLittleO`: the two lemmas of the written proofs, on rank-one
  corrections of rational matrices and on rounding the diagonal.

The matrices are built from a positive definite trace form on four copies of `ℤ[x] / (f)`. After
adding a coordinate of norm `-1` the resulting odd unimodular lattice has a standard basis
(`BukhGraphMultiplicity.lorentz`), and the matrix is read off from the positive coordinates. This
replaces the use of `rank_one_correction` in the written proof.
-/

namespace BukhGraphMultiplicity

open Filter Asymptotics

/-- The square root has smaller order than `n / log n`. -/
theorem sqrt_isLittleO_div_log :
    (fun n : ℕ => √(n : ℝ)) =o[atTop] fun n : ℕ => (n : ℝ) / Real.log n := by
  have h1 : (fun n : ℕ => Real.log n) =o[atTop] fun n : ℕ => √(n : ℝ) := by
    have := (isLittleO_log_rpow_atTop (r := 1 / 2) (by norm_num)).comp_tendsto
      tendsto_natCast_atTop_atTop
    simpa [Function.comp_def, Real.sqrt_eq_rpow] using this
  have h2 := (isBigO_refl (fun n : ℕ => √(n : ℝ) / Real.log n) atTop).mul_isLittleO h1
  refine h2.congr' ?_ ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    have : Real.log n ≠ 0 := (Real.log_pos (by exact_mod_cast hn)).ne'
    field_simp
  · filter_upwards with n
    rw [div_mul_eq_mul_div, Real.mul_self_sqrt (Nat.cast_nonneg n)]

/-- **Bukh's question on the second term**, answered positively and with every constant. For
`μ = 2 cos (2π / 21)`, of degree six, and every real `C`, all large `n` satisfy
`E_s(n, μ) ≤ n / d - C √n`. -/
theorem bukh_question : ∃ μ : ℝ, TotallyRealInt μ ∧ 1 < deg μ ∧
    ∀ C : ℝ, ∀ᶠ n : ℕ in atTop, (Es n μ : ℝ) ≤ n / deg μ - C * √n := by
  have h := totallyRealInt_cosNum (Q := 21) (by norm_num)
  have h1 := sqrt_isLittleO_div_log.trans_isBigO (deficit_isTheta_log_of_empty h
    (interlacers_cosNum_eq_empty (p := 3) (q := 7) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) le_rfl (by norm_num) (by norm_num) (by norm_num))).2
  refine ⟨cosNum 21, h, by rw [deg_cosNum_21]; norm_num, fun C => ?_⟩
  have h2 := (isLittleO_iff.1 h1) (show (0 : ℝ) < (|C| + 1)⁻¹ by positivity)
  filter_upwards [h2] with n hn
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (deficit_nonneg h n),
    inv_mul_eq_div, le_div_iff₀ (by positivity)] at hn
  have h3 : C * √(n : ℝ) ≤ √(n : ℝ) * (|C| + 1) := by
    nlinarith [le_abs_self C, Real.sqrt_nonneg (n : ℝ)]
  have h4 := h3.trans hn
  unfold deficit at h4
  linarith

/-- A number whose deficit has order `n / log n` is not representable. -/
theorem not_representable_of_isTheta_log {μ : ℝ} (h : TotallyRealInt μ)
    (hμ : deficit μ =Θ[atTop] fun n : ℕ => (n : ℝ) / Real.log n) : ¬ Representable μ := by
  intro hrep
  obtain ⟨C, hC, hCn⟩ := deficit_upper_sqrt h hrep
  have h1 : deficit μ =O[atTop] fun n : ℕ => √(n : ℝ) :=
    IsBigO.of_bound C (Eventually.of_forall fun n => by
      rw [Real.norm_of_nonneg (deficit_nonneg h n), Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      exact hCn n)
  have h2 := (hμ.2.trans h1).trans_isLittleO sqrt_isLittleO_div_log
  have h3 := isLittleO_irrefl' (f' := fun n : ℕ => (n : ℝ) / Real.log n) (l := atTop) ?_
  · exact h3 h2
  · refine Eventually.frequently ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    have : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
    have h4 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    exact norm_ne_zero_iff.2 (div_pos h4 this).ne'

/-- Infinitely many totally real algebraic integers have deficit of order exactly `n / log n`. -/
theorem infinite_deficit_isTheta_log : {μ : ℝ | TotallyRealInt μ ∧
    deficit μ =Θ[atTop] fun n : ℕ => (n : ℝ) / Real.log n}.Infinite := by
  have hinj : Set.InjOn (fun Q : ℕ => cosNum Q) {Q | 2 ≤ Q} := by
    intro a ha b hb hab
    have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
    have hb' : (2 : ℝ) ≤ b := by exact_mod_cast hb
    have hpi := Real.pi_pos
    have key : ∀ x : ℝ, 2 ≤ x → 2 * Real.pi / x ∈ Set.Icc 0 Real.pi := fun x hx =>
      ⟨by positivity, by rw [div_le_iff₀ (by linarith)]; nlinarith⟩
    have h1 := Real.injOn_cos (key a ha') (key b hb') (mul_left_cancel₀ two_ne_zero hab)
    rw [div_eq_div_iff (by linarith) (by linarith)] at h1
    have h2 : (b : ℝ) = a := mul_left_cancel₀ (by positivity) h1
    exact_mod_cast h2.symm
  have hinf : {Q : ℕ | ∃ n : ℕ, Q = 21 * (n + 1)}.Infinite :=
    Set.infinite_of_injective_forall_mem (f := fun n : ℕ => 21 * (n + 1))
      (fun a b h => by simpa using h) fun n => ⟨n, rfl⟩
  refine (hinf.image (hinj.mono ?_)).mono ?_
  · rintro _ ⟨n, rfl⟩
    show 2 ≤ 21 * (n + 1)
    omega
  · rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    have h := totallyRealInt_cosNum (Q := 21 * (n + 1)) (by omega)
    exact ⟨h, deficit_isTheta_log_of_empty h (interlacers_cosNum_eq_empty (p := 3) (q := 7)
      (by omega) (by norm_num) (by norm_num) (by norm_num) le_rfl (by norm_num)
      (Dvd.intro (7 * (n + 1)) (by ring)) (Dvd.intro (3 * (n + 1)) (by ring)))⟩

end BukhGraphMultiplicity
