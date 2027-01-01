import Conjectures.BerndtssonZeros.Power
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# The counterexample as a series of Laplace transforms

The functional `L φ = ∑ⱼ e^(-Nⱼ) ∫ cos(ξⱼ θ) φ(e^(-θ²-dⱼ), e^(-2(2-θ))) dθ` on `C([0,1]²)`, and the
main estimate: after a normalisation, its transform at `(z, z v)` is close to `cos (ξⱼ v)`.
-/

open MeasureTheory Set Filter Topology unitInterval

namespace BerndtssonZeros

/-- The constants of the construction. -/
structure Par where
  η : ℝ
  κ : ℕ → ℝ
  d : ℕ → ℝ
  R : ℕ → ℕ
  N : ℕ → ℝ
  η_pos : 0 < η
  η_le : η ≤ 1 / 4
  κ_pos : ∀ j, 0 < κ j
  κ_le : ∀ j, κ j ≤ η
  d_nonneg : ∀ j, 0 ≤ d j
  N_nonneg : ∀ j, 0 ≤ N j
  d_lt : ∀ i j, i < j → κ j ^ 2 ≤ d i - d j
  big : ∀ j, N j + j + 7 ≤ 3 / 4 * κ j ^ 2 * R j
  N_gt : ∀ i j, j < i → N j + κ j ^ 2 * R j + 2 * d j * R j + i + 7 ≤ N i
  ξ_big : ∀ j, 8 * Real.pi / η ≤ κ j * R j

lemma hasSum_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℕ → E →L[ℂ] ℂ}
    {g : E →L[ℂ] ℂ} (h : HasSum f g) (x : E) : HasSum (fun j => f j x) (g x) :=
  h.mapL (ContinuousLinearMap.apply ℂ ℂ x)

lemma summable_ops {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : ℕ → E →L[ℂ] ℂ}
    (hf : ∀ j, ‖f j‖ ≤ 2) {a : ℕ → ℝ} (h0 : ∀ j, 0 ≤ a j) (ha : ∀ j, a j ≤ (1 / 2) ^ j) :
    Summable fun j => ((a j : ℝ) : ℂ) • f j := by
  refine Summable.of_norm_bounded (g := fun j => (1 / 2 : ℝ) ^ j * 2)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right 2) fun j => ?_
  rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (h0 j)]
  exact mul_le_mul (ha j) (hf j) (norm_nonneg _) (by positivity)

namespace Par

variable (q : Par)

/-- The frequency `κⱼ Rⱼ`. -/
def ξ (j : ℕ) : ℝ := q.κ j * q.R j

lemma ξ_ge (j : ℕ) : 96 ≤ q.ξ j := by
  refine le_trans ?_ (q.ξ_big j)
  rw [le_div_iff₀ q.η_pos]
  nlinarith [Real.pi_gt_three, q.η_le]

lemma R_pos (j : ℕ) : (0 : ℝ) < q.R j := by
  have h1 := q.ξ_ge j
  have h2 := q.κ_pos j
  rw [ξ] at h1
  by_contra h
  nlinarith

lemma exp_N_le (j : ℕ) : Real.exp (-q.N j) ≤ (1 / 2) ^ j := by
  have h : (j : ℝ) ≤ q.N j := by
    rcases Nat.eq_zero_or_pos j with h | h
    · subst h; simpa using q.N_nonneg 0
    · have := q.N_gt j 0 h
      have h1 := q.N_nonneg 0; have h2 := q.d_nonneg 0
      have h3 := q.R_pos 0
      have : 0 ≤ q.κ 0 ^ 2 * q.R 0 := by positivity
      have : 0 ≤ 2 * q.d 0 * q.R 0 := by positivity
      linarith
  calc Real.exp (-q.N j) ≤ Real.exp (-(j:ℝ)) := Real.exp_le_exp.2 (by linarith)
    _ = (Real.exp (-1)) ^ j := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ (1 / 2) ^ j := by
        gcongr
        have := Real.exp_neg_one_lt_d9; linarith

/-- The curve in the unit square. -/
noncomputable def crv (d θ : ℝ) : I × I :=
  (projIcc 0 1 zero_le_one (Real.exp (-θ ^ 2 - d)), projIcc 0 1 zero_le_one (Real.exp (-2 * (2 - θ))))

lemma continuous_crv (d : ℝ) : Continuous (crv d) :=
  (continuous_projIcc.comp (by fun_prop)).prodMk (continuous_projIcc.comp (by fun_prop))

/-- One term of the functional. -/
noncomputable def T (j : ℕ) : C(I × I, ℂ) →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun φ => ∫ θ in (1 - 3 * q.η)..(1 + 3 * q.η),
        ((Real.cos (q.ξ j * θ) : ℝ) : ℂ) * φ (crv (q.d j) θ)
      map_add' := fun φ ψ => by
        have c := continuous_crv (q.d j)
        rw [← intervalIntegral.integral_add
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (Continuous.intervalIntegrable (by fun_prop) _ _)]
        congr 1; ext θ; simp [mul_add]
      map_smul' := fun a φ => by
        rw [RingHom.id_apply, smul_eq_mul, ← intervalIntegral.integral_const_mul]
        congr 1; ext θ; simp; ring } 2 fun φ => by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ‖φ‖) fun θ _ => ?_).trans ?_
    · rw [norm_mul, Complex.norm_real]
      have := Real.abs_cos_le_one (q.ξ j * θ)
      have h2 := φ.norm_coe_le_norm (crv (q.d j) θ)
      rw [Real.norm_eq_abs]
      nlinarith [norm_nonneg (φ (crv (q.d j) θ)), abs_nonneg (Real.cos (q.ξ j * θ))]
    · rw [show 1 + 3 * q.η - (1 - 3 * q.η) = 6 * q.η by ring, abs_of_pos (by linarith [q.η_pos]),
        mul_comm]
      have := q.η_le
      gcongr; linarith

lemma T_apply (j : ℕ) (φ : C(I × I, ℂ)) : q.T j φ = ∫ θ in (1 - 3 * q.η)..(1 + 3 * q.η),
    ((Real.cos (q.ξ j * θ) : ℝ) : ℂ) * φ (crv (q.d j) θ) := rfl

lemma summable_T : Summable fun j => ((Real.exp (-q.N j) : ℝ) : ℂ) • q.T j :=
  summable_ops (fun _ => LinearMap.mkContinuous_norm_le _ two_pos.le _)
    (fun _ => (Real.exp_pos _).le) q.exp_N_le

/-- The functional. -/
noncomputable def L : C(I × I, ℂ) →L[ℂ] ℂ := ∑' j, ((Real.exp (-q.N j) : ℝ) : ℂ) • q.T j

lemma hasSum_L (φ : C(I × I, ℂ)) :
    HasSum (fun j => ((Real.exp (-q.N j) : ℝ) : ℂ) * q.T j φ) (q.L φ) := by
  exact hasSum_apply q.summable_T.hasSum φ

/-- The transform is real on real points. -/
lemma L_real {φ : C(I × I, ℂ)} (h : ∀ p, (φ p).im = 0) : (q.L φ).im = 0 := by
  have h2 : ∀ j, (((Real.exp (-q.N j) : ℝ) : ℂ) * q.T j φ).im = 0 := fun j => by
    have : q.T j φ = ((∫ θ in (1 - 3 * q.η)..(1 + 3 * q.η),
        Real.cos (q.ξ j * θ) * (φ (crv (q.d j) θ)).re : ℝ) : ℂ) := by
      rw [T_apply, ← intervalIntegral.integral_ofReal]
      congr 1; ext θ
      rw [Complex.ofReal_mul]; congr 1
      exact Complex.ext rfl (by simp [h])
    rw [this, ← Complex.ofReal_mul, Complex.ofReal_im]
  have := Complex.hasSum_im (q.hasSum_L φ)
  simp only [h2] at this
  exact this.unique hasSum_zero

lemma crv_mn {j : ℕ} {θ : ℝ} (hθ : θ ≤ 2) {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) :
    mn z w (crv (q.d j) θ) = Complex.exp (-(θ ^ 2 + q.d j) * z - 2 * (2 - θ) * w) := by
  have e1 : ∀ a : ℝ, a ≤ 0 → ∀ u : ℂ,
      (((projIcc 0 1 zero_le_one (Real.exp a) : I) : ℝ) : ℂ) ^ u = Complex.exp (a * u) := by
    intro a ha u
    rw [projIcc_of_mem zero_le_one ⟨(Real.exp_pos a).le, Real.exp_le_one_iff.2 ha⟩]
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos a).ne'),
      ← Complex.ofReal_log (Real.exp_pos a).le, Real.log_exp]
  rw [mn_apply hz hw, crv]
  dsimp only
  rw [e1 _ (by nlinarith [q.d_nonneg j, sq_nonneg θ]), e1 _ (by linarith), ← Complex.exp_add]
  congr 1; push_cast; ring

end Par

end BerndtssonZeros
