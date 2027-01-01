import Conjectures.BerndtssonZeros.Jensen
import Conjectures.BerndtssonZeros.Local
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Lelong's lower bound

The Riesz measure of `log |F|` gives mass at least `c r²ⁿ⁻²` to a ball of radius `r` around a zero
of `F`, with a constant that depends only on `n`.
-/

open MeasureTheory Set Filter Metric Topology
open scoped ContDiff
open Real (circleAverage)

namespace BerndtssonZeros

variable {n : ℕ}

/-- The square of the Euclidean length in `ℂⁿ`. -/
noncomputable def sq (z : Fin n → ℂ) : ℝ := ∑ i, ‖z i‖ ^ 2

lemma sq_eq (z : Fin n → ℂ) : sq z = ∑ i, ((z i).re ^ 2 + (z i).im ^ 2) :=
  Finset.sum_congr rfl fun i _ => by rw [Complex.sq_norm, Complex.normSq_apply]; ring

lemma sq_nonneg' (z : Fin n → ℂ) : 0 ≤ sq z := Finset.sum_nonneg fun _ _ => by positivity

lemma sq_smul (s : ℝ) (z : Fin n → ℂ) : sq (s • z) = s ^ 2 * sq z := by
  simp [sq, mul_pow, Finset.mul_sum]

lemma sq_rot {c : ℂ} (hc : ‖c‖ = 1) (z : Fin n → ℂ) : sq (c • z) = sq z := by
  simp [sq, hc]

lemma contDiff_sq : ContDiff ℝ ∞ (sq : (Fin n → ℂ) → ℝ) := by
  have h1 : ∀ i, ContDiff ℝ ∞ fun z : Fin n → ℂ => (z i).re := fun i =>
    (contDiff_pi.1 (contDiff_reV (n := n) (m := ⊤))) i
  have h2 : ∀ i, ContDiff ℝ ∞ fun z : Fin n → ℂ => (z i).im := fun i =>
    (contDiff_pi.1 (contDiff_imV (n := n) (m := ⊤))) i
  have : (sq : (Fin n → ℂ) → ℝ) = fun z => ∑ i, ((z i).re ^ 2 + (z i).im ^ 2) := funext sq_eq
  rw [this]
  exact ContDiff.sum fun i _ => ((h1 i).pow 2).add ((h2 i).pow 2)

lemma continuous_sq : Continuous (sq : (Fin n → ℂ) → ℝ) := contDiff_sq.continuous

lemma norm_sq_le (z : Fin n → ℂ) : ‖z‖ ≤ √(sq z) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => ?_
  rw [← Real.sqrt_sq (norm_nonneg (z i))]
  exact Real.sqrt_le_sqrt (Finset.single_le_sum (f := fun i => ‖z i‖ ^ 2)
    (fun _ _ => by positivity) (Finset.mem_univ i))

/-- The profile, a smooth nonincreasing function that vanishes on `[1, ∞)`. -/
noncomputable def qf (r : ℝ) : ℝ := expNegInvGlue (1 - r)

lemma contDiff_qf : ContDiff ℝ ∞ qf := expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id)

lemma qf_zero {r : ℝ} (h : 1 ≤ r) : qf r = 0 := expNegInvGlue.zero_of_nonpos (by linarith)
lemma qf_nonneg (r : ℝ) : 0 ≤ qf r := expNegInvGlue.nonneg _
lemma qf_pos : 0 < qf 0 := expNegInvGlue.pos_of_pos (by norm_num)
lemma qf_anti : Antitone qf := fun a b h => expNegInvGlue.monotone (by linarith)

lemma d1_qf : ContDiff ℝ 1 (deriv qf) := by
  have := contDiff_succ_iff_deriv.1 (show ContDiff ℝ (1 + 1) qf by
    norm_num; exact contDiff_qf.of_le two_le_infty)
  exact this.2.2

lemma hasDeriv_qf (r : ℝ) : HasDerivAt qf (deriv qf r) r :=
  (contDiff_qf.differentiable (by simp) r).hasDerivAt
lemma hasDeriv2_qf (r : ℝ) : HasDerivAt (deriv qf) (deriv (deriv qf) r) r :=
  (d1_qf.differentiable one_ne_zero r).hasDerivAt
lemma cont_d2 : Continuous (deriv (deriv qf)) := d1_qf.continuous_deriv le_rfl

lemma dqf_nonpos (r : ℝ) : deriv qf r ≤ 0 := qf_anti.deriv_nonpos

lemma dqf_zero {r : ℝ} (h : 1 < r) : deriv qf r = 0 := by
  have : qf =ᶠ[𝓝 r] fun _ => 0 := by
    filter_upwards [lt_mem_nhds h] with s hs using qf_zero hs.le
  rw [this.deriv_eq]; simp

lemma second_quad (A b : ℝ) : deriv (deriv fun t : ℝ => qf (A + 2 * b * t + t ^ 2)) 0 =
    2 * deriv qf A + 4 * b ^ 2 * deriv (deriv qf) A := by
  have h : ∀ t : ℝ, HasDerivAt (fun t : ℝ => A + 2 * b * t + t ^ 2) (2 * b + 2 * t) t := fun t => by
    have h1 := ((hasDerivAt_id t).const_mul (2 * b)).const_add A
    have h2 := (hasDerivAt_pow 2 t)
    exact (h1.add h2).congr_deriv (by simp)
  have e : deriv (fun t : ℝ => qf (A + 2 * b * t + t ^ 2)) =
      fun t => deriv qf (A + 2 * b * t + t ^ 2) * (2 * b + 2 * t) := by
    ext1 t; exact ((hasDeriv_qf _).comp t (h t)).deriv
  rw [e]
  have h3 : HasDerivAt (fun t : ℝ => 2 * b + 2 * t) 2 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).const_mul 2).const_add (2 * b)
  have := ((hasDeriv2_qf _).comp (0:ℝ) (h 0)).mul h3
  have e2 := this.deriv
  simp only [Function.comp_def] at e2
  refine Eq.trans e2 ?_
  simp; ring

lemma lap_radial (z : Fin n → ℂ) : lap (fun z => qf (sq z)) z =
    4 * n * deriv qf (sq z) + 4 * sq z * deriv (deriv qf) (sq z) := by
  classical
  have hc : ContDiff ℝ 2 fun z : Fin n → ℂ => qf (sq z) :=
    (contDiff_qf.comp contDiff_sq).of_le two_le_infty
  have key : ∀ i, levi (fun z => qf (sq z)) z (Pi.single i 1) =
      4 * deriv qf (sq z) + 4 * ‖z i‖ ^ 2 * deriv (deriv qf) (sq z) := fun i => by
    have e : ∀ (c : ℂ) (t : ℝ), sq (z + t • (c • Pi.single i (1:ℂ) : Fin n → ℂ)) =
        sq z + (‖z i + t * c‖ ^ 2 - ‖z i‖ ^ 2) := fun c t => by
      rw [sq, sq, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
        ← Finset.add_sum_erase (a := i) _ (fun i => ‖z i‖ ^ 2) (Finset.mem_univ i)]
      have : ∑ x ∈ Finset.univ.erase i, ‖(z + t • (c • Pi.single i (1:ℂ) : Fin n → ℂ)) x‖ ^ 2 =
          ∑ x ∈ Finset.univ.erase i, ‖z x‖ ^ 2 := Finset.sum_congr rfl fun j hj => by
        simp [Finset.ne_of_mem_erase hj]
      rw [this]; simp; ring
    have e1 : ∀ t : ℝ, qf (sq (z + t • (Pi.single i 1 : Fin n → ℂ))) =
        qf (sq z + 2 * (z i).re * t + t ^ 2) := fun t => by
      have := e 1 t
      rw [one_smul] at this
      rw [this, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      congr 1; simp; ring
    have e2 : ∀ t : ℝ, qf (sq (z + t • (Complex.I • Pi.single i 1 : Fin n → ℂ))) =
        qf (sq z + 2 * (z i).im * t + t ^ 2) := fun t => by
      rw [e Complex.I t, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      congr 1; simp; ring
    rw [levi, ← second_line hc, ← second_line hc]
    simp_rw [e1, e2]
    rw [second_quad, second_quad, Complex.sq_norm, Complex.normSq_apply]; ring
  rw [lap, Finset.sum_congr rfl fun i _ => key i, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← sq]; ring

/-- The normalised kernels. -/
noncomputable def kr (a : Fin n → ℂ) (s : ℝ) (z : Fin n → ℂ) : ℝ :=
  -(s ^ (2 * n))⁻¹ * deriv qf (sq (s⁻¹ • (z + a)))

/-- The potentials of the derivatives of the kernels. -/
noncomputable def kp (a : Fin n → ℂ) (s : ℝ) (z : Fin n → ℂ) : ℝ :=
  (s / 2 * (s ^ (2 * n))⁻¹) * qf (sq (s⁻¹ • (z + a)))

lemma kp_smooth (a : Fin n → ℂ) (s : ℝ) : ContDiff ℝ ∞ (kp a s) :=
  contDiff_const.mul (contDiff_qf.comp (contDiff_sq.comp
    ((contDiff_id.add contDiff_const).const_smul s⁻¹)))

lemma lap_const_mul {f : (Fin n → ℂ) → ℝ} (hf : ContDiff ℝ 2 f) (c : ℝ) (z : Fin n → ℂ) :
    lap (fun z => c * f z) z = c * lap f z := by
  have : ∀ w, fderiv ℝ (fderiv ℝ fun z => c * f z) z w w = c * fderiv ℝ (fderiv ℝ f) z w w :=
    fun w => by
      rw [← second_line hf, ← second_line (contDiff_const.mul hf)]
      have h1 : (deriv fun t : ℝ => c * f (z + t • w)) = fun t => c * deriv (fun t : ℝ => f (z + t • w)) t := by
        ext t; rw [deriv_const_mul_field]
      rw [h1, deriv_const_mul_field]
  simp only [lap, levi, this, Finset.mul_sum, mul_add]

lemma lap_kp (a : Fin n → ℂ) (s : ℝ) (z : Fin n → ℂ) : lap (kp a s) z =
    (s / 2 * (s ^ (2 * n))⁻¹) * (s⁻¹ ^ 2 * (4 * n * deriv qf (sq (s⁻¹ • (z + a))) +
      4 * sq (s⁻¹ • (z + a)) * deriv (deriv qf) (sq (s⁻¹ • (z + a))))) := by
  have hc : ContDiff ℝ 2 fun z : Fin n → ℂ => qf (sq z) :=
    (contDiff_qf.comp contDiff_sq).of_le two_le_infty
  have h2 : ContDiff ℝ 2 fun z : Fin n → ℂ => qf (sq (s⁻¹ • (z + a))) :=
    hc.comp ((contDiff_id.add contDiff_const).const_smul s⁻¹)
  rw [← lap_radial, ← lap_affine hc]
  exact lap_const_mul h2 _ z

lemma hasDerivAt_kr (a z : Fin n → ℂ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s => kr a s z) (lap (kp a s) z) s := by
  have e : ∀ s : ℝ, kr a s z = -(s ^ (2 * n))⁻¹ * deriv qf (s⁻¹ ^ 2 * sq (z + a)) := fun s => by
    rw [kr, sq_smul]
  simp_rw [e]
  have h1 : HasDerivAt (fun s : ℝ => s⁻¹ ^ 2 * sq (z + a)) (-2 * s⁻¹ ^ 3 * sq (z + a)) s := by
    have := ((hasDerivAt_inv hs.ne').pow 2).mul_const (sq (z + a))
    convert this using 1; simp; field_simp; simp
  have h2 : HasDerivAt (fun s : ℝ => -(s ^ (2 * n))⁻¹) (2 * n * (s ^ (2 * n))⁻¹ * s⁻¹) s := by
    have := ((hasDerivAt_pow (2 * n) s).inv (pow_pos hs _).ne').neg
    convert this using 1
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp
    obtain ⟨j, hj⟩ : ∃ j, 2 * n = j + 1 := ⟨2 * n - 1, by omega⟩
    have hj' : (2 * n : ℝ) = j + 1 := by exact_mod_cast hj
    rw [hj, hj', Nat.add_sub_cancel]; push_cast; field_simp; ring
  have := h2.mul ((hasDeriv2_qf _).comp s h1)
  refine this.congr_deriv ?_
  rw [lap_kp, sq_smul]
  simp only [Function.comp]
  field_simp; ring

/-- Differentiation of the weighted integral. -/
lemma hasDerivAt_weighted {U : (Fin n → ℂ) → ℝ} {B : Set (Fin n → ℂ)} (hB : IsCompact B)
    (hU : Integrable U) (hUB : ∀ z, z ∉ B → U z = 0) (a : Fin n → ℂ) {s : ℝ} (hs : 0 < s) :
    HasDerivAt (fun s => ∫ z, U z * kr a s z) (∫ z, U z * lap (kp a s) z) s := by
  have cr : ∀ s, Continuous (kr a s) := fun s => by
    have := d1_qf.continuous; have := continuous_sq (n := n)
    unfold kr; fun_prop
  have cl : ∀ s, Continuous (lap (kp a s)) := fun s =>
    continuous_lap ((kp_smooth a s).of_le two_le_infty)
  have iK : ∀ g : (Fin n → ℂ) → ℝ, Continuous g → Integrable fun z => U z * g z := fun g hg => by
    have : IntegrableOn (fun z => U z * g z) B := hU.integrableOn.mul_continuousOn hg.continuousOn hB
    rwa [integrableOn_iff_integrable_of_support_subset] at this
    intro z hz
    by_contra h'; exact hz (by simp [hUB z h'])
  have cj : ContinuousOn (fun p : ℝ × (Fin n → ℂ) => lap (kp a p.1) p.2)
      (Icc (s / 2) (3 * s / 2) ×ˢ B) := by
    simp_rw [lap_kp]
    have i : ContinuousOn (fun p : ℝ × (Fin n → ℂ) => p.1⁻¹) (Icc (s / 2) (3 * s / 2) ×ˢ B) :=
      continuousOn_fst.inv₀ fun p hp => by linarith [hp.1.1]
    have i2 : ContinuousOn (fun p : ℝ × (Fin n → ℂ) => (p.1 ^ (2 * n))⁻¹)
        (Icc (s / 2) (3 * s / 2) ×ˢ B) := (continuousOn_fst.pow _).inv₀ fun p hp =>
      pow_ne_zero _ (by linarith [hp.1.1])
    have i3 : ContinuousOn (fun p : ℝ × (Fin n → ℂ) => sq (p.1⁻¹ • (p.2 + a)))
        (Icc (s / 2) (3 * s / 2) ×ˢ B) := continuous_sq.comp_continuousOn
      (i.smul (continuousOn_snd.add continuousOn_const))
    have i4 := d1_qf.continuous.comp_continuousOn i3
    have i5 := cont_d2.comp_continuousOn i3
    exact ((continuousOn_fst.div_const 2).mul i2).mul ((i.pow 2).mul
      ((continuousOn_const.mul i4).add ((continuousOn_const.mul i3).mul i5)))
  obtain ⟨S, hS⟩ := (isCompact_Icc.prod hB).exists_bound_of_continuousOn cj
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (bound := fun z => |U z| * S)
    (Ioo_mem_nhds (show s / 2 < s by linarith) (show s < 3 * s / 2 by linarith))
    (Eventually.of_forall fun s => (iK _ (cr s)).aestronglyMeasurable) (iK _ (cr s))
    (F' := fun s z => U z * lap (kp a s) z) (iK _ (cl s)).aestronglyMeasurable
    (Eventually.of_forall fun z r hr => ?_) (hU.abs.mul_const S)
    (Eventually.of_forall fun z r hr => ?_)).2
  · by_cases hz : z ∈ B
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (hS (r, z) ⟨⟨hr.1.le, hr.2.le⟩, hz⟩) (norm_nonneg _)
    · simp [hUB z hz]
  · exact (hasDerivAt_kr a z (by linarith [hr.1])).const_mul (U z)

/-- Averages over rotations. -/
lemma rotation_average {g : (Fin n → ℂ) → ℝ} (hg : Measurable g) (hi : Integrable g) :
    Integrable (fun w => circleAverage (fun ζ => g (ζ • w)) 0 1) ∧
      ∫ w, circleAverage (fun ζ => g (ζ • w)) 0 1 = ∫ w, g w := by
  have hc : ∀ θ : ℝ, ‖circleMap 0 1 θ‖ = 1 := fun θ => by simp
  have mp := fun θ => rotation_measurePreserving (μ := (volume : Measure (Fin n → ℂ))) (hc θ)
  have hm : Measurable fun p : ℝ × (Fin n → ℂ) => g (circleMap 0 1 p.1 • p.2) :=
    hg.comp ((((continuous_circleMap 0 1).comp continuous_fst).smul continuous_snd).measurable)
  have i1 : ∀ θ, Integrable fun w => g (circleMap 0 1 θ • w) := fun θ =>
    (mp θ).integrable_comp_of_integrable hi
  have e1 : ∀ (h : (Fin n → ℂ) → ℝ), AEStronglyMeasurable h volume → ∀ θ,
      ∫ w, h (circleMap 0 1 θ • w) = ∫ w, h w := fun h hh θ => by
    have := integral_map (μ := volume) (mp θ).measurable.aemeasurable (f := h)
      (by rw [(mp θ).map_eq]; exact hh)
    rw [(mp θ).map_eq] at this; exact this.symm
  have iP : Integrable (fun p : ℝ × (Fin n → ℂ) => g (circleMap 0 1 p.1 • p.2))
      ((volume.restrict (Ioc 0 (2 * Real.pi))).prod volume) := by
    rw [integrable_prod_iff hm.aestronglyMeasurable]
    refine ⟨Eventually.of_forall i1, ?_⟩
    have : (fun θ : ℝ => ∫ w, ‖g (circleMap 0 1 θ • w)‖) = fun _ => ∫ w, ‖g w‖ := by
      ext θ; exact e1 (fun w => ‖g w‖) hg.norm.aestronglyMeasurable θ
    rw [this]; exact integrableOn_const measure_Ioc_lt_top.ne
  have e2 : ∀ w, circleAverage (fun ζ => g (ζ • w)) 0 1 =
      (2 * Real.pi)⁻¹ * ∫ θ in Ioc 0 (2 * Real.pi), g (circleMap 0 1 θ • w) := fun w => by
    rw [circleAverage, smul_eq_mul, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  simp_rw [e2]
  refine ⟨iP.integral_prod_right.const_mul _, ?_⟩
  rw [integral_const_mul, ← integral_integral_swap iP]
  simp_rw [e1 g hg.aestronglyMeasurable]
  rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Ioc,
    sub_zero, ENNReal.toReal_ofReal (by positivity), ← mul_assoc,
    inv_mul_cancel₀ Real.two_pi_pos.ne', one_mul]

/-- The mass of the kernel. -/
noncomputable def kmass (n : ℕ) : ℝ := ∫ w : Fin n → ℂ, -deriv qf (sq w)

lemma isCompact_sq_le (a : Fin n → ℂ) (r : ℝ) : IsCompact {z | sq (z - a) ≤ r} := by
  have c := continuous_sq (n := n)
  refine (isCompact_closedBall a √r).of_isClosed_subset (isClosed_le (by fun_prop) continuous_const)
    fun z hz => ?_
  rw [mem_closedBall, dist_eq_norm]
  exact (norm_sq_le _).trans (Real.sqrt_le_sqrt hz)

lemma kmass_pos (hn : 1 ≤ n) : 0 < kmass n := by
  have c : Continuous fun w : Fin n → ℂ => -deriv qf (sq w) := by
    have := d1_qf.continuous; have := continuous_sq (n := n); fun_prop
  have hc : HasCompactSupport fun w : Fin n → ℂ => -deriv qf (sq w) :=
    HasCompactSupport.intro (isCompact_sq_le 0 1) fun w hw => by
      simp only [sub_zero, mem_ofPred_eq, not_le] at hw
      rw [dqf_zero hw, neg_zero]
  obtain ⟨r, hr, hr'⟩ : ∃ r ∈ Ioo (0:ℝ) 1, deriv qf r = (qf 1 - qf 0) / (1 - 0) :=
    exists_deriv_eq_slope qf one_pos contDiff_qf.continuous.continuousOn
      fun x _ => (hasDeriv_qf x).differentiableAt.differentiableWithinAt
  have hne : deriv qf r ≠ 0 := by
    rw [hr', qf_zero le_rfl]; have := qf_pos; norm_num; exact this.ne'
  let i0 : Fin n := ⟨0, hn⟩
  refine c.integral_pos_of_hasCompactSupport_nonneg_nonzero hc
    (fun w => neg_nonneg.2 (dqf_nonpos _)) (x := Pi.single i0 ((√r : ℝ) : ℂ)) ?_
  have : sq (Pi.single i0 ((√r : ℝ) : ℂ) : Fin n → ℂ) = r := by
    rw [sq, Finset.sum_eq_single i0 (fun j _ hj => by simp [hj]) (by simp)]
    simp [abs_of_nonneg (Real.sqrt_nonneg r), Real.sq_sqrt hr.1.le]
  rw [this]; exact neg_ne_zero.2 hne

/-- **Lelong's lower bound** for the zero set of an analytic function. -/
theorem lelong (n : ℕ) : ∃ c > 0, ∀ (F : (Fin n → ℂ) → ℂ) (Ω : Set (Fin n → ℂ))
    (μ : Measure (Fin n → ℂ)) (a : Fin n → ℂ) (ρ : ℝ), IsOpen Ω → IsPreconnected Ω →
    DifferentiableOn ℂ F Ω → (∃ z ∈ Ω, F z ≠ 0) → IsRieszMeasure (logAbs F) Ω μ → 0 < ρ →
    {z | sq (z - a) ≤ (2 * ρ) ^ 2} ⊆ Ω → F a = 0 →
      c * ρ ^ (2 * n) / ρ ^ 2 ≤ μ.real {z | sq (z - a) ≤ (2 * ρ) ^ 2} := by
  classical
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    refine ⟨1, one_pos, fun F Ω μ a ρ _ _ _ ⟨z, _, hz⟩ _ _ _ ha => absurd ha ?_⟩
    rwa [Subsingleton.elim a z]
  have hk := kmass_pos hn
  have hq := qf_pos
  have l2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨Real.log 2 * kmass n / qf 0, by positivity,
    fun F Ω μ a ρ hΩ hpre hF hne hμ hρ hBΩ ha => ?_⟩
  set B := {z : Fin n → ℂ | sq (z - a) ≤ (2 * ρ) ^ 2} with hBdef
  have hB : IsCompact B := isCompact_sq_le a _
  have hBm := hB.measurableSet
  set L : (Fin n → ℂ) → ℝ := fun z => Real.log ‖F z‖ with hL
  set U : (Fin n → ℂ) → ℝ := B.indicator L with hU
  have hUm : Measurable U := by
    have c1 : ContinuousOn F B := hF.continuousOn.mono hBΩ
    have h1 : Measurable (B.indicator F) := by
      rw [← piecewise_eq_indicator]
      exact c1.measurable_piecewise continuousOn_const hBm
    have h2 : U = fun z => Real.log ‖B.indicator F z‖ := by
      ext z; by_cases hz : z ∈ B <;> simp [hU, hL, hz]
    rw [h2]; exact Real.measurable_log.comp h1.norm
  have hUi : Integrable U := by
    rw [hU, integrable_indicator_iff hBm]
    have := hμ.locallyIntegrable.integrableOn_compact_subset hBΩ hB
    simpa only [logAbs_toReal] using this
  have hUB : ∀ z, z ∉ B → U z = 0 := fun z hz => indicator_of_notMem hz _
  set b := -a with hb
  have hzb : ∀ z, z + b = z - a := fun z => (sub_eq_add_neg z a).symm
  set G : ℝ → ℝ := fun s => ∫ z, U z * kr b s z with hG
  have hd : ∀ s, 0 < s → HasDerivAt G (∫ z, U z * lap (kp b s) z) s := fun s hs =>
    hasDerivAt_weighted hB hUi hUB b hs
  -- the derivative is an integral against the Riesz measure
  have hder : ∀ s ∈ Ioo ρ (2 * ρ), ∫ z, U z * lap (kp b s) z ≤
      ρ * (ρ ^ (2 * n))⁻¹ * qf 0 * μ.real B := fun s hs => by
    have hs0 : 0 < s := hρ.trans hs.1
    have supp : tsupport (kp b s) ⊆ B := by
      refine closure_minimal (fun z hz => ?_) hB.isClosed
      have h1 : sq (s⁻¹ • (z + b)) < 1 := by
        by_contra h'; push Not at h'
        exact hz (by rw [kp, qf_zero h', mul_zero])
      rw [sq_smul, hzb, inv_pow, inv_mul_lt_iff₀ (by positivity), mul_one] at h1
      exact h1.le.trans (by gcongr; exact hs.2.le)
    have hc : HasCompactSupport (kp b s) := hB.of_isClosed_subset (isClosed_tsupport _) supp
    have e1 : ∫ z, U z * lap (kp b s) z = ∫ z, kp b s z ∂μ := by
      rw [hμ.integral_eq _ (kp_smooth b s) hc (supp.trans hBΩ)]
      congr 1; ext z
      by_cases hz : z ∈ B
      · rw [logAbs_toReal, hU, indicator_of_mem hz]
      · rw [lap_zero (fun h => hz (supp h)), mul_zero, mul_zero]
    have hfin : μ B < ⊤ := hμ.finite B hB hBΩ
    have hbd : ∀ z, kp b s z ≤ ρ * (ρ ^ (2 * n))⁻¹ * qf 0 := fun z => by
      rw [kp]
      have h1 : s / 2 ≤ ρ := by linarith [hs.2]
      have h2 := hs.1.le
      have h3 := qf_anti (sq_nonneg' (s⁻¹ • (z + b)))
      have h4 := qf_nonneg (sq (s⁻¹ • (z + b)))
      gcongr
    rw [e1]
    have e2 : ∫ z, kp b s z ∂μ = ∫ z in B, kp b s z ∂μ :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero fun z hz =>
        image_eq_zero_of_notMem_tsupport fun h => hz (supp h)).symm
    rw [e2]
    have iB : IntegrableOn (kp b s) B μ := by
      refine Measure.integrableOn_of_bounded (M := ρ * (ρ ^ (2 * n))⁻¹ * qf 0) hfin.ne
        (kp_smooth b s).continuous.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
      rw [Real.norm_of_nonneg (show 0 ≤ kp b s z from mul_nonneg (by positivity) (qf_nonneg _))]
      exact hbd z
    calc _ ≤ ∫ _ in B, ρ * (ρ ^ (2 * n))⁻¹ * qf 0 ∂μ :=
          integral_mono iB (integrableOn_const hfin.ne) hbd
      _ = _ := by rw [setIntegral_const, smul_eq_mul, mul_comm]
  have up : G (2 * ρ) - G ρ ≤ ρ * (ρ ^ (2 * n))⁻¹ * qf 0 * μ.real B * (2 * ρ - ρ) := by
    obtain ⟨s, hs, e⟩ := exists_hasDerivAt_eq_slope G (fun s => ∫ z, U z * lap (kp b s) z)
      (show ρ < 2 * ρ by linarith)
      (fun s hs => (hd s (hρ.trans_le hs.1)).continuousAt.continuousWithinAt)
      fun s hs => hd s (hρ.trans hs.1)
    have h1 := hder s hs
    rw [e, div_le_iff₀ (by linarith)] at h1
    exact h1
  -- growth of the circle averages
  set g : ℝ → (Fin n → ℂ) → ℝ := fun s w => U (a + s • w) * -deriv qf (sq w) with hg
  have hGg : ∀ s, 0 < s → G s = ∫ w, g s w := fun s hs => by
    have e := Measure.integral_comp_smul (volume : Measure (Fin n → ℂ))
      (fun z => U (z + a) * -deriv qf (sq (s⁻¹ • z))) s
    rw [finrank_cn, smul_eq_mul, abs_of_pos (by positivity)] at e
    have e3 : (fun w => U (s • w + a) * -deriv qf (sq (s⁻¹ • s • w))) = g s := by
      ext w; rw [smul_smul, inv_mul_cancel₀ hs.ne', one_smul, add_comm]
    rw [e3] at e
    rw [e, ← integral_const_mul, hG]
    dsimp only
    rw [← integral_add_right_eq_self _ a]
    congr 1; ext z
    rw [kr, show z + a + b = z by rw [hb]; abel]; ring
  have hgm : ∀ s, Measurable (g s) := fun s => by
    have c1 := d1_qf.continuous; have c2 := continuous_sq (n := n)
    exact (hUm.comp (by fun_prop : Continuous fun w : Fin n → ℂ => a + s • w).measurable).mul
      (by fun_prop : Continuous fun w : Fin n → ℂ => -deriv qf (sq w)).measurable
  have hgi : ∀ s, 0 < s → Integrable (g s) := fun s hs => by
    have i1 : Integrable fun w => U (a + s • w) := by
      have := (hUi.comp_add_left a)
      exact this.comp_smul (R := s) hs.ne'
    have i2 : IntegrableOn (g s) {w | sq (w - 0) ≤ 1} := by
      have c1 := d1_qf.continuous; have c2 := continuous_sq (n := n)
      exact i1.integrableOn.mul_continuousOn
        (by fun_prop : Continuous fun w : Fin n → ℂ => -deriv qf (sq w)).continuousOn
        (isCompact_sq_le 0 1)
    rwa [integrableOn_iff_integrable_of_support_subset] at i2
    intro w hw
    by_contra h'
    simp only [sub_zero, mem_ofPred_eq, not_le] at h'
    exact hw (by simp [hg, dqf_zero h'])
  have inB : ∀ (w : Fin n → ℂ), sq w ≤ 1 → ∀ ζ : ℂ, ‖ζ‖ ≤ 2 * ρ → a + ζ • w ∈ B := by
    intro w hw ζ hζ
    change sq (a + ζ • w - a) ≤ _
    rw [add_sub_cancel_left]
    have : sq (ζ • w) = ‖ζ‖ ^ 2 * sq w := by simp [sq, mul_pow, Finset.mul_sum]
    rw [this]
    have := sq_nonneg' w
    calc ‖ζ‖ ^ 2 * sq w ≤ (2 * ρ) ^ 2 * 1 := by gcongr
      _ = _ := mul_one _
  have avg : ∀ s, 0 < s → s ≤ 2 * ρ → ∀ w, sq w ≤ 1 → circleAverage (fun ζ => g s (ζ • w)) 0 1 =
      circleAverage (fun ζ => Real.log ‖F (a + ζ • w)‖) 0 s * -deriv qf (sq w) := by
    intro s hs hs2 w hw
    rw [circleAverage, circleAverage, smul_eq_mul, smul_eq_mul, mul_assoc,
      ← intervalIntegral.integral_mul_const]
    congr 2; ext θ
    have e1 : a + s • (circleMap 0 1 θ • w) = a + circleMap 0 s θ • w := by
      rw [← Complex.coe_smul, smul_smul]; simp [circleMap]
    have e2 : a + circleMap 0 s θ • w ∈ B := inB w hw _ (by simp [abs_of_pos hs, hs2])
    simp only [hg]
    rw [sq_rot (by simp), e1, hU, indicator_of_mem e2]
  have aene : ∀ᵐ w : Fin n → ℂ, sq w ≤ 1 → F (a + (ρ : ℂ) • w) ≠ 0 := by
    have h1 : ∀ᵐ z : Fin n → ℂ, z ∈ Ω → F z ≠ 0 := by
      filter_upwards [hμ.ae_ne_bot] with z hz hzΩ h0
      exact hz hzΩ ((logAbs_eq_bot F z).2 h0)
    have h2 : ∀ᵐ z : Fin n → ℂ, a + z ∈ Ω → F (a + z) ≠ 0 :=
      (measurePreserving_add_left volume a).quasiMeasurePreserving.ae h1
    have h3 : ∀ᵐ w : Fin n → ℂ, a + ρ • w ∈ Ω → F (a + ρ • w) ≠ 0 := by
      rw [ae_iff] at h2 ⊢
      have := Measure.addHaar_preimage_smul (volume : Measure (Fin n → ℂ)) hρ.ne'
        {z | ¬(a + z ∈ Ω → F (a + z) ≠ 0)}
      rw [h2, mul_zero] at this; exact this
    filter_upwards [h3] with w hw hw1
    have e : a + (ρ : ℂ) • w = a + ρ • w := by rw [Complex.coe_smul]
    rw [e]; refine hw ?_
    rw [← e]; exact hBΩ (inB w hw1 _ (by simp [abs_of_pos hρ]; linarith))
  obtain ⟨i1, e1⟩ := rotation_average (hgm ρ) (hgi ρ hρ)
  obtain ⟨i2, e2⟩ := rotation_average (hgm (2 * ρ)) (hgi (2 * ρ) (by positivity))
  have ik : Integrable fun w : Fin n → ℂ => Real.log 2 * -deriv qf (sq w) := by
    refine Integrable.const_mul ?_ _
    by_contra h'
    exact hk.ne' (integral_undef h')
  have low : Real.log 2 * kmass n ≤ G (2 * ρ) - G ρ := by
    rw [hGg _ (by positivity), hGg ρ hρ, ← e1, ← e2, ← integral_sub i2 i1, kmass,
      ← integral_const_mul]
    refine integral_mono_ae ik (i2.sub i1) ?_
    filter_upwards [aene] with w hw
    by_cases hw1 : sq w ≤ 1
    · have := log_average_growth hρ (f := fun ζ : ℂ => F (a + ζ • w))
        (analytic_line hΩ hF fun ζ hζ => hBΩ (inB w hw1 ζ hζ)) (by simpa using ha)
        (z := (ρ : ℂ)) (by simp [abs_of_pos hρ]; linarith) (hw hw1)
      rw [avg _ (by positivity) le_rfl w hw1, avg ρ hρ (by linarith) w hw1]
      have h3 := dqf_nonpos (sq w)
      nlinarith
    · push Not at hw1
      have z0 : ∀ s, circleAverage (fun ζ => g s (ζ • w)) 0 1 = 0 := fun s => by
        have : ∀ θ : ℝ, g s (circleMap 0 1 θ • w) = 0 := fun θ => by
          simp only [hg]; rw [sq_rot (by simp), dqf_zero hw1]; simp
        rw [circleAverage]; simp [this]
      rw [z0, z0, dqf_zero hw1]; simp
  have fin := low.trans up
  have e5 : ρ * (ρ ^ (2 * n))⁻¹ * qf 0 * μ.real B * (2 * ρ - ρ) =
      (ρ ^ (2 * n))⁻¹ * ρ ^ 2 * qf 0 * μ.real B := by ring
  rw [e5] at fin
  rw [div_le_iff₀ (by positivity), div_mul_eq_mul_div, div_le_iff₀ hq]
  have := mul_le_mul_of_nonneg_left fin (show 0 ≤ ρ ^ (2 * n) by positivity)
  have e6 : ρ ^ (2 * n) * ((ρ ^ (2 * n))⁻¹ * ρ ^ 2 * qf 0 * μ.real B) =
      ρ ^ 2 * qf 0 * μ.real B := by field_simp
  rw [e6] at this
  linarith

end BerndtssonZeros
