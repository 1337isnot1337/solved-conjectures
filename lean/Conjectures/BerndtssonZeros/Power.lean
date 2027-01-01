import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# Powers as an analytic family

The functions `x ↦ xᶻ` on `[0, 1]` form an analytic family in the space of continuous functions, for
`Re z > 0`. So every continuous linear functional on `C([0,1]²)` has an analytic transform.
-/

open Filter Topology Set unitInterval

namespace BerndtssonZeros

/-- The function `x ↦ xᶻ` on `[0, 1]`, for `Re z > 0`, and `0` for other `z`. -/
noncomputable def pw (z : ℂ) : C(I, ℂ) :=
  if h : 0 < z.re then ⟨fun x => ((x : ℝ) : ℂ) ^ z, by
    refine continuous_iff_continuousAt.2 fun x => ?_
    exact (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inl h)).comp
      continuous_subtype_val.continuousAt⟩ else 0

lemma pw_apply {z : ℂ} (h : 0 < z.re) (x : I) : pw z x = ((x : ℝ) : ℂ) ^ z := by
  rw [pw, dite_eq_left h]; rfl

lemma norm_cpow_le {z : ℂ} (h : 0 < z.re) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    ‖(x : ℂ) ^ z‖ ≤ y ^ z.re := by
  rcases hx.eq_or_lt with h0 | h0
  · rw [← h0, Complex.ofReal_zero, Complex.zero_cpow (fun h' => by simp [h'] at h), norm_zero]
    exact Real.rpow_nonneg (hx.trans hxy) _
  · rw [Complex.norm_cpow_eq_rpow_re_of_pos h0]
    exact Real.rpow_le_rpow hx hxy h.le

lemma norm_pw_le (z : ℂ) : ‖pw z‖ ≤ 1 := by
  by_cases h : 0 < z.re
  · refine (ContinuousMap.norm_le _ zero_le_one).2 fun x => ?_
    rw [pw_apply h]
    simpa using norm_cpow_le h x.2.1 x.2.2
  · rw [pw, dite_eq_right h]; simp

/-- The logarithm, cut off near `0`. -/
noncomputable def lg (m : ℕ) : C(I, ℂ) :=
  ⟨fun x => (Real.log (max (x : ℝ) (1 / ((m : ℝ) + 1))) : ℝ), by
    refine Complex.continuous_ofReal.comp (Continuous.log (by fun_prop) fun x => ?_)
    have : 0 < 1 / ((m : ℝ) + 1) := by positivity
    exact (lt_max_of_lt_right this).ne'⟩

lemma exp_lg (m : ℕ) (z : ℂ) (x : I) : NormedSpace.exp (z • lg m) x =
    ((max (x : ℝ) (1 / ((m : ℝ) + 1)) : ℝ) : ℂ) ^ z := by
  have h1 : 0 < 1 / ((m : ℝ) + 1) := by positivity
  have h2 : 0 < max (x : ℝ) (1 / ((m : ℝ) + 1)) := lt_max_of_lt_right h1
  have h3 := NormedSpace.map_exp (ContinuousMap.evalAlgHom ℂ ℂ x)
    (by exact ContinuousEvalConst.continuous_eval_const x) (z • lg m)
  have h4 : NormedSpace.exp (z • lg m) x = NormedSpace.exp ((z • lg m) x) := h3
  rw [h4, ← Complex.exp_eq_exp_ℂ, Complex.cpow_def_of_ne_zero (by exact_mod_cast h2.ne')]
  congr 1
  simp only [ContinuousMap.smul_apply, smul_eq_mul, lg, ContinuousMap.coe_mk]
  rw [Complex.ofReal_log h2.le, mul_comm]

theorem differentiableOn_pw : DifferentiableOn ℂ pw {z | 0 < z.re} := by
  refine TendstoLocallyUniformlyOn.differentiableOn
    (F := fun (m : ℕ) (z : ℂ) => NormedSpace.exp (z • lg m)) (φ := atTop) ?_
    (Eventually.of_forall fun m z _ =>
      (hasDerivAt_exp_smul_const (lg m) z).differentiableAt.differentiableWithinAt)
    (isOpen_lt continuous_const Complex.continuous_re)
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro e he z hz
  have hz' : 0 < z.re := hz
  refine ⟨{w | z.re / 2 < w.re}, mem_nhdsWithin_of_mem_nhds
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by
      change z.re / 2 < z.re; linarith)), ?_⟩
  have t : Tendsto (fun m : ℕ => 2 * (1 / ((m : ℝ) + 1)) ^ (z.re / 2)) atTop (𝓝 0) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).rpow_const
      (p := z.re / 2) (Or.inr (by positivity))
    rw [Real.zero_rpow (by positivity)] at this
    simpa using this.const_mul 2
  filter_upwards [t.eventually (gt_mem_nhds he)] with m hm w hw
  have hw' : z.re / 2 < w.re := hw
  have hw0 : 0 < w.re := by linarith
  have h1 : 0 < 1 / ((m : ℝ) + 1) := by positivity
  have h1' : 1 / ((m : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  refine lt_of_le_of_lt ?_ hm
  refine (ContinuousMap.dist_le (by positivity)).2 fun x => ?_
  rw [pw_apply hw0, exp_lg, dist_eq_norm]
  rcases le_total (1 / ((m : ℝ) + 1)) x with h | h
  · rw [max_eq_left h, sub_self, norm_zero]; positivity
  · rw [max_eq_right h]
    have b : (1 / ((m : ℝ) + 1)) ^ w.re ≤ (1 / ((m : ℝ) + 1)) ^ (z.re / 2) :=
      Real.rpow_le_rpow_of_exponent_ge h1 h1' hw'.le
    have b1 := norm_cpow_le hw0 x.2.1 h
    have b2 := norm_cpow_le hw0 h1.le le_rfl
    refine (norm_sub_le _ _).trans ?_
    linarith

/-- The function `(x, y) ↦ xᶻ yʷ` on the unit square. -/
noncomputable def mn (z w : ℂ) : C(I × I, ℂ) :=
  (pw z).comp ⟨Prod.fst, continuous_fst⟩ * (pw w).comp ⟨Prod.snd, continuous_snd⟩

lemma mn_apply {z w : ℂ} (hz : 0 < z.re) (hw : 0 < w.re) (p : I × I) :
    mn z w p = ((p.1 : ℝ) : ℂ) ^ z * ((p.2 : ℝ) : ℂ) ^ w := by
  simp [mn, pw_apply hz, pw_apply hw]

lemma norm_mn_le (z w : ℂ) : ‖mn z w‖ ≤ 1 := by
  refine (ContinuousMap.norm_le _ zero_le_one).2 fun p => ?_
  rw [mn, ContinuousMap.mul_apply, norm_mul, ← one_mul (1 : ℝ)]
  exact mul_le_mul (((pw z).norm_coe_le_norm _).trans (norm_pw_le z))
    (((pw w).norm_coe_le_norm _).trans (norm_pw_le w)) (norm_nonneg _) zero_le_one

/-- Composition with a continuous map, as a continuous linear map. -/
noncomputable def compL (g : C(I × I, I)) : C(I, ℂ) →L[ℂ] C(I × I, ℂ) :=
  LinearMap.mkContinuous
    { toFun := fun f => f.comp g
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 fun f => by
    rw [one_mul]
    exact (ContinuousMap.norm_le _ (norm_nonneg _)).2 fun p => f.norm_coe_le_norm _

/-- The transform of a functional is analytic. -/
theorem differentiableOn_transform {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (L : C(I × I, ℂ) →L[ℂ] ℂ) {f g : E → ℂ} {s : Set E} (hf : DifferentiableOn ℂ f s)
    (hg : DifferentiableOn ℂ g s) (hf0 : ∀ z ∈ s, 0 < (f z).re) (hg0 : ∀ z ∈ s, 0 < (g z).re) :
    DifferentiableOn ℂ (fun z => L (mn (f z) (g z))) s := by
  have a := (compL ⟨Prod.fst, continuous_fst⟩).differentiable.comp_differentiableOn
    (differentiableOn_pw.comp hf hf0)
  have b := (compL ⟨Prod.snd, continuous_snd⟩).differentiable.comp_differentiableOn
    (differentiableOn_pw.comp hg hg0)
  exact L.differentiable.comp_differentiableOn (a.mul b)

end BerndtssonZeros
