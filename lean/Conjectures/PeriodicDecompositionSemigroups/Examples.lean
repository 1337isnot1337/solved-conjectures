import Conjectures.PeriodicDecompositionSemigroups.Main
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# The hypotheses of Theorem 1: Remarks 2 and 3

Remark 2: boundedness is needed. Remark 3: for the translations in the first variable on the
bounded continuous functions on the plane, which are continuous in the parameter for uniform
convergence on compact sets but not in norm, the equality (1) fails for the parameters `1`, `√2`.
-/

open Filter Topology Set
open scoped NNReal BoundedContinuousFunction

namespace PeriodicDecompositionSemigroups

section Remark2

/-- The operators with the matrices `(1, t; 0, 1)` on the plane. -/
noncomputable def shear (t : ℝ≥0) : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ) :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ + (t : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ).prod
    (ContinuousLinearMap.snd ℝ ℝ ℝ)

lemma shear_apply (t : ℝ≥0) (p : ℝ × ℝ) : shear t p = (p.1 + t * p.2, p.2) := by
  simp [shear]

/-- **Remark 2.** The shears form a strongly continuous semigroup, and for `t_1, t_2 > 0` the left
side of (1) is the whole plane, whereas the right side is the line `ℝ × {0}`. -/
theorem remark_2 :
    shear 0 = 1 ∧ (∀ s t, shear (s + t) = shear s * shear t) ∧
    (∀ x, Continuous fun t => shear t x) ∧
    ∀ t : Fin 2 → ℝ≥0, (∀ j, 0 < t j) →
      ((List.ofFn fun j => shear (t j) - 1).prod).ker = ⊤ ∧
      ∀ x : ℝ × ℝ, x ∈ ⨆ j, (shear (t j) - 1).ker ↔ x.2 = 0 := by
  refine ⟨?_, ?_, ?_, fun t ht => ⟨?_, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩⟩
  · ext <;> simp [shear]
  · intro s t
    refine ContinuousLinearMap.ext fun p => ?_
    rw [mul_apply_eq_comp, shear_apply, shear_apply, shear_apply]
    ext
    · push_cast
      ring
    · rfl
  · intro x
    simp only [shear_apply]
    fun_prop
  · rw [eq_top_iff]
    rintro x -
    change (List.ofFn fun j => shear (t j) - 1).prod x = 0
    simp only [List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil, mul_one,
      mul_apply_eq_comp, sub_apply, one_apply_eq_self, shear_apply]
    ext <;> simp
  · have hle : ⨆ j, (shear (t j) - 1).ker ≤ LinearMap.ker (LinearMap.snd ℝ ℝ ℝ) := by
      refine iSup_le fun j y hy => ?_
      have h1 : shear (t j) y - y = 0 := hy
      rw [shear_apply] at h1
      have h2 : (t j : ℝ) * y.2 = 0 := by simpa using congrArg Prod.fst h1
      exact (mul_eq_zero.1 h2).resolve_left (NNReal.coe_ne_zero.2 (ht j).ne')
    exact hle hx
  · refine Submodule.mem_iSup_of_mem 0 ?_
    change shear (t 0) x - x = 0
    rw [shear_apply, hx]
    ext <;> simp [hx]

end Remark2

section Remark3

variable (𝕜 : Type*) [RCLike 𝕜]

/-- Translation by `t` in the first variable, as a continuous map of the plane. -/
def moveMap (t : ℝ≥0) : C(ℝ × ℝ, ℝ × ℝ) := ⟨fun p => (p.1 + t, p.2), by fun_prop⟩

/-- `T(t) f (x, y) = f (x + t, y)` on the bounded continuous functions on the plane. -/
noncomputable def translation (t : ℝ≥0) : (ℝ × ℝ →ᵇ 𝕜) →L[𝕜] (ℝ × ℝ →ᵇ 𝕜) :=
  LinearMap.mkContinuous
    { toFun := fun f => f.compContinuous (moveMap t)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl } 1 fun f => by
    rw [one_mul]
    exact (BoundedContinuousFunction.norm_le (norm_nonneg f)).2 fun p => f.norm_coe_le_norm _

variable {𝕜}

@[simp] lemma translation_apply (t : ℝ≥0) (f : ℝ × ℝ →ᵇ 𝕜) (p : ℝ × ℝ) :
    translation 𝕜 t f p = f (p.1 + t, p.2) := rfl

lemma norm_translation (t : ℝ≥0) (f : ℝ × ℝ →ᵇ 𝕜) : ‖translation 𝕜 t f‖ = ‖f‖ := by
  refine le_antisymm ((BoundedContinuousFunction.norm_le (norm_nonneg f)).2 fun p =>
    f.norm_coe_le_norm _) ((BoundedContinuousFunction.norm_le (norm_nonneg _)).2 fun p => ?_)
  have := (translation 𝕜 t f).norm_coe_le_norm (p.1 - t, p.2)
  simpa using this

lemma translation_semigroup : IsBoundedSemigroup (translation 𝕜) where
  map_zero := by
    ext f p
    simp
  map_add s t := by
    ext f p
    simp only [mul_apply_eq_comp, translation_apply, NNReal.coe_add]
    rw [add_assoc]
  bounded := ⟨1, fun t => ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => by
    rw [norm_translation, one_mul]⟩

lemma translation_continuous (f : ℝ × ℝ →ᵇ 𝕜) :
    Continuous fun t => (translation 𝕜 t f).toContinuousMap := by
  refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
  change Continuous fun q : ℝ≥0 × (ℝ × ℝ) => f (q.2.1 + q.1, q.2.2)
  fun_prop

/-- Numerator and denominator of the convergents `1/1, 3/2, 7/5, ...` of `√2`. -/
def conv : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | k + 1 => ((conv k).1 + 2 * (conv k).2, (conv k).1 + (conv k).2)

lemma lt_conv (k : ℕ) : k < (conv k).2 ∧ 0 < (conv k).1 := by
  induction k with
  | zero => simp [conv]
  | succ k ih => simp only [conv]; omega

lemma abs_conv (k : ℕ) :
    |((conv k).2 : ℝ) * √2 - (conv k).1| = (√2 - 1) ^ (k + 1) := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h1 : 1 < √2 := by
    rw [Real.lt_sqrt] <;> norm_num
  induction k with
  | zero => simp [conv, abs_of_pos (sub_pos.2 h1)]
  | succ k ih =>
    have h3 : √2 - 1 = |√2 - 1| := (abs_of_pos (sub_pos.2 h1)).symm
    rw [pow_succ, ← ih]
    conv_rhs => rw [h3]
    rw [← abs_mul, ← abs_neg]
    congr 1
    simp only [conv]
    push_cast
    linear_combination (-((conv k).2 : ℝ)) * h2

lemma sqrt_two_sub_one : 0 < √2 - 1 ∧ √2 - 1 < 1 := by
  constructor
  · have : 1 < √2 := by rw [Real.lt_sqrt] <;> norm_num
    linarith
  · have : √2 < 2 := by rw [Real.sqrt_lt'] <;> norm_num
    linarith

/-- The wave with period one. -/
noncomputable def waveOne (k : ℕ) (x : ℝ) : ℝ := Real.cos (2 * Real.pi * (conv k).2 * x)

/-- The wave with period `√2`. -/
noncomputable def waveTwo (k : ℕ) (x : ℝ) : ℝ := Real.cos (2 * Real.pi * (conv k).1 * x / √2)

lemma waveOne_periodic (k : ℕ) (x : ℝ) : waveOne k (x + 1) = waveOne k x := by
  unfold waveOne
  rw [← Real.cos_add_nat_mul_two_pi (2 * Real.pi * (conv k).2 * x) (conv k).2]
  congr 1
  ring

lemma waveTwo_periodic (k : ℕ) (x : ℝ) : waveTwo k (x + √2) = waveTwo k x := by
  unfold waveTwo
  rw [← Real.cos_add_nat_mul_two_pi (2 * Real.pi * (conv k).1 * x / √2) (conv k).1]
  congr 1
  field_simp

lemma abs_wave_sub_le (k : ℕ) (x : ℝ) :
    |waveOne k x - waveTwo k x| ≤ 2 * Real.pi * |x| * (√2 - 1) ^ k := by
  obtain ⟨h0, h1⟩ := sqrt_two_sub_one
  have hs : 1 ≤ √2 := by linarith
  have h2 : |waveOne k x - waveTwo k x|
      ≤ |2 * Real.pi * (conv k).2 * x - 2 * Real.pi * (conv k).1 * x / √2| := by
    exact Real.abs_cos_sub_cos_le
      (2 * Real.pi * (conv k).2 * x) (2 * Real.pi * (conv k).1 * x / √2)
  refine h2.trans ?_
  have h3 : 2 * Real.pi * (conv k).2 * x - 2 * Real.pi * (conv k).1 * x / √2
      = 2 * Real.pi * x * ((((conv k).2 : ℝ) * √2 - (conv k).1) / √2) := by
    field_simp
  rw [h3, abs_mul, abs_div, abs_conv, abs_mul, abs_of_pos Real.two_pi_pos,
    abs_of_pos (by linarith : 0 < √2)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  calc (√2 - 1) ^ (k + 1) / √2 ≤ (√2 - 1) ^ (k + 1) := div_le_self (by positivity) hs
    _ ≤ (√2 - 1) ^ k := pow_le_pow_of_le_one h0.le h1.le (Nat.le_succ k)

/-- Tent functions with pairwise disjoint supports and value one at `1 / (k + 1)`. -/
noncomputable def tent (k : ℕ) (y : ℝ) : ℝ :=
  max 0 (1 - 2 * ((k : ℝ) + 1) * (k + 2) * |y - 1 / ((k : ℝ) + 1)|)

lemma tent_nonneg (k : ℕ) (y : ℝ) : 0 ≤ tent k y := le_max_left _ _

lemma tent_le_one (k : ℕ) (y : ℝ) : tent k y ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (by positivity))

lemma tent_center (k : ℕ) : tent k (1 / ((k : ℝ) + 1)) = 1 := by simp [tent]

lemma tent_continuous (k : ℕ) : Continuous (tent k) := by unfold tent; fun_prop

lemma abs_lt_of_tent_ne_zero {k : ℕ} {y : ℝ} (h : tent k y ≠ 0) :
    2 * |y - 1 / ((k : ℝ) + 1)| < 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) := by
  have h1 : 2 * ((k : ℝ) + 1) * (k + 2) * |y - 1 / ((k : ℝ) + 1)| < 1 := by
    by_contra h2
    exact h (max_eq_left (by linarith))
  have h3 : 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) = 1 / (((k : ℝ) + 1) * (k + 2)) := by
    field_simp
    ring
  rw [h3, lt_div_iff₀ (by positivity)]
  linarith

lemma tent_disjoint {j k : ℕ} (hjk : j < k) {y : ℝ} (hj : tent j y ≠ 0) : tent k y = 0 := by
  by_contra hk
  have h1 := abs_lt_of_tent_ne_zero hj
  have h2 := abs_lt_of_tent_ne_zero hk
  have h3 : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have h4 : 1 / ((k : ℝ) + 1) ≤ 1 / ((j : ℝ) + 2) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have h5 : 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) ≤ 1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2) := by
    have e1 : 1 / ((k : ℝ) + 1) - 1 / ((k : ℝ) + 2) = 1 / (((k : ℝ) + 1) * (k + 2)) := by
      field_simp
      ring
    have e2 : 1 / ((j : ℝ) + 1) - 1 / ((j : ℝ) + 2) = 1 / (((j : ℝ) + 1) * (j + 2)) := by
      field_simp
      ring
    rw [e1, e2]
    exact one_div_le_one_div_of_le (by positivity) (by gcongr)
  have h6 := neg_abs_le (y - 1 / ((j : ℝ) + 1))
  have h7 := le_abs_self (y - 1 / ((k : ℝ) + 1))
  linarith

/-- The function `f (x, y) = ∑ φ_k(y) (u_k(x) - v_k(x))` of Remark 3, with real values. -/
noncomputable def witness (p : ℝ × ℝ) : ℝ :=
  ∑' k, tent k p.2 * (waveOne k p.1 - waveTwo k p.1)

/-- For fixed `y` only one term of the sum is present. -/
lemma witness_eq (y : ℝ) :
    ∃ k, ∀ x, witness (x, y) = tent k y * (waveOne k x - waveTwo k x) := by
  by_cases h : ∃ k, tent k y ≠ 0
  · obtain ⟨k, hk⟩ := h
    refine ⟨k, fun x => tsum_eq_single k fun j hj => ?_⟩
    have : tent j y = 0 := by
      rcases lt_or_gt_of_ne hj with h | h
      · by_contra hj'
        exact hk (tent_disjoint h hj')
      · exact tent_disjoint h hk
    exact mul_eq_zero_of_left this _
  · push Not at h
    exact ⟨0, fun x => by simp [witness, h]⟩

lemma witness_center (k : ℕ) (x : ℝ) :
    witness (x, 1 / ((k : ℝ) + 1)) = waveOne k x - waveTwo k x := by
  have h1 : tent k (1 / ((k : ℝ) + 1)) ≠ 0 := by rw [tent_center]; exact one_ne_zero
  have : witness (x, 1 / ((k : ℝ) + 1))
      = tent k (1 / ((k : ℝ) + 1)) * (waveOne k x - waveTwo k x) := by
    refine tsum_eq_single k fun j hj => ?_
    have : tent j (1 / ((k : ℝ) + 1)) = 0 := by
      rcases lt_or_gt_of_ne hj with h | h
      · by_contra hj'
        exact h1 (tent_disjoint h hj')
      · exact tent_disjoint h h1
    exact mul_eq_zero_of_left this _
  rw [this, tent_center, one_mul]

lemma abs_witness_le (p : ℝ × ℝ) : |witness p| ≤ 2 := by
  obtain ⟨k, hk⟩ := witness_eq p.2
  rw [show witness p = _ from hk p.1, abs_mul, abs_of_nonneg (tent_nonneg _ _)]
  have h1 : |waveOne k p.1 - waveTwo k p.1| ≤ 2 := by
    refine (abs_sub _ _).trans ?_
    have := Real.abs_cos_le_one (2 * Real.pi * (conv k).2 * p.1)
    have := Real.abs_cos_le_one (2 * Real.pi * (conv k).1 * p.1 / √2)
    unfold waveOne waveTwo
    linarith
  nlinarith [tent_nonneg k p.2, tent_le_one k p.2, abs_nonneg (waveOne k p.1 - waveTwo k p.1)]

lemma witness_continuous : Continuous witness := by
  rw [continuous_iff_continuousAt]
  intro p
  obtain ⟨h0, h1⟩ := sqrt_two_sub_one
  let U : Set (ℝ × ℝ) := {q | |q.1| < |p.1| + 1}
  have hU : IsOpen U := isOpen_lt (by fun_prop) (by fun_prop)
  have hp : p ∈ U := by change |p.1| < |p.1| + 1; linarith
  refine ContinuousOn.continuousAt ?_ (hU.mem_nhds hp)
  refine continuousOn_tsum (u := fun k => 2 * Real.pi * (|p.1| + 1) * (√2 - 1) ^ k)
    (fun k => ?_) ((summable_geometric_of_lt_one h0.le h1).mul_left _) fun k q hq => ?_
  · have := tent_continuous k
    unfold waveOne waveTwo
    fun_prop
  · rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (tent_nonneg _ _)]
    have hq' : |q.1| < |p.1| + 1 := hq
    have h2 : |waveOne k q.1 - waveTwo k q.1| ≤ 2 * Real.pi * (|p.1| + 1) * (√2 - 1) ^ k :=
      (abs_wave_sub_le k q.1).trans (by gcongr)
    exact (mul_le_of_le_one_left (abs_nonneg _) (tent_le_one _ _)).trans h2

variable (𝕜) in
/-- The function of Remark 3 as a bounded continuous function with values in the scalars. -/
noncomputable def witnessBCF : ℝ × ℝ →ᵇ 𝕜 :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun p => ((witness p : ℝ) : 𝕜))
    (RCLike.continuous_ofReal.comp witness_continuous) 2 fun p => by
      rw [RCLike.norm_ofReal]
      exact abs_witness_le p

lemma witnessBCF_apply (p : ℝ × ℝ) : witnessBCF 𝕜 p = ((witness p : ℝ) : 𝕜) := rfl

/-- The parameters `1` and `√2`. -/
noncomputable def params : Fin 2 → ℝ≥0 := ![1, NNReal.sqrt 2]

lemma witnessBCF_mem_ker :
    witnessBCF 𝕜 ∈ ((List.ofFn fun j => translation 𝕜 (params j) - 1).prod).ker := by
  change (List.ofFn fun j => translation 𝕜 (params j) - 1).prod (witnessBCF 𝕜) = 0
  ext p
  obtain ⟨x, y⟩ := p
  obtain ⟨k, hk⟩ := witness_eq y
  have h1 := waveOne_periodic k
  have h2 := waveTwo_periodic k
  have key : witness (x + 1 + √2, y) - witness (x + 1, y) - (witness (x + √2, y) - witness (x, y))
      = 0 := by
    rw [hk, hk, hk, hk, h2, h1, h2, add_right_comm x 1 √2, h1]
    ring
  have key' := congrArg (fun r : ℝ => (r : 𝕜)) key
  simpa [List.ofFn_succ, params, witnessBCF_apply] using key'

lemma witnessBCF_notMem_iSup :
    witnessBCF 𝕜 ∉ ⨆ j, (translation 𝕜 (params j) - 1).ker := by
  intro hmem
  obtain ⟨F, hF, hsum⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ _).1 hmem
  rw [Finsupp.sum_fintype _ _ fun _ => rfl, Fin.sum_univ_two] at hsum
  have hF1 : ∀ x y, F 0 (x + 1, y) = F 0 (x, y) := by
    intro x y
    have h : translation 𝕜 (params 0) (F 0) - F 0 = 0 := hF 0
    have := DFunLike.congr_fun (sub_eq_zero.1 h) (x, y)
    simpa [params] using this
  have hF2 : ∀ x y, F 1 (x + √2, y) = F 1 (x, y) := by
    intro x y
    have h : translation 𝕜 (params 1) (F 1) - F 1 = 0 := hF 1
    have := DFunLike.congr_fun (sub_eq_zero.1 h) (x, y)
    simpa [params] using this
  -- on the line `y = 1 / (k + 1)` the difference `F 0 - u_k` has the periods `1` and `√2`
  have hjump : ∀ k : ℕ, F 0 (0, 1 / ((k : ℝ) + 1))
      - F 0 (1 / (2 * ((conv k).2 : ℝ)), 1 / ((k : ℝ) + 1)) = 2 := by
    intro k
    set y : ℝ := 1 / ((k : ℝ) + 1) with hy
    let h : ℝ → 𝕜 := fun x => F 0 (x, y) - ((waveOne k x : ℝ) : 𝕜)
    have h' : ∀ x, h x = -((waveTwo k x : ℝ) : 𝕜) - F 1 (x, y) := by
      intro x
      have h1 := DFunLike.congr_fun hsum (x, y)
      rw [witnessBCF_apply, hy, witness_center, BoundedContinuousFunction.add_apply] at h1
      push_cast at h1
      simp only [h]
      linear_combination h1
    have hc : Continuous h := by
      have : Continuous (waveOne k) := by unfold waveOne; fun_prop
      have := RCLike.continuous_ofReal (K := 𝕜) |>.comp this
      exact ((F 0).continuous.comp (by fun_prop)).sub this
    have hp1 : Function.Periodic h 1 := fun x => by
      simp only [h, hF1, waveOne_periodic]
    have hp2 : Function.Periodic h √2 := fun x => by
      rw [h', h', waveTwo_periodic, hF2]
    have hirr : Irrational (1 / √2) := by
      rw [one_div]
      exact irrational_sqrt_two.inv
    have hconst := eq_of_two_periods hc hp1 hp2 hirr (1 / (2 * ((conv k).2 : ℝ)))
    have hq : ((conv k).2 : ℝ) ≠ 0 := by
      have := (lt_conv k).1
      exact_mod_cast (by omega : (conv k).2 ≠ 0)
    have e1 : waveOne k 0 = 1 := by simp [waveOne]
    have e2 : waveOne k (1 / (2 * ((conv k).2 : ℝ))) = -1 := by
      unfold waveOne
      rw [← Real.cos_pi]
      congr 1
      field_simp
    simp only [h, e1, e2] at hconst
    push_cast at hconst
    linear_combination -hconst
  -- this contradicts the continuity of `F 0` at the origin
  have ht1 : Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have ht2 : Tendsto (fun k : ℕ => 1 / (2 * ((conv k).2 : ℝ))) atTop (𝓝 0) := by
    refine squeeze_zero (fun k => by positivity) (fun k => ?_) ht1
    refine one_div_le_one_div_of_le (by positivity) ?_
    have : ((k + 1 : ℕ) : ℝ) ≤ (conv k).2 := by exact_mod_cast (lt_conv k).1
    push_cast at this
    have h0 : (0 : ℝ) ≤ (conv k).2 := Nat.cast_nonneg _
    linarith
  have hcont : Tendsto (F 0) (𝓝 ((0 : ℝ), (0 : ℝ))) (𝓝 (F 0 (0, 0))) := (F 0).continuous.tendsto _
  have hl1 := hcont.comp ((tendsto_const_nhds (x := (0 : ℝ))).prodMk_nhds ht1)
  have hl2 := hcont.comp (ht2.prodMk_nhds ht1)
  have hl := hl1.sub hl2
  simp only [Function.comp_def, hjump, sub_self] at hl
  exact two_ne_zero (tendsto_nhds_unique tendsto_const_nhds hl)

variable (𝕜) in
/-- **Remark 3.** The translations `T(t) f (x, y) = f (x + t, y)` on the bounded continuous
functions on the plane form a semigroup of isometries. All orbit maps are continuous for uniform
convergence on compact sets (the topology of `C(ℝ × ℝ, 𝕜)`), but some orbit map is not continuous
in norm, and (1) fails for `t_1 = 1`, `t_2 = √2`. -/
theorem remark_3 :
    IsBoundedSemigroup (translation 𝕜) ∧
    (∀ t f, ‖translation 𝕜 t f‖ = ‖f‖) ∧
    (∀ f, Continuous fun t => (translation 𝕜 t f).toContinuousMap) ∧
    (∃ f, ¬ Continuous fun t => translation 𝕜 t f) ∧
    ((List.ofFn fun j => translation 𝕜 (![1, NNReal.sqrt 2] j) - 1).prod).ker
      ≠ ⨆ j : Fin 2, (translation 𝕜 (![1, NNReal.sqrt 2] j) - 1).ker := by
  refine ⟨translation_semigroup, norm_translation, translation_continuous,
    ⟨witnessBCF 𝕜, fun hc => ?_⟩, fun h => ?_⟩
  · refine witnessBCF_notMem_iSup (𝕜 := 𝕜)
      (mem_iSup_ker_of_tendsto translation_semigroup params ?_ witnessBCF_mem_ker)
    simpa [translation_semigroup.map_zero] using hc.tendsto 0
  · exact witnessBCF_notMem_iSup (𝕜 := 𝕜) (h.le witnessBCF_mem_ker)

end Remark3

end PeriodicDecompositionSemigroups
