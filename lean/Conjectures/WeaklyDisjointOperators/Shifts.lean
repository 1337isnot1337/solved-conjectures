import Conjectures.WeaklyDisjointOperators.Basic
import Mathlib.Analysis.LocallyConvex.WithSeminorms
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# The weighted backward shift attached to a set of integers

For `D ⊆ ℤ` with `0 ∈ D` let `d(n) = dist(n, D)`. The backward shift with the weights
`w_n = 2 ^ (d(n) - d(n-1))`, `n ≥ 1`, is defined here on `c₀(ℕ₀)` and on `ℓ^p(ℕ₀)`, `1 ≤ p < ∞`.
The proof of Lemma 1 of the written note uses only the properties collected in `ShiftModel`.
-/

open Set Topology
open scoped ENNReal ZeroAtInfty

namespace WeaklyDisjointOperators

/-- `d(n) = dist(n, D)` for `n ∈ ℕ₀` and `D ⊆ ℤ`. -/
noncomputable def distTo (D : Set ℤ) (n : ℕ) : ℝ := Metric.infDist (n : ℤ) D

/-- `weight D n` is the weight `w_{n+1} = 2 ^ (d(n+1) - d(n))` of the shift `T_D`. -/
noncomputable def weight (D : Set ℤ) (n : ℕ) : ℝ := 2 ^ (distTo D (n + 1) - distTo D n)

theorem distTo_le_add (D : Set ℤ) (n j : ℕ) : distTo D n ≤ distTo D (j + n) + j := by
  have h := Metric.infDist_le_infDist_add_dist (s := D) (x := (n : ℤ)) (y := ((j + n : ℕ) : ℤ))
  have h2 : dist (n : ℤ) ((j + n : ℕ) : ℤ) = j := by
    rw [Int.dist_eq]; push_cast
    rw [show (n : ℝ) - (j + n) = -j by ring, abs_neg, Nat.abs_cast]
  rwa [h2] at h

theorem distTo_add_le (D : Set ℤ) (n j : ℕ) : distTo D (j + n) ≤ distTo D n + j := by
  have h := Metric.infDist_le_infDist_add_dist (s := D) (x := ((j + n : ℕ) : ℤ)) (y := (n : ℤ))
  have h2 : dist ((j + n : ℕ) : ℤ) (n : ℤ) = j := by
    rw [Int.dist_eq]; push_cast
    rw [show (j + n : ℝ) - n = j by ring, Nat.abs_cast]
  rwa [h2] at h

theorem distTo_eq_zero {D : Set ℤ} {n : ℕ} (h : (n : ℤ) ∈ D) : distTo D n = 0 :=
  Metric.infDist_zero_of_mem h

theorem distTo_le {D : Set ℤ} (h : (0 : ℤ) ∈ D) (n : ℕ) : distTo D n ≤ n := by
  have h1 := distTo_add_le D 0 n
  have h2 : distTo D 0 = 0 := distTo_eq_zero (by simpa using h)
  rwa [h2, zero_add] at h1

theorem weight_pos (D : Set ℤ) (n : ℕ) : 0 < weight D n := Real.rpow_pos_of_pos two_pos _

theorem weight_le (D : Set ℤ) (n : ℕ) : weight D n ≤ 2 := by
  have h := distTo_add_le D n 1
  rw [add_comm 1 n] at h
  push_cast at h
  calc weight D n ≤ (2 : ℝ) ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    _ = 2 := Real.rpow_one 2

theorem norm_weight_mul_le {𝕜 : Type*} [RCLike 𝕜] (D : Set ℤ) (n : ℕ) (z : 𝕜) :
    ‖(weight D n : 𝕜) * z‖ ≤ 2 * ‖z‖ := by
  rw [norm_mul, RCLike.norm_ofReal, abs_of_pos (weight_pos D n)]
  exact mul_le_mul_of_nonneg_right (weight_le D n) (norm_nonneg z)

/-- The properties of the shift `T = T_D` on `X = c₀` or `ℓ^p` that are used below: there are unit
vectors `e n` with dense span and coordinate functionals of norm at most one, and `T` acts as the
weighted backward shift on both. -/
structure ShiftModel (𝕜 : Type*) [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]
    (D : Set ℤ) (T : X →L[𝕜] X) where
  /-- the unit vectors -/
  e : ℕ → X
  /-- the coordinates -/
  coord : ℕ → X →ₗ[𝕜] 𝕜
  norm_e : ∀ n, ‖e n‖ ≤ 1
  coord_e : ∀ m n, coord m (e n) = if m = n then 1 else 0
  norm_coord : ∀ n x, ‖coord n x‖ ≤ ‖x‖
  coord_apply : ∀ n x, coord n (T x) = (weight D n : 𝕜) * coord (n + 1) x
  apply_e_zero : T (e 0) = 0
  apply_e_succ : ∀ n, T (e (n + 1)) = (weight D n : 𝕜) • e n
  dense_span : Dense (Submodule.span 𝕜 (range e) : Set X)

section Banach

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- An infinite-dimensional separable Banach space is a separable Fréchet space. -/
theorem separableFrechetSpace_of_banach [CompleteSpace X] [TopologicalSpace.SeparableSpace X]
    (h : ¬ FiniteDimensional 𝕜 X) : SeparableFrechetSpace 𝕜 X where
  isUniformAddGroup := inferInstance
  continuousSMul := inferInstance
  t2Space := inferInstance
  firstCountableTopology := inferInstance
  completeSpace := inferInstance
  locallyConvexSpace := by
    let _ : NormedSpace ℝ X := NormedSpace.restrictScalars ℝ 𝕜 X
    exact (inferInstance : LocallyConvexSpace ℝ X)
  separableSpace := inferInstance
  infiniteDimensional := h

namespace ShiftModel

variable {D : Set ℤ} {T : X →L[𝕜] X} (M : ShiftModel 𝕜 D T)
include M

theorem not_finiteDimensional : ¬ FiniteDimensional 𝕜 X := by
  intro h
  have hli : LinearIndependent 𝕜 M.e := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have := congrArg (M.coord i) hg
    simpa [M.coord_e, hi] using this
  exact not_finite_iff_infinite.2 inferInstance hli.finite_of_isNoetherian

theorem separableFrechetSpace [CompleteSpace X] : SeparableFrechetSpace 𝕜 X := by
  have hs : TopologicalSpace.IsSeparable (Submodule.span 𝕜 (range M.e) : Set X) :=
    (countable_range M.e).isSeparable.span
  have : TopologicalSpace.SeparableSpace X := by
    rw [← TopologicalSpace.isSeparable_univ_iff, ← M.dense_span.closure_eq]
    exact hs.closure
  exact separableFrechetSpace_of_banach M.not_finiteDimensional

/-- `(Tⁿ x)_m = 2 ^ (d(m+n) - d(m)) x_{m+n}`. -/
theorem coord_pow (n : ℕ) : ∀ (m : ℕ) (x : X), M.coord m ((T ^ n) x) =
    (((2 : ℝ) ^ (distTo D (m + n) - distTo D m) : ℝ) : 𝕜) * M.coord (m + n) x := by
  induction n with
  | zero => intro m x; simp
  | succ n ih =>
    intro m x
    rw [pow_succ, mul_apply_eq_comp, ih, M.coord_apply, ← mul_assoc, ← RCLike.ofReal_mul, weight,
      ← Real.rpow_add two_pos, add_assoc]
    congr 3
    ring

/-- `Tⁿ e_{j+n} = 2 ^ (d(j+n) - d(j)) e_j`. -/
theorem pow_e (n j : ℕ) : (T ^ n) (M.e (j + n)) =
    (((2 : ℝ) ^ (distTo D (j + n) - distTo D j) : ℝ) : 𝕜) • M.e j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_apply_eq_comp, ← add_assoc, M.apply_e_succ, map_smul, ih, smul_smul,
      ← RCLike.ofReal_mul, weight, ← Real.rpow_add two_pos]
    congr 3
    ring

theorem pow_e_eq_zero {j n : ℕ} (h : j < n) : (T ^ n) (M.e j) = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [show j + k + 1 = k + 1 + j by ring, pow_add, mul_apply_eq_comp]
  have h1 := M.pow_e j 0
  rw [zero_add] at h1
  rw [h1, map_smul, pow_succ, mul_apply_eq_comp, M.apply_e_zero, map_zero, smul_zero]

/-- **Lemma 1(a)**: every return set of `T_D` contains `{n : d(n) ≥ k}` for some `k`. -/
theorem exists_le_distTo_subset (hD : (0 : ℤ) ∈ D) {U V : Set X} (hU : IsOpen U)
    (hUne : U.Nonempty) (hV : IsOpen V) (hVne : V.Nonempty) :
    ∃ k : ℕ, {n : ℕ | (k : ℝ) ≤ distTo D n} ⊆ returnSet T U V := by
  obtain ⟨x, hxU, hx⟩ := M.dense_span.inter_open_nonempty U hU hUne
  obtain ⟨y, hyV, hy⟩ := M.dense_span.inter_open_nonempty V hV hVne
  have hxJ : ∃ J : ℕ, ∀ n, J ≤ n → (T ^ n) x = 0 := by
    clear hxU
    refine Submodule.span_induction ?_ ⟨0, by simp⟩ ?_ ?_ hx
    · rintro _ ⟨j, rfl⟩
      exact ⟨j + 1, fun n hn => M.pow_e_eq_zero hn⟩
    · rintro a b _ _ ⟨J, hJ⟩ ⟨J', hJ'⟩
      refine ⟨max J J', fun n hn => ?_⟩
      rw [map_add, hJ n (le_of_max_le_left hn), hJ' n (le_of_max_le_right hn), add_zero]
    · rintro c a _ ⟨J, hJ⟩
      exact ⟨J, fun n hn => by rw [map_smul, hJ n hn, smul_zero]⟩
  have hyC : ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∃ z, (T ^ n) z = y ∧ ‖z‖ ≤ C * 2 ^ (-distTo D n) := by
    clear hyV
    refine Submodule.span_induction ?_ ⟨0, le_rfl, fun n => ⟨0, by simp⟩⟩ ?_ ?_ hy
    · rintro _ ⟨j, rfl⟩
      refine ⟨2 ^ (distTo D j + j), by positivity, fun n => ?_⟩
      have hpos : (0 : ℝ) < 2 ^ (distTo D (j + n) - distTo D j) := Real.rpow_pos_of_pos two_pos _
      refine ⟨((((2 : ℝ) ^ (distTo D (j + n) - distTo D j))⁻¹ : ℝ) : 𝕜) • M.e (j + n), ?_, ?_⟩
      · rw [map_smul, M.pow_e, smul_smul, ← RCLike.ofReal_mul, inv_mul_cancel₀ hpos.ne',
          RCLike.ofReal_one, one_smul]
      · rw [norm_smul, RCLike.norm_ofReal, abs_of_pos (inv_pos.2 hpos), ← Real.rpow_neg two_pos.le,
          ← Real.rpow_add two_pos]
        calc _ ≤ (2 : ℝ) ^ (-(distTo D (j + n) - distTo D j)) * 1 :=
              mul_le_mul_of_nonneg_left (M.norm_e _) (by positivity)
          _ = (2 : ℝ) ^ (-(distTo D (j + n) - distTo D j)) := mul_one _
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two (by
              have := distTo_le_add D n j
              linarith)
    · rintro a b _ _ ⟨C, hC, h⟩ ⟨C', hC', h'⟩
      refine ⟨C + C', by positivity, fun n => ?_⟩
      obtain ⟨z, hz, hz1⟩ := h n
      obtain ⟨z', hz', hz1'⟩ := h' n
      refine ⟨z + z', by rw [map_add, hz, hz'], ?_⟩
      rw [add_mul]
      exact (norm_add_le _ _).trans (add_le_add hz1 hz1')
    · rintro c a _ ⟨C, hC, h⟩
      refine ⟨‖c‖ * C, by positivity, fun n => ?_⟩
      obtain ⟨z, hz, hz1⟩ := h n
      refine ⟨c • z, by rw [map_smul, hz], ?_⟩
      rw [norm_smul, mul_assoc]
      exact mul_le_mul_of_nonneg_left hz1 (norm_nonneg c)
  obtain ⟨J, hJ⟩ := hxJ
  obtain ⟨C, hC, hz⟩ := hyC
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU x hxU
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt (C / ε) (one_lt_two (α := ℝ))
  refine ⟨max J K, fun n hn => ?_⟩
  have hn' : ((max J K : ℕ) : ℝ) ≤ distTo D n := hn
  have hJn : J ≤ n := by
    have := hn'.trans (distTo_le hD n)
    exact (le_max_left _ _).trans (by exact_mod_cast this)
  have hKn : (K : ℝ) ≤ distTo D n := le_trans (by exact_mod_cast le_max_right J K) hn'
  obtain ⟨z, hz, hz1⟩ := hz n
  refine mem_returnSet.2 ⟨x + z, hball ?_, by rwa [map_add, hJ n hJn, zero_add, hz]⟩
  rw [mem_ball_iff_norm, add_sub_cancel_left]
  have h2K : (2 : ℝ) ^ K ≤ 2 ^ distTo D n := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le one_le_two hKn
  refine hz1.trans_lt ?_
  rw [Real.rpow_neg two_pos.le, ← div_eq_mul_inv, div_lt_iff₀ (by positivity)]
  rw [div_lt_iff₀ hε] at hK
  nlinarith

/-- **Lemma 1(b)**: the return set of `T_D` for `U₀ = {x : ‖x‖ < 1/2}` and `V₀ = {y : |y₀| > 1/2}`
is disjoint from `D`. -/
theorem notMem_of_mem_returnSet (hD : (0 : ℤ) ∈ D) {n : ℕ}
    (hn : n ∈ returnSet T {x | ‖x‖ < 1 / 2} {y | 1 / 2 < ‖M.coord 0 y‖}) : (n : ℤ) ∉ D := by
  intro hnD
  obtain ⟨x, hx, hx'⟩ := mem_returnSet.1 hn
  have h0 : distTo D 0 = 0 := distTo_eq_zero (by simpa using hD)
  have h1 := M.coord_pow n 0 x
  rw [zero_add, distTo_eq_zero hnD, h0, sub_zero, Real.rpow_zero, RCLike.ofReal_one, one_mul] at h1
  have h2 : 1 / 2 < ‖M.coord 0 ((T ^ n) x)‖ := hx'
  rw [h1] at h2
  have h3 : ‖x‖ < 1 / 2 := hx
  linarith [M.norm_coord n x]

/-- The sets of Lemma 1(b) are open and non-empty. -/
theorem isOpen_nonempty_of_lemma_one : IsOpen {x : X | ‖x‖ < 1 / 2} ∧ {x : X | ‖x‖ < 1 / 2}.Nonempty ∧
    IsOpen {y : X | 1 / 2 < ‖M.coord 0 y‖} ∧ {y : X | 1 / 2 < ‖M.coord 0 y‖}.Nonempty := by
  have hcont : Continuous (M.coord 0) :=
    AddMonoidHomClass.continuous_of_bound (M.coord 0) 1 (by simpa using M.norm_coord 0)
  refine ⟨isOpen_lt continuous_norm continuous_const, ⟨0, by simp⟩,
    isOpen_lt continuous_const hcont.norm, ⟨M.e 0, ?_⟩⟩
  simp only [mem_ofPred_eq, M.coord_e, ite_true, norm_one]
  norm_num

end ShiftModel

end Banach

/-- The shift can be moved to a copy of the space in a higher universe. -/
theorem ShiftModel.exists_ulift.{u, v, w} {𝕜 : Type w} [RCLike 𝕜] {X : Type u} [NormedAddCommGroup X]
    [NormedSpace 𝕜 X] {D : Set ℤ} {T : X →L[𝕜] X} (M : ShiftModel 𝕜 D T) :
    ∃ T' : ULift.{v} X →L[𝕜] ULift.{v} X, Nonempty (ShiftModel 𝕜 D T') := by
  let φ : ULift.{v} X ≃ₗᵢ[𝕜] X := LinearIsometryEquiv.ulift 𝕜 X
  let ψ : X →L[𝕜] ULift.{v} X := φ.symm.toContinuousLinearEquiv
  let χ : ULift.{v} X →L[𝕜] X := φ.toContinuousLinearEquiv
  have hχψ : ∀ x, χ (ψ x) = x := fun x => φ.apply_symm_apply x
  refine ⟨ψ ∘L T ∘L χ, ⟨{
    e := fun n => ψ (M.e n)
    coord := fun n => (M.coord n).comp χ.toLinearMap
    norm_e := fun n => (φ.symm.norm_map _).trans_le (M.norm_e n)
    coord_e := fun m n => by
      rw [← M.coord_e m n]
      exact congrArg (M.coord m) (hχψ _)
    norm_coord := fun n x => (M.norm_coord n _).trans_eq (φ.norm_map x)
    coord_apply := fun n x => by
      rw [← ContinuousLinearMap.coe_coe]
      exact (congrArg (M.coord n) (hχψ _)).trans (M.coord_apply n (χ x))
    apply_e_zero := by
      change ψ (T (χ (ψ (M.e 0)))) = 0
      rw [hχψ, M.apply_e_zero, map_zero]
    apply_e_succ := fun n => by
      change ψ (T (χ (ψ (M.e (n + 1))))) = _
      rw [hχψ, M.apply_e_succ, map_smul]
    dense_span := ?_ }⟩⟩
  have h1 : DenseRange ψ := φ.symm.surjective.denseRange
  have h2 := h1.dense_image ψ.continuous M.dense_span
  have h3 : (ψ '' (Submodule.span 𝕜 (range M.e) : Set X)) =
      (Submodule.span 𝕜 (range fun n => ψ (M.e n)) : Set (ULift.{v} X)) := by
    have := Submodule.map_span ψ.toLinearMap (range M.e)
    rw [← range_comp] at this
    exact congrArg (fun S : Submodule 𝕜 (ULift.{v} X) => (S : Set (ULift.{v} X))) this
  rwa [h3] at h2

section Czero

variable (𝕜 : Type*) [RCLike 𝕜]

/-- The operator `T_D : (x₀, x₁, …) ↦ (w₁ x₁, w₂ x₂, …)` on `c₀(ℕ₀)`. -/
noncomputable def shiftCzero (D : Set ℤ) : C₀(ℕ, 𝕜) →L[𝕜] C₀(ℕ, 𝕜) :=
  LinearMap.mkContinuous
    { toFun := fun x =>
        { toFun := fun n => (weight D n : 𝕜) * x (n + 1)
          continuous_toFun := continuous_of_discreteTopology
          zero_at_infty' := by
            have h0 := zero_at_infty x
            rw [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop] at h0 ⊢
            have h1 := ((Filter.tendsto_add_atTop_iff_nat 1).2 h0).norm.const_mul 2
            rw [norm_zero, mul_zero] at h1
            exact squeeze_zero_norm (fun n => norm_weight_mul_le D n _) h1 }
      map_add' := fun x y => by ext n; simp [mul_add]
      map_smul' := fun c x => by ext n; simp [mul_left_comm] } 2 fun x => by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    refine (BoundedContinuousFunction.norm_le (by positivity)).2 fun n => ?_
    refine (norm_weight_mul_le D n (x (n + 1))).trans ?_
    exact mul_le_mul_of_nonneg_left (x.toBCF.norm_coe_le_norm (n + 1)) two_pos.le

@[simp] theorem shiftCzero_apply (D : Set ℤ) (x : C₀(ℕ, 𝕜)) (n : ℕ) :
    shiftCzero 𝕜 D x n = (weight D n : 𝕜) * x (n + 1) := rfl

/-- The unit vector `e_n` of `c₀(ℕ₀)`. -/
noncomputable def czeroSingle (n : ℕ) : C₀(ℕ, 𝕜) where
  toFun := fun m => if m = n then 1 else 0
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop n] with m hm
    exact (ite_eq_right hm.ne').symm

theorem czeroSingle_apply (n m : ℕ) : czeroSingle 𝕜 n m = if m = n then 1 else 0 := rfl

/-- The shift on `c₀(ℕ₀)` has the properties used in Lemma 1. -/
noncomputable def shiftModelCzero (D : Set ℤ) : ShiftModel 𝕜 D (shiftCzero 𝕜 D) where
  e := czeroSingle 𝕜
  coord := fun n => { toFun := fun x => x n, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  norm_e := fun n => by
    rw [← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    refine (BoundedContinuousFunction.norm_le zero_le_one).2 fun m => ?_
    change ‖(if m = n then 1 else 0 : 𝕜)‖ ≤ 1
    split_ifs <;> simp
  coord_e := fun m n => rfl
  norm_coord := fun n x => x.toBCF.norm_coe_le_norm n
  coord_apply := fun n x => rfl
  apply_e_zero := by
    ext n
    simp [czeroSingle_apply]
  apply_e_succ := fun n => by
    ext m
    change (weight D m : 𝕜) * (if m + 1 = n + 1 then 1 else 0) =
      (weight D n : 𝕜) * (if m = n then 1 else 0)
    by_cases h : m = n
    · subst h; simp
    · simp [h]
  dense_span := by
    rw [Metric.dense_iff]
    intro x ε hε
    have h0 := zero_at_infty x
    rw [Filter.cocompact_eq_cofinite, Nat.cofinite_eq_atTop] at h0
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h0 (ε / 2) (half_pos hε)
    let y : C₀(ℕ, 𝕜) := ∑ i ∈ Finset.range N, x i • czeroSingle 𝕜 i
    refine ⟨y, ?_, Submodule.sum_mem _ fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)⟩
    have hy : ∀ m, y m = if m < N then x m else 0 := by
      intro m
      have h1 : y m = ∑ i ∈ Finset.range N, x i * (if m = i then 1 else 0) := by
        have : ∀ s : Finset ℕ, (∑ i ∈ s, x i • czeroSingle 𝕜 i : C₀(ℕ, 𝕜)) m =
            ∑ i ∈ s, x i * (if m = i then 1 else 0) := by
          intro s
          induction s using Finset.induction_on with
          | empty => rfl
          | insert a s ha ih =>
            rw [Finset.sum_insert ha, Finset.sum_insert ha, ZeroAtInftyContinuousMap.add_apply, ih]
            rfl
        exact this _
      rw [h1]
      simp
    rw [Metric.mem_ball, dist_eq_norm, ← ZeroAtInftyContinuousMap.norm_toBCF_eq_norm]
    refine lt_of_le_of_lt ((BoundedContinuousFunction.norm_le (half_pos hε).le).2 fun m => ?_)
      (half_lt_self hε)
    change ‖y m - x m‖ ≤ ε / 2
    rw [hy]
    split_ifs with h
    · simpa using (half_pos hε).le
    · have := hN m (not_lt.1 h)
      rw [dist_zero_right] at this
      simpa using this.le

end Czero

section EllP

variable (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)]

theorem toReal_pos_of_ne_top {p : ℝ≥0∞} [h : Fact (1 ≤ p)] (hp : p ≠ ∞) : 0 < p.toReal :=
  ENNReal.toReal_pos (zero_lt_one.trans_le h.out).ne' hp

theorem sum_shift_le {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) (D : Set ℤ)
    (x : lp (fun _ : ℕ => 𝕜) p) (s : Finset ℕ) :
    ∑ n ∈ s, ‖(weight D n : 𝕜) * x (n + 1)‖ ^ p.toReal ≤ (2 * ‖x‖) ^ p.toReal := by
  have hp0 := toReal_pos_of_ne_top hp
  calc ∑ n ∈ s, ‖(weight D n : 𝕜) * x (n + 1)‖ ^ p.toReal
      ≤ ∑ n ∈ s, 2 ^ p.toReal * ‖x (n + 1)‖ ^ p.toReal := by
        refine Finset.sum_le_sum fun n _ => ?_
        rw [← Real.mul_rpow two_pos.le (norm_nonneg _)]
        exact Real.rpow_le_rpow (norm_nonneg _) (norm_weight_mul_le D n _) hp0.le
    _ = 2 ^ p.toReal * ∑ n ∈ s.map (addRightEmbedding 1), ‖x n‖ ^ p.toReal := by
        rw [Finset.sum_map, Finset.mul_sum]; rfl
    _ ≤ 2 ^ p.toReal * ‖x‖ ^ p.toReal :=
        mul_le_mul_of_nonneg_left (lp.sum_rpow_le_norm_rpow hp0 x _) (by positivity)
    _ = _ := (Real.mul_rpow two_pos.le (norm_nonneg _)).symm

/-- The operator `T_D : (x₀, x₁, …) ↦ (w₁ x₁, w₂ x₂, …)` on `ℓ^p(ℕ₀)`, `1 ≤ p < ∞`. -/
noncomputable def shiftLp (hp : p ≠ ∞) (D : Set ℤ) :
    lp (fun _ : ℕ => 𝕜) p →L[𝕜] lp (fun _ : ℕ => 𝕜) p :=
  LinearMap.mkContinuous
    { toFun := fun x => ⟨fun n => (weight D n : 𝕜) * x (n + 1),
        memℓp_gen' (sum_shift_le 𝕜 hp D x)⟩
      map_add' := fun x y => by
        ext n
        change (weight D n : 𝕜) * (x (n + 1) + y (n + 1)) = _
        rw [mul_add]; rfl
      map_smul' := fun c x => by
        ext n
        change (weight D n : 𝕜) * (c * x (n + 1)) = c * ((weight D n : 𝕜) * x (n + 1))
        ring } 2 fun x =>
    lp.norm_le_of_forall_sum_le (toReal_pos_of_ne_top hp) (by positivity) (sum_shift_le 𝕜 hp D x)

@[simp] theorem shiftLp_apply (hp : p ≠ ∞) (D : Set ℤ) (x : lp (fun _ : ℕ => 𝕜) p) (n : ℕ) :
    shiftLp 𝕜 p hp D x n = (weight D n : 𝕜) * x (n + 1) := rfl

/-- The shift on `ℓ^p(ℕ₀)` has the properties used in Lemma 1. -/
noncomputable def shiftModelLp (hp : p ≠ ∞) (D : Set ℤ) :
    ShiftModel 𝕜 D (shiftLp 𝕜 p hp D) where
  e := fun n => lp.single p n (1 : 𝕜)
  coord := fun n => { toFun := fun x => x n, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  norm_e := fun n => by
    rw [lp.norm_single (zero_lt_one.trans_le Fact.out), norm_one]
  coord_e := fun m n => by
    change (lp.single p n (1 : 𝕜) : ∀ _ : ℕ, 𝕜) m = _
    rw [lp.single_apply, Pi.single_apply]
  norm_coord := fun n x => lp.norm_apply_le_norm (zero_lt_one.trans_le Fact.out).ne' x n
  coord_apply := fun n x => rfl
  apply_e_zero := by
    ext n
    rw [shiftLp_apply, lp.single_apply, Pi.single_apply]
    simp
  apply_e_succ := fun n => by
    ext m
    rw [shiftLp_apply, lp.coeFn_smul, Pi.smul_apply, lp.single_apply, lp.single_apply,
      Pi.single_apply, Pi.single_apply]
    by_cases h : m = n
    · subst h; simp
    · simp [h]
  dense_span := by
    intro x
    refine mem_closure_of_tendsto (lp.hasSum_single hp x) (Filter.Eventually.of_forall fun s => ?_)
    refine Submodule.sum_mem _ fun i _ => ?_
    have : lp.single p i (x i) = x i • lp.single (E := fun _ : ℕ => 𝕜) p i (1 : 𝕜) := by
      rw [← lp.single_smul, smul_eq_mul, mul_one]
    rw [this]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

end EllP

end WeaklyDisjointOperators
