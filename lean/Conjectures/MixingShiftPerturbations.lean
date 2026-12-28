import Conjectures.MixingShiftPerturbations.Criterion
import Mathlib.Analysis.Normed.Lp.lpSpace
import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-!
# Mixing operators are dense among the perturbations `I + B_w`

J. Li and Q. Liao, *Typical dynamical properties of operators on ℓ_p*, arXiv:2609.10957v2,
Question 5.9, ask whether the mixing operators are dense in the family of all `I + B_w`,
`w ∈ c₀(ℤ)`, on `ℓ^p(ℤ)`, `1 < p < ∞`, with the operator norm. Here
`B_w e_k = w_k e_(k-1)` is the bilateral weighted backward shift.

This file proves that they are, on `ℓ^p(ℤ)` for `1 ≤ p < ∞` and on `c₀(ℤ)`, over the real or the
complex numbers. The perturbed weight can be chosen simultaneously for all these spaces.

* `dense_isMixing_lp`, `dense_isMixing_c0`: the answer to the question.
* `exists_weight_isMixing`: the statement for the weights.
* `norm_lpShift_sub`, `norm_c0Shift_sub`: the family is an isometric copy of `c₀(ℤ)`.
* `dense_isTopologicallyErgodic_lp`, `dense_isMildlyMixing_lp`: the two larger classes.

The space `c₀(ℤ)` is Mathlib's `C₀(ℤ, 𝕜)` for the discrete space `ℤ`.
-/

open Filter Topology ZeroAtInfty
open scoped ENNReal

universe v

namespace MixingShiftPerturbations

variable {𝕜 : Type*} [RCLike 𝕜]

/-! ### The space `c₀(ℤ)` -/

lemma c0_norm_apply_le (w : C₀(ℤ, 𝕜)) (j : ℤ) : ‖w j‖ ≤ ‖w‖ := w.toBCF.norm_coe_le_norm j

lemma c0_norm_le {w : C₀(ℤ, 𝕜)} {C : ℝ} (hC : 0 ≤ C) (h : ∀ j, ‖w j‖ ≤ C) : ‖w‖ ≤ C :=
  (BoundedContinuousFunction.norm_le (f := w.toBCF) hC).2 h

/-- The unit vector `e_k` of `c₀(ℤ)`. -/
def c0Basis (𝕜 : Type*) [RCLike 𝕜] (k : ℤ) : C₀(ℤ, 𝕜) where
  toFun := Pi.single k 1
  continuous_toFun := continuous_of_discreteTopology
  zero_at_infty' := by
    rw [cocompact_eq_cofinite]
    refine tendsto_nhds_of_eventually_eq ?_
    filter_upwards [(Set.finite_singleton k).compl_mem_cofinite] with j hj
    exact Pi.single_eq_of_ne hj _

@[simp] lemma c0Basis_apply (k j : ℤ) : c0Basis 𝕜 k j = if j = k then 1 else 0 := by
  change (Pi.single k 1 : ℤ → 𝕜) j = _
  rw [Pi.single_apply]

/-- The bilateral weighted backward shift `B_w` on `c₀(ℤ)`: `(B_w x)_j = w_(j+1) x_(j+1)`. -/
noncomputable def c0Shift (w : C₀(ℤ, 𝕜)) : C₀(ℤ, 𝕜) →L[𝕜] C₀(ℤ, 𝕜) :=
  LinearMap.mkContinuous
    { toFun := fun x ↦
        { toFun := fun j ↦ w (j + 1) * x (j + 1)
          continuous_toFun := continuous_of_discreteTopology
          zero_at_infty' := (w * x).zero_at_infty'.comp
            (Homeomorph.addRight (1 : ℤ)).isClosedEmbedding.tendsto_cocompact }
      map_add' := fun x y ↦ by ext j; exact mul_add _ _ _
      map_smul' := fun c x ↦ by ext j; exact mul_left_comm _ _ _ }
    ‖w‖ fun x ↦ c0_norm_le (by positivity) fun j ↦ by
      change ‖w (j + 1) * x (j + 1)‖ ≤ _
      rw [norm_mul]
      exact mul_le_mul (c0_norm_apply_le _ _) (c0_norm_apply_le _ _) (norm_nonneg _) (norm_nonneg _)

lemma c0Shift_apply (w x : C₀(ℤ, 𝕜)) (j : ℤ) : c0Shift w x j = w (j + 1) * x (j + 1) := rfl

/-! ### The spaces `ℓ^p(ℤ)` -/

section lp

variable {p : ℝ≥0∞}

lemma memℓp_shift (w : C₀(ℤ, 𝕜)) (x : lp (fun _ : ℤ ↦ 𝕜) p) [Fact (1 ≤ p)] :
    Memℓp (fun j : ℤ ↦ w (j + 1) * x (j + 1)) p := by
  rcases eq_or_ne p ∞ with rfl | hp
  · refine memℓp_infty ⟨‖w‖ * ‖x‖, ?_⟩
    rintro _ ⟨j, rfl⟩
    simp only [norm_mul]
    exact mul_le_mul (c0_norm_apply_le _ _) (lp.norm_apply_le_norm (by simp) _ _) (norm_nonneg _)
      (norm_nonneg _)
  · have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
    refine memℓp_gen ?_
    have h1 := (((lp.memℓp x).summable hp0).comp_injective (add_left_injective (1 : ℤ))).mul_left
      (‖w‖ ^ p.toReal)
    refine h1.of_nonneg_of_le (fun _ ↦ by positivity) fun j ↦ ?_
    rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
    simp only [Function.comp_apply]
    gcongr
    exact c0_norm_apply_le _ _

variable [Fact (1 ≤ p)]

/-- The bilateral weighted backward shift `B_w` on `ℓ^p(ℤ)`: `(B_w x)_j = w_(j+1) x_(j+1)`. -/
noncomputable def lpShift (p : ℝ≥0∞) [Fact (1 ≤ p)] (w : C₀(ℤ, 𝕜)) :
    lp (fun _ : ℤ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℤ ↦ 𝕜) p :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ ⟨fun j ↦ w (j + 1) * x (j + 1), memℓp_shift w x⟩
      map_add' := fun x y ↦ by ext j; exact mul_add _ _ _
      map_smul' := fun c x ↦ by ext j; exact mul_left_comm _ _ _ }
    ‖w‖ fun x ↦ by
      rcases eq_or_ne p ∞ with rfl | hp
      · refine lp.norm_le_of_forall_le (by positivity) fun j ↦ ?_
        change ‖w (j + 1) * x (j + 1)‖ ≤ _
        rw [norm_mul]
        exact mul_le_mul (c0_norm_apply_le _ _) (lp.norm_apply_le_norm (by simp) _ _)
          (norm_nonneg _) (norm_nonneg _)
      · have hp0 : 0 < p.toReal := ENNReal.toReal_pos (zero_lt_one.trans_le Fact.out).ne' hp
        refine lp.norm_le_of_forall_sum_le hp0 (by positivity) fun s ↦ ?_
        calc ∑ j ∈ s, ‖w (j + 1) * x (j + 1)‖ ^ p.toReal
            ≤ ∑ j ∈ s, ‖w‖ ^ p.toReal * ‖x (j + 1)‖ ^ p.toReal := by
              refine Finset.sum_le_sum fun j _ ↦ ?_
              rw [norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _)]
              gcongr
              exact c0_norm_apply_le _ _
          _ = ‖w‖ ^ p.toReal * ∑ j ∈ s.map (addRightEmbedding 1), ‖x j‖ ^ p.toReal := by
              rw [← Finset.mul_sum, Finset.sum_map]; rfl
          _ ≤ ‖w‖ ^ p.toReal * ‖x‖ ^ p.toReal := by
              gcongr
              exact lp.sum_rpow_le_norm_rpow hp0 x _
          _ = (‖w‖ * ‖x‖) ^ p.toReal := (Real.mul_rpow (norm_nonneg _) (norm_nonneg _)).symm

lemma lpShift_apply (w : C₀(ℤ, 𝕜)) (x : lp (fun _ : ℤ ↦ 𝕜) p) (j : ℤ) :
    lpShift p w x j = w (j + 1) * x (j + 1) := rfl

/-- The unit vector `e_k` of `ℓ^p(ℤ)`. -/
noncomputable def lpBasis (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) (k : ℤ) : lp (fun _ : ℤ ↦ 𝕜) p :=
  lp.single p k 1

omit [Fact (1 ≤ p)] in
lemma lpBasis_apply (k j : ℤ) : lpBasis 𝕜 p k j = if j = k then 1 else 0 := by
  rw [lpBasis, lp.single_apply, Pi.single_apply]

end lp

/-! ### Shift families -/

/-- `B_w e_k = w_k e_(k-1)` on `c₀(ℤ)`. -/
theorem c0Shift_basis (w : C₀(ℤ, 𝕜)) (k : ℤ) :
    c0Shift w (c0Basis 𝕜 k) = w k • c0Basis 𝕜 (k - 1) := by
  ext j
  rw [c0Shift_apply, ZeroAtInftyContinuousMap.smul_apply, c0Basis_apply, c0Basis_apply, smul_eq_mul]
  by_cases h : j + 1 = k
  · rw [ite_eq_left h, ite_eq_left (by omega), h]
  · rw [ite_eq_right h, ite_eq_right (by omega), mul_zero, mul_zero]

/-- `B_w e_k = w_k e_(k-1)` on `ℓ^p(ℤ)`. -/
theorem lpShift_basis {p : ℝ≥0∞} [Fact (1 ≤ p)] (w : C₀(ℤ, 𝕜)) (k : ℤ) :
    lpShift p w (lpBasis 𝕜 p k) = w k • lpBasis 𝕜 p (k - 1) := by
  ext j
  rw [lpShift_apply, lp.coeFn_smul, Pi.smul_apply, lpBasis_apply, lpBasis_apply, smul_eq_mul]
  by_cases h : j + 1 = k
  · rw [ite_eq_left h, ite_eq_left (by omega), h]
  · rw [ite_eq_right h, ite_eq_right (by omega), mul_zero, mul_zero]

lemma norm_c0Basis (k : ℤ) : ‖c0Basis 𝕜 k‖ = 1 := by
  refine le_antisymm (c0_norm_le zero_le_one fun j ↦ ?_) ?_
  · rw [c0Basis_apply]; split_ifs <;> simp
  · simpa using c0_norm_apply_le (c0Basis 𝕜 k) k

lemma norm_lpBasis {p : ℝ≥0∞} [Fact (1 ≤ p)] (k : ℤ) : ‖lpBasis 𝕜 p k‖ = 1 := by
  rw [lpBasis, lp.norm_single (zero_lt_one.trans_le Fact.out), norm_one]

/-- The operator norm of a weighted shift is at least the norm of the weight. -/
lemma norm_weight_le {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] {e : ℤ → X}
    (he : ∀ j, ‖e j‖ = 1) {w : C₀(ℤ, 𝕜)} {T : X →L[𝕜] X} (hT : ∀ j, T (e j) = w j • e (j - 1)) :
    ‖w‖ ≤ ‖T‖ := by
  refine c0_norm_le (norm_nonneg _) fun j ↦ ?_
  have h := T.le_opNorm (e j)
  rwa [hT, norm_smul, he, he, mul_one, mul_one] at h

lemma c0Shift_sub (w v : C₀(ℤ, 𝕜)) : c0Shift w - c0Shift v = c0Shift (w - v) := by
  ext x j
  exact (sub_mul (w (j + 1)) (v (j + 1)) (x (j + 1))).symm

lemma lpShift_sub {p : ℝ≥0∞} [Fact (1 ≤ p)] (w v : C₀(ℤ, 𝕜)) :
    lpShift p w - lpShift p v = lpShift p (w - v) := by
  ext x j
  exact (sub_mul (w (j + 1)) (v (j + 1)) (x (j + 1))).symm

/-- `‖B_w - B_v‖ = ‖w - v‖_∞` on `c₀(ℤ)`. -/
theorem norm_c0Shift_sub (w v : C₀(ℤ, 𝕜)) : ‖c0Shift w - c0Shift v‖ = ‖w - v‖ := by
  rw [c0Shift_sub]
  exact le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _)
    (norm_weight_le norm_c0Basis (c0Shift_basis _))

/-- `‖B_w - B_v‖ = ‖w - v‖_∞` on `ℓ^p(ℤ)`. -/
theorem norm_lpShift_sub {p : ℝ≥0∞} [Fact (1 ≤ p)] (w v : C₀(ℤ, 𝕜)) :
    ‖lpShift p w - lpShift p v‖ = ‖w - v‖ := by
  rw [lpShift_sub]
  exact le_antisymm (LinearMap.mkContinuous_norm_le _ (norm_nonneg _) _)
    (norm_weight_le norm_lpBasis (lpShift_basis _))

/-- The finitely supported vectors are dense in `ℓ^p(ℤ)`, `p < ∞`. -/
lemma dense_span_lpBasis {p : ℝ≥0∞} [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    Dense (Submodule.span 𝕜 (Set.range (lpBasis 𝕜 p)) : Set (lp (fun _ : ℤ ↦ 𝕜) p)) := by
  intro x
  refine mem_closure_of_tendsto (lp.hasSum_single hp x) (Eventually.of_forall fun s ↦ ?_)
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  have h : lp.single p j (x j) = x j • lpBasis 𝕜 p j := by
    rw [lpBasis, ← lp.single_smul, smul_eq_mul, mul_one]
  rw [h]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

/-- The finitely supported vectors are dense in `c₀(ℤ)`. -/
lemma dense_span_c0Basis :
    Dense (Submodule.span 𝕜 (Set.range (c0Basis 𝕜)) : Set C₀(ℤ, 𝕜)) := by
  intro x
  refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
  have hx : Tendsto x cofinite (𝓝 0) := cocompact_eq_cofinite ℤ ▸ x.zero_at_infty'
  have hfin : {j | ¬ ‖x j‖ < ε / 2}.Finite :=
    (tendsto_zero_iff_norm_tendsto_zero.1 hx).eventually_lt_const (half_pos hε)
  refine ⟨∑ k ∈ hfin.toFinset, x k • c0Basis 𝕜 k, Submodule.sum_mem _ fun j _ ↦
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩), ?_⟩
  rw [dist_eq_norm]
  refine (c0_norm_le (half_pos hε).le fun j ↦ ?_).trans_lt (half_lt_self hε)
  have hsum : (∑ k ∈ hfin.toFinset, x k • c0Basis 𝕜 k) j =
      ∑ k ∈ hfin.toFinset, x k * if j = k then 1 else 0 := by
    have h := map_sum
      ({ toFun := fun f ↦ f j, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } : C₀(ℤ, 𝕜) →+ 𝕜)
      (fun k ↦ x k • c0Basis 𝕜 k) hfin.toFinset
    refine h.trans (Finset.sum_congr rfl fun k _ ↦ ?_)
    change x k * c0Basis 𝕜 k j = _
    rw [c0Basis_apply]
  rw [ZeroAtInftyContinuousMap.sub_apply, hsum]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Set.Finite.mem_toFinset,
    Set.mem_ofPred_eq]
  split_ifs with h
  · rw [sub_zero]
    exact h.le
  · simpa using (half_pos hε).le

/-! ### The theorem -/

/-- **Choice of the weights.** Every `v ∈ c₀(ℤ)` has, within any `ε > 0`, a weight `w ∈ c₀(ℤ)` such
that `1 + T` is mixing on every normed space with vectors `e j` of norm at most one and dense span,
for every bounded operator `T` with `T (e j) = w j • e (j - 1)`. The weight is chosen before the
space. -/
theorem exists_weight_isMixing (v : C₀(ℤ, 𝕜)) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : C₀(ℤ, 𝕜), ‖w - v‖ < ε ∧
      ∀ (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X] (e : ℤ → X), (∀ j, ‖e j‖ ≤ 1) →
        Dense (Submodule.span 𝕜 (Set.range e) : Set X) → ∀ T : X →L[𝕜] X,
        (∀ j, T (e j) = w j • e (j - 1)) → IsMixing (1 + T) := by
  have hv : Tendsto v cofinite (𝓝 0) := cocompact_eq_cofinite ℤ ▸ v.zero_at_infty'
  -- the small numbers that replace the zero weights
  let c : ℤ → ℝ := fun j ↦ ε / 4 * (1 / 2) ^ j.natAbs
  have hc0 : ∀ j, 0 < c j := fun j ↦ by positivity
  have hcε : ∀ j, c j ≤ ε / 4 := fun j ↦
    mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
  have hc : Tendsto c cofinite (𝓝 0) := by
    have h1 : Tendsto Int.natAbs cofinite atTop := by
      rw [← Nat.cofinite_eq_atTop]
      refine Tendsto.cofinite_of_finite_preimage_singleton fun n ↦ ?_
      refine (Set.finite_Icc (-(n : ℤ)) n).subset fun j hj ↦ ?_
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hj
      simp only [Set.mem_Icc]
      omega
    have h2 := ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).comp h1).const_mul (ε / 4)
    rwa [mul_zero] at h2
  -- far to the left the given weights are small
  obtain ⟨m, hm⟩ : ∃ m : ℕ, ∀ j : ℤ, j ≤ -(m : ℤ) → ‖v j‖ < ε / 4 := by
    have hfin : {j | ¬ ‖v j‖ < ε / 4}.Finite :=
      (tendsto_zero_iff_norm_tendsto_zero.1 hv).eventually_lt_const (by positivity)
    obtain ⟨b, hb⟩ := hfin.bddBelow
    refine ⟨b.natAbs + 1, fun j hj ↦ ?_⟩
    by_contra h
    have := hb h
    omega
  set A : ℝ := ‖v‖ + ε + 1 with hA
  have hA1 : 1 ≤ A := by linarith [norm_nonneg v]
  obtain ⟨w, hwr, hwl⟩ := exists_left_extension
    (fun j ↦ if v j = 0 then ((c j : ℝ) : 𝕜) else v j) m
    (fun k w ↦ ((min (leftThreshold A k w) (c (-(k : ℤ))) : ℝ) : 𝕜))
    (fun k w w' h ↦ by rw [leftThreshold_congr A h])
  have hpos : ∀ k : ℕ, 0 < min (leftThreshold A k w) (c (-(k : ℤ))) := fun k ↦
    lt_min (leftThreshold_pos (by linarith) k w) (hc0 _)
  have hleft : ∀ j : ℤ, j ≤ -(m : ℤ) → ∃ k : ℕ, m ≤ k ∧ j = -(k : ℤ) := fun j hj ↦
    ⟨(-j).toNat, by omega, by omega⟩
  have hnorm : ∀ k : ℕ, m ≤ k →
      ‖w (-(k : ℤ))‖ = min (leftThreshold A k w) (c (-(k : ℤ))) := fun k hk ↦ by
    rw [hwl k hk, RCLike.norm_ofReal, abs_of_pos (hpos k)]
  have hw0 : ∀ j, w j ≠ 0 := by
    intro j
    rcases le_or_gt j (-(m : ℤ)) with hj | hj
    · obtain ⟨k, hk, rfl⟩ := hleft j hj
      rw [← norm_pos_iff, hnorm k hk]
      exact hpos k
    · rw [hwr j hj]
      split_ifs with h
      · exact_mod_cast (hc0 j).ne'
      · exact h
  have hclose : ∀ j, ‖w j - v j‖ ≤ ε / 2 := by
    intro j
    rcases le_or_gt j (-(m : ℤ)) with hj | hj
    · have h1 := hm j hj
      obtain ⟨k, hk, rfl⟩ := hleft j hj
      have h2 := (hnorm k hk).le.trans (min_le_right _ _)
      linarith [norm_sub_le (w (-(k : ℤ))) (v (-(k : ℤ))), hcε (-(k : ℤ))]
    · rw [hwr j hj]
      split_ifs with h
      · rw [h, sub_zero, RCLike.norm_ofReal, abs_of_pos (hc0 j)]
        linarith [hcε j]
      · simpa using (half_pos hε).le
  have hdecay : ∀ j, ‖w j‖ ≤ ‖v j‖ + c j := by
    intro j
    rcases le_or_gt j (-(m : ℤ)) with hj | hj
    · obtain ⟨k, hk, rfl⟩ := hleft j hj
      linarith [(hnorm k hk).le.trans (min_le_right _ _), norm_nonneg (v (-(k : ℤ)))]
    · rw [hwr j hj]
      split_ifs with h
      · rw [h, norm_zero, zero_add, RCLike.norm_ofReal, abs_of_pos (hc0 j)]
      · linarith [hc0 j]
  let w₀ : C₀(ℤ, 𝕜) :=
    { toFun := w
      continuous_toFun := continuous_of_discreteTopology
      zero_at_infty' := by
        rw [cocompact_eq_cofinite]
        refine squeeze_zero_norm hdecay ?_
        simpa using (tendsto_zero_iff_norm_tendsto_zero.1 hv).add hc }
  refine ⟨w₀, (c0_norm_le (half_pos hε).le hclose).trans_lt (half_lt_self hε), ?_⟩
  intro X _ _ e he hdense T hT
  refine isMixing_of_small_left_weights hA1 hw0 (fun j ↦ ?_) m (fun k hk ↦ ?_) he hdense hT
  · linarith [hdecay j, c0_norm_apply_le v j, hcε j]
  · exact (hnorm k hk).le.trans (min_le_left _ _)

/-- The perturbation theorem on `ℓ^p(ℤ)`, `1 ≤ p < ∞`, with one weight for all `p`, and on
`c₀(ℤ)`. -/
theorem exists_weight_isMixing_lp_c0 (v : C₀(ℤ, 𝕜)) {ε : ℝ} (hε : 0 < ε) :
    ∃ w : C₀(ℤ, 𝕜), ‖w - v‖ < ε ∧ IsMixing (1 + c0Shift w) ∧
      ∀ (p : ℝ≥0∞) [Fact (1 ≤ p)], p ≠ ∞ → IsMixing (1 + lpShift p w) := by
  obtain ⟨w, hw, h⟩ := exists_weight_isMixing v hε
  exact ⟨w, hw, h _ _ (fun j ↦ (norm_c0Basis j).le) dense_span_c0Basis _ (c0Shift_basis w),
    fun p _ hp ↦ h _ _ (fun j ↦ (norm_lpBasis j).le) (dense_span_lpBasis hp) _ (lpShift_basis w)⟩

/-- The family `{I + B_w : w ∈ c₀(ℤ)}` of operators on `ℓ^p(ℤ)`. -/
def lpFamily (𝕜 : Type*) [RCLike 𝕜] (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Set (lp (fun _ : ℤ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℤ ↦ 𝕜) p) :=
  Set.range fun w : C₀(ℤ, 𝕜) ↦ 1 + lpShift p w

/-- The family `{I + B_w : w ∈ c₀(ℤ)}` of operators on `c₀(ℤ)`. -/
def c0Family (𝕜 : Type*) [RCLike 𝕜] : Set (C₀(ℤ, 𝕜) →L[𝕜] C₀(ℤ, 𝕜)) :=
  Set.range fun w : C₀(ℤ, 𝕜) ↦ 1 + c0Shift w

/-- **Answer to Question 5.9 of Li and Liao.** For `1 ≤ p < ∞` the mixing operators are dense in
`{I + B_w : w ∈ c₀(ℤ)}` on `ℓ^p(ℤ)`, with the topology of the operator norm. -/
theorem dense_isMixing_lp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    Dense {T : lpFamily 𝕜 p | IsMixing (T : lp (fun _ : ℤ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℤ ↦ 𝕜) p)} := by
  rintro ⟨_, v, rfl⟩
  refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
  obtain ⟨w, hw, -, h⟩ := exists_weight_isMixing_lp_c0 v hε
  refine ⟨⟨_, w, rfl⟩, h p hp, ?_⟩
  rw [Subtype.dist_eq, dist_comm, dist_eq_norm, add_sub_add_left_eq_sub, norm_lpShift_sub]
  exact hw

/-- The mixing operators are dense in `{I + B_w : w ∈ c₀(ℤ)}` on `c₀(ℤ)`. -/
theorem dense_isMixing_c0 :
    Dense {T : c0Family 𝕜 | IsMixing (T : C₀(ℤ, 𝕜) →L[𝕜] C₀(ℤ, 𝕜))} := by
  rintro ⟨_, v, rfl⟩
  refine (Metric.mem_closure_iff (α := c0Family 𝕜)).2 fun ε hε ↦ ?_
  obtain ⟨w, hw, h, -⟩ := exists_weight_isMixing_lp_c0 v hε
  have hd : ‖(1 + c0Shift v) - (1 + c0Shift w)‖ < ε := by
    have h1 : (1 + c0Shift v) - (1 + c0Shift w) = c0Shift v - c0Shift w := by
      ext x j
      exact add_sub_add_left_eq_sub (c0Shift v x j) (c0Shift w x j) (x j)
    rwa [h1, norm_c0Shift_sub, norm_sub_rev]
  exact ⟨⟨_, w, rfl⟩, h, (dist_eq_norm (1 + c0Shift v) (1 + c0Shift w)).trans_lt hd⟩

/-- The topologically ergodic operators are dense in `{I + B_w : w ∈ c₀(ℤ)}` on `ℓ^p(ℤ)`. -/
theorem dense_isTopologicallyErgodic_lp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    Dense {T : lpFamily 𝕜 p |
      IsTopologicallyErgodic (T : lp (fun _ : ℤ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℤ ↦ 𝕜) p)} :=
  (dense_isMixing_lp p hp).mono fun _ h ↦ IsMixing.isTopologicallyErgodic h

/-- The mildly mixing operators are dense in `{I + B_w : w ∈ c₀(ℤ)}` on `ℓ^p(ℤ)`. -/
theorem dense_isMildlyMixing_lp (p : ℝ≥0∞) [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    Dense {T : lpFamily 𝕜 p |
      IsMildlyMixing.{v} (T : lp (fun _ : ℤ ↦ 𝕜) p →L[𝕜] lp (fun _ : ℤ ↦ 𝕜) p)} := by
  have : SecondCountableTopology 𝕜 := secondCountable_of_proper
  have hsep : TopologicalSpace.SeparableSpace (lp (fun _ : ℤ ↦ 𝕜) p) := by
    rw [← TopologicalSpace.isSeparable_univ_iff, ← (dense_span_lpBasis (𝕜 := 𝕜) hp).closure_eq]
    exact ((Set.countable_range _).isSeparable.span (R := 𝕜)).closure
  exact (dense_isMixing_lp p hp).mono fun _ h ↦ IsMixing.isMildlyMixing h

/-! ### The Lemma for unbounded maps, and further consequences -/

section Extra

open Finset

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X]

/-- `shift_stageVector` for a linear map that need not be bounded. -/
lemma shift_stageVector_linear {w : ℤ → 𝕜} {e : ℤ → X} {k : ℕ} (T : X →ₗ[𝕜] X)
    (hw : ∀ j : ℤ, -(k : ℤ) < j → w j ≠ 0)
    (hT : ∀ j : ℤ, -(k : ℤ) ≤ j → T (e j) = w j • e (j - 1)) (m : ℕ) :
    T (stageVector w e k (m + 1)) = stageVector w e k m := by
  cases m with
  | zero => simp [stageVector, rightProd, hT]
  | succ m =>
    rw [stageVector, stageVector, map_smul, hT _ (by omega), smul_smul]
    have h1 := rightProd_ne_zero hw m
    have h2 : w (-(k : ℤ) + 1 + m) ≠ 0 := hw _ (by omega)
    have h3 : rightProd w k (m + 1) = rightProd w k m * w (-(k : ℤ) + 1 + m) := prod_range_succ _ _
    rw [show -(k : ℤ) + ((m + 1 : ℕ) : ℤ) = -(k : ℤ) + 1 + m by push_cast; ring,
      show -(k : ℤ) + 1 + m - 1 = -(k : ℤ) + m by ring, h3]
    congr 1
    field_simp

/-- `norm_pow_chain_sub_le` for a linear map that need not be bounded: powers of the identity plus
a shift on a finite combination of a chain. The error term collects
what falls out of the chain; it is controlled by the images `T ^ i u_0`, `i ≥ 1`. -/
lemma norm_pow_chain_sub_le_linear (T : X →ₗ[𝕜] X) (u : ℕ → X) (hu : ∀ m, T (u (m + 1)) = u m)
    (M : ℕ) (γ : ℕ → 𝕜) (hγ : ∀ j, M ≤ j → γ j = 0) (L A : ℝ) (hL : 0 ≤ L) (hA : 1 ≤ A)
    (hleak : ∀ i, 1 ≤ i → ‖(T ^ i) (u 0)‖ ≤ L * A ^ i) (n : ℕ) :
    ‖((1 + T) ^ n) (∑ m ∈ range M, γ m • u m) -
      ∑ j ∈ range M, (∑ i ∈ range (n + 1), (n.choose i : 𝕜) * γ (j + i)) • u j‖ ≤
      (∑ m ∈ range M, ‖γ m‖) * L * (1 + A) ^ n := by
  have hdown : ∀ i j, (T ^ i) (u (i + j)) = u j := by
    intro i
    induction i with
    | zero => intro j; simp
    | succ i ih =>
      intro j
      rw [pow_succ, Module.End.mul_apply, show i + 1 + j = (i + j) + 1 by omega, hu, ih]
  -- one power of `T`
  have hone : ∀ i, ‖(T ^ i) (∑ m ∈ range M, γ m • u m) - ∑ j ∈ range M, γ (j + i) • u j‖ ≤
      (∑ m ∈ range M, ‖γ m‖) * L * A ^ i := by
    intro i
    have h1 : ∑ m ∈ range M, γ m • u m = ∑ m ∈ range (i + M), γ m • u m := by
      refine sum_subset (range_subset_range.2 (by omega)) fun m _ hm ↦ ?_
      rw [hγ m (by simpa using hm), zero_smul]
    have h2 : (T ^ i) (∑ m ∈ range M, γ m • u m) - ∑ j ∈ range M, γ (j + i) • u j =
        ∑ m ∈ range i, γ m • (T ^ i) (u m) := by
      rw [h1, map_sum, sum_range_add, sub_eq_iff_eq_add]
      congr 1
      · exact sum_congr rfl fun m _ ↦ map_smul _ _ _
      · exact sum_congr rfl fun j _ ↦ by rw [map_smul, hdown, add_comm i j]
    rw [h2]
    have h3 : ∀ m ∈ range i, ‖γ m • (T ^ i) (u m)‖ ≤ ‖γ m‖ * (L * A ^ i) := by
      intro m hm
      rw [norm_smul]
      refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
      have hmi : m < i := mem_range.1 hm
      have h4 : (T ^ i) (u m) = (T ^ (i - m)) (u 0) := by
        conv_lhs => rw [show i = (i - m) + m by omega, pow_add, Module.End.mul_apply]
        rw [show (T ^ m) (u m) = u 0 from hdown m 0]
      rw [h4]
      exact (hleak _ (by omega)).trans
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hA (by omega)) hL)
    refine (norm_sum_le_of_le _ h3).trans ?_
    rw [← sum_mul, mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    have h5 : ∑ m ∈ range M, ‖γ m‖ = ∑ m ∈ range (i + M), ‖γ m‖ := by
      refine sum_subset (range_subset_range.2 (by omega)) fun m _ hm ↦ ?_
      rw [hγ m (by simpa using hm), norm_zero]
    rw [h5]
    exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (by omega))
      fun _ _ _ ↦ norm_nonneg _
  have hpow : ∀ x : X, ((1 + T) ^ n) x = ∑ i ∈ range (n + 1), (n.choose i : 𝕜) • (T ^ i) x := by
    intro x
    rw [add_comm, (Commute.one_right T).add_pow, LinearMap.sum_apply]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [one_pow, mul_one, ← nsmul_eq_mul', LinearMap.smul_apply, Nat.cast_smul_eq_nsmul]
  have hswap : ∑ j ∈ range M, (∑ i ∈ range (n + 1), (n.choose i : 𝕜) * γ (j + i)) • u j =
      ∑ i ∈ range (n + 1), (n.choose i : 𝕜) • ∑ j ∈ range M, γ (j + i) • u j := by
    simp only [sum_smul, smul_sum, mul_smul]
    exact sum_comm
  rw [hpow, hswap, ← sum_sub_distrib]
  have hbin : (1 + A) ^ n = ∑ i ∈ range (n + 1), (n.choose i : ℝ) * A ^ i := by
    rw [add_comm, add_pow]
    exact sum_congr rfl fun i _ ↦ by ring
  rw [hbin, mul_sum]
  refine norm_sum_le_of_le _ fun i _ ↦ ?_
  rw [← smul_sub, norm_smul, RCLike.norm_natCast]
  calc (n.choose i : ℝ) * _ ≤ (n.choose i : ℝ) * ((∑ m ∈ range M, ‖γ m‖) * L * A ^ i) :=
        mul_le_mul_of_nonneg_left (hone i) (Nat.cast_nonneg _)
    _ = _ := by ring

/-- `stage_with_leak` for a linear map that need not be bounded: one stage, for a map
that may move `u_0` out of the chain. The bound `L * A ^ i` controls the images of `u_0`. -/
theorem stage_with_leak_linear {w : ℤ → 𝕜} {e : ℤ → X} {k : ℕ} (T : X →ₗ[𝕜] X)
    (he : ∀ j, ‖e j‖ ≤ 1) (hw : ∀ j : ℤ, -(k : ℤ) < j → w j ≠ 0) (hk : ‖w (-(k : ℤ))‖ ≤ 1)
    (hT : ∀ j : ℤ, -(k : ℤ) ≤ j → T (e j) = w j • e (j - 1))
    {L A : ℝ} (hL : 0 ≤ L) (hA : 1 ≤ A)
    (hleak : ∀ i, 1 ≤ i → ‖(T ^ i) (stageVector w e k 0)‖ ≤ L * A ^ i)
    {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : stageTime k δ w ≤ n)
    {a b : ℤ → 𝕜} (ha : ∀ j, ‖a j‖ ≤ k) (hb : ∀ j, ‖b j‖ ≤ k) :
    ∃ γ : ℕ → 𝕜,
      ‖∑ m ∈ range (4 * k + 4), γ m • stageVector w e k m -
        ∑ j ∈ Icc (-(k : ℤ)) k, a j • e j‖ ≤ δ ∧
      ‖((1 + T) ^ n) (∑ m ∈ range (4 * k + 4), γ m • stageVector w e k m) -
        ∑ j ∈ Icc (-(k : ℤ)) k, b j • e j‖ ≤
        δ + (4 * k + 4 : ℕ) * (k * stageConst k w + δ) * L * (1 + A) ^ n := by
  set K := stageConst k w with hK
  set M := 4 * k + 4 with hM
  have hK1 : 1 ≤ K := one_le_stageConst k w
  have hM1 : (1 : ℝ) ≤ (M : ℕ) := by exact_mod_cast (by omega : 1 ≤ M)
  have hMK : 1 ≤ (M : ℝ) * K := one_le_mul_of_one_le_of_one_le hM1 hK1
  have hη : 0 < δ / ((M : ℕ) * K) := div_pos hδ (by linarith)
  have hηδ : δ / ((M : ℕ) * K) ≤ δ := div_le_self hδ.le hMK
  have hn' : (exists_joining_coeffs (𝕜 := 𝕜) (2 * k + 1) (k * K) _ hη).choose ≤ n := by
    rw [stageTime, dite_eq_left hη] at hn
    exact hn
  have hdeg : ∀ (c : ℤ → 𝕜) (m : ℕ), 2 * k + 1 < m → chainCoeff w c k m = 0 := by
    intro c m hm
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
    rw [Nat.succ_eq_add_one, chainCoeff, ite_eq_right (by omega)]
  obtain ⟨γ, hγ0, hγ1, hγ2⟩ :=
    (exists_joining_coeffs (𝕜 := 𝕜) (2 * k + 1) (k * K) _ hη).choose_spec n hn'
      (chainCoeff w a k) (chainCoeff w b k) (norm_chainCoeff_le ha) (norm_chainCoeff_le hb)
      (hdeg a) (hdeg b)
  have hγ0' : ∀ j, M ≤ j → γ j = 0 := fun j hj ↦ hγ0 j (by omega)
  have hsum : ∀ c c' : ℕ → 𝕜, (∀ j, ‖c j - c' j‖ ≤ δ / ((M : ℕ) * K)) →
      ‖∑ m ∈ range M, c m • stageVector w e k m - ∑ m ∈ range M, c' m • stageVector w e k m‖ ≤
        δ := by
    intro c c' h
    rw [← sum_sub_distrib]
    have h1 : ∀ m ∈ range M, ‖c m • stageVector w e k m - c' m • stageVector w e k m‖ ≤
        δ / ((M : ℕ) * K) * K := by
      intro m hm
      rw [← sub_smul, norm_smul]
      exact mul_le_mul (h m) (norm_stageVector_le he hk (mem_range.1 hm)) (norm_nonneg _) hη.le
    refine (norm_sum_le_of_le _ h1).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
    have : (M : ℝ) ≠ 0 := by linarith
    have : K ≠ 0 := by linarith
    field_simp
  refine ⟨γ, ?_, ?_⟩
  · rw [← sum_chainCoeff a e hw]
    exact hsum _ _ hγ1
  · rw [← sum_chainCoeff b e hw]
    have h1 := norm_pow_chain_sub_le_linear T (stageVector w e k)
      (shift_stageVector_linear T hw hT) M γ hγ0'
      L A hL hA hleak n
    have h2 := hsum _ _ hγ2
    have h3 : ∑ m ∈ range M, ‖γ m‖ ≤ (M : ℕ) * (k * K + δ) := by
      refine (sum_le_card_nsmul _ _ (k * K + δ) fun m _ ↦ ?_).trans
        (by rw [card_range, nsmul_eq_mul])
      have h4 := norm_le_norm_add_norm_sub' (γ m) (chainCoeff w a k m)
      have h5 := norm_chainCoeff_le (w := w) ha m
      linarith [hγ1 m]
    have h6 : (∑ m ∈ range M, ‖γ m‖) * L * (1 + A) ^ n ≤
        (M : ℕ) * (k * K + δ) * L * (1 + A) ^ n := by gcongr
    refine (norm_sub_le_norm_sub_add_norm_sub _ (∑ j ∈ range M,
      (∑ i ∈ range (n + 1), (n.choose i : 𝕜) * γ (j + i)) • stageVector w e k j) _).trans ?_
    linarith

/-- The Lemma of the written proof for a linear map `T` that need not be bounded. The weights to the
right of `-k` are arbitrary non-zero scalars, so the truncated shift on the span of the `e j` can be
unbounded. This version covers that case, which `one_stage` does not. -/
theorem one_stage_linear (k : ℕ) (δ : ℝ) (hδ : 0 < δ) (w : ℤ → 𝕜)
    (hw : ∀ j : ℤ, -(k : ℤ) < j → w j ≠ 0) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ (X : Type*) [NormedAddCommGroup X] [NormedSpace 𝕜 X] (e : ℤ → X)
      (_ : ∀ j, ‖e j‖ ≤ 1) (c : 𝕜) (_ : ‖c‖ ≤ 1) (T : X →ₗ[𝕜] X)
      (_ : T (e (-(k : ℤ) - 1)) = 0) (_ : T (e (-(k : ℤ))) = c • e (-(k : ℤ) - 1))
      (_ : ∀ j : ℤ, -(k : ℤ) < j → T (e j) = w j • e (j - 1))
      (a b : ℤ → 𝕜) (_ : ∀ j, ‖a j‖ ≤ k) (_ : ∀ j, ‖b j‖ ≤ k),
      ∃ z ∈ Submodule.span 𝕜 (stageVector (Function.update w (-(k : ℤ)) c) e k ''
          Set.Iic (4 * k + 3)),
        ‖z - ∑ j ∈ Icc (-(k : ℤ)) k, a j • e j‖ ≤ δ ∧
        ‖((1 + T) ^ n) z - ∑ j ∈ Icc (-(k : ℤ)) k, b j • e j‖ ≤ δ := by
  refine ⟨stageTime k δ w, fun n hn X _ _ e he c hc T hT0 hT1 hT a b ha hb ↦ ?_⟩
  set w' := Function.update w (-(k : ℤ)) c with hw'
  have hww : ∀ j : ℤ, -(k : ℤ) < j → w j = w' j := fun j hj ↦
    (Function.update_of_ne hj.ne' _ _).symm
  have hwk : w' (-(k : ℤ)) = c := Function.update_self _ _ _
  rw [stageTime_congr hww] at hn
  obtain ⟨γ, h1, h2⟩ := stage_with_leak_linear (w := w') (e := e) (k := k) T he
    (fun j hj ↦ hww j hj ▸ hw j hj) (hwk ▸ hc)
    (fun j hj ↦ by
      rcases hj.eq_or_lt with rfl | hj
      · rw [hwk, hT1]
      · rw [← hww j hj, hT j hj])
    le_rfl le_rfl
    (fun i hi ↦ by
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le' hi
      rw [pow_succ, Module.End.mul_apply, stageVector, map_smul, hT0]
      simp) hδ hn ha hb
  refine ⟨_, ?_, h1, by simpa using h2⟩
  refine Submodule.sum_mem _ fun m hm ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, ?_, rfl⟩)
  have := mem_range.1 hm
  simp only [Set.mem_Iic]
  omega


/-- The identity is not mixing on a non-trivial space, so `IsMixing` is a real condition. -/
theorem not_isMixing_one [Nontrivial X] : ¬ IsMixing (1 : X →L[𝕜] X) := by
  intro h
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  obtain ⟨U, V, hU, hV, hx, hy, hd⟩ := t2_separation hxy
  obtain ⟨N, hN⟩ := h.eventually hU ⟨x, hx⟩ hV ⟨y, hy⟩
  obtain ⟨_, ⟨z, hz, rfl⟩, hz'⟩ := hN N le_rfl
  rw [one_pow] at hz'
  exact Set.disjoint_left.1 hd hz hz'

/-- The topologically ergodic operators are dense in `{I + B_w : w ∈ c₀(ℤ)}` on `c₀(ℤ)`. -/
theorem dense_isTopologicallyErgodic_c0 :
    Dense {T : c0Family 𝕜 | IsTopologicallyErgodic (T : C₀(ℤ, 𝕜) →L[𝕜] C₀(ℤ, 𝕜))} :=
  dense_isMixing_c0.mono fun _ h ↦ IsMixing.isTopologicallyErgodic h

/-- The mildly mixing operators are dense in `{I + B_w : w ∈ c₀(ℤ)}` on `c₀(ℤ)`. -/
theorem dense_isMildlyMixing_c0 :
    Dense {T : c0Family 𝕜 | IsMildlyMixing.{v} (T : C₀(ℤ, 𝕜) →L[𝕜] C₀(ℤ, 𝕜))} := by
  have : SecondCountableTopology 𝕜 := secondCountable_of_proper
  have hsep : TopologicalSpace.SeparableSpace C₀(ℤ, 𝕜) := by
    rw [← TopologicalSpace.isSeparable_univ_iff, ← (dense_span_c0Basis (𝕜 := 𝕜)).closure_eq]
    exact ((Set.countable_range _).isSeparable.span (R := 𝕜)).closure
  exact dense_isMixing_c0.mono fun _ h ↦ IsMixing.isMildlyMixing h

end Extra

end MixingShiftPerturbations
