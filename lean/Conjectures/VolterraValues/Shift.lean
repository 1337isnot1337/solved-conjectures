import Conjectures.VolterraValues.Defs
import Mathlib.Analysis.Normed.Operator.Compact.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative

/-!
# Weighted shifts with a perturbation of rank one

The operator `S e_k = a_k e_{k+1}` on `ℓ²` and the operators `S + φ(·) e_0`. The nonzero spectrum of
such an operator is computed from one scalar equation.
-/

open Filter Topology

namespace VolterraValues

lemma two_toReal : (2 : ENNReal).toReal = ((2 : ℕ) : ℝ) := by norm_num

lemma ell2_summable (x : Ell2) : Summable fun k => ‖x k‖ ^ 2 := by
  have h := (memℓp_gen_iff (by norm_num)).1 (lp.memℓp x)
  simpa only [two_toReal, Real.rpow_natCast] using h

lemma ell2_norm_sq (x : Ell2) : ‖x‖ ^ 2 = ∑' k, ‖x k‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num) x
  simpa only [two_toReal, Real.rpow_natCast] using h

/-- A square summable sequence as an element of `ℓ²`. -/
def mkEll2 (f : ℕ → ℂ) (h : Summable fun k => ‖f k‖ ^ 2) : Ell2 :=
  ⟨f, (memℓp_gen_iff (by norm_num)).2 (by simpa only [two_toReal, Real.rpow_natCast] using h)⟩

@[simp] lemma mkEll2_apply (f : ℕ → ℂ) (h) (k : ℕ) : mkEll2 f h k = f k := rfl

/-- The sequence `(0, a₀ x₀, a₁ x₁, …)`. -/
def shiftSeq (a : ℕ → ℝ) (x : ℕ → ℂ) : ℕ → ℂ
  | 0 => 0
  | k + 1 => a k * x k

lemma shiftSeq_bound' {a : ℕ → ℝ} {C : ℝ} (hC : ∀ k, |a k| ≤ C) {x : ℕ → ℂ}
    (hx : Summable fun k => ‖x k‖ ^ 2) :
    (Summable fun k => ‖shiftSeq a x k‖ ^ 2) ∧
      ∑' k, ‖shiftSeq a x k‖ ^ 2 ≤ C ^ 2 * ∑' k, ‖x k‖ ^ 2 := by
  have h1 : ∀ k, ‖shiftSeq a x (k + 1)‖ ^ 2 ≤ C ^ 2 * ‖x k‖ ^ 2 := fun k => by
    rw [shiftSeq, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hC k) 2) (by positivity)
  have h2 : Summable fun k => ‖shiftSeq a x (k + 1)‖ ^ 2 :=
    Summable.of_nonneg_of_le (fun _ => by positivity) h1 (hx.mul_left _)
  have h3 : Summable fun k => ‖shiftSeq a x k‖ ^ 2 := (summable_nat_add_iff 1).1 h2
  refine ⟨h3, ?_⟩
  have h4 : ∑' k, ‖shiftSeq a x k‖ ^ 2 = ∑' k, ‖shiftSeq a x (k + 1)‖ ^ 2 := by
    rw [h3.tsum_eq_zero_add]; simp [shiftSeq]
  rw [h4, ← tsum_mul_left]
  exact h2.tsum_le_tsum h1 (hx.mul_left _)

lemma shiftSeq_bound {a : ℕ → ℝ} {C : ℝ} (hC : ∀ k, |a k| ≤ C) (x : Ell2) :
    (Summable fun k => ‖shiftSeq a x k‖ ^ 2) ∧ ∑' k, ‖shiftSeq a x k‖ ^ 2 ≤ C ^ 2 * ‖x‖ ^ 2 := by
  rw [ell2_norm_sq]
  exact shiftSeq_bound' hC (ell2_summable x)

/-- The weighted shift `S e_k = a_k e_{k+1}` on `ℓ²` for a bounded sequence `a` of weights. -/
noncomputable def wshift (a : ℕ → ℝ) (ha : ∃ C, ∀ k, |a k| ≤ C) : Ell2 →L[ℂ] Ell2 :=
  LinearMap.mkContinuousOfExistsBound
    { toFun := fun x => mkEll2 (shiftSeq a x) (shiftSeq_bound ha.choose_spec x).1
      map_add' := fun x y => by
        ext k; rcases k with _ | k <;> simp [shiftSeq, mul_add]
      map_smul' := fun c x => by
        ext k; rcases k with _ | k <;> simp [shiftSeq, mul_left_comm] }
    ⟨ha.choose, fun x => by
      have hC0 : 0 ≤ ha.choose := (abs_nonneg _).trans (ha.choose_spec 0)
      refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
      rw [mul_pow, ell2_norm_sq]
      exact (shiftSeq_bound ha.choose_spec x).2⟩

lemma wshift_zero (a : ℕ → ℝ) (ha) (x : Ell2) : wshift a ha x 0 = 0 := rfl

lemma wshift_succ (a : ℕ → ℝ) (ha) (x : Ell2) (k : ℕ) : wshift a ha x (k + 1) = a k * x k := rfl

lemma norm_wshift_le {a : ℕ → ℝ} (ha) {C : ℝ} (hC : ∀ k, |a k| ≤ C) : ‖wshift a ha‖ ≤ C := by
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0)
  refine ContinuousLinearMap.opNorm_le_bound _ hC0 fun x => ?_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow, ell2_norm_sq]
  exact (shiftSeq_bound hC x).2

/-- The coordinate functional `x ↦ x_k`. -/
noncomputable def coord (k : ℕ) : Ell2 →L[ℂ] ℂ :=
  LinearMap.mkContinuous { toFun := fun x => x k, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    1 fun x => by rw [one_mul]; exact lp.norm_apply_le_norm two_ne_zero x k

@[simp] lemma coord_apply (k : ℕ) (x : Ell2) : coord k x = x k := rfl

lemma norm_coord_le (k : ℕ) : ‖coord k‖ ≤ 1 := LinearMap.mkContinuous_norm_le _ zero_le_one _

/-- The basis vector `e_k`. -/
noncomputable def basisVec (k : ℕ) : Ell2 := lp.single 2 k (1 : ℂ)

lemma basisVec_apply (j k : ℕ) : basisVec j k = if k = j then 1 else 0 := by
  rw [basisVec, lp.single_apply, Pi.single_apply]

instance : Nontrivial Ell2 :=
  ⟨⟨basisVec 0, 0, fun h => by
    have := congrArg (coord 0) h
    simp [basisVec_apply] at this⟩⟩

lemma wshift_basisVec (a : ℕ → ℝ) (ha) (k : ℕ) :
    wshift a ha (basisVec k) = (a k : ℂ) • basisVec (k + 1) := by
  ext j
  rcases j with _ | j
  · rw [wshift_zero, lp.coeFn_smul, Pi.smul_apply, basisVec_apply]; simp
  · rw [wshift_succ, lp.coeFn_smul, Pi.smul_apply, basisVec_apply, basisVec_apply]
    by_cases h : j = k <;> simp [h]

lemma isCompactOperator_smulRight (f : Ell2 →L[ℂ] ℂ) (v : Ell2) :
    IsCompactOperator (f.smulRight v) :=
  IsCompactOperator.clm_comp (f := (f : Ell2 → ℂ)) (isCompactOperator_of_locallyCompactSpace_dom f)
    (ContinuousLinearMap.toSpanSingleton ℂ v)

lemma isCompactOperator_wshift {a : ℕ → ℝ} (ha) (h0 : Tendsto a atTop (𝓝 0)) :
    IsCompactOperator (wshift a ha) := by
  have hsum : ∀ n, IsCompactOperator (∑ k ∈ Finset.range n,
      (coord k).smulRight ((a k : ℂ) • basisVec (k + 1)) : Ell2 →L[ℂ] Ell2) := by
    intro n
    induction n with
    | zero => rw [Finset.sum_range_zero]; exact isCompactOperator_zero
    | succ n ih => rw [Finset.sum_range_succ]; exact ih.add (isCompactOperator_smulRight _ _)
  refine isCompactOperator_of_tendsto (l := atTop) (F := fun n => ∑ k ∈ Finset.range n,
      (coord k).smulRight ((a k : ℂ) • basisVec (k + 1))) ?_ (Eventually.of_forall hsum)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h0 (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn => ?_⟩
  have hb : ∀ k, |if k < n then 0 else a k| ≤ ε / 2 := fun k => by
    split_ifs with h
    · rw [abs_zero]; exact (half_pos hε).le
    · have := hN k (by omega)
      rw [Real.dist_eq, sub_zero] at this
      exact this.le
  have heq : wshift a ha - ∑ k ∈ Finset.range n, (coord k).smulRight ((a k : ℂ) • basisVec (k + 1))
      = wshift (fun k => if k < n then 0 else a k) ⟨_, hb⟩ := by
    ext x j
    rw [sub_apply, sum_apply, lp.coeFn_sub, Pi.sub_apply,
      lp.coeFn_sum, Finset.sum_apply]
    simp only [ContinuousLinearMap.smulRight_apply, coord_apply, lp.coeFn_smul, Pi.smul_apply,
      basisVec_apply, smul_eq_mul]
    rcases j with _ | j
    · simp [wshift_zero]
    · rw [wshift_succ, wshift_succ]
      by_cases hj : j < n
      · rw [Finset.sum_eq_single j (fun k _ hk => by simp [hk.symm]) fun h =>
          absurd (Finset.mem_range.2 hj) h]
        simp [hj, mul_comm]
      · rw [Finset.sum_eq_zero fun k hk => by
          have : k < n := Finset.mem_range.1 hk
          have : ¬ j = k := by omega
          simp [this]]
        simp [hj]
  rw [dist_comm, dist_eq_norm, heq]
  exact (norm_wshift_le _ hb).trans_lt (half_lt_self hε)

/-- The products `a₀ a₁ ⋯ a_{k-1}`. -/
def wprod (a : ℕ → ℝ) (k : ℕ) : ℝ := ∏ i ∈ Finset.range k, a i

lemma zero_mem_spectrum {T : Ell2 →L[ℂ] Ell2} (hT : IsCompactOperator T) :
    (0 : ℂ) ∈ spectrum ℂ T := by
  rw [spectrum.zero_mem_iff]
  rintro ⟨u, rfl⟩
  have h1 : IsCompactOperator (((u⁻¹ : (Ell2 →L[ℂ] Ell2)ˣ) : Ell2 →L[ℂ] Ell2) * (u : Ell2 →L[ℂ] Ell2)) :=
    hT.clm_comp _
  rw [Units.inv_mul] at h1
  have h2 : LocallyCompactSpace Ell2 := isCompactOperator_id_iff_locallyCompactSpace.1 h1
  have h3 : FiniteDimensional ℂ Ell2 := FiniteDimensional.of_locallyCompactSpace ℂ
  have h4 : LinearIndependent ℂ basisVec := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have := congrArg (coord i) hg
    rw [map_sum, map_zero] at this
    simpa [basisVec_apply, hi] using this
  have := h4.finite
  exact not_finite ℕ

/-- The nonzero spectrum of `S + φ(·) e₀`. -/
theorem mem_spectrum_iff {a : ℕ → ℝ} (ha) (h0 : Tendsto a atTop (𝓝 0)) (φ : Ell2 →L[ℂ] ℂ) {lam : ℂ}
    (hlam : lam ≠ 0) :
    lam ∈ spectrum ℂ (wshift a ha + φ.smulRight (basisVec 0)) ↔
      ∃ h : Summable fun k => ‖(wprod a k : ℂ) * lam⁻¹ ^ k‖ ^ 2,
        φ (mkEll2 _ h) = lam := by
  have hc : IsCompactOperator (wshift a ha + φ.smulRight (basisVec 0)) :=
    (isCompactOperator_wshift ha h0).add (isCompactOperator_smulRight _ _)
  rw [← hc.hasEigenvalue_iff_mem_spectrum hlam]
  have hT0 : ∀ x : Ell2, (wshift a ha + φ.smulRight (basisVec 0)) x 0 = φ x := fun x => by
    rw [add_apply, lp.coeFn_add, Pi.add_apply, wshift_zero,
      ContinuousLinearMap.smulRight_apply, lp.coeFn_smul, Pi.smul_apply, basisVec_apply]; simp
  have hTs : ∀ (x : Ell2) k, (wshift a ha + φ.smulRight (basisVec 0)) x (k + 1) = a k * x k :=
    fun x k => by
      rw [add_apply, lp.coeFn_add, Pi.add_apply, wshift_succ,
        ContinuousLinearMap.smulRight_apply, lp.coeFn_smul, Pi.smul_apply, basisVec_apply]; simp
  constructor
  · intro h
    obtain ⟨x, hx⟩ := h.exists_hasEigenvector
    have hx1 : (wshift a ha + φ.smulRight (basisVec 0)) x = lam • x := hx.apply_eq_smul
    have hxs : ∀ k, x k = x 0 * ((wprod a k : ℂ) * lam⁻¹ ^ k) := by
      intro k
      induction k with
      | zero => simp [wprod]
      | succ k ih =>
        have h1 := congrArg (fun y : Ell2 => y (k + 1)) hx1
        simp only [hTs, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at h1
        have h2 : x (k + 1) = lam⁻¹ * (a k * x k) := by rw [h1, inv_mul_cancel_left₀ hlam]
        rw [h2, ih, wprod, wprod, Finset.prod_range_succ]
        push_cast; ring
    have hx0 : x 0 ≠ 0 := fun h => hx.2 (by ext k; rw [hxs, h, zero_mul]; rfl)
    have hs : Summable fun k => ‖(wprod a k : ℂ) * lam⁻¹ ^ k‖ ^ 2 := by
      have := (ell2_summable x).mul_left (‖x 0‖ ^ 2)⁻¹
      refine this.congr fun k => ?_
      rw [hxs k, norm_mul, mul_pow, ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    refine ⟨hs, ?_⟩
    have h3 : x = x 0 • mkEll2 _ hs := by ext k; rw [hxs k]; rfl
    have h1 := congrArg (fun y : Ell2 => y 0) hx1
    simp only [hT0, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul] at h1
    rw [h3, map_smul, smul_eq_mul, ← h3, mul_comm] at h1
    exact mul_right_cancel₀ hx0 h1
  · rintro ⟨hs, hφ⟩
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := mkEll2 _ hs) ⟨?_, fun h => ?_⟩
    · rw [Module.End.mem_eigenspace_iff]
      ext k
      rcases k with _ | k
      · refine (hT0 _).trans (hφ.trans ?_)
        simp [wprod]
      · refine (hTs _ k).trans ?_
        rw [lp.coeFn_smul, Pi.smul_apply, mkEll2_apply, mkEll2_apply, wprod, wprod,
          Finset.prod_range_succ, pow_succ, smul_eq_mul]
        push_cast; field_simp
    · have := congrArg (fun y : Ell2 => y 0) h
      simp [wprod] at this

/-- A compact weighted shift has spectrum `{0}`. -/
theorem spectrum_wshift {a : ℕ → ℝ} (ha) (h0 : Tendsto a atTop (𝓝 0)) :
    spectrum ℂ (wshift a ha) = {0} := by
  ext lam
  rw [Set.mem_singleton_iff]
  refine ⟨fun h => by_contra fun hlam => ?_, fun h =>
    h ▸ zero_mem_spectrum (isCompactOperator_wshift ha h0)⟩
  have h1 := mem_spectrum_iff ha h0 0 hlam
  rw [show (0 : Ell2 →L[ℂ] ℂ).smulRight (basisVec 0) = 0 by ext; simp, add_zero] at h1
  obtain ⟨_, h2⟩ := h1.1 h
  exact hlam h2.symm

end VolterraValues
