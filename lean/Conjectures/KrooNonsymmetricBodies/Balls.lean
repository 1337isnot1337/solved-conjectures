import Conjectures.KrooLAlphaSpheres.Basic
import Conjectures.KrooNonsymmetricBodies.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Balls and ellipsoids

Section 1 of the written proof. If `L + Q = 1` on a set `S` for homogeneous polynomials `L` and `Q`
of degrees one and two, then every polynomial of degree at most `n` agrees on `S` with a sum of two
homogeneous polynomials of degrees `n` and `n + 1`. So a compact set `S` of this kind has the
homogeneous approximation property. This applies to the boundary of every ellipsoid that does not
contain the origin.
-/

open Filter Topology Set MvPolynomial

namespace KrooNonsymmetricBodies

variable {d : ℕ}

/-- If `S` contains the origin, then the constant `1` is not the limit of sums `h k + g k`, along
any sequence of degrees that tends to infinity. -/
lemma not_isPairLimit_one_of_zero_mem {S : Set (Fin d → ℝ)} (h0 : (0 : Fin d → ℝ) ∈ S)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) : ¬ IsPairLimit S N fun _ ↦ 1 := by
  rintro ⟨h, g, hh, hg, hu⟩
  have hz : ∀ {m : ℕ} {q : MvPolynomial (Fin d) ℝ}, q.IsHomogeneous m → m ≠ 0 → eval 0 q = 0 := by
    intro m q hq hm
    have := KrooNonconvexPolytopes.eval_smul_homogeneous hq 0 0
    rwa [zero_smul, zero_pow hm, zero_mul] at this
  have h1 := hu.tendsto_at h0
  have h2 : ∀ᶠ k in atTop, eval 0 (h k) + eval 0 (g k) = 0 := by
    filter_upwards [hN.eventually_ge_atTop 1] with k hk
    rw [hz (hh k) (by omega), hz (hg k) (by omega), add_zero]
  exact one_ne_zero (tendsto_nhds_unique h1 (tendsto_const_nhds.congr' (h2.mono fun _ h ↦ h.symm)))

lemma not_hasHomogeneousApproximation_of_zero_mem {S : Set (Fin d → ℝ)}
    (h0 : (0 : Fin d → ℝ) ∈ S) : ¬ HasHomogeneousApproximation S :=
  fun h ↦ not_isPairLimit_one_of_zero_mem h0 tendsto_id (h _ continuousOn_const)

section Quadric

variable {S : Set (Fin d → ℝ)} {L Q : MvPolynomial (Fin d) ℝ}

/-- The claim in Section 1: the constant `1` agrees on `S` with a sum of two homogeneous polynomials
of degrees `n` and `n + 1`. -/
lemma exists_pair_eq_one (hL : L.IsHomogeneous 1) (hQ : Q.IsHomogeneous 2)
    (hLQ : ∀ x ∈ S, eval x L + eval x Q = 1) (n : ℕ) :
    ∃ u v : MvPolynomial (Fin d) ℝ, u.IsHomogeneous n ∧ v.IsHomogeneous (n + 1) ∧
      ∀ x ∈ S, eval x u + eval x v = 1 := by
  induction n with
  | zero => exact ⟨1, 0, isHomogeneous_one _ _, isHomogeneous_zero _ _ _, fun x _ ↦ by simp⟩
  | succ n ih =>
    obtain ⟨u, v, hu, hv, h⟩ := ih
    refine ⟨u * L + v, u * Q, (hu.mul hL).add hv, hu.mul hQ, fun x hx ↦ ?_⟩
    simp only [map_add, map_mul]
    linear_combination h x hx + eval x u * hLQ x hx

/-- Every polynomial of degree at most `n` agrees on `S` with a sum of two homogeneous polynomials
of degrees `n` and `n + 1`. So the error of approximation by such sums is at most the error of
approximation by all polynomials of degree at most `n`. -/
theorem exists_pair_eq_of_totalDegree_le (hL : L.IsHomogeneous 1) (hQ : Q.IsHomogeneous 2)
    (hLQ : ∀ x ∈ S, eval x L + eval x Q = 1) {n : ℕ} {P : MvPolynomial (Fin d) ℝ}
    (hP : P.totalDegree ≤ n) :
    ∃ h g : MvPolynomial (Fin d) ℝ, h.IsHomogeneous n ∧ g.IsHomogeneous (n + 1) ∧
      ∀ x ∈ S, eval x h + eval x g = eval x P := by
  choose u v hu hv huv using exists_pair_eq_one hL hQ hLQ
  refine ⟨∑ j ∈ Finset.range (P.totalDegree + 1), homogeneousComponent j P * u (n - j),
    ∑ j ∈ Finset.range (P.totalDegree + 1), homogeneousComponent j P * v (n - j), ?_, ?_, ?_⟩
  · refine IsHomogeneous.sum _ _ _ fun j hj ↦ ?_
    have hj' := Finset.mem_range.1 hj
    have := (homogeneousComponent_isHomogeneous j P).mul (hu (n - j))
    rwa [show j + (n - j) = n by omega] at this
  · refine IsHomogeneous.sum _ _ _ fun j hj ↦ ?_
    have hj' := Finset.mem_range.1 hj
    have := (homogeneousComponent_isHomogeneous j P).mul (hv (n - j))
    rwa [show j + (n - j + 1) = n + 1 by omega] at this
  · intro x hx
    conv_rhs => rw [← sum_homogeneousComponent P]
    simp only [map_sum, map_mul, ← Finset.sum_add_distrib, ← mul_add, huv _ x hx, mul_one]

/-- A compact subset of a quadric `L + Q = 1` has the homogeneous approximation property. -/
theorem hasHomogeneousApproximation_of_quadric (hS : IsCompact S) (hL : L.IsHomogeneous 1)
    (hQ : Q.IsHomogeneous 2) (hLQ : ∀ x ∈ S, eval x L + eval x Q = 1) :
    HasHomogeneousApproximation S := by
  intro f hf
  choose u v hu hv huv using exists_pair_eq_one hL hQ hLQ
  have h1 : (fun _ : S ↦ (1 : ℝ)) ∈ KrooLAlphaSpheres.limitClass S := by
    refine ⟨u, v, hu, hv, ?_⟩
    simp only [fun n (x : S) ↦ huv n x x.2]
    exact fun s hs ↦ Eventually.of_forall fun _ _ ↦ refl_mem_uniformity hs
  have h2 : S.domRestrict f ∈ KrooLAlphaSpheres.limitClass S := by
    refine (KrooLAlphaSpheres.mem_limitClass_iff_of_isCompact hS _).2
      ⟨continuousOn_iff_continuous_domRestrict.1 hf, fun x hx ↦ ?_⟩
    obtain ⟨_, hx⟩ := hx
    exact absurd (hx _ h1) one_ne_zero
  obtain ⟨h, g, hh, hg, hu⟩ := h2
  exact ⟨h, g, hh, hg, tendstoUniformlyOn_iff_tendstoUniformly_comp_coe.2 hu⟩

end Quadric

/-- The ellipsoid `{x | ‖T (x - c)‖ ≤ 1}` with centre `c`, where `T` is an invertible linear map and
the norm is the Euclidean norm. -/
def ellipsoid (T : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) (c : Fin d → ℝ) :
    Set (Fin d → ℝ) :=
  {x | ‖T (x - c)‖ ≤ 1}

section Ellipsoid

variable (T : (Fin d → ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin d)) (c : Fin d → ℝ)

private noncomputable def chart : (Fin d → ℝ) ≃ₜ EuclideanSpace ℝ (Fin d) :=
  (Homeomorph.subRight c).trans T.toHomeomorph

private lemma ellipsoid_eq : ellipsoid T c = chart T c ⁻¹' Metric.closedBall 0 1 := by
  ext x; simp [ellipsoid, chart]

lemma isCompact_ellipsoid : IsCompact (ellipsoid T c) := by
  rw [ellipsoid_eq]
  exact (chart T c).isCompact_preimage.2 (isCompact_closedBall _ _)

lemma frontier_ellipsoid : frontier (ellipsoid T c) = {x | ‖T (x - c)‖ = 1} := by
  rw [ellipsoid_eq, ← (chart T c).preimage_frontier, frontier_closedBall _ one_ne_zero]
  ext x; simp [chart]

private noncomputable def coordForm (j : Fin d) : MvPolynomial (Fin d) ℝ :=
  ∑ i, C (T (Pi.single i 1) j) * X i

private lemma coordForm_isHomogeneous (j : Fin d) : (coordForm T j).IsHomogeneous 1 := by
  refine IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
  simpa using (isHomogeneous_C _ _).mul (isHomogeneous_X ℝ i)

private lemma eval_coordForm (x : Fin d → ℝ) (j : Fin d) : eval x (coordForm T j) = T x j := by
  have h : x = ∑ i, x i • (Pi.single i 1 : Fin d → ℝ) := by
    ext k; simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [h, map_sum]
  simp [coordForm, mul_comm]

/-- The boundary of an ellipsoid has the homogeneous approximation property if and only if it does
not contain the origin. -/
theorem ellipsoid_hasHomogeneousApproximation_iff :
    HasHomogeneousApproximation (frontier (ellipsoid T c)) ↔
      (0 : Fin d → ℝ) ∉ frontier (ellipsoid T c) := by
  refine ⟨fun h h0 ↦ not_hasHomogeneousApproximation_of_zero_mem h0 h, fun h0 ↦ ?_⟩
  have hκ : 1 - ‖T c‖ ^ 2 ≠ 0 := by
    intro h
    apply h0
    rw [frontier_ellipsoid, mem_ofPred_eq, zero_sub, map_neg, norm_neg]
    have := norm_nonneg (T c)
    nlinarith
  set κ : ℝ := 1 - ‖T c‖ ^ 2 with hκdef
  refine hasHomogeneousApproximation_of_quadric
    (L := ∑ j, C (-2 * T c j / κ) * coordForm T j) (Q := ∑ j, C κ⁻¹ * coordForm T j ^ 2)
    ((isCompact_ellipsoid T c).of_isClosed_subset isClosed_frontier
      (isCompact_ellipsoid T c).isClosed.frontier_subset) ?_ ?_ ?_
  · refine IsHomogeneous.sum _ _ _ fun j _ ↦ ?_
    simpa using (isHomogeneous_C _ _).mul (coordForm_isHomogeneous T j)
  · refine IsHomogeneous.sum _ _ _ fun j _ ↦ ?_
    simpa using (isHomogeneous_C _ _).mul ((coordForm_isHomogeneous T j).pow 2)
  · intro x hx
    rw [frontier_ellipsoid, mem_ofPred_eq] at hx
    have h1 : ‖T (x - c)‖ ^ 2 = 1 := by rw [hx, one_pow]
    rw [map_sub, EuclideanSpace.real_norm_sq_eq] at h1
    rw [EuclideanSpace.real_norm_sq_eq] at hκdef
    simp only [map_sum, map_mul, map_pow, eval_C, eval_coordForm, ← Finset.sum_add_distrib]
    have h2 : κ * ∑ j, (-2 * T c j / κ * T x j + κ⁻¹ * T x j ^ 2) = κ := by
      rw [Finset.mul_sum]
      have h3 : ∀ j, κ * (-2 * T c j / κ * T x j + κ⁻¹ * T x j ^ 2) =
          (T x - T c) j ^ 2 - T c j ^ 2 := by
        intro j
        rw [PiLp.sub_apply]
        field_simp
        ring
      simp only [h3, Finset.sum_sub_distrib]
      rw [h1, hκdef]
    exact mul_left_cancel₀ hκ (by rw [h2, mul_one])

end Ellipsoid

/-- The Euclidean unit ball `B(a, 1)` in coordinates. -/
def unitBall (a : EuclideanSpace ℝ (Fin d)) : Set (Fin d → ℝ) :=
  WithLp.toLp 2 ⁻¹' Metric.closedBall a 1

lemma unitBall_eq_ellipsoid (a : EuclideanSpace ℝ (Fin d)) :
    unitBall a = ellipsoid (EuclideanSpace.equiv (Fin d) ℝ).symm (a : Fin d → ℝ) := by
  ext x
  rw [unitBall, mem_preimage, mem_closedBall_iff_norm]
  rfl

/-- Theorem 1: the boundary of the Euclidean ball `B(a, 1)` has the homogeneous approximation
property if and only if `|a| ≠ 1`. -/
theorem unitBall_hasHomogeneousApproximation_iff (a : EuclideanSpace ℝ (Fin d)) :
    HasHomogeneousApproximation (frontier (unitBall a)) ↔ ‖a‖ ≠ 1 := by
  rw [unitBall_eq_ellipsoid, ellipsoid_hasHomogeneousApproximation_iff, frontier_ellipsoid,
    mem_ofPred_eq, zero_sub, map_neg, norm_neg]
  rfl

end KrooNonsymmetricBodies
