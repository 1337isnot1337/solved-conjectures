import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Polynomial
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# A smooth fixed point theorem

Mathlib does not contain Brouwer's fixed point theorem. The construction of the self-consistent
measure only needs it for continuously differentiable maps, for which the volume argument of
Milnor and Rogers is short. We prove

* `exists_fixedPoint_of_bounded`: a bounded `C¹` map of a finite-dimensional inner product space
  into itself has a fixed point;
* `exists_fixedPoint_probSimplex`: a `C¹` map of `ι → ℝ` which maps the standard simplex into itself
  has a fixed point in the simplex.
-/

open MeasureTheory Set Metric Polynomial
open scoped NNReal ENNReal Topology

namespace CompactPerfectSetSquare

/-- `det (1 + M)` is a fixed linear combination of the values `det (1 + t j • M)`, for any
sufficiently many distinct nodes `t j`. The coefficients do not depend on `M` and have sum one. -/
lemma det_interpolation {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (t : ℕ → ℝ) (ht : Function.Injective t) :
    ∃ c : ℕ → ℝ, ∑ j ∈ Finset.range (Module.finrank ℝ E + 1), c j = 1 ∧
      ∀ M : E →L[ℝ] E, (ContinuousLinearMap.id ℝ E + M).det =
        ∑ j ∈ Finset.range (Module.finrank ℝ E + 1),
          c j * (ContinuousLinearMap.id ℝ E + t j • M).det := by
  classical
  set s := Finset.range (Module.finrank ℝ E + 1)
  have hinj : Set.InjOn t s := ht.injOn
  refine ⟨fun j ↦ (Lagrange.basis s t j).eval 1, ?_, fun M ↦ ?_⟩
  · rw [← Polynomial.eval_finsetSum, Lagrange.sum_basis hinj ⟨0, by simp [s]⟩]
    simp
  · let b := Module.finBasis ℝ E
    let A := LinearMap.toMatrix b b (M : E →ₗ[ℝ] E)
    let p : ℝ[X] := ((X : ℝ[X]) • A.map C + (1 : Matrix _ _ ℝ).map C).det
    have hp (x : ℝ) : p.eval x = (ContinuousLinearMap.id ℝ E + x • M).det := by
      have h1 : (ContinuousLinearMap.id ℝ E + x • M).det =
          LinearMap.det ((LinearMap.id : E →ₗ[ℝ] E) + x • (M : E →ₗ[ℝ] E)) := rfl
      rw [h1, ← LinearMap.det_toMatrix b]
      simp only [p]
      rw [← Polynomial.coe_evalRingHom, RingHom.map_det]
      congr 1
      ext i j
      by_cases h : i = j
      · subst h
        simp [A, LinearMap.toMatrix_apply]
        ring
      · simp [A, LinearMap.toMatrix_apply, h, Finsupp.single_eq_of_ne h]
        ring
    have hdeg : p.degree < s.card := by
      refine lt_of_le_of_lt Polynomial.degree_le_natDegree ?_
      have := Polynomial.natDegree_det_X_add_C_le A (1 : Matrix _ _ ℝ)
      simp only [Fintype.card_fin] at this
      simp only [s, Finset.card_range]
      exact_mod_cast Nat.lt_succ_of_le this
    have h2 := Lagrange.eq_interpolate hinj hdeg
    have h3 := hp 1
    rw [one_smul] at h3
    rw [← h3, h2, Lagrange.interpolate_apply, Polynomial.eval_finsetSum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Polynomial.eval_mul, Polynomial.eval_C, mul_comm, ← hp]

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- A function which is Lipschitz on a closed ball and vanishes on its boundary sphere stays
Lipschitz when it is replaced by zero outside the open ball. -/
lemma lipschitz_cutoff {ρ : ℝ} {g : E → E} {C : ℝ≥0}
    (hg : LipschitzOnWith C g (closedBall 0 ρ)) (h0 : ∀ x, ‖x‖ = ρ → g x = 0) :
    LipschitzWith C (fun x ↦ if ‖x‖ < ρ then g x else 0) := by
  have key : ∀ x y : E, ‖x‖ < ρ → ¬ ‖y‖ < ρ → dist (g x) 0 ≤ C * dist x y := by
    intro x y hx hy
    have hc : ContinuousOn (fun s : ℝ ↦ ‖x + s • (y - x)‖) (Icc 0 1) := by fun_prop
    obtain ⟨s, hs, hs'⟩ := intermediate_value_Icc zero_le_one hc
      (show ρ ∈ Icc _ _ by simpa using ⟨hx.le, not_lt.1 hy⟩)
    simp only at hs'
    rw [← h0 _ hs']
    refine (hg.dist_le_mul x (by simpa using hx.le) _ (by simpa using hs'.le)).trans ?_
    gcongr
    rw [dist_self_add_right, norm_smul, Real.norm_of_nonneg hs.1, dist_comm, dist_eq_norm]
    exact mul_le_of_le_one_left (norm_nonneg _) hs.2
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  by_cases hx : ‖x‖ < ρ <;> by_cases hy : ‖y‖ < ρ
  · simpa [hx, hy] using hg.dist_le_mul x (by simpa using hx.le) y (by simpa using hy.le)
  · simpa [hx, hy] using key x y hx hy
  · simpa [hx, hy, dist_comm] using key y x hy hx
  · simp only [hx, hy, ite_false, dist_self]
    positivity

/-- A small Lipschitz perturbation of the identity which is supported in an open ball maps that
ball onto itself. -/
lemma perturbation_bijOn {ρ : ℝ} {G : E → E} {C : ℝ≥0} (hG : LipschitzWith C G)
    (h0 : ∀ x, ρ ≤ ‖x‖ → G x = 0) {t : ℝ} (ht0 : 0 ≤ t) (ht : t * C < 1) :
    BijOn (fun x ↦ x + t • G x) (ball 0 ρ) (ball 0 ρ) := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set φ : E → E := fun x ↦ x + t • G x
  have hlip : LipschitzWith (t.toNNReal * C) (fun x ↦ t • G x) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [dist_smul₀, Real.norm_of_nonneg ht0, NNReal.coe_mul, Real.coe_toNNReal _ ht0, mul_assoc]
    gcongr
    exact hG.dist_le_mul x y
  have hK : t.toNNReal * C < 1 := by
    rw [← NNReal.coe_lt_coe]; simpa [Real.coe_toNNReal _ ht0] using ht
  have hinj : Function.Injective φ := by
    intro x y hxy
    have h1 : x - y = t • G y - t • G x := by
      have : x + t • G x = y + t • G y := hxy
      rw [sub_eq_sub_iff_add_eq_add, this, add_comm]
    by_contra hne
    have h2 := hlip.dist_le_mul y x
    rw [dist_eq_norm, ← h1, ← dist_eq_norm, dist_comm y x] at h2
    have h3 : 0 < dist x y := dist_pos.2 hne
    have h4 : ((t.toNNReal * C : ℝ≥0) : ℝ) < 1 := by exact_mod_cast hK
    nlinarith
  have hsurj : Function.Surjective φ := by
    intro y
    have hc : ContractingWith (t.toNNReal * C) (fun x ↦ y - t • G x) := by
      refine ⟨hK, LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩
      rw [dist_sub_left]
      exact hlip.dist_le_mul a b
    refine ⟨hc.fixedPoint, ?_⟩
    have := hc.fixedPoint_isFixedPt
    simp only [Function.IsFixedPt] at this
    simp only [φ]
    nth_rw 1 [← this]
    abel
  have hout : ∀ x, ρ ≤ ‖x‖ → φ x = x := fun x hx ↦ by simp [φ, h0 x hx]
  refine ⟨fun x hx ↦ ?_, hinj.injOn, fun y hy ↦ ?_⟩
  · by_contra hc
    have h1 : ρ ≤ ‖φ x‖ := by simpa using hc
    have h2 := hinj (hout _ h1)
    rw [h2] at h1
    exact absurd h1 (by simpa using hx)
  · obtain ⟨x, rfl⟩ := hsurj y
    refine ⟨x, ?_, rfl⟩
    by_contra hc
    have h1 : ρ ≤ ‖x‖ := by simpa using hc
    rw [hout x h1] at hy
    exact hc hy

/-- There is no `C¹` map of the whole space into the sphere of radius `ρ > 0` which fixes every
point of that sphere. -/
theorem no_smooth_retraction {ρ : ℝ} (hρ : 0 < ρ) {f : E → E} (hf : ContDiff ℝ 1 f)
    (h1 : ∀ x, ‖f x‖ = ρ) (h2 : ∀ x, ‖x‖ = ρ → f x = x) : False := by
  borelize E
  set g : E → E := fun x ↦ f x - x
  have hg : ContDiff ℝ 1 g := hf.sub contDiff_id
  have hg' : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  obtain ⟨C₀, hC₀⟩ := (isCompact_closedBall (0 : E) ρ).exists_bound_of_continuousOn hg'.continuousOn
  set C : ℝ≥0 := C₀.toNNReal
  have hC : ∀ x ∈ closedBall (0 : E) ρ, ‖fderiv ℝ g x‖ ≤ C := fun x hx ↦
    (hC₀ x hx).trans (Real.le_coe_toNNReal _)
  have hlip : LipschitzOnWith C g (closedBall 0 ρ) :=
    (convex_closedBall (0 : E) ρ).lipschitzOnWith_of_nnnorm_fderiv_le
      (fun x _ ↦ hg.differentiable one_ne_zero x) (fun x hx ↦ by exact_mod_cast hC x hx)
  set G : E → E := fun x ↦ if ‖x‖ < ρ then g x else 0
  have hG : LipschitzWith C G := lipschitz_cutoff hlip fun x hx ↦ by simp [g, h2 x hx]
  -- the determinant is positive near the identity
  have hdetc : Continuous (fun M : E →L[ℝ] E ↦ M.det) := ContinuousLinearMap.continuous_det
  have hpos : ∀ᶠ M in 𝓝 (0 : E →L[ℝ] E), 0 < (ContinuousLinearMap.id ℝ E + M).det := by
    have hc : Continuous (fun M : E →L[ℝ] E ↦ (ContinuousLinearMap.id ℝ E + M).det) :=
      hdetc.comp (continuous_const.add continuous_id)
    refine hc.continuousAt.eventually (lt_mem_nhds ?_)
    simp [ContinuousLinearMap.det]
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.1 hpos
  have hC1 : (0 : ℝ) < C + 1 := by positivity
  set a : ℝ := min δ 1 / (C + 1)
  have ha : 0 < a := by positivity
  have hvol : ∀ t, 0 < t → t < a →
      ∫ x in ball (0 : E) ρ, (ContinuousLinearMap.id ℝ E + t • fderiv ℝ g x).det
        = volume.real (ball (0 : E) ρ) := by
    intro t ht0 hta
    have hta' : t * (C + 1) < min δ 1 := (lt_div_iff₀ hC1).1 hta
    have hb := perturbation_bijOn (ρ := ρ) hG (fun x hx ↦ by simp [G, not_lt.2 hx]) ht0.le
      (by nlinarith [min_le_right δ 1])
    have hd : ∀ x ∈ ball (0 : E) ρ, HasFDerivWithinAt (fun x ↦ x + t • G x)
        (ContinuousLinearMap.id ℝ E + t • fderiv ℝ g x) (ball 0 ρ) x := by
      intro x hx
      have h3 : HasFDerivAt (fun x ↦ x + t • g x)
          (ContinuousLinearMap.id ℝ E + t • fderiv ℝ g x) x :=
        (hasFDerivAt_id x).add ((hg.differentiable one_ne_zero x).hasFDerivAt.const_smul t)
      refine h3.hasFDerivWithinAt.congr (fun y hy ↦ ?_) ?_
      · have : ‖y‖ < ρ := by simpa using hy
        simp [G, this]
      · have : ‖x‖ < ρ := by simpa using hx
        simp [G, this]
    have h4 := lintegral_abs_det_fderiv_eq_addHaar_image volume measurableSet_ball hd hb.injOn
    rw [hb.image_eq] at h4
    have hp : ∀ x ∈ ball (0 : E) ρ, 0 < (ContinuousLinearMap.id ℝ E + t • fderiv ℝ g x).det := by
      intro x hx
      apply hδ'
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg ht0.le]
      have := hC x (ball_subset_closedBall hx)
      nlinarith [min_le_left δ 1]
    rw [integral_eq_lintegral_of_nonneg_ae, Measure.real, ← h4]
    · congr 1
      refine setLIntegral_congr_fun measurableSet_ball fun x hx ↦ ?_
      simp only [abs_of_pos (hp x hx)]
    · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx using (hp x hx).le
    · exact (hdetc.comp (continuous_const.add
        (hg'.const_smul t))).aestronglyMeasurable
  let t : ℕ → ℝ := fun j ↦ a / (j + 2)
  have ht : Function.Injective t := by
    intro i j hij
    have hi : (0 : ℝ) < i + 2 := by positivity
    have hj : (0 : ℝ) < j + 2 := by positivity
    simp only [t] at hij
    rw [div_eq_div_iff hi.ne' hj.ne'] at hij
    have := mul_left_cancel₀ ha.ne' hij
    exact_mod_cast (by linarith : (i : ℝ) = j)
  obtain ⟨c, hc1, hc⟩ := det_interpolation (E := E) t ht
  have hzero : ∀ x : E, (ContinuousLinearMap.id ℝ E + fderiv ℝ g x).det = 0 := by
    intro x
    have hfd := (hf.differentiable one_ne_zero x).hasFDerivAt
    have e1 : fderiv ℝ g x = fderiv ℝ f x - ContinuousLinearMap.id ℝ E :=
      (hfd.sub (hasFDerivAt_id x)).fderiv
    rw [e1, add_sub_cancel]
    by_contra hne
    have horth : ∀ v, inner ℝ (f x) (fderiv ℝ f x v) = 0 := by
      intro v
      have e2 := hfd.norm_sq
      have e3 : (fun y ↦ ‖f y‖ ^ 2) = fun _ ↦ ρ ^ 2 := by ext y; rw [h1]
      rw [e3] at e2
      have e4 := e2.unique (hasFDerivAt_const _ _)
      have e5 := congrArg (fun L : E →L[ℝ] ℝ ↦ L v) e4
      simpa using e5
    have hu : IsUnit (LinearMap.det (fderiv ℝ f x : E →ₗ[ℝ] E)) := isUnit_iff_ne_zero.2 hne
    obtain ⟨v, hv⟩ := ((LinearMap.isUnit_iff_range_eq_top _).1
      ((LinearMap.isUnit_iff_isUnit_det _).2 hu) ▸ Submodule.mem_top :
        f x ∈ LinearMap.range (fderiv ℝ f x : E →ₗ[ℝ] E))
    have := horth v
    rw [show fderiv ℝ f x v = f x from hv, real_inner_self_eq_norm_sq, h1] at this
    exact (pow_pos hρ 2).ne' this
  have hint : ∀ s : ℝ, IntegrableOn
      (fun x ↦ (ContinuousLinearMap.id ℝ E + s • fderiv ℝ g x).det) (ball (0 : E) ρ) := fun s ↦
    ((hdetc.comp (continuous_const.add (hg'.const_smul s))).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 ρ)).mono_set ball_subset_closedBall
  have hfin : (0 : ℝ) = volume.real (ball (0 : E) ρ) := by
    calc (0 : ℝ) = ∫ x in ball (0 : E) ρ, (ContinuousLinearMap.id ℝ E + fderiv ℝ g x).det := by
          exact (setIntegral_eq_zero_of_forall_eq_zero fun x _ ↦ hzero x).symm
      _ = ∑ j ∈ Finset.range (Module.finrank ℝ E + 1), c j * volume.real (ball (0 : E) ρ) := by
          rw [show (fun x ↦ (ContinuousLinearMap.id ℝ E + fderiv ℝ g x).det) = _ from
            funext fun x ↦ hc (fderiv ℝ g x)]
          rw [integral_finsetSum _ fun j _ ↦ (hint (t j)).const_mul (c j)]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [integral_const_mul, hvol (t j) (by positivity)]
          refine div_lt_self ha ?_
          have : (0 : ℝ) ≤ j := by positivity
          linarith
      _ = _ := by rw [← Finset.sum_mul, hc1, one_mul]
  exact (ENNReal.toReal_pos (measure_ball_pos volume (0 : E) hρ).ne'
    measure_ball_lt_top.ne).ne hfin

/-- A bounded `C¹` map of a finite-dimensional inner product space into itself has a fixed point. -/
theorem exists_fixedPoint_of_bounded {G : E → E} (hG : ContDiff ℝ 1 G) {R : ℝ}
    (hR : ∀ x, ‖G x‖ ≤ R) : ∃ x, G x = x := by
  by_contra! hne
  have hR0 : 0 ≤ R := (norm_nonneg _).trans (hR 0)
  let χ : ContDiffBump (0 : E) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  set v : E → E := fun x ↦ x - χ x • G x
  have hv : ContDiff ℝ 1 v := contDiff_id.sub (χ.contDiff.smul hG)
  have hv0 : ∀ x, v x ≠ 0 := by
    intro x hx
    have hx' : x = χ x • G x := sub_eq_zero.1 hx
    have hle : ‖x‖ ≤ R := by
      rw [hx', norm_smul, Real.norm_of_nonneg χ.nonneg]
      exact (mul_le_of_le_one_left (norm_nonneg _) χ.le_one).trans (hR x)
    have h1 : χ x = 1 := χ.one_of_mem_closedBall (by
      rw [mem_closedBall, dist_zero_right]; exact hle.trans (le_add_of_nonneg_right zero_le_one))
    rw [h1, one_smul] at hx'
    exact hne x hx'.symm
  have hρ : 0 < R + 2 := by linarith
  refine no_smooth_retraction hρ (f := fun x ↦ ((R + 2) / ‖v x‖) • v x) ?_ (fun x ↦ ?_)
    fun x hx ↦ ?_
  · exact (contDiff_const.div (hv.norm ℝ hv0) fun x ↦ norm_ne_zero_iff.2 (hv0 x)).smul hv
  · have := norm_pos_iff.2 (hv0 x)
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    field_simp
  · have h1 : χ x = 0 := χ.zero_of_le_dist (by rw [dist_zero_right, hx])
    simp only [v, h1, zero_smul, sub_zero, hx, div_self hρ.ne', one_smul]

end

/-- The probability vectors indexed by a finite type. -/
def probSimplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) := {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

lemma probSimplex_nonempty (ι : Type*) [Fintype ι] [Nonempty ι] : (probSimplex ι).Nonempty := by
  classical
  refine ⟨Pi.single (Classical.arbitrary ι) 1, fun i ↦ ?_, by simp⟩
  by_cases h : i = Classical.arbitrary ι
  · subst h; simp
  · simp [h]

lemma isCompact_probSimplex (ι : Type*) [Fintype ι] : IsCompact (probSimplex ι) := by
  refine (isCompact_Icc (a := (0 : ι → ℝ)) (b := 1)).of_isClosed_subset ?_ fun p hp ↦
    ⟨hp.1, fun i ↦ ?_⟩
  · have : probSimplex ι = Ici 0 ∩ {p | ∑ i, p i = 1} := by
      ext p; simp [probSimplex, Pi.le_def]
    rw [this]
    exact isClosed_Ici.inter (isClosed_eq (by fun_prop) (by fun_prop))
  · rw [Pi.one_apply, ← hp.2]
    exact Finset.single_le_sum (fun j _ ↦ hp.1 j) (Finset.mem_univ i)

/-- A `C¹` map which maps the standard simplex into itself has a fixed point in the simplex. -/
theorem exists_fixedPoint_probSimplex {ι : Type*} [Fintype ι] [Nonempty ι]
    {T : (ι → ℝ) → ι → ℝ} (hT : ContDiff ℝ 1 T)
    (hmap : ∀ p ∈ probSimplex ι, T p ∈ probSimplex ι) :
    ∃ p ∈ probSimplex ι, T p = p := by
  classical
  have hk : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hle : ∀ p ∈ probSimplex ι, ∀ i, p i ≤ 1 := fun p hp i ↦
    hp.2 ▸ Finset.single_le_sum (fun j _ ↦ hp.1 j) (Finset.mem_univ i)
  -- approximate fixed points
  have key : ∀ η : ℝ, 0 < η → η < 1 → ∃ p ∈ probSimplex ι, ‖T p - p‖ ≤ η := by
    intro η h0 h1
    let s : EuclideanSpace ℝ ι → ι → ℝ := fun x i ↦ Real.exp (x i) / ∑ j, Real.exp (x j)
    have hZ : ∀ x : EuclideanSpace ℝ ι, 0 < ∑ j, Real.exp (x j) := fun x ↦
      Finset.sum_pos (fun j _ ↦ Real.exp_pos _) Finset.univ_nonempty
    have hs : ∀ x, s x ∈ probSimplex ι := fun x ↦
      ⟨fun i ↦ div_nonneg (Real.exp_pos _).le (hZ x).le, by
        simp only [s]; rw [← Finset.sum_div, div_self (hZ x).ne']⟩
    have hcoord : ∀ i, ContDiff ℝ 1 (fun x : EuclideanSpace ℝ ι ↦ x i) := fun i ↦
      contDiff_euclidean.1 contDiff_id i
    have hsd : ContDiff ℝ 1 s := contDiff_pi.2 fun i ↦
      (hcoord i).exp.div (ContDiff.sum fun j _ ↦ (hcoord j).exp) fun x ↦ (hZ x).ne'
    let q : EuclideanSpace ℝ ι → ι → ℝ := fun x i ↦
      (1 - η) * T (s x) i + η / Fintype.card ι
    have hql : ∀ x i, η / Fintype.card ι ≤ q x i := fun x i ↦
      le_add_of_nonneg_left (mul_nonneg (by linarith) ((hmap _ (hs x)).1 i))
    have hq0 : ∀ x i, 0 < q x i := fun x i ↦ lt_of_lt_of_le (by positivity) (hql x i)
    have hq1 : ∀ x, ∑ i, q x i = 1 := by
      intro x
      simp only [q, Finset.sum_add_distrib, ← Finset.mul_sum, (hmap _ (hs x)).2,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      field_simp
      ring
    have hqle : ∀ x i, q x i ≤ 1 := fun x i ↦
      hq1 x ▸ Finset.single_le_sum (fun j _ ↦ (hq0 x j).le) (Finset.mem_univ i)
    let G : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι := fun x ↦
      WithLp.toLp 2 fun i ↦ Real.log (q x i)
    have hG : ContDiff ℝ 1 G := contDiff_euclidean.2 fun i ↦
      ((contDiff_const.mul (contDiff_pi.1 (hT.comp hsd) i)).add contDiff_const).log
        fun x ↦ (hq0 x i).ne'
    obtain ⟨x, hx⟩ := exists_fixedPoint_of_bounded hG
      (R := √(∑ _i : ι, (Real.log (η / Fintype.card ι)) ^ 2)) (by
        intro x
        rw [EuclideanSpace.norm_eq]
        refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ ↦ ?_)
        rw [Real.norm_eq_abs, sq_abs]
        have h3 : Real.log (η / Fintype.card ι) ≤ Real.log (q x i) :=
          Real.log_le_log (by positivity) (hql x i)
        have h4 : Real.log (q x i) ≤ 0 := Real.log_nonpos (hq0 x i).le (hqle x i)
        simp only [G]
        nlinarith)
    have hx' : ∀ i, Real.exp (x i) = q x i := by
      intro i
      have : Real.log (q x i) = x i := congrArg (fun y : EuclideanSpace ℝ ι ↦ y i) hx
      rw [← this, Real.exp_log (hq0 x i)]
    have hsx : ∀ i, s x i = q x i := by
      intro i
      simp only [s, hx', hq1, div_one]
    refine ⟨s x, hs x, (pi_norm_le_iff_of_nonneg h0.le).2 fun i ↦ ?_⟩
    have h5 := hsx i
    simp only [q] at h5
    have h6 := (hmap _ (hs x)).1 i
    have h7 := hle _ (hmap _ (hs x)) i
    have h8 : η / Fintype.card ι ≤ η := div_le_self h0.le (by exact_mod_cast Fintype.card_pos)
    have h9 : 0 < η / Fintype.card ι := by positivity
    rw [Pi.sub_apply, Real.norm_eq_abs, abs_le]
    constructor <;> nlinarith
  obtain ⟨p₀, hp₀, hmin⟩ := (isCompact_probSimplex ι).exists_isMinOn
    (probSimplex_nonempty ι)
    (f := fun p ↦ ‖T p - p‖) (hT.continuous.sub continuous_id).norm.continuousOn
  refine ⟨p₀, hp₀, ?_⟩
  by_contra hne
  have hpos : 0 < ‖T p₀ - p₀‖ := norm_pos_iff.2 (sub_ne_zero.2 hne)
  obtain ⟨p, hp, hp'⟩ := key (min (‖T p₀ - p₀‖) 1 / 2) (by positivity)
    (by linarith [min_le_right ‖T p₀ - p₀‖ 1])
  have := isMinOn_iff.1 hmin p hp
  linarith [min_le_left ‖T p₀ - p₀‖ 1]

end CompactPerfectSetSquare
