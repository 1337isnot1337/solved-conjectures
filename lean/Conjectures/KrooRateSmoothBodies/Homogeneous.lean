import Conjectures.KrooRateSmoothBodies.Integral
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# The operator has values in the homogeneous polynomials

For fixed `z` the kernel is a homogeneous polynomial in `x`. The integral of such functions over
`z` is again a homogeneous polynomial, because the homogeneous polynomials of a given degree form a
finite-dimensional space.
-/

open Set MeasureTheory

namespace KrooRateSmoothBodies

/-- In a finite-dimensional space of real functions each function is determined linearly by its
values at finitely many points. -/
lemma exists_interpolation {X : Type*} (V : Submodule ℝ (X → ℝ)) [FiniteDimensional ℝ V] :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → X) (b : ι → X → ℝ), (∀ i, b i ∈ V) ∧
      ∀ v ∈ V, ∀ x, v x = ∑ i, v (p i) * b i x := by
  classical
  let ev : X → Module.Dual ℝ V := fun x ↦ (LinearMap.proj x).comp V.subtype
  have hspan : Submodule.span ℝ (range ev) = ⊤ := by
    have h : (Submodule.span ℝ (range ev)).dualCoannihilator = ⊥ := by
      rw [eq_bot_iff]
      intro v hv
      rw [Submodule.mem_dualCoannihilator] at hv
      rw [Submodule.mem_bot]
      ext x
      exact hv (ev x) (Submodule.subset_span ⟨x, rfl⟩)
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := Submodule.span ℝ (range ev)), h,
      Submodule.dualAnnihilator_bot]
  obtain ⟨s, hs, b, hb⟩ : ∃ (s : Set (Module.Dual ℝ V)) (_ : s ⊆ range ev)
      (b : Module.Basis s ℝ (Module.Dual ℝ V)), ∀ i, b i = i := by
    obtain ⟨s, hs, hs1, hs2⟩ := exists_linearIndependent ℝ (range ev)
    refine ⟨s, hs, Module.Basis.mk hs2 (by rw [Subtype.range_coe, hs1, hspan]), fun i ↦ by simp⟩
  have : Fintype s := FiniteDimensional.fintypeBasisIndex b
  choose p hp using fun i : s ↦ hs i.2
  let σ := (Fintype.equivFin s).symm
  refine ⟨Fin (Fintype.card s), inferInstance, fun i ↦ p (σ i),
    fun i x ↦ b.repr (ev x) (σ i), ?_, ?_⟩
  · intro i
    -- the coordinate functions are given by elements of the bidual
    obtain ⟨w, hw⟩ := (Module.evalEquiv ℝ V).surjective (b.coord (σ i))
    have : (fun x ↦ b.repr (ev x) (σ i)) = (w : X → ℝ) := by
      ext x
      have := LinearMap.congr_fun hw (ev x)
      simpa [ev] using this.symm
    change (fun x ↦ b.repr (ev x) (σ i)) ∈ V
    rw [this]; exact w.2
  · intro v hv x
    have h1 := congrArg (fun l : Module.Dual ℝ V ↦ l ⟨v, hv⟩) (b.sum_repr (ev x))
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, hb] at h1
    change _ = v x at h1
    rw [← h1, ← σ.sum_comp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← hp (σ i), mul_comm]
    rfl

variable {d : ℕ}

/-- The functions on `ℝ ^ d` given by homogeneous polynomials of degree `n`. -/
noncomputable def homogeneousFunctions (d n : ℕ) : Submodule ℝ (EuclideanSpace ℝ (Fin d) → ℝ) :=
  (MvPolynomial.homogeneousSubmodule (Fin d) ℝ n).map
    (LinearMap.pi fun x ↦ (MvPolynomial.aeval fun i ↦ x i).toLinearMap)

lemma mem_homogeneousFunctions {n : ℕ} {F : EuclideanSpace ℝ (Fin d) → ℝ} :
    F ∈ homogeneousFunctions d n ↔ ∃ q : MvPolynomial (Fin d) ℝ, q.IsHomogeneous n ∧
      ∀ x, F x = MvPolynomial.eval (fun i ↦ x i) q := by
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨q, hq, fun x ↦ by simp [MvPolynomial.aeval_eq_eval]⟩
  · rintro ⟨q, hq, h⟩
    exact ⟨q, hq, funext fun x ↦ by simp [h, MvPolynomial.aeval_eq_eval]⟩

instance (n : ℕ) : FiniteDimensional ℝ (homogeneousFunctions d n) := by
  have : FiniteDimensional ℝ (MvPolynomial.homogeneousSubmodule (Fin d) ℝ n) :=
    Module.Finite.iff_fg.2 (MvPolynomial.homogeneousSubmodule_fg _ _ n)
  unfold homogeneousFunctions
  infer_instance

/-- Integrals of homogeneous polynomials with a parameter are homogeneous polynomials. -/
lemma integral_mem {n : ℕ} {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    {k : EuclideanSpace ℝ (Fin d) → Z → ℝ} (hk : ∀ z, (fun x ↦ k x z) ∈ homogeneousFunctions d n)
    (g : Z → ℝ) (hi : ∀ x, Integrable (fun z ↦ g z * k x z) μ) :
    (fun x ↦ ∫ z, g z * k x z ∂μ) ∈ homogeneousFunctions d n := by
  obtain ⟨ι, _, p, b, hb, h⟩ := exists_interpolation (homogeneousFunctions d n)
  have e : (fun x ↦ ∫ z, g z * k x z ∂μ) = ∑ i, (∫ z, g z * k (p i) z ∂μ) • b i := by
    ext x
    rw [Finset.sum_apply]
    simp only [Pi.smul_apply, smul_eq_mul]
    simp_rw [← integral_mul_const]
    rw [← integral_finsetSum _ fun i _ ↦ (hi (p i)).mul_const _]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
    change g z * k x z = _
    rw [h _ (hk z) x, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [e]
  exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (hb i)

lemma isHomogeneous_cheb {q b : MvPolynomial (Fin d) ℝ} (hq : q.IsHomogeneous 2)
    (hb : b.IsHomogeneous 2) (m : ℕ) : (cheb q b m).IsHomogeneous (2 * m) := by
  have hC : ∀ (c : ℝ) {p : MvPolynomial (Fin d) ℝ} {n : ℕ}, p.IsHomogeneous n →
      (MvPolynomial.C c * p).IsHomogeneous n := fun c p n hp ↦ by
    simpa using (MvPolynomial.isHomogeneous_C (Fin d) c).mul hp
  have h2 : (2 : MvPolynomial (Fin d) ℝ) = MvPolynomial.C 2 := (map_ofNat _ 2).symm
  have h3 : (3 : MvPolynomial (Fin d) ℝ) = MvPolynomial.C 3 := (map_ofNat _ 3).symm
  have h4 : (4 : MvPolynomial (Fin d) ℝ) = MvPolynomial.C 4 := (map_ofNat _ 4).symm
  induction m using Nat.twoStepInduction with
  | zero => exact MvPolynomial.isHomogeneous_one _ _
  | one =>
    simp only [cheb]
    rw [h3, h4]
    exact (hC _ hb).sub (hC _ hq)
  | more m e1 e2 =>
    simp only [cheb]
    rw [h2]
    have a1 := (hC 2 (hb.sub (hC 2 hq))).mul e2
    have a2 := (hb.pow 2).mul e1
    rw [show 2 + 2 * (m + 1) = 2 * (m + 2) by ring] at a1
    rw [show 2 * 2 + 2 * m = 2 * (m + 2) by ring] at a2
    exact a1.sub a2

/-- A linear functional as a homogeneous polynomial of degree one. -/
lemma exists_linear (l : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) : ∃ q : MvPolynomial (Fin d) ℝ,
    q.IsHomogeneous 1 ∧ ∀ x, MvPolynomial.eval (fun i ↦ x i) q = l x := by
  refine ⟨∑ i, MvPolynomial.C (l (EuclideanSpace.single i 1)) * MvPolynomial.X i,
    MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ ?_, fun x ↦ ?_⟩
  · simpa using (MvPolynomial.isHomogeneous_C (Fin d) _).mul (MvPolynomial.isHomogeneous_X ℝ i)
  · have : x = ∑ i, x i • EuclideanSpace.single i (1 : ℝ) := by
      ext j; simp [Finset.sum_apply, Pi.single_apply]
    conv_rhs => rw [this]
    simp [map_sum, mul_comm]

/-- For fixed `z` the kernel is a homogeneous polynomial of degree `e + 2 m j`. -/
lemma kernel_mem (K : Set (EuclideanSpace ℝ (Fin d)))
    (ν : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) (R : ℝ) (e j m : ℕ)
    (z : EuclideanSpace ℝ (Fin d)) :
    (fun x ↦ kernel K ν R e j m x z) ∈ homogeneousFunctions d (e + 2 * m * j) := by
  obtain ⟨a, ha, hax⟩ := exists_linear (ν ((gauge K z)⁻¹ • z))
  let q : MvPolynomial (Fin d) ℝ := MvPolynomial.C (R ^ 2)⁻¹ *
    ∑ i, (MvPolynomial.X i - MvPolynomial.C (z i) * a) ^ 2
  have hq : q.IsHomogeneous 2 := by
    have h1 : (∑ i, (MvPolynomial.X i - MvPolynomial.C (z i) * a) ^ 2).IsHomogeneous 2 := by
      refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ ↦ ?_
      have h2 : (MvPolynomial.C (z i) * a).IsHomogeneous 1 := by
        simpa using (MvPolynomial.isHomogeneous_C (Fin d) (z i)).mul ha
      simpa using ((MvPolynomial.isHomogeneous_X ℝ i).sub h2).pow 2
    simpa using (MvPolynomial.isHomogeneous_C (Fin d) (R ^ 2)⁻¹).mul h1
  have ha2 : (a ^ 2).IsHomogeneous 2 := by simpa using ha.pow 2
  refine mem_homogeneousFunctions.2
    ⟨a ^ e * (MvPolynomial.C (2 * m + 1 : ℝ)⁻¹ * cheb q (a ^ 2) m) ^ j, ?_, fun x ↦ ?_⟩
  · have h1 : (MvPolynomial.C (2 * m + 1 : ℝ)⁻¹ * cheb q (a ^ 2) m).IsHomogeneous (2 * m) := by
      simpa using (MvPolynomial.isHomogeneous_C (Fin d) (2 * m + 1 : ℝ)⁻¹).mul
        (isHomogeneous_cheb hq ha2 m)
    simpa using (ha.pow e).mul (h1.pow j)
  · have h1 : MvPolynomial.eval (fun i ↦ x i) q =
        ‖x - coef K ν x z • z‖ ^ 2 / R ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [q, hax, coef, div_eq_inv_mul, mul_comm]
    rw [map_mul, map_pow, map_pow, map_mul, map_cheb, h1, map_pow, hax, MvPolynomial.eval_C,
      kernel, div_eq_inv_mul]
    rfl

end KrooRateSmoothBodies
