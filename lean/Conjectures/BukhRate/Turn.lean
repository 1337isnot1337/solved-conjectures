import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.Star.Unitary
import Conjectures.BukhRate.Shift
import Conjectures.BukhRate.Space

/-!
# Rotations of coordinate planes and a random isometry

Haar measure on the compact group of linear isometries of `ℝᵈ` gives a random isometry whose law
is invariant under every linear isometry, in particular under the rotations of the coordinate
planes.
-/

noncomputable section

open Filter Topology MeasureTheory

namespace BukhRate

variable {d : ℕ}

/-- The component of a point in a coordinate plane. -/
def prj (p q : Fin d) : Eu d →ₗ[ℝ] ℂ where
  toFun x := (x p : ℂ) + (x q : ℂ) * Complex.I
  map_add' x y := by simp; ring
  map_smul' c x := by simp; ring

theorem prj_apply (p q : Fin d) (x : Eu d) : prj p q x = (x p : ℂ) + (x q : ℂ) * Complex.I := rfl

@[simp] theorem prj_re (p q : Fin d) (x : Eu d) : (prj p q x).re = x p := by simp [prj_apply]

@[simp] theorem prj_im (p q : Fin d) (x : Eu d) : (prj p q x).im = x q := by simp [prj_apply]

theorem continuous_prj (p q : Fin d) : Continuous (prj p q : Eu d → ℂ) :=
  LinearMap.continuous_of_finiteDimensional _

/-- The point of a coordinate plane with given coordinates. -/
def inj (p q : Fin d) : ℂ →ₗ[ℝ] Eu d where
  toFun z := WithLp.toLp 2 fun i => if i = p then z.re else if i = q then z.im else 0
  map_add' x y := by
    ext i
    simp only [PiLp.add_apply, Complex.add_re, Complex.add_im]
    split_ifs <;> simp
  map_smul' c x := by
    ext i
    simp only [PiLp.smul_apply, Complex.real_smul, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      RingHom.id_apply, smul_eq_mul]
    split_ifs <;> simp

theorem inj_apply (p q : Fin d) (z : ℂ) (i : Fin d) :
    inj p q z i = if i = p then z.re else if i = q then z.im else 0 := rfl

theorem continuous_inj (p q : Fin d) : Continuous (inj p q : ℂ → Eu d) :=
  LinearMap.continuous_of_finiteDimensional _

theorem prj_inj {p q : Fin d} (hpq : p ≠ q) (z : ℂ) : prj p q (inj p q z) = z := by
  apply Complex.ext <;> simp [inj_apply, hpq.symm]

theorem inj_ofReal {p q : Fin d} (c : ℝ) : inj p q (c : ℂ) = EuclideanSpace.single p c := by
  ext i
  rw [inj_apply, PiLp.single_apply]
  simp

/-- Rotation of a coordinate plane by an angle, as a linear map. -/
def turnLin (p q : Fin d) (t : ℝ) : Eu d →ₗ[ℝ] Eu d :=
  LinearMap.id + inj p q ∘ₗ (LinearMap.mulLeft ℝ (ex t - 1)) ∘ₗ prj p q

theorem turnLin_apply (p q : Fin d) (t : ℝ) (x : Eu d) :
    turnLin p q t x = x + inj p q ((ex t - 1) * prj p q x) := rfl

theorem prj_turnLin {p q : Fin d} (hpq : p ≠ q) (t : ℝ) (x : Eu d) :
    prj p q (turnLin p q t x) = ex t * prj p q x := by
  rw [turnLin_apply, map_add, prj_inj hpq]
  ring

theorem norm_turnLin {p q : Fin d} (hpq : p ≠ q) (t : ℝ) (x : Eu d) :
    ‖turnLin p q t x‖ = ‖x‖ := by
  have key (y : Eu d) : ‖y‖ ^ 2 = Complex.normSq (prj p q y) +
      ∑ i ∈ (Finset.univ.erase p).erase q, y i ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ p),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpq.symm, Finset.mem_univ q⟩),
      Complex.normSq_apply, prj_re, prj_im]
    simp only [Real.norm_eq_abs, sq_abs]
    ring
  have h : ‖turnLin p q t x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [key, key, prj_turnLin hpq, map_mul, Complex.normSq_eq_norm_sq (ex t), norm_ex, one_pow,
      one_mul]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    have h2 := (Finset.mem_erase.mp hi).1
    have h1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hi).2).1
    rw [turnLin_apply, PiLp.add_apply, inj_apply, ite_eq_right h1, ite_eq_right h2, add_zero]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- Rotation of a coordinate plane by an angle. -/
def rot (p q : Fin d) (hpq : p ≠ q) (t : ℝ) : Eu d ≃ₗᵢ[ℝ] Eu d :=
  LinearIsometry.toLinearIsometryEquiv ⟨turnLin p q t, norm_turnLin hpq t⟩ rfl

theorem rot_apply (p q : Fin d) (hpq : p ≠ q) (t : ℝ) (x : Eu d) :
    rot p q hpq t x = x + inj p q ((ex t - 1) * prj p q x) := rfl

theorem prj_rot (p q : Fin d) (hpq : p ≠ q) (t : ℝ) (x : Eu d) :
    prj p q (rot p q hpq t x) = ex t * prj p q x := prj_turnLin hpq t x

theorem continuous_rot (p q : Fin d) (hpq : p ≠ q) :
    Continuous fun y : ℝ × Eu d => rot p q hpq y.1 y.2 := by
  simp only [rot_apply]
  exact continuous_snd.add ((continuous_inj p q).comp
    (((continuous_ex.comp continuous_fst).sub continuous_const).mul
      ((continuous_prj p q).comp continuous_snd)))

/-- A random linear isometry whose law is invariant under composition with every linear isometry. -/
theorem exists_random_isometry (d : ℕ) : ∃ (G : Type) (_ : MeasurableSpace G) (γ : Measure G)
    (A : G → Eu d ≃ₗᵢ[ℝ] Eu d), IsProbabilityMeasure γ ∧ (∀ x, Measurable fun g => A g x) ∧
      ∀ R : Eu d ≃ₗᵢ[ℝ] Eu d, ∃ m : G → G, MeasurePreserving m γ γ ∧
        ∀ g x, A (m g) x = R (A g x) := by
  let G := unitary (Eu d →L[ℝ] Eu d)
  have : ContinuousStar (Eu d →L[ℝ] Eu d) :=
    ⟨(ContinuousLinearMap.adjoint (𝕜 := ℝ) (E := Eu d) (F := Eu d)).continuous⟩
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  have hproper : ProperSpace (Eu d →L[ℝ] Eu d) := FiniteDimensional.proper ℝ _
  have hnorm (g : G) (x : Eu d) : ‖(g : Eu d →L[ℝ] Eu d) x‖ = ‖x‖ := Unitary.norm_map g x
  have hcompact : IsCompact (unitary (Eu d →L[ℝ] Eu d) : Set (Eu d →L[ℝ] Eu d)) := by
    refine Metric.isCompact_of_isClosed_isBounded isClosed_unitary ?_
    refine isBounded_iff_forall_norm_le.mpr ⟨1, fun g hg => ?_⟩
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => by
      rw [one_mul]
      exact (hnorm ⟨g, hg⟩ x).le
  have : CompactSpace G := isCompact_iff_compactSpace.mp hcompact
  let γ : Measure G := Measure.haarMeasure ⊤
  refine ⟨G, inferInstance, γ, fun g => Unitary.linearIsometryEquiv g, ⟨?_⟩, fun x => ?_,
    fun R => ⟨fun g => Unitary.linearIsometryEquiv.symm R * g, ?_, fun g x => ?_⟩⟩
  · have h := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts G))
    rwa [TopologicalSpace.PositiveCompacts.coe_top] at h
  · have h : Continuous fun g : G => (g : Eu d →L[ℝ] Eu d) x :=
      (ContinuousLinearMap.apply ℝ (Eu d) x).continuous.comp continuous_subtype_val
    exact h.measurable
  · exact measurePreserving_mul_left γ _
  · change Unitary.linearIsometryEquiv (Unitary.linearIsometryEquiv.symm R * g) x = _
    rw [map_mul, MulEquiv.apply_symm_apply]
    rfl

end BukhRate
