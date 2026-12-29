import Conjectures.MauldinMatrixSubrings.Products
import Conjectures.MauldinMatrixSubrings.EdgarMiller
import Mathlib.Analysis.Matrix.MeasurableSpace
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.LinearAlgebra.Complex.Module

/-!
# Dimension of sets of matrices, and adjoining the identity

The dimension of a set of real two by two matrices is taken in the Euclidean metric on the entries.
It can be computed after any injective linear map into a finite-dimensional normed space, so the
norm and the basis play no role.
-/

namespace MauldinMatrixSubrings

open Set MeasureTheory Filter Topology Metric Module
open scoped ENNReal NNReal

noncomputable section

/-- Real two by two matrices. -/
abbrev Mat := Matrix (Fin 2) (Fin 2) ℝ

/-- The Hausdorff dimension of a set of matrices, for the Euclidean metric on the four entries. -/
def matDim (A : Set Mat) : ℝ≥0∞ :=
  dimH {x : EuclideanSpace ℝ (Fin 2 × Fin 2) | Matrix.of (fun i j => x (i, j)) ∈ A}

theorem dimH_image_inj {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →ₗ[ℝ] F)
    (hL : Function.Injective L) (S : Set E) : dimH (L '' S) = dimH S := by
  obtain ⟨K, -, hK⟩ := L.exists_antilipschitzWith (LinearMap.ker_eq_bot.2 hL)
  exact le_antisymm (L.toContinuousLinearMap.lipschitzWith.dimH_image_le S) (hK.le_dimH_image S)

theorem dimH_image_linear_le {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →ₗ[ℝ] F)
    (S : Set E) : dimH (L '' S) ≤ dimH S :=
  L.toContinuousLinearMap.lipschitzWith.dimH_image_le S

/-- The entries as a linear map to the Euclidean space. -/
def matE : EuclideanSpace ℝ (Fin 2 × Fin 2) ≃ₗ[ℝ] Mat where
  toFun x := Matrix.of fun i j => x (i, j)
  invFun a := WithLp.toLp 2 fun p => a p.1 p.2
  map_add' x y := by ext i j; simp
  map_smul' r x := by ext i j; simp
  left_inv x := by ext p; simp
  right_inv a := by ext i j; simp

theorem matDim_eq {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (L : Mat →ₗ[ℝ] F)
    (hL : Function.Injective L) (A : Set Mat) : matDim A = dimH (L '' A) := by
  have h : L '' A = (L ∘ₗ matE.toLinearMap) '' (matE ⁻¹' A) := by
    rw [LinearMap.coe_comp, image_comp]
    congr 1
    exact (image_preimage_eq A matE.surjective).symm
  rw [h, dimH_image_inj _ (hL.comp matE.injective)]
  rfl

/-- Entries with the supremum metric. -/
def entries : Mat ≃ₗ[ℝ] (Fin 2 → Fin 2 → ℝ) := (Matrix.ofLinearEquiv ℝ).symm

theorem matDim_entries (A : Set Mat) : matDim A = dimH (entries '' A) :=
  matDim_eq entries.toLinearMap entries.injective A

/-- A linear map into matrices, injective on its source, preserves dimension. -/
theorem matDim_image {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (L : E →ₗ[ℝ] Mat) (hL : Function.Injective L) (S : Set E) : matDim (L '' S) = dimH S := by
  rw [matDim_entries, ← image_comp]
  exact dimH_image_inj (entries.toLinearMap ∘ₗ L) (entries.injective.comp hL) S

/-- The dimension does not change under a linear automorphism of the matrix space. -/
theorem matDim_image_mat (L : Mat ≃ₗ[ℝ] Mat) (A : Set Mat) : matDim (L '' A) = matDim A := by
  rw [matDim_entries, ← image_comp]
  exact (matDim_eq (entries.toLinearMap ∘ₗ L.toLinearMap) (entries.injective.comp L.injective) A).symm

theorem matDim_univ : matDim univ = 4 := by
  have : {x : EuclideanSpace ℝ (Fin 2 × Fin 2) | Matrix.of (fun i j => x (i, j)) ∈ (univ : Set Mat)}
      = univ := by ext x; simp
  rw [matDim, this, Real.dimH_univ_eq_finrank]
  simp

theorem matDim_iUnion {ι : Type*} [Countable ι] (A : ι → Set Mat) :
    matDim (⋃ i, A i) = ⨆ i, matDim (A i) := by
  simp only [matDim_entries, image_iUnion]
  exact dimH_iUnion _

theorem matDim_translate (v : Mat) (A : Set Mat) : matDim ((fun a => a + v) '' A) = matDim A := by
  rw [matDim_entries, matDim_entries, ← image_comp]
  have : entries '' A = (fun a : Mat => entries a) '' A := rfl
  have h : (⇑entries ∘ fun a => a + v) = (IsometryEquiv.addRight (entries v)) ∘ entries := by
    funext a; simp
  rw [h, image_comp, IsometryEquiv.dimH_image]

/-! ### Adjoining the integer multiples of the identity -/

/-- The ring `A + ℤ·1`. -/
def adj {R : Type*} [Ring R] (A : NonUnitalSubring R) : NonUnitalSubring R where
  carrier := {x | ∃ n : ℤ, x - n ∈ A}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := by
    rintro x y ⟨n, hn⟩ ⟨k, hk⟩
    refine ⟨n + k, ?_⟩
    have := add_mem hn hk
    push_cast
    rwa [show x + y - ((n : R) + k) = x - n + (y - k) by abel]
  neg_mem' := by
    rintro x ⟨n, hn⟩
    refine ⟨-n, ?_⟩
    have := neg_mem hn
    push_cast
    rwa [show -x - -(n : R) = -(x - n) by abel]
  mul_mem' := by
    rintro x y ⟨n, hn⟩ ⟨k, hk⟩
    refine ⟨n * k, ?_⟩
    have := add_mem (add_mem (mul_mem hn hk) (zsmul_mem hn k)) (zsmul_mem hk n)
    convert this using 1
    simp only [zsmul_eq_mul, sub_mul, mul_sub]
    rw [Int.cast_comm k x, Int.cast_comm k (n : R)]
    push_cast; abel

theorem coe_adj {R : Type*} [Ring R] (A : NonUnitalSubring R) :
    (adj A : Set R) = ⋃ n : ℤ, (fun a => a + (n : R)) '' A := by
  ext x
  simp only [mem_iUnion, mem_image]
  constructor
  · rintro ⟨n, hn⟩; exact ⟨n, x - n, hn, by simp⟩
  · rintro ⟨n, a, ha, rfl⟩; exact ⟨n, by simpa using ha⟩

theorem one_mem_adj {R : Type*} [Ring R] (A : NonUnitalSubring R) : (1 : R) ∈ adj A :=
  ⟨1, by simp [zero_mem]⟩

theorem analyticSet_adj {R : Type*} [Ring R] [TopologicalSpace R] [ContinuousAdd R]
    {A : NonUnitalSubring R} (hA : AnalyticSet (A : Set R)) : AnalyticSet (adj A : Set R) := by
  rw [coe_adj]
  exact AnalyticSet.iUnion fun n => hA.image_of_continuous (by fun_prop)

theorem matDim_adj (A : NonUnitalSubring Mat) : matDim (adj A : Set Mat) = matDim (A : Set Mat) := by
  rw [coe_adj, matDim_iUnion, iSup_congr fun n : ℤ => matDim_translate (n : Mat) (A : Set Mat),
    ciSup_const]

theorem dimH_adj {m : ℕ} (A : NonUnitalSubring (Fin m → ℝ)) :
    dimH (adj A : Set (Fin m → ℝ)) = dimH (A : Set (Fin m → ℝ)) := by
  rw [coe_adj, dimH_iUnion]
  have h : ∀ n : ℤ, dimH ((fun a => a + (n : Fin m → ℝ)) '' (A : Set (Fin m → ℝ))) =
      dimH (A : Set (Fin m → ℝ)) := fun n =>
    (IsometryEquiv.addRight (n : Fin m → ℝ)).dimH_image _
  rw [iSup_congr h, ciSup_const]

end

end MauldinMatrixSubrings
