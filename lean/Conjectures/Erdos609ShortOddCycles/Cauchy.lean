import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.Tactic

/-!
# Erdős 609: the Cauchy matrix is positive semidefinite

Section 4 of `results/erdos-609-short-odd-cycles/PROOF.md` uses
`∫₀^∞ e^{-(n_x + n_y) t} dt = 1/(n_x + n_y)` to realize `1/(n_x+n_y)` as an inner product.
In coordinates this says that the matrix `1/(c_x + c_y)` (with `c > 0`) is positive
semidefinite, hence a finite sum of rank-one matrices `v vᵀ` (`cauchy_factor`).
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Erdos609ShortOddCycles

open Matrix Finset MeasureTheory Set

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem inv_eq_integral {a : ℝ} (ha : 0 < a) :
    1 / a = ∫ t in Ioi (0 : ℝ), Real.exp (-a * t) := by
  rw [integral_exp_mul_Ioi (by linarith) 0]
  simp only [mul_zero, Real.exp_zero]
  field_simp

theorem cauchy_quad_nonneg (c : V → ℝ) (hc : ∀ x, 0 < c x) (w : V → ℝ) :
    0 ≤ ∑ x, ∑ y, w x * w y * (1 / (c x + c y)) := by
  have hint : ∀ x y, IntegrableOn (fun t => w x * w y * Real.exp (-(c x + c y) * t))
      (Ioi (0 : ℝ)) := fun x y =>
    (integrableOn_exp_mul_Ioi (by linarith [hc x, hc y]) 0).const_mul _
  have h1 : ∀ x y, w x * w y * (1 / (c x + c y)) =
      ∫ t in Ioi (0 : ℝ), w x * w y * Real.exp (-(c x + c y) * t) := by
    intro x y
    rw [inv_eq_integral (by linarith [hc x, hc y]), integral_const_mul]
  simp_rw [h1]
  have h2 : ∀ x, ∑ y, ∫ t in Ioi (0 : ℝ), w x * w y * Real.exp (-(c x + c y) * t) =
      ∫ t in Ioi (0 : ℝ), ∑ y, w x * w y * Real.exp (-(c x + c y) * t) := by
    intro x
    rw [integral_finsetSum]
    intro y _
    exact hint x y
  simp_rw [h2]
  rw [← integral_finsetSum]
  · apply setIntegral_nonneg measurableSet_Ioi
    intro t _
    have : ∑ x, ∑ y, w x * w y * Real.exp (-(c x + c y) * t) =
        (∑ x, w x * Real.exp (-c x * t)) ^ 2 := by
      rw [sq, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [show -(c x + c y) * t = -c x * t + -c y * t by ring, Real.exp_add]
      ring
    rw [this]
    positivity
  · intro x _
    exact integrable_finsetSum _ fun y _ => hint x y

theorem cauchy_psd (c : V → ℝ) (hc : ∀ x, 0 < c x) :
    (Matrix.of fun x y => 1 / (c x + c y)).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · ext x y
    simp [conjTranspose_apply, add_comm]
  · intro w
    have := cauchy_quad_nonneg c hc w
    simp only [star_trivial, dotProduct, mulVec, of_apply]
    convert this using 1
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    ring

/-- `1/(c_x + c_y) = ∑_m B_m(x) B_m(y)` for some finite family `B`. -/
theorem cauchy_factor (c : V → ℝ) (hc : ∀ x, 0 < c x) :
    ∃ m : ℕ, ∃ B : Fin m → V → ℝ, ∀ x y, 1 / (c x + c y) = ∑ j, B j x * B j y := by
  obtain ⟨m, v, hv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp (cauchy_psd c hc)
  refine ⟨m, v, fun x y => ?_⟩
  have := congrFun (congrFun hv x) y
  simp only [of_apply] at this
  rw [this, Matrix.sum_apply]
  simp [vecMulVec_apply]

/-- Padding a factorization to a larger index set. -/
theorem pad_sum {m M : ℕ} (h : m ≤ M) (g : ℕ → ℝ) (hg : ∀ j, m ≤ j → g j = 0) :
    ∑ j : Fin M, g j = ∑ j : Fin m, g j := by
  rw [Fin.sum_univ_eq_sum_range, Fin.sum_univ_eq_sum_range]
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Finset.sum_range_add]
  simp [hg]

/-- Simultaneous factorizations for finitely many Cauchy matrices, on a common index set. -/
theorem cauchy_factor_all {ι : Type*} [Fintype ι] (c : ι → V → ℝ) (hc : ∀ i x, 0 < c i x) :
    ∃ M : ℕ, ∃ B : ι → Fin M → V → ℝ,
      ∀ i x y, 1 / (c i x + c i y) = ∑ j, B i j x * B i j y := by
  choose m B hB using fun i => cauchy_factor (c i) (hc i)
  refine ⟨univ.sup m, fun i j x => if h : (j : ℕ) < m i then B i ⟨j, h⟩ x else 0,
    fun i x y => ?_⟩
  rw [hB i x y]
  have hle : m i ≤ univ.sup m := Finset.le_sup (mem_univ i)
  have := pad_sum hle (fun j => if h : j < m i then B i ⟨j, h⟩ x * B i ⟨j, h⟩ y else 0)
    (fun j hj => by simp [Nat.not_lt.mpr hj])
  calc ∑ j : Fin (m i), B i j x * B i j y
      = ∑ j : Fin (m i), (fun j => if h : j < m i then B i ⟨j, h⟩ x * B i ⟨j, h⟩ y else 0)
          (j : ℕ) := Finset.sum_congr rfl fun j _ => by simp [j.2]
    _ = _ := this.symm
    _ = _ := Finset.sum_congr rfl fun j _ => by by_cases h : (j : ℕ) < m i <;> simp [h]

end Erdos609ShortOddCycles
