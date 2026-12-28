import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Conjectures.HollebenSkeletonQuestions.Sphere

/-!
# The join of the boundaries of two tetrahedra is a sphere

The geometric realization is homeomorphic to the unit sphere in a space of dimension six.
-/

namespace HollebenSkeletonQuestions

open Finset

/-- The geometric realization of a finite complex in barycentric coordinates. -/
def realization {V : Type*} [Fintype V] (Δ : PreAbstractSimplicialComplex V) : Set (V → ℝ) :=
  {x | (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 ∧ ∃ s ∈ Δ, ∀ v, x v ≠ 0 → v ∈ s}

/-- The minimum of four numbers. -/
noncomputable def low (f : Fin 4 → ℝ) : ℝ := min (min (f 0) (f 1)) (min (f 2) (f 3))

theorem low_le (f : Fin 4 → ℝ) (i : Fin 4) : low f ≤ f i := by
  fin_cases i <;> simp [low]

theorem exists_low (f : Fin 4 → ℝ) : ∃ i, f i = low f := by
  unfold low
  rcases min_choice (min (f 0) (f 1)) (min (f 2) (f 3)) with h | h <;> rw [h]
  · rcases min_choice (f 0) (f 1) with h | h <;> rw [h] <;> exact ⟨_, rfl⟩
  · rcases min_choice (f 2) (f 3) with h | h <;> rw [h] <;> exact ⟨_, rfl⟩

theorem low_eq_zero_iff {f : Fin 4 → ℝ} (hf : ∀ i, 0 ≤ f i) : low f = 0 ↔ ∃ i, f i = 0 := by
  constructor
  · intro h; obtain ⟨i, hi⟩ := exists_low f; exact ⟨i, hi.trans h⟩
  · rintro ⟨i, hi⟩
    obtain ⟨j, hj⟩ := exists_low f
    exact le_antisymm (hi ▸ low_le f i) (hj ▸ hf j)

theorem low_sub (f : Fin 4 → ℝ) (c : ℝ) : low (fun i => f i - c) = low f - c := by
  simp only [low, min_sub_sub_right]

theorem low_mul (f : Fin 4 → ℝ) {c : ℝ} (hc : 0 ≤ c) : low (fun i => c * f i) = c * low f := by
  simp only [low, mul_min_of_nonneg _ _ hc]

theorem continuous_low : Continuous low := by
  unfold low; fun_prop

theorem mem_realization_twoTetrahedra {x : Vtx → ℝ} : x ∈ realization twoTetrahedra ↔
    (∀ v, 0 ≤ x v) ∧ ∑ v, x v = 1 ∧ low (fun i => x (.inl i)) = 0 ∧
      low (fun i => x (.inr i)) = 0 := by
  refine and_congr_right fun h0 => and_congr_right fun h1 => ?_
  rw [low_eq_zero_iff fun i => h0 _, low_eq_zero_iff fun i => h0 _]
  constructor
  · rintro ⟨s, hs, hx⟩
    obtain ⟨-, h2, h3⟩ := mem_twoTetrahedra.mp hs
    constructor
    · by_contra h
      push Not at h
      exact h2 (eq_univ_iff_forall.mpr fun i => mem_toLeft.mpr (hx _ (h i)))
    · by_contra h
      push Not at h
      exact h3 (eq_univ_iff_forall.mpr fun i => mem_toRight.mpr (hx _ (h i)))
  · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    classical
    refine ⟨univ.filter fun v => x v ≠ 0, mem_twoTetrahedra.mpr ⟨?_, fun h => ?_, fun h => ?_⟩,
      fun v hv => by simpa using hv⟩
    · obtain ⟨v, -, hv⟩ := exists_ne_zero_of_sum_ne_zero (h1 ▸ one_ne_zero : ∑ v, x v ≠ 0)
      exact ⟨v, by simpa using hv⟩
    · have := mem_toLeft.mp (h ▸ mem_univ i)
      simp [hi] at this
    · have := mem_toRight.mp (h ▸ mem_univ j)
      simp [hj] at this

/-- The space of dimension six. -/
abbrev E6 : Type := EuclideanSpace ℝ (Fin 6)

/-- The four numbers with sum zero given by the first three coordinates. -/
def leftPart (y : E6) : Fin 4 → ℝ := ![y 0, y 1, y 2, -(y 0 + y 1 + y 2)]

/-- The four numbers with sum zero given by the last three coordinates. -/
def rightPart (y : E6) : Fin 4 → ℝ := ![y 3, y 4, y 5, -(y 3 + y 4 + y 5)]

/-- Shift both groups of four numbers such that their minima become zero. -/
noncomputable def shift (y : E6) : Vtx → ℝ :=
  Sum.elim (fun i => leftPart y i - low (leftPart y)) fun i => rightPart y i - low (rightPart y)

/-- Shift both groups of four numbers such that their sums become zero. -/
noncomputable def center (x : Vtx → ℝ) : E6 := WithLp.toLp 2
  ![x (.inl 0) - (∑ i, x (.inl i)) / 4, x (.inl 1) - (∑ i, x (.inl i)) / 4,
    x (.inl 2) - (∑ i, x (.inl i)) / 4, x (.inr 0) - (∑ i, x (.inr i)) / 4,
    x (.inr 1) - (∑ i, x (.inr i)) / 4, x (.inr 2) - (∑ i, x (.inr i)) / 4]

theorem leftPart_center (x : Vtx → ℝ) :
    leftPart (center x) = fun i => x (.inl i) - (∑ i, x (.inl i)) / 4 := by
  funext i
  fin_cases i <;> simp [leftPart, center, Fin.sum_univ_four]
  ring

theorem rightPart_center (x : Vtx → ℝ) :
    rightPart (center x) = fun i => x (.inr i) - (∑ i, x (.inr i)) / 4 := by
  funext i
  fin_cases i <;> simp [rightPart, center, Fin.sum_univ_four]
  ring

theorem shift_center {x : Vtx → ℝ} (hl : low (fun i => x (.inl i)) = 0)
    (hr : low (fun i => x (.inr i)) = 0) : shift (center x) = x := by
  funext v
  rcases v with i | i
  · simp only [shift, Sum.elim_inl, leftPart_center, low_sub, hl]; ring
  · simp only [shift, Sum.elim_inr, rightPart_center, low_sub, hr]; ring

theorem center_shift (y : E6) : center (shift y) = y := by
  ext i
  fin_cases i <;> simp [center, shift, leftPart, rightPart, Fin.sum_univ_four] <;> ring

theorem center_smul (c : ℝ) (x : Vtx → ℝ) : center (c • x) = c • center x := by
  ext i
  fin_cases i <;> simp [center, ← mul_sum] <;> ring

theorem shift_smul {c : ℝ} (hc : 0 ≤ c) (y : E6) : shift (c • y) = c • shift y := by
  have h1 : leftPart (c • y) = fun i => c * leftPart y i := by
    funext i; fin_cases i <;> simp [leftPart]; ring
  have h2 : rightPart (c • y) = fun i => c * rightPart y i := by
    funext i; fin_cases i <;> simp [rightPart]; ring
  funext v
  rcases v with i | i
  · simp only [shift, Sum.elim_inl, h1, low_mul _ hc, Pi.smul_apply, smul_eq_mul]; ring
  · simp only [shift, Sum.elim_inr, h2, low_mul _ hc, Pi.smul_apply, smul_eq_mul]; ring

theorem shift_nonneg (y : E6) (v : Vtx) : 0 ≤ shift y v := by
  rcases v with i | i
  · exact sub_nonneg.mpr (low_le _ i)
  · exact sub_nonneg.mpr (low_le _ i)

theorem low_shift (y : E6) :
    low (fun i => shift y (.inl i)) = 0 ∧ low (fun i => shift y (.inr i)) = 0 :=
  ⟨(low_sub _ _).trans (sub_self _), (low_sub _ _).trans (sub_self _)⟩

theorem center_zero : center 0 = 0 := by simpa using center_smul 0 0

theorem sum_shift_pos {y : E6} (hy : y ≠ 0) : 0 < ∑ v, shift y v := by
  refine lt_of_le_of_ne (sum_nonneg fun v _ => shift_nonneg y v) fun h => hy ?_
  have h1 : shift y = 0 := funext fun v =>
    (sum_eq_zero_iff_of_nonneg fun v _ => shift_nonneg y v).mp h.symm v (mem_univ v)
  rw [← center_shift y, h1, center_zero]

theorem center_ne_zero {x : Vtx → ℝ} (hx : x ∈ realization twoTetrahedra) : center x ≠ 0 := by
  obtain ⟨-, h1, hl, hr⟩ := mem_realization_twoTetrahedra.mp hx
  intro h
  have h3 : shift (center x) = 0 := by
    rw [h, ← center_zero, shift_center] <;> simp [low]
  rw [shift_center hl hr] at h3
  simp [h3] at h1

theorem continuous_center : Continuous center := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

theorem continuous_shift : Continuous shift := by
  have h1 : Continuous leftPart := continuous_pi fun i => by
    fin_cases i <;> simp [leftPart] <;> fun_prop
  have h2 : Continuous rightPart := continuous_pi fun i => by
    fin_cases i <;> simp [rightPart] <;> fun_prop
  refine continuous_pi fun v => ?_
  rcases v with i | i
  · exact ((continuous_apply i).comp h1).sub (continuous_low.comp h1)
  · exact ((continuous_apply i).comp h2).sub (continuous_low.comp h2)

/-- The realization of the complex is homeomorphic to the unit sphere of dimension five. -/
noncomputable def realizationHomeomorph :
    realization twoTetrahedra ≃ₜ Metric.sphere (0 : E6) 1 where
  toFun x := ⟨‖center x.1‖⁻¹ • center x.1, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr (center_ne_zero x.2))]⟩
  invFun y := ⟨(∑ v, shift y.1 v)⁻¹ • shift y.1, by
    have hpos := sum_shift_pos (ne_zero_of_mem_unit_sphere y)
    have hinv := (inv_pos.mpr hpos).le
    refine mem_realization_twoTetrahedra.mpr ⟨fun v => ?_, ?_, ?_, ?_⟩
    · exact mul_nonneg hinv (shift_nonneg _ v)
    · simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum]
      exact inv_mul_cancel₀ hpos.ne'
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [low_mul _ hinv, (low_shift _).1, mul_zero]
    · simp only [Pi.smul_apply, smul_eq_mul]
      rw [low_mul _ hinv, (low_shift _).2, mul_zero]⟩
  left_inv := by
    rintro ⟨x, hx⟩
    apply Subtype.ext
    obtain ⟨-, h1, hl, hr⟩ := mem_realization_twoTetrahedra.mp hx
    have hpos : 0 < ‖center x‖ := norm_pos_iff.mpr (center_ne_zero hx)
    simp only [shift_smul (inv_pos.mpr hpos).le, shift_center hl hr, Pi.smul_apply, smul_eq_mul,
      ← mul_sum, h1, mul_one, inv_inv]
    rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  right_inv := by
    rintro ⟨y, hy⟩
    apply Subtype.ext
    have hy1 : ‖y‖ = 1 := mem_sphere_zero_iff_norm.mp hy
    have hy0 : y ≠ 0 := fun h => by simp [h] at hy1
    have hpos := sum_shift_pos hy0
    simp only [center_smul, center_shift, norm_smul, norm_inv, hy1, mul_one, inv_inv,
      Real.norm_eq_abs, abs_of_pos hpos]
    rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
  continuous_toFun := by
    have h : Continuous fun x : realization twoTetrahedra => center x.1 :=
      continuous_center.comp continuous_subtype_val
    exact ((h.norm.inv₀ fun x => norm_ne_zero_iff.mpr (center_ne_zero x.2)).smul h).subtype_mk _
  continuous_invFun := by
    have h : Continuous fun y : Metric.sphere (0 : E6) 1 => shift y.1 :=
      continuous_shift.comp continuous_subtype_val
    have h2 : Continuous fun y : Metric.sphere (0 : E6) 1 => ∑ v, shift y.1 v :=
      continuous_finsetSum _ fun v _ => (continuous_apply v).comp h
    exact ((h2.inv₀ fun y => (sum_shift_pos (ne_zero_of_mem_unit_sphere y)).ne').smul
      h).subtype_mk _

end HollebenSkeletonQuestions
