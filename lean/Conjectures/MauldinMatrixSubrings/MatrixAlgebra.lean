import Conjectures.MauldinMatrixSubrings.MatrixDim
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-!
# Three kinds of matrix rings

A ring of real two by two matrices containing the identity has a common real eigenvector, or spans
the full matrix algebra, or lies in a copy of the complex numbers.
-/

namespace MauldinMatrixSubrings

open Set Module

/-- `p, q, r, s` is a linear relation between the entries of all elements of `A`. -/
def Ann (A : Set Mat) (p q r s : ℝ) : Prop :=
  ∀ a ∈ A, p * a 0 0 + q * a 0 1 + r * a 1 0 + s * a 1 1 = 0

/-- `(x, y)` is an eigenvector of all elements of `A`. -/
def CommonEigen (A : Set Mat) (x y : ℝ) : Prop :=
  ∀ a ∈ A, y * (a 0 0 * x + a 0 1 * y) = x * (a 1 0 * x + a 1 1 * y)

theorem exists_ann {A : Set Mat} (h : Submodule.span ℝ A ≠ ⊤) :
    ∃ p q r s, ¬(p = 0 ∧ q = 0 ∧ r = 0 ∧ s = 0) ∧ Ann A p q r s := by
  obtain ⟨f, hf, hle⟩ := Submodule.exists_le_ker_of_lt_top _ h.lt_top
  have key : ∀ a : Mat, f a = f !![1, 0; 0, 0] * a 0 0 + f !![0, 1; 0, 0] * a 0 1 +
      f !![0, 0; 1, 0] * a 1 0 + f !![0, 0; 0, 1] * a 1 1 := by
    intro a
    have e : a = a 0 0 • !![1, 0; 0, 0] + a 0 1 • !![0, 1; 0, 0] + a 1 0 • !![0, 0; 1, 0] +
        a 1 1 • !![0, 0; 0, 1] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp
    conv_lhs => rw [e]
    simp only [map_add, map_smul, smul_eq_mul]; ring
  refine ⟨f !![1, 0; 0, 0], f !![0, 1; 0, 0], f !![0, 0; 1, 0], f !![0, 0; 0, 1],
    fun h0 => hf ?_, fun a ha => ?_⟩
  · refine LinearMap.ext fun a => ?_
    rw [key, h0.1, h0.2.1, h0.2.2.1, h0.2.2.2]; simp
  · rw [← key]; exact hle (Submodule.subset_span ha)

/-- A singular relation gives a common eigenvector. -/
theorem commonEigen_of_ann {A : Set Mat} (h1 : (1 : Mat) ∈ A) {p q r s : ℝ} (h : Ann A p q r s)
    (h0 : ¬(p = 0 ∧ q = 0 ∧ r = 0 ∧ s = 0)) (hdet : p * s - q * r = 0) :
    ∃ x y, (x ≠ 0 ∨ y ≠ 0) ∧ CommonEigen A x y := by
  have hs : s = -p := by have := h 1 h1; simp at this; linarith
  subst hs
  by_cases hq : q = 0
  · have hp : p = 0 := by subst hq; nlinarith
    subst hq hp
    have hr : r ≠ 0 := fun hr => h0 ⟨rfl, rfl, hr, by simp⟩
    refine ⟨1, 0, Or.inl one_ne_zero, fun a ha => ?_⟩
    have := h a ha
    simp only [zero_mul, zero_add, neg_zero, add_zero, mul_eq_zero, hr, false_or] at this
    simp [this]
  · refine ⟨p, q, Or.inr hq, fun a ha => ?_⟩
    have := h a ha
    linear_combination q * this + a 1 0 * hdet

theorem trichotomy (A : NonUnitalSubring Mat) (h1 : (1 : Mat) ∈ A) :
    (∃ x y, (x ≠ 0 ∨ y ≠ 0) ∧ CommonEigen (A : Set Mat) x y) ∨
      Submodule.span ℝ (A : Set Mat) = ⊤ ∨
      ∃ J : Mat, J * J = -1 ∧ ∀ a ∈ A, ∃ x y : ℝ, a = x • (1 : Mat) + y • J := by
  by_cases hE : ∃ x y, (x ≠ 0 ∨ y ≠ 0) ∧ CommonEigen (A : Set Mat) x y
  · exact Or.inl hE
  by_cases hV : Submodule.span ℝ (A : Set Mat) = ⊤
  · exact Or.inr (Or.inl hV)
  refine Or.inr (Or.inr ?_)
  obtain ⟨p, q, r, s, h0, hann⟩ := exists_ann hV
  have hsing : ∀ {p q r s : ℝ}, Ann (A : Set Mat) p q r s → p * s - q * r = 0 →
      p = 0 ∧ q = 0 ∧ r = 0 ∧ s = 0 := fun h hd => by
    by_contra h0; exact hE (commonEigen_of_ann h1 h h0 hd)
  have hdet : p * s - q * r ≠ 0 := fun hd => h0 (hsing hann hd)
  -- a singular matrix which is a combination of elements of the ring vanishes
  have hzero : ∀ c : Mat, (∀ b ∈ A, p * (c * b) 0 0 + q * (c * b) 0 1 + r * (c * b) 1 0 +
      s * (c * b) 1 1 = 0) → c 0 0 * c 1 1 - c 0 1 * c 1 0 = 0 → c = 0 := by
    intro c hc hcd
    have h2 : Ann (A : Set Mat) (p * c 0 0 + r * c 1 0) (q * c 0 0 + s * c 1 0)
        (p * c 0 1 + r * c 1 1) (q * c 0 1 + s * c 1 1) := by
      intro b hb
      have := hc b hb
      simp only [Matrix.mul_apply, Fin.sum_univ_two] at this
      linear_combination this
    obtain ⟨e1, e2, e3, e4⟩ := hsing h2 (by linear_combination (p * s - q * r) * hcd)
    have c1 : (p * s - q * r) * c 0 0 = 0 := by linear_combination s * e1 - r * e2
    have c2 : (p * s - q * r) * c 1 0 = 0 := by linear_combination p * e2 - q * e1
    have c3 : (p * s - q * r) * c 0 1 = 0 := by linear_combination s * e3 - r * e4
    have c4 : (p * s - q * r) * c 1 1 = 0 := by linear_combination p * e4 - q * e3
    simp only [mul_eq_zero, hdet, false_or] at c1 c2 c3 c4
    ext i j; fin_cases i <;> fin_cases j <;> simp [c1, c2, c3, c4]
  have hlin : ∀ v ∈ A, ∀ w ∈ A, ∀ x y : ℝ, ∀ b ∈ A, p * ((w - x • 1 - y • v) * b) 0 0 +
      q * ((w - x • 1 - y • v) * b) 0 1 + r * ((w - x • 1 - y • v) * b) 1 0 +
      s * ((w - x • 1 - y • v) * b) 1 1 = 0 := by
    intro v hv w hw x y b hb
    have e1 := hann _ (mul_mem hw hb)
    have e2 := hann _ hb
    have e3 := hann _ (mul_mem hv hb)
    simp only [sub_mul, smul_mul_assoc, one_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    linear_combination e1 - x * e2 - y * e3
  -- a nonscalar element
  obtain ⟨v, hv, hvs⟩ : ∃ v ∈ A, v 1 0 ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hE ⟨1, 0, Or.inl one_ne_zero, fun a ha => by simp [hcon a ha]⟩
  -- it has no real eigenvalue
  have hdisc : 0 < 4 * (v 0 0 * v 1 1 - v 0 1 * v 1 0) - (v 0 0 + v 1 1) ^ 2 := by
    by_contra hcon
    push Not at hcon
    set R := Real.sqrt ((v 0 0 + v 1 1) ^ 2 - 4 * (v 0 0 * v 1 1 - v 0 1 * v 1 0)) with hR
    have hR2 : R ^ 2 = (v 0 0 + v 1 1) ^ 2 - 4 * (v 0 0 * v 1 1 - v 0 1 * v 1 0) :=
      Real.sq_sqrt (by linarith)
    have := hzero (v - ((v 0 0 + v 1 1 + R) / 2) • 1 - (0 : ℝ) • v) (hlin v hv v hv _ _) (by
      simp; linear_combination hR2 / 4)
    have h10 := congrFun (congrFun this 1) 0
    simp at h10
    exact hvs h10
  set β := Real.sqrt (4 * (v 0 0 * v 1 1 - v 0 1 * v 1 0) - (v 0 0 + v 1 1) ^ 2) / 2 with hβ
  have hβ0 : 0 < β := by positivity
  have hβ2 : 4 * β ^ 2 = 4 * (v 0 0 * v 1 1 - v 0 1 * v 1 0) - (v 0 0 + v 1 1) ^ 2 := by
    rw [hβ, div_pow, Real.sq_sqrt hdisc.le]; ring
  set α := (v 0 0 + v 1 1) / 2 with hα
  refine ⟨β⁻¹ • (v - α • 1), ?_, fun w hw => ?_⟩
  · have e1 : (v - α • (1 : Mat)) * (v - α • 1) = -(β ^ 2 • (1 : Mat)) := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, hα]
      · linear_combination hβ2 / 4
      · ring
      · ring
      · linear_combination hβ2 / 4
    rw [smul_mul_smul_comm, e1, smul_neg, smul_smul]
    congr 1
    rw [show β⁻¹ * β⁻¹ * β ^ 2 = 1 by field_simp, one_smul]
  · set y := w 1 0 / v 1 0 with hy
    have hy' : y * v 1 0 = w 1 0 := div_mul_cancel₀ _ hvs
    have := hzero (w - (w 0 0 - y * v 0 0) • 1 - y • v) (hlin v hv w hw _ _) (by
      simp; right; linarith)
    refine ⟨w 0 0 - y * v 0 0 + y * α, y * β, ?_⟩
    have e : w = (w 0 0 - y * v 0 0) • (1 : Mat) + y • v := by
      rw [sub_sub, sub_eq_zero] at this; exact this
    conv_lhs => rw [e]
    rw [smul_smul, mul_assoc, mul_inv_cancel₀ hβ0.ne', mul_one, smul_sub, smul_smul, add_smul]
    abel

end MauldinMatrixSubrings
