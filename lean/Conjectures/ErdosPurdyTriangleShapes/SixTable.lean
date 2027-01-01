import Conjectures.ErdosPurdyTriangleShapes.SixSizes

/-!
# The table of sizes in dimension six

For `n = 12 k + σ j` and sizes `4 k + σ a i` with `a 0 + a 1 + a 2 = j` the score is expanded in
powers of `4 k`.  The table lists the vectors with the best linear coefficient, the constant terms
of their scores and the winner among them.
-/

namespace ErdosPurdyTriangleShapes

open Finset

/-- The cost of a deviation. -/
def devCost (a : ℤ) : ℤ := a ^ 2 + 4 * eZ a

/-- The least total cost for deviations with sum `j`. -/
def leastCost (j : ℕ) : ℤ := [0, 5, 8, 13, 16, 21, 24].getD j 0

/-- The sorted deviations of least cost with sum `j`. -/
def minimizers (j : ℕ) : List (ℤ × ℤ × ℤ) :=
  [[(0, 0, 0)], [(0, 0, 1)], [(0, 0, 2)], [(0, 0, 3), (0, 1, 2)], [(0, 0, 4), (0, 2, 2)],
    [(0, 1, 4), (0, 2, 3), (1, 2, 2)], [(0, 2, 4), (2, 2, 2)]].getD j []

/-- The constant terms of the scores of the minimizers, in the same order. -/
def constantTerms (j : ℕ) (σ : ℤ) : List ℤ :=
  [[0], [0], [0], [0, 4 - 3 * σ], [0, 8 - 4 * σ], [8 - 4 * σ, 12 - 5 * σ, 16 - 6 * σ],
    [16 - 4 * σ, 24 - 4 * σ]].getD j []

/-- The constant term of the score for deviations `σ a, σ b, σ c`. -/
def constantTerm (σ : ℤ) (v : ℤ × ℤ × ℤ) : ℤ :=
  let (a, b, c) := v
  2 * (a * b + a * c + b * c) + σ * (a * b * c - (a + b + c) * (eZ a + eZ b + eZ c) +
    (eZ a * a + eZ b * b + eZ c * c))

/-- The internal triangles for the sizes `4 k + σ a, 4 k + σ b, 4 k + σ c`. -/
def internalTerm (k σ : ℤ) (v : ℤ × ℤ × ℤ) : ℤ :=
  iE (4 * k + σ * v.1) + iE (4 * k + σ * v.2.1) + iE (4 * k + σ * v.2.2)

lemma devCost_bound {a : ℤ} (h : devCost a ≤ 24) : -4 ≤ a ∧ a ≤ 4 := by
  have : 0 ≤ eZ a := by unfold eZ; split_ifs <;> norm_num
  unfold devCost at h
  constructor <;> nlinarith

lemma devCost_nonneg (a : ℤ) : 0 ≤ devCost a := by
  have : 0 ≤ eZ a := by unfold eZ; split_ifs <;> norm_num
  unfold devCost
  positivity

/-- The table of minimizers. -/
theorem minimizers_table : ∀ j ∈ range 7, ∀ a b c : ℤ, a ≤ b → b ≤ c → a + b + c = j →
    leastCost j ≤ devCost a + devCost b + devCost c ∧
      (devCost a + devCost b + devCost c = leastCost j ↔ (a, b, c) ∈ minimizers j) := by
  have fin : ∀ j ∈ range 7, ∀ a ∈ Icc (-4 : ℤ) 4, ∀ b ∈ Icc (-4 : ℤ) 4, a ≤ b → b ≤ j - a - b →
      leastCost j ≤ devCost a + devCost b + devCost (j - a - b) ∧
        (devCost a + devCost b + devCost (j - a - b) = leastCost j ↔
          (a, b, (j - a - b : ℤ)) ∈ minimizers j) := by decide +kernel
  have small : ∀ j ∈ range 7, leastCost j ≤ 24 ∧
      ∀ v ∈ minimizers j, v.1 ∈ Icc (-4 : ℤ) 4 ∧ v.2.1 ∈ Icc (-4 : ℤ) 4 := by decide +kernel
  intro j hj a b c hab hbc hs
  obtain rfl : c = j - a - b := by omega
  obtain ⟨s1, s2⟩ := small j hj
  by_cases h : a ∈ Icc (-4 : ℤ) 4 ∧ b ∈ Icc (-4 : ℤ) 4
  · exact fin j hj a h.1 b h.2 hab hbc
  · have h1 : 24 < devCost a + devCost b + devCost (j - a - b) := by
      by_contra hno
      have n1 := devCost_nonneg a
      have n2 := devCost_nonneg b
      have n3 := devCost_nonneg (j - a - b)
      exact h ⟨mem_Icc.2 (devCost_bound (by omega)), mem_Icc.2 (devCost_bound (by omega))⟩
    exact ⟨by omega, fun h2 => by omega, fun h2 => absurd (s2 _ h2) h⟩

/-- The expansion of the congruence score in powers of `4 k`, with the cost of the deviations in the
linear coefficient. -/
theorem score_expansion {n : ℕ} {k σ a b c : ℤ} (hσ : σ = 1 ∨ σ = -1)
    (hn : (n : ℤ) = 12 * k + σ * (a + b + c)) {u : Fin 3 → ℕ} (h0 : (u 0 : ℤ) = 4 * k + σ * a)
    (h1 : (u 1 : ℤ) = 4 * k + σ * b) (h2 : (u 2 : ℤ) = 4 * k + σ * c) :
    (2 * rigidScore n u : ℤ) = 2 * ((4 * k) ^ 3 + (6 + σ * (a + b + c)) * (4 * k) ^ 2) +
      (8 * σ * (a + b + c) + (a + b + c) ^ 2 - (devCost a + devCost b + devCost c)) * (4 * k) +
        2 * constantTerm σ (a, b, c) := by
  have hsum : ∑ i, u i = n := by
    have : ((∑ i, u i : ℕ) : ℤ) = n := by
      rw [Fin.sum_univ_three]; push_cast; rw [h0, h1, h2, hn]; ring
    exact_mod_cast this
  have h3 := six_rigid hsum
  have h4 := score_six (u := u) (b := ![σ * a, σ * b, σ * c]) hn (fun i => by
    fin_cases i <;> simp [h0, h1, h2]) (by simp; ring) 0
  rw [h4] at h3
  have e : ∀ x : ℤ, eZ (σ * x) = eZ x := fun x => by
    unfold eZ; rcases hσ with rfl | rfl <;> split_ifs <;> omega
  have hs : σ ^ 2 = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have h5 : (rigidScore n u : ℤ) = base (4 * k) (σ * (a + b + c)) +
      cf ![σ * a, σ * b, σ * c] * (4 * k) + kf ![σ * a, σ * b, σ * c] := by linarith
  rw [h5]
  simp only [cf, kf, base, constantTerm, devCost, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, e]
  linear_combination (2 * (a * b + a * c + b * c) * (4 * k) + 4 * (a * b + a * c + b * c) +
    2 * σ * (a * b * c)) * hs

/-- The constant terms in the table, the equality of the internal terms and the winner. -/
theorem minimizers_ties : ∀ j ∈ range 7, ∀ σ ∈ ({1, -1} : Finset ℤ),
    (minimizers j).map (constantTerm σ) = constantTerms j σ ∧
    (∀ k : ℤ, ∀ v ∈ minimizers j, ∀ w ∈ minimizers j, internalTerm k σ v = internalTerm k σ w) ∧
    ∃ w ∈ minimizers j, (minimizers j).getLast? = some w ∧
      ∀ v ∈ minimizers j, v ≠ w → constantTerm σ v < constantTerm σ w := by
  have h1 : ∀ j ∈ range 7, ∀ σ ∈ ({1, -1} : Finset ℤ), ∀ s ∈ Icc (0 : ℤ) 2,
      ∀ v ∈ minimizers j, ∀ w ∈ minimizers j, internalTerm s σ v = internalTerm s σ w := by
    decide +kernel
  have h2 : ∀ j ∈ range 7, ∀ σ ∈ ({1, -1} : Finset ℤ),
      (minimizers j).map (constantTerm σ) = constantTerms j σ ∧
      ∃ w ∈ minimizers j, (minimizers j).getLast? = some w ∧
        ∀ v ∈ minimizers j, v ≠ w → constantTerm σ v < constantTerm σ w := by decide +kernel
  intro j hj σ hσ
  refine ⟨(h2 j hj σ hσ).1, fun k v hv w hw => ?_, (h2 j hj σ hσ).2⟩
  have h3 := h1 j hj σ hσ (k % 3) (mem_Icc.2 (by omega)) v hv w hw
  unfold internalTerm at h3 ⊢
  rw [iE_shift k, iE_shift k, iE_shift k, iE_shift k, iE_shift k, iE_shift k]
  omega

end ErdosPurdyTriangleShapes
