import Conjectures.ChromaticTuranSecondLayer.BlockCoef
import Mathlib.Data.Fin.VecNotation

/-!
# Improving exchanges between two path blocks

Moving an additional vertex from one block to another changes the coefficients of the resolvent of
the two blocks. For the exchanges below the first change is positive when `0 ≤ g ≤ 1 / 2`.
-/

set_option linter.unusedSectionVars false

namespace ChromaticTuranSecondLayer

open Finset

/-- Replacing the excesses `e₁, e₂` of two blocks by `e₁', e₂'` keeps the coefficients below order
`m` and increases the coefficient of order `m` by at least `1 / 16`. -/
structure Better (c₁ c₂ : ℕ) (e₁ e₂ e₁' e₂' : Fin 4 → ℤ) (m : ℕ) : Prop where
  low : ∀ j < m, ∀ g : ℝ, bcoef c₁ e₁' g j + bcoef c₂ e₂' g j = bcoef c₁ e₁ g j + bcoef c₂ e₂ g j
  high : ∀ g : ℝ, 0 ≤ g → g ≤ 1 / 2 →
    bcoef c₁ e₁ g m + bcoef c₂ e₂ g m + 1 / 16 ≤ bcoef c₁ e₁' g m + bcoef c₂ e₂' g m

/-- The finite check behind an improving exchange. -/
def Check (c₁ c₂ : ℕ) (e₁ e₂ e₁' e₂' : Fin 4 → ℤ) (j : ℕ) (a : Fin 6 → ℤ) : Prop :=
  ∀ x : Fin 6, bcoef c₁ e₁' ((x.val : ℕ) : ℤ) j + bcoef c₂ e₂' ((x.val : ℕ) : ℤ) j
    = bcoef c₁ e₁ ((x.val : ℕ) : ℤ) j + bcoef c₂ e₂ ((x.val : ℕ) : ℤ) j + tval a ((x.val : ℕ) : ℤ)

instance (c₁ c₂ : ℕ) (e₁ e₂ e₁' e₂' : Fin 4 → ℤ) (j : ℕ) (a : Fin 6 → ℤ) :
    Decidable (Check c₁ c₂ e₁ e₂ e₁' e₂' j a) := by unfold Check; infer_instance

lemma better_of_check {c₁ c₂ : ℕ} {e₁ e₂ e₁' e₂' : Fin 4 → ℤ} {m : ℕ} (hm : m ≤ 3) {a : Fin 6 → ℤ}
    (h0 : ∀ j < m, Check c₁ c₂ e₁ e₂ e₁' e₂' j 0) (h1 : Check c₁ c₂ e₁ e₂ e₁' e₂' m a)
    (ha : ∀ g : ℝ, 0 ≤ g → g ≤ 1 / 2 → 1 / 16 ≤ tval a g) : Better c₁ c₂ e₁ e₂ e₁' e₂' m where
  low j hj g := by
    rw [bcoef_identity (by omega) (h0 j hj) g]; simp [tval]
  high g hg0 hg1 := by
    rw [bcoef_identity hm h1 g]; have := ha g hg0 hg1; linarith

section Positive

variable {g : ℝ}

lemma pow_bounds (h1 : g ≤ 1 / 2) :
    1 / 4 ≤ (1 - g) ^ 2 ∧ 1 / 8 ≤ (1 - g) ^ 3 ∧ 1 / 16 ≤ (1 - g) ^ 4 := by
  have h2 : (1 : ℝ) / 2 ≤ 1 - g := by linarith
  have h3 := fun n => pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) h2 n
  exact ⟨by linarith [h3 2], by linarith [h3 3], by linarith [h3 4]⟩

lemma prod_bound {x y : ℝ} (hx : 1 / 4 ≤ x) (hy : 1 / 4 ≤ y) : 1 / 16 ≤ x * y := by
  have := mul_le_mul hx hy (by norm_num) (by linarith)
  linarith

lemma pos_a (_ : 0 ≤ g) (h1 : g ≤ 1 / 2) : 1 / 16 ≤ tval ![2, -8, 12, -8, 2, 0] g := by
  have e : tval ![2, -8, 12, -8, 2, 0] g = 2 * (1 - g) ^ 4 := by
    simp [tval, Fin.sum_univ_succ]; ring
  obtain ⟨b2, b3, b4⟩ := pow_bounds h1
  have hs := sq_nonneg g
  rw [e]; linarith

lemma pos_b (_ : 0 ≤ g) (h1 : g ≤ 1 / 2) : 1 / 16 ≤ tval ![4, -14, 20, -14, 4, 0] g := by
  have e : tval ![4, -14, 20, -14, 4, 0] g = (1 - g) ^ 2 * (4 - 6 * g + 4 * g ^ 2) := by
    simp [tval, Fin.sum_univ_succ]; ring
  obtain ⟨b2, b3, b4⟩ := pow_bounds h1
  have hs := sq_nonneg g
  rw [e]; exact prod_bound b2 (by nlinarith)

lemma pos_c (_ : 0 ≤ g) (h1 : g ≤ 1 / 2) : 1 / 16 ≤ tval ![2, -6, 8, -6, 2, 0] g := by
  have e : tval ![2, -6, 8, -6, 2, 0] g = (1 - g) ^ 2 * (2 - 2 * g + 2 * g ^ 2) := by
    simp [tval, Fin.sum_univ_succ]; ring
  obtain ⟨b2, b3, b4⟩ := pow_bounds h1
  have hs := sq_nonneg g
  rw [e]; exact prod_bound b2 (by nlinarith)

lemma pos_d (_ : 0 ≤ g) (h1 : g ≤ 1 / 2) : 1 / 16 ≤ tval ![12, -36, 48, -36, 12, 0] g := by
  have e : tval ![12, -36, 48, -36, 12, 0] g = (1 - g) ^ 2 * (12 * (1 - g + g ^ 2)) := by
    simp [tval, Fin.sum_univ_succ]; ring
  obtain ⟨b2, b3, b4⟩ := pow_bounds h1
  have hs := sq_nonneg g
  rw [e]; exact prod_bound b2 (by nlinarith)

lemma pos_e (_ : 0 ≤ g) (h1 : g ≤ 1 / 2) : 1 / 16 ≤ tval ![10, -36, 56, -46, 18, -2] g := by
  have e : tval ![10, -36, 56, -46, 18, -2] g = (1 - g) ^ 2 * (6 * (1 - g + g ^ 2)) + (4 - 2 * g) * (1 - g) ^ 4 := by
    simp [tval, Fin.sum_univ_succ]; ring
  obtain ⟨b2, b3, b4⟩ := pow_bounds h1
  have hs := sq_nonneg g
  have h2 := prod_bound b2 (show 1 / 4 ≤ (6 * (1 - g + g ^ 2)) by nlinarith)
  rw [e]; nlinarith

lemma pos_f (_ : 0 ≤ g) (h1 : g ≤ 1 / 2) : 1 / 16 ≤ tval ![4, -12, 12, -4, 0, 0] g := by
  have e : tval ![4, -12, 12, -4, 0, 0] g = 4 * (1 - g) ^ 3 := by
    simp [tval, Fin.sum_univ_succ]; ring
  obtain ⟨b2, b3, b4⟩ := pow_bounds h1
  have hs := sq_nonneg g
  rw [e]; linarith

lemma pos_g (_ : 0 ≤ g) (h1 : g ≤ 1 / 2) : 1 / 16 ≤ tval ![6, -18, 20, -10, 2, 0] g := by
  have e : tval ![6, -18, 20, -10, 2, 0] g = (1 - g) ^ 2 * (6 - 6 * g + 2 * g ^ 2) := by
    simp [tval, Fin.sum_univ_succ]; ring
  obtain ⟨b2, b3, b4⟩ := pow_bounds h1
  have hs := sq_nonneg g
  rw [e]; exact prod_bound b2 (by nlinarith)

lemma pos_h (_ : 0 ≤ g) (h1 : g ≤ 1 / 2) : 1 / 16 ≤ tval ![8, -26, 32, -18, 4, 0] g := by
  have e : tval ![8, -26, 32, -18, 4, 0] g = (1 - g) ^ 2 * (6 - 6 * g + 2 * g ^ 2) + 2 * (1 - g) ^ 4 := by
    simp [tval, Fin.sum_univ_succ]; ring
  obtain ⟨b2, b3, b4⟩ := pow_bounds h1
  have hs := sq_nonneg g
  have h2 := prod_bound b2 (show 1 / 4 ≤ (6 - 6 * g + 2 * g ^ 2) by nlinarith)
  rw [e]; nlinarith

end Positive

/-- P1, P1 to P12, P0. -/
lemma better_P1_P1 : Better 1 1 ![1, 0, 0, 0] ![1, 0, 0, 0]
    ![1, 1, 0, 0] ![0, 0, 0, 0] 2 :=
  better_of_check (a := ![2, -8, 12, -8, 2, 0]) (by norm_num) (by decide +kernel) (by decide +kernel)
    fun _ => pos_a

/-- D0, P1 to D1, P0. -/
lemma better_D0_P1 : Better 2 1 ![0, 0, 0, 0] ![1, 0, 0, 0]
    ![1, 0, 0, 0] ![0, 0, 0, 0] 2 :=
  better_of_check (a := ![4, -14, 20, -14, 4, 0]) (by norm_num) (by decide +kernel) (by decide +kernel)
    fun _ => pos_b

/-- D0, P12 to D1, P1. -/
lemma better_D0_P12 : Better 2 1 ![0, 0, 0, 0] ![1, 1, 0, 0]
    ![1, 0, 0, 0] ![1, 0, 0, 0] 2 :=
  better_of_check (a := ![2, -6, 8, -6, 2, 0]) (by norm_num) (by decide +kernel) (by decide +kernel)
    fun _ => pos_c

/-- D1, P1 to D13, P0. -/
lemma better_D1_P1 : Better 2 1 ![1, 0, 0, 0] ![1, 0, 0, 0]
    ![1, 0, 1, 0] ![0, 0, 0, 0] 2 :=
  better_of_check (a := ![4, -14, 20, -14, 4, 0]) (by norm_num) (by decide +kernel) (by decide +kernel)
    fun _ => pos_b

/-- D1, P12 to D13, P1. -/
lemma better_D1_P12 : Better 2 1 ![1, 0, 0, 0] ![1, 1, 0, 0]
    ![1, 0, 1, 0] ![1, 0, 0, 0] 2 :=
  better_of_check (a := ![2, -6, 8, -6, 2, 0]) (by norm_num) (by decide +kernel) (by decide +kernel)
    fun _ => pos_c

/-- D3, D3 to D1, D1. -/
lemma better_D3_D3 : Better 2 2 ![0, 0, 1, 0] ![0, 0, 1, 0]
    ![1, 0, 0, 0] ![1, 0, 0, 0] 3 :=
  better_of_check (a := ![12, -36, 48, -36, 12, 0]) (by norm_num) (by decide +kernel) (by decide +kernel)
    fun _ => pos_d

/-- D0, D13 to D1, D1. -/
lemma better_D0_D13 : Better 2 2 ![0, 0, 0, 0] ![1, 0, 1, 0]
    ![1, 0, 0, 0] ![1, 0, 0, 0] 3 :=
  better_of_check (a := ![10, -36, 56, -46, 18, -2]) (by norm_num) (by decide +kernel) (by decide +kernel)
    fun _ => pos_e

end ChromaticTuranSecondLayer
