module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/PrimeDirichlet.lean
-- Import paths adapted for the shared package.

public import Mathlib.NumberTheory.LSeries.PrimesInAP
public import Mathlib.Algebra.BigOperators.Intervals

/-! Dirichlet's test with explicit uniform error on any translated interval. -/

@[expose] public section
noncomputable section
open Finset Filter Real
open scoped Topology Classical
namespace Erdos66.Progression
variable {q : ℕ} [NeZero q] {χ : DirichletCharacter ℂ q}

theorem full_period (hχ : χ ≠ 1) (a : ℕ) :
    ∑ n ∈ Ioc a (a+q), χ n = 0 := by
  rw [← χ.sum_eq_zero_of_ne_one hχ]
  refine sum_bij' (fun n _ ↦ (n : ZMod q))
    (fun x _ ↦ (x - (↑(a+1 : ℕ) : ZMod q)).val + (a+1)) (fun _ _ ↦ mem_univ _) ?_ ?_ ?_
      (fun _ _ ↦ rfl)
  · intro x _
    have h := (x - (↑(a+1 : ℕ) : ZMod q)).val_lt
    rw [mem_Ioc]
    omega
  · intro n hn
    obtain ⟨hn₁,hn₂⟩ := mem_Ioc.mp hn
    rw [← Nat.cast_sub (show a+1 ≤ n by omega), ZMod.val_natCast_of_lt (by omega)]
    omega
  · intro x _
    rw [Nat.cast_add, ZMod.natCast_zmod_val, sub_add_cancel]

theorem period_bound (hχ : χ ≠ 1) (a b : ℕ) :
    ‖∑ n ∈ Ioc a b, χ n‖ ≤ q := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases hb : b ≤ a+q
    · calc
        _ ≤ ∑ _n ∈ Ioc a b, (1:ℝ) := norm_sum_le_of_le _ (fun n _ ↦ χ.norm_le_one n)
        _ ≤ _ := by
          rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one]
          exact_mod_cast (show b-a ≤ q by omega)
    · have h := NeZero.pos q
      rw [← sum_Ioc_consecutive _ (by omega : a ≤ b-q) (by omega : b-q ≤ b)]
      have he : (∑ n ∈ Ioc (b-q) b, χ n) = 0 := by
        simpa only [Nat.sub_add_cancel (by omega : q ≤ b)] using full_period hχ (b-q)
      rw [he, add_zero]
      exact ih (b-q) (by omega)

/-- A real decreasing weight against a character whose period sums to zero. -/
theorem dirichlet_bound (hχ : χ ≠ 1) {a b : ℕ} (hab : a ≤ b) {f : ℕ → ℝ}
    (hf : ∀ n > a, 0 ≤ f n) (hm : ∀ n > a, f (n+1) ≤ f n) :
    ‖∑ n ∈ Ioc a b, χ n * (f n : ℂ)‖ ≤ (q:ℝ) * f (a+1) := by
  have hp : ‖(∑ n ∈ Ioc a b, χ n * (f n : ℂ)) -
      (∑ n ∈ Ioc a b, χ n) * (f (b+1) : ℂ)‖ ≤
      (q:ℝ) * (f (a+1) - f (b+1)) := by
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ b hab ih =>
      have hterm : ‖(∑ n ∈ Ioc a (b+1), χ n) * ((f (b+1) : ℂ) - (f (b+1+1) : ℂ))‖ ≤
          (q:ℝ) * (f (b+1) - f (b+1+1)) := by
        rw [norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (sub_nonneg.mpr (hm _ (by omega)))]
        exact mul_le_mul_of_nonneg_right (period_bound hχ _ _) (sub_nonneg.mpr (hm _ (by omega)))
      apply le_trans _ ((norm_add_le _ _).trans (add_le_add ih hterm) |>.trans (le_of_eq ?_))
      · exact le_of_eq (congrArg norm (by rw [sum_Ioc_succ_top hab, sum_Ioc_succ_top hab]; ring))
      · ring
  have he : ‖(∑ n ∈ Ioc a b, χ n) * (f (b+1) : ℂ)‖ ≤ (q:ℝ) * f (b+1) := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hf _ (by omega))]
    exact mul_le_mul_of_nonneg_right (period_bound hχ _ _) (hf _ (by omega))
  exact le_trans (norm_le_norm_sub_add _ _) ((add_le_add hp he).trans (le_of_eq (by ring)))

end Erdos66.Progression
