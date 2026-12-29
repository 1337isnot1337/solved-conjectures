import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.InformationTheory.Hamming
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Concentration of the Hamming distance on the discrete cube
-/

namespace BukhGraphMultiplicity

open Finset

/-- Flipping one bit. -/
def flip {n : ℕ} (i : Fin n) (x : Fin n → Bool) : Fin n → Bool := Function.update x i (!x i)

theorem flip_flip {n : ℕ} (i : Fin n) (x : Fin n → Bool) : flip i (flip i x) = x := by
  funext j
  by_cases h : j = i
  · subst h; simp [flip]
  · simp [flip, h]

/-- The exponential moment bound for functions changing by at most one when a bit is flipped. -/
theorem mgf_le (t : ℝ) : ∀ (n : ℕ) (f : (Fin n → Bool) → ℝ),
    (∀ x i, |f (flip i x) - f x| ≤ 1) →
    ∑ x, Real.exp (-t * f x) ≤
      2 ^ n * Real.exp (-t * ((∑ x, f x) / 2 ^ n) + n * t ^ 2 / 8) := by
  intro n
  induction n with
  | zero => intro f _; simp
  | succ n ih =>
    intro f hf
    have hsplit : ∀ g : (Fin (n + 1) → Bool) → ℝ,
        ∑ x, g x = ∑ y : Fin n → Bool, (g (Fin.cons false y) + g (Fin.cons true y)) := fun g => by
      rw [← (Fin.consEquiv fun _ : Fin (n + 1) => Bool).sum_comp, Fintype.sum_prod_type,
        Fintype.sum_bool, add_comm, Finset.sum_add_distrib]
      rfl
    let g : (Fin n → Bool) → ℝ := fun y => (f (Fin.cons false y) + f (Fin.cons true y)) / 2
    have hflip : ∀ b (y : Fin n → Bool) i,
        flip i.succ (Fin.cons b y : Fin (n + 1) → Bool) = Fin.cons b (flip i y) := fun b y i => by
      simp [flip]
    have hflip0 : ∀ y : Fin n → Bool,
        flip 0 (Fin.cons false y : Fin (n + 1) → Bool) = Fin.cons true y := fun y => by
      simp [flip]
    have hg : ∀ y i, |g (flip i y) - g y| ≤ 1 := fun y i => by
      have h1 := abs_le.1 (hf (Fin.cons false y) i.succ)
      have h2 := abs_le.1 (hf (Fin.cons true y) i.succ)
      rw [hflip] at h1 h2
      simp only [g]
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have hstep : ∀ y, Real.exp (-t * f (Fin.cons false y)) + Real.exp (-t * f (Fin.cons true y)) ≤
        2 * Real.exp (t ^ 2 / 8) * Real.exp (-t * g y) := fun y => by
      set u := t * (f (Fin.cons true y) - f (Fin.cons false y)) / 2 with hu
      have h1 : Real.exp (-t * f (Fin.cons false y)) + Real.exp (-t * f (Fin.cons true y)) =
          2 * Real.cosh u * Real.exp (-t * g y) := by
        rw [Real.cosh_eq, mul_div_cancel₀ _ (two_ne_zero), add_mul, ← Real.exp_add,
          ← Real.exp_add]
        congr 2 <;> simp only [hu, g] <;> ring
      rw [h1]
      have h2 : u ^ 2 / 2 ≤ t ^ 2 / 8 := by
        have h3 := hf (Fin.cons false y) 0
        rw [hflip0] at h3
        have h4 : (f (Fin.cons true y) - f (Fin.cons false y)) ^ 2 ≤ 1 := by
          rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) h3
        have h5 : u ^ 2 / 2 = t ^ 2 / 8 * (f (Fin.cons true y) - f (Fin.cons false y)) ^ 2 := by
          rw [hu]; ring
        rw [h5]
        exact mul_le_of_le_one_right (by positivity) h4
      gcongr
      exact (Real.cosh_le_exp_half_sq u).trans (Real.exp_le_exp.2 h2)
    rw [hsplit]
    refine (Finset.sum_le_sum fun y _ => hstep y).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (ih g hg) (by positivity)).trans (le_of_eq ?_)
    have hsum : (∑ x, f x) / 2 ^ (n + 1) = (∑ y, g y) / 2 ^ n := by
      rw [hsplit, ← Finset.sum_div, pow_succ]; ring
    rw [hsum, show 2 * Real.exp (t ^ 2 / 8) * (2 ^ n * Real.exp (-t * ((∑ y, g y) / 2 ^ n) +
      n * t ^ 2 / 8)) = 2 ^ (n + 1) * (Real.exp (t ^ 2 / 8) * Real.exp (-t * ((∑ y, g y) / 2 ^ n) +
      n * t ^ 2 / 8)) by ring, ← Real.exp_add]
    congr 2
    push_cast; ring

/-- The Hamming distance to a nonempty set. -/
noncomputable def distTo {n : ℕ} (S : Finset (Fin n → Bool)) (hS : S.Nonempty) (x : Fin n → Bool) :
    ℕ := S.inf' hS (hammingDist x)

theorem exists_distTo {n : ℕ} (S : Finset (Fin n → Bool)) (hS : S.Nonempty) (x : Fin n → Bool) :
    ∃ y ∈ S, distTo S hS x = hammingDist x y := Finset.exists_mem_eq_inf' hS _

theorem hammingDist_flip {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    hammingDist (flip i x) x ≤ 1 := by
  unfold hammingDist
  refine (Finset.card_le_card (t := {i}) fun j hj => ?_).trans (by simp)
  by_contra h
  simp only [mem_singleton] at h
  rw [mem_filter, flip, Function.update_of_ne h] at hj
  exact hj.2 rfl

theorem distTo_flip {n : ℕ} (S : Finset (Fin n → Bool)) (hS : S.Nonempty) (x : Fin n → Bool)
    (i : Fin n) : |(distTo S hS (flip i x) : ℝ) - distTo S hS x| ≤ 1 := by
  have key : ∀ a b : Fin n → Bool, hammingDist a b ≤ 1 → distTo S hS a ≤ distTo S hS b + 1 := by
    intro a b hab
    obtain ⟨y, hy, h⟩ := exists_distTo S hS b
    rw [h]
    refine (Finset.inf'_le _ hy).trans ((hammingDist_triangle a b y).trans ?_)
    omega
  have h1 := key _ _ (hammingDist_flip i x)
  have h2 := key x (flip i x) (by rw [hammingDist_comm]; exact hammingDist_flip i x)
  have h1' : (distTo S hS (flip i x) : ℝ) ≤ distTo S hS x + 1 := by exact_mod_cast h1
  have h2' : (distTo S hS x : ℝ) ≤ distTo S hS (flip i x) + 1 := by exact_mod_cast h2
  rw [abs_le]; constructor <;> linarith

/-- If a set contains a proportion `1 / N` of the cube, the mean distance `a` to it satisfies
`2 a² ≤ n log N`. -/
theorem mean_dist_sq_le {n : ℕ} (hn : 0 < n) (S : Finset (Fin n → Bool)) (hS : S.Nonempty) {N : ℝ}
    (hN : 0 < N) (hSN : (2 : ℝ) ^ n ≤ N * S.card) :
    2 * ((∑ x, (distTo S hS x : ℝ)) / 2 ^ n) ^ 2 ≤ n * Real.log N := by
  set a := (∑ x, (distTo S hS x : ℝ)) / 2 ^ n with ha
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 := mgf_le (4 * a / n) n (fun x => (distTo S hS x : ℝ)) (distTo_flip S hS)
  rw [← ha] at h1
  have h2 : (S.card : ℝ) ≤ ∑ x, Real.exp (-(4 * a / n) * distTo S hS x) := by
    rw [Finset.card_eq_sum_ones, Nat.cast_sum]
    refine (Finset.sum_le_sum fun x hx => ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) fun _ _ _ =>
        (Real.exp_pos _).le)
    have : distTo S hS x = 0 := by
      have := Finset.inf'_le (hammingDist x) hx
      rw [hammingDist_self] at this
      exact Nat.le_zero.1 this
    simp [this]
  have h3 : -(4 * a / n) * a + n * (4 * a / n) ^ 2 / 8 = -(2 * a ^ 2 / n) := by field_simp; ring
  rw [h3] at h1
  have h4 : 1 ≤ N * Real.exp (-(2 * a ^ 2 / n)) := by
    have h5 : (2 : ℝ) ^ n * 1 ≤ 2 ^ n * (N * Real.exp (-(2 * a ^ 2 / n))) := by
      calc (2 : ℝ) ^ n * 1 ≤ N * S.card := by rw [mul_one]; exact hSN
        _ ≤ N * (2 ^ n * Real.exp (-(2 * a ^ 2 / n))) := by gcongr; exact h2.trans h1
        _ = _ := by ring
    exact le_of_mul_le_mul_left h5 (by positivity)
  have h6 := Real.log_le_log one_pos h4
  rw [Real.log_one, Real.log_mul hN.ne' (Real.exp_pos _).ne', Real.log_exp] at h6
  have h7 : 2 * a ^ 2 / n ≤ Real.log N := by linarith
  rwa [div_le_iff₀ hnR, mul_comm (Real.log N)] at h7

end BukhGraphMultiplicity
