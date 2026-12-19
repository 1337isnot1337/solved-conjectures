module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/Arcsine.lean
-- Import paths adapted for the shared package.

public import Mathlib.Analysis.Real.Pi.Wallis
public import Mathlib.Algebra.BigOperators.NatAntidiagonal
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-! Discrete arcsine weights for an endpoint-safe proof of the last
convolution limit.  The kernel b(n) is the central binomial coefficient
divided by 4^n. Only the recurrence and Wallis inequalities are used. -/

@[expose] public section

open Finset Real
open scoped Classical

noncomputable section
namespace Erdos66.Arcsine

def b : ℕ → ℝ
  | 0 => 1
  | n+1 => ((2*(n : ℝ) + 1) / (2*n + 2)) * b n

@[simp] theorem b_zero : b 0 = 1 := rfl

theorem step (n : ℕ) : ((n : ℝ) + 1) * b (n+1) = ((n : ℝ) + 1/2) * b n := by
  rw [b]
  field_simp

theorem pos (n : ℕ) : 0 < b n := by
  induction n with
  | zero => exact one_pos
  | succ n ih => rw [b]; exact mul_pos (by positivity) ih

theorem anti : Antitone b := by
  apply antitone_nat_of_succ_le
  intro n
  rw [b]
  exact mul_le_of_le_one_left (pos n).le
    ((div_le_one (by positivity)).mpr (by linarith))

theorem partial_sum (n : ℕ) : ∑ x ∈ range n, b x = 2 * n * b n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, ih, Nat.cast_succ]
    linarith [step n]

theorem weighted_left (n : ℕ) :
    ∑ p ∈ antidiagonal (n+1), (p.1 : ℝ) * b p.1 * b p.2 =
      ∑ p ∈ antidiagonal n, ((p.1 : ℝ) + 1/2) * b p.1 * b p.2 := by
  rw [Finset.Nat.sum_antidiagonal_succ]
  simp [step]

theorem weighted_right (n : ℕ) :
    ∑ p ∈ antidiagonal (n+1), (p.2 : ℝ) * b p.2 * b p.1 =
      ∑ p ∈ antidiagonal n, ((p.2 : ℝ) + 1/2) * b p.2 * b p.1 := by
  rw [Finset.Nat.sum_antidiagonal_succ']
  simp [step]

/-- An exact unit mass on every antidiagonal, including zero. -/
theorem convolution (n : ℕ) : ∑ p ∈ antidiagonal n, b p.1 * b p.2 = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := congrArg₂ (· + ·) (weighted_left n) (weighted_right n)
    rw [← sum_add_distrib, ← sum_add_distrib] at h
    apply mul_left_cancel₀ (by positivity : (n : ℝ) + 1 ≠ 0)
    calc
      _ = ∑ p ∈ antidiagonal (n+1), ((p.1 : ℝ) * b p.1 * b p.2 +
            (p.2 : ℝ) * b p.2 * b p.1) := by
        rw [mul_sum]
        refine sum_congr rfl fun p hp ↦ ?_
        have h₁ : (p.1 : ℝ) + p.2 = (n : ℝ) + 1 := by
          exact_mod_cast mem_antidiagonal.mp hp
        rw [← h₁]
        ring
      _ = _ := h
      _ = ((n : ℝ) + 1) * ∑ p ∈ antidiagonal n, b p.1 * b p.2 := by
        rw [mul_sum]
        refine sum_congr rfl fun p hp ↦ ?_
        have h₁ : (p.1 : ℝ) + p.2 = n := by exact_mod_cast mem_antidiagonal.mp hp
        rw [← h₁]
        ring
      _ = _ := by rw [ih]

theorem wallis_identity (n : ℕ) : Wallis.W n * (2*(n : ℝ)+1) * b n ^ 2 = 1 := by
  induction n with
  | zero => simp [Wallis.W]
  | succ n ih =>
    rw [Wallis.W_succ, Nat.cast_succ, b]
    refine Eq.trans ?_ ih
    field_simp
    ring

theorem lower (n : ℕ) : 1 ≤ π * ((n : ℝ) + 1) * b n ^ 2 := by
  calc
    (1 : ℝ) = _ := (wallis_identity n).symm
    _ ≤ π * ((n : ℝ) + 1) * b n ^ 2 := by
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
      have h := mul_le_mul_of_nonneg_right (Wallis.W_le n)
        (by positivity : (0 : ℝ) ≤ 2*n + 1)
      linarith [pi_pos]

theorem upper (n : ℕ) : π * n * b n ^ 2 ≤ 1 := by
  refine le_trans ?_ (wallis_identity n).le
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Wallis.le_W n)
    (by positivity : (0 : ℝ) ≤ 2*n + 1))
  field_simp
  nlinarith

theorem coarse (n : ℕ) : (n : ℝ) * b n ^ 2 ≤ 1 := by
  have h : (1 : ℝ) ≤ π := by linarith [two_le_pi]
  exact le_trans (by
    rw [mul_assoc]
    exact le_mul_of_one_le_left (by positivity) h) (upper n)

/-- A cutoff m with m K² ≤ n-m costs at most 2/K on either side. -/
theorem tail_scale {m r K : ℕ} (h : K^2 * m ≤ r) :
    (K : ℝ) * (m * b m * b r) ≤ 1 := by
  have h₁ : (K : ℝ)^2 * m ≤ r := by exact_mod_cast h
  have h₂ : ((K : ℝ)^2 * m) * b r ^ 2 ≤ 1 :=
    (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)).trans (coarse r)
  have h₃ := mul_le_mul (coarse m) h₂ (by positivity) (by norm_num)
  nlinarith [show ((K : ℝ) * (m * b m * b r)) ^ 2 ≤ 1 from by
    convert h₃ using 1 <;> ring]


theorem left_tail {m n K : ℕ} (hk : 0 < K) (h : (K^2 + 1)*m ≤ n) :
    ∑ p ∈ antidiagonal n, (if p.1 < m then b p.1 * b p.2 else 0) ≤ 2 / (K : ℝ) := by
  have hkr : (0 : ℝ) < K := by exact_mod_cast hk
  have h' : K^2 * m ≤ n - m := by rw [add_mul, one_mul] at h; omega
  rw [← sum_filter]
  calc
    _ ≤ ∑ x ∈ range m, b x * b (n-m) := by
      refine sum_le_sum_of_injOn Prod.fst ?_ ?_ ?_ ?_
      · rintro ⟨a,b⟩ hab ⟨u,v⟩ huv he
        simp only [mem_coe, mem_filter, mem_antidiagonal] at hab huv
        simp only [Prod.mk.injEq]
        dsimp at he
        omega
      · exact image_subset_iff.mpr fun p hp ↦ mem_range.mpr (mem_filter.mp hp).2
      · intro p hp
        simp only [mem_filter, mem_antidiagonal] at hp
        exact mul_le_mul_of_nonneg_left (anti (by omega)) (pos _).le
      · exact fun x _ _ ↦ mul_nonneg (pos x).le (pos _).le
    _ ≤ _ := by
      rw [← sum_mul, partial_sum, le_div_iff₀ hkr]
      linarith [tail_scale h']

theorem right_tail {m n K : ℕ} (hk : 0 < K) (h : (K^2 + 1)*m ≤ n) :
    ∑ p ∈ antidiagonal n, (if p.2 < m then b p.1 * b p.2 else 0) ≤ 2 / (K : ℝ) := by
  rw [← Finset.Nat.sum_antidiagonal_swap]
  simpa [mul_comm] using left_tail hk h

theorem central_mass {m n K : ℕ} (hk : 0 < K) (h : (K^2 + 1)*m ≤ n) :
    1 - 4 / (K : ℝ) ≤
      ∑ p ∈ antidiagonal n, if m ≤ p.1 ∧ m ≤ p.2 then b p.1 * b p.2 else 0 := by
  have he := add_le_add (left_tail hk h) (right_tail hk h)
  rw [← sum_add_distrib] at he
  rw [← convolution n]
  have h4 : 4 / (K : ℝ) = 2 / (K : ℝ) + 2 / (K : ℝ) := by ring
  rw [h4]
  refine (sub_le_sub_left he _).trans ?_
  rw [← sum_sub_distrib]
  refine sum_le_sum fun p _ ↦ ?_
  have hp := mul_nonneg (pos p.1).le (pos p.2).le
  split_ifs <;> first | omega | linarith

end Erdos66.Arcsine
