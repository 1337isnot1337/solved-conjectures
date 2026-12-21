module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/Blocks.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66Ideal

/-! The two stages that can contain the larger summand. All intervals
are half-open. Neither the left endpoint nor the change of epoch is excluded. -/

@[expose] public section

open Finset Filter Real
open scoped Topology Classical
noncomputable section
namespace Erdos66

def conv (f g : ℕ → ℝ) (n : ℕ) : ℝ :=
  ∑ p ∈ antidiagonal n, f p.1 * g p.2

def cut (f : ℕ → ℝ) (a b x : ℕ) : ℝ := if a ≤ x ∧ x < b then f x else 0

def memWeight (A : Set ℕ) (x : ℕ) : ℝ := if x ∈ A then 1 else 0

theorem conv_memWeight (A B : Set ℕ) (n : ℕ) :
    conv (memWeight A) (memWeight B) n =
      (((antidiagonal n).filter (fun p ↦ p.1 ∈ A ∧ p.2 ∈ B)).card : ℝ) := by
  rw [conv, card_eq_sum_ones, Nat.cast_sum, sum_filter]
  refine sum_congr rfl fun p _ ↦ ?_
  by_cases ha : p.1 ∈ A <;> by_cases hb : p.2 ∈ B <;> simp [memWeight, ha, hb]

theorem cut_memWeight (A : Set ℕ) (a b : ℕ) :
    cut (memWeight A) a b = memWeight (A ∩ Set.Ico a b) := by
  funext x
  by_cases h : a ≤ x ∧ x < b <;> simp [cut, memWeight, h]

theorem conv_comm (f g : ℕ → ℝ) (n : ℕ) : conv f g n = conv g f n := by
  unfold conv
  rw [← Finset.Nat.sum_antidiagonal_swap]
  exact sum_congr rfl fun p _ ↦ mul_comm _ _

theorem conv_nonneg {f g : ℕ → ℝ} (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (n : ℕ) :
    0 ≤ conv f g n := sum_nonneg fun p _ ↦ mul_nonneg (hf p.1) (hg p.2)

theorem cut_nonneg {f : ℕ → ℝ} (hf : ∀ x, 0 ≤ f x) (a b x : ℕ) : 0 ≤ cut f a b x := by
  unfold cut
  split_ifs
  · exact hf x
  · exact le_rfl

theorem conv_cut_nonneg {f : ℕ → ℝ} (hf : ∀ x, 0 ≤ f x) (a b u v n : ℕ) :
    0 ≤ conv (cut f a b) (cut f u v) n :=
  conv_nonneg (cut_nonneg hf a b) (cut_nonneg hf u v) n

theorem cut_split (f : ℕ → ℝ) {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    cut f a c = cut f a b + cut f b c := by
  funext x
  simp only [cut, Pi.add_apply]
  split_ifs <;> first | omega | simp

theorem conv_add_left (f g h : ℕ → ℝ) (n : ℕ) :
    conv (f + g) h n = conv f h n + conv g h n := by
  simp [conv, add_mul, sum_add_distrib]

theorem conv_add_right (f g h : ℕ → ℝ) (n : ℕ) :
    conv f (g+h) n = conv f g n + conv f h n := by
  simp [conv, mul_add, sum_add_distrib]

theorem conv_cut_total (f : ℕ → ℝ) {n w : ℕ} (hn : n < w) :
    conv f f n = conv (cut f 0 w) (cut f 0 w) n := by
  refine sum_congr rfl fun p hp ↦ ?_
  have h := mem_antidiagonal.mp hp
  simp [cut, show p.1 < w by omega, show p.2 < w by omega]

theorem conv_cut_vanish (f : ℕ → ℝ) {n u : ℕ} (hu : 2*u ≤ n) :
    conv (cut f 0 u) (cut f 0 u) n = 0 := by
  refine sum_eq_zero fun p hp ↦ ?_
  have h := mem_antidiagonal.mp hp
  unfold cut
  split_ifs <;> first | omega | simp

theorem conv_initial_split (f : ℕ → ℝ) {u v : ℕ} (huv : u ≤ v) (n : ℕ) :
    conv (cut f 0 v) (cut f 0 v) n =
    conv (cut f u v) (cut f u v) n + 2 * conv (cut f 0 u) (cut f u v) n +
    conv (cut f 0 u) (cut f 0 u) n := by
  rw [cut_split f (Nat.zero_le u) huv, conv_add_left, conv_add_right, conv_add_right,
    conv_comm (cut f u v) (cut f 0 u)]
  ring

/-- Full ordered decomposition. The two last terms collect all earlier stages. -/
theorem full_tail_identity (f : ℕ → ℝ) {t u v w n : ℕ} (ht : t ≤ u) (hu : u ≤ v)
    (hv : v ≤ n) (hw : n < w) (hhalf : 2*u ≤ n) :
    conv f f n =
      conv (cut f v w) (cut f v w) n +
      2 * conv (cut f u v) (cut f v w) n +
      conv (cut f u v) (cut f u v) n +
      2 * conv (cut f t u) (cut f u v) n +
      2 * conv (cut f 0 u) (cut f v w) n +
      2 * conv (cut f 0 t) (cut f u v) n := by
  rw [conv_cut_total f hw, conv_initial_split f (hv.trans hw.le),
    conv_initial_split f hu, conv_cut_vanish f hhalf]
  have h₁ : conv (cut f 0 v) (cut f v w) n =
      conv (cut f 0 u) (cut f v w) n + conv (cut f u v) (cut f v w) n := by
    rw [cut_split f (Nat.zero_le u) hu, conv_add_left]
  have h₂ : conv (cut f 0 u) (cut f u v) n =
      conv (cut f 0 t) (cut f u v) n + conv (cut f t u) (cut f u v) n := by
    rw [cut_split f (Nat.zero_le t) ht, conv_add_left]
  rw [h₁, h₂]
  ring

end Erdos66
