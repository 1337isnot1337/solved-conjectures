import Conjectures.OddEquationLead

namespace OddEquation
open Finset
noncomputable section

/-- A uniform bound after dividing counts by the ambient power of the interval size. -/
def Err (n : ℕ) (C x y : ℝ) : Prop := |x-y| * n ≤ C

namespace Err
variable {n : ℕ} {C D a b x y t : ℝ}

theorem exact' (n : ℕ) (x : ℝ) : Err n 0 x x := by simp [Err]

theorem add (h : Err n C x a) (k : Err n D y b) : Err n (C+D) (x+y) (a+b) := by
  unfold Err
  rw [add_sub_add_comm]
  exact (mul_le_mul_of_nonneg_right (abs_add_le _ _) (by positivity)).trans
    (by rw [add_mul];exact add_le_add h k)

theorem smul (h : Err n C x a) (t : ℝ) : Err n (|t| * C) (t*x) (t*a) := by
  unfold Err
  rw [← mul_sub,abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg t)

theorem mono (h : Err n C x a) (k : C ≤ D) : Err n D x a := le_trans h k

theorem unit (h : Err n C x a) (ht : |t| ≤ 1) : Err n C (t*x) (t*a) :=
  (h.smul t).mono (mul_le_of_le_one_left
    (le_trans (mul_nonneg (abs_nonneg _) (Nat.cast_nonneg _)) h) ht)

theorem sum {J : Type} [Fintype J] {x a C : J → ℝ}
    (h : ∀ i, Err n (C i) (x i) (a i)) :
    Err n (∑ i, C i) (∑ i, x i) (∑ i, a i) := by
  unfold Err
  rw [← sum_sub_distrib]
  apply (mul_le_mul_of_nonneg_right (abs_sum_le_sum_abs _ _) (by positivity)).trans
  rw [sum_mul]
  exact sum_le_sum fun i _ => h i

theorem bounds (h : Err n C x a) (hn : 1 ≤ n) : a-C/n ≤ x ∧ x ≤ a+C/n := by
  have h' := abs_le.mp ((le_div_iff₀ (Nat.cast_pos.mpr hn : (0:ℝ) < n)).mpr h)
  constructor <;> linarith

theorem below (h : Err n C x a) (hn : 1 ≤ n) (hb : C < (b-a)*n) : x < b := by
  have hf := (div_lt_iff₀ (Nat.cast_pos.mpr hn : (0:ℝ) < n)).mpr hb
  linarith [(h.bounds hn).2]

theorem above (h : Err n C x a) (hn : 1 ≤ n) (hb : C < (a-b)*n) : b < x := by
  have hf := (div_lt_iff₀ (Nat.cast_pos.mpr hn : (0:ℝ) < n)).mpr hb
  linarith [(h.bounds hn).1]

end Err

theorem Lead.normalized {d : ℕ} {f : ℕ → ℝ} {a : ℝ} (h : Lead d f a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 ≤ n → Err n C (f n / (n:ℝ)^d) a := by
  obtain ⟨C,hC,hf⟩ := h
  refine ⟨C,hC,fun n hn => ?_⟩
  have hp : (0:ℝ) < n^d := pow_pos (Nat.cast_pos.mpr hn) d
  rw [Err,div_sub' hp.ne',mul_comm ((n:ℝ)^d),abs_div,abs_of_pos hp,div_mul_eq_mul_div]
  exact (div_le_iff₀ hp).mpr (hf n hn)

end
end OddEquation
