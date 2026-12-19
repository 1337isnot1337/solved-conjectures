import Conjectures.OddEquationCube

/-! At the tips of the bump the alternating weight has a known sign. -/
namespace OddEquation
open Finset
noncomputable section

variable {k : ℕ}

def dir (x : ℝ) : ℝ := if 0 < x then 1 else -1

theorem dir_mul (x : ℝ) : dir x * |x| = x := by
  unfold dir
  split
  · rename_i h; rw [one_mul,abs_of_pos h]
  · rename_i h; rw [neg_one_mul,abs_of_nonpos (le_of_not_gt h),neg_neg]

@[simp] theorem abs_dir (x : ℝ) : |dir x| = 1 := by unfold dir; split <;> simp
@[simp] theorem dir_self (x : ℝ) : dir x * dir x = 1 := by unfold dir; split <;> norm_num
theorem dir_apply (x : ℝ) : dir x * x = |x| := by
  conv_lhs => rhs; rw [← dir_mul x]
  rw [← mul_assoc, dir_self, one_mul]

theorem prod_dir {x y : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) :
    dir (x*y) = dir x * dir y := by
  apply mul_right_cancel₀ (abs_ne_zero.mpr (mul_ne_zero hx hy))
  rw [dir_mul,abs_mul,mul_mul_mul_comm,dir_mul,dir_mul]

theorem node_bound (x : Arm k) : |node x| ≤ k :=
  (abs_sum_le_sum_abs _ _).trans (by simp [abs_bit])

def tip (k : ℕ) (s : ℝ) : Arm k := fun _ => decide (s = 1)

theorem tip_bit {s : ℝ} (hs : |s| = 1) (i : Fin k) : bit (tip k s i) = s := by
  rcases eq_or_eq_neg_of_abs_eq hs with h|h
  · simp [tip,h]
  · norm_num [tip,h]

theorem tip_node {s : ℝ} (hs : |s| = 1) : s * node (tip k s) = k := by
  have h : s*s = 1 := by rcases eq_or_eq_neg_of_abs_eq hs with h|h <;> rw [h] <;> norm_num
  simp only [node,tip_bit hs,mul_sum,h];simp

theorem tip_sign (hk : Odd k) {s : ℝ} (hs : |s| = 1) : alt (tip k s) = -s := by
  rw [alt]
  simp only [tip_bit hs,prod_const,card_univ,Fintype.card_fin]
  rcases eq_or_eq_neg_of_abs_eq hs with h|h
  · rw [h,hk.neg_one_pow]
  · simp [h]

theorem tip_gap {s : ℝ} (hs : |s| = 1) {x : Arm k} (hx : x ≠ tip k s) :
    s*node x ≤ (k:ℝ)-2 := by
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
  have hl : s*bit (x i) = -1 := by
    rw [← tip_bit hs i]
    cases h : x i <;> cases h' : tip k s i <;> simp_all
  have hu (j : Fin k) : s*bit (x j) ≤ 1 :=
    (le_abs_self _).trans (by rw [abs_mul,hs,abs_bit,one_mul])
  rw [node,mul_sum,← add_sum_erase _ _ (mem_univ i),hl]
  have hb := sum_le_sum (s:=univ.erase i) fun j _ => hu j
  have hp : 1 ≤ k := by have := i.isLt; omega
  rw [sum_const,card_erase_of_mem (mem_univ i),card_univ,Fintype.card_fin,
    nsmul_eq_mul,Nat.cast_sub hp] at hb
  push_cast at hb;linarith

end
end OddEquation
