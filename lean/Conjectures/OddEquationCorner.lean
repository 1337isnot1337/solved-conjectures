import Conjectures.OddEquationKnots

/-! Shift each bump toward its designated extreme. A positive part then
survives exactly at that extreme in every marked slot. -/
namespace OddEquation
open Finset
noncomputable section

variable {I : Type} {k : ℕ}

def mass (a : I → ℤ) (s : Finset I) : ℝ := ∑ i ∈ s, |(a i:ℝ)|
def align (a : I → ℤ) (m i : I) : ℝ := dir (a m) * dir (a i)

@[simp] theorem abs_align (a : I → ℤ) (m i : I) : |align a m i| = 1 := by
  simp [align,abs_mul]

theorem align_weight (a : I → ℤ) (m i : I) :
    |(a i:ℝ)| * align a m i = dir (a m) * a i := by
  rw [align,mul_left_comm,mul_comm |(a i:ℝ)|,dir_mul]

def push (k : ℕ) (a : I → ℤ) (s : Finset I) (m : I) (η ρ : ℝ) :=
  -(ρ * dir (a m) * (k-η) * mass a s)

theorem push_eq (a : I → ℤ) (s : Finset I) (m : I) (η ρ : ℝ) (x : I → Arm k) :
    dir (a m) * (push k a s m η ρ + ρ*wave a s x) =
      ρ * (η * mass a s + ∑ i ∈ s, |(a i:ℝ)| * (align a m i * node (x i) - k)) := by
  have he : (∑ i ∈ s, |(a i:ℝ)| * (align a m i * node (x i) - k)) =
      dir (a m)*wave a s x - mass a s * k := by
    rw [wave,mass,mul_sum,sum_mul,← sum_sub_distrib]
    exact sum_congr rfl fun i _ => by rw [mul_sub,← mul_assoc,align_weight,mul_assoc]
  rw [he,push,mul_add,mul_neg]
  have hh := dir_self (a m)
  linear_combination -(ρ * ((k:ℝ)-η) * mass a s) * hh

def Matches (a : I → ℤ) (m : I) (s : Finset I) (x : I → Arm k) :=
  ∀ i ∈ s, x i = tip k (align a m i)

theorem positive_tip (a : I → ℤ) (m : I) (s : Finset I) {η ρ : ℝ} (hρ : 0 < ρ)
    (hη : 0 < η * mass a s) (x : I → Arm k) (hx : Matches a m s x) :
    0 < dir (a m) * (push k a s m η ρ + ρ*wave a s x) := by
  rw [push_eq]
  rw [sum_eq_zero (fun i hi => by rw [hx i hi,tip_node (abs_align a m i),sub_self,mul_zero]),
    add_zero]
  exact mul_pos hρ hη

theorem mass_one {a : I → ℤ} (ha : ∀ i, a i ≠ 0) (i : I) : (1:ℝ) ≤ |(a i:ℝ)| := by
  have hp : (1:ℤ) ≤ |a i| := by have := abs_pos.mpr (ha i); omega
  exact_mod_cast hp

theorem only_tip {a : I → ℤ} (ha : ∀ i, a i ≠ 0) (m : I) (s : Finset I)
    {η ρ : ℝ} (hρ : 0 < ρ) (hη : η * mass a s < 2)
    (x : I → Arm k) (hx : 0 < dir (a m) * (push k a s m η ρ + ρ*wave a s x)) :
    Matches a m s x := by
  classical
  rw [push_eq] at hx
  have hu := pos_of_mul_pos_right hx hρ.le
  intro i hi
  by_contra he
  have h₂ := tip_gap (abs_align a m i) he
  rw [← add_sum_erase _ _ hi] at hu
  have hz : ∑ j ∈ s.erase i, |(a j:ℝ)| * (align a m j * node (x j) - k) ≤ 0 := by
    apply sum_nonpos
    intro j _
    apply mul_nonpos_of_nonneg_of_nonpos (abs_nonneg _)
    exact sub_nonpos.mpr ((le_abs_self _).trans
      (by rw [abs_mul, abs_align, one_mul];exact node_bound _))
  have ht := mul_le_mul_of_nonneg_left (show align a m i*node (x i) - k ≤ -2 by linarith)
    (abs_nonneg (a i:ℝ))
  linarith [mass_one ha i]

end
end OddEquation
