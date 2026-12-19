import Conjectures.PostageLinear
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp

namespace Postage
open Finset
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {W : I → J → ℤ} {U : J → I → ℤ} {d p : ℕ}

def decode (U : J → I → ℤ) (d : ℕ) (x : I → ℝ) :=
  (d:ℝ)⁻¹ • ran U x

theorem Inverts.den (h : Inverts W U d) : (1:ℝ) ≤ d := by exact_mod_cast h.pos

theorem Inverts.nz (h : Inverts W U d) : (d:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.pos.ne'

theorem Inverts.solve (h : Inverts W U d) (x : I → ℝ) :
    ran W (decode U d x) = x := by
  rw [decode,ran_smul,h.right]
  funext i
  simp only [Pi.smul_apply,smul_eq_mul,inv_mul_cancel_left₀ h.nz]

theorem Inverts.unique (h : Inverts W U d) (y : J → ℝ) :
    decode U d (ran W y) = y := by
  rw [decode,h.left]
  funext i
  simp only [Pi.smul_apply,smul_eq_mul,inv_mul_cancel_left₀ h.nz]

theorem Inverts.injective (h : Inverts W U d) : Function.Injective (ran W) :=
  Function.LeftInverse.injective h.unique

theorem Inverts.bound (h : Inverts W U d) {x : I → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hx : ∀ i, |x i| ≤ c) (j : J) :
    |decode U d x j| ≤ norm U * c := by
  have hp : 0 < (d:ℝ) := Nat.cast_pos.mpr h.pos
  rw [decode,Pi.smul_apply,smul_eq_mul,inv_mul_eq_div,abs_div,abs_of_pos hp,div_le_iff₀ hp]
  exact (ran_bound U hc hx j).trans
    (le_mul_of_one_le_right (mul_nonneg (Nat.cast_nonneg _) hc) h.den)

theorem Inverts.integral (h : Inverts W U d) (v : I → ℤ)
    (hv : ∀ i, (d:ℤ) ∣ v i) :
    ∃ x : J → ℤ, ran W (re x) = re v := by
  choose a ha using hv
  refine ⟨act U a,?_⟩
  rw [← ran_int,h.right]
  funext i
  simp [re,ha]

theorem Inverts.stability (h : Inverts W U d)
    {x y : J → ℝ} {c p : ℝ} {r : I → ℝ}
    (he : ∀ i, ran W x i = r i * ran W y i) (hc : 0 ≤ c) (hr : ∀ i, |r i-p| ≤ c)
    {b : ℝ} (hb : 0 ≤ b) (hy : ∀ j, |y j| ≤ b) (j : J) :
    |x j - p*y j| ≤ norm U * (c * (norm W * b)) := by
  have hn : 0 ≤ (norm W : ℝ)*b := mul_nonneg (Nat.cast_nonneg _) hb
  change |(x - p • y) j| ≤ _
  rw [← h.unique (x - p • y)]
  apply h.bound (mul_nonneg hc hn)
  intro i
  rw [ran_sub,ran_smul,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,he,← sub_mul,abs_mul]
  exact mul_le_mul (hr i) (ran_bound W hb hy i) (abs_nonneg _) hc

end
end Postage
