import Conjectures.UlamOddDefs
import Conjectures.UlamChoose

namespace Ulam.Odd.Construction
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n d r q m u s b h : ℕ} {A B F : System (Fin n)} {x t z : ℝ}

def loss (r : ℕ) : ℕ := 2^r*r.factorial

theorem loss_pos (r : ℕ) : 0 < loss r := by
  unfold loss
  positivity

theorem volume (hn : 2*(h+q) ≤ n) : n^q ≤ loss q * (n-h).choose q := by
  have lo : (n:ℝ)/2 ≤ ((n-h+1-q : ℕ):ℝ) := by
    rw [div_le_iff₀ (by norm_num)]
    exact_mod_cast (show n ≤ (n-h+1-q)*2 by omega)
  have l : ((n:ℝ)/2)^q / q.factorial ≤ ((n-h).choose q:ℝ) :=
    le_trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) lo q)
      (by positivity)) (Nat.pow_le_choose _ _)
  rw [div_pow] at l
  have c : (n:ℝ)^q ≤ 2^q*q.factorial * ((n-h).choose q:ℝ) := by
    field_simp at l
    linarith only [l]
  unfold loss
  exact_mod_cast c

theorem volume_full (hn : 2*q ≤ n) : n^q ≤ loss q * n.choose q := by
  simpa only [Nat.sub_zero] using volume (h := 0) (q := q) (n := n) (by omega)

def height (d : ℕ) := 2*arity d + 2^d*loss (arity d) + 1

def factor (d : ℕ) : ℝ := (height d:ℝ) + 1

theorem height_pos (d : ℕ) : 0 < height d := by unfold height; omega

theorem factor_one (d : ℕ) : 1 ≤ factor d := by
  exact le_add_of_nonneg_left (Nat.cast_nonneg _)

theorem side (d : ℕ) (hx : 1 ≤ x) :
    let s := ⌈(height d:ℝ) * x⌉₊
    2*arity d ≤ s ∧ (height d:ℝ)*x ≤ s ∧ (s:ℝ) ≤ factor d*x := by
  have px : 0 < x := by linarith
  have l := Nat.le_ceil ((height d:ℝ)*x)
  have t := le_mul_of_one_le_right (Nat.cast_nonneg (height d)) hx
  have z := Nat.ceil_lt_add_one (show 0 ≤ (height d:ℝ)*x by positivity)
  exact ⟨le_trans (show 2*arity d ≤ height d by unfold height; omega)
    (Nat.cast_le.mp (t.trans l)),l,by unfold factor; linarith only [z,hx]⟩

end
end Ulam.Odd.Construction
