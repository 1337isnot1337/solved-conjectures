import Conjectures.ErdosFaudreeOrdmanFiveScores

/-!
# Integer grid for the five-cover rectangle bounds

The grid coordinates are integers, while the covered points
range over full real intervals. These lemmas bound the errors
from upward and downward division on this grid.
-/

namespace ErdosFaudreeOrdmanRectangle.Five.Grid

def Q : ℕ := 3000000000

def up (n d : ℕ) := (n+d-1)/d

theorem q_pos : (0:ℝ) < Q := by norm_num [Q]

theorem q_ne : (Q:ℝ) ≠ 0 := q_pos.ne'

theorem cast_div_le (n d : ℕ) : ((n/d:ℕ):ℝ)*d ≤ (n:ℝ) := by
  exact_mod_cast Nat.div_mul_le_self n d

theorem cast_div_lt (n d : ℕ) (hd : 0 < d) : (n:ℝ) < (((n/d:ℕ):ℝ)+1)*d := by
  exact_mod_cast Nat.lt_mul_div_succ n hd |>.trans_eq (Nat.mul_comm d _)

theorem up_ge (n d : ℕ) (hd : 0 < d) : (n:ℝ) ≤ (up n d:ℝ)*d := by
  have h := Nat.lt_mul_div_succ (n+d-1) hd
  rw [Nat.mul_comm,Nat.add_mul,one_mul] at h
  have h' : n ≤ up n d*d := by unfold up; omega
  exact_mod_cast h'

theorem up_lt (n d : ℕ) (hd : 0 < d) : ((up n d:ℝ)-1)*d < (n:ℝ) := by
  have h := Nat.div_mul_le_self (n+d-1) d
  have h' : up n d*d < n+d := by unfold up; omega
  have e : (up n d:ℝ)*d < (n:ℝ)+d := by exact_mod_cast h'
  linarith

theorem up_bounds (n d : ℕ) (hd : 0 < d) :
    (up n d:ℝ) - 1 ≤ (n:ℝ)/d ∧ (n:ℝ)/d ≤ up n d := by
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  exact ⟨(le_div_iff₀ hp).mpr (up_lt n d hd).le,(div_le_iff₀ hp).mpr (up_ge n d hd)⟩

theorem up_mono {x : ℝ} {n d : ℕ} (hd : 0 < d) (h : x*d ≤ (n:ℝ)) : x ≤ up n d :=
  le_of_mul_le_mul_right (h.trans (up_ge n d hd)) (by exact_mod_cast hd : (0:ℝ) < d)

theorem lower_mono {x : ℝ} {n d : ℕ} (hd : 0 < d) (h : (n:ℝ) ≤ x*d) :
    ((n/d:ℕ):ℝ) ≤ x :=
  le_of_mul_le_mul_right ((cast_div_le n d).trans h) (by exact_mod_cast hd : (0:ℝ) < d)

end ErdosFaudreeOrdmanRectangle.Five.Grid
