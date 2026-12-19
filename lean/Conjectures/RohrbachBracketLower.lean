import Conjectures.RohrbachBracket

namespace Rohrbach
open Finset
noncomputable section

open Filter
open scoped ENNReal Topology Classical

variable {n m k t s j i z d h q r Q K N : ℕ} {C L c a b δ : ℝ}
  {u v w : ℕ → ℝ} {A B : Finset ℤ}

def unitMark (n : ℕ) := 1 / Real.sqrt n

theorem mark_pos (n : ℕ) : 0 ≤ unitMark n := by unfold unitMark;positivity

theorem mark_sq (n : ℕ) : unitMark n ^ 2 = 1/(n:ℝ) := by
  rw [unitMark,div_pow,Real.sq_sqrt (by positivity),one_pow]

theorem atom_pos (hu : ∀ i, 0 ≤ u i) (ha : 0 ≤ a) (i : ℕ) : 0 ≤ atom a u i := by
  have := hu i
  unfold atom
  split <;> positivity

/-- Fill the missing interval by one atom and one augmented cell.
No integral involving the square root singularity is needed. -/
theorem Fits.profile (h : Fits n w c) (hn : 0 < n) :
    Profile n (unitMark n) (atom (unitMark n) w) (c/n) := by
  have hp := mark_pos n
  have ha := atom_pos h.pos hp
  have hl : ∀ i < n, c/n ≤ square (atom (unitMark n) w) i := by
    intro i hi
    have he := h.bound i hi
    rw [mul_comm,← div_le_iff₀ (by positivity : 0 < (n:ℝ))] at he
    exact he.trans (square_mono h.pos (fun i => by
      unfold atom
      split <;> linarith) i)
  refine ⟨hn,hp,ha,fun i hi => ?_,fun i hi =>
    (hl i hi).trans (le_add_of_nonneg_left (mul_nonneg (by positivity) (ha _)))⟩
  by_cases he : i = 0
  · subst i
    have hu := div_le_div_of_nonneg_right (h.one hn) (Nat.cast_nonneg (α:=ℝ) n)
    rw [prev,range_zero,sum_empty,add_zero,atom,ite_eq_left rfl]
    nlinarith [mark_sq n,mul_nonneg hp (h.pos 0)]
  have hx := hl (i-1) (by omega)
  rw [square,show i-1+1=i by omega] at hx
  exact hx.trans (le_add_of_nonneg_left (mul_nonneg (by positivity) (ha _)))

theorem bracket_lower (hc : Limit C) (hr : Recovery C) (hn : 0 < n) :
    peak n / (1+2/Real.sqrt n)^2 ≤ 2/C := by
  have hp : 0 < C := zero_lt_one.trans_le hc.one_le
  rw [div_le_iff₀ (by positivity : 0 < (1+2/Real.sqrt n)^2)]
  apply csSup_le (levels_nonempty n)
  rintro b ⟨w,h⟩
  by_cases hb : 0 < b
  · have hu := hr.upper (h.profile hn).grids (by positivity)
    rw [mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0),total_atom _ _ hn] at hu
    have hm := mark_pos n
    have ht : 0 ≤ total n w := sum_nonneg fun i _ => h.pos _
    rw [div_mul_eq_mul_div,le_div_iff₀ hp,mul_comm b]
    apply hu.trans
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    apply pow_le_pow_left₀ (by positivity)
    unfold unitMark
    rw [show (2:ℝ)/Real.sqrt n = 1 / Real.sqrt n + 1 / Real.sqrt n by ring]
    linarith [h.mass]
  exact (le_of_not_gt hb).trans (by positivity)

end
end Rohrbach
