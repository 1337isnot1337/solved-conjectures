import Conjectures.MooreRootsEntry
import Conjectures.MooreRootsBound

/-! Test the spectrum at the fixed path roots shared by all half-girths
on the progression. The extra linear factor suppresses the opposite
extreme of the spectrum, even without bipartiteness. -/

namespace MooreGap.Cage.Mass
open Finset Roots Real
noncomputable section

def w (i : Fin 256) : ℝ := 257 * weight i

theorem w_pos (i : Fin 256) : 0 < w i := mul_pos (by norm_num) (weight_pos i)

theorem w_eq (i : Fin 256) : 2*w i = 4-alpha i^2 := by
  have e := weight_cos i
  norm_num at e
  unfold w
  linarith

theorem interior (i : Fin 256) : |alpha i| < 2 := by
  have e := w_eq i
  have h := w_pos i
  exact abs_lt.mpr (by constructor <;> nlinarith)

def K (m : ℕ) (a x : ℝ) := ∑ j ∈ range m, p j a * p j x

def test (D : ℝ) (m : ℕ) (i : Fin 256) (x : ℝ) :=
  w i * ((D+x)/(D+alpha i)) * K m (alpha i) x

theorem grid {m : ℕ} (hm : 257 ∣ m+1) (i : Fin 256) :
    p m (alpha i) = 0 := by
  obtain ⟨k,hk⟩ := hm
  apply mul_right_cancel₀ (sine_pos i).ne'
  rw [alpha,p_trig,← Nat.cast_add_one,hk,Nat.cast_mul,Nat.cast_ofNat,mul_comm (257:ℝ),
    mul_assoc,show (257:ℝ) = ((256:ℕ):ℝ)+1 by norm_num,theta_multiple,
    ← mul_assoc,← Nat.cast_mul,sin_nat_mul_pi,zero_mul]

theorem invariant (x : ℝ) (n : ℕ) :
    p n x ^2 + p (n+1) x ^2 - x*p n x*p (n+1) x = 1 := by
  induction n with
  | zero => rw [p_zero,p_one]; ring
  | succ n ih => rw [p_step]; linear_combination ih

theorem square (x : ℝ) (n : ℕ) :
    (4-x^2)*K (n+1) x x = 2*((n:ℝ)+1) + p n x*(2*p n x - x*p (n+1) x) := by
  induction n with
  | zero => simp [K,p_zero,p_one]; ring
  | succ n ih =>
    rw [show K (n+2) x x = K (n+1) x x + p (n+1) x * p (n+1) x from
      sum_range_succ _ _,p_step,Nat.cast_succ]
    linear_combination ih + 2 * invariant x n

end
end MooreGap.Cage.Mass
