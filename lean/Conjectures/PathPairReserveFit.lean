import Conjectures.PathPairProduct
import Conjectures.PathPairPortChoice

namespace PathPair
open Finset Function SimpleGraph
open scoped Classical
noncomputable section

variable {I V W : Type} {G H : SimpleGraph V} {x y a c : I → V}

namespace Reserve
open Filter Real
variable {u ε δ : ℝ} {n k h d Q m W : ℕ}

theorem fit (pos : 0 < u) (small : u ≤ 1) (mLow : u*D n ≤ 2*m) (dUp : (d:ℝ) ≤ 2*D n)
    (wUp : 100*(W:ℝ) ≤ u*n) :
    7*(2*W+2*d*(W/m)) ≤ n := by
  have q : (m:ℝ)*↑(W/m : ℕ) ≤ W := by exact_mod_cast Nat.mul_div_le W m
  have x : u*d ≤ 4*(m:ℝ) := by linarith only [mLow,mul_le_mul_of_nonneg_left dUp pos.le]
  have y := mul_le_mul_of_nonneg_right x (Nat.cast_nonneg (W/m))
  have z : u*(7*(2*W+2*(d:ℝ)*↑(W/m : ℕ))) ≤ u*n := by
    linarith only [y,q,wUp,mul_le_mul_of_nonneg_right small (Nat.cast_nonneg W),
      Nat.cast_nonneg (α:=ℝ) W]
  exact_mod_cast le_of_mul_le_mul_left z pos

theorem degree (pos : 0 < u) (small : 8*u ≤ ε) (big : 1 ≤ u*D n)
    (budget : 14*(↑(h+2 : ℕ)+(cap h:ℝ)) ≤ u*D n) (hi : (Q:ℝ) ≤ u*D n+1) :
    (↑(2*Q+14*((h+2)+cap h):ℕ):ℝ) ≤ ε*D n := by
  have p := pos_of_mul_pos_right (zero_lt_one.trans_le big) pos.le
  push_cast at budget ⊢
  linarith only [budget,hi,big,mul_le_mul_of_nonneg_right small p.le]

theorem threshold {z t a : ℝ} (p : 0 < z) (ht : 0 < t) (hi : 1/t ≤ z^a) :
    z^(1-a) ≤ t*z := by
  rw [rpow_sub p,rpow_one,div_le_iff₀ (by positivity)]
  rw [div_le_iff₀ ht] at hi
  linarith only [mul_le_mul_of_nonneg_right hi p.le]

end Reserve

end
end PathPair
