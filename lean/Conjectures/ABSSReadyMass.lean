import Conjectures.ABSSInvariant

/-! Convert tolerances for the original groups to those for the current groups. -/

namespace ABSS
open Finset
open scoped Classical
noncomputable section

variable {B p K ε : ℝ}

theorem Room.quadratic (room : Room B p K ε) : ε ≤ p^2/100000 := by
  have a := mul_le_mul_of_nonneg_left room.pu (sq_nonneg p)
  linarith only [room.small,a]

theorem Room.linear (room : Room B p K ε) : ε ≤ p/100000 := by
  linarith only [room.quadratic,mul_le_mul_of_nonneg_left room.pu room.pp.le]

theorem Room.small_mass (room : Room B p K ε) {t : ℝ} (large : p*B/2 ≤ t) :
    6*ε*B^2 ≤ 1/1000*t^2 := by
  have pos := mul_pos room.pp room.pb
  have big : (p*B/2)^2 ≤ t^2 := by gcongr
  linarith only [big,mul_le_mul_of_nonneg_right room.quadratic (sq_nonneg B),
    mul_nonneg (sq_nonneg p) (sq_nonneg B)]

namespace Window

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V} {S : State G}
  {B d Q p K ε : ℝ}

variable (a : Window S B d Q p K ε) (room : Room B p K ε)

include a room

theorem mass (b : Bool) (x : V) : p*B/2 ≤ ((S.part b (G.g x)).card:ℝ) := by
  have h := (abs_le.mp (a.size (G.g x) b)).1
  linarith only [h,mul_le_mul_of_nonneg_right room.linear room.pb.le,
    mul_le_mul_of_nonneg_left (a.sh.large x) room.pp.le,mul_pos room.pp room.pb]

theorem line_pos (b : Bool) (x : V) : 0 < ((S.line b x).card:ℝ) :=
  lt_of_lt_of_le (half_pos (mul_pos room.pp room.pb)) (a.mass room (!b) x)

end Window

end
end ABSS
