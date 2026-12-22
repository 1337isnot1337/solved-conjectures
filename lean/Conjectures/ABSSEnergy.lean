import Conjectures.ABSSWindow

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

namespace Round
variable {S : State G} (A : Round S)

open Real

theorem debit {p ε : ℝ} (w : Window S A.B A.d A.Q p A.K ε)
    (room : Room A.B p A.K ε) (m : A.m = p*A.B/2)
    (slack : 256*A.d*A.Q ≤ A.B*log A.K/1000) {b : Bool} {x : V} (hx : x ∈ S.live b) :
    32*A.θ/(log A.K*A.m)*S.score b x ≤ A.θ*p^2*A.B/1000 := by
  have pk := zero_lt_one.trans_le A.kh
  have pp := room.pp
  have pb := room.pb
  have cap : S.score b x ≤ 4*p^3*(A.B*A.d*A.Q) :=
    (w.score b x hx).trans (mul_le_mul_of_nonneg_right (by linarith [room.small,pow_pos pp 3])
      (mul_nonneg (mul_nonneg pb.le A.sh.d0) A.sh.q0))
  apply le_trans (mul_le_mul_of_nonneg_left cap (div_nonneg
    (mul_nonneg (by norm_num) A.ht.le) (mul_pos pk A.pm).le))
  rw [m]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left slack A.ht.le]

theorem update_energy {p ε γ : ℝ} {ω : V → Option V}
    (w : Window S A.B A.d A.Q p A.K ε) (room : Room A.B p A.K ε)
    (m : A.m = p*A.B/2) (slack : 256*A.d*A.Q ≤ A.B*log A.K/1000)
    (h : A.Good γ ω) (small : A.delta^2 ≤ γ) {b : Bool} {x : V} (hx : x ∈ S.live b) :
    (1-A.θ)*p*(G.group (G.g x)).card -
      ((1-A.θ)*p*(1-(1-A.θ)*p)/100+(ε+A.err γ))*A.B ≤ (A.update ω).energy A.K b x := by
  have pay := A.debit w room m slack hx
  have old := mul_le_mul_of_nonneg_left (w.energy b x hx) A.shrink
  have p1 := mul_nonneg A.ht.le (mul_nonneg room.ne room.pb.le)
  have u : 0 ≤ 9-10*A.θ := by linarith [A.th,A.tiny]
  have p2 := mul_nonneg u (mul_nonneg A.ht.le (mul_nonneg (sq_nonneg p) room.pb.le))
  linarith only [pay,old,p1,p2,A.drift_line h small hx]

end Round

end
end ABSS
