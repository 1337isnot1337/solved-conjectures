import Conjectures.ABSSDriftGroups
import Conjectures.ABSSGramFinal

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

namespace Round
variable {S : State G} (A : Round S)

theorem shrink : 0 ≤ 1-A.θ := sub_nonneg.mpr A.small

theorem third : 0 ≤ 1-3*A.θ := by linarith [A.th,A.tiny]

theorem update_size {γ p ε : ℝ} {ω : V → Option V}
    (w : Window S A.B A.d A.Q p A.K ε) (room : Room A.B p A.K ε)
    (h : A.Good γ ω) (small : A.delta^2 ≤ γ) (t : V) (b : Bool) :
    |(((A.update ω).part b t).card:ℝ) - ((1-A.θ)*p)*(G.group t).card| ≤
      (ε + A.err γ)*A.B := by
  have u := abs_le.mp (A.part_drift h small t b)
  have v := abs_le.mp (w.size t b)
  have hi := mul_le_mul_of_nonneg_left v.2 A.shrink
  have lo := mul_le_mul_of_nonneg_left v.1 A.shrink
  have r := mul_nonneg A.ht.le (mul_nonneg room.ne room.pb.le)
  exact abs_le.mpr ⟨by linarith only [u.1,lo,r], by linarith only [u.2,hi,r]⟩

theorem step_max {D p ε γ : ℝ} (n : 0 ≤ ε) (nd : 0 ≤ D) {x y : ℝ}
    (prev : x ≤ (p+ε)*D) (drift : y ≤ (1-A.θ)*x + A.err γ*D) :
    y ≤ ((1-A.θ)*p+(ε+A.err γ))*D := by
  linarith only [mul_le_mul_of_nonneg_left prev A.shrink,drift,
    mul_nonneg A.ht.le (mul_nonneg n nd)]

theorem update_score {γ p ε : ℝ} {ω : V → Option V}
    (w : Window S A.B A.d A.Q p A.K ε) (room : Room A.B p A.K ε)
    (h : A.Good γ ω) (small : A.delta^2 ≤ γ)
    (d1 : 1 ≤ A.d) (o : 2*A.θ*A.H ≤ γ*A.d^(0.25:ℝ))
    {b : Bool} {x : V} (hx : x ∈ S.live b) :
    (A.update ω).score b x ≤
      (2*((1-A.θ)*p)^3+(ε+A.err γ))*(A.B*A.d*A.Q) := by
  have up := mul_le_mul_of_nonneg_left (w.score b x hx) A.third
  have f : 0 ≤ A.B*A.d*A.Q := mul_nonneg (mul_nonneg room.pb.le A.sh.d0) A.sh.q0
  have pos := mul_nonneg (sq_nonneg A.θ) (sub_nonneg.mpr
    (le_trans A.small (by norm_num : (1:ℝ) ≤ 3)))
  have xtra := mul_nonneg pos (mul_nonneg (pow_nonneg room.pp.le 3) f)
  linarith only [A.drift_pair h small room.pb d1 o hx,up,xtra,mul_nonneg A.ht.le (mul_nonneg room.ne f)]

end Round

end
end ABSS
