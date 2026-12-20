import Conjectures.CompoundTraceJSVResponse
import Conjectures.CompoundTraceJSVPhase

/-! # A single polynomial allowance for the sampler -/

namespace CompoundTrace.RandomTape.JSV
namespace Envelope

def setup : Envelope :=
  let w := rows*rows+1
  let step := w*(6*w+2)+w+1
  w+1+rows*step+(w+1)+4*(rows+1)+8

def run : Envelope := setup + T*(phase+6*(N*bitCount+1))

def matrix : Envelope := 1+rows*(rows*(8*length+3*scale+digits+26))

def finish : Envelope :=
  let w := reply+2
  let r := 2*(w+1)
  let m := w*(6*w+2)+w*(6*w+2)
  r+r+m+r+(m+5*w)+1+(reduction w+r)

def emit : Envelope := 2*(reply+2+1)+reduction (reply+2)+10

def charged := matrix + run + finish + emit

theorem charged_eq (n b : ℕ) : charged.eval n b = responseCost n b := rfl

def combined := random + reply + charged

theorem combined_bound (n b : ℕ) :
    budget n b + outputBits n b + responseCost n b ≤
      combined.A * (packet n b+1)^combined.d := by
  refine le_trans ?_ (combined.bound n b)
  exact Nat.add_le_add (Nat.add_le_add (random_eval _ _) (reply_eval _ _).le)
    (charged_eq _ _).ge

end Envelope

def coefficient := Envelope.combined.A + 16
def exponent := Envelope.combined.d + 1
def capacity (m : ℕ) := coefficient * (m+1)^exponent

private theorem room (A d m : ℕ) :
    A*(m+1)^d + Decode.headerCost m + 1 ≤ (A+16)*(m+1)^(d+1) := by
  rw [add_mul,pow_succ]
  have x := Nat.le_mul_of_pos_right (A*(m+1)^d) (Nat.succ_pos m)
  have y := Nat.le_mul_of_pos_left (m+1) (by positivity : 0 < (m+1)^d)
  rw [mul_assoc] at x
  change A*(m+1)^d ≤ A*((m+1)^d*(m+1)) at x
  unfold Decode.headerCost
  omega

theorem header_room (m : ℕ) : Decode.headerCost m + 1 ≤ capacity m := by
  refine le_trans ?_ (room Envelope.combined.A Envelope.combined.d m)
  exact Nat.succ_le_succ (Nat.le_add_left _ _)

theorem capacity_bound (n b : ℕ) :
    budget n b + outputBits n b + responseCost n b + Decode.headerCost (packet n b) + 1 ≤
      capacity (packet n b) :=
  le_trans (Nat.succ_le_succ (Nat.add_le_add_right (Envelope.combined_bound n b) _))
    (room _ _ _)

end CompoundTrace.RandomTape.JSV
