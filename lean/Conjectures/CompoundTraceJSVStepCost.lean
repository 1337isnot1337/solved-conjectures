import Conjectures.CompoundTraceJSVFlipCost

/-! Propose a move, evaluate both weights and compare against a random
word. The bound holds even when a stage has lost balance. -/

namespace CompoundTrace.RandomTape.JSV
open Encoding

variable {n s : ℕ}

def transition (M : Input n) (x : Estimate n) (w : ℕ) (y : State n)
    (u : Label n × Fin (2^s)) : State n × ℕ :=
  let z := proposal u.1 y
  let a := weightNode M x w y
  let b := weightNode M x w z.1
  let p := accept w s (word w u.2.val).bits a.bits b.bits
  (if p.yes then z.1 else y, z.2+a.work+b.work+(w+1)+p.work+1)

def journey (M : Input n) (x : Estimate n) (w : ℕ) :
    (t : ℕ) → State n → (Fin t → Label n × Fin (2^s)) → State n × ℕ
  | 0, y, _ => (y,1)
  | t+1, y, v =>
    let z := transition M x w y (v 0)
    let d := journey M x w t z.1 (fun i => v i.succ)
    (d.1,z.2+d.2)

variable {M : Input n} {x : Estimate n} {h b w : ℕ}
    (hu : ∀ i j, M i j ≤ 2^h)
    (hx : ∀ i j, (x.H i j).num.natAbs.size ≤ b ∧ (x.H i j).den.size ≤ b)
    (hw : s + weightBits n h b + 2 ≤ w)
include hu hx hw

theorem transition_eq (y : State n) (u : Label n × Fin (2^s)) :
    transition M x w y u =
      (Chain.draw flip (weight M x) y u,transitionCost n w) := by
  have hl : weightBits n h b ≤ w := by omega
  simp only [transition,proposal_eq,weightNode_eq hu hx hl,
    accept_eq (weight_bound hu hx y) (weight_bound hu hx (flip u.1 y)) hw u.2,
    decide_eq_true_eq,Chain.draw,transitionCost]

theorem journey_eq (t : ℕ) (y : State n) (v : Fin t → Label n × Fin (2^s)) :
    journey M x w t y v =
      (Chain.run flip (weight M x) t y v,1+t*transitionCost n w) := by
  induction t generalizing y with
  | zero => simp [journey,Chain.run]
  | succ t ih =>
    simp only [journey,Chain.run,transition_eq hu hx hw,ih,Nat.succ_mul]
    congr 1
    omega

end CompoundTrace.RandomTape.JSV
