import Conjectures.CompoundTraceJSVTapeCost
import Conjectures.CompoundTraceJSVStepCost

/-! A complete walk at one temperature. The tape is read as in
`tape_slice`, with four index or copy operations per bit and room
for initialising both directions of the identity matching. -/

namespace CompoundTrace.RandomTape.JSV

variable {n : ℕ}

def measuredWalk (M : Input n) (x : Estimate n) (h b : ℕ) (u : Bits (walkBits n h)) :
    State n × ℕ :=
  let p := precision n (rounds n h)
  let t := Chain.steps (2^labelBits n) (relaxation n) (startBits n h) p
  let z := journey M x (walkWidth n h b) t (origin n)
    (Chain.tape (Equiv.refl (Label n)) (Chain.precision t p) t u)
  (z.1,4*(walkBits n h+1)+2*(n+1)+z.2)

theorem measuredWalk_spec {M : Input n} {x : Estimate n} {h b : ℕ}
    (hu : ∀ i j, M i j ≤ 2^h)
    (hx : ∀ i j, (x.H i j).num.natAbs.size ≤ b ∧ (x.H i j).den.size ≤ b)
    (u : Bits (walkBits n h)) :
    (measuredWalk M x h b u).1 = oneWalk M x h u ∧
    (measuredWalk M x h b u).2 ≤ walkCost n h b := by
  let p := precision n (rounds n h)
  let t := Chain.steps (2^labelBits n) (relaxation n) (startBits n h) p
  have ht : t ≤ walkSteps n h := steps_le n h
  have hw : Chain.precision t p + weightBits n h b + 2 ≤ walkWidth n h b := by
    have hp : p ≤ 2*accuracy n (rounds n h) := precision_le _ _
    have hs : t.size ≤ t := Nat.size_le.mpr Nat.lt_two_pow_self
    unfold Chain.precision walkWidth
    omega
  dsimp only [measuredWalk]
  rw [journey_eq hu hx hw]
  refine ⟨rfl,?_⟩
  dsimp only [walkCost]
  gcongr
  exact walkBits_le n h

end CompoundTrace.RandomTape.JSV
