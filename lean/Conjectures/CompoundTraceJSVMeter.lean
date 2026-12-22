import Conjectures.CompoundTraceJSVInitialize
import Conjectures.CompoundTraceJSVStageCost

/-!
# Running all temperature stages with measured binary arithmetic

Use the maximum width for every stage. Each stage reads its own
block by indexing the original tape directly. This also accounts
for splitting the tape independently of the measured walk charges.
-/

namespace CompoundTrace.RandomTape.JSV

variable {n : ℕ}

def phaseWidth (n h : ℕ) := stateBits n h (rounds n h)

def phaseLimit (n h : ℕ) :=
  let w := phaseWidth n h
  stageCost n h w (walkCost n h w)

def blockLimit (n h : ℕ) := draws n (rounds n h) * bitLimit n h

def runCost (n h t : ℕ) :=
  setupEstimateCost n + t * (phaseLimit n h + 6*(blockLimit n h+1))

def pricedRun (M : Input n) (h : ℕ) (u : Fin (rounds n h) → Bits (batchBits n h)) :
    (t : ℕ) → t ≤ rounds n h → Estimate n × ℕ
  | 0, _ => setupEstimate n
  | t+1, ht =>
    let p := pricedRun M h u t (Nat.le_of_succ_le ht)
    let s := pricedStage M h (phaseWidth n h) t p.1 (u ⟨t,ht⟩)
    (s.1,p.2 + (s.2 + 6*(batchBits n h+1)))

theorem pricedRun_spec {M : Input n} {h : ℕ} (hu : ∀ i j, M i j ≤ 2^h)
    (u : Fin (rounds n h) → Bits (batchBits n h)) (t : ℕ) (ht : t ≤ rounds n h) :
    (pricedRun M h u t ht).1 =
      Adaptive.run (stage M h) (first n) t (fun j => u (Fin.castLE ht j)) ∧
    (pricedRun M h u t ht).2 ≤ runCost n h t := by
  induction t with
  | zero => simp [pricedRun,setupEstimate_eq,Adaptive.run,runCost]
  | succ t ih =>
    let e := Nat.le_of_succ_le ht
    let v := fun j => u (Fin.castLE e j)
    obtain ⟨eq,work⟩ := ih e
    have good := (run_fits M h t v).enlarge (stateBits_le e)
    have nn := run_nonnegative M h t v
    obtain ⟨out,bound⟩ := pricedStage_spec hu good nn t (u ⟨t,ht⟩)
    simp only [pricedRun,eq,Adaptive.run]
    refine ⟨out,?_⟩
    have tape : batchBits n h ≤ blockLimit n h := Nat.mul_le_mul_left _ (walkBits_le _ _)
    have k : runCost n h (t+1) = runCost n h t + (phaseLimit n h + 6*(blockLimit n h+1)) := by
      unfold runCost; rw [Nat.succ_mul]; omega
    rw [k]
    exact Nat.add_le_add work (Nat.add_le_add bound (Nat.mul_le_mul_left 6 (Nat.succ_le_succ tape)))

def pricedSimulation (M : Input n) (h : ℕ) (u : Bits (tapeBits n h)) :=
  pricedRun M h (Chain.splitBits (rounds n h) (batchBits n h) u) (rounds n h) le_rfl

theorem pricedSimulation_spec {M : Input n} {h : ℕ} (hu : ∀ i j, M i j ≤ 2^h)
    (u : Bits (tapeBits n h)) :
    (pricedSimulation M h u).1 = simulate M h u ∧
      (pricedSimulation M h u).2 ≤ runCost n h (rounds n h) :=
  pricedRun_spec hu (Chain.splitBits (rounds n h) (batchBits n h) u) _ le_rfl

end CompoundTrace.RandomTape.JSV
