import Conjectures.CompoundTraceJSVTables
import Conjectures.CompoundTraceJSVWalkCost

/-! Computing a full stage on any tape. Store both temperature matrices,
the sample batch and the decoded hole table in arrays. For each walk
the counter includes the offset calculation for addressing its block. -/

namespace CompoundTrace.RandomTape.JSV
open CompoundTrace.RandomTape.Binary Finset Measure

def stageCost (n h b bound : ℕ) :=
  let N := draws n (rounds n h)
  matrixCost n h + matrixCost n h + (N*(bound+3*bitLimit n h+8)+1) +
    advanceCost n h N b + decodeCost n (b+extraBits n h N)

namespace Measure

abbrev Walker (n h : ℕ) := Input n → Estimate n → Bits (walkBits n h) → State n × ℕ

variable {n h b : ℕ} {M : Input n} {x : Estimate n}

theorem split_index {N k : ℕ} (u : Bits (N*k)) (i : Fin N) (j : Fin k) :
    Chain.splitBits N k u i j = u (finProdFinEquiv (i,j)) := rfl

def sampleTable (walker : Walker n h) (M : Input n) (x : Estimate n)
    (u : Bits (batchBits n h)) : (Fin (draws n (rounds n h)) → State n) × ℕ :=
  let a := Vector.ofFn (fun i : Fin (draws n (rounds n h)) =>
    walker M x (Chain.splitBits _ _ u i))
  (fun i => a[i.val].1,
    (∑ i : Fin (draws n (rounds n h)), (a[i.val].2+3*walkBits n h+8))+1)

theorem sampleTable_spec (walker : Walker n h) (bound : ℕ)
    (hw : ∀ u, (walker M x u).1 = oneWalk M x h u ∧ (walker M x u).2 ≤ bound)
    (u : Bits (batchBits n h)) :
    (sampleTable walker M x u).1 = batch M x h u ∧
    (sampleTable walker M x u).2 ≤ draws n (rounds n h)*(bound+3*bitLimit n h+8)+1 := by
  simp only [sampleTable,Vector.getElem_ofFn]
  constructor
  · funext i
    exact (hw _).1
  refine Nat.add_le_add_right ?_ 1
  refine (sum_le_sum (s:=univ) (g:=fun _ => bound+3*bitLimit n h+8) fun i _ => ?_).trans_eq ?_
  · exact Nat.add_le_add_right (Nat.add_le_add
      (hw (Chain.splitBits _ _ u i)).2 (Nat.mul_le_mul_left 3 (walkBits_le n h))) 8
  simp

def measuredStage (walker : Walker n h) (M : Input n) (b t : ℕ) (x : Estimate n)
    (u : Bits (batchBits n h)) : Table n × ℕ :=
  let a := matrix M h t
  let d := matrix M h (t+1)
  let v := sampleTable walker a.1 x u
  let r := advance h b a.1 d.1 x v.1
  (r,a.2+d.2+v.2+r.work+decodeCost n (b+extraBits n h (draws n (rounds n h))))

theorem stage_spec (walker : Walker n h) (bound : ℕ)
    (hw : ∀ A, (∀ i j, A i j ≤ 2^h) → ∀ u,
      (walker A x u).1 = oneWalk A x h u ∧ (walker A x u).2 ≤ bound)
    (hu : ∀ i j, M i j ≤ 2^h) (hx : x.Fits b) (hp : x.Nonnegative)
    (t : ℕ) (u : Bits (batchBits n h)) :
    let r := measuredStage walker M b t x u
    let y := stage M h t x u
    let w := b + extraBits n h (draws n (rounds n h))
    Canonical w r.1.P.out y.P ∧ (∀ i j, Canonical w (r.1.cell i j).out (y.H i j)) ∧
      r.2 ≤ stageCost n h b bound := by
  have hm := atTime_le M h t
  have hn := atTime_le M h (t+1)
  obtain ⟨samples,cost⟩ := sampleTable_spec walker bound (hw _ hm) u
  obtain ⟨p,q,r⟩ := advance_spec hm hn hx hp (batch (atTime M h t) x h u)
  simp only [measuredStage,matrix_eq hu,samples,stageCost,stage]
  exact ⟨p,q,Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl cost) r) le_rfl⟩

theorem stage_read (walker : Walker n h) (bound : ℕ)
    (hw : ∀ A, (∀ i j, A i j ≤ 2^h) → ∀ u,
      (walker A x u).1 = oneWalk A x h u ∧ (walker A x u).2 ≤ bound)
    (hu : ∀ i j, M i j ≤ 2^h) (hx : x.Fits b) (hp : x.Nonnegative)
    (t : ℕ) (u : Bits (batchBits n h)) :
    let r := measuredStage walker M b t x u
    r.1.read = stage M h t x u ∧ r.2 ≤ stageCost n h b bound := by
  obtain ⟨p,q,r⟩ := stage_spec walker bound hw hu hx hp t u
  exact ⟨Table.read_eq (hp.advance _ _ _) p q,r⟩

end Measure

variable {n h b : ℕ} {M : Input n} {x : Estimate n}

def pricedStage (M : Input n) (h b t : ℕ) (x : Estimate n) (u : Bits (batchBits n h)) :
    Estimate n × ℕ :=
  let r := measuredStage (fun A y => measuredWalk A y h b) M b t x u
  (r.1.read,r.2)

theorem pricedStage_spec (hu : ∀ i j, M i j ≤ 2^h) (hx : x.Fits b)
    (hp : x.Nonnegative) (t : ℕ) (u : Bits (batchBits n h)) :
    (pricedStage M h b t x u).1 = stage M h t x u ∧
      (pricedStage M h b t x u).2 ≤ stageCost n h b (walkCost n h b) :=
  stage_read (fun A y => measuredWalk A y h b) (walkCost n h b)
    (fun _ ha v => measuredWalk_spec ha hx.2 v) hu hx hp t u

end CompoundTrace.RandomTape.JSV
