import Conjectures.CompoundTraceJSVCost

/-! Keep both directions of a matching in arrays. Materializing the
proposed matching avoids a chain of unevaluated transpositions. -/

namespace CompoundTrace.RandomTape.JSV

variable {n : ℕ}

def copyMatching (σ : Matching n) : Matching n :=
  let a := Vector.ofFn fun i : Fin n => σ i
  let b := Vector.ofFn fun i : Fin n => σ.symm i
  { toFun := fun i => a[i.val]
    invFun := fun i => b[i.val]
    left_inv := by intro i; simp [a,b]
    right_inv := by intro i; simp [a,b] }

theorem copyMatching_eq (σ : Matching n) : copyMatching σ = σ := by
  ext i
  simp [copyMatching]

/-- Index arithmetic, indexed access and comparisons take one step.
A flip examines two indices. For each of the 2n array entries allow
twenty operations for the old lookup, the swap tests and the write.
The remaining forty cover the label split, tests and tag update. -/
def proposal (j : Label n) (s : State n) : State n × ℕ :=
  let y := flip j s
  ((y.1,copyMatching y.2),2*n*20+40)

theorem proposal_eq (j : Label n) (s : State n) : proposal j s = (flip j s,flipCost n) := by
  simp [proposal,copyMatching_eq,flipCost]
  omega

end CompoundTrace.RandomTape.JSV
