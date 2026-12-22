import Conjectures.CompoundTraceAssignWork

/-! A common polynomial bound for the two decisions on the assignment. -/

namespace CompoundTrace.AssignmentSolver
open RandomTape

noncomputable def costPolynomial : Polynomial ℕ :=
  let m := Polynomial.X (R := ℕ)
  let n := 2*m
  let w := n+1
  let a := 6*m+1+(16*w+4)+2*w+7
  let c := 1+m*(a+1)
  let t := 1+m*(c+3+1)+c+1
  let r := t+6*m+10+m*(6*w+6*w+7)
  let e := 1+m*(2+1)+1+(2*m*m+3*m+4)+(1+m*r)
  let b := m+1
  m*(2*w+3)+(1+2*m*e)+m*(6*m+1+1)+(b+m*(6*b)+5*b+5*b+2*b+1)

theorem cost_eval (m : ℕ) : costPolynomial.eval m = cost m m := by
  simp only [costPolynomial,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_one,
    Polynomial.eval_X,Polynomial.eval_ofNat]
  rfl

theorem cost_bound {I : Type} [Fintype I] [LinearOrder I] {Q : I → I → ℚ}
    (hq : ∀ i j, 0 ≤ Q i j) (k : Degree I) (ε δ : ℚ) :
    (decideFlags Q k).work ≤ costPolynomial.eval (parameter Q ε δ) := by
  rw [cost_eval]
  exact (decide_spec hq k).2.2.trans (cost_mono (by unfold parameter; omega)
    (by unfold parameter; omega))

end CompoundTrace.AssignmentSolver
