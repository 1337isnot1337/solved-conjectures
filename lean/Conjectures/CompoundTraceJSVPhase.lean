import Conjectures.CompoundTraceJSVPolynomial
import Conjectures.CompoundTraceJSVStageCost

/-! A polynomial majorant in the original integer packet length for
one measured stage. Each expression evaluates to the corresponding
cost at the common width used for all stages. -/

namespace CompoundTrace.RandomTape.JSV.Envelope

def bitCount := steps*(rows*rows+(2*R+1+steps))

def walk : Envelope :=
  let n := rows
  let w := (2*R+1+steps)+(n*n*state+n*h+1)+2
  let u := w*(6*w+2)
  let s := u+w+1
  let load := w+1+n*n*s+(w+1+n*s)+u+6*(n*n+n+1)
  let test := 6*w+(w+1)+u+u+(5*w+w+1)+(w+1)+u+5*w+(5*w+w+1)+1
  let transition := 40*(n+1)+load+load+(w+1)+test+1
  4*(bitCount+1)+2*(n+1)+(1+steps*transition)

def reduction (w : Envelope) : Envelope :=
  let d := 2*(w+1)+w*(2*(w+1)+5*w+1+7*w)
  let g := 1+(2*w+1)*((w+1)+5*w+1+d)
  g+d+d

def update : Envelope :=
  let n := rows
  let w := state+extra
  let u := w*(6*w+2)
  let s := u+w+1
  let r := 2*(w+1)
  let m := u+u
  let d := w+1+5*w+1+r+m
  let f := w+1+n*s+(w+1)+6*(n+1)
  let obs := f+(r+f+m)+d+12
  let avg := r+1+N*(obs+(3*u+5*w)+5)+r+d
  let p := r+(r+avg+m+avg+d)+m+reduction w+12
  let q := r+avg+m+avg+d+reduction w+12
  p+n*(n*q)

def phase : Envelope :=
  let a := h+1
  let cell := (5*a+a+1)+3*(a+1)+16
  let matrix := rows*(rows*cell)+1
  let w := state+extra
  let decode := (1+rows*rows)*(2*(w+1)+reduction w+10)
  matrix+matrix+(N*(walk+3*bitCount+8)+1)+update+decode

theorem walk_eq (n b : ℕ) :
    walk.eval n b = walkCost n (height n b) (state.eval n b) := rfl

theorem phase_eq (n b : ℕ) :
    phase.eval n b = stageCost n (height n b) (state.eval n b)
      (walkCost n (height n b) (state.eval n b)) := rfl

end CompoundTrace.RandomTape.JSV.Envelope
