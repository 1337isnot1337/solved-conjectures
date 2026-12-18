module

public import Conjectures.MajorityTournament.Walk
public import Conjectures.MajorityTournament.CostData

/-!
# Dynamic program for the weighted triples

A state (g,q) with g wins and statistic q occupies field 136*g+q.
In the initial state only field zero carries the marker. For each pattern
of wins in the next triple, remove states failing one of the three prefix
constraints, shift the survivors and add the prize. Taking fieldwise maxima
then dominates every feasible walk.

The final check pairs a state of the shorter walk with all states on the
other side in a single packed comparison. The cost table is closed upwards
over possible numbers of wins in the omitted triples.
-/

@[expose] public section

namespace MajorityTournament.Charge
open Lane

def ix (g q : ℕ) := 136*g+q
def span (t : ℕ) := 413*t+1
def mark := 33554432

def gate (x c : ℕ) (tie left : Bool) (t : ℕ) (p : Pattern) (a : ℕ) : ℕ :=
  if left then
    let w := if x%3 = 2 then c else x%3
    let l := x%3 + 3*t + (if tie then 0 else 1)
    let u := (l+2)/2 - (w+p.p2.toNat)
    let v := (l+3)/2 - (w+p.p2.toNat+p.p1.toNat)
    let z := (l+4)/2 - (w+p.k)
    upper a (136*max u (max v z))
  else
    let w := if x%3 = 0 then c else 0
    let l := 2 - x%3 + 3*t
    let u := (l+1)/2 + 1 - (w+p.p0.toNat)
    let v := (l+2)/2 + 1 - (w+p.p0.toNat+p.p1.toNat)
    let z := (l+3)/2 + 1 - (w+p.k)
    lower a (136*min u (min v z))

def optionValue (W : ℕ → ℕ → ℕ) (x c : ℕ) (tie left : Bool) (n t a : ℕ)
    (p : Pattern) :=
  shift n (gate x c tie left t p a) (ix p.k p.q) +
    rep n (p.price W x (block x left t))

def merge (n : ℕ) (f : Bool → ℕ) := vmax n (f false) (f true)

def best (n : ℕ) (f : Pattern → ℕ) :=
  merge n fun r => merge n fun s => merge n fun t => f ⟨r,s,t⟩

def dp (W : ℕ → ℕ → ℕ) (x c : ℕ) (tie left : Bool) (n : ℕ) : ℕ → ℕ
  | 0 => mark
  | t+1 =>
    let a := dp W x c tie left n t
    best n (optionValue W x c tie left n t a)

def side (W : ℕ → ℕ → ℕ) (x c : ℕ) (tie left : Bool) :=
  dp W x c tie left (span (steps x left)) (steps x left)

def cons (v a : ℕ) := v + (a <<< (32*136))

def stack (T : ℕ → ℕ → ℕ → ℕ) (x c : ℕ) (tie : Bool) : ℕ → ℕ
  | 0 => 0
  | t+1 =>
    let a := stack T x c tie t
    let g := 81-t
    let v := early c g + rep 136 (offsetCharge T x (g+c) tie)
    cons (vmax 136 v (lower a 136)) a

def pairs (n m a b h u : ℕ) : Bool :=
  all n fun i =>
    let v := digit a i
    if v < mark then true else
      leAll m (sub m h i + b + rep m v) (rep m (2*mark + 1000000 + u))

def verify (W : ℕ → ℕ → ℕ) (T : ℕ → ℕ → ℕ → ℕ) (x c : ℕ)
    (tie : Bool) (u : ℕ) : Bool :=
  let l := span (steps x true)
  let r := span (steps x false)
  let a := side W x c tie true
  let b := side W x c tie false
  let h := stack T x c tie 82
  u < 10000000 &&
    if l ≤ r then pairs l r a b h u else pairs r l b a h u

end MajorityTournament.Charge
