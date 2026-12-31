import WildTeamsCost

/-!
# Three exceptional colours on teams of eleven

Take the side of each cut missing the root. Digit (u+10v+100w)
records a selection of u, v and w unmarked points from the three
teams. Each digit has 80 bits.
-/

namespace WildExchange.Teams.Third
open Nat

/-- Counts on the unmarked edges, in the order AA, AB, AC, BB, BC, CC. -/
structure Counts where
  aa : ℕ
  ab : ℕ
  ac : ℕ
  bb : ℕ
  bc : ℕ
  cc : ℕ

def Counts.get (z : Counts) (i j : ℕ) : ℕ :=
  match i+j with
  | 0 => z.aa
  | 1 => z.ab
  | 2 => if i = j then z.bb else z.ac
  | 3 => z.bc
  | _ => z.cc

def Counts.take (z : Counts) (i j : ℕ) : Counts :=
  match i+j with
  | 0 => {z with aa := z.aa - 1}
  | 1 => {z with ab := z.ab - 1}
  | 2 => if i = j then {z with bb := z.bb - 1} else {z with ac := z.ac - 1}
  | 3 => {z with bc := z.bc - 1}
  | _ => {z with cc := z.cc - 1}

def valid (r s t : ℕ) : Bool :=
  r+s ≤ 5+t && r+t ≤ 5+s && s+t ≤ 6+r

def initial (r s t : ℕ) : Counts :=
  ⟨r,5+t-(r+s),5+s-(r+t),s,6+r-(s+t),t⟩

private def rolls := [0,1,2,3]

private def summand (i j k : ℕ) :=
  let u := 2*i+k
  let v := 2*j+i
  let w := 2*k+j
  (choose 3 i * choose 3 j * choose 3 k * assign u * assign v * assign w)
    <<< (80*(999 - (u + 10*v + 100*w)))

def weights := (rolls.map fun i => (rolls.map fun j =>
  (rolls.map fun k => summand i j k).sum).sum).sum

/-- Multiply by one factor for each edge with both ends unmarked. -/
def Counts.product (z : Counts) :=
  let bin (d n : ℕ) := (1 + (1 <<< (80*d)))^n
  weights * bin 2 z.aa * bin 11 z.ab * bin 20 z.bb * bin 101 z.ac *
    bin 110 z.bc * bin 200 z.cc

def entry (v x : ℕ) := (v >>> (80*(999-x))) % (2^80)

/-- A marked vertex at home i in seed u (0 denotes the root, 1
and 2 denote the two seeds) with a free partner on team j. -/
structure Leaf where
  i : ℕ
  u : ℕ
  j : ℕ

structure Record where
  edges : Counts
  waiting : List Leaf := []
  root : ℕ := 0
  within : ℕ := 0
  same : ℕ := 0
  diff : ℕ := 0
  linked : Bool := false

def Record.attach (p : Record) (i u : ℕ) (e : Leaf) : Record :=
  if e.u = 0 then {p with root := u}
  else
    let q := {p with linked := p.linked || (u != e.u)}
    if i = e.i then {q with within := q.within+1}
    else if u = e.u then {q with same := q.same+1}
    else {q with diff := q.diff+1}

def Record.forced (p : Record) (u : ℕ) :=
  (p.waiting.map fun e => if e.u = u then 10^e.j else 0).sum

/-- The opposite side consists only of a seed and the root precisely
when the other seed has no edges to either. For the two seeds
together, only unmarked and root edges can obstruct closure. -/
def Record.good (p : Record) : Bool :=
  let a := p.forced 1
  let b := p.forced 2
  Bool.not ((p.root == 1 && !p.linked && a == 0) ||
    (p.root == 2 && !p.linked && b == 0) ||
    (p.root == 0 && a+b == 0))

/-- Count all nonempty closed sides missing the root. -/
def Record.cost (p : Record) :=
  let a := p.forced 1
  let b := p.forced 2
  let v := p.edges.product
  entry v 0 + (if p.root != 1 && !p.linked then entry v a else 0) +
    (if p.root != 2 && !p.linked then entry v b else 0) +
    (if p.root == 0 then entry v (a+b) else 0) - fillings

def Record.discount (p : Record) :=
  (if p.root = 0 then 0 else 12132) + 4951*p.within + 4117*p.diff

def Record.premium (p : Record) := 21252*p.same

/-- A common translation of the adjusted cost keeps arithmetic natural. -/
def Record.adjusted (p : Record) :=
  p.cost * unitCost + (64000 + p.discount) * fillings - p.premium * fillings

end WildExchange.Teams.Third
