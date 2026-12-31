import WildThirdCost

/-! # Assigning the three remaining marks -/

namespace WildExchange.Teams.Third

/-- Expose one mark, with the number of choices leading to each new record. -/
def place (p : Record) (i u : ℕ) : List (ℕ × Record) :=
  let old := (List.range p.waiting.length).filterMap fun k =>
    match p.waiting[k]? with
    | none => none
    | some e =>
      if e.j = i then
        some (1,({p with waiting := p.waiting.eraseIdx k} : Record).attach i u e)
      else none
  let fresh := [0,1,2].filterMap fun j =>
    let n := p.edges.get i j
    if n = 0 then none
    else some (if i = j then 2*n else n,
      {p with edges := p.edges.take i j, waiting := ⟨i,u,j⟩ :: p.waiting})
  old ++ fresh

def fill (p : Record) (x y z : ℕ) : List (ℕ × Record) :=
  (place p 0 x).flatMap fun (l,a) =>
    (place a 1 y).flatMap fun (m,b) =>
      (place b 2 z).filterMap fun (n,c) =>
        if c.good then some (l*m*n,c) else none

private def priorMark (p : Record) (i j : ℕ) : Record :=
  {p with edges := p.edges.take i j, waiting := ⟨i,1,j⟩ :: p.waiting}

/-- Indices 0 through 8 give the two partner teams after a root
anchor. The next 27 give three partners without the anchor.
The last three specify the other fixed edge df, cf or de. -/
def leaves (e : Counts) (a : ℕ) : List (ℕ × Record) :=
  if a < 36 then
    let i := a / 9 - 1
    let j := (a / 3) % 3
    let k := a % 3
    let p := if a < 9 then ({edges := e, root := 1} : Record)
      else priorMark {edges := e, waiting := [⟨0,0,0⟩]} 0 i
    let q := priorMark p 1 j
    if (9 ≤ a && e.get 0 i == 0) || (p.edges.get 1 j == 0) || (q.edges.get 2 k == 0)
      then []
    else fill (priorMark q 2 k) 2 2 2
  else if e.bc = 0 then []
  else
    let p : Record := {edges := e.take 1 2, root := 1}
    if a = 36 then fill {p with same := 1} 2 1 1
    else if a = 37 then fill {p with diff := 1, linked := true} 2 2 1
    else fill {p with diff := 1, linked := true} 2 1 2

def prices (l : List (ℕ × Record)) :=
  l.map fun (n,p) => (n,p.adjusted)

/-- Use the g-th largest value as a threshold. The upper bound
will hold for any nonnegative threshold. -/
def threshold (g : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (n,w) :: l => if g ≤ n then w else threshold (g-n) l

private def insertPrice (x : ℕ × ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => [x]
  | y :: ys => if x.2 ≥ y.2 then x :: y :: ys else y :: insertPrice x ys

def level (g : ℕ) (l : List (ℕ × ℕ)) :=
  threshold g (l.foldr insertPrice [])

def over (z : ℕ) (l : List (ℕ × ℕ)) :=
  (l.map fun (n,w) => n * (w-z)).sum

def bound (g : ℕ) (l : List (ℕ × ℕ)) :=
  let z := level g l
  (g*z + over z l + (g*fillings - 1)) / (g*fillings) - 64000

def rate (r s t a : ℕ) :=
  bound (if a < 36 then 669 else 670) (prices (leaves (initial r s t) a))

end WildExchange.Teams.Third
