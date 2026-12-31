import WildFourthStore

/-!
# A profile of a matching

The marks a,b,c,d,e,f,x are numbered 0,...,6. The last is the
root, the others are on teams 0,0,1,1,2,2 in that order. Endpoints
outside the marks are specified by their team plus seven.
-/

namespace WildExchange.Teams.Fourth

def offset (i j : ℕ) :=
  if i+j = 2 then (if i = j then 3 else 2) else if i+j ≤ 1 then i+j else i+j+1

structure Board where
  edges : ℕ
  waiting : List (ℕ × ℕ) := []
  links : List (ℕ × ℕ) := []

def Board.join (b : Board) (m v : ℕ) : Board :=
  {b with links := (min m v, max m v) :: b.links}

/-- Use an edge both of whose ends were previously unmarked. -/
def Board.openEdge (b : Board) (m t : ℕ) : Board :=
  {b with edges := if m = 6 then b.edges else b.edges - (1 <<< (4*offset (m/2) t))
          waiting := (m,t) :: b.waiting}

/-- Fixed mates are supplied in reciprocal pairs, with the root
edge excluded from the six ordinary counts. -/
def Board.mark (b : Board) (m q : ℕ) : Board :=
  if 7 ≤ q then b.openEdge m (q-7)
  else if q ≤ m then b
  else {(b.join m q) with
    edges := if q = 6 then b.edges else b.edges - (1 <<< (4*offset (m/2) (q/2)))}

abbrev Placed := List (ℕ × Board)

/-- Place one free mark in all possible ways, with multiplicity. -/
def Board.extend (b : Board) (m : ℕ) : Placed :=
  let known := (List.range b.waiting.length).filterMap fun k =>
    match b.waiting[k]? with
    | none => none
    | some (v,t) =>
      if t = m/2 then some (1,({b with waiting := b.waiting.eraseIdx k} : Board).join m v)
      else none
  let other := [0,1,2].filterMap fun t =>
    let n := digit b.edges (offset (m/2) t)
    if n = 0 then none else some (if m/2 = t then n+n else n, b.openEdge m t)
  known ++ other

def Board.place (b : Board) : List ℕ → Placed
  | [] => [(1,b)]
  | m :: ms => (b.extend m).flatMap fun (n,v) =>
    (v.place ms).map fun (a,w) => (a*n,w)

private def package (a b c d e f : ℕ) := a+16*(b+16*(c+16*(d+16*(e+16*f))))

def cycle (e : ℕ) :=
  package (digit e 3) (digit e 4) (digit e 1) (digit e 5) (digit e 2) (digit e 0)

def reflect (e : ℕ) :=
  package (digit e 0) (digit e 2) (digit e 1) (digit e 5) (digit e 4) (digit e 3)

def dim (i r s t : ℕ) :=
  let e := package r (5+t-(r+s)) (5+s-(r+t)) s (6+r-(s+t)) t
  if i = 0 then e else if i = 1 then cycle (cycle e) else cycle e

def Board.force (b : Board) (u : ℕ) :=
  (b.waiting.map fun (i,t) => if (if i = 6 then 2 else i%2) = u then 10^t else 0).sum

/-- Each member of the list is a marked group with its forced slots.
A zero says that a component is closed before the filling starts. -/
def Board.groups (b : Board) :=
  let a := b.force 0
  let c := b.force 1
  let x := b.force 2
  let r := b.links.any fun (i,j) => j == 6 && i%2 == 0
  let s := b.links.any fun (i,j) => j == 6 && i%2 == 1
  let t := b.links.any fun (i,j) => j != 6 && i%2 != j%2
  if t && (r || s) then [a+c+x]
  else if t then [a+c,x]
  else if r then [a+x,c]
  else if s then [a,c+x]
  else [a,c,x]

private def turnSlots (i : ℕ) := i / 10 + 100*(i%10)

private def flipSlots (i : ℕ) := i%10 + 10*(i/100) + 100*(i/10%10)

private def orderedSlots (l : List ℕ) : List ℕ :=
  match l with
  | [x,y] => [min x y,max x y]
  | [x,y,z] =>
    let a := min x (min y z)
    let c := max x (max y z)
    [a,x+y+z-(a+c),c]
  | _ => l

private def name (e : ℕ) (l : List ℕ) :=
  let a := l[0]?.getD 0
  let b := l[1]?.getD 0
  let c := l[2]?.getD 0
  (key e c b a, key e a b c)

/-- Sort marked groups, ignoring their order. Choose the least
cyclic rotation in lexicographic order on the forced counts,
breaking a tie by the unmarked edges. -/
def representative (e : ℕ) (g : List ℕ) :=
  let sorted := orderedSlots
  let l := g.map turnSlots
  let p := name e (sorted g)
  let q := name (cycle e) (sorted l)
  let r := name (cycle (cycle e)) (sorted (l.map turnSlots))
  let t := if p.1 ≤ q.1 then p else q
  if t.1 ≤ r.1 then t.2 else r.2

def Board.code (b : Board) (rev : Bool) :=
  if rev then representative (reflect b.edges) (b.groups.map flipSlots)
  else representative b.edges b.groups

def Board.clear (b : Board) := !(b.groups.contains 0)

end WildExchange.Teams.Fourth
