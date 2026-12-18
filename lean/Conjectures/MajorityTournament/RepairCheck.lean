module

public import Conjectures.MajorityTournament.RepairMask

/-!
# Local repair certificates

The displayed rows have tiers 0, 1, 2, 3 for a serious violation, a
unit violation, a tight vertex and a vertex of slack one, respectively.
A tag is three times the tier plus the old colour. An assignment is a
natural number whose base-three digit at a row index is its new colour.
-/

@[expose] public section

namespace MajorityTournament.Repair

def tint (i : ℕ) : Color := ⟨i % 3, Nat.mod_lt _ (by decide)⟩

structure Row where
  idx : ℕ
  old : Color
  tier : ℕ

def rows (tags : List ℕ) : List Row :=
  tags.zipIdx.map fun (t,i) => ⟨i, tint t, t / 3⟩

def paint (a : ℕ) (x : Row) : Color := tint (a / 3^x.idx)

def weight (t : ℕ) : ℕ := if t < 3 then 8 else if t < 6 then 5 else 2

def baseWeight (t : ℕ) : ℕ := if t < 9 then weight t else 0

def allowDouble (tags : List ℕ) : Bool := decide (16 ≤ (tags.map baseWeight).sum)

/-- A displayed board with a table of guaranteed wins. Every set bit for
`arc x y` is a win. An unset bit may also stand for unknown information.
At `sure x j` the old count for `j` meets the quota at `x`. At `near x`
every alternative old count exceeds the quota by at most one. -/
structure Board where
  cells : List Row
  top : ℕ
  arc : Row → Row → ℕ
  sure : Row → Color → Bool
  near : Row → Bool

def diff (x : Row) (p q : Row → Bool) (y : Row) : Bool :=
  y.idx != x.idx && p y && !(q y)

/-- Require as many wins in `p` as in `q` after credit minus debit.
Cancel the intersection and count incoming wins on the negative side. -/
def fit (b : Board) (x : Row) (p q : Row → Bool) (debit credit : ℕ) : ℕ :=
  let pos := b.cells.filter (diff x p q)
  let neg := b.cells.filter (diff x q p)
  atLeast b.top (neg.length + debit - credit)
    (pos.map (b.arc x) ++ neg.map fun y => b.arc y x)

def rowMask (b : Board) (a : ℕ) (x : Row) : ℕ :=
  let j := paint a x
  let dest (y : Row) := paint a y == j
  let same (y : Row) := y.old == j
  if j == x.old then
    if x.tier == 0 then 0 else fit b x same dest 2 x.tier
  else
    let main := fit b x (fun y => y.old != x.old) dest x.tier 1
    let extra := if b.sure x j then fit b x same dest 0 0
      else if b.near x then fit b x same dest 1 0 else 0
    main ||| extra

def enters (a : ℕ) (j : Color) (x : Row) : Bool :=
  x.old != j && paint a x == j

def exits (a : ℕ) (j : Color) (x : Row) : Bool :=
  x.old == j && paint a x != j

def capacity (d : Option Color) (j : Color) : ℕ := if some j == d then 2 else 1

def within (b : Board) (a : ℕ) (d : Option Color) : Bool :=
  ([0,1,2] : List Color).all fun j =>
    decide ((b.cells.filter (enters a j)).length ≤ capacity d j)

def assignment (b : Board) (a : ℕ) (d : Option Color) : ℕ :=
  if within b a d then allMask b.top (rowMask b a) b.cells else 0

/-- An optional case distinction on whether the full old count of colour
`c` at row `i` meets the quota. -/
structure Query where
  i : ℕ
  c : Color
  ok : Bool

def assured (h : Option Query) (x : Row) (j : Color) : Bool :=
  match h with
  | none => false
  | some q => q.ok && q.i == x.idx && q.c == j

/-- If a tight row exceeds its quota at one alternative, it has no wins
in the third colour. A witness of that third colour must beat the row. -/
def excluded (h : Option Query) (x : Row) (j : Color) : Bool :=
  match h with
  | none => false
  | some q => !q.ok && q.i == x.idx && x.tier == 2 && q.c != x.old &&
      j != q.c && j != x.old

def initial (tags : List ℕ) (h : Option Query) : Board :=
  let n := tags.length
  { cells := rows tags
    top := full (triangle n)
    arc := fun x y => edge n x.idx y.idx
    sure := assured h
    near := fun _ => false }

/-- Add one possible blocker of a double assignment. `hit` and `miss`
describe known wins and losses of the blocker against displayed rows. -/
def extend (b : Board) (n : ℕ) (j q : Color) (hit miss : Row → Bool) : Board :=
  { cells := ⟨n,j,3⟩ :: b.cells
    top := b.top
    arc := fun x y =>
      if x.idx == n then (if hit y then b.top else 0)
      else if y.idx == n then (if miss x then b.top else 0)
      else b.arc x y
    sure := fun x k => if x.idx == n then k == q else b.sure x k
    near := fun x => x.idx == n || b.near x }

inductive Reply where
  | leaf (a : ℕ)
  | ask (i : ℕ) (yes no : Reply)

/-- A branch in this tree learns one more edge incident with the blocker. -/
def replyMask (b : Board) (n : ℕ) (j q : Color) (hit miss : Row → Bool) :
    Reply → ℕ
  | .leaf a => assignment (extend b n j q hit miss) a none
  | .ask i yes no =>
    replyMask b n j q (fun x => hit x || x.idx == i) miss yes &&&
    replyMask b n j q hit (fun x => miss x || x.idx == i) no

structure Double where
  plan : ℕ
  dest : Color
  first : Reply
  second : Reply

def other₁ (j : Color) := tint (j.val + 1)
def other₂ (j : Color) := tint (j.val + 2)

def doubleMask (b : Board) (h : Option Query) (n : ℕ) (d : Double) : ℕ :=
  let hit (x : Row) := enters d.plan d.dest x || excluded h x d.dest
  let miss := exits d.plan d.dest
  assignment b d.plan (some d.dest) &&&
    replyMask b n d.dest (other₁ d.dest) hit miss d.first &&&
    replyMask b n d.dest (other₂ d.dest) hit miss d.second

structure Moves where
  singles : List ℕ
  doubles : List Double

def movesMask (tags : List ℕ) (h : Option Query) (m : Moves) : ℕ :=
  let b := initial tags h
  anyMask (fun a => assignment b a none) m.singles |||
    (if allowDouble tags then anyMask (doubleMask b h tags.length) m.doubles else 0)

structure Branch where
  idx : ℕ
  dest : Color
  yes : Moves
  no : Moves

def branchMask (tags : List ℕ) (q : Branch) : ℕ :=
  movesMask tags (some ⟨q.idx,q.dest,true⟩) q.yes &&&
  movesMask tags (some ⟨q.idx,q.dest,false⟩) q.no

structure Certificate where
  direct : Moves
  branches : List Branch

def check (tags : List ℕ) (cert : Certificate) : Bool :=
  (movesMask tags none cert.direct ||| anyMask (branchMask tags) cert.branches) ==
    full (triangle tags.length)

end MajorityTournament.Repair
