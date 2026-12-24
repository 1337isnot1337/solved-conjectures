import Std

/-!
# Checking the score-46 extension prices

Each bit of a natural number represents one assignment of old single colours
or blanks to the six new edges. The theorem statements evaluate these finite
tests in the kernel. The correspondence to graph colourings is in the note.
-/

namespace WildExtensions

abbrev Pairing := Nat × Nat
abbrev Fee := Nat × Nat × Nat

structure Row where
  first : Pairing
  second : Pairing
  target : Nat
  unused : Nat
  fees : List Fee

def vertices : List Nat := [1, 2, 4, 8, 16, 32]

def edges : List Nat :=
  [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48]

def choices (r : Row) (i : Nat) : List Nat :=
  0 :: edges.filter fun e =>
    e &&& i == 0 && e != r.first.1 && e != r.first.2 && e != r.second.1 && e != r.second.2

def ones (n : Nat) : Nat := (1 <<< n) - 1

-- (edge, membership mask) for each digit value, least significant digit first.
abbrev Column := List (Nat × Nat)

def columns (r : Row) (all : Nat) : List Column :=
  let step := fun (p : Nat × List Column) (i : Nat) =>
    let opts := choices r i
    let next := p.1 * opts.length
    let start := (all / ones next) * ones p.1
    (next, (opts.zipIdx.map fun (e, j) => (e, start <<< (p.1 * j))) :: p.2)
  ((vertices.foldl step (1, [])).2).reverse

def selectBits (c : Column) (p : Nat → Bool) : Nat :=
  c.foldl (fun m (e, v) => if p e then m ||| v else m) 0

-- Bits with at least one, two, three, four or five hits.
structure Counts where
  one : Nat := 0
  two : Nat := 0
  three : Nat := 0
  four : Nat := 0
  five : Nat := 0

def tally (ms : List Nat) : Counts :=
  ms.foldl (fun c m => {
    one := c.one ||| m
    two := c.two ||| (c.one &&& m)
    three := c.three ||| (c.two &&& m)
    four := c.four ||| (c.three &&& m)
    five := c.five ||| (c.four &&& m) }) {}

def below (all : Nat) (t : Counts) : Nat → Nat
  | 0 => 0
  | 1 => all ^^^ t.one
  | 2 => all ^^^ t.two
  | 3 => all ^^^ t.three
  | 4 => all ^^^ t.four
  | 5 => all ^^^ t.five
  | _ => all

def lookup (cs : List Column) (i e : Nat) : Nat :=
  selectBits (cs[i]?.getD []) (· == e)

def underpriced (r : Row) (all : Nat) (cs : List Column) : Nat :=
  let b := tally (cs.map (selectBits · (· == 0)))
  let t := tally (r.fees.flatMap fun (i, e, w) => List.replicate w (lookup cs i e))
  ((all ^^^ b.one) &&& below all t (r.target - 2 * r.unused)) |||
  ((b.one ^^^ b.two) &&& below all t (r.target - r.unused)) |||
  ((b.two ^^^ b.three) &&& below all t r.target)

-- Endpoints of each new double, with zero for a blank.
def ends (r : Row) (all : Nat) (cs : List Column) : List Column :=
  [[(r.first.1 ||| r.first.2, all)], [(r.second.1 ||| r.second.2, all)]] ++
    (vertices.zip cs).map fun (i, c) =>
      c.map fun (e, m) => (if e == 0 then 0 else (64 ||| i ||| e), m)

def twoOrMore (x : Nat) : Bool := x &&& (x - 1) != 0

def hard (ds : List Column) (h : Counts) (a : Nat) : Nat :=
  let b := 126 ^^^ a
  let blocked := ds.foldl (fun m c => m ||| selectBits c
    (fun e => e == a + 1 || e == b + 1)) 0
  let j := tally (ds.map fun c => selectBits c fun e =>
    e &&& 1 == 0 && twoOrMore (e &&& a) && twoOrMore (e &&& b))
  -- h + 3j ≥ 11, with at most six rooted doubles.
  blocked ||| j.four ||| (j.three &&& h.two) ||| (j.two &&& h.five)

def noViolation (r : Row) (blanks : Option Nat) : Bool :=
  let all := ones (vertices.foldl (fun t i => t * (choices r i).length) 1)
  let cs := columns r all
  let repeated := edges.foldl (fun m e =>
    m ||| (tally (cs.map fun c => selectBits c (· == e))).two) 0
  let ds := ends r all cs
  let h := tally (ds.map fun c => selectBits c fun e => e &&& 1 != 0)
  let wanted := match blanks with
    | none => underpriced r all cs
    | some n =>
      let b := tally (cs.map (selectBits · (· == 0)))
      if n == 0 then all ^^^ b.one else b.one ^^^ b.two
  let candidates := wanted &&& (all ^^^ repeated)
  [14, 22, 26, 28, 38, 42, 44, 50, 52, 56].foldl
    (fun m a => m &&& hard ds h a) candidates == 0

def check (r : Row) : Bool :=
  r.target > 0 && r.target ≤ 5 &&
    8 * r.unused + (r.fees.map (·.2.2)).sum < 6 * r.target &&
    r.fees.all (fun (i, e, _) => i < 6 && e != 0 && (choices r (vertices[i]?.getD 0)).contains e) &&
    noViolation r none

def clearsSixDoubles (u v : Pairing) (n : Nat) : Bool :=
  noViolation ⟨u, v, 1, 0, []⟩ (some n)

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

-- Zero old doubles or one, using all absent colours.
theorem noDouble : clearsSixDoubles (0, 0) (0, 0) 0 = true := by decide +kernel
theorem rootDouble : clearsSixDoubles (3, 12) (0, 0) 1 = true := by decide +kernel
theorem otherDouble : clearsSixDoubles (6, 24) (0, 0) 1 = true := by decide +kernel

def row1 : Row := ⟨(3, 12), (5, 10), 2, 1, []⟩
def row2 : Row := ⟨(3, 12), (5, 18), 2, 1, [(5, 24, 1)]⟩
def row3 : Row := ⟨(3, 12), (5, 24), 2, 1, [(0, 18, 1), (2, 17, 1), (5, 18, 1)]⟩
def row4 : Row := ⟨(3, 12), (5, 48), 2, 1, [(2, 10, 1), (4, 10, 1), (5, 10, 1)]⟩
def row5 : Row := ⟨(3, 12), (6, 24), 5, 2,
  [(0, 34, 1), (1, 20, 1), (1, 33, 1), (2, 10, 1), (2, 18, 1),
   (3, 18, 1), (3, 48, 1), (4, 10, 1), (4, 40, 1), (5, 5, 1),
   (5, 10, 1), (5, 18, 1), (5, 20, 1)]⟩
def row6 : Row := ⟨(3, 12), (6, 48), 4, 1,
  [(0, 10, 1), (0, 24, 1), (0, 40, 1), (1, 20, 1), (1, 36, 1),
   (2, 18, 1), (2, 34, 1), (3, 5, 1), (3, 17, 1), (3, 33, 1),
   (4, 34, 1), (4, 36, 1), (5, 18, 1), (5, 20, 1)]⟩
def row7 : Row := ⟨(3, 12), (17, 36), 4, 2,
  [(0, 40, 1), (1, 40, 1), (2, 10, 1), (2, 48, 1), (3, 48, 1),
   (4, 40, 1), (5, 10, 1)]⟩
def row8 : Row := ⟨(3, 12), (18, 36), 4, 1,
  [(0, 10, 1), (0, 24, 1), (1, 9, 1), (1, 20, 2), (1, 48, 1),
   (2, 34, 1), (2, 48, 1), (4, 6, 1), (4, 9, 1), (4, 34, 1),
   (5, 6, 1), (5, 9, 1), (5, 20, 1), (5, 24, 1)]⟩
def row9 : Row := ⟨(3, 12), (20, 40), 3, 1,
  [(2, 24, 1), (2, 48, 1), (3, 36, 1), (3, 48, 1), (4, 36, 1),
   (5, 24, 1)]⟩
def row10 : Row := ⟨(6, 24), (10, 20), 1, 0,
  [(0, 34, 1), (1, 12, 1), (1, 33, 1), (5, 3, 1)]⟩
def row11 : Row := ⟨(6, 24), (10, 36), 2, 1, [(1, 12, 1)]⟩

theorem price1 : check row1 = true := by decide +kernel
theorem price2 : check row2 = true := by decide +kernel
theorem price3 : check row3 = true := by decide +kernel
theorem price4 : check row4 = true := by decide +kernel
theorem price5 : check row5 = true := by decide +kernel
theorem price6 : check row6 = true := by decide +kernel
theorem price7 : check row7 = true := by decide +kernel
theorem price8 : check row8 = true := by decide +kernel
theorem price9 : check row9 = true := by decide +kernel
theorem price10 : check row10 = true := by decide +kernel
theorem price11 : check row11 = true := by decide +kernel

-- Bit i names a pair of doubles. Each edge index has radix 15, each
-- double index radix 225. Sorting forgets the routine ordering choices.
def pairIndex (base a b : Nat) := base * min a b + max a b

def doubleIndex (p : Pairing) : Nat :=
  pairIndex 15 (edges.idxOf p.1) (edges.idxOf p.2)

def bitFor (p q : Pairing) : Nat :=
  1 <<< pairIndex 225 (doubleIndex p) (doubleIndex q)

def pairs : List Pairing :=
  edges.flatMap fun e => (edges.filter (fun f => e < f && e &&& f == 0)).map (e, ·)

def allPatterns : Nat :=
  pairs.foldl (fun acc p => pairs.foldl (fun m q =>
    if p.1 == q.1 || p.1 == q.2 || p.2 == q.1 || p.2 == q.2 then m
    else m ||| bitFor p q) acc) 0

def orders : List (List Nat) :=
  [2, 4, 8, 16, 32].foldl (fun ps a =>
    ps.flatMap fun p => (List.range (p.length + 1)).map (fun i => p.insertIdx i a)) [[]]

def relabel (p : List Nat) (e : Nat) : Nat :=
  (vertices.zip (1 :: p)).foldl (fun m (a, b) => if e &&& a == 0 then m else m ||| b) 0

def orbit (r : Row) : Nat :=
  orders.foldl (fun m p =>
    let f := relabel p
    m ||| bitFor (f r.first.1, f r.first.2) (f r.second.1, f r.second.2)) 0

def rows : List Row :=
  [row1, row2, row3, row4, row5, row6, row7, row8, row9, row10, row11]

theorem covers : rows.foldl (fun m r => m ||| orbit r) 0 = allPatterns := by decide +kernel

end WildExtensions
