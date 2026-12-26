import Std

/-!
# Local price bounds and enumeration of stars avoiding scores 44 and 45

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

-- Bits with at least one through six hits.
structure Counts where
  one : Nat := 0
  two : Nat := 0
  three : Nat := 0
  four : Nat := 0
  five : Nat := 0
  six : Nat := 0

def tally (ms : List Nat) : Counts :=
  ms.foldl (fun c m => {
    one := c.one ||| m
    two := c.two ||| (c.one &&& m)
    three := c.three ||| (c.two &&& m)
    four := c.four ||| (c.three &&& m)
    five := c.five ||| (c.four &&& m)
    six := c.six ||| (c.five &&& m) }) {}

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

inductive Target where
  | s44 | s45 | s46

def hard (target : Target) (ds : List Column) (h : Counts) (a : Nat) : Nat :=
  let b := 126 ^^^ a
  let blocked := ds.foldl (fun m c => m ||| selectBits c
    (fun e => e == a + 1 || e == b + 1)) 0
  let j := tally (ds.map fun c => selectBits c fun e =>
    e &&& 1 == 0 && twoOrMore (e &&& a) && twoOrMore (e &&& b))
  -- A legal split misses the target at h + 3j ≥ 9, 10 or 11, respectively.
  match target with
  | .s44 => blocked ||| j.three ||| (j.two &&& h.three) ||| (j.one &&& h.six)
  | .s45 => blocked ||| j.four ||| (j.three &&& h.one) ||| (j.two &&& h.four)
  | .s46 => blocked ||| j.four ||| (j.three &&& h.two) ||| (j.two &&& h.five)

def lengthOf (r : Row) := vertices.foldl (fun t i => t * (choices r i).length) 1

def unresolved (r : Row) (target : Target) (all : Nat) (cs : List Column) (wanted : Nat) : Nat :=
  let repeated := edges.foldl (fun m e =>
    m ||| (tally (cs.map fun c => selectBits c (· == e))).two) 0
  let ds := ends r all cs
  let h := tally (ds.map fun c => selectBits c fun e => e &&& 1 != 0)
  let candidates := wanted &&& (all ^^^ repeated)
  [14, 22, 26, 28, 38, 42, 44, 50, 52, 56].foldl
    (fun m a => m &&& hard target ds h a) candidates

def noViolation (r : Row) (blanks : Option Nat) : Bool :=
  let all := ones (lengthOf r)
  let cs := columns r all
  let wanted := match blanks with
    | none => underpriced r all cs
    | some n =>
      let b := tally (cs.map (selectBits · (· == 0)))
      if n == 0 then all ^^^ b.one else b.one ^^^ b.two
  unresolved r .s46 all cs wanted == 0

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

-- With one old double, use the 45 target and charge for at most one
-- unused colour. Every underpriced valid extension must attain the target.
def singleCheck (r : Row) : Bool :=
  let all := ones (lengthOf r)
  let cs := columns r all
  let b := tally (cs.map (selectBits · (· == 0)))
  let t := tally (r.fees.flatMap fun (i, e, w) => List.replicate w (lookup cs i e))
  let cheap := ((all ^^^ b.one) &&& below all t (r.target - r.unused)) |||
    ((b.one ^^^ b.two) &&& below all t r.target)
  4 * r.unused + (r.fees.map (·.2.2)).sum < 7 * r.target &&
    r.target > 0 && r.target ≤ 5 &&
    r.fees.all (fun (i, e, _) => i < 6 && e != 0 && (choices r (vertices[i]?.getD 0)).contains e) &&
    unresolved r .s45 all cs cheap == 0

theorem rainbow45 :
    let r : Row := ⟨(0, 0), (0, 0), 1, 0, []⟩
    let all := ones (lengthOf r)
    let cs := columns r all
    let blanks := (tally (cs.map (selectBits · (· == 0)))).one
    unresolved r .s45 all cs (all ^^^ blanks) = 0 := by decide +kernel

theorem root45 : singleCheck
    ⟨(3, 12), (0, 0), 1, 1, [(1, 9, 1), (3, 48, 1)]⟩ = true := by decide +kernel

theorem ordinary45 : singleCheck
    ⟨(6, 24), (0, 0), 3, 1,
     [(0, 34, 1), (0, 36, 1), (0, 40, 1), (0, 48, 1),
      (1, 12, 1), (1, 20, 1), (2, 10, 1), (2, 18, 1),
      (3, 18, 1), (3, 20, 1), (4, 10, 1), (4, 12, 1),
      (5, 3, 1), (5, 5, 1), (5, 9, 1), (5, 17, 1)]⟩ = true := by decide +kernel

-- Sum bits in 32-bit blocks by successively adding adjacent fields.
-- Reduction modulo 2^32 - 1 then adds the blocks. The total number
-- of possible assignments is at most 11^6, below that modulus.
def population (n bits : Nat) : Nat :=
  let pad := ones (((n + 31) / 32) * 32)
  let total := [1, 2, 4, 8, 16].foldl (fun x s =>
    let mask := pad / ((1 <<< s) + 1)
    (x &&& mask) + ((x >>> s) &&& mask)) bits
  total % ones 32

def countStars (r : Row) (target : Target) (absent : Nat) : Nat :=
  let n := lengthOf r
  let all := ones n
  let cs := columns r all
  let b := tally (cs.map (selectBits · (· == 0)))
  let bad := unresolved r target all cs (below all b (absent + 1))
  -- A nonempty choice of blank positions has two labellings exactly
  -- when the core has two absent colours. Otherwise it has one.
  population n bad + (if absent == 2 then population n (bad &&& b.one) else 0)

def starCount (r : Row) := countStars r .s45 2

theorem stars1 : starCount row1 = 2098 := by decide +kernel
theorem stars2 : starCount row2 = 3113 := by decide +kernel
theorem stars3 : starCount row3 = 3429 := by decide +kernel
theorem stars4 : starCount row4 = 2826 := by decide +kernel
theorem stars5 : starCount row5 = 4460 := by decide +kernel
theorem stars6 : starCount row6 = 2462 := by decide +kernel
theorem stars7 : starCount row7 = 3854 := by decide +kernel
theorem stars8 : starCount row8 = 2751 := by decide +kernel
theorem stars9 : starCount row9 = 1850 := by decide +kernel
theorem stars10 : starCount row10 = 820 := by decide +kernel
theorem stars11 : starCount row11 = 4452 := by decide +kernel

theorem avoid44row1 : countStars row1 .s44 2 = 5544 := by decide +kernel
theorem avoid44row2 : countStars row2 .s44 2 = 7438 := by decide +kernel
theorem avoid44row3 : countStars row3 .s44 2 = 8184 := by decide +kernel
theorem avoid44row4 : countStars row4 .s44 2 = 6944 := by decide +kernel
theorem avoid44row5 : countStars row5 .s44 2 = 12182 := by decide +kernel
theorem avoid44row6 : countStars row6 .s44 2 = 7340 := by decide +kernel
theorem avoid44row7 : countStars row7 .s44 2 = 8870 := by decide +kernel
theorem avoid44row8 : countStars row8 .s44 2 = 8165 := by decide +kernel
theorem avoid44row9 : countStars row9 .s44 2 = 6006 := by decide +kernel
theorem avoid44row10 : countStars row10 .s44 2 = 3412 := by decide +kernel
theorem avoid44row11 : countStars row11 .s44 2 = 15801 := by decide +kernel

theorem avoid44root :
    countStars ⟨(3, 12), (0, 0), 0, 0, []⟩ .s44 1 = 5480 := by decide +kernel
theorem avoid44ordinary :
    countStars ⟨(6, 24), (0, 0), 0, 0, []⟩ .s44 1 = 6104 := by decide +kernel
theorem avoid44rainbow :
    countStars ⟨(0, 0), (0, 0), 0, 0, []⟩ .s44 0 = 360 := by decide +kernel

-- The two rows with no old double meeting the root pay for
-- at most four high extensions, improving the multiplicity bound.
theorem ordinaryBudgets :
    [row10, row11].all (fun r =>
      8 * r.unused + (r.fees.map (·.2.2)).sum < 5 * r.target) = true := by
  decide +kernel

-- In row 10 no star that uses an absent colour misses score 45.
theorem row10Blank45 :
    let all := ones (lengthOf row10)
    let cs := columns row10 all
    let b := tally (cs.map (selectBits · (· == 0)))
    unresolved row10 .s45 all cs (b.one ^^^ b.three) = 0 := by
  decide +kernel

end WildExtensions
