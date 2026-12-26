import WildTraps

/-!
# Counting exterior marks at a proposed star centre

The legal split uses bits 1, 14 and 112 for the root and its two triples.
A row describes one matching restricted to these seven points, with 0 for
a missing edge. The partner of the proposed centre has bit 128 when it
lies outside the seven points. See regroup.md for the reduction and the
simultaneous search, which is separate from these checks.
-/

namespace WildRegroup

def edges : List Nat := (List.range 7).flatMap fun i =>
  (List.range i).map fun j => (1 <<< i) + (1 <<< j)

def matchings : List (Nat × Nat) :=
  [(0, 0)] ++ edges.map (·, 0) ++ edges.flatMap fun e =>
    (edges.filter fun f => e < f && e &&& f == 0 &&
      e + f != 15 && e + f != 113).map (e, ·)

structure Row where
  e : Nat
  f : Nat
  p : Nat

def rows : List Row := matchings.flatMap fun (e, f) =>
  ([1, 2, 4, 8, 16, 32, 64, 128].filter fun p => (e + f) &&& p == 0).map
    fun p => ⟨e, f, p⟩

def sideEdge (e : Nat) : Nat :=
  (e != 0 && (e &&& 14 == e || e &&& 112 == e)).toNat

namespace Row

def inside (x : Row) := x.e + x.f
def root (x : Row) := x.inside &&& 1
def internal (x : Row) := sideEdge x.e + sideEdge x.f
def vertex (x : Row) := (x.p != 128).toNat
def atRoot (x : Row) := (x.p == 1).toNat
def chord (x : Row) := x.root * x.internal

def unbalanced (x : Row) : Nat :=
  (x.f != 0 && x.root == 0 && ![6, 10, 12].contains (x.inside &&& 14)).toNat

def aligned (x : Row) : Nat :=
  (x.f != 0 && x.root == 1 &&
    ([14, 112].contains (x.e + x.p) || [14, 112].contains (x.f + x.p))).toNat

def crosses (e s : Nat) : Bool := e &&& s != 0 && e &&& s != e

-- Marks from adjoining an exterior triple to the indicated block.
def block (x : Row) (s : Nat) : Nat :=
  if crosses x.e s || crosses x.f s then 0 else
    let free := s ^^^ (s &&& x.inside)
    if free &&& (free - 1) == 0 then
      if x.p == free then 1 + (x.e != 0).toNat + (x.f != 0).toNat
      else (x.p == 128).toNat
    else (free &&& x.p != 0).toNat

-- The last term is the mark from a closed exterior six-set.
def marks (x : Row) : Nat :=
  x.block 1 + x.block 14 + x.block 112 + (x.f != 0 && x.p != 128).toNat

def good (x : Row) : Bool :=
  x.marks + x.root + x.unbalanced ≤
      1 + x.internal + x.vertex + 2*x.atRoot + 2*x.aligned &&
  x.aligned ≤ x.chord && x.chord + x.unbalanced ≤ x.internal

end Row

set_option maxRecDepth 4096
set_option maxHeartbeats 6000000

theorem localTable :
    (matchings.length == 121 && rows.length == 530 && rows.all Row.good) = true := by
  decide +kernel

def total (xs : List Row) (f : Row → Nat) := (xs.map f).sum

theorem addBounds (xs : List Row) (valid : ∀ x ∈ xs, x ∈ rows) :
    total xs Row.marks + total xs Row.root + total xs Row.unbalanced ≤
      xs.length + total xs Row.internal + total xs Row.vertex +
      2 * total xs Row.atRoot + 2 * total xs Row.aligned ∧
    total xs Row.aligned ≤ total xs Row.chord ∧
    total xs Row.chord + total xs Row.unbalanced ≤ total xs Row.internal := by
  have allRows : rows.all Row.good = true := (Bool.and_eq_true _ _ |>.mp localTable).2
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have hx := List.all_eq_true.mp allRows x (valid x (by simp))
    simp [Row.good] at hx
    specialize ih fun y hy => valid y (List.mem_cons_of_mem _ hy)
    simp only [total, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega

theorem degreeBound (xs : List Row) (valid : ∀ x ∈ xs, x ∈ rows)
    (colours : xs.length = 15) (root : total xs Row.root = 6)
    (sides : total xs Row.internal = 6) (centre : total xs Row.vertex = 7)
    (one : total xs Row.atRoot = 1) :
    total xs Row.marks + total xs Row.unbalanced ≤ 24 + 2 * total xs Row.aligned ∧
    total xs Row.marks + total xs Row.unbalanced ≤ 24 + 2 * total xs Row.chord ∧
    total xs Row.chord + total xs Row.unbalanced ≤ 6 := by
  have := addBounds xs valid
  omega

/-- A split with a large star already uses most of the ordinary doubles.
Thus the score cannot rise much on any other split of the same six points. -/
theorem scoreCost (m r u h j k : Nat) (degree : m + u ≤ 24 + 2*r)
    (room : r + u ≤ 6) (ordinary : k ≤ j + u) :
    (27 ≤ m → 36 + h + 3*k ≤ 36 + h + 3*j + 9) ∧
    (28 ≤ m → 36 + h + 3*k ≤ 36 + h + 3*j + 6) := by
  omega

/-- Through a second centre there are seven possible triples, and avoiding
it there are twenty-one. Here x,y count distinct marks and a,b occurrences. -/
theorem joiningRange (x y a b : Nat) (many : x + y ≥ 27)
    (pair : x ≤ 7) (avoid : y ≤ 21) (ha : x ≤ a) (hb : y ≤ b) :
    6 ≤ a ∧ a + 20 ≤ a + b := by
  omega

/-- Of the t exterior edges, i have two selected ends, j have one and k
have none. This forces a quota of edges among the selected centres. -/
theorem quota (t i j k f : Nat) (pairs : t = i+j+k) (ends : f = 2*i+j) :
    f ≤ 2*t ∧ f ≤ t+i := by
  omega

/-- Shared occurrences plus active edges, counted for one centre. For each
triple t, some split sees all these occurrences of t. The split may depend
on t. Thus summing over any set of triples costs at most one copy per triple
plus the total repetition allowances of the splits. -/
theorem jointBound {T I : Type} (labels : List T) (splits : List I)
    (combined : T → Nat) (occursAt : I → T → Nat) (slack : I → Nat)
    (seen : ∀ t ∈ labels, ∃ i ∈ splits, combined t ≤ occursAt i t)
    (budget : ∀ i ∈ splits, (labels.map fun t => occursAt i t - 1).sum ≤ slack i) :
    (labels.map combined).sum ≤ labels.length + (splits.map slack).sum := by
  induction labels generalizing slack with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨i, hi, enough⟩ := seen t (by simp)
    let rest := fun j => slack j - (occursAt j t - 1)
    have cost : ∀ j ∈ splits, (ts.map fun u => occursAt j u - 1).sum ≤ rest j := by
      intro j hj
      have b := budget j hj
      simp only [List.map_cons, List.sum_cons] at b
      unfold rest
      omega
    have left := ih rest (fun u hu => seen u (List.mem_cons_of_mem _ hu)) cost
    have le (js : List I) : (js.map rest).sum ≤ (js.map slack).sum := by
      induction js with
      | nil => simp
      | cons j js sub =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (Nat.sub_le _ _) sub
    have b := budget i hi
    simp only [List.map_cons, List.sum_cons] at b
    have charged (js : List I) (mem : i ∈ js) :
        (js.map rest).sum + (occursAt i t - 1) ≤ (js.map slack).sum := by
      induction js with
      | nil => simp at mem
      | cons j js sub =>
        simp only [List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp mem with rfl | member
        · have restLe := le js
          have : rest i + (occursAt i t - 1) ≤ slack i := by unfold rest; omega
          omega
        · specialize sub member
          have : rest j ≤ slack j := Nat.sub_le _ _
          omega
    have := charged splits hi
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    omega

-- Sharp score costs on two complete factorizations, with edge masks as in WildTraps.

open WildTraps

def full : List (List Nat) := [
  [3, 48, 768, 2056, 4100, 8320, 17408, 32832],
  [10, 17, 1088, 2176, 4352, 8224, 16896, 32772],
  [24, 33, 384, 2560, 4160, 9216, 16388, 32770],
  [9, 66, 260, 1152, 2080, 8704, 20480, 32784],
  [5, 80, 520, 1280, 2050, 4224, 24576, 32800],
  [65, 132, 288, 1026, 4608, 10240, 16400, 32776],
  [18, 40, 129, 1536, 6144, 8196, 16448, 33024],
  [6, 72, 144, 544, 5120, 8448, 18432, 32769],
  [20, 96, 264, 514, 1025, 12288, 16512, 34816],
  [34, 272, 640, 1028, 2112, 8193, 16392, 36864],
  [36, 576, 1032, 2304, 4098, 8208, 16385, 32896],
  [12, 192, 1056, 2064, 4097, 8194, 16640, 33280],
  [68, 130, 257, 528, 3072, 4128, 8200, 49152],
  [160, 320, 516, 1040, 2049, 4104, 16386, 40960],
  [136, 258, 513, 2052, 4112, 8256, 16416, 33792]]

def near : List (List Nat) := [
  [9, 34, 384, 576, 6144, 8196, 17408, 32784],
  [6, 33, 768, 2064, 4224, 9216, 16448, 32776],
  [3, 80, 640, 1280, 2052, 4104, 24576, 32800],
  [5, 24, 1026, 2080, 4352, 8704, 16512, 32832],
  [12, 65, 544, 2304, 5120, 8320, 16400, 32770],
  [17, 192, 264, 3072, 4098, 8224, 16896, 32772],
  [10, 36, 257, 1152, 2560, 4112, 8256, 49152],
  [20, 72, 130, 288, 4608, 10240, 16385, 33792],
  [18, 96, 516, 1032, 2176, 4097, 16640, 40960],
  [48, 66, 132, 1536, 2056, 8448, 20480, 32769],
  [40, 144, 320, 513, 1028, 8194, 18432, 36864],
  [68, 272, 520, 1025, 2050, 12288, 16416, 32896],
  [136, 260, 528, 1056, 4160, 8193, 16386, 34816],
  [160, 258, 1088, 2049, 4100, 8208, 16392, 33280],
  [129, 514, 1040, 2112, 4128, 8200, 16388, 33024]]

def tripleMasks (start n : Nat) : List Nat :=
  (List.range n).flatMap fun i => (List.range i).flatMap fun j =>
    (List.range j).map fun k => bit (start+i) + bit (start+j) + bit (start+k)

def two (s : Nat) : Bool :=
  let t := s &&& (s-1)
  t != 0 && t &&& (t-1) == 0

def degree (ts : List Nat) : Option Nat :=
  ((List.range 9).map fun i => (ts.filter fun t => t &&& bit (7+i) != 0).length).max?

def prices (fs : Factorization) (d start : Nat) (others : List Nat)
    (side : Nat) (exterior : List Nat) : Bool :=
  let core := fs.map (List.filter (inside 127))
  let doubles := (core.filter fun es => es.length == 2).map List.sum
  let h := (doubles.filter fun e => e &&& 1 == 1).length
  let legal := (tripleMasks 1 6).filter fun a =>
    a &&& 2 != 0 && !closed fs (1+a) && !closed fs (127-a)
  let score := fun a =>
    36 + h + 3 * (doubles.filter fun e => e &&& 1 == 0 && two (e &&& a)).length
  let triples := tripleMasks 7 9
  let old := triples.filter (marked fs)
  let next := triples.filter fun t =>
    closed fs (1+t) || closed fs (side+t) || closed fs (126-side+t) || closed fs (65408-t)
  let blocks := [1, side, 126-side] ++ exterior
  valid fs && core.all (fun es => es.length ≤ 2) &&
    legal.contains 14 && score 14 == start && legal.contains side &&
    (legal.erase 14).map score == others && others.all (score side ≤ ·) &&
    exterior.length == 3 && exterior.all triples.contains && exterior.foldl (· ||| ·) 0 == 65408 &&
    triples.length == 84 && degree old == some d && (old.filter (· ≥ 32768)).length == d &&
    (degree next).getD 28 ≤ 26 &&
    blocks.all fun a => blocks.all fun b => a == b || !closed fs (a+b)

theorem fullCost :
    prices full 28 44 [50, 50, 50, 50] 22 [896, 7168, 57344] = true := by
  decide +kernel

theorem nearCost :
    prices near 27 44 [53, 53, 53, 53] 22 [896, 7168, 57344] = true := by
  decide +kernel

-- Four alternating cycles of Boruszewski's example, as in WildTraps.
def low : Factorization :=
  [(7, 9, 65197), (3, 11, 17056), (12, 11, 19185), (5, 3, 2600)].foldl swapOn original

theorem lowCost :
    prices low 28 43 [49, 49, 46, 46, 46] 38 [6272, 33536, 25600] = true := by
  decide +kernel

end WildRegroup
