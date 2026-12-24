import Std

/-!
# Splits forced by the ordinary edges outside ordinary doubles

Vertices 0,...,5 are ordinary. A pair is represented by its two bits.
Each matching of two ordinary edges misses the other pair. The graph
interpretation and the external completion results are given in the note.
-/
namespace WildCuts

def edges : List Nat :=
  [3, 5, 6, 9, 10, 12, 17, 18, 20, 24, 33, 34, 36, 40, 48]

-- One half of each unordered split, chosen to include vertex 0.
def cuts : List Nat := [7, 11, 13, 19, 21, 25, 35, 37, 41, 49]

/-- Pair the first unused edge with each disjoint partner in turn.
For each pairing return the list of missed pairs, with repetitions. -/
def pairings : Nat → List Nat → List (List Nat)
  | 0, es => if es.isEmpty then [[]] else []
  | _ + 1, [] => []
  | n + 1, e :: es =>
    (es.filter (fun f => e &&& f == 0)).flatMap fun f =>
      (pairings n (es.erase f)).map ((63 - e - f) :: ·)

def low (ms : List Nat) (limit : Nat) : List Nat :=
  cuts.filter fun a =>
    (ms.filter fun m => m &&& a != 0 && m &&& a != m).length ≤ limit

def check (left : List Nat) (h count : Nat) (goal : List Nat → Bool) : Bool :=
  let ps := pairings (6-h) (edges.filter fun e => !left.contains e)
  ps.length == count && ps.all goal

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

-- The four non-triangular three-edge graphs on six vertices.
theorem score42 :
    (check [3, 5, 9] 0 66 (fun ms => !(low ms 2).isEmpty) &&
     check [3, 5, 10] 0 77 (fun ms => !(low ms 2).isEmpty) &&
     check [3, 5, 24] 0 94 (fun ms => !(low ms 2).isEmpty) &&
     check [3, 12, 48] 0 137 (fun ms => !(low ms 2).isEmpty)) = true := by
  decide +kernel

-- With a triangle, 24 of 66 local pairings have no cut with j ≤ 2.
theorem triangle :
    ((pairings 6 (edges.filter fun e => ![3, 5, 6].contains e)).filter
      (fun ms => (low ms 2).isEmpty)).length = 24 := by decide +kernel

-- Only the named split is blocked. The representatives of allowed
-- blocked splits all contain vertex 0, as in cuts.
def survives (forbidden ms : List Nat) : Bool :=
  forbidden.all fun b => (low ms 1).any (· != b)

theorem score40 :
    (check [3, 5, 6, 24, 40] 1 24 (survives [7]) &&
     check [3, 5, 9, 18, 34] 1 16 (survives [7, 11, 13, 19, 35])) = true := by
  decide +kernel

-- Two root doubles exclude at most two of these cuts.
theorem score41 :
    check [3, 5, 6, 9, 17, 40, 48] 2 6
      (fun ms => (low ms 1).length ≥ 3) = true := by decide +kernel

end WildCuts
