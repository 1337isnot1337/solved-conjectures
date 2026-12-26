import WildRegroup42

/-!
# Regrouping a score-43 start with four unbalanced doubles

Local checks for the parity and disjoint-cover arguments in regroup43.md,
and a full example where the cut price alone does not certify a success.
-/

namespace WildRegroup43
open WildTraps WildRegroup42

set_option maxRecDepth 5000
set_option maxHeartbeats 6000000

theorem fullCounts (y u v e : Nat) (score : u + v + e = 43)
    (odd : 10 ≤ u ∧ 30 ≤ v) (price : 15 + y ≤ u + 2*e) :
    u + 2*e ≤ 16 ∧ ((u = 11 ∧ v = 30 ∧ e = 2 ∧ y = 0) ∨
      (u = 10 ∧ v = 30 ∧ e = 3 ∧ y ≤ 1)) := by
  omega

/-- In the order O,I,C,D,J,G,F,H the base price is two precisely for
D and H. Their centre is bit 0 in each template. -/
theorem nearEquality :
    ((WildProfile.kinds.zip [1, 1, 0, 2, 4, 0, 0, 2]).all fun (k, b) =>
      (WildProfile.sets 5).all fun s =>
        let costs := k.marks.map (charge s)
        costs.sum > b+1 || costs.count 2 == (b == 2 && s &&& 1 == 0).toNat) = true := by
  decide +kernel

-- Encode a set of exterior triples by its membership bits.
def encode (pred : Nat → Bool) : Nat :=
  exteriorTriples.foldl (fun x t => 2*x + (pred t).toNat) 0

def put (a : Nat) : List Nat → List Nat
  | [] => [a]
  | b :: bs => if a ≤ b then a :: b :: bs else b :: put a bs

def splits := ordinaryTriples.filter fun a => a &&& 2 == 2

-- The multiset of nonempty sets of variable marks in one colour.
def fromSplits (f : List Nat) : List Nat :=
  let all := splits.map fun a => encode fun t =>
    !closed [f] (65408 ^^^ t) && !closed [f] (1 ||| t) &&
      (closed [f] (t ||| a) || closed [f] (t ||| (126 ^^^ a)))
  (all.filter (· != 0)).foldr put []

def fromEdges (f : List Nat) : List Nat :=
  let es := f.filter (inside 65408)
  let p := ((f.filter (fun e => e &&& 1 == 1)).sum) &&& 65408
  let m := 65408 ^^^ p ^^^ es.sum
  let single := ((List.range 9).map fun i => bit (7+i)).filter (inside m)
  let free := exteriorTriples.filter (inside m)
  let pair := fun q t => es.any fun e => t == (q ||| e)
  let all :=
    if es.length == 1 then
      (free.filter fun t => t < (m ^^^ t)).map fun t =>
        encode fun a => a == t || a == (m ^^^ t)
    else if es.length == 2 && p == 0 then
      free.map fun t => encode (· == t)
    else if es.length == 3 && p != 0 then
      List.replicate 2 (encode fun t => single.any fun q => pair q t)
    else single.map fun q => encode fun t =>
      pair q t || (es.length == 2 && t == (m ^^^ q))
  all.foldr put []

theorem tokenTable :
    (splits.length == 10 && rows.length == 5 &&
     rows.all (fun f => fromSplits f == fromEdges f)) = true := by
  decide +kernel

-- Root 0, initial split 123/456, exterior five-set 7 through 11.
def trap : Factorization := [
  [129, 34, 4100, 32776, 80, 1280, 2560, 24576],
  [257, 8194, 16388, 24, 96, 640, 3072, 36864],
  [513, 6, 264, 48, 2112, 1152, 20480, 40960],
  [1025, 130, 260, 2056, 528, 4128, 8256, 49152],
  [2049, 258, 1028, 520, 16400, 32800, 192, 12288],
  [4097, 16386, 132, 72, 272, 2080, 9216, 33280],
  [8193, 10, 20, 160, 576, 4352, 18432, 33792],
  [16385, 18, 12, 288, 1088, 4224, 8704, 34816],
  [32769, 514, 2052, 1032, 144, 8224, 4160, 16640],
  [3, 516, 8200, 4112, 1056, 16448, 2176, 33024],
  [9, 1026, 68, 8208, 16416, 768, 6144, 32896],
  [33, 32770, 8196, 136, 2064, 320, 4608, 17408],
  [17, 2050, 36, 4104, 32832, 1536, 8448, 16512],
  [65, 4098, 32772, 40, 1040, 384, 10240, 16896],
  [5, 66, 16392, 32784, 544, 2304, 5120, 8320]]

def trapCheck : Bool :=
  let core := trap.map (List.filter (inside 127))
  let ds := (core.filter (fun es => es.length == 2)).map (fun es => es.sum)
  let odds := exteriorTriples.filter fun a => WildProfile.pop 3 (a &&& 3968) % 2 == 1
  let legal := splits.filter fun a => !closed trap (1 ||| a) && !closed trap (127 ^^^ a)
  let balanced := fun (a : Nat) => ds.countP fun e =>
    e &&& 1 == 0 && WildProfile.pop 3 (e &&& a) == 2
  let blocks := [1, 38, 88, 8576, 34304, 22528]
  valid trap && core.all (fun es => es.length ≤ 2) &&
    !closed trap 15 && !closed trap 113 &&
    (core.filter (· == [])).length == 3 &&
    (ds.filter (· &&& 1 == 1)).length == 4 &&
    legal.length == 6 && balanced 14 == 1 &&
    (legal.all fun a => a == 14 || balanced a ≥ 2) &&
    (core.any fun es => es.length == 2 && es.any (inside 14) && es.any (inside 112)) &&
    odds.length == 40 && odds.all (marked trap) &&
    (exteriorTriples.filter (marked trap)).length == 42 &&
    (trap.map fun f => (exteriorTriples.filter (marked [f])).length).sum == 43 &&
    blocks.sum == 65535 && blocks.foldl (· ||| ·) 0 == 65535 &&
    (blocks.drop 1).all (fun b => WildProfile.pop 4 b == 3) &&
    blocks.all fun a => blocks.all fun b => a == b || !closed trap (a ||| b)

theorem regrouped : trapCheck = true := by decide +kernel

end WildRegroup43
