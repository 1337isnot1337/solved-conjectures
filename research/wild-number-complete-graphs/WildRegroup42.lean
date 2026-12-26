import WildProfile
import WildTraps

/-!
# Exterior prices over all ten splits at score 42

The interpretation of the matching types and the assignment search are in
regroup42.md. The two examples are full one-factorizations.
-/

namespace WildRegroup42
open WildTraps

set_option maxRecDepth 5000
set_option maxHeartbeats 5000000

def charge (s t : Nat) : Nat :=
  if WildProfile.pop 3 (s &&& t) % 2 == 0 then 2 else if inside s t then 1 else 0

/-- Charge one per mark inside S, two per mark even on S. The eight
rows, in the order O,I,C,D,J,G,F,H, are up to exterior relabelling. -/
theorem parityCharges :
    ((WildProfile.kinds.zip [1, 1, 0, 2, 4, 0, 0, 2]).all fun (k, b) =>
      (WildProfile.sets 5).all fun s => b ≤ (k.marks.map (charge s)).sum) = true := by
  decide +kernel

/-- u counts marks in S, v counts marks with one point in S and e
counts even marks, all with multiplicity. The lower bound comes from
the preceding table, with j = 1 and h = 3. -/
theorem parityTight (x y u v e : Nat) (absent : 2 ≤ x) (score : u + v + e = 42)
    (allOdd : 10 ≤ u ∧ 30 ≤ v) (price : 10 + 2*x + y ≤ u + 2*e) :
    x = 2 ∧ y = 0 ∧ u = 10 ∧ v = 30 ∧ e = 2 ∧ 10 + 2*x + y = u + 2*e := by
  omega

def ordinaryTriples := (WildProfile.sets 3).filter (inside 126)
def exteriorTriples := (WildProfile.sets 3).map (· <<< 7)

/-- Representatives of zero, one or two internal edges, distinguishing
whether the root has an exterior partner. -/
def rows : Factorization := [
  [129, 258, 516, 1032, 2064, 4128, 8256, 49152],
  [6, 129, 264, 528, 1056, 2112, 12288, 49152],
  [3, 132, 264, 528, 1056, 2112, 12288, 49152],
  [6, 24, 129, 288, 576, 3072, 12288, 49152],
  [3, 12, 144, 288, 576, 3072, 12288, 49152]]

/-- Common marks cost ten per occurrence. For other cuts count one
per ordinary triple closing with t, including both sides of all splits. -/
def direct (f : List Nat) (t : Nat) : Nat :=
  10 * ((closed [f] (1 ||| t)).toNat + (closed [f] (65408 ^^^ t)).toNat) +
    ordinaryTriples.countP fun a => closed [f] (a ||| t)

def byExterior (f : List Nat) (t : Nat) : Nat :=
  let es := f.filter (inside 65408)
  let p := ((f.filter (fun e => e &&& 1 == 1)).sum) &&& 65408
  let m := 65408 ^^^ p ^^^ es.sum
  let n := es.length
  let common := (p != 0 && es.any (fun e => t == (e ||| p))).toNat +
    (n == 3 && t == (p ||| m)).toNat
  let free := (inside m t).toNat
  let pair := es.any fun e => inside t e && inside m (t ^^^ e)
  10 * common + free + (if pair then n + (p != 0).toNat - 2 else 0)

def check (f : List Nat) : Bool :=
  f.length == 8 && f.foldl (· ||| ·) 0 == 65535 &&
    exteriorTriples.all fun t => direct f t == byExterior f t

theorem prices :
    (ordinaryTriples.length == 20 && exteriorTriples.length == 84 &&
      rows.length == 5 && rows.all check) = true := by decide +kernel

def separate : Factorization := [
  [129, 6, 264, 48, 576, 3072, 12288, 49152],
  [257, 8194, 32772, 40, 80, 1152, 2560, 20480],
  [513, 34, 12, 4112, 32832, 1280, 2176, 24576],
  [1025, 130, 260, 2056, 528, 4128, 16448, 40960],
  [2049, 514, 132, 1032, 16400, 288, 8256, 36864],
  [4097, 10, 20, 16416, 2112, 640, 9216, 33024],
  [8193, 18, 516, 32776, 96, 384, 6144, 17408],
  [16385, 2050, 8196, 24, 544, 320, 4224, 33792],
  [32769, 4098, 36, 520, 272, 1088, 8320, 18432],
  [3, 16388, 72, 2064, 8224, 768, 5120, 32896],
  [65, 1026, 4100, 16392, 144, 2080, 8448, 33280],
  [33, 16386, 68, 136, 8208, 1536, 4352, 34816],
  [17, 32770, 2052, 8200, 1056, 192, 4608, 16640],
  [9, 258, 1028, 32784, 160, 4160, 10240, 16896],
  [5, 66, 4104, 1040, 32800, 2304, 8704, 16512]]

def crossing : Factorization := [
  [129, 66, 12, 2064, 1056, 768, 12288, 49152],
  [257, 2050, 36, 520, 80, 1152, 20480, 40960],
  [513, 18, 132, 2056, 96, 1280, 24576, 36864],
  [1025, 130, 4100, 16392, 528, 8224, 32832, 2304],
  [2049, 8194, 16388, 136, 4112, 32800, 320, 1536],
  [4097, 514, 68, 264, 48, 9216, 18432, 32896],
  [8193, 258, 20, 72, 4128, 640, 17408, 34816],
  [16385, 10, 8196, 272, 160, 2112, 4608, 33792],
  [32769, 6, 8200, 144, 544, 1088, 6144, 16640],
  [5, 32770, 40, 8208, 192, 3072, 4352, 16896],
  [9, 34, 2052, 16400, 8256, 384, 5120, 33280],
  [3, 260, 1032, 32784, 2080, 16448, 4224, 8704],
  [33, 16386, 516, 32776, 1040, 4160, 2176, 8448],
  [17, 1026, 32772, 4104, 288, 576, 10240, 16512],
  [65, 4098, 1028, 24, 16416, 2560, 8320, 33024]]

-- A = 123 and B = 456. T is the new block through vertex 7.
-- A successful layout also uses 124 and 356 and the block on 9,10,12.
def exampleCheck (fs : Factorization) (t : Nat) (j : Bool) : Bool :=
  let core := fs.map (List.filter (inside 127))
  let doubles := (core.filter (fun es => es.length == 2)).map (fun es => es.sum)
  let odds := exteriorTriples.filter fun a => WildProfile.pop 3 (a &&& 3968) % 2 == 1
  let blocks := [1, 22, 104, t, 5632, 65408 ^^^ t ^^^ 5632]
  valid fs && core.all (fun es => es.length ≤ 2) &&
    !closed fs 15 && !closed fs 113 &&
    (core.filter (· == [])).length == 2 &&
    (doubles.filter (· &&& 1 == 1)).length == 3 &&
    (doubles.filter (fun e => e &&& 1 == 0 && [6, 10, 12].contains (e &&& 14))).length == 1 &&
    (core.any fun es => es.length == 2 && es.any (inside 14) && es.any (inside 112)) == j &&
    odds.length == 40 && odds.all (marked fs) &&
    (exteriorTriples.filter (marked fs)).length == 42 &&
    blocks.sum == 65535 && blocks.foldl (· ||| ·) 0 == 65535 &&
    (blocks.drop 1).all (fun b => WildProfile.pop 4 b == 3) &&
    blocks.all fun a => blocks.all fun b => a == b || !closed fs (a ||| b)

theorem separateTrap : exampleCheck separate 2432 true = true := by decide +kernel
theorem crossingTrap : exampleCheck crossing 8576 false = true := by decide +kernel

end WildRegroup42
