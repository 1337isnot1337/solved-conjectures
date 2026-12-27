import WildRegroup43

/-!
# Local checks for score 44

The search and its interpretation in terms of a general factorization
are in regroup44.md. These checks use the labels from that note.
-/

namespace WildRegroup44
open WildTraps WildRegroup42 WildRegroup43

set_option maxRecDepth 5000
set_option maxHeartbeats 6000000

-- Excess over the price minima, then charges for repeated odd marks.
theorem parityBudget (y u v e : Nat) (score : u + v + e = 44)
    (odd : 10 ≤ u ∧ 30 ≤ v) (price : 16 + y ≤ u + 2*e) :
    (u + 2*e - (16+y)) + (u-10) + 2*(v-30) + y = 2 := by
  omega

/-- Whenever an entry is nonempty, every ordinary interior edge of its
colour lies in one of the two sides. Test the five matching representatives
from the cut-price table on all splits. -/
def entryCost (f : List Nat) : Bool :=
  let pairs := f.filter (inside 126)
  let es := f.filter (inside 65408)
  let p := ((f.filter (fun e => e &&& 1 == 1)).sum) &&& 65408
  pairs.length + 2 == es.length + (p != 0).toNat &&
    splits.all fun a =>
      let b := 126 ^^^ a
      let nonempty := exteriorTriples.any fun t =>
        !closed [f] (1 ||| t) && !closed [f] (65408 ^^^ t) &&
        (closed [f] (a ||| t) || closed [f] (b ||| t))
      !nonempty || pairs.all fun e => inside a e || inside b e

theorem entryCostTable : rows.all entryCost = true := by decide +kernel

def exampleRows : Factorization := [
  [3072, 24576, 36864, 129, 258, 528, 12, 96],
  [2560, 257, 130, 1040, 4128, 8196, 16448, 32776],
  [49152, 513, 144, 320, 1028, 2080, 4098, 8200],
  [768, 1025, 136, 2064, 4160, 8224, 16386, 32772],
  [20480, 2049, 132, 272, 520, 1026, 8256, 32800],
  [1536, 8448, 16512, 4097, 2056, 32770, 68, 48],
  [4224, 17408, 34816, 8193, 260, 514, 40, 80],
  [1152, 10240, 33024, 16385, 544, 4112, 6, 72],
  [384, 5120, 8704, 32769, 2112, 16400, 10, 36],
  [12288, 16640, 33792, 65, 160, 516, 2050, 24],
  [1280, 18432, 32896, 33, 576, 4104, 8194, 20],
  [6144, 16896, 40960, 5, 192, 288, 1032, 18],
  [640, 4352, 3, 1056, 2052, 8208, 16392, 32832],
  [2176, 9216, 33280, 17, 264, 4100, 16416, 66],
  [2304, 4608, 8320, 9, 1088, 16388, 32784, 34]]

def testExample : Bool :=
  let fs := exampleRows
  let core := fs.map (List.filter (inside 127))
  let doubles := (core.filter fun es => es.length == 2).map List.sum
  let odd := exteriorTriples.filter fun t => WildProfile.pop 3 (t &&& 3968) % 2 == 1
  let legal := splits.filter fun a => !closed fs (1 ||| a) && !closed fs (127 ^^^ a)
  let balanced := fun (a : Nat) => doubles.countP fun e =>
    e &&& 1 == 0 && WildProfile.pop 3 (e &&& a) == 2
  let blocks := [1, 26, 100, 1664, 6400, 57344]
  valid fs && core.all (fun es => es.length ≤ 2) &&
    (core.filter (· == [])).length == 4 &&
    doubles.length == 10 && (doubles.filter (· &&& 1 == 1)).length == 5 &&
    legal.length == 5 && legal.contains 14 && balanced 14 == 1 &&
    (legal.all fun a => a == 14 || balanced a ≥ 3) &&
    (core.any fun es => es.length == 2 && es.any (inside 14) && es.any (inside 112)) &&
    odd.length == 40 && odd.all (marked fs) &&
    (exteriorTriples.filter (marked fs)).length == 44 &&
    (fs.map fun f => (exteriorTriples.filter (marked [f])).length).sum == 44 &&
    blocks.sum == 65535 && blocks.foldl (· ||| ·) 0 == 65535 &&
    (blocks.drop 1).all (fun b => WildProfile.pop 4 b == 3) &&
    blocks.all fun a => blocks.all fun b => a == b || !closed fs (a ||| b)

theorem exampleChecks : testExample = true := by decide +kernel

end WildRegroup44
