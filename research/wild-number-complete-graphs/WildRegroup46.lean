import WildRegroup43

/-!
# Local checks for four unbalanced doubles

The search and its interpretation in terms of a general factorization
are in regroup46.md. These checks use the labels from that note.
-/

namespace WildRegroup46
open WildTraps WildRegroup42 WildRegroup43

set_option maxRecDepth 5000
set_option maxHeartbeats 6000000

-- The h root doubles and j+k ordinary doubles use h+2(j+k)
-- of the fifteen ordinary edges.
theorem upperRows (h j k : Nat) (edges : h + 2*(j+k) ≤ 15)
    (four : 4 ≤ k) (high : 45 ≤ 36 + h + 3*j) :
    k = 4 ∧ ((h = 0 ∧ j = 3) ∨ (h = 3 ∧ j = 2) ∨ (h = 1 ∧ j = 3)) := by
  omega

/-- For a target containing a inside and b one-point marks, charge
repetitions beyond these required occurrences. -/
theorem parityBudget (s y u v e a b : Nat) (score : u + v + e = s)
    (odd : a ≤ u ∧ b ≤ v) (high : 28 ≤ s) (price : s - 28 + y ≤ u + 2*e) :
    (u + 2*e - (s-28+y)) + (u-a) + 2*(v-b) + y + a + 2*b = s + 28 := by
  omega

/-- All triples on seven points. For a pair of excluded exterior
points, count the lost marks in O, D and J. In D the pair can be
the two exterior mates (bits 1 and 2). In J it must be an edge. -/
theorem sevenLosses :
    ((WildProfile.sets 2).all fun pair =>
      let lost := fun (k : WildProfile.Kind) => k.marks.countP fun t => t &&& pair != 0
      let o := WildProfile.kinds[0]
      let d := WildProfile.kinds[3]
      let j := WildProfile.kinds[4]
      1 ≤ lost o && 1 ≤ lost d && 3 ≤ lost j &&
        (lost d != 1 || pair == 6 || d.edges.contains pair) &&
        (lost j != 3 || j.edges.contains pair)) = true := by
  decide +kernel

def exampleRows : Factorization := [
  [1280, 16896, 34816, 129, 4098, 8196, 40, 80],
  [1536, 20480, 40960, 257, 136, 2064, 34, 68],
  [3072, 24576, 36864, 513, 130, 272, 12, 96],
  [640, 1025, 288, 2052, 4104, 8194, 16448, 32784],
  [768, 2049, 132, 1040, 4160, 8224, 16386, 32776],
  [2560, 16512, 33792, 4097, 264, 8256, 18, 36],
  [2304, 4608, 17408, 8193, 192, 32800, 10, 20],
  [5120, 10240, 33280, 16385, 160, 320, 6, 24],
  [384, 6144, 8704, 32769, 1028, 16392, 66, 48],
  [1152, 16640, 65, 528, 2050, 4128, 8200, 32772],
  [4224, 18432, 3, 260, 520, 1056, 8208, 32832],
  [4352, 8320, 17, 544, 1088, 2056, 16388, 32770],
  [8448, 32896, 9, 516, 1026, 2112, 4112, 16416],
  [12288, 49152, 5, 144, 258, 576, 1032, 2080],
  [2176, 9216, 33024, 33, 514, 4100, 16400, 72]]

def testExample : Bool :=
  let fs := exampleRows
  let core := fs.map (List.filter (inside 127))
  let doubles := (core.filter fun es => es.length == 2).map List.sum
  let odd := exteriorTriples.filter fun t => WildProfile.pop 3 (t &&& 3968) % 2 == 1
  let legal := splits.filter fun a => !closed fs (1 ||| a) && !closed fs (127 ^^^ a)
  let balanced := fun (a : Nat) => doubles.countP fun e =>
    e &&& 1 == 0 && WildProfile.pop 3 (e &&& a) == 2
  let blocks := [1, 26, 100, 2688, 5376, 57344]
  valid fs && core.all (fun es => es.length ≤ 2) &&
    (core.filter (· == [])).length == 2 &&
    doubles.length == 8 && (doubles.filter (· &&& 1 == 1)).length == 1 &&
    legal.length == 9 && legal.contains 14 && balanced 14 == 3 &&
    (legal.all fun a => balanced a ≥ 3) &&
    (core.any fun es => es.length == 2 && es.any (inside 14) && es.any (inside 112)) &&
    odd.length == 40 && odd.all (marked fs) &&
    (exteriorTriples.filter (marked fs)).length == 46 &&
    (fs.map fun f => (exteriorTriples.filter (marked [f])).length).sum == 46 &&
    blocks.sum == 65535 && blocks.foldl (· ||| ·) 0 == 65535 &&
    (blocks.drop 1).all (fun b => WildProfile.pop 4 b == 3) &&
    blocks.all fun a => blocks.all fun b => a == b || !closed fs (a ||| b)

theorem exampleChecks : testExample = true := by decide +kernel

end WildRegroup46
