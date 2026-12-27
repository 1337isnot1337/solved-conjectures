import WildTraps

/-!
# One exchange can be necessary for score 42

The example in pivot42.cpp, grouped by colour. Each edge is the sum of the
two endpoint bits as in WildTraps. Vertex 0 is the root. The rainbow set
has mask 63. Its ten direct extensions all have best legal score 45.
-/

namespace WildPivot42
open WildTraps

def witness : Factorization := [
  [3, 384, 516, 1088, 2080, 12288, 16392, 32784],
  [5, 258, 1040, 2176, 4608, 8224, 16448, 32776],
  [6, 65, 264, 640, 3072, 4128, 16400, 40960],
  [9, 66, 260, 2064, 4224, 9216, 16416, 33280],
  [10, 68, 129, 768, 1056, 8208, 20480, 34816],
  [12, 130, 544, 1280, 2049, 4112, 24576, 32832],
  [17, 160, 320, 1026, 2560, 4100, 8200, 49152],
  [18, 136, 513, 1028, 4352, 8256, 18432, 32800],
  [20, 96, 514, 1152, 2056, 8448, 16385, 36864],
  [24, 288, 1536, 2112, 4097, 8196, 16512, 32770],
  [33, 80, 132, 520, 4098, 10240, 17408, 33024],
  [34, 192, 272, 2052, 4104, 8193, 16896, 33792],
  [36, 144, 576, 1032, 6144, 8194, 16640, 32769],
  [40, 528, 1025, 2304, 4160, 8320, 16386, 32772],
  [48, 72, 257, 2050, 5120, 8704, 16388, 32896]]

-- Evaluate the side {x,y,z} inside a seven-set of mask s containing 0.
-- A tripled colour or forbidden split receives the sentinel 100.
def score (s x y z : Nat) : Nat :=
  let a := bit x + bit y + bit z
  let es := witness.map (List.filter (inside s))
  if es.any (fun f => f.length > 2) || closed witness (a + 1) ||
      closed witness (s ^^^ a) then 100
  else
    let ds := (es.filter (fun f => f.length == 2)).map List.sum
    let pairs := [bit x + bit y, bit x + bit z, bit y + bit z]
    let h := (ds.filter (fun e => e &&& 1 == 1)).length
    let j := (ds.filter (fun e => e &&& 1 == 0 && pairs.contains (e &&& a))).length
    36 + h + 3*j

-- Choose the two partners of x among 1..5 in all ten ways.
def best45 (x : Nat) : Bool :=
  let scores := (List.range 5).flatMap fun i =>
    (List.range i).map fun j => score (63 + bit x) x (i+1) (j+1)
  scores.length == 10 && scores.contains 45 && scores.all (fun s => s >= 45)

set_option maxRecDepth 4000
set_option maxHeartbeats 4000000

theorem factorization : valid witness = true := by decide +kernel

theorem rainbow : witness.all (fun f => (f.filter (inside 63)).length == 1) = true := by
  decide +kernel

theorem allExtensions : (List.range 10).all (fun i => best45 (6+i)) = true := by
  decide +kernel

theorem exchange : score (31 + bit 7 + bit 14) 1 2 14 = 42 := by decide +kernel

end WildPivot42
