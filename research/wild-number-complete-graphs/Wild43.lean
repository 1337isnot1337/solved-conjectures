import WildExtensions

/-!
# Stars avoiding a legal score of 43 at a prescribed root

This uses the assignment columns and bit counts from WildExtensions.
The search on pairs and triples of stars is separate.
-/

namespace Wild43

open WildExtensions

-- Scores are 36 + h + 3j. A rooted double forbids exactly one split.
-- Since h ≤ 6, failure of a legal split means j ≥ 3, or j ≥ 2 and h ≥ 2,
-- or j ≥ 1 and h ≥ 5.
def misses (ds : List Column) (h : Counts) (a : Nat) : Nat :=
  let b := 126 ^^^ a
  let blocked := ds.foldl (fun m c => m ||| selectBits c
    (fun e => e == a + 1 || e == b + 1)) 0
  let j := tally (ds.map fun c => selectBits c fun e =>
    e &&& 1 == 0 && twoOrMore (e &&& a) && twoOrMore (e &&& b))
  blocked ||| j.three ||| (j.two &&& h.two) ||| (j.one &&& h.five)

def stars (r : Row) (absent : Nat) : Nat :=
  let n := lengthOf r
  let all := ones n
  let cs := columns r all
  let b := tally (cs.map (selectBits · (· == 0)))
  let repeated := edges.foldl (fun m e =>
    m ||| (tally (cs.map fun c => selectBits c (· == e))).two) 0
  let ds := ends r all cs
  let h := tally (ds.map fun c => selectBits c fun e => e &&& 1 != 0)
  let allowed := below all b (absent + 1) &&& (all ^^^ repeated)
  let bad := [14, 22, 26, 28, 38, 42, 44, 50, 52, 56].foldl
    (fun m a => m &&& misses ds h a) allowed
  population n bad + (if absent == 2 then population n (bad &&& b.one) else 0)

set_option maxHeartbeats 4000000
set_option maxRecDepth 4000

theorem rainbow : stars ⟨(0, 0), (0, 0), 0, 0, []⟩ 0 = 7680 := by decide +kernel
theorem rooted : stars ⟨(3, 12), (0, 0), 0, 0, []⟩ 1 = 14822 := by decide +kernel
theorem ordinary : stars ⟨(6, 24), (0, 0), 0, 0, []⟩ 1 = 16844 := by decide +kernel
theorem case1 : stars row1 2 = 20020 := by decide +kernel
theorem case2 : stars row2 2 = 23997 := by decide +kernel
theorem case3 : stars row3 2 = 25593 := by decide +kernel
theorem case4 : stars row4 2 = 23462 := by decide +kernel
theorem case5 : stars row5 2 = 26623 := by decide +kernel
theorem case6 : stars row6 2 = 18514 := by decide +kernel
theorem case7 : stars row7 2 = 26893 := by decide +kernel
theorem case8 : stars row8 2 = 19584 := by decide +kernel
theorem case9 : stars row9 2 = 15000 := by decide +kernel
theorem case10 : stars row10 2 = 7216 := by decide +kernel
theorem case11 : stars row11 2 = 31408 := by decide +kernel

end Wild43
