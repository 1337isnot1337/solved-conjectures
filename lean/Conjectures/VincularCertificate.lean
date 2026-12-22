-- NSXSHINOBI with Codex, solved-conjectures #1268 (MIT).
-- https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af8fd609e0eba57bddfec4482f4bd5/research/babson-steingrimsson-integrality/Certificate.lean
-- Lean 4.35 port. Finite tests use only kernel reduction.

import Lean.Elab.Tactic.Omega

namespace VincularIntegrality

/-- World bits are the left and right labels at each of three gaps. -/
def accepts (column world : Nat) : Bool :=
  ([0, 1, 2] : List Nat).all fun i =>
    let digit := column / 4 ^ (2 - i) % 4
    world / 2 ^ (5 - (2 * i + digit / 2)) % 2 == digit % 2

def selected : List Nat := [3, 5, 11, 14, 18, 20, 26, 31, 32, 38, 40, 45, 49, 55, 57, 60]

def numerator (world : Nat) : Nat := (selected.filter (fun c => accepts c world)).length

def target (world : Nat) : Nat := numerator world / 2

def row (world : Nat) : List Nat := (List.range 64).filter (fun c => accepts c world)

def evaluate (coefficient : Nat → Int) (world : Nat) : Int :=
  ((row world).map coefficient).sum

theorem parity : ∀ world : Fin 64, numerator world.val % 2 = 0 := by decide

theorem twice_target (world : Fin 64) : 2 * target world = numerator world := by
  have h := parity world
  unfold target
  omega

private theorem sum_nonneg (coefficient : Nat → Int) (xs : List Nat)
    (hn : ∀ i, 0 ≤ coefficient i) : 0 ≤ (xs.map coefficient).sum := by
  induction xs with
  | nil => simp
  | cons j tail ih => simpa only [List.map_cons, List.sum_cons] using Int.add_nonneg (hn j) ih

private theorem le_sum (coefficient : Nat → Int) (xs : List Nat)
    (hn : ∀ i, 0 ≤ coefficient i) {i : Nat} (hi : i ∈ xs) :
    coefficient i ≤ (xs.map coefficient).sum := by
  induction xs with
  | nil => simp at hi
  | cons j tail ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hi with rfl | hm
    · have h := sum_nonneg coefficient tail hn
      omega
    · have h := ih hm
      have h' := hn j
      omega

/-- An oddness certificate for all nonnegative integer decompositions of the table. -/
theorem no_integer_decomposition (coefficient : Nat → Int)
    (hn : ∀ column, 0 ≤ coefficient column)
    (he : ∀ world : Fin 64, evaluate coefficient world = target world) : False := by
  have forbid (world : Fin 64) (col : Nat) (hz : target world = 0)
      (hm : col ∈ row world) : coefficient col = 0 := by
    have h := le_sum coefficient (row world) hn hm
    have h' := he world
    have h'' := hn col
    unfold evaluate at h'
    omega
  have z0 := forbid 16 0 (by decide) (by decide)
  have z1 := forbid 2 1 (by decide) (by decide)
  have z2 := forbid 2 2 (by decide) (by decide)
  have z4 := forbid 13 4 (by decide) (by decide)
  have z6 := forbid 24 6 (by decide) (by decide)
  have z7 := forbid 13 7 (by decide) (by decide)
  have z9 := forbid 2 9 (by decide) (by decide)
  have z10 := forbid 2 10 (by decide) (by decide)
  have z12 := forbid 13 12 (by decide) (by decide)
  have z15 := forbid 13 15 (by decide) (by decide)
  have z16 := forbid 49 16 (by decide) (by decide)
  have z17 := forbid 35 17 (by decide) (by decide)
  have z21 := forbid 43 21 (by decide) (by decide)
  have z23 := forbid 43 23 (by decide) (by decide)
  have z25 := forbid 35 25 (by decide) (by decide)
  have z27 := forbid 35 27 (by decide) (by decide)
  have z29 := forbid 62 29 (by decide) (by decide)
  have z30 := forbid 62 30 (by decide) (by decide)
  have z33 := forbid 2 33 (by decide) (by decide)
  have z34 := forbid 2 34 (by decide) (by decide)
  have z35 := forbid 35 35 (by decide) (by decide)
  have z47 := forbid 13 47 (by decide) (by decide)
  have z48 := forbid 16 48 (by decide) (by decide)
  have z50 := forbid 16 50 (by decide) (by decide)
  have z51 := forbid 49 51 (by decide) (by decide)
  have z52 := forbid 24 52 (by decide) (by decide)
  have z53 := forbid 62 53 (by decide) (by decide)
  have z54 := forbid 24 54 (by decide) (by decide)
  have z58 := forbid 16 58 (by decide) (by decide)
  have z59 := forbid 49 59 (by decide) (by decide)
  have z61 := forbid 62 61 (by decide) (by decide)
  have z62 := forbid 62 62 (by decide) (by decide)
  have r6 := he 6
  change (([1, 2, 13, 14, 33, 34, 45, 46].map coefficient).sum) = 1 at r6
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, z1, z2, z33, z34, Int.zero_add, Int.add_zero] at r6
  have r7 := he 7
  change (([1, 3, 13, 15, 33, 35, 45, 47].map coefficient).sum) = 1 at r7
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, z1, z15, z33, z35, z47, Int.zero_add, Int.add_zero] at r7
  have r20 := he 20
  change (([0, 2, 12, 14, 48, 50, 60, 62].map coefficient).sum) = 1 at r20
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, z0, z2, z12, z48, z50, z62, Int.zero_add, Int.add_zero] at r20
  have r21 := he 21
  change (([0, 3, 12, 15, 48, 51, 60, 63].map coefficient).sum) = 1 at r21
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, z0, z12, z15, z48, z51, Int.zero_add, Int.add_zero] at r21
  have r22 := he 22
  change (([1, 2, 13, 14, 49, 50, 61, 62].map coefficient).sum) = 1 at r22
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, z1, z2, z50, z61, z62, Int.zero_add, Int.add_zero] at r22
  have r52 := he 52
  change (([16, 18, 28, 30, 48, 50, 60, 62].map coefficient).sum) = 1 at r52
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, z16, z30, z48, z50, z62, Int.zero_add, Int.add_zero] at r52
  have r54 := he 54
  change (([17, 18, 29, 30, 49, 50, 61, 62].map coefficient).sum) = 1 at r54
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, z17, z29, z30, z50, z61, z62, Int.zero_add, Int.add_zero] at r54
  have r26 := he 26
  change (([5, 6, 9, 10, 53, 54, 57, 58].map coefficient).sum) = 1 at r26
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, z6, z9, z10, z53, z54, z58, Int.zero_add, Int.add_zero] at r26
  have r29 := he 29
  change (([4, 7, 12, 15, 52, 55, 60, 63].map coefficient).sum) = 1 at r29
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, z4, z7, z12, z15, z52, Int.zero_add, Int.add_zero] at r29
  have r30 := he 30
  change (([5, 6, 13, 14, 53, 54, 61, 62].map coefficient).sum) = 1 at r30
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, z6, z53, z54, z61, z62, Int.zero_add, Int.add_zero] at r30
  have r59 := he 59
  change (([21, 23, 25, 27, 53, 55, 57, 59].map coefficient).sum) = 1 at r59
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, z21, z23, z25, z27, z53, z59, Int.zero_add, Int.add_zero] at r59
  have p : coefficient 46 + coefficient 63 = 0 := by omega
  have q : coefficient 13 + coefficient 28 = 0 := by omega
  have h46 := hn 46
  have h63 := hn 63
  have h13 := hn 13
  have h28 := hn 28
  omega

end VincularIntegrality
