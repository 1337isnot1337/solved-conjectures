-- NSXSHINOBI with Codex, solved-conjectures #1268 (MIT).
-- https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af8fd609e0eba57bddfec4482f4bd5/research/babson-steingrimsson-integrality/Test.lean
-- Lean 4.35 port. Finite tests use only kernel reduction.

import Lean.Elab.Tactic.Decide
import Lean.Elab.Tactic.Omega

namespace VincularIntegrality

def bit (world index : Nat) : Nat := world / 2 ^ (5 - index) % 2

/-- At positions 6, 7 and their translates occur the two fillers of each gap. -/
def testerValue (world index : Nat) : Nat :=
  let band := index / 8
  let offset := index % 8
  if band < 3 ∧ 4 ≤ offset then
    if offset = 4 then 25 + 8 * band
    else if 6 ≤ offset then
      21 + 8 * band + (offset - 6) + 5 * bit world (2 * band + (offset - 6))
    else 20 - (5 * band + 4)
  else 20 - (5 * band + offset)

def testerIndices : List Nat := List.range 29

def lowIndices : List Nat := [0,1,2,3,5,8,9,10,11,13,16,17,18,19,21,24,25,26,27,28]

def sides (choice : Nat) (i : Nat) : Nat := choice / 2 ^ (2 - i) % 2

def fillIndices (choice : Nat) : List Nat :=
  [0,1,2,3,4,5,6 + sides choice 0,8,9,10,11,12,13,14 + sides choice 1,
    16,17,18,19,20,21,22 + sides choice 2,24,25,26,27,28]

def columnOf (choice world : Nat) : Nat :=
  let digit i := 2 * sides choice i + bit world (2 * i + sides choice i)
  16 * digit 0 + 4 * digit 1 + digit 2

def pickedWorld (column choice : Nat) : Nat :=
  let digit i := column / 4 ^ (2 - i) % 4
  let contribution i := digit i % 2 * 2 ^ (5 - (2 * i + sides choice i))
  contribution 0 + contribution 1 + contribution 2

def decSubseq (value : Nat → Nat) (upper : Nat) (length : Nat) :
    List Nat → List (List Nat)
  | [] => if length = 0 then [[]] else []
  | a :: as =>
    if length = 0 then [[]]
    else if as.length + 1 < length then []
    else
      let skipped := decSubseq value upper length as
      if value a < upper then
        (decSubseq value (value a) (length - 1) as).map (a :: ·) ++ skipped
      else skipped

theorem mem_decSubseq {value : Nat → Nat} {xs ys : List Nat} {upper length : Nat}
    (hsub : ys.Sublist xs) (hlen : ys.length = length)
    (hupper : ∀ a ∈ ys, value a < upper)
    (hdec : ys.Pairwise (fun a b => value b < value a)) :
    ys ∈ decSubseq value upper length xs := by
  induction hsub generalizing upper length with
  | slnil => simp_all [decSubseq]
  | cons a hsub ih =>
    rename_i ys xs
    by_cases e : length = 0
    · simp_all [decSubseq]
    · have hsize := hsub.length_le
      simp only [decSubseq, e, ite_false, Nat.not_lt.mpr (by omega : length ≤ xs.length + 1)]
      split
      · exact List.mem_append_right _ (ih hlen hupper hdec)
      · exact ih hlen hupper hdec
  | cons_cons a hsub ih =>
    rename_i ys xs
    have hsize := hsub.length_le
    have e : length ≠ 0 := by simp at hlen; omega
    have hsize' : ¬ xs.length + 1 < length := by simp at hlen; omega
    have ha := hupper a (by simp)
    have hd := List.pairwise_cons.mp hdec
    simp only [decSubseq, e, hsize', ha, ite_true, ite_false]
    apply List.mem_append_left
    apply List.mem_map.mpr
    refine ⟨ys, ih ?_ hd.1 hd.2, rfl⟩
    simp at hlen
    omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
theorem tester_dec20 : ∀ world : Fin 64,
    decSubseq (testerValue world) 100 20 testerIndices = [lowIndices] := by
  decide +kernel

end VincularIntegrality
