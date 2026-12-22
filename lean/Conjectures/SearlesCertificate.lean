/-
Eight-atom counterexample, certificate and original Lean proof by @farilyaz.
https://github.com/farilyaz/MathProofs/blob/61082fc8258430363ce9f41dd2bdd6e5c6b07da9/conjectures/searles-counterexample/SearlesCertificate.lean
Adapted for the shared package with an explicit finite-set count.

MIT License

Copyright (c) 2026 farilyaz

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Data.Finset.Card

namespace Searles

abbrev Mask := Nat
abbrev Pair := Mask × Mask

def weights : List Nat := [35, 73, 96, 143, 192, 402, 420, 804]
def masks : List Mask := List.range 256

def subsetSum : List Nat → Mask → Nat
  | [], _ => 0
  | value :: rest, mask =>
    (if mask % 2 == 1 then value else 0) + subsetSum rest (mask / 2)

def adjacent (order : List α) : List (α × α) :=
  order.zip (order.drop 1)

def representedBy (w : List Nat) (order : List Mask) : Bool :=
  (w.length == 8) && w.all (fun x => 0 < x) &&
  (order.length == 256) &&
  ((order.foldl (fun seen mask => seen ||| (1 <<< mask)) 0) == 2^256 - 1) &&
  (adjacent (order.map (subsetSum w))).all (fun (a, b) => a < b)

/-- All common translates by unused atoms, including the empty translate. -/
def translates (p : Pair) : List Pair :=
  let used := p.1 ||| p.2
  let common := (List.range 8).foldl (fun choices i =>
    if used.testBit i then choices
    else choices ++ choices.map (fun c => c ||| (1 <<< i))) [0]
  common.map fun c => (p.1 ||| c, p.2 ||| c)

def flippablePairs (order : List Mask) : List Pair :=
  let edges := adjacent order
  edges.filter (fun p => (p.1 &&& p.2 == 0) && (translates p).all edges.contains)

/-- The definition with explicit quantification over common translates. -/
def Flippable (order : List Mask) (p : Pair) : Prop :=
  p ∈ adjacent order ∧ p.1 &&& p.2 = 0 ∧
    ∀ t ∈ translates p, t ∈ adjacent order

theorem mem_flippablePairs (order : List Mask) (p : Pair) :
    p ∈ flippablePairs order ↔ Flippable order p := by
  simp [flippablePairs, Flippable, List.all_eq_true]

/-- Switch the side of a disjoint pair in every common translate. -/
def flipMask (p : Pair) (mask : Mask) : Mask :=
  let used := p.1 ||| p.2
  if mask &&& used == p.1 then (mask ^^^ p.1) ||| p.2
  else if mask &&& used == p.2 then (mask ^^^ p.2) ||| p.1
  else mask

def flippedOrder (order : List Mask) (p : Pair) : List Mask :=
  order.map (flipMask p)

/-- Subset masks in increasing order of the proposed weight sums. -/
def originalOrder : List Mask := [
  0, 1, 2, 4, 3, 5, 8, 6, 9, 16, 7, 10, 17, 12, 11, 18,
  13, 20, 19, 14, 21, 24, 15, 22, 25, 23, 32, 26, 64, 28, 33, 27,
  65, 29, 34, 66, 36, 30, 35, 68, 67, 37, 31, 40, 69, 72, 38, 41,
  70, 48, 73, 39, 80, 42, 71, 49, 74, 44, 81, 43, 76, 50, 75, 45,
  82, 52, 77, 51, 84, 46, 83, 53, 78, 56, 85, 47, 88, 54, 79, 57,
  86, 89, 55, 128, 58, 87, 96, 90, 60, 129, 59, 92, 97, 91, 61, 130,
  93, 98, 132, 62, 131, 100, 94, 99, 133, 63, 136, 101, 95, 104, 134, 137,
  102, 144, 105, 135, 112, 138, 103, 145, 106, 140, 113, 139, 108, 146, 107, 141,
  114, 148, 109, 147, 116, 142, 115, 149, 110, 152, 117, 143, 120, 150, 111, 153,
  118, 121, 151, 160, 154, 119, 192, 122, 156, 161, 155, 124, 193, 123, 157, 162,
  125, 194, 164, 158, 163, 196, 126, 195, 165, 159, 168, 197, 127, 200, 166, 169,
  198, 176, 201, 167, 208, 170, 199, 177, 202, 172, 209, 171, 204, 178, 203, 173,
  210, 180, 205, 179, 212, 174, 211, 181, 206, 184, 213, 175, 216, 182, 207, 185,
  214, 217, 183, 186, 215, 224, 218, 188, 187, 220, 225, 219, 189, 221, 226, 190,
  228, 222, 227, 191, 229, 223, 232, 230, 233, 240, 231, 234, 241, 236, 235, 242,
  237, 244, 243, 238, 245, 248, 239, 246, 249, 247, 250, 252, 251, 253, 254, 255
]

/-- Positive integer weights for the orders across the corresponding walls. -/
def witnesses : List (Pair × List Nat) := [
  ((23, 32), [16, 32, 42, 62, 84, 173, 182, 348]),
  ((28, 33), [14, 30, 40, 60, 80, 165, 174, 332]),
  ((29, 34), [20, 38, 52, 78, 104, 215, 226, 432]),
  ((32, 26), [12, 24, 32, 48, 64, 137, 142, 272]),
  ((35, 68), [18, 36, 46, 70, 94, 199, 206, 396]),
  ((39, 80), [18, 36, 48, 70, 94, 199, 206, 396]),
  ((40, 69), [16, 34, 44, 68, 90, 189, 196, 376]),
  ((41, 70), [22, 42, 56, 86, 114, 239, 248, 476]),
  ((44, 81), [16, 34, 46, 68, 90, 191, 198, 380]),
  ((45, 82), [22, 42, 58, 86, 114, 241, 250, 480]),
  ((48, 73), [12, 26, 34, 50, 68, 143, 148, 284]),
  ((49, 74), [18, 34, 46, 68, 92, 193, 200, 384]),
  ((55, 128), [16, 32, 42, 62, 84, 175, 182, 348]),
  ((60, 129), [14, 30, 40, 60, 80, 167, 174, 332]),
  ((61, 130), [20, 38, 52, 78, 104, 217, 226, 432]),
  ((66, 36), [14, 30, 38, 58, 78, 161, 170, 324]),
  ((70, 48), [14, 30, 40, 58, 78, 163, 172, 328]),
  ((72, 38), [18, 36, 48, 74, 98, 205, 216, 412]),
  ((76, 50), [18, 36, 50, 74, 98, 205, 216, 412]),
  ((80, 42), [14, 28, 38, 56, 76, 157, 166, 316]),
  ((98, 132), [14, 30, 38, 58, 78, 165, 172, 328]),
  ((102, 144), [14, 30, 40, 58, 78, 165, 172, 328]),
  ((104, 134), [18, 36, 48, 74, 98, 207, 216, 412]),
  ((108, 146), [18, 36, 50, 74, 98, 207, 216, 412]),
  ((112, 138), [14, 28, 38, 56, 76, 159, 166, 316]),
  ((128, 58), [12, 24, 32, 48, 64, 135, 142, 272]),
  ((130, 93), [12, 27, 34, 51, 68, 145, 151, 290]),
  ((131, 100), [18, 36, 46, 70, 94, 195, 204, 392]),
  ((135, 112), [18, 36, 48, 70, 94, 197, 206, 396]),
  ((136, 101), [16, 34, 44, 68, 90, 187, 196, 376]),
  ((137, 102), [22, 42, 56, 86, 114, 237, 248, 476]),
  ((140, 113), [16, 34, 46, 68, 90, 189, 198, 380]),
  ((141, 114), [22, 42, 58, 86, 114, 239, 250, 480]),
  ((144, 105), [12, 26, 34, 50, 68, 141, 148, 284]),
  ((145, 106), [18, 34, 46, 68, 92, 191, 200, 384])
]

/-- A positive integer multiple of the point on the segment where the gap vanishes. -/
def wallWeights (p : Pair) (w : List Nat) : List Nat :=
  let originalGap := subsetSum weights p.2 - subsetSum weights p.1
  let reversedGap := subsetSum w p.1 - subsetSum w p.2
  weights.zipWith (fun old new => reversedGap * old + originalGap * new) w

def wallVerified (p : Pair) (w : List Nat) : Bool :=
  let wall := wallWeights p w
  wall.all (fun x => 0 < x) &&
  (adjacent (originalOrder.map fun mask => (mask, subsetSum wall mask))).all
    (fun ((a, left), (b, right)) =>
    if (a &&& (255 ^^^ b), b &&& (255 ^^^ a)) == p
    then left == right
    else left < right)

set_option maxRecDepth 8192
set_option maxHeartbeats 0

theorem original_order_verified : representedBy weights originalOrder = true := by
  decide +kernel

theorem exact_flippable_count : (flippablePairs originalOrder).length = 35 := by
  decide +kernel

theorem all_pairs_have_witnesses :
    (flippablePairs originalOrder).all (witnesses.map Prod.fst).contains = true ∧
    (witnesses.map Prod.fst).Nodup ∧ witnesses.length = 35 := by
  decide +kernel

theorem every_flip_represented :
    witnesses.all (fun (pair, w) => representedBy w (flippedOrder originalOrder pair)) = true := by
  decide +kernel

theorem every_wall_verified :
    witnesses.all (fun (pair, w) => wallVerified pair w) = true := by
  decide +kernel

theorem distinct_flipped_orders :
    (witnesses.map fun row => flippedOrder originalOrder row.1).Nodup := by
  decide +kernel

theorem no_boundary_pair : ¬ Flippable originalOrder (0, 1) := by
  rw [← mem_flippablePairs]
  decide +kernel

theorem every_flippable_pair_has_verified_wall {pair : Pair}
    (flips : Flippable originalOrder pair) :
    ∃ w : List Nat,
      representedBy w (flippedOrder originalOrder pair) = true ∧
      wallVerified pair w = true := by
  have member := (mem_flippablePairs originalOrder pair).mpr flips
  have inKeys : pair ∈ witnesses.map Prod.fst := by
    simpa only [List.contains_iff_mem] using
      (List.all_eq_true.mp all_pairs_have_witnesses.1) pair member
  obtain ⟨⟨key, witness⟩, rowMember, rfl⟩ := List.mem_map.mp inKeys
  exact ⟨witness, (List.all_eq_true.mp every_flip_represented) _ rowMember,
    (List.all_eq_true.mp every_wall_verified) _ rowMember⟩

/-- The count is of distinct pairs. The flips and wall witnesses are
certified on the eight-bit representation of subsets. -/
theorem exceeds_prediction :
    representedBy weights originalOrder = true ∧
    ∃ P : Finset Pair, P.card = 35 ∧ Nat.fib (8 + 1) < P.card ∧
      (∀ p, p ∈ P ↔ Flippable originalOrder p) ∧
      ∀ p ∈ P, ∃ w, representedBy w (flippedOrder originalOrder p) = true ∧
        wallVerified p w = true := by
  have distinct : (flippablePairs originalOrder).Nodup := by decide +kernel
  have ct := (List.toFinset_card_of_nodup distinct).trans exact_flippable_count
  refine ⟨original_order_verified, _, ct, by rw [ct]; decide, ?_, ?_⟩
  · intro p
    rw [List.mem_toFinset, mem_flippablePairs]
  · exact fun p hp => every_flippable_pair_has_verified_wall
      ((mem_flippablePairs _ p).mp (List.mem_toFinset.mp hp))

end Searles
