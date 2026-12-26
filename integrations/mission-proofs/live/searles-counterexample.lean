import Mathlib
import Definitions.Def_Prove2MeSearlesFacets
set_option autoImplicit true
open scoped Classical
open Filter Topology
open Prove2MeSearlesFacets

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


def natW : Fin 8 → ℕ := ![35,73,96,143,192,402,420,804]
def maskFinset (m : ℕ) : Finset (Fin 8) :=
  Finset.univ.filter (fun i => m.testBit i.val)
def finsetMask (s : Finset (Fin 8)) : ℕ :=
  ∑ i ∈ s, 2 ^ i.val

theorem maskFinset_finsetMask : ∀ s : Finset (Fin 8), maskFinset (finsetMask s) = s := by
  decide +kernel

theorem finsetMask_lt : ∀ s : Finset (Fin 8), finsetMask s < 256 := by
  decide +kernel

theorem finsetMask_maskFinset : ∀ m ∈ Finset.range 256, finsetMask (maskFinset m) = m := by
  decide +kernel

theorem subsetSum_eq_sum_natW :
    ∀ m ∈ Finset.range 256,
      subsetSum weights m = ∑ i ∈ maskFinset m, natW i := by
  decide +kernel

theorem witness_pairs_in_adjacent :
    ∀ row ∈ witnesses, row.1 ∈ adjacent originalOrder := by
  decide +kernel

theorem witness_pairs_nodup :
    (witnesses.map (fun r => r.1)).Nodup := by
  decide +kernel

theorem witness_pairs_not_swap :
    ∀ r1 ∈ witnesses, ∀ r2 ∈ witnesses,
      r1.1 ≠ r2.1 → r1.1.1 ≠ r2.1.2 ∨ r1.1.2 ≠ r2.1.1 := by
  decide +kernel

theorem witness_weight_lt :
    ∀ row ∈ witnesses,
      subsetSum weights row.1.1 < subsetSum weights row.1.2 := by
  decide +kernel

theorem witness_wall_pos :
    ∀ row ∈ witnesses, ∀ i : Fin 8,
      0 < (wallWeights row.1 row.2).getD i.val 0 := by
  decide +kernel

theorem witness_wall_len :
    ∀ row ∈ witnesses, (wallWeights row.1 row.2).length = 8 := by
  decide +kernel

theorem originalOrder_idx_get :
    ∀ m : Fin 256, originalOrder.getD (originalOrder.idxOf m.val) 0 = m.val := by
  decide +kernel

theorem originalOrder_idx_lt :
    ∀ m : Fin 256, originalOrder.idxOf m.val < 256 := by
  decide +kernel

theorem originalOrder_mono :
    ∀ i j : Fin 256, i.val < j.val →
      subsetSum weights (originalOrder.getD i.val 0) <
        subsetSum weights (originalOrder.getD j.val 0) := by
  decide +kernel

theorem witness_wall_adjacent :
    ∀ row ∈ witnesses, ∀ k : Fin 255,
      let wall := wallWeights row.1 row.2
      let a := originalOrder.getD k.val 0
      let b := originalOrder.getD (k.val + 1) 0
      ((a &&& (255 ^^^ b), b &&& (255 ^^^ a)) = row.1 ∧
        subsetSum wall a = subsetSum wall b) ∨
      subsetSum wall a < subsetSum wall b := by
  decide +kernel

theorem witness_wall_no_consecutive :
    ∀ row ∈ witnesses, ∀ k : Fin 254,
      let wall := wallWeights row.1 row.2
      let a := originalOrder.getD k.val 0
      let b := originalOrder.getD (k.val + 1) 0
      let c := originalOrder.getD (k.val + 2) 0
      ¬ (subsetSum wall a = subsetSum wall b ∧
         subsetSum wall b = subsetSum wall c) := by
  decide +kernel

theorem witness_wall_p_equal :
    ∀ row ∈ witnesses,
      subsetSum (wallWeights row.1 row.2) row.1.1 =
        subsetSum (wallWeights row.1 row.2) row.1.2 := by
  decide +kernel

theorem witness_masks_lt :
    ∀ row ∈ witnesses, row.1.1 < 256 ∧ row.1.2 < 256 := by
  decide +kernel

theorem weights_sum_finset :
    ∀ s : Finset (Fin 8),
      subsetSum weights (finsetMask s) = ∑ i ∈ s, natW i := by
  decide +kernel

theorem witness_wall_sum_finset :
    ∀ row ∈ witnesses, ∀ s : Finset (Fin 8),
      subsetSum (wallWeights row.1 row.2) (finsetMask s) =
        ∑ i ∈ s, (wallWeights row.1 row.2).getD i.val 0 := by
  decide +kernel

end Searles

open Searles

namespace SearlesFacetsDraft

lemma weight_eq_natW (i : Fin 8) : weight i = (natW i : ℝ) := by
  fin_cases i <;> rfl

lemma total_weight_eq (s : Finset (Fin 8)) :
    total weight s = (subsetSum weights (finsetMask s) : ℝ) := by
  rw [Searles.weights_sum_finset s]
  simp only [total, weight_eq_natW]
  push_cast
  rfl

def wallVec (row : Searles.Pair × List ℕ) : Vector8 :=
  fun i => ((wallWeights row.1 row.2).getD i.val 0 : ℝ)

def wallNatSum (row : Searles.Pair × List ℕ) : ℕ :=
  ∑ i : Fin 8, (wallWeights row.1 row.2).getD i.val 0

noncomputable def wallPoint (row : Searles.Pair × List ℕ) : Vector8 :=
  fun i => wallVec row i / (wallNatSum row : ℝ)

lemma total_wall_eq (row : Searles.Pair × List ℕ) (hrow : row ∈ witnesses)
    (s : Finset (Fin 8)) :
    total (wallVec row) s =
      (subsetSum (wallWeights row.1 row.2) (finsetMask s) : ℝ) := by
  rw [Searles.witness_wall_sum_finset row hrow s]
  simp only [total, wallVec]
  push_cast
  rfl

lemma wallVec_sum_cast (row : Searles.Pair × List ℕ) :
    (∑ i : Fin 8, wallVec row i) = (wallNatSum row : ℝ) := by
  simp only [wallVec, wallNatSum]
  push_cast
  rfl

lemma wallNatSum_pos (row : Searles.Pair × List ℕ) (hrow : row ∈ witnesses) :
    0 < wallNatSum row := by
  unfold wallNatSum
  exact Finset.sum_pos (fun i _ => witness_wall_pos row hrow i) Finset.univ_nonempty

lemma witnesses_len : witnesses.length = 35 :=
  Searles.all_pairs_have_witnesses.2.2

def rowAt (i : Fin 35) : Searles.Pair × List ℕ :=
  witnesses.get ⟨i.val, by rw [witnesses_len]; exact i.isLt⟩

lemma rowAt_mem (i : Fin 35) : rowAt i ∈ witnesses := List.get_mem _ _

def wallVal (row : Searles.Pair × List ℕ) (k : ℕ) : ℕ :=
  subsetSum (wallWeights row.1 row.2) (originalOrder.getD k 0)

lemma nat_mono_adjacent (f : ℕ → ℕ) (h : ∀ k < 255, f k ≤ f (k + 1)) :
    ∀ {i j : ℕ}, i < j → j < 256 → f i ≤ f j := by
  have hrec : ∀ d (i : ℕ), i + d < 256 → f i ≤ f (i + d) := by
    intro d
    induction d with
    | zero =>
      intro i hi
      simp
    | succ d ih =>
      intro i hi
      have hprev := ih i (by omega)
      have hstep := h (i + d) (by omega)
      calc
        f i ≤ f (i + d) := hprev
        _ ≤ f (i + d + 1) := hstep
        _ = f (i + (d + 1)) := by rw [show i + d + 1 = i + (d + 1) by omega]
  intro i j hij hj
  have hji : j = i + (j - i) := by omega
  rw [hji]
  exact hrec (j - i) i (by omega)

lemma nat_mono_adjacent_strict (f : ℕ → ℕ)
    (h : ∀ k < 255, f k ≤ f (k + 1))
    (hno : ∀ k < 254, ¬ (f k = f (k + 1) ∧ f (k + 1) = f (k + 2)))
    {i j : ℕ} (hij : i < j) (hj : j < 256) :
    f i < f j ∨ (i + 1 = j ∧ f i = f j) := by
  have hle := nat_mono_adjacent f h hij hj
  rcases lt_or_eq_of_le hle with hlt | heq
  · left; exact hlt
  · right
    refine ⟨?_, heq⟩
    by_contra hne
    have hi2 : i + 2 ≤ j := by omega
    have h1 : f i ≤ f (i + 1) := nat_mono_adjacent f h (by omega) (by omega)
    have h2 : f (i + 1) ≤ f j := nat_mono_adjacent f h (by omega) hj
    have h3 : f i ≤ f (i + 2) := nat_mono_adjacent f h (by omega) (by omega)
    have h4 : f (i + 1) ≤ f (i + 2) := nat_mono_adjacent f h (by omega) (by omega)
    have h5 : f (i + 2) ≤ f j := by
      rcases eq_or_lt_of_le hi2 with heqij | hltij
      · rw [heqij]
      · exact nat_mono_adjacent f h hltij hj
    have hfi1 : f (i + 1) = f i := by
      apply le_antisymm
      · simpa [heq] using h2
      · exact h1
    have hfi2 : f (i + 2) = f i := by
      apply le_antisymm
      · simpa [heq] using h5
      · exact h3
    have hbad : f i = f (i + 1) ∧ f (i + 1) = f (i + 2) := by
      exact ⟨hfi1.symm, hfi1.trans hfi2.symm⟩
    exact hno i (by omega) hbad

lemma wallVal_le_succ (row : Searles.Pair × List ℕ) (hrow : row ∈ witnesses)
    {k : ℕ} (hk : k < 255) : wallVal row k ≤ wallVal row (k + 1) := by
  have h := witness_wall_adjacent row hrow ⟨k, hk⟩
  dsimp only at h
  rcases h with ⟨_, heq⟩ | hlt
  · exact le_of_eq heq
  · exact le_of_lt hlt

lemma wallVal_no_consec (row : Searles.Pair × List ℕ) (hrow : row ∈ witnesses)
    {k : ℕ} (hk : k < 254) :
    ¬ (wallVal row k = wallVal row (k + 1) ∧
       wallVal row (k + 1) = wallVal row (k + 2)) := by
  have h := witness_wall_no_consecutive row hrow ⟨k, hk⟩
  simpa [wallVal] using h

lemma wallVal_le (row : Searles.Pair × List ℕ) (hrow : row ∈ witnesses)
    {i j : ℕ} (hij : i < j) (hj : j < 256) : wallVal row i ≤ wallVal row j :=
  nat_mono_adjacent (wallVal row) (fun k hk => wallVal_le_succ row hrow hk) hij hj

lemma wallVal_strict_of_not_match (row : Searles.Pair × List ℕ) (hrow : row ∈ witnesses)
    {i j : ℕ} (hij : i < j) (hj : j < 256)
    (hne : (originalOrder.getD i 0 &&& (255 ^^^ originalOrder.getD j 0),
            originalOrder.getD j 0 &&& (255 ^^^ originalOrder.getD i 0)) ≠ row.1) :
    wallVal row i < wallVal row j := by
  have hres := nat_mono_adjacent_strict (wallVal row)
    (fun k hk => wallVal_le_succ row hrow hk)
    (fun k hk => wallVal_no_consec row hrow hk) hij hj
  rcases hres with hlt | ⟨hadj, heq⟩
  · exact hlt
  · exfalso
    have hi255 : i < 255 := by omega
    have had := witness_wall_adjacent row hrow ⟨i, hi255⟩
    dsimp only at had
    rcases had with ⟨hm, _⟩ | hlt
    · apply hne
      -- hm is about getD i and getD (i+1); replace i+1 by j
      have h1 : originalOrder.getD (i + 1) 0 = originalOrder.getD j 0 := by rw [hadj]
      have hm' : (originalOrder.getD i 0 &&& (255 ^^^ originalOrder.getD (i + 1) 0),
          originalOrder.getD (i + 1) 0 &&& (255 ^^^ originalOrder.getD i 0)) = row.1 := hm
      rw [h1] at hm'
      exact hm'
    · have hlt' : wallVal row i < wallVal row (i + 1) := hlt
      rw [hadj, ← heq] at hlt'
      exact lt_irrefl _ hlt'

lemma mask_subsetSum_lt_of_total_lt {a b : Finset (Fin 8)}
    (hab : total weight a < total weight b) :
    subsetSum weights (finsetMask a) < subsetSum weights (finsetMask b) := by
  have h := hab
  rw [total_weight_eq a, total_weight_eq b] at h
  exact_mod_cast h

lemma idx_lt_of_total_lt {a b : Finset (Fin 8)}
    (hab : total weight a < total weight b) :
    originalOrder.idxOf (finsetMask a) < originalOrder.idxOf (finsetMask b) := by
  have hsum := mask_subsetSum_lt_of_total_lt hab
  have ha_lt : finsetMask a < 256 := finsetMask_lt a
  have hb_lt : finsetMask b < 256 := finsetMask_lt b
  have hla := originalOrder_idx_lt ⟨finsetMask a, ha_lt⟩
  have hlb := originalOrder_idx_lt ⟨finsetMask b, hb_lt⟩
  have hga := originalOrder_idx_get ⟨finsetMask a, ha_lt⟩
  have hgb := originalOrder_idx_get ⟨finsetMask b, hb_lt⟩
  dsimp at hga hgb
  by_contra hnot
  have hle : originalOrder.idxOf (finsetMask b) ≤
      originalOrder.idxOf (finsetMask a) := Nat.le_of_not_lt hnot
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hmono := originalOrder_mono
      ⟨originalOrder.idxOf (finsetMask b), hlb⟩
      ⟨originalOrder.idxOf (finsetMask a), hla⟩ hlt
    have hmono' : subsetSum weights (finsetMask b) <
        subsetSum weights (finsetMask a) := by
      simpa only [hgb, hga] using hmono
    omega
  · have hget : originalOrder.getD (originalOrder.idxOf (finsetMask b)) 0 =
        originalOrder.getD (originalOrder.idxOf (finsetMask a)) 0 := by rw [heq]
    have : finsetMask b = finsetMask a := hgb.symm.trans (hget.trans hga)
    rw [this] at hsum
    omega

lemma wallVal_getD_idxMask (row : Searles.Pair × List ℕ) (s : Finset (Fin 8)) :
    wallVal row (originalOrder.idxOf (finsetMask s)) =
      subsetSum (wallWeights row.1 row.2) (finsetMask s) := by
  unfold wallVal
  have hget := originalOrder_idx_get ⟨finsetMask s, finsetMask_lt s⟩
  dsimp at hget
  rw [hget]

lemma wall_le_of_total_lt (row : Searles.Pair × List ℕ) (hrow : row ∈ witnesses)
    {a b : Finset (Fin 8)} (hab : total weight a < total weight b) :
    subsetSum (wallWeights row.1 row.2) (finsetMask a) ≤
      subsetSum (wallWeights row.1 row.2) (finsetMask b) := by
  have hidx := idx_lt_of_total_lt hab
  have hb_lt := originalOrder_idx_lt ⟨finsetMask b, finsetMask_lt b⟩
  have hle := wallVal_le row hrow hidx hb_lt
  rw [wallVal_getD_idxMask row a, wallVal_getD_idxMask row b] at hle
  exact hle

lemma wall_lt_of_total_lt_not_match (row : Searles.Pair × List ℕ) (hrow : row ∈ witnesses)
    {a b : Finset (Fin 8)} (hab : total weight a < total weight b)
    (hne : (finsetMask a &&& (255 ^^^ finsetMask b),
            finsetMask b &&& (255 ^^^ finsetMask a)) ≠ row.1) :
    subsetSum (wallWeights row.1 row.2) (finsetMask a) <
      subsetSum (wallWeights row.1 row.2) (finsetMask b) := by
  have hidx := idx_lt_of_total_lt hab
  have hb_lt := originalOrder_idx_lt ⟨finsetMask b, finsetMask_lt b⟩
  have hga := originalOrder_idx_get ⟨finsetMask a, finsetMask_lt a⟩
  have hgb := originalOrder_idx_get ⟨finsetMask b, finsetMask_lt b⟩
  dsimp at hga hgb
  have hidx' : originalOrder.idxOf (finsetMask a) < originalOrder.idxOf (finsetMask b) := hidx
  have hne' : (originalOrder.getD (originalOrder.idxOf (finsetMask a)) 0 &&&
        (255 ^^^ originalOrder.getD (originalOrder.idxOf (finsetMask b)) 0),
      originalOrder.getD (originalOrder.idxOf (finsetMask b)) 0 &&&
        (255 ^^^ originalOrder.getD (originalOrder.idxOf (finsetMask a)) 0)) ≠ row.1 := by
    simpa only [hga, hgb] using hne
  have hstrict := wallVal_strict_of_not_match row hrow hidx' hb_lt hne'
  rw [wallVal_getD_idxMask row a, wallVal_getD_idxMask row b] at hstrict
  exact hstrict


noncomputable def evalLin (v : Vector8) : Vector8 →ₗ[ℝ] ℝ where
  toFun x := ∑ i : Fin 8, v i * x i
  map_add' x y := by
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by
    simp [Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]

noncomputable def diffVec (p : Searles.Pair) : Vector8 := fun i =>
  (if p.1.testBit i.val then (1 : ℝ) else 0) -
    (if p.2.testBit i.val then (1 : ℝ) else 0)

noncomputable def diffLin (p : Searles.Pair) : Vector8 →ₗ[ℝ] ℝ := evalLin (diffVec p)
noncomputable def sumLin : Vector8 →ₗ[ℝ] ℝ := evalLin (fun _ => 1)

lemma evalLin_apply (v x : Vector8) :
    evalLin v x = ∑ i : Fin 8, v i * x i := rfl

lemma evalLin_diffVec (p : Searles.Pair) (x : Vector8) :
    diffLin p x = total x (maskFinset p.1) - total x (maskFinset p.2) := by
  have hbit (m : ℕ) : total x (maskFinset m) =
      ∑ i : Fin 8, if m.testBit i.val then x i else 0 := by
    simp [total, maskFinset, Finset.sum_filter]
  unfold diffLin diffVec
  rw [evalLin_apply]
  calc
    (∑ i : Fin 8, ((if p.1.testBit i.val then (1 : ℝ) else 0) -
        (if p.2.testBit i.val then (1 : ℝ) else 0)) * x i)
        = ∑ i : Fin 8, ((if p.1.testBit i.val then x i else 0) -
            (if p.2.testBit i.val then x i else 0)) := by
          apply Finset.sum_congr rfl
          intro i hi
          split_ifs <;> ring
    _ = (∑ i : Fin 8, if p.1.testBit i.val then x i else 0) -
          (∑ i : Fin 8, if p.2.testBit i.val then x i else 0) := by
          rw [Finset.sum_sub_distrib]
    _ = total x (maskFinset p.1) - total x (maskFinset p.2) := by
          rw [← hbit p.1, ← hbit p.2]

lemma sumLin_apply (x : Vector8) :
    sumLin x = ∑ i : Fin 8, x i := by
  simp [sumLin, evalLin_apply]

lemma testBit_finsetMask :
    ∀ (s : Finset (Fin 8)) (i : Fin 8),
      (finsetMask s).testBit i.val = decide (i ∈ s) := by
  decide +kernel

lemma maskFinset_and (x y : ℕ) :
    maskFinset (x &&& y) = maskFinset x ∩ maskFinset y := by
  ext i
  simp only [Finset.mem_inter, maskFinset, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [Nat.testBit_land]
  simp [Bool.and_eq_true]

lemma maskFinset_xor255 (y : ℕ) :
    maskFinset (255 ^^^ y) = Finset.univ \ maskFinset y := by
  ext i
  simp only [maskFinset, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Finset.mem_filter]
  rw [Nat.testBit_xor]
  have h255 : (255 : ℕ).testBit i.val = true := by
    fin_cases i <;> decide
  simp [h255]

lemma maskFinset_and_complement (x y : ℕ) :
    maskFinset (x &&& (255 ^^^ y)) = maskFinset x \ maskFinset y := by
  rw [maskFinset_and, maskFinset_xor255]
  ext i
  simp

lemma match_sdiff (p : Searles.Pair) (a b : Finset (Fin 8))
    (h : (finsetMask a &&& (255 ^^^ finsetMask b),
          finsetMask b &&& (255 ^^^ finsetMask a)) = p) :
    a \ b = maskFinset p.1 ∧ b \ a = maskFinset p.2 := by
  constructor
  · have h1 : finsetMask a &&& (255 ^^^ finsetMask b) = p.1 :=
      congrArg Prod.fst h
    calc
      a \ b = maskFinset (finsetMask a) \ maskFinset (finsetMask b) := by
        rw [maskFinset_finsetMask, maskFinset_finsetMask]
      _ = maskFinset (finsetMask a &&& (255 ^^^ finsetMask b)) := by
        rw [maskFinset_and_complement]
      _ = maskFinset p.1 := by rw [h1]
  · have h2 : finsetMask b &&& (255 ^^^ finsetMask a) = p.2 :=
      congrArg Prod.snd h
    calc
      b \ a = maskFinset (finsetMask b) \ maskFinset (finsetMask a) := by
        rw [maskFinset_finsetMask, maskFinset_finsetMask]
      _ = maskFinset (finsetMask b &&& (255 ^^^ finsetMask a)) := by
        rw [maskFinset_and_complement]
      _ = maskFinset p.2 := by rw [h2]

lemma total_sdiff_inter (x : Vector8) (a b : Finset (Fin 8)) :
    total x a = total x (a \ b) + total x (a ∩ b) := by
  conv_lhs => rw [← Finset.sdiff_union_inter a b]
  unfold total
  rw [Finset.sum_union]
  exact Finset.disjoint_sdiff_inter a b

lemma total_sub_diff (x : Vector8) (a b : Finset (Fin 8)) :
    total x a - total x b =
      total x (a \ b) - total x (b \ a) := by
  have ha := total_sdiff_inter x a b
  have hb := total_sdiff_inter x b a
  have hinter : a ∩ b = b ∩ a := Finset.inter_comm a b
  rw [ha, hb, hinter]
  ring

lemma match_total_diff (p : Searles.Pair) (a b : Finset (Fin 8))
    (h : (finsetMask a &&& (255 ^^^ finsetMask b),
          finsetMask b &&& (255 ^^^ finsetMask a)) = p)
    (x : Vector8) :
    total x a - total x b =
      total x (maskFinset p.1) - total x (maskFinset p.2) := by
  rw [total_sub_diff, (match_sdiff p a b h).1, (match_sdiff p a b h).2]

lemma total_wallPoint_eq (row : Searles.Pair × List ℕ) (hrow : row ∈ witnesses)
    (s : Finset (Fin 8)) :
    total (wallPoint row) s =
      (total (wallVec row) s) / (wallNatSum row : ℝ) := by
  have hW : (wallNatSum row : ℝ) ≠ 0 := by
    exact_mod_cast ne_of_gt (wallNatSum_pos row hrow)
  unfold total wallPoint
  rw [Finset.sum_div]


lemma wallPoint_mem_chamber (row : Searles.Pair × List ℕ) (hrow : row ∈ witnesses) :
    wallPoint row ∈ chamber := by
  have hWpos_nat := wallNatSum_pos row hrow
  have hWpos : (0 : ℝ) < (wallNatSum row : ℝ) := by exact_mod_cast hWpos_nat
  have hWne : (wallNatSum row : ℝ) ≠ 0 := ne_of_gt hWpos
  refine ⟨?_, ?_, ?_⟩
  · intro i
    unfold wallPoint
    apply div_nonneg
    · unfold wallVec
      exact Nat.cast_nonneg _
    · exact le_of_lt hWpos
  · calc
      (∑ i : Fin 8, wallPoint row i)
          = (∑ i : Fin 8, wallVec row i) / (wallNatSum row : ℝ) := by
              unfold wallPoint
              rw [Finset.sum_div]
      _ = (wallNatSum row : ℝ) / (wallNatSum row : ℝ) := by
              rw [wallVec_sum_cast]
      _ = 1 := div_self hWne
  · intro a b hab
    have hle_nat := wall_le_of_total_lt row hrow hab
    have hle_cast :
        (subsetSum (wallWeights row.1 row.2) (finsetMask a) : ℝ) ≤
          (subsetSum (wallWeights row.1 row.2) (finsetMask b) : ℝ) := by
      exact_mod_cast hle_nat
    have hta := total_wall_eq row hrow a
    have htb := total_wall_eq row hrow b
    have htot (s : Finset (Fin 8)) :
        total (wallPoint row) s =
          total (wallVec row) s / (wallNatSum row : ℝ) :=
      total_wallPoint_eq row hrow s
    rw [htot a, htot b, hta, htb]
    exact div_le_div_of_nonneg_right hle_cast (le_of_lt hWpos)

lemma wallPoint_l_zero (row : Searles.Pair × List ℕ) (hrow : row ∈ witnesses) :
    total (wallPoint row) (maskFinset row.1.1) -
      total (wallPoint row) (maskFinset row.1.2) = 0 := by
  have hWne : (wallNatSum row : ℝ) ≠ 0 := by
    exact_mod_cast ne_of_gt (wallNatSum_pos row hrow)
  have hp1 : row.1.1 < 256 := (witness_masks_lt row hrow).1
  have hp2 : row.1.2 < 256 := (witness_masks_lt row hrow).2
  have hw1 := total_wall_eq row hrow (maskFinset row.1.1)
  have hw2 := total_wall_eq row hrow (maskFinset row.1.2)
  have hm1 : finsetMask (maskFinset row.1.1) = row.1.1 :=
    Searles.finsetMask_maskFinset row.1.1 (Finset.mem_range.mpr hp1)
  have hm2 : finsetMask (maskFinset row.1.2) = row.1.2 :=
    Searles.finsetMask_maskFinset row.1.2 (Finset.mem_range.mpr hp2)
  rw [total_wallPoint_eq row hrow, total_wallPoint_eq row hrow,
    hw1, hw2, hm1, hm2]
  have heq : (subsetSum (wallWeights row.1 row.2) row.1.1 : ℝ) =
      (subsetSum (wallWeights row.1 row.2) row.1.2 : ℝ) := by
    exact_mod_cast witness_wall_p_equal row hrow
  rw [heq, sub_self]


lemma total_add_fun (x y : Vector8) (s : Finset (Fin 8)) :
    total (fun i => x i + y i) s = total x s + total y s := by
  simp [total, Finset.sum_add_distrib]

lemma total_smul_fun (c : ℝ) (v : Vector8) (s : Finset (Fin 8)) :
    total (fun i => c * v i) s = c * total v s := by
  simp [total, Finset.mul_sum]

lemma total_shift (x0 v : Vector8) (δ : ℝ) (s : Finset (Fin 8)) :
    total (fun i => x0 i + δ * v i) s =
      total x0 s + δ * total v s := by
  rw [total_add_fun, total_smul_fun]

lemma abs_total_le (v : Vector8) (s : Finset (Fin 8)) :
    |total v s| ≤ ∑ i : Fin 8, |v i| := by
  calc
    |total v s| = |∑ i ∈ s, v i| := rfl
    _ ≤ ∑ i ∈ s, |v i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i : Fin 8, |v i| := by
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ s)
        (fun i hi hni => abs_nonneg (v i))

lemma wallPoint_strict_of_total_lt_not_match (row : Searles.Pair × List ℕ)
    (hrow : row ∈ witnesses) {a b : Finset (Fin 8)}
    (hab : total weight a < total weight b)
    (hne : (finsetMask a &&& (255 ^^^ finsetMask b),
            finsetMask b &&& (255 ^^^ finsetMask a)) ≠ row.1) :
    total (wallPoint row) a < total (wallPoint row) b := by
  have hWpos : (0 : ℝ) < (wallNatSum row : ℝ) := by
    exact_mod_cast wallNatSum_pos row hrow
  have hlt := wall_lt_of_total_lt_not_match row hrow hab hne
  have hlt_cast :
      (subsetSum (wallWeights row.1 row.2) (finsetMask a) : ℝ) <
        (subsetSum (wallWeights row.1 row.2) (finsetMask b) : ℝ) := by
    exact_mod_cast hlt
  have hta := total_wall_eq row hrow a
  have htb := total_wall_eq row hrow b
  rw [total_wallPoint_eq row hrow a, total_wallPoint_eq row hrow b, hta, htb]
  exact div_lt_div_of_pos_right hlt_cast hWpos

lemma wallPoint_diff_zero_of_match (row : Searles.Pair × List ℕ)
    (hrow : row ∈ witnesses) {a b : Finset (Fin 8)}
    (h : (finsetMask a &&& (255 ^^^ finsetMask b),
          finsetMask b &&& (255 ^^^ finsetMask a)) = row.1) :
    total (wallPoint row) a - total (wallPoint row) b = 0 := by
  rw [match_total_diff row.1 a b h (wallPoint row)]
  exact wallPoint_l_zero row hrow

lemma shifted_mem_chamber (row : Searles.Pair × List ℕ)
    (hrow : row ∈ witnesses) (v : Vector8)
    (hsv : sumLin v = 0) (hdv : diffLin row.1 v = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, |δ| ≤ ε →
      let x : Vector8 := fun i => wallPoint row i + δ * v i
      x ∈ chamber ∧
        total x (maskFinset row.1.1) - total x (maskFinset row.1.2) = 0 := by
  let C : ℝ := ∑ i : Fin 8, |v i|
  let ε : ℝ := 1 / (4 * (wallNatSum row : ℝ) * (C + 1))
  have hWpos : (0 : ℝ) < (wallNatSum row : ℝ) := by
    exact_mod_cast wallNatSum_pos row hrow
  have hWne : (wallNatSum row : ℝ) ≠ 0 := ne_of_gt hWpos
  have hCnonneg : 0 ≤ C := by
    unfold C
    apply Finset.sum_nonneg
    intro i hi
    exact abs_nonneg (v i)
  have hC1 : 0 < C + 1 := by linarith
  have hεpos : 0 < ε := by
    unfold ε
    positivity
  have hεC1 : ε * (C + 1) = 1 / (4 * (wallNatSum row : ℝ)) := by
    unfold ε
    field_simp [hWne, ne_of_gt hC1]
  have hεC : ε * C ≤ 1 / (4 * (wallNatSum row : ℝ)) := by
    calc
      ε * C ≤ ε * (C + 1) := by
        exact mul_le_mul_of_nonneg_left (by linarith) (le_of_lt hεpos)
      _ = 1 / (4 * (wallNatSum row : ℝ)) := hεC1
  have hε2C : ε * (2 * C) ≤ 1 / (2 * (wallNatSum row : ℝ)) := by
    have hle : 2 * C ≤ 2 * (C + 1) := by linarith
    calc
      ε * (2 * C) ≤ ε * (2 * (C + 1)) :=
        mul_le_mul_of_nonneg_left hle (le_of_lt hεpos)
      _ = 1 / (2 * (wallNatSum row : ℝ)) := by
        have h2 : ε * (2 * (C + 1)) = 2 * (ε * (C + 1)) := by ring
        rw [h2, hεC1]
        field_simp [hWne]
        ring
  have hC_lt : ε * C < 1 / (wallNatSum row : ℝ) := by
    have hquarter : 1 / (4 * (wallNatSum row : ℝ)) =
        (1 / 4) * (1 / (wallNatSum row : ℝ)) := by
      field_simp [hWne]
    have hInvPos : 0 < 1 / (wallNatSum row : ℝ) := one_div_pos.mpr hWpos
    have hquarter_lt : 1 / (4 * (wallNatSum row : ℝ)) <
        1 / (wallNatSum row : ℝ) := by
      rw [hquarter]
      linarith
    linarith [hεC]
  refine ⟨ε, hεpos, ?_⟩
  intro δ hδ
  let x : Vector8 := fun i => wallPoint row i + δ * v i
  have hx0mem := wallPoint_mem_chamber row hrow
  have hx0sum : (∑ i : Fin 8, wallPoint row i) = 1 := hx0mem.2.1
  have hδv : |δ| ≤ ε := hδ
  have hsumv : (∑ i : Fin 8, v i) = 0 := by
    rw [← sumLin_apply v, hsv]
  have hδv_sum : (∑ i : Fin 8, δ * v i) = 0 := by
    rw [← Finset.mul_sum, hsumv, mul_zero]
  constructor
  · refine ⟨?_, ?_, ?_⟩
    · intro i
      have hvi_abs : |v i| ≤ C := by
        unfold C
        exact Finset.single_le_sum (fun j hj => abs_nonneg (v j))
          (Finset.mem_univ i)
      have hδvi : |δ * v i| ≤ ε * C := by
        rw [abs_mul]
        exact mul_le_mul hδv hvi_abs (abs_nonneg (v i)) (le_of_lt hεpos)
      have hδvi_le : δ * v i ≥ -(ε * C) := (abs_le.mp hδvi).1
      have hy : (1 : ℝ) ≤ wallVec row i := by
        unfold wallVec
        have hpos : 0 < (wallWeights row.1 row.2).getD i.val 0 :=
          witness_wall_pos row hrow i
        exact_mod_cast hpos
      have hydiv : 1 / (wallNatSum row : ℝ) ≤
          wallVec row i / (wallNatSum row : ℝ) :=
        div_le_div_of_nonneg_right hy (le_of_lt hWpos)
      have : 0 < wallVec row i / (wallNatSum row : ℝ) + δ * v i := by
        linarith [hydiv, hδvi_le, hC_lt]
      simpa [x, wallPoint] using (le_of_lt this)
    · calc
        (∑ i : Fin 8, x i)
            = (∑ i : Fin 8, wallPoint row i) + (∑ i : Fin 8, δ * v i) := by
              simp only [x]
              rw [Finset.sum_add_distrib]
        _ = 1 + 0 := by rw [hx0sum, hδv_sum]
        _ = 1 := by ring
    · intro a b hab
      have hmat_or : ((finsetMask a &&& (255 ^^^ finsetMask b),
          finsetMask b &&& (255 ^^^ finsetMask a)) = row.1) ∨
          ((finsetMask a &&& (255 ^^^ finsetMask b),
            finsetMask b &&& (255 ^^^ finsetMask a)) ≠ row.1) := by
        exact em _
      rcases hmat_or with hmat | hne
      · have hx0 : total (wallPoint row) a - total (wallPoint row) b = 0 :=
          wallPoint_diff_zero_of_match row hrow hmat
        have hx0eq : total (wallPoint row) a = total (wallPoint row) b :=
          sub_eq_zero.mp hx0
        have hvdiff : total v a - total v b = 0 := by
          rw [match_total_diff row.1 a b hmat v]
          have h := hdv
          rw [evalLin_diffVec] at h
          exact h
        have hveq : total v a = total v b := sub_eq_zero.mp hvdiff
        have hxa : total x a = total (wallPoint row) a + δ * total v a := by
          change total (fun i => wallPoint row i + δ * v i) a = _
          rw [total_shift]
        have hxb : total x b = total (wallPoint row) b + δ * total v b := by
          change total (fun i => wallPoint row i + δ * v i) b = _
          rw [total_shift]
        rw [hxa, hxb, hx0eq, hveq]
      · have hx0lt := wallPoint_strict_of_total_lt_not_match row hrow hab hne
        have hx0ge : 1 / (wallNatSum row : ℝ) ≤
            total (wallPoint row) b - total (wallPoint row) a := by
          have hlt_nat := wall_lt_of_total_lt_not_match row hrow hab hne
          have hge1 : (1 : ℝ) ≤
              (subsetSum (wallWeights row.1 row.2) (finsetMask b) : ℝ) -
                (subsetSum (wallWeights row.1 row.2) (finsetMask a) : ℝ) := by
            have hnat1 : subsetSum (wallWeights row.1 row.2) (finsetMask a) + 1 ≤
                subsetSum (wallWeights row.1 row.2) (finsetMask b) := by omega
            have hcast : ((subsetSum (wallWeights row.1 row.2) (finsetMask a) + 1 : ℕ) : ℝ) ≤
                (subsetSum (wallWeights row.1 row.2) (finsetMask b) : ℝ) := by
              exact_mod_cast hnat1
            push_cast at hcast
            linarith
          have hta := total_wall_eq row hrow a
          have htb := total_wall_eq row hrow b
          have hsub : total (wallPoint row) b - total (wallPoint row) a =
              ((subsetSum (wallWeights row.1 row.2) (finsetMask b) : ℝ) -
                (subsetSum (wallWeights row.1 row.2) (finsetMask a) : ℝ)) /
                (wallNatSum row : ℝ) := by
            rw [total_wallPoint_eq row hrow b, total_wallPoint_eq row hrow a,
              hta, htb]
            field_simp [hWne]
          rw [hsub]
          exact div_le_div_of_nonneg_right hge1 (le_of_lt hWpos)
        have hdiff_v_abs : |total v b - total v a| ≤ 2 * C := by
          have hb := abs_total_le v b
          have ha := abs_total_le v a
          have hsubabs : |total v b - total v a| ≤
              |total v b| + |total v a| := abs_sub _ _
          have hsum : |total v b| + |total v a| ≤ 2 * C := by
            unfold C
            linarith
          linarith
        have hpert_abs : |δ * (total v b - total v a)| ≤ ε * (2 * C) := by
          rw [abs_mul]
          exact mul_le_mul hδv hdiff_v_abs (abs_nonneg _) (le_of_lt hεpos)
        have hpert_le : δ * (total v b - total v a) ≥
            -(1 / (2 * (wallNatSum row : ℝ))) := by
          have hlow := (abs_le.mp hpert_abs).1
          linarith [hε2C]
        have hdiff_x : total x b - total x a =
            (total (wallPoint row) b - total (wallPoint row) a) +
              δ * (total v b - total v a) := by
          have hxb : total x b = total (wallPoint row) b + δ * total v b := by
            change total (fun i => wallPoint row i + δ * v i) b = _
            rw [total_shift]
          have hxa : total x a = total (wallPoint row) a + δ * total v a := by
            change total (fun i => wallPoint row i + δ * v i) a = _
            rw [total_shift]
          rw [hxb, hxa]
          ring
        have hhalf : 1 / (2 * (wallNatSum row : ℝ)) ≤
            1 / (wallNatSum row : ℝ) := by
          have heq : 1 / (2 * (wallNatSum row : ℝ)) =
              (1 / 2) * (1 / (wallNatSum row : ℝ)) := by
            field_simp [hWne]
          have hInvPos : 0 < 1 / (wallNatSum row : ℝ) := one_div_pos.mpr hWpos
          rw [heq]
          linarith
        have : 0 ≤ total x b - total x a := by
          rw [hdiff_x]
          linarith
        linarith
  · have hx0 := wallPoint_l_zero row hrow
    have hvdiff : total v (maskFinset row.1.1) -
        total v (maskFinset row.1.2) = 0 := by
      have h := hdv
      rw [evalLin_diffVec] at h
      exact h
    have hxa : total x (maskFinset row.1.1) =
        total (wallPoint row) (maskFinset row.1.1) +
          δ * total v (maskFinset row.1.1) := by
      change total (fun i => wallPoint row i + δ * v i) _ = _
      rw [total_shift]
    have hxb : total x (maskFinset row.1.2) =
        total (wallPoint row) (maskFinset row.1.2) +
          δ * total v (maskFinset row.1.2) := by
      change total (fun i => wallPoint row i + δ * v i) _ = _
      rw [total_shift]
    rw [hxa, hxb]
    linear_combination hx0 + δ * hvdiff


theorem witness_pairs_disjoint_clean :
    ∀ row ∈ witnesses, row.1.1 &&& row.1.2 = 0 := by
  decide +kernel

theorem witness_pair_and_self :
    ∀ row ∈ witnesses,
      row.1.1 &&& (255 ^^^ row.1.2) = row.1.1 ∧
        row.1.2 &&& (255 ^^^ row.1.1) = row.1.2 := by
  decide +kernel

def diffInt (p : Searles.Pair) (i : Fin 8) : ℤ :=
  (if p.1.testBit i.val then (1 : ℤ) else 0) -
    (if p.2.testBit i.val then (1 : ℤ) else 0)

theorem witness_diffInt_nonconst :
    ∀ row ∈ witnesses, ∃ i j : Fin 8, diffInt row.1 i ≠ diffInt row.1 j := by
  decide +kernel

lemma diffVec_cast (p : Searles.Pair) (i : Fin 8) :
    diffVec p i = (diffInt p i : ℝ) := by
  simp only [diffVec, diffInt, Int.cast_sub, Int.cast_ite, Int.cast_one,
    Int.cast_zero]

theorem witness_diffVec_nonconst :
    ∀ row ∈ witnesses, ∃ i j : Fin 8, diffVec row.1 i ≠ diffVec row.1 j := by
  intro row hrow
  obtain ⟨i, j, hij⟩ := witness_diffInt_nonconst row hrow
  refine ⟨i, j, ?_⟩
  rw [diffVec_cast, diffVec_cast]
  exact fun h => hij (by exact_mod_cast h)

theorem rowAt_pair_injective :
    Function.Injective (fun i : Fin 35 => (rowAt i).1) := by
  decide +kernel

noncomputable def pairLin (p : Searles.Pair) : Vector8 →ₗ[ℝ] ℝ × ℝ where
  toFun x := (sumLin x, diffLin p x)
  map_add' x y := by
    ext <;> simp
  map_smul' c x := by
    ext <;> simp

noncomputable def basisVec (i : Fin 8) : Vector8 :=
  fun k => if k = i then (1 : ℝ) else 0

lemma sumLin_basisVec (i : Fin 8) : sumLin (basisVec i) = 1 := by
  simp [sumLin, evalLin_apply, basisVec]

lemma diffLin_basisVec (p : Searles.Pair) (i : Fin 8) :
    diffLin p (basisVec i) = diffVec p i := by
  simp [diffLin, evalLin_apply, diffVec, basisVec]

lemma pairLin_basisVec (p : Searles.Pair) (i : Fin 8) :
    pairLin p (basisVec i) = (1, diffVec p i) := by
  simp [pairLin, sumLin_basisVec, diffLin_basisVec]

lemma pairLin_surjective (row : Searles.Pair × List ℕ) (hrow : row ∈ witnesses) :
    Function.Surjective (pairLin row.1) := by
  obtain ⟨i, j, hij⟩ := witness_diffVec_nonconst row hrow
  intro target
  let a := diffVec row.1 i
  let b := diffVec row.1 j
  have hab : a ≠ b := hij
  have hsub : a - b ≠ 0 := sub_ne_zero.mpr hab
  let c : ℝ := (target.2 - target.1 * b) / (a - b)
  let d : ℝ := target.1 - c
  refine ⟨c • basisVec i + d • basisVec j, ?_⟩
  have hpair : pairLin row.1 (c • basisVec i + d • basisVec j) =
      c • pairLin row.1 (basisVec i) + d • pairLin row.1 (basisVec j) := by
    rw [map_add, map_smul, map_smul]
  rw [hpair]
  simp only [pairLin_basisVec, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul]
  ext
  · show c * 1 + d * 1 = target.1
    simp [d]
  · show c * a + d * b = target.2
    simp only [d, c]
    field_simp [hsub]
    ring

lemma finrank_dualKernel (row : Searles.Pair × List ℕ) (hrow : row ∈ witnesses) :
    Module.finrank ℝ (LinearMap.ker (pairLin row.1)) = 6 := by
  have hsurj := pairLin_surjective row hrow
  have hrange : LinearMap.range (pairLin row.1) = ⊤ :=
    LinearMap.range_eq_top.mpr hsurj
  have hrank : Module.finrank ℝ (LinearMap.range (pairLin row.1)) = 2 := by
    rw [hrange]
    simp [Module.finrank_prod]
  have hrn := LinearMap.finrank_range_add_finrank_ker (pairLin row.1)
  have hdom : Module.finrank ℝ Vector8 = 8 := by
    simp [Vector8]
  omega


def FacetSet (p : Searles.Pair) : Set Vector8 :=
  {x | x ∈ chamber ∧ diffLin p x = 0}

noncomputable def facetDiffSpan (p : Searles.Pair) : Submodule ℝ Vector8 :=
  Submodule.span ℝ {v | ∃ x ∈ FacetSet p, ∃ y ∈ FacetSet p, v = x - y}

lemma mask_weight_lt (row : Searles.Pair × List ℕ) (hrow : row ∈ witnesses) :
    total weight (maskFinset row.1.1) < total weight (maskFinset row.1.2) := by
  have hp1 : row.1.1 < 256 := (witness_masks_lt row hrow).1
  have hp2 : row.1.2 < 256 := (witness_masks_lt row hrow).2
  rw [total_weight_eq, total_weight_eq]
  have hm1 : finsetMask (maskFinset row.1.1) = row.1.1 :=
    finsetMask_maskFinset row.1.1 (Finset.mem_range.mpr hp1)
  have hm2 : finsetMask (maskFinset row.1.2) = row.1.2 :=
    finsetMask_maskFinset row.1.2 (Finset.mem_range.mpr hp2)
  rw [hm1, hm2]
  exact_mod_cast witness_weight_lt row hrow

lemma facet_hyperplane_le (row : Searles.Pair × List ℕ) (hrow : row ∈ witnesses) :
    ∀ x ∈ chamber, diffLin row.1 x ≤ 0 := by
  intro x hx
  have hle := hx.2.2 (maskFinset row.1.1) (maskFinset row.1.2)
    (mask_weight_lt row hrow)
  rw [evalLin_diffVec]
  linarith

lemma facetDiffSpan_le_ker (p : Searles.Pair) :
    facetDiffSpan p ≤ LinearMap.ker (pairLin p) := by
  rw [facetDiffSpan, Submodule.span_le]
  rintro v ⟨x, hx, y, hy, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker]
  change pairLin p (x - y) = (0, 0)
  apply Prod.ext
  · change sumLin (x - y) = 0
    have hxsum : sumLin x = 1 := by
      rw [sumLin_apply]
      exact hx.1.2.1
    have hysum : sumLin y = 1 := by
      rw [sumLin_apply]
      exact hy.1.2.1
    rw [map_sub, hxsum, hysum, sub_self]
  · change diffLin p (x - y) = 0
    rw [map_sub, hx.2, hy.2, sub_self]

lemma ker_le_facetDiffSpan (row : Searles.Pair × List ℕ) (hrow : row ∈ witnesses)
    (v : Vector8) (hv : v ∈ LinearMap.ker (pairLin row.1)) :
    v ∈ facetDiffSpan row.1 := by
  have hpair := hv
  rw [LinearMap.mem_ker] at hpair
  have hsv : sumLin v = 0 := congrArg Prod.fst hpair
  have hdv : diffLin row.1 v = 0 := congrArg Prod.snd hpair
  obtain ⟨ε, hεpos, hmem⟩ := shifted_mem_chamber row hrow v hsv hdv
  let xp : Vector8 := fun i => wallPoint row i + ε * v i
  let xm : Vector8 := fun i => wallPoint row i + (-ε) * v i
  have hxp_mem := hmem ε (le_of_eq (abs_of_pos hεpos))
  have hxm_mem := hmem (-ε) (by
    rw [abs_neg, abs_of_pos hεpos])
  have hxp : xp ∈ FacetSet row.1 := by
    refine ⟨hxp_mem.1, ?_⟩
    rw [evalLin_diffVec]
    exact hxp_mem.2
  have hxm : xm ∈ FacetSet row.1 := by
    refine ⟨hxm_mem.1, ?_⟩
    rw [evalLin_diffVec]
    exact hxm_mem.2
  have hdiff : xp - xm = (2 * ε) • v := by
    funext i
    simp only [xp, xm, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have hgen : xp - xm ∈ facetDiffSpan row.1 := by
    rw [facetDiffSpan]
    exact Submodule.subset_span ⟨xp, hxp, xm, hxm, rfl⟩
  have hscale : v = (2 * ε)⁻¹ • (xp - xm) := by
    rw [hdiff, smul_smul]
    have h2ε : (2 * ε) ≠ 0 := by
      exact mul_ne_zero (by norm_num) (ne_of_gt hεpos)
    rw [inv_mul_cancel₀ h2ε, one_smul]
  rw [hscale]
  exact Submodule.smul_mem _ _ hgen

lemma facetDiffSpan_eq_ker (row : Searles.Pair × List ℕ) (hrow : row ∈ witnesses) :
    facetDiffSpan row.1 = LinearMap.ker (pairLin row.1) := by
  apply le_antisymm (facetDiffSpan_le_ker row.1)
  intro v hv
  exact ker_le_facetDiffSpan row hrow v hv

lemma facetDiffSpan_finrank (row : Searles.Pair × List ℕ) (hrow : row ∈ witnesses) :
    Module.finrank ℝ (facetDiffSpan row.1) = 6 := by
  rw [facetDiffSpan_eq_ker row hrow]
  exact finrank_dualKernel row hrow

lemma facet_FacetSet (row : Searles.Pair × List ℕ) (hrow : row ∈ witnesses) :
    facet (FacetSet row.1) := by
  constructor
  · refine ⟨diffLin row.1, 0, ?_, ?_⟩
    · intro x hx
      exact facet_hyperplane_le row hrow x hx
    · ext x
      simp [FacetSet]
  · change Module.finrank ℝ (facetDiffSpan row.1) = 6
    exact facetDiffSpan_finrank row hrow

lemma facetSet_injective :
    Function.Injective (fun i : Fin 35 => FacetSet (rowAt i).1) := by
  intro i j h
  by_contra hij
  have hp_ne : (rowAt i).1 ≠ (rowAt j).1 := by
    intro hp
    exact hij (rowAt_pair_injective hp)
  have hwi : wallPoint (rowAt i) ∈ FacetSet (rowAt i).1 := by
    refine ⟨wallPoint_mem_chamber _ (rowAt_mem i), ?_⟩
    rw [evalLin_diffVec]
    exact wallPoint_l_zero _ (rowAt_mem i)
  have hsets : FacetSet (rowAt i).1 = FacetSet (rowAt j).1 := by simpa using h
  have hwi_j : wallPoint (rowAt i) ∈ FacetSet (rowAt j).1 := by
    rw [← hsets]
    exact hwi
  have hdiffj : diffLin (rowAt j).1 (wallPoint (rowAt i)) = 0 := hwi_j.2
  have hweightj : total weight (maskFinset (rowAt j).1.1) <
      total weight (maskFinset (rowAt j).1.2) :=
    mask_weight_lt (rowAt j) (rowAt_mem j)
  have hmatch : (finsetMask (maskFinset (rowAt j).1.1) &&&
        (255 ^^^ finsetMask (maskFinset (rowAt j).1.2)),
      finsetMask (maskFinset (rowAt j).1.2) &&&
        (255 ^^^ finsetMask (maskFinset (rowAt j).1.1))) = (rowAt i).1 := by
    by_contra hne
    have hlt := wallPoint_strict_of_total_lt_not_match (rowAt i) (rowAt_mem i)
      hweightj hne
    rw [evalLin_diffVec] at hdiffj
    linarith
  have hjp1 : (rowAt j).1.1 < 256 := (witness_masks_lt _ (rowAt_mem j)).1
  have hjp2 : (rowAt j).1.2 < 256 := (witness_masks_lt _ (rowAt_mem j)).2
  have hm1 : finsetMask (maskFinset (rowAt j).1.1) = (rowAt j).1.1 :=
    finsetMask_maskFinset _ (Finset.mem_range.mpr hjp1)
  have hm2 : finsetMask (maskFinset (rowAt j).1.2) = (rowAt j).1.2 :=
    finsetMask_maskFinset _ (Finset.mem_range.mpr hjp2)
  rw [hm1, hm2] at hmatch
  have hand := witness_pair_and_self (rowAt j) (rowAt_mem j)
  rw [hand.1, hand.2] at hmatch
  exact hp_ne hmatch.symm

end SearlesFacetsDraft

theorem solution : ∃ f : Fin 35 → Set Vector8, Function.Injective f ∧ ∀ i, facet (f i) := by
  refine ⟨fun i => SearlesFacetsDraft.FacetSet (SearlesFacetsDraft.rowAt i).1, ?_, ?_⟩
  · exact SearlesFacetsDraft.facetSet_injective
  · intro i
    exact SearlesFacetsDraft.facet_FacetSet (SearlesFacetsDraft.rowAt i)
      (SearlesFacetsDraft.rowAt_mem i)
