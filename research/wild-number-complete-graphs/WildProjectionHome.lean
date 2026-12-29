import WildProjectionPrice
import Mathlib.Tactic.FinCases

/-!
# The regular cost for the team assigned first

For an active home colour, the remaining pairs away from the first team
all cross between the other teams. Only equal sizes in those teams can
contribute. This reduces the calculation to eight proper masks and one
full mask of the first team, followed by a finite check for each layout.
-/

namespace WildFour.Factorization
open ThreeProfile

theorem chargeBC_coeff (n a b c : ℕ) :
    countWeights (List.replicate n (0,1,1)) (a,b,c) =
      if a = 0 ∧ b = c then n.choose b else 0 := by
  induction n generalizing a b c with
  | zero =>
    cases b <;> cases c <;> simp [countWeights, Nat.choose]
  | succ n ih =>
    cases b with
    | zero =>
      cases c with
      | zero => simp [List.replicate_succ, countWeights, ih]
      | succ c => simp [List.replicate_succ, countWeights, ih]
    | succ b =>
      cases c with
      | zero => simp [List.replicate_succ, countWeights, ih]
      | succ c =>
        simp only [List.replicate_succ, countWeights, Prod.le_def, Nat.zero_le,
          Nat.succ_le_succ_iff, and_self, ite_true,
          Prod.mk_sub_mk, Nat.sub_zero, Nat.add_sub_cancel, ih,
          Nat.succ.injEq, Nat.choose_succ_succ]
        simp only [Nat.succ_eq_add_one]
        split_ifs <;> omega

def chargeSubsetCount : List ℕ → ℕ → ℕ
  | [], m => if m = 0 then 1 else 0
  | a :: as, m => chargeSubsetCount as m +
      if a ≤ m then chargeSubsetCount as (m-a) else 0

theorem chargeSeparated_coeff (as : List ℕ) (n m q r : ℕ) :
    countWeights (as.map (fun a => (a,0,0)) ++ List.replicate n (0,1,1)) (m,q,r) =
      chargeSubsetCount as m * (if q = r then n.choose q else 0) := by
  induction as generalizing m with
  | nil =>
    simp only [List.map_nil, List.nil_append, chargeSubsetCount, chargeBC_coeff]
    split_ifs <;> simp_all
  | cons a as ih =>
    simp only [List.map_cons, List.cons_append, countWeights, chargeSubsetCount,
      Prod.le_def, Nat.zero_le, and_true, Prod.mk_sub_mk, Nat.sub_zero, ih]
    split_ifs <;> ring

end WildFour.Factorization

namespace WildFour.Factorization
open Finset ThreeProfile

private def cRows (f : Fin 2 → ℕ) (g : ℕ → ℕ → ℕ) : ℕ :=
  g 0 0 + (g (f 0) 1 + (g (f 1) 1 + g (f 0 + f 1) 2))

private def cPair (π : ThreeSlot ≃ Fin 6) (i : Fin 2) : ℕ :=
  2 ^ (π (.inl (i,0))).val + 2 ^ (π (.inl (i,1))).val

private def cSingle (π : ThreeSlot ≃ Fin 6) (i : Fin 2) : ℕ :=
  2 ^ (π (.inr i)).val

private def cTerm (as : List ℕ) (n a i j k : ℕ) : ℕ :=
  if i+j+k = 0 then 0 else
    let q := 2*j+k
    let r := 2*k+i
    chargeSubsetCount as a * (if q = r then n.choose q else 0) *
      (slots q * slots r / 144)

private theorem cRows_eq (f : Fin 2 → ℕ) (g : ℕ → ℕ → ℕ) :
    cRows f g = ∑ I : Finset (Fin 2), g (∑ i ∈ I, f i) I.card := by
  rw [show (univ : Finset (Finset (Fin 2))) = {∅,{0},{1},{0,1}} by decide,
    sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
  simp [cRows]

private theorem cRemain (c : ℕ → ℕ) :
    c 0 + 2 * c 1 + c 2 = ∑ K : Finset (Fin 2), c K.card := by
  rw [← cRows_eq (fun _ => 0) (fun _ k => c k)]
  simp [cRows, two_mul, add_assoc]

private theorem cMask (π : ThreeSlot ≃ Fin 6) (I J : Finset (Fin 2)) :
    (∑ i ∈ I, cPair π i) + (∑ i ∈ J, cSingle π i) =
      ∑ i ∈ selectedSlots I J, 2 ^ (π i).val := by
  rw [selectedSlots, sum_disjSum, sum_product]
  simp only [show (univ : Finset (Fin 2)) = {0,1} by decide,
    sum_pair (show (0 : Fin 2) ≠ 1 by decide), cPair, cSingle]

/-- A small evaluator for a colour whose non-A atoms are identical BC pairs. -/
def chargeSmall (π : ThreeSlot ≃ Fin 6) (as : List ℕ) (n : ℕ) : ℕ :=
  cRows (cPair π) fun a i => cRows (cSingle π) fun b j =>
    cTerm as n (a+b) i j 0 + 2*cTerm as n (a+b) i j 1 + cTerm as n (a+b) i j 2

theorem chargeSmall_eq (π : ThreeSlot ≃ Fin 6) (as : List ℕ) (n : ℕ) :
    chargeSmall π as n =
      projectionPrice π (as.map (fun a => (a,0,0)) ++ List.replicate n (0,1,1)) := by
  simp only [chargeSmall, cRows_eq, cRemain, cMask, projectionPrice]
  refine sum_congr rfl fun I _ => sum_congr rfl fun J _ => sum_congr rfl fun K _ => ?_
  simp only [cTerm, chargeSeparated_coeff]

/-- Only sizes 1, 3, 5, and 6 in A can contribute. -/
def chargeReduced (π : ThreeSlot ≃ Fin 6) (as : List ℕ) (n : ℕ) : ℕ :=
  let p := cPair π 0
  let q := cPair π 1
  let d := cSingle π 0
  let e := cSingle π 1
  16*n.choose 4*(chargeSubsetCount as d + chargeSubsetCount as e) +
  18*n.choose 3*(chargeSubsetCount as (p+d) + chargeSubsetCount as (p+e) +
    chargeSubsetCount as (q+d) + chargeSubsetCount as (q+e)) +
  16*n.choose 2*(chargeSubsetCount as (p+q+d) + chargeSubsetCount as (p+q+e)) +
  3600*n.choose 6*chargeSubsetCount as (p+q+(d+e))

theorem chargeReduced_eq (π : ThreeSlot ≃ Fin 6) (as : List ℕ) (n : ℕ) :
    chargeReduced π as n = chargeSmall π as n := by
  simp [chargeSmall, cRows, cTerm, chargeReduced, slots]
  norm_num [Nat.factorial]
  ring

def chargeHomeAtoms (j : Fin 45) (o : Bool) : List ℕ :=
  [2^(chargeRows j 0).val + 2^(chargeRows j 1).val,
   2^(chargeRows j 2).val + 2^(chargeRows j 3).val, 2^(chargeD j o).val]

theorem chargeHome_reduced (π : ThreeSlot ≃ Fin 6) (j : Fin 45) (o : Bool) (v : Fin 2) :
    chargeReduced π (chargeHomeAtoms j o) (5+v.val) =
      projectionPrice π (chargeHomeWordsAt j o v) := by
  rw [chargeReduced_eq, chargeSmall_eq]
  rfl

end WildFour.Factorization

namespace WildFour.Factorization
open Finset ThreeProfile
set_option maxRecDepth 10000
set_option maxHeartbeats 0

/-- Fix the home layout before checking its 180 remaining parameter combinations.
This keeps each kernel reduction small. -/
private abbrev CheckHome (j : Fin 45) : Prop :=
  ∀ (l : Fin 45) (o : Bool) (v : Fin 2),
    chargeReduced (chargeLayout l) (chargeHomeAtoms j o) (5+v.val) =
      chargeHomeFormulaAt (chargeLayout l) j o v

private theorem chargeHome_case0 : CheckHome 0 := by decide +kernel
private theorem chargeHome_case1 : CheckHome 1 := by decide +kernel
private theorem chargeHome_case2 : CheckHome 2 := by decide +kernel
private theorem chargeHome_case3 : CheckHome 3 := by decide +kernel
private theorem chargeHome_case4 : CheckHome 4 := by decide +kernel
private theorem chargeHome_case5 : CheckHome 5 := by decide +kernel
private theorem chargeHome_case6 : CheckHome 6 := by decide +kernel
private theorem chargeHome_case7 : CheckHome 7 := by decide +kernel
private theorem chargeHome_case8 : CheckHome 8 := by decide +kernel
private theorem chargeHome_case9 : CheckHome 9 := by decide +kernel
private theorem chargeHome_case10 : CheckHome 10 := by decide +kernel
private theorem chargeHome_case11 : CheckHome 11 := by decide +kernel
private theorem chargeHome_case12 : CheckHome 12 := by decide +kernel
private theorem chargeHome_case13 : CheckHome 13 := by decide +kernel
private theorem chargeHome_case14 : CheckHome 14 := by decide +kernel
private theorem chargeHome_case15 : CheckHome 15 := by decide +kernel
private theorem chargeHome_case16 : CheckHome 16 := by decide +kernel
private theorem chargeHome_case17 : CheckHome 17 := by decide +kernel
private theorem chargeHome_case18 : CheckHome 18 := by decide +kernel
private theorem chargeHome_case19 : CheckHome 19 := by decide +kernel
private theorem chargeHome_case20 : CheckHome 20 := by decide +kernel
private theorem chargeHome_case21 : CheckHome 21 := by decide +kernel
private theorem chargeHome_case22 : CheckHome 22 := by decide +kernel
private theorem chargeHome_case23 : CheckHome 23 := by decide +kernel
private theorem chargeHome_case24 : CheckHome 24 := by decide +kernel
private theorem chargeHome_case25 : CheckHome 25 := by decide +kernel
private theorem chargeHome_case26 : CheckHome 26 := by decide +kernel
private theorem chargeHome_case27 : CheckHome 27 := by decide +kernel
private theorem chargeHome_case28 : CheckHome 28 := by decide +kernel
private theorem chargeHome_case29 : CheckHome 29 := by decide +kernel
private theorem chargeHome_case30 : CheckHome 30 := by decide +kernel
private theorem chargeHome_case31 : CheckHome 31 := by decide +kernel
private theorem chargeHome_case32 : CheckHome 32 := by decide +kernel
private theorem chargeHome_case33 : CheckHome 33 := by decide +kernel
private theorem chargeHome_case34 : CheckHome 34 := by decide +kernel
private theorem chargeHome_case35 : CheckHome 35 := by decide +kernel
private theorem chargeHome_case36 : CheckHome 36 := by decide +kernel
private theorem chargeHome_case37 : CheckHome 37 := by decide +kernel
private theorem chargeHome_case38 : CheckHome 38 := by decide +kernel
private theorem chargeHome_case39 : CheckHome 39 := by decide +kernel
private theorem chargeHome_case40 : CheckHome 40 := by decide +kernel
private theorem chargeHome_case41 : CheckHome 41 := by decide +kernel
private theorem chargeHome_case42 : CheckHome 42 := by decide +kernel
private theorem chargeHome_case43 : CheckHome 43 := by decide +kernel
private theorem chargeHome_case44 : CheckHome 44 := by decide +kernel

theorem chargeHome_reduced_check (l j : Fin 45) (o : Bool) (v : Fin 2) :
    chargeReduced (chargeLayout l) (chargeHomeAtoms j o) (5+v.val) =
      chargeHomeFormulaAt (chargeLayout l) j o v := by
  fin_cases j
  · exact chargeHome_case0 l o v
  · exact chargeHome_case1 l o v
  · exact chargeHome_case2 l o v
  · exact chargeHome_case3 l o v
  · exact chargeHome_case4 l o v
  · exact chargeHome_case5 l o v
  · exact chargeHome_case6 l o v
  · exact chargeHome_case7 l o v
  · exact chargeHome_case8 l o v
  · exact chargeHome_case9 l o v
  · exact chargeHome_case10 l o v
  · exact chargeHome_case11 l o v
  · exact chargeHome_case12 l o v
  · exact chargeHome_case13 l o v
  · exact chargeHome_case14 l o v
  · exact chargeHome_case15 l o v
  · exact chargeHome_case16 l o v
  · exact chargeHome_case17 l o v
  · exact chargeHome_case18 l o v
  · exact chargeHome_case19 l o v
  · exact chargeHome_case20 l o v
  · exact chargeHome_case21 l o v
  · exact chargeHome_case22 l o v
  · exact chargeHome_case23 l o v
  · exact chargeHome_case24 l o v
  · exact chargeHome_case25 l o v
  · exact chargeHome_case26 l o v
  · exact chargeHome_case27 l o v
  · exact chargeHome_case28 l o v
  · exact chargeHome_case29 l o v
  · exact chargeHome_case30 l o v
  · exact chargeHome_case31 l o v
  · exact chargeHome_case32 l o v
  · exact chargeHome_case33 l o v
  · exact chargeHome_case34 l o v
  · exact chargeHome_case35 l o v
  · exact chargeHome_case36 l o v
  · exact chargeHome_case37 l o v
  · exact chargeHome_case38 l o v
  · exact chargeHome_case39 l o v
  · exact chargeHome_case40 l o v
  · exact chargeHome_case41 l o v
  · exact chargeHome_case42 l o v
  · exact chargeHome_case43 l o v
  · exact chargeHome_case44 l o v

end WildFour.Factorization
