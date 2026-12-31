import WildColumnLayout
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-! # The loss table for each of the two switch directions and the ordinary columns -/

namespace WildExchange.Pairs
open Finset Cyclic

def trials (d : Fin 5) (a : Block) : List Trial :=
  (List.finRange 11).flatMap fun b => (List.finRange 11).map fun c => (d,a,b,c)

def cell (r : Kind) (j : Layer) (d : Fin 5) (a : Block) := (trials d a).filter (miss r j)

def tally (r : Kind) (j : Layer) (d : Fin 5) (a : Block) : ℕ :=
  let row : List ℕ :=
    match (match r with | .forward => 0 | _ => 15) + 5*j.val+d.val with
    | 0 => [1,0,2,14,1,4,13,3,0,1,4]
    | 1 => [3,1,5,1,1,2,1,1,3,2,1]
    | 2 => [3,3,3,3,1,2,2,2,12,3,1]
    | 3 => [12,12,3,4,11,12,3,2,2,2,4]
    | 4 => [4,1,1,2,1,0,1,1,4,0,1]
    | 5 => [1,0,1,4,2,1,2,0,0,0,2]
    | 6 => [1,13,0,1,13,23,1,1,11,3,4]
    | 7 => [11,0,0,1,2,4,11,1,1,0,1]
    | 8 => [12,1,0,3,0,2,0,0,2,1,22]
    | 9 => [3,3,15,13,1,2,4,12,4,15,1]
    | 10 => [2,4,5,5,6,6,4,3,4,2,4]
    | 11 => [2,2,18,20,2,3,3,4,1,2,4]
    | 12 => [4,2,1,4,5,1,5,2,2,3,4]
    | 13 => [2,0,0,3,2,0,2,2,3,4,1]
    | 14 => [3,2,3,2,1,2,1,4,4,3,4]
    | 15 => [3,2,2,1,1,2,3,0,7,0,2]
    | 16 => [1,0,4,7,0,1,1,1,1,2,2]
    | 17 => [0,1,3,3,2,1,0,0,1,3,15]
    | 18 => [2,2,0,3,1,2,1,1,1,2,0]
    | 19 => [1,2,1,1,1,0,2,3,1,1,2]
    | 20 => [15,7,3,1,4,4,14,1,2,11,5]
    | 21 => [7,2,1,3,5,4,15,17,1,6,15]
    | 22 => [4,3,2,1,2,2,12,12,9,4,1]
    | 23 => [4,4,23,1,2,26,1,3,4,2,2]
    | 24 => [2,0,1,0,11,3,3,4,3,3,2]
    | 25 => [2,0,3,5,0,2,0,3,13,1,2]
    | 26 => [4,0,2,1,3,0,0,2,5,14,2]
    | 27 => [0,2,3,6,2,3,1,4,1,3,0]
    | 28 => [1,1,6,5,0,2,1,1,2,4,9]
    | 29 => [3,2,17,7,2,4,3,11,3,2,15]
    | _ => []
  match r with
  | .plain => if j = 2 then 1 else 0
  | _ => row[a.val]?.getD 0

def Agrees (r : Kind) (j : Layer) (d : Fin 5) (a : Block) :=
  (cell r j d a).length = tally r j d a

instance (r : Kind) (j : Layer) (d : Fin 5) (a : Block) : Decidable (Agrees r j d a) :=
  inferInstanceAs (Decidable ((cell r j d a).length = tally r j d a))

def errors (r : Kind) (j : Layer) := univ.filter fun t => miss r j t

private theorem total (r : Kind) (j : Layer) : ∑ d, ∑ a, tally r j d a = rate r j := by
  simp_rw [Fin.sum_univ_def]
  revert j
  cases r <;> decide +kernel

theorem bound (r : Kind) (j : Layer) (h : ∀ d a, Agrees r j d a) :
    (errors r j).card ≤ rate r j := by
  let batches := fun d : Fin 5 => univ.biUnion fun a => (cell r j d a).toFinset
  have inc : errors r j ⊆ univ.biUnion batches := by
    rintro ⟨d,a,b,c⟩ he
    have hm := (mem_filter.mp he).2
    refine mem_biUnion.mpr ⟨d,mem_univ _,mem_biUnion.mpr ⟨a,mem_univ _,?_⟩⟩
    rw [List.mem_toFinset]
    refine List.mem_filter.mpr ⟨?_,hm⟩
    exact List.mem_flatMap.mpr ⟨b,by simp,List.mem_map.mpr ⟨c,by simp,rfl⟩⟩
  rw [← total]
  refine (card_le_card inc).trans (card_biUnion_le.trans
    (sum_le_sum fun d _ => card_biUnion_le.trans (sum_le_sum fun a _ => ?_)))
  exact (List.toFinset_card_le _).trans (le_of_eq (h d a))

def Rates := ∀ r j, (errors r j).card ≤ rate r j

end WildExchange.Pairs
