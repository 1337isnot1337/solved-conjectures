import Conjectures.PCFDefs

/-! One step follows graph edges and the sets in the small family.
The reach of a set also includes the set itself. -/

namespace PCF
open Finset

variable {V : Type} [DecidableEq V]

def near (N : V → Finset V) (B : Finset (Finset V)) (S : Finset V) :=
  S ∪ S.biUnion N ∪ S.biUnion (fun x => (incidence B x).biUnion id)

def reach (N : V → Finset V) (B : Finset (Finset V)) : ℕ → Finset V → Finset V
  | 0, S => S
  | r+1, S => near N B (reach N B r S)

theorem subset_near (N : V → Finset V) (B : Finset (Finset V)) (S : Finset V) :
    S ⊆ near N B S :=
  fun _ h => mem_union_left _ (mem_union_left _ h)

theorem near_mono (N : V → Finset V) (B : Finset (Finset V)) :
    Monotone (near N B) := by
  intro S T h
  exact union_subset_union (union_subset_union h (biUnion_subset_biUnion_of_subset_left _ h))
    (biUnion_subset_biUnion_of_subset_left _ h)

theorem reach_mono (N : V → Finset V) (B : Finset (Finset V)) (r : ℕ) :
    Monotone (reach N B r) := by
  induction r with
  | zero => exact fun _ _ h => h
  | succ r ih => exact (near_mono N B).comp ih

theorem subset_reach (N : V → Finset V) (B : Finset (Finset V)) (r : ℕ) (S : Finset V) :
    S ⊆ reach N B r S := by
  induction r with
  | zero => exact Subset.rfl
  | succ r ih => exact ih.trans (subset_near _ _ _)

end PCF
