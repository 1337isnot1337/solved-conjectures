import Conjectures.EightCycleAxis

namespace EightCycle.Copies
open Finset
noncomputable section

open scoped Classical
open Function
variable {I J F S U V : Type*} {m n k q D B r t : ℕ}


abbrev Board (I J F : Type*) := I × J → F

def stack (u : J → F) (X : Board I J F) : Board (Option I) J F :=
  fun p => match p.1 with
    | none => u p.2
    | some i => X (i,p.2)

@[simp] theorem stack_none (u : J → F) (X : Board I J F) (j : J) :
    stack u X (none,j) = u j := rfl

@[simp] theorem stack_some (u : J → F) (X : Board I J F) (i : I) (j : J) :
    stack u X (some i,j) = X (i,j) := rfl

theorem stack_change (u : J → F) (X : Board I J F) (j : J) (t : F) :
    stack (update u j t) X = update (stack u X) (none,j) t := by
  ext ⟨_|i,k⟩
  · by_cases h : k=j
    · simp [h]
    · rw [stack_none,update_of_ne h,update_of_ne (show (none,k) ≠ (none,j) by simpa using h)]
      rfl
  · simp

def top (X : Board (Option I) J F) (j : J) := X (none,j)

def tail (X : Board (Option I) J F) : Board I J F := fun p => X (some p.1,p.2)

@[simp] theorem stack_top_tail (X : Board (Option I) J F) : stack (top X) (tail X) = X := by
  ext ⟨_|i,k⟩ <;> rfl

def split (I J F : Type*) : Board (Option I) J F ≃ (J → F) × Board I J F where
  toFun X := (top X,tail X)
  invFun p := stack p.1 p.2
  left_inv := stack_top_tail
  right_inv := fun _ => rfl

variable [Fintype I] [Fintype J] [Fintype F] [Zero F]

theorem slice (P : Finset (Board (Option I) J F)) :
    ∃ u : J → F, P.card ≤ Fintype.card (J → F) *
      (univ.filter fun X : Board I J F => stack u X ∈ P).card := by
  let D := fun u => P.filter fun X => top X = u
  obtain ⟨u,_,hu⟩ := univ.exists_max_image (fun u => (D u).card) univ_nonempty
  refine ⟨u,?_⟩
  have hs : P.card ≤ (D u).card * (univ : Finset (J → F)).card :=
    card_le_mul_card_image_of_maps_to (f:=top) (fun _ _ => mem_univ _) _ hu
  rw [card_univ,mul_comm] at hs
  refine hs.trans (Nat.mul_le_mul_left _ ?_)
  apply card_le_card_of_injOn tail
  · intro X hX
    obtain ⟨hx,h⟩ := mem_filter.mp hX
    exact mem_filter.mpr ⟨mem_univ _,by rw [← h,stack_top_tail];exact hx⟩
  · intro X hX Y hY he
    exact (split I J F).injective (Prod.ext
      ((mem_filter.mp hX).2.trans (mem_filter.mp hY).2.symm) he)

end
end EightCycle.Copies
