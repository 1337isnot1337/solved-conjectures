import Conjectures.EightCycleAverageRow
import Conjectures.EightCycleStack

namespace EightCycle.Copies
open Finset
noncomputable section

open scoped Classical
open Function
variable {I J F S U V : Type*} {m n k q D B r t : ℕ}


variable [Fintype I] [Fintype J] [Fintype F] [Zero F]
  {P A : Finset (Board (Option I) J F)}

def loss (I J : Type*) [Fintype I] [Fintype J] (B : ℕ) :=
  (2*B) * (2 * factor (Option I × J) B) ^ Fintype.card J

def alternative (P : Finset (Board (Option I) J F)) (u : J → F)
    (j : J) (X : Board I J F) (t : F) :=
  t ≠ u j ∧ stack (update u j t) X ∈ P

omit [Zero F] in
theorem alternatives {u : J → F} {X : Board I J F} {j : J} (h : stack u X ∈ P)
    (hq : 2*B ≤ Fintype.card F)
    (hm : Fintype.card F ≤ B * (moves P (stack u X) (none,j)).card) :
    Fintype.card F ≤ (2*B) * (options (alternative P u j) X).card := by
  have he : options (alternative P u j) X = (moves P (stack u X) (none,j)).erase (u j) := by
    ext t
    simp [options,alternative,moves,stack_change]
  have hv : u j ∈ moves P (stack u X) (none,j) :=
    mem_filter.mpr ⟨mem_univ _,by rw [← stack_change,update_eq_self];exact h⟩
  rw [he,mul_assoc]
  rw [← card_erase_add_one hv,mul_add,mul_one] at hm
  omega

theorem references (hb : 0 < B) (hj : 0 < Fintype.card J)
    (hq : 2*factor (Option I × J) B ≤ Fintype.card F)
    (hs : Fintype.card (Board (Option I) J F) ≤ B * A.card) :
    ∃ (u v : J → F) (Y : Finset (Board I J F)),
      (∀ X ∈ Y, stack u X ∈ A) ∧
      (∀ j, ∀ X ∈ Y, v j ≠ u j ∧ stack (update u j (v j)) X ∈ A) ∧
      Fintype.card (Board I J F) ≤ loss I J B * Y.card := by
  have hi : 0 < Fintype.card (Option I × J) := by
    rw [Fintype.card_prod,Fintype.card_option];positivity
  obtain ⟨P,hp,hh,hm⟩ := prune hb hi hs
  obtain ⟨u,hu⟩ := slice P
  let C := univ.filter fun X : Board I J F => stack u X ∈ P
  have hc : ∀ X ∈ C, stack u X ∈ P := fun _ hx => (mem_filter.mp hx).2
  obtain ⟨v,Y,hy,he,ht⟩ := all_choices (A:=C) (alternative P u)
    (fun j X hx => alternatives (hc X hx) hq (hm _ (hc X hx) (none,j))) univ
  refine ⟨u,v,Y,fun X hx => hp (hc X (hy hx)),?_,?_⟩
  · intro j X hx
    obtain ⟨hne,h⟩ := he j (mem_univ _) X hx
    exact ⟨hne,hp h⟩
  · rw [card_univ] at ht
    rw [Fintype.card_congr (split I J F),Fintype.card_prod] at hs
    apply le_of_mul_le_mul_left _ (Fintype.card_pos (α:=J → F))
    calc
      _ ≤ B * A.card := hs
      _ ≤ B * (2 * P.card) := Nat.mul_le_mul_left _ hh
      _ ≤ B * (2 * (Fintype.card (J → F) * C.card)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hu)
      _ ≤ B * (2 * (Fintype.card (J → F) *
          ((2 * factor (Option I × J) B)^Fintype.card J * Y.card))) := by gcongr
      _ = _ := by unfold loss;ring

end
end EightCycle.Copies
