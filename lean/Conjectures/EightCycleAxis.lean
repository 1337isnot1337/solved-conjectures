import Conjectures.EightCycleVolume
import Mathlib.Data.Fintype.BigOperators

namespace EightCycle.Copies
open Finset
noncomputable section

open scoped Classical
open Function
variable {I J F S U V : Type*} {m n k q D B r t : ℕ}


variable [DecidableEq I] [Zero F] {i : I} {x y : I → F} {A P : Finset (I → F)}

def eraseAt (i : I) (x : I → F) : I → F := update x i 0

def shadow [Fintype I] (i : I) (A : Finset (I → F)) := A.image (eraseAt i)

theorem erase_update (x : I → F) (i : I) (a : F) :
    eraseAt i (update x i a) = eraseAt i x := update_idem _ _ _

theorem restore (x : I → F) (i : I) : update (eraseAt i x) i (x i) = x := by
  rw [eraseAt,update_idem,update_eq_self]

theorem restore_other (e : eraseAt i x = eraseAt i y) : update x i (y i) = y := by
  rw [← show update (eraseAt i x) i (y i) = update x i (y i) from update_idem _ _ _,e,restore]

theorem shadow_bound [Fintype F] [Fintype I] (i : I) (A : Finset (I → F)) :
    (shadow i A).card * Fintype.card F ≤ Fintype.card (I → F) := by
  let f (y : (I → F) × F) := update y.1 i y.2
  have hin : Set.InjOn f (↑(shadow i A ×ˢ (univ : Finset F)) : Set ((I → F) × F)) := by
    rintro ⟨x,a⟩ hx ⟨y,b⟩ hy he
    obtain ⟨x',_,rfl⟩ := mem_image.mp (mem_product.mp hx).1
    obtain ⟨y',_,rfl⟩ := mem_image.mp (mem_product.mp hy).1
    change update (eraseAt i x') i a = update (eraseAt i y') i b at he
    rw [eraseAt,eraseAt,update_idem,update_idem] at he
    have h := congrArg (eraseAt i) he
    have h' := congrFun he i
    rw [erase_update,erase_update] at h
    rw [update_self,update_self] at h'
    exact Prod.ext h h'
  have h := card_le_card_of_injOn f (fun _ _ => mem_univ _) hin
  rwa [card_product,card_univ,card_univ] at h

theorem shadow_sum [Fintype I] [Fintype F] (A : Finset (I → F)) :
    (∑ i : I, (shadow i A).card) * Fintype.card F ≤
      Fintype.card I * Fintype.card (I → F) := by
  rw [sum_mul]
  simpa only [sum_const,card_univ,smul_eq_mul] using
    sum_le_sum (s := univ) (fun i _ => shadow_bound i A)

theorem lose_shadow [Fintype I] (ha : P ⊆ A) (hx : x ∈ A)
    (h : ∀ y ∈ P, eraseAt i y ≠ eraseAt i x) :
    (∑ j : I, (shadow j P).card) + 1 ≤ ∑ j : I, (shadow j A).card := by
  have he (j : I) : (shadow j P).card ≤ (shadow j A).card :=
    card_le_card (image_mono _ ha)
  have hh : shadow i P ⊂ shadow i A := by
    refine ⟨image_mono _ ha,fun he => ?_⟩
    obtain ⟨y,hy,hyx⟩ := mem_image.mp (he (mem_image_of_mem _ hx))
    exact h y hy hyx
  exact sum_lt_sum (fun j _ => he j) ⟨i,mem_univ _,card_lt_card hh⟩

end
end EightCycle.Copies
