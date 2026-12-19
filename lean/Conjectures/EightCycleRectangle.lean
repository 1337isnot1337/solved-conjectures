import Conjectures.EightCycleTally

namespace EightCycle.Shifts
open Finset
noncomputable section

open scoped Classical
open Function
variable {C K F X Y U V M : Type*} {b n m k l D R L p q r t : ℕ}

variable [Fintype X] [Fintype C]

def flat (S : Finset X) (c : C) (g : X → C) := ∀ x ∈ S, g x = c

def patch (S : Finset X) (g : X → C) (f : ↥S → C) (x : X) : C :=
  if h : x ∈ S then f ⟨x,h⟩ else g x

theorem flat_bound [DecidableEq X] (S : Finset X) (c : C) :
    Fintype.card C ^ S.card * #(event (flat S c)) ≤ Fintype.card (X → C) := by
  have hn : #(univ : Finset (↥S → C)) = Fintype.card C ^ S.card := by
    rw [card_univ,Fintype.card_fun,Fintype.card_coe]
  rw [← hn,← card_product]
  refine pack_univ (fun w => patch S w.2 w.1) ?_
  rintro ⟨f,g⟩ hg ⟨f',g'⟩ hg' he
  change patch S g f = patch S g' f' at he
  apply Prod.ext
  · funext x
    simpa only [patch,dite_eq_left x.property] using congrFun he x.val
  · have h₁ : flat S c g := (mem_event (P:=flat S c)).mp (mem_product.mp hg).2
    have h₂ : flat S c g' := (mem_event (P:=flat S c)).mp (mem_product.mp hg').2
    funext x
    by_cases hx : x ∈ S
    · exact (h₁ x hx).trans (h₂ x hx).symm
    · simpa only [patch,dite_eq_right hx] using congrFun he x

def rectangle_free (n : ℕ) (g : X × X → C) :=
  ∀ (A B : Finset X), A.card = n → B.card = n → ∀ c, ¬flat (A ×ˢ B) c g

theorem bound_matrices [DecidableEq X] (n : ℕ) :
    Fintype.card C ^ (n*n) * #(event fun g : X × X → C => ¬ rectangle_free n g) ≤
    (Fintype.card X ^ n)^2 * Fintype.card C * Fintype.card (X × X → C) := by
  let H := (univ : Finset X).powersetCard n
  let A := (H ×ˢ H) ×ˢ (univ : Finset C)
  have hA : A.card ≤ (Fintype.card X ^ n)^2 * Fintype.card C := by
    have hh : H.card ≤ Fintype.card X ^ n := by
      unfold H
      rw [card_powersetCard,card_univ]
      exact Nat.choose_le_pow _ _
    unfold A
    rw [card_product,card_product,card_univ,sq]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul hh hh)
  refine le_trans ?_ (Nat.mul_le_mul_right _ hA)
  refine union_bound A (fun v => flat (v.1.1 ×ˢ v.1.2) v.2) ?_ ?_
  · intro g hg
    unfold rectangle_free at hg
    push Not at hg
    obtain ⟨U,V,hu,hv,c,hc⟩ := hg
    exact ⟨((U,V),c), mem_product.mpr ⟨mem_product.mpr ⟨mem_powersetCard.mpr
      ⟨subset_univ _,hu⟩,mem_powersetCard.mpr ⟨subset_univ _,hv⟩⟩,mem_univ _⟩,hc⟩
  · rintro ⟨⟨U,V⟩,c⟩ hv
    obtain ⟨h₁,h₂⟩ := mem_product.mp (mem_product.mp hv).1
    have ht := flat_bound (U ×ˢ V) c
    rw [card_product,(mem_powersetCard.mp h₁).2,(mem_powersetCard.mp h₂).2] at ht
    exact ht

end
end EightCycle.Shifts
