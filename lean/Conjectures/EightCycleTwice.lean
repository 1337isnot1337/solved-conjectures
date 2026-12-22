import Conjectures.EightCycleSparse

namespace EightCycle.Copies
open Finset
noncomputable section

open scoped Classical
open Function
variable {I J F S U V : Type*} {m n k q D B r t : ℕ}


def Twice {V U : Type*} (R : V → U → Prop) (A : Finset V) :=
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ∃ a b, a ≠ b ∧ R x a ∧ R y a ∧ R x b ∧ R y b

variable [Field F] [Fintype J]
  {T : Finset (Board J S F)} {C : Finset (Index I J S F)}

theorem twice_graph (ht : T.Nonempty) (hc : Twice (allows (T:=T)) C) :
    ∃ (A : Finset (Board I J F)) (g : Board I J F → Board I S F),
      A.card = C.card ∧ Matched T A g := by
  have hi : Set.InjOn Prod.fst (C : Set (Index I J S F)) := by
    intro x hx y hy he
    by_contra hne
    obtain ⟨_,_,_,ha,hb,_⟩ := hc x hx y hy hne
    exact hne (index_inj ha hb he)
  have he (X : Board I J F) : ∃ U : Board I S F, X ∈ C.image Prod.fst → (X,U) ∈ C := by
    by_cases h : X ∈ C.image Prod.fst
    · obtain ⟨⟨Y,U⟩,hy,rfl⟩ := mem_image.mp h
      exact ⟨U,fun _ => hy⟩
    exact ⟨0,fun he => (h he).elim⟩
  choose g hg using he
  refine ⟨_,g,card_image_of_injOn hi,?_⟩
  intro X hx Y hy
  by_cases h : X = Y
  · obtain ⟨M,hm⟩ := ht
    subst Y
    exact ⟨M,hm,M,hm,by simp,by simp,by simp⟩
  obtain ⟨a,b,hab,h1,h2,h3,h4⟩ := hc _ (hg X hx) _ (hg Y hy)
    (fun e => h (congrArg Prod.fst e))
  exact ⟨a.1.val,a.1.property,b.1.val,b.1.property,fun _ e => hab (point_inj h1 h3 e),
    pair_form h1 h2,pair_form h3 h4⟩

theorem pairwise_limit [Fintype I] [Fintype F]
    {C : Finset (Index (Option I) J S F)} (ht : T.Nonempty) (hsep : Separates I T)
    (hi : 0 < Fintype.card I) (hj : 0 < Fintype.card J) (hb : 0 < B)
    (h₁ : 2*factor (Option I × J) B ≤ Fintype.card F)
    (h₂ : factor (I × J) (loss I J B) ^ Fintype.card (I × J) < Fintype.card F)
    (hc : Twice (allows (T:=T)) C) :
    B * C.card < Fintype.card (Board (Option I) J F) := by
  obtain ⟨A,g,he,hm⟩ := twice_graph ht hc
  rw [← he]
  exact sparse hm hsep hi hj hb h₁ h₂

end
end EightCycle.Copies
