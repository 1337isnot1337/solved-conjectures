import Conjectures.Erdos1032JoinGlue

/-! Represent the shared vertex only once, using a disjoint sum of the first vertex set and the second set minus its chosen vertex. -/

namespace Erdos1032.Join
open Finset Filter SimpleGraph Erdos917
open scoped Classical
noncomputable section

variable {V W D : Type} {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph D}
  {x y a b : V} {u v : W}

theorem model (x : V) (u : W) (e : V ⊕ {b : W // b ≠ u} ≃ D) : Nonempty (Glue D x u) := by
  let f : W → V ⊕ {b : W // b ≠ u} := fun b =>
    if h : b = u then Sum.inl x else Sum.inr ⟨b,h⟩
  have inj : Function.Injective f := by
    intro b c eq
    unfold f at eq
    split_ifs at eq with p q q
    · exact p.trans q.symm
    exact congrArg Subtype.val (Sum.inr.inj eq)
  refine ⟨⟨⟨e ∘ Sum.inl,e.injective.comp Sum.inl_injective⟩,
    ⟨e ∘ f,e.injective.comp inj⟩,?_,?_,?_⟩⟩
  · change e (.inl x) = e (f u)
    simp [f]
  · intro a b eq
    have ab : Sum.inl a = f b := e.injective eq
    unfold f at ab
    split_ifs at ab with p
    exact ⟨Sum.inl.inj ab,p⟩
  · intro p
    obtain ⟨a|⟨b,out⟩,rfl⟩ := e.surjective p
    · exact Or.inl ⟨a,rfl⟩
    refine Or.inr ⟨b,?_⟩
    change e (f b) = e (.inr ⟨b,out⟩)
    simp [f,out]

theorem finite_model {n r : ℕ} (x : Fin (n+1)) (u : Fin (r+1)) :
    Nonempty (Glue (Fin (n+r+1)) x u) := by
  apply model
  apply Fintype.equivOfCardEq
  rw [Fintype.card_sum,Fintype.card_subtype_compl (fun b => b = u), Fintype.card_subtype_eq]
  simp only [Fintype.card_fin]
  omega

end
end Erdos1032.Join
