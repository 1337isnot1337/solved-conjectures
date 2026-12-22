import Conjectures.EightCycleQuadGraph

namespace EightCycle.Quad
open Finset
open scoped Classical
noncomputable section

variable {A B : Type} {T R S : A → B → Prop} {H : SimpleGraph (A ⊕ B)}
  {a x y z : A} {b c d : B} {h k n : ℕ}

variable [Fintype A] [Fintype B]

theorem arcs_count {q : ℕ} (R : A → B → Prop) (regular : ∀ a, (links R a).card = q) :
    (arcs R).card = Fintype.card A*q := by
  have fibers (a : A) : ((arcs R).filter (fun p => p.1 = a)).card = q := by
    rw [← regular a]
    refine card_bij' (fun p _ => p.2) (fun b _ => (a,b)) ?_ ?_ ?_ ?_
    · rintro ⟨x,b⟩ hp
      obtain ⟨h,eq⟩ := mem_filter.mp hp
      change x = a at eq
      subst x
      exact link_iff.mpr (arc_iff.mp h)
    · intro b hb
      exact mem_filter.mpr ⟨arc_iff.mpr (link_iff.mp hb),rfl⟩
    · rintro ⟨x,b⟩ hp
      exact Prod.ext (mem_filter.mp hp).2.symm rfl
    · intro b _
      rfl
  rw [card_eq_sum_card_fiberwise (f:=Prod.fst) (t:=univ) (fun _ _ => mem_univ _)]
  simp [fibers]

private def dartAt (p : A × B) : Bool → (A ⊕ B) × (A ⊕ B)
  | true => (.inl p.1,.inr p.2)
  | false => (.inr p.2,.inl p.1)

theorem arcs_card (h : H ≤ graph T) : (arcs (extract H)).card = H.edgeFinset.card := by
  have eq : (univ ×ˢ arcs (extract H) : Finset (Bool × A × B)).card = (darts H).card := by
    refine card_bij (fun p _ => dartAt p.2 p.1) ?_ ?_ ?_
    · rintro ⟨c,a,b⟩ hp
      have e : H.Adj (.inl a) (.inr b) := arc_iff.mp (mem_product.mp hp).2
      cases c
      · exact mem_darts.mpr e.symm
      exact mem_darts.mpr e
    · rintro ⟨c,a,b⟩ _ ⟨d,x,y⟩ _ eq
      cases c <;> cases d <;> simp [dartAt] at eq ⊢
      · exact ⟨eq.2,eq.1⟩
      exact eq
    · rintro ⟨p,q⟩ he
      have e : H.Adj p q := mem_darts.mp he
      rcases p with a|b <;> rcases q with x|y
      · exact (no_left h e).elim
      · exact ⟨(true,a,y),mem_product.mpr ⟨mem_univ _,arc_iff.mpr e⟩,rfl⟩
      · exact ⟨(false,x,b),mem_product.mpr ⟨mem_univ _,arc_iff.mpr e.symm⟩,rfl⟩
      exact (no_right h e).elim
  rw [card_product,card_univ,Fintype.card_bool,count_darts] at eq
  omega

end
end EightCycle.Quad
