import Conjectures.UlamOddPetals

namespace Ulam.Odd
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n m d r q h : ℕ} {V : Type} {H : Fin 2 → System V} {A B F : System V}

open Duo

namespace Low
variable [DecidableEq V] {C T U : Finset V} {G M : System V} {p : ℕ}

def Thin (F : System V) (C : Finset V) :=
  ∀ x ∉ C, degree F x ≤ 1

/-- A common piece with a small set containing all repeated vertices. -/
def Pack (A B : System V) (r p : ℕ) (F : System V) :=
  F ⊆ B ∧ (∃ u, Carries u F A) ∧
    ∃ C : Finset V, Thin F C ∧ p*C.card ≤ 2*r*F.card

theorem pack_max (A B : System V) (r p : ℕ) :
    ∃ F, Pack A B r p F ∧ ∀ G, Pack A B r p G → G.card ≤ F.card := by
  let D := B.powerset.filter (Pack A B r p)
  have emp : Pack A B r p ∅ := by
    refine ⟨empty_subset _,⟨Equiv.refl _,by simp [Carries]⟩,∅,?_,by simp⟩
    simp [Thin,degree]
  obtain ⟨F,good,top⟩ := exists_max_image D card
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),emp⟩⟩
  exact ⟨F,(mem_filter.mp good).2,fun G g => top G
    (mem_filter.mpr ⟨mem_powerset.mpr g.1,g⟩)⟩

theorem Thin.loss (a : Thin F C) (sep : Disjoint U C) :
    F.card ≤ (avoid F U).card + U.card := by
  apply (avoid_loss _ _).trans
  apply Nat.add_le_add_left
  exact (sum_le_sum (s := U) (g := fun _ => 1)
    (fun x hx => a x (disjoint_left.mp sep hx))).trans (by simp)

theorem Thin.sub (a : Thin F C) (s : G ⊆ F) : Thin G C :=
  fun x hx => (card_le_card (filter_subset_filter (fun e => x ∈ e) s)).trans (a x hx)

theorem Thin.join (a : Thin F C) (b : Thin G U) (sub : G ⊆ avoid B (supp F)) :
    Thin (F ∪ G) (C ∪ U) := by
  intro x hx
  have outs := not_or.mp (mt mem_union.mpr hx)
  by_cases j : x ∈ supp F
  · apply le_trans _ (a _ outs.1)
    apply card_le_card
    intro e he
    obtain ⟨i,m⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨(mem_union.mp i).resolve_right fun g =>
      disjoint_left.mp (mem_avoid.mp (sub g)).2 m j,m⟩
  apply le_trans _ (b _ outs.2)
  apply card_le_card
  intro e he
  obtain ⟨i,m⟩ := mem_filter.mp he
  exact mem_filter.mpr ⟨(mem_union.mp i).resolve_left fun f => j (cover f m),m⟩

theorem support_sub (s : G ⊆ F) : supp G ⊆ supp F := by
  intro x hx
  obtain ⟨e,he,h⟩ := mem_biUnion.mp hx
  exact cover (s he) h

theorem avoid_small (s : U ⊆ T) : avoid F T ⊆ avoid F U :=
  fun _ he => mem_avoid.mpr ⟨(mem_avoid.mp he).1,(mem_avoid.mp he).2.mono_right s⟩

end Low

end
end Ulam.Odd
