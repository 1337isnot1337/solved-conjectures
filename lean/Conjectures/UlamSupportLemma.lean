import Conjectures.UlamRegime
import Conjectures.UlamCover
import Conjectures.UlamIndex

/-! Common subsystems for two hosts, retaining the labeling of the first
host. The support is the set of vertices lying on retained edges. -/

namespace Ulam.Duo
open Finset Filter
open scoped Classical
noncomputable section

open Function Real
variable {V : Type} [DecidableEq V] {A B F G : System V} {x y : V}
  {p q : Equiv.Perm V} {T U : Finset V} {w z : ℝ} {n m s h j : ℕ}

def Carries (p : Equiv.Perm V) (F B : System V) :=
  ∀ e ∈ F, e.map p.toEmbedding ∈ B

def Hit (A B : System V) (z : ℝ) : Prop :=
  ∃ F ⊆ A, ∃ p : Equiv.Perm V, Carries p F B ∧ z ≤ F.card

def supp (F : System V) := F.biUnion id

def avoid (A : System V) (T : Finset V) :=
  A.filter fun e => Disjoint e T

theorem cover {e : Finset V} (he : e ∈ F) : e ⊆ supp F :=
  fun _ hv => mem_biUnion.mpr ⟨e,he,hv⟩

theorem support_bound {r : ℕ} (a : ∀ e ∈ F, e.card = r) :
    (supp F).card ≤ F.card*r := by
  refine card_biUnion_le.trans ?_
  rw [sum_congr rfl (show ∀ e ∈ F, (id e).card = r from a),sum_const,smul_eq_mul]

theorem avoid_sub (A : System V) (T : Finset V) : avoid A T ⊆ A := filter_subset _ _

theorem mem_avoid {e : Finset V} : e ∈ avoid A T ↔ e ∈ A ∧ Disjoint e T := mem_filter

theorem avoid_loss (A : System V) (T : Finset V) :
    A.card ≤ (avoid A T).card + ∑ x ∈ T, degree A x := by
  let parts := fun x => A.filter fun e => x ∈ e
  have sub : A ⊆ avoid A T ∪ T.biUnion parts := by
    intro e he
    by_cases h : Disjoint e T
    · exact mem_union_left _ (mem_avoid.mpr ⟨he,h⟩)
    obtain ⟨x,hx,ht⟩ := not_disjoint_iff.mp h
    exact mem_union_right _ (mem_biUnion.mpr ⟨x,ht,mem_filter.mpr ⟨he,hx⟩⟩)
  exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _))

omit [DecidableEq V] in
theorem Hit.mono (a : Hit A B z) (le : w ≤ z) : Hit A B w := by
  obtain ⟨F,s,p,f,l⟩ := a
  exact ⟨F,s,p,f,le.trans l⟩

omit [DecidableEq V] in
theorem Hit.symm (a : Hit A B z) : Hit B A z := by
  obtain ⟨F,sub,p,into,cap⟩ := a
  let E : Finset V ↪ Finset V := ⟨_,map_injective p.toEmbedding⟩
  refine ⟨F.map E,?_,p.symm,?_,by rw [card_map]; exact cap⟩
  · intro e he
    obtain ⟨f,hf,rfl⟩ := mem_map.mp he
    exact into f hf
  intro e he
  obtain ⟨f,hf,rfl⟩ := mem_map.mp he
  change (f.map p.toEmbedding).map p.symm.toEmbedding ∈ A
  rw [Finset.map_map,show p.toEmbedding.trans p.symm.toEmbedding = Embedding.refl V by
    ext a
    exact p.symm_apply_apply a]
  simpa using sub hf

omit [DecidableEq V] in
theorem Hit.piece {H : Fin 2 → System V} (a : Hit (H 0) (H 1) z) :
    ∃ F, Piece H F ∧ z ≤ F.card := by
  obtain ⟨F,sub,p,into,cap⟩ := a
  refine ⟨F,?_,cap⟩
  intro i
  have ei : i = 0 ∨ i = 1 := by omega
  rcases ei with e|e
  · subst i
    exact ⟨Equiv.refl _,fun e he => by simpa using sub he⟩
  subst i
  exact ⟨p,into⟩

end
end Ulam.Duo
