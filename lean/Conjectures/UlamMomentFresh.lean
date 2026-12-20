import Conjectures.PCFProb

/-! Choosing compatible row witnesses by maximality. -/

namespace Ulam.Moment
open Finset Function PCF
open scoped Classical
noncomputable section

variable {Y X I Ω : Type} {S U : Finset Y} {P : Y → (I → X) → Prop}
  {f : Y → I → X} {c C : ℝ}

structure Consistent (P : Y → (I → X) → Prop) (S : Finset Y) (f : Y → I → X) : Prop where
  legal : ∀ y ∈ S, P y (f y)
  injective : ∀ i, Set.InjOn (fun y => f y i) ↑S

variable [DecidableEq Y] [DecidableEq X]

theorem Consistent.insert (h : Consistent P S f) {y : Y} {v : I → X} (p : P y v)
    (fresh : ∀ i, v i ∉ S.image fun z => f z i) :
    Consistent P (insert y S) (update f y v) := by
  constructor
  · intro z hz
    by_cases eq : z = y
    · subst z
      rwa [update_self]
    rw [update_of_ne eq]
    exact h.legal z ((mem_insert.mp hz).resolve_left eq)
  intro i x hx z hz e
  change update f y v x i = update f y v z i at e
  by_cases a : x = y
  · subst x
    by_cases b : z = y
    · exact b.symm
    rw [update_self,update_of_ne b] at e
    exact (fresh i (mem_image.mpr ⟨z,(mem_insert.mp hz).resolve_left b,e.symm⟩)).elim
  by_cases b : z = y
  · subst z
    rw [update_of_ne a,update_self] at e
    exact (fresh i (mem_image.mpr ⟨x,(mem_insert.mp hx).resolve_left a,e⟩)).elim
  rw [update_of_ne a,update_of_ne b] at e
  exact h.injective i ((mem_insert.mp hx).resolve_left a) ((mem_insert.mp hz).resolve_left b) e

theorem maximal [Nonempty X] (U : Finset Y) (P : Y → (I → X) → Prop) :
    ∃ S ⊆ U, ∃ f, Consistent P S f ∧
      ∀ y ∈ U, y ∉ S → ¬∃ v, P y v ∧ ∀ i, v i ∉ S.image fun z => f z i := by
  let B := U.powerset.filter (fun S => ∃ f, Consistent P S f)
  have empty : Consistent P ∅ (fun _ _ => Classical.arbitrary X) := ⟨by simp,by simp⟩
  have ne : B.Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),_,empty⟩⟩
  obtain ⟨S,hS,top⟩ := exists_max_image B card ne
  obtain ⟨m,f,h⟩ := mem_filter.mp hS
  have su := mem_powerset.mp m
  refine ⟨S,su,f,h,?_⟩
  rintro y hy n ⟨v,p,t⟩
  have a : insert y S ∈ B := mem_filter.mpr
    ⟨mem_powerset.mpr (insert_subset hy su),_,h.insert p t⟩
  have r := top _ a
  rw [card_insert_of_notMem n] at r
  omega
end
end Ulam.Moment
