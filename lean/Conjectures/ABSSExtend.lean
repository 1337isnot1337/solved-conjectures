import Conjectures.ABSSState

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

namespace State

variable {S T : State G} {D : Finset V} {f : V → V}

structure Fits (S : State G) (D : Finset V) (f : V → V) : Prop where
  src : D ⊆ S.X
  tgt : ∀ x ∈ D, f x ∈ S.I
  inject : Set.InjOn f ↑D
  entry : ∀ x ∈ D, G.g (f x) = G.g x ∧ 0 < S.w (x,f x)
  safe : ∀ x ∈ D, ∀ y ∈ D, G.R x y → ¬G.L (f x) (f y)

theorem extend (a : S.Fits D f) (sub : S.subboard T D f) (h : T.solved) : S.solved := by
  obtain ⟨xp,ip,good⟩ := sub
  obtain ⟨g,bj,ent,free⟩ := h
  let k := fun x => if x ∈ D then f x else g x
  have first {x} (d : x ∈ D) : k x = f x := ite_eq_left d
  have second {x} (t : x ∈ T.X) : k x = g x :=
    ite_eq_right (mem_sdiff.mp (xp ▸ t)).2
  have casesX {x} (t : x ∈ S.X) : x ∈ D ∨ x ∈ T.X := by rw [xp,mem_sdiff]; tauto
  have dest {x} (t : x ∈ T.X) : g x ∈ S.I ∧ g x ∉ D.image f := by
    have ht : g x ∈ T.I := bj.mapsTo t
    exact mem_sdiff.mp (ip ▸ ht)
  have mix {x y} (d : x ∈ D) (t : y ∈ T.X) : k x ≠ k y := by
    rw [first d,second t]
    exact fun e => (dest t).2 (mem_image.mpr ⟨x,d,e⟩)
  have between {x y} (d : x ∈ D) (t : y ∈ T.X) : ¬G.edge (y,k y) (x,k x) := by
    rw [first d,second t]
    exact (good y t _ (bj.mapsTo t) (ent y t).2).2 x d
  refine ⟨k,⟨?_,?_,?_⟩,?_,?_⟩
  · intro x hx
    rcases casesX hx with d|t
    · rw [first d]; exact a.tgt x d
    · rw [second t]; exact (dest t).1
  · intro x hx y hy e
    rcases casesX hx with d|t <;> rcases casesX hy with u|v
    · rw [first d,first u] at e; exact a.inject d u e
    · exact (mix d v e).elim
    · exact (mix u t e.symm).elim
    · rw [second t,second v] at e; exact bj.injOn t v e
  · intro i hi
    by_cases h : i ∈ D.image f
    · obtain ⟨x,d,rfl⟩ := mem_image.mp h
      exact ⟨x,a.src d,first d⟩
    · have hv : i ∈ T.I := by rw [ip]; exact mem_sdiff.mpr ⟨hi,h⟩
      obtain ⟨x,t,e⟩ := bj.surjOn hv
      exact ⟨x,(mem_sdiff.mp (xp ▸ show x ∈ T.X from t)).1,(second t).trans e⟩
  · intro x hx
    rcases casesX hx with d|t
    · rw [first d]; exact a.entry x d
    · rw [second t]
      exact ⟨(ent x t).1,(good x t _ (bj.mapsTo t) (ent x t).2).1⟩
  · intro x hx y hy r l
    rcases casesX hx with d|t <;> rcases casesX hy with u|v
    · rw [first d,first u] at l; exact a.safe _ d _ u r l
    · exact between d v ⟨G.rs r,G.ls l⟩
    · exact between u t ⟨r,l⟩
    · rw [second t,second v] at l; exact free _ t _ v r l

end State

end
end ABSS
