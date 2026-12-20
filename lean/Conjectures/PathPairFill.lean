import Conjectures.PathPairRemove
import Conjectures.PathPairBalance

namespace PathPair
open Finset Function
open scoped Classical
noncomputable section

variable {I X Y Z : Type} [Fintype I] {b d n : ℕ} {f : I → X} {g : I → Y}

theorem regular_slots [Fintype Z] (π : Equiv.Perm (Z × Fin b)) :
    Regular univ (fun a => (π a).1) b := by
  intro z
  have e : (univ.filter fun a => (π a).1 = z).card = (univ : Finset (Fin b)).card := by
    refine card_bij' (fun a _ => (π a).2) (fun c _ => π.symm (z,c))
      (fun _ _ => mem_univ _) ?_ ?_ ?_
    · intro c _
      simp
    · intro a ha
      have h : (π a).1 = z := (mem_filter.mp ha).2
      rw [← h,Prod.mk.eta,π.symm_apply_apply]
    · intro c _
      simp
  simpa using e

theorem slot_colors [Fintype Z] (π : Equiv.Perm (Z × Fin b)) :
    ∃ c : Z × Fin b → Fin b, Injective (fun a => (a.1,c a)) ∧
      Injective (fun a => ((π a).1,c a)) := by
  obtain ⟨l,h,u,v⟩ := decompose (regular_slots (Equiv.refl _)) (regular_slots π)
  let c (a : Z × Fin b) : Fin b := ⟨l a,h a (mem_univ _)⟩
  refine ⟨c,?_,?_⟩
  · intro i j e
    exact u (mem_univ i) (mem_univ j) (congrArg (fun a : Z × Fin b => (a.1,a.2.val)) e)
  · intro i j e
    exact v (mem_univ i) (mem_univ j) (congrArg (fun a : Z × Fin b => (a.1,a.2.val)) e)
end
end PathPair
