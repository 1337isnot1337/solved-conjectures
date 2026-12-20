import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum

namespace PathPair
open Finset Function
open scoped Classical
noncomputable section

variable {I X Y Z : Type} [Fintype I] {b d n : ℕ} {f : I → X} {g : I → Y}

def Cap (f : I → X) (b : ℕ) : Prop :=
  ∀ x, (univ.filter fun i => f i = x).card ≤ b

theorem Cap.of_inj [Fintype Y]
    (h : Injective (fun i => (f i,g i))) : Cap f (Fintype.card Y) := by
  intro x
  rw [← card_univ]
  refine card_le_card_of_injOn g (fun _ _ => mem_univ _) ?_
  intro i hi j hj hij
  exact h (Prod.ext ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) hij)

theorem Cap.of_fin {u : I → Fin b}
    (h : Injective (fun i => (f i,u i))) : Cap f b := by
  simpa only [Fintype.card_fin] using Cap.of_inj h

theorem Cap.index [Fintype Y] (h : Cap f (Fintype.card Y)) :
    ∃ l : I → Y, Injective (fun i => (f i,l i)) := by
  let F (x : X) := univ.filter fun i => f i = x
  have get (x : X) : Nonempty (↥(F x) ↪ Y) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe]
    exact h x
  let j (x : X) := Classical.choice (get x)
  let l (i : I) := j (f i) ⟨i, mem_filter.mpr ⟨mem_univ _,rfl⟩⟩
  have eq (i : I) (x : X) (e : f i = x) :
      l i = j x ⟨i,mem_filter.mpr ⟨mem_univ _,e⟩⟩ := by subst x; rfl
  refine ⟨l,?_⟩
  intro i k h
  have e : f i = f k := congrArg Prod.fst h
  have a : l i = l k := congrArg Prod.snd h
  rw [eq i _ e, eq k _ rfl] at a
  exact congrArg Subtype.val ((j _).injective a)

theorem Cap.label (h : Cap f b) : ∃ l : I → Fin b, Injective (fun i => (f i,l i)) := by
  apply Cap.index
  simpa only [Fintype.card_fin]
end
end PathPair
