import Conjectures.EightCycleQuadClosed

namespace EightCycle.Boundary
open Finset Quad
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] {R S : A → B → Prop}
  {a x y z : A} {b c d : B} {h k n t C D : ℕ}

def own (R : A → B → Prop) (X : Fin t → A) (i : Fin t) : Finset B :=
  univ.filter fun b => R (X i) b ∧ ∀ j, j ≠ i → ¬ R (X j) b

omit [Fintype A] in
theorem mem_own {X : Fin t → A} {i : Fin t} :
    b ∈ own R X i ↔ R (X i) b ∧ ∀ j, j ≠ i → ¬ R (X j) b := by simp [own]

omit [Fintype A] in
theorem own_unique {X : Fin t → A} {i j : Fin t} (p : b ∈ own R X i) (q : b ∈ own R X j) :
    i = j := by
  by_contra e
  exact (mem_own.mp q).2 i e (mem_own.mp p).1

def Grid (R : A → B → Prop) (X : Fin t → A) (Y : Fin t → B) :=
  (∀ i j, ¬ R (X i) (Y j)) ∧
    ∀ i j, ∃ a ∈ own (flip R) Y j, ∃ b ∈ own R X i, R a b

def Private (R : A → B → Prop) (t : ℕ) :=
  ∀ (X : Fin t → A) (Y : Fin t → B), ¬ Grid R X Y

theorem Private.dual (p : Private R t) : Private (flip R) t := by
  rintro Y X ⟨h,k⟩
  apply p X Y
  refine ⟨fun i j => h j i,?_⟩
  intro i j
  obtain ⟨b,m,a,n,r⟩ := k j i
  exact ⟨a,n,b,m,r⟩

end
end EightCycle.Boundary
