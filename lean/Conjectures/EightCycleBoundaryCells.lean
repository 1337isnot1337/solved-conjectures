import Conjectures.EightCycleBoundaryPrivate
import Conjectures.EightCycleBoundaryDefs

namespace EightCycle.Boundary
open Finset Quad
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] {R S : A → B → Prop}
  {a x y z : A} {b c d : B} {h k n t C D : ℕ}

variable {X : Fin t → A} {Y : Fin t → B}

def mask (X : Fin t → A) (Y : Fin t → B) :=
  univ.filter (fun p : A × B => (∀ i, X i ≠ p.1) ∧ (∀ j, Y j ≠ p.2))

def cell (R : A → B → Prop) (X : Fin t → A) (Y : Fin t → B) (p : Fin t × Fin t) :=
  own (flip R) Y p.2 ×ˢ own R X p.1

theorem cell_disjoint (R : A → B → Prop) (X : Fin t → A) (Y : Fin t → B) :
    Set.PairwiseDisjoint (↑(univ : Finset (Fin t × Fin t))) (cell R X Y) := by
  intro i _ j _ ne
  apply disjoint_left.mpr
  intro p hi hj
  obtain ⟨m,n⟩ := mem_product.mp hi
  obtain ⟨u,v⟩ := mem_product.mp hj
  exact ne (Prod.ext (own_unique n v) (own_unique m u))

theorem cell_mask (g : Grid R X Y) (p : Fin t × Fin t) : cell R X Y p ⊆ mask X Y := by
  rintro ⟨a,b⟩ h
  obtain ⟨m,n⟩ := mem_product.mp h
  refine mem_filter.mpr ⟨mem_univ _,fun i e => ?_,fun j e => ?_⟩
  · change X i = a at e
    subst a
    exact g.1 i p.2 (mem_own.mp m).1
  · change Y j = b at e
    subst b
    exact g.1 p.1 j (mem_own.mp n).1

omit [Fintype A] in
theorem own_size (d : Degrees R t D) (X : Fin t → A) (i : Fin t) :
    (own R X i).card ≤ D*t^64 := by
  refine le_trans (card_le_card ?_) (d (X i))
  exact fun _ h => mem_filter.mpr ⟨mem_univ _,(mem_own.mp h).1⟩

theorem cell_size (d : Degrees R t D) (e : Degrees (flip R) t D)
    (X : Fin t → A) (Y : Fin t → B) (p : Fin t × Fin t) :
    (cell R X Y p).card ≤ (D*t^64)^2 := by
  rw [cell,card_product,sq]
  exact Nat.mul_le_mul (own_size e _ _) (own_size d _ _)

end
end EightCycle.Boundary
