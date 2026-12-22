import Conjectures.EightCycleEvents

namespace EightCycle.Shifts
open Finset
noncomputable section

open scoped Classical
open Function
variable {C K F X Y U V M : Type*} {b n m k l D R L p q r t : ℕ}

theorem tally {A : Finset X} (B : Finset Y) (P : Y → X → Prop)
    (cover : ∀ x ∈ A, ∃ y ∈ B, P y x)
    (bound : ∀ y ∈ B, ∀ S : Finset X, S ⊆ A → (∀ x ∈ S, P y x) → p * S.card ≤ n) :
    p * A.card ≤ B.card * n := by
  let g := fun y => A.filter (P y)
  have ha : A ⊆ B.biUnion g := by
    intro x hx
    obtain ⟨y,hy,hp⟩ := cover x hx
    exact mem_biUnion.mpr ⟨y,hy,mem_filter.mpr ⟨hx,hp⟩⟩
  apply (Nat.mul_le_mul_left p ((card_le_card ha).trans card_biUnion_le)).trans
  rw [mul_sum]
  have ht : ∑ y ∈ B, p * (g y).card ≤ ∑ _ ∈ B, n := by
    exact sum_le_sum fun y hy =>
      bound y hy _ (filter_subset _ _) (fun _ hx => (mem_filter.mp hx).2)
  simpa only [sum_const,smul_eq_mul] using ht

theorem pieces {A : Finset X} (B : Finset Y) (P : Y → X → Prop)
    (cover : ∀ x ∈ A, ∃ y ∈ B, P y x)
    (bound : ∀ y ∈ B, ∀ S : Finset X, S ⊆ A → (∀ x ∈ S, P y x) → S.card ≤ n) :
    A.card ≤ B.card * n := by
  simpa only [one_mul] using tally (p:=1) (n:=n) B P cover
    (fun y hy S hs he => (one_mul _).le.trans (bound y hy S hs he))

theorem fibers {A : Finset X} (B : Finset Y) (f : X → Y) (hf : ∀ x ∈ A, f x ∈ B)
    (bound : ∀ y ∈ B, ∀ S : Finset X, S ⊆ A → (∀ x ∈ S, f x = y) → S.card ≤ n) :
    A.card ≤ B.card * n :=
  pieces B (fun y x => f x = y) (fun x hx => ⟨_,hf x hx,rfl⟩) bound

theorem pack {A : Finset X} {B : Finset Y} (g : X → Y)
    (hg : ∀ x ∈ A, g x ∈ B) (hi : ∀ x ∈ A, ∀ y ∈ A, g x = g y → x = y) :
    A.card ≤ B.card :=
  card_le_card_of_injOn g (fun x => hg x) (fun x hx y hy => hi x hx y hy)

theorem pack_univ [Fintype Y] {A : Finset X} (g : X → Y)
    (hi : ∀ x ∈ A, ∀ y ∈ A, g x = g y → x = y) : A.card ≤ Fintype.card Y := by
  rw [← card_univ]
  exact pack g (fun _ _ => mem_univ _) hi

end
end EightCycle.Shifts
