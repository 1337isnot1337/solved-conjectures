import Conjectures.UlamOddWords

namespace Ulam.Odd
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n m d r q h : ℕ} {V : Type} {H : Fin 2 → System V} {A B F : System V}

namespace Rule

def Active (r : ℕ) (X : Finset ℕ) (f : Rule r) : Prop :=
  ∀ S, S.card < r → S.card ∉ X → ∃ x ∉ S, f S = some x

def Guide (r : ℕ) (X : Finset ℕ) (A : System (Fin n)) (C : Finset (Fin n) → Finset (Fin n)) :=
  ∀ e ∈ A, ∀ T ⊆ e, T.card < r → T.card ∉ X → ∃ x ∈ e, x ∉ T ∧ x ∈ C T

theorem arrange {e : Finset (Fin n)} (he : e.card = r) :
    ∃ g : Fin r → Fin n, Injective g ∧ univ.image g = e := by
  let u := (equivFinOfCardEq he).symm
  refine ⟨fun i => (u i).val,fun i j hij => u.injective (Subtype.ext hij),?_⟩
  ext x
  constructor
  · intro hx
    obtain ⟨j,_,rfl⟩ := mem_image.mp hx
    exact (u j).property
  intro hx
  obtain ⟨j,hj⟩ := u.surjective ⟨x,hx⟩
  exact mem_image.mpr ⟨j,mem_univ _,congrArg Subtype.val hj⟩

theorem assign {A : System (Fin n)} {X : Finset ℕ} {C}
    (a : Uniform r A) (guide : Guide r X A C) {e} (he : e ∈ A) :
    ∃ f : Rule r, Active r X f ∧ ∃ g : Fin r → Fin n, Injective g ∧ univ.image g = e ∧
      Obeys f (fun _ => C) g := by
  obtain ⟨g,inj,eq⟩ := arrange (a _ he)
  have opt (T : Finset (Fin r)) : ∃ u : Option (Fin r),
      (T.card < r → T.card ∉ X → ∃ x ∉ T, u = some x) ∧
      ∀ x, u = some x → g x ∈ C (T.image g) := by
    by_cases c : T.card < r ∧ T.card ∉ X
    · have sub : T.image g ⊆ e := eq ▸ image_mono g (subset_univ T)
      have b := card_image_of_injective T inj
      obtain ⟨x,hx,out,h⟩ := guide e he _ sub (b ▸ c.1) (b ▸ c.2)
      rw [← eq] at hx
      obtain ⟨y,_,rfl⟩ := mem_image.mp hx
      refine ⟨some y,fun _ _ => ⟨y,fun j => out (mem_image_of_mem _ j),rfl⟩,?_⟩
      rintro z hz
      exact Option.some.inj hz ▸ h
    exact ⟨none,fun i j => (c ⟨i,j⟩).elim,by simp⟩
  choose f act ob using opt
  exact ⟨f,act,g,inj,eq,ob⟩

end Rule

end
end Ulam.Odd
