import Conjectures.PathPairExpansion
import Mathlib.Combinatorics.Hall.Basic

namespace PathPair
open Finset Function SimpleGraph
open scoped Classical
noncomputable section

variable {I V W : Type} {G H : SimpleGraph V} {x y a c : I → V}

namespace Reserve
open Filter Real PCF
variable {n M k r h a J : ℕ} {X : Type}

variable [Fintype V] [Fintype I]

theorem port_hall (L : V → Fin r → Fin M) (size : k ≤ M)
    (expand : ∀ a, 0 < a → a ≤ k → ¬ trapped a L)
    (x : I → V) (inj : Injective x) (few : Fintype.card I ≤ k) :
    ∃ f : I → Fin M, Injective f ∧ ∀ i, ∃ j, L (x i) j = f i := by
  let T (i : I) := univ.image (L (x i))
  have hall (U : Finset I) : U.card ≤ (U.biUnion T).card := by
    by_contra! bad
    have pos : 0 < U.card := lt_of_le_of_lt (Nat.zero_le _) bad
    have sm := (card_le_univ U).trans few
    obtain ⟨S,h,sub,e⟩ := exists_subsuperset_card_eq (subset_univ (U.biUnion T))
      bad.le (by simpa only [card_univ,Fintype.card_fin] using sm.trans size)
    apply expand U.card pos sm
    refine ⟨U.image x,mem_powersetCard.mpr ⟨subset_univ _,card_image_of_injective _ inj⟩,
      S,mem_powersetCard.mpr ⟨sub,e⟩,?_⟩
    intro v hv j
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    exact h (mem_biUnion.mpr ⟨i,hi,mem_image_of_mem _ (mem_univ j)⟩)
  obtain ⟨f,i,h⟩ := (all_card_le_biUnion_card_iff_exists_injective T).mp hall
  exact ⟨f,i,fun j => by simpa [T] using h j⟩

def Available (V X : Type) [Fintype V] (k r J : ℕ) :=
  ∃ A : V → Finset X, (∀ v, (A v).card ≤ r) ∧
    (∀ x, (univ.filter fun v => x ∈ A v).card ≤ J) ∧
    ∀ (I : Type) [Fintype I] (x : I → V), Injective x → Fintype.card I ≤ k →
      ∃ f : I → X, Injective f ∧ ∀ i, f i ∈ A (x i)

open Price

def repair (L : V → Fin r → Fin M) (J : ℕ) (f : Fin M ⊕ ↥(excluded L J) ↪ X)
    (v : V) : Finset X :=
  if h : v ∈ excluded L J then {f (.inr ⟨v,h⟩)} else univ.image fun i => f (.inl (L v i))

end Reserve

end
end PathPair
