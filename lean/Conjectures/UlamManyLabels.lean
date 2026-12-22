import Conjectures.UlamManyCode
import Conjectures.UlamPairSource

/-! Label the endpoints of a disjoint family of pairs. The possible completions in a row exclude the endpoints of every selected pair. -/

namespace Ulam.Many
open Finset Filter
open scoped Classical
noncomputable section

open Function Real Examples
variable {k n m : ℕ} {H : Fin k → System (Fin n)}
  {A B' F : System (Fin n)} {x t z : ℝ}
open Duo
variable {V : Type} [DecidableEq V] [Fintype V] {Q R : System V} {T e : Finset V}
  {q : ℕ} {f g : Fin q × Fin 2 ↪ V} {D : Fin q → Finset V} {i : Fin q} {v : V}


def base (f : Fin q × Fin 2 ↪ V) (i : Fin q) :=
  univ.image fun j => f (i,j)

def leaves (Q : System V) (f : Fin q × Fin 2 ↪ V) (i : Fin q) :=
  Ulam.Pairs.options Q (univ.map f) (base f i)

theorem leaf_iff : v ∈ leaves Q f i ↔ v ∉ univ.map f ∧ insert v (base f i) ∈ Q :=
  Ulam.Pairs.option_iff

theorem select_bases (tr : Triple Q) (hV : 0 < Fintype.card V)
    (many : m ≤ 8*(Q.filter (largePair Q z)).card)
    (room : 16*q*Fintype.card V^2 ≤ m) (big : 4*(q:ℝ) ≤ z) :
    ∃ f : Fin q × Fin 2 ↪ V, ∀ i, z/2 ≤ (leaves Q f i).card := by
  obtain ⟨P,dis,size,strong⟩ := supply_pairs tr hV many room
  obtain ⟨f,hf⟩ := dis.index (fun _ he => (strong _ he).1) size
  refine ⟨f,?_⟩
  intro i
  obtain ⟨pair,large⟩ := strong (base f i) (hf i)
  have sub : (univ.filter fun y => base f i ∈ link Q y) ⊆ univ.map f ∪ leaves Q f i := by
    intro y hy
    by_cases hit : y ∈ univ.map f
    · exact mem_union_left _ hit
    exact mem_union_right _ (leaf_iff.mpr ⟨hit,(mem_link.mp (mem_filter.mp hy).2).2⟩)
  have cnt := (card_le_card sub).trans (card_union_le _ _)
  rw [← tr.codegree_eq pair,card_map,card_univ,Fintype.card_prod,
    Fintype.card_fin,Fintype.card_fin] at cnt
  have cap : (codegree Q (base f i):ℝ) ≤ q*2 + ((leaves Q f i).card:ℝ) := by
    exact_mod_cast cnt
  linarith only [cap,big,large]

omit [Fintype V] in
theorem base_in (f : Fin q × Fin 2 ↪ V) (i : Fin q) :
    base f i ⊆ univ.map f := by
  intro v hv
  obtain ⟨j,_,rfl⟩ := mem_image.mp hv
  exact mem_map_of_mem _ (mem_univ _)

omit [Fintype V] in
theorem base_injective (f : Fin q × Fin 2 ↪ V) : Injective (base f) := by
  intro i j h
  have z : f (i,0) ∈ base f j := by
    rw [← h]
    exact mem_image_of_mem _ (mem_univ _)
  obtain ⟨l,_,eq⟩ := mem_image.mp z
  exact (congrArg Prod.fst (f.injective eq)).symm

end
end Ulam.Many
