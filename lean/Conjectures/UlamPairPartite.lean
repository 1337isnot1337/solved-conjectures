import Conjectures.UlamPairSource
import Conjectures.UnavoidablePartite

namespace Ulam
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} {n k m r : ℕ}
variable {H K : Fin k → System V} {F : System V}

namespace Pairs
open Duo Real Filter
variable [DecidableEq V] {A B Q R : System V} {T U : Finset V} {g : Finset V → Finset V}
  {s h d j b : ℕ} {p : Equiv.Perm V}

open UnavoidablePartite UnavoidableBranching

def headPair (x : Fin 3 → V) : Finset V := {x 0,x 1}

theorem triple_edge (x : Fin 3 → V) : edge x = insert (x 2) (headPair x) := by
  ext v
  simp only [edge,headPair,mem_insert,mem_singleton,mem_image,mem_univ,true_and]
  constructor
  · rintro ⟨i,rfl⟩
    fin_cases i <;> simp
  · rintro (rfl|rfl|rfl)
    · exact ⟨2,rfl⟩
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩

variable {S : Finset (Fin 3 → V)}

theorem head_pair (t : Partite S) (x : Fin 3 → V) (hx : x ∈ S) :
    (headPair x).card = 2 ∧ Disjoint (headPair x) (S.image fun y => y 2) := by
  unfold headPair
  refine ⟨card_pair_eq_two_iff.mpr fun e => (by decide : (0:Fin 3) ≠ 1)
    (t x hx x hx 0 1 e),disjoint_left.mpr ?_⟩
  intro v hv h
  obtain ⟨y,hy,rfl⟩ := mem_image.mp h
  rcases mem_insert.mp hv with h0|h1
  · exact (by decide : (2:Fin 3) ≠ 0) (t y hy x hx 2 0 h0)
  exact (by decide : (2:Fin 3) ≠ 1) (t y hy x hx 2 1 (mem_singleton.mp h1))

omit [DecidableEq V] in
theorem edge_inj (t : Partite S) : Set.InjOn edge (↑S : Set (Fin 3 → V)) := by
  intro x hx y hy eq
  funext i
  have mem : x i ∈ edge y := eq ▸ mem_image_of_mem x (mem_univ i)
  obtain ⟨j,_,e⟩ := mem_image.mp mem
  rw [t y hy x hx j i e] at e
  exact e.symm

end Pairs

end
end Ulam
