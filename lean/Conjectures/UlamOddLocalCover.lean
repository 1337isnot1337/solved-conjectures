import Conjectures.UlamOddPackStop
import Conjectures.UlamOddSpread

namespace Ulam.Odd
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n m d r q h : ℕ} {V : Type} {H : Fin 2 → System V} {A B F : System V}
open Duo

namespace Low
variable [DecidableEq V] {C T U : Finset V} {G M : System V} {p i j : ℕ} {u : Equiv.Perm V}

theorem small_cover (b : Uniform r B) (lt : U.card < r)
    (stop : Stop r p A B T) (av : Available A U.card p) :
    ∃ L : Finset V, L.card ≤ r*p ∧
      ∀ e ∈ B, U ⊆ e → ∃ x ∈ e, x ∉ U ∧ x ∈ T ∪ L := by
  have no : ¬ Petals (outside B T U) ∅ p := by
    rintro ⟨M,s,mat,l⟩
    rw [around_empty] at s
    exact (stop U lt av M s mat).not_ge l
  obtain ⟨L,len,_,get⟩ := missing (out_uniform b T U) (by simp; omega) no
  refine ⟨L,len.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)),?_⟩
  intro e he sub
  by_cases sep : Disjoint (e \ U) T
  · have inc : e \ U ∈ outside B T U := out_mem.mpr
      ⟨⟨sdiff_disjoint,by rwa [sdiff_union_of_subset sub]⟩,sep⟩
    obtain ⟨x,hx,h⟩ := get _ inc (empty_subset _)
    exact ⟨x,(mem_sdiff.mp h).1,(mem_sdiff.mp h).2,mem_union_right _ hx⟩
  obtain ⟨x,h,k⟩ := not_disjoint_iff.mp sep
  exact ⟨x,(mem_sdiff.mp h).1,(mem_sdiff.mp h).2,mem_union_left _ k⟩

def holes (r d : ℕ) := (range r).erase d

theorem local_guide {A B : System (Fin n)} {T : Finset (Fin n)}
    (b : Uniform r B) (lt : d < r) (stop : Stop r p A B T) (av : Available A d p) :
    ∃ C : Finset (Fin n) → Finset (Fin n), (∀ U, (C U).card ≤ r*p) ∧
      Rule.Guide r (holes r d) B (fun U => T ∪ C U) := by
  have get (U : Finset (Fin n)) (e : U.card = d) :=
    small_cover (U := U) b (by omega) stop (by rwa [e])
  choose! C len cover using get
  refine ⟨fun U => if U.card = d then C U else ∅,?_,?_⟩
  · intro U
    dsimp only
    split
    next eq => exact len U eq
    simp
  intro e he U s l miss
  have eq : U.card = d := by
    by_contra ne
    exact miss (mem_erase.mpr ⟨ne,mem_range.mpr l⟩)
  dsimp only
  rw [ite_eq_left eq]
  exact cover U eq _ he s

end Low

end
end Ulam.Odd
