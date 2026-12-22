import Conjectures.PCFCoupleTrial

/-! A fixed tie breaking of the schedule, used for exposing
the permutations within each round. -/

namespace PCF
open Finset
noncomputable section

variable {V : Type} [DecidableEq V] {R : ℕ} {σ : V → Fin R} {x y : V}

structure Chronology (σ : V → Fin R) where
  order : List V
  unique : order.Nodup
  full : ∀ x, x ∈ order
  time : ∀ x y, order.idxOf x < order.idxOf y → (σ x).val ≤ (σ y).val

theorem chronology [Fintype V] (σ : V → Fin R) : Nonempty (Chronology σ) := by
  let s : List V := univ.toList
  let r (x y : V) := decide ((σ x).val ≤ (σ y).val)
  let l := s.mergeSort r
  have perm : l.Perm s := List.mergeSort_perm s r
  have all (x : V) : x ∈ l := by rw [perm.mem_iff]; simp [s]
  refine ⟨l,perm.nodup_iff.mpr (nodup_toList _),all,?_⟩
  intro x y lt
  have pair : l.Pairwise (fun x y => r x y = true) := by
    apply List.pairwise_mergeSort
    · intro a b c
      simp only [r,decide_eq_true_eq]
      exact le_trans
    intro a b
    simpa [r] using le_total (σ a).val (σ b).val
  have hx := List.idxOf_lt_length_iff.mpr (all x)
  have hy := List.idxOf_lt_length_iff.mpr (all y)
  have eq := List.pairwise_iff_get.mp pair ⟨_,hx⟩ ⟨_,hy⟩ lt
  simpa only [List.get_eq_getElem,List.getElem_idxOf,r,decide_eq_true_eq] using eq

def Chronology.rank (L : Chronology σ) (x : V) := L.order.idxOf x

def Chronology.prior (L : Chronology σ) (x : V) := L.order.take (L.rank x)

theorem Chronology.mem_prior (L : Chronology σ) : y ∈ L.prior x ↔ L.rank y < L.rank x :=
  List.mem_take_iff_idxOf_lt (L.full y)

theorem Chronology.inj (L : Chronology σ) : Function.Injective L.rank :=
  fun x _ e => (List.idxOf_inj (L.full x)).mp e

theorem Chronology.earlier (L : Chronology σ) (lt : (σ y).val < (σ x).val) :
    L.rank y < L.rank x := by
  by_contra! le
  rcases le.eq_or_lt with e|e
  · exact (not_le.mpr lt) (by rw [L.inj e])
  exact (not_le.mpr lt) (L.time x y e)

end
end PCF
