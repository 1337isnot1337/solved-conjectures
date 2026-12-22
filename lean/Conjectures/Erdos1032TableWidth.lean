import Conjectures.Erdos1032TableCard
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace Erdos1032
open Finset Function Table
open scoped Classical
noncomputable section

variable {k H R m : ℕ}

theorem fill_fibers {I : Type} [Fintype I] {a j : ℕ} (cap : j ≤ Fintype.card I*a) :
    ∃ f : I → ℕ, (∀ i, f i ≤ a) ∧ ∑ i, f i = j := by
  have sz : j ≤ (univ : Finset (I × Fin a)).card := by
    rw [card_univ,Fintype.card_prod,Fintype.card_fin]
    exact cap
  obtain ⟨T,_,ht⟩ := exists_subset_card_eq sz
  let F (i : I) := T.filter fun p => p.1 = i
  refine ⟨fun i => (F i).card,?_,?_⟩
  · intro i
    refine (card_le_card_of_injOn (t:=(univ : Finset (Fin a))) Prod.snd
      (fun _ _ => mem_univ _) ?_).trans_eq (by simp)
    intro x hx y hy eq
    exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) eq
  rw [← ht]
  exact (card_eq_sum_card_fiberwise (s:=T) (t:=univ) (f:=Prod.fst)
    (fun _ _ => mem_univ _)).symm

theorem fill_width {a j : ℕ} (ha : 0 < a) (em : m = 2*a)
    (cap : j ≤ blockCount * H * a) :
    ∃ w : Width H m, ∑ i, w.size i = blockCount * H * a + j := by
  rw [← core_size] at cap
  obtain ⟨f,hf,total⟩ := fill_fibers cap
  let w : Width H m := ⟨fun i => a+f i,fun i => by omega,fun i => by omega,
    fun i => by have := hf i; omega⟩
  refine ⟨w,?_⟩
  change (∑ i, (a+f i)) = _
  rw [sum_add_distrib,total,sum_const,card_univ,core_size,nsmul_eq_mul,Nat.cast_id]

end
end Erdos1032
