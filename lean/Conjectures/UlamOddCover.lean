import Conjectures.UlamOddSunflower
import Mathlib.Algebra.BigOperators.Intervals

namespace Ulam.Odd
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n m d r q h : ℕ} {V : Type} {H : Fin 2 → System V} {A B F : System V}

open Duo
variable [DecidableEq V] {T U : Finset V} {i : ℕ}

theorem charge (A : System V) (T C : Finset V)
    (get : ∀ e ∈ A, T ⊆ e → ∃ x ∈ C, x ∈ e) :
    codegree A T ≤ ∑ x ∈ C, codegree A (insert x T) := by
  have sub : (A.filter fun e => T ⊆ e) ⊆
      C.biUnion (fun x => A.filter fun e => insert x T ⊆ e) := by
    intro e he
    obtain ⟨a,t⟩ := mem_filter.mp he
    obtain ⟨x,hx,c⟩ := get e a t
    exact mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨a,insert_subset c t⟩⟩
  exact (card_le_card sub).trans card_biUnion_le

theorem full (a : Uniform r A) (eq : T.card = r) : codegree A T ≤ 1 := by
  apply card_le_one.mpr
  have all (e) (he : e ∈ A.filter fun e => T ⊆ e) : T = e :=
    eq_of_subset_of_card_le (mem_filter.mp he).2 ((a _ (mem_filter.mp he).1).trans eq.symm).le
  exact fun e he f hf => (all e he).symm.trans (all f hf)

variable [Fintype V]

theorem next_set (a : Uniform r A) (T : Finset V) (l : T.card < r) (h : ℕ) (hq : h-1 ≤ q) :
    ∃ C : Finset V, C.card ≤ (if T.card ∈ sizes A r h then Fintype.card V else r*q) ∧
      Disjoint C T ∧ ∀ e ∈ A, T ⊆ e → ∃ x ∈ C, x ∈ e := by
  split
  · refine ⟨univ \ T,card_le_univ _,sdiff_disjoint,?_⟩
    intro e he ht
    have pos : 0 < (e \ T).card := by rw [card_sdiff_of_subset ht,a _ he]; omega
    obtain ⟨x,hx⟩ := card_pos.mp pos
    exact ⟨x,mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hx).2⟩,(mem_sdiff.mp hx).1⟩
  next miss =>
    obtain ⟨C,b,u⟩ := missing_sharp a l (fun f => miss (mem_sizes.mpr ⟨l,T,rfl,f⟩))
    exact ⟨C,b.trans (Nat.mul_le_mul_left _ hq),u⟩

theorem branches_aux (a : Uniform r A) (T : Finset V) (cap : T.card ≤ r) (h : ℕ) (hq : h-1 ≤ q) :
    codegree A T ≤ ∏ j ∈ Ico T.card r, if j ∈ sizes A r h then Fintype.card V else r*q := by
  by_cases eq : T.card = r
  · simpa [eq] using full a eq
  have l := lt_of_le_of_ne cap eq
  obtain ⟨C,len,sep,get⟩ := next_set a T l h hq
  rw [prod_eq_prod_Ico_succ_bot l]
  let f (j : ℕ) := if j ∈ sizes A r h then Fintype.card V else r*q
  calc
    _ ≤ ∑ x ∈ C, codegree A (insert x T) := charge A T C get
    _ ≤ ∑ _ ∈ C, ∏ j ∈ Ico (T.card+1) r, f j := by
      apply sum_le_sum
      intro x hx
      have step := card_insert_of_notMem (show x ∉ T from disjoint_left.mp sep hx)
      have b := branches_aux a (insert x T) (by omega) h hq
      rw [step] at b
      exact b
    _ ≤ _ := by rw [sum_const,smul_eq_mul]; exact Nat.mul_le_mul_right _ len
termination_by r-T.card
decreasing_by omega

theorem branches (a : Uniform r A) (T : Finset V) (cap : T.card ≤ r) (h : ℕ) :
    codegree A T ≤ ∏ j ∈ Ico T.card r, if j ∈ sizes A r h then Fintype.card V else r*h := by
  exact branches_aux a T cap h (Nat.sub_le _ _)

end
end Ulam.Odd
