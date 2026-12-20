import Conjectures.UlamOddHighDegrees

/-! A common kernel can withstand arbitrary forbidden sets. Otherwise remove a bad list for every prospective kernel and apply the large-subsystem hypothesis once. -/

namespace Ulam.Odd.High
open Finset Filter
open scoped Classical
noncomputable section

open Ulam.Duo Real
variable {V : Type} [DecidableEq V] {n m d r j k i h b : ℕ} {A B J : System V}
  {S T I U : Finset V} {x : V} {t z : ℝ}

variable [Fintype V]

theorem delete_lists (a : Uniform (arity d) A)
    (eq : sizes A (arity d) h = range d) (small : i < d)
    (W : Finset V → Finset V) (cap : ∀ I, I.card = i → (W I).card ≤ k) :
    ∃ E ⊆ A, A.card ≤ E.card + k*(Fintype.card V)^(d-1)*(arity d*h)^(d+1) ∧
      ∀ e ∈ E, ∀ I, I.card = i → I ⊆ e → Disjoint (e \ I) (W I) := by
  let P := powersetCard i (univ : Finset V)
  let Bad (I : Finset V) := (W I \ I).biUnion fun x => A.filter (fun e => insert x I ⊆ e)
  have each (I) (m : I ∈ P) :
      (Bad I).card ≤ k*((Fintype.card V)^(d-(i+1))*(arity d*h)^(d+1)) := by
    have len := (mem_powersetCard.mp m).2
    have bound (x) (hx : x ∈ W I \ I) : codegree A (insert x I) ≤
        (Fintype.card V)^(d-(i+1))*(arity d*h)^(d+1) := by
      have card := card_insert_of_notMem (mem_sdiff.mp hx).2
      rw [len] at card
      have t := source_small a eq (show (insert x I).card ≤ d by omega)
      rwa [card] at t
    refine card_biUnion_le.trans ((sum_le_sum bound).trans ?_)
    rw [sum_const,smul_eq_mul]
    exact Nat.mul_le_mul_right _ ((card_le_card sdiff_subset).trans (cap I len))
  have total : (P.biUnion Bad).card ≤ k*(Fintype.card V)^(d-1)*(arity d*h)^(d+1) := by
    refine card_biUnion_le.trans ((sum_le_sum each).trans ?_)
    rw [sum_const,smul_eq_mul]
    have upper : P.card ≤ (Fintype.card V)^i := by
      unfold P
      rw [card_powersetCard,card_univ]
      exact Nat.choose_le_pow _ _
    refine (Nat.mul_le_mul_right _ upper).trans_eq ?_
    rw [mul_left_comm,← mul_assoc _ ((Fintype.card V)^(d-(i+1))),← pow_add,
      show i+(d-(i+1))=d-1 by omega,mul_assoc k]
  refine ⟨A \ P.biUnion Bad,sdiff_subset,?_,?_⟩
  · have size := card_le_card (show A ⊆ (A \ P.biUnion Bad) ∪ P.biUnion Bad from
      fun x hx => by by_cases m : x ∈ P.biUnion Bad <;> simp [m,hx])
    exact size.trans ((card_union_le _ _).trans (Nat.add_le_add_left total _))
  intro e he I len sub
  refine disjoint_left.mpr fun x hx bad => (mem_sdiff.mp he).2 ?_
  exact mem_biUnion.mpr ⟨I,mem_powersetCard.mpr ⟨subset_univ _,len⟩,
    mem_biUnion.mpr ⟨x,mem_sdiff.mpr ⟨bad,(mem_sdiff.mp hx).2⟩,
      mem_filter.mpr ⟨(mem_sdiff.mp he).1,insert_subset (mem_sdiff.mp hx).1 sub⟩⟩⟩

end
end Ulam.Odd.High
