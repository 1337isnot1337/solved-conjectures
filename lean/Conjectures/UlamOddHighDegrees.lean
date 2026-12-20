import Conjectures.UlamOddHighProject
import Conjectures.UlamOddPetals

/-! Counting extensions gives both codegree bounds in the second case. For the target bound sum the degree product inequality over a cover of the source edges. -/

namespace Ulam.Odd.High
open Finset Filter
open scoped Classical
noncomputable section

open Ulam.Duo Real
variable {V : Type} [DecidableEq V] {n m d r j k i h b : ℕ} {A B J : System V}
  {S T I U : Finset V} {x : V} {t z : ℝ}

theorem covered_sum (A P : System V) (cover : ∀ e ∈ A, ∃ s ∈ P, s ⊆ e) :
    A.card ≤ ∑ s ∈ P, codegree A s := by
  have sub : A ⊆ P.biUnion (fun s => A.filter fun e => s ⊆ e) := by
    intro e he
    obtain ⟨s,hs,l⟩ := cover e he
    exact mem_biUnion.mpr ⟨s,hs,mem_filter.mpr ⟨he,l⟩⟩
  exact (card_le_card sub).trans card_biUnion_le

variable [Fintype V]

theorem source_large (a : Uniform (arity d) A)
    (eq : sizes A (arity d) h = range d)
    (lo : d ≤ T.card) (hi : T.card ≤ arity d) :
    codegree A T ≤ (arity d*h)^(arity d-T.card) := by
  refine (branches a T hi h).trans_eq ?_
  have id (i) (hi : i ∈ Ico T.card (arity d)) : i ∉ sizes A (arity d) h := by
    rw [eq]
    exact fun j => (mem_range.mp j).not_ge (lo.trans (mem_Ico.mp hi).1)
  rw [prod_congr rfl (show ∀ i ∈ Ico T.card (arity d), _ from
    fun i hi => ite_eq_right (id i hi)),prod_const,Nat.card_Ico]

theorem source_small (a : Uniform (arity d) A)
    (eq : sizes A (arity d) h = range d) (hi : T.card ≤ d) :
    codegree A T ≤ (Fintype.card V)^(d-T.card) * (arity d*h)^(d+1) := by
  refine (branches a T (by unfold arity; omega) h).trans_eq ?_
  have same : (Ico T.card (arity d)).filter (· ∈ sizes A (arity d) h) = Ico T.card d := by
    ext i
    rw [mem_filter,eq,mem_Ico,mem_Ico,mem_range,arity]
    omega
  rw [budget,same,Nat.card_Ico,Nat.card_Ico,
    show arity d-T.card-(d-T.card) = d+1 by unfold arity; omega]

end
end Ulam.Odd.High
