import Conjectures.UlamOddPetals

/-! Identities for links at disjoint sets, including the link degree used for capped row weights. -/

namespace Ulam.Odd.High
open Finset Filter
open scoped Classical
noncomputable section

open Ulam.Duo Real
variable {V : Type} [DecidableEq V] {n m d r j k i h b : ℕ} {A B J : System V}
  {S T I U : Finset V} {x : V} {t z : ℝ}

theorem around_union (dis : Disjoint S T) :
    around (around A S) T = around A (T ∪ S) := by
  ext e
  rw [mem_around,mem_around,mem_around,disjoint_union_left,disjoint_union_right,union_assoc]
  simp [dis.symm,and_assoc]

theorem link_degree (A : System V) (S : Finset V) (x : V) :
    degree (around A S) x ≤ codegree A (insert x S) := by
  rw [← single,← around_card]
  by_cases ok : x ∈ S
  · have empty : around (around A S) {x} = ∅ := by
      refine eq_empty_iff_forall_notMem.mpr fun e he => ?_
      exact disjoint_left.mp (mem_around.mp (mem_around.mp he).2).1
        (mem_union_right _ (mem_singleton_self _)) ok
    simp [empty]
  rw [around_union (disjoint_singleton_right.mpr ok),singleton_union,around_card]

theorem outside_degree (A : System V) (outside : x ∉ S) :
    codegree A (insert x S) = degree (around A S) x := by
  rw [← single,← around_card (around A S),around_union (disjoint_singleton_right.mpr outside),
    singleton_union,around_card]

theorem avoid_outside (dis : Disjoint S I) (sub : J ⊆ avoid (around A S) I) :
    J ⊆ around (avoid A I) S := by
  intro e he
  obtain ⟨l,sep⟩ := mem_avoid.mp (sub he)
  obtain ⟨d,a⟩ := mem_around.mp l
  exact mem_around.mpr ⟨d,mem_avoid.mpr ⟨a,disjoint_union_left.mpr ⟨sep,dis⟩⟩⟩

end
end Ulam.Odd.High
