import Conjectures.UlamOddDefs

/-! Deletion and counting for partitions into isomorphic pieces of any fixed odd arity. -/

namespace Ulam.Odd
open Finset Filter
open scoped Classical
noncomputable section

variable {V : Type} {d m r : ℕ} {H : Fin 2 → System V} {F : System V}

theorem residual (p : Fin 2 → Equiv.Perm V) (g : ∀ i, copy (p i) F ⊆ H i) (h : Inputs d H m) :
    Inputs d (remainder H p F) (m - F.card) := by
  intro i
  refine ⟨fun e he => (h i).1 _ (mem_sdiff.mp he).1,?_⟩
  simp only [remainder,card_sdiff_of_subset (g i),copy_card,(h i).2]

theorem empty_split (h : Inputs d H 0) : Split H 0 := by
  refine ⟨Fin 0,inferInstance,fun t => t.elim0,fun t => t.elim0,Fintype.card_fin _,
    fun t => t.elim0,fun t => t.elim0,fun _ t => t.elim0,?_⟩
  intro i e he
  rw [card_eq_zero.mp (h i).2] at he
  exact absurd he (notMem_empty _)

theorem example_cost (s : Split H r) (h : Inputs d H m)
    {z : ℝ} (pos : 0 ≤ z) (limit : ∀ F, Piece H F → z * F.card ≤ m) (hm : 0 < m) :
    z ≤ r := by
  obtain ⟨I,_,P,p,card,_,sub,_,all⟩ := s
  let i : Fin 2 := 0
  have b : H i ⊆ univ.biUnion (fun t => copy (p t i) (P t)) := by
    intro e he
    obtain ⟨t,ht⟩ := all i e he
    exact mem_biUnion.mpr ⟨t,mem_univ _,ht⟩
  have total := (card_le_card b).trans card_biUnion_le
  simp only [copy_card,(h i).2] at total
  have ok (t) : z * (P t).card ≤ (m:ℝ) :=
    limit _ (fun j => ⟨p t j,copy_sub.mp (sub t j)⟩)
  have c := sum_le_sum (s:=univ) (fun t _ => ok t)
  rw [← mul_sum,sum_const,nsmul_eq_mul,card_univ,card] at c
  apply le_of_mul_le_mul_right _ (show 0 < (m:ℝ) by positivity)
  exact le_trans (mul_le_mul_of_nonneg_left (by exact_mod_cast total) pos) c

end
end Ulam.Odd
