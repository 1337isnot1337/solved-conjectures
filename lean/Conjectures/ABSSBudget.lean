import Conjectures.ABSSTrial

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

namespace Trial
open Real
variable {I : Type} {S : State G} {D : Trial V I} {A : Round S} {τ : ℝ}

theorem Sparse.loss (h : D.Sparse A τ) (ht : 0 ≤ τ) (z : V) (s : Option V) :
    (∑ i ∈ D.T, if hit A.P (D.E i) z s then D.c i else 0) ≤ τ * D.scale * A.K^2 := by
  rw [← sum_filter]
  refine (sum_le_sum (g:=fun _ => A.K^2) fun i e => (h.bounded i (mem_filter.mp e).1).2).trans ?_
  rw [sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  by_cases h' : ∃ j, picked A.P (z,j) s
  · obtain ⟨j,hj⟩ := h'
    apply le_trans _ (h.single (z,j) (A.M.supp z j hj.2))
    apply Nat.cast_le.mpr
    apply card_le_card
    intro i e
    obtain ⟨hi,k,hk,f⟩ := mem_filter.mp e
    have eq : j = k := Option.some.inj (hj.1.symm.trans hk.1)
    exact mem_filter.mpr ⟨hi,eq ▸ f⟩
  · have eq : D.T.filter (fun i => hit A.P (D.E i) z s) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i e
      obtain ⟨_,j,p,_⟩ := mem_filter.mp e
      exact h' ⟨j,p⟩
    rw [eq,card_empty,Nat.cast_zero]
    exact mul_nonneg ht h.pos.le

theorem Sparse.charge (h : D.Sparse A τ) :
    (∑ i ∈ D.T, D.c i * ∑ z, chance (prop A.P A.θ z) (hit A.P (D.E i) z)) ≤
      D.scale * A.K^2 := by
  simp only [hits_total]
  have cap (i : I) (hi : i ∈ D.T) : A.θ*risk A.P (D.E i) ≤ 1/2 := by
    linarith only [mul_le_mul_of_nonneg_left (h.mass i hi) A.ht.le,A.tiny]
  apply (sum_le_sum fun i hi => mul_le_mul (h.bounded i hi).2 (cap i hi)
    (mul_nonneg A.ht.le (A.M.risk_nonneg _)) (sq_nonneg _)).trans
  rw [sum_const,nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_right h.size (sq_nonneg A.K)]

end Trial

end
end ABSS
