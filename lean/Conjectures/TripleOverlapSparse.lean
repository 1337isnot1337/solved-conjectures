import Conjectures.TripleOverlapPower
import Conjectures.ABSSDefs

/-! A triple codegree bound implies the local sparsity criterion for the packing argument. -/

namespace PackingBoundedCodegree
open Finset
open scoped Classical
noncomputable section

open SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V] {F : SimpleGraph V} [DecidableRel F.Adj]
  {t : ℕ}

theorem sparseRows (h : TripleCodegreeLE F t) (big : (t+1)^2 ≤ F.maxDegree) :
    ABSS.SparseRows F.Adj := by
  intro d one bound x
  have eq (y : V) : @Finset.filter V (F.Adj y)
      (fun z => Classical.propDecidable (F.Adj y z)) univ = F.neighborFinset y := by
    ext z
    simp only [mem_filter,mem_univ,true_and,mem_neighborFinset]
  simp_rw [eq] at bound ⊢
  have : Nonempty V := ⟨x⟩
  obtain ⟨v,hv⟩ := F.exists_maximal_degree_vertex
  have room : ((t:ℝ)+1)^2 ≤ d := by
    apply le_trans _ (bound v)
    rw [card_neighborFinset_eq_degree,← hv]
    exact_mod_cast big
  apply overlap_mean (F.neighborFinset x)
    (fun y => ((F.neighborFinset x ∩ F.neighborFinset y).card:ℝ))
    (zero_lt_one.trans_le one) (bound x) room
  exact_mod_cast overlap_squares h x

end
end PackingBoundedCodegree
