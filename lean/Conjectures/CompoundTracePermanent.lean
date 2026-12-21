import Conjectures.CompoundTraceBijections
import Conjectures.CompoundTraceLayers

namespace CompoundTrace
open Finset
noncomputable section

open scoped Classical

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {R C S T : Finset I} {M N : Finset (I × I)} {i j k l : I}
  {E F : I → I → ℝ} {r c u v : I → ℝ}

variable [Fintype I] [Fintype J] [Fintype K]
  {a b : J ↪ I}


omit [Fintype I] in
theorem subpermanent (E : I → I → ℝ) (x : J ≃ ↥R) (y : J ≃ ↥C) :
    perfect E R C = (Matrix.of (fun i j => E (x i).val (y j).val)).permanent := by
  rw [perfect_sum,Matrix.permanent]
  symm
  refine Fintype.sum_equiv (y.equivCongr x) _ _ fun σ => ?_
  rw [← y.prod_comp (fun j : C => E (((y.equivCongr x) σ) j).val j.val)]
  simp [Equiv.equivCongr_apply_apply]

def cover (I : Type) [Fintype I] : I ≃ ↥(univ : Finset I) where
  toFun i := ⟨i,mem_univ _⟩
  invFun i := i.val
  left_inv _ := rfl
  right_inv _ := rfl

theorem full_permanent (E : I → I → ℝ) :
    perfect E univ univ = (Matrix.of E).permanent :=
  subpermanent E (cover I) (cover I)

theorem trace_permanent (E : I → I → ℝ) (a b : J ↪ I) :
    (transfer E a b).trace = (Matrix.of (wires E a b univ)).permanent :=
  (trace_eq E a b).trans (full_permanent _)

theorem reduction (hE : Positive E) {t : ℕ} (ht : 0 < t) :
    ∃ (J : Type) (_ : Fintype J) (_ : DecidableEq J) (A : J → J → ℝ) (u v : I ↪ J),
      Fintype.card J = t*Fintype.card I ∧ Sized E A ∧ Positive (wires A u v univ) ∧
      (allDegrees E ^ t).trace = (Matrix.of (wires A u v univ)).permanent := by
  obtain ⟨D,fD,dD,A,x,y,hD,hs,he⟩ := layers ht E
  exact ⟨D,fD,dD,A,x,y,hD,hs,wires_pos (hs.pos hE) _ _ _,
    (congrArg Matrix.trace he.symm).trans (trace_permanent A x y)⟩

end
end CompoundTrace
