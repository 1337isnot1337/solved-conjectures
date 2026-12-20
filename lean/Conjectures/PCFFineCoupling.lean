import Conjectures.PCFLossTail
import Conjectures.PCFCoupleTrial

/-! Supply the deterministic hypotheses for the comparison with random
injections when the selected blocks cover at least 99% of a test. -/

namespace PCF
open Finset Real
noncomputable section

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {I : Finset V} {B : V → Finset V}
  {T : Finset V} {Q R q m r J : ℕ} {a α ε : ℝ} {f : V → Option C} {σ : V → Fin R}

theorem Fine.coupling (h : Fine N A I B f σ Q a α ε T)
    (scale : Scale a α ε R q m r J) (degree : ∀ i, (N i).card ≤ Q)
    (lists : ∀ i, (A i).card = Q) (blocks : Blocks N A Q a I B) (hs : T.card ≤ Q)
    (covered : 99*(T.card:ℝ) ≤ 100*((T ∩ I.biUnion B).card:ℝ)) :
    Coupling N A Q a I B f σ q T (lossEvent N A I B f σ T Q r J ε) := by
  have : NeZero R := ⟨scale.rpos.ne'⟩
  have hε := scale.pos
  have hα := Fine.alpha_bound scale
  have he := scale.small
  have he' : ε^2 ≤ ε := by nlinarith
  have hA := Fine.alpha_a scale
  have hq := scale.qr.trans scale.rR
  refine ⟨blocks,lists,hs,covered,?_,?_,?_,?_,?_,?_,?_⟩
  · refine h.first.trans ?_
    rw [mul_comm (2*α),← mul_one_div]
    exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
  · refine (h.test.left_upper le_rfl q hq).trans ?_
    rw [← mul_one_div (T.card:ℝ),mul_comm (T.card:ℝ),scale.q_time]
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  · intro ω good
    refine (Fine.loss_holes good scale.qr).trans ?_
    rw [← mul_one_div,mul_comm (T.card:ℝ)]
    exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  · intro j hj meet
    exact (h.group j hj meet).2.1.trans (mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg _))
  · intro j hj meet i hi
    refine ((h.group j hj meet).1.slot_upper' (Fine.block_size blocks scale.asmall hj)
      (by linarith) i (hi.trans_le hq)).trans ?_
    rw [mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (Fine.mesh_a scale) (Nat.cast_nonneg _)
  · intro ω good j hj meet i hi
    exact (Fine.block_holes good hj meet (hi.trans scale.qr)).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  · intro ω _ j hj meet i hi x hx
    have hx' := (mem_filter.mp hx).1
    have heq : (i:ℝ)/R ≤ (q:ℝ)/R :=
      div_le_div_of_nonneg_right (Nat.cast_le.mpr hi.le) (by positivity)
    have ht : 1/10000 ≤ 1 - (i:ℝ)/R := by linarith only [heq,scale.q_time]
    have ini := (h.group j hj meet).2.2 x hx'
    refine le_trans ?_ (ini.lower (lists x) (degree x) hε he ω i (hi.le.trans hq)
      (by linarith))
    rw [← mul_one_div,mul_comm (Q:ℝ)]
    refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
    exact le_trans (by norm_num : (1:ℝ)/20000 ≤ 1/2*(1/10000))
      (mul_le_mul (by linarith) ht (by norm_num) (by linarith))

end
end PCF
