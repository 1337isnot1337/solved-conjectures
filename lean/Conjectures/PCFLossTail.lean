import Conjectures.PCFLossBound

/-! Since the blocks are disjoint, at most Q of them meet a test.
Each of their exceptions has a tail at scale Q. -/

namespace PCF
open Finset Real
noncomputable section

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {I : Finset V} {B : V → Finset V}
  {T : Finset V} {Q R q m r J : ℕ} {a α ε : ℝ} {f : V → Option C} {σ : V → Fin R}

theorem Fine.loss_tail (h : Fine N A I B f σ Q a α ε T)
    (scale : Scale a α ε R q m r J) (simple : Simple N) (degree : ∀ i, (N i).card ≤ Q)
    (lists : ∀ i, (A i).card = Q) (blocks : Blocks N A Q a I B) (hq : 0 < Q)
    (hs : T.card ≤ Q) :
    prob (lossEvent N A I B f σ T Q r J ε) ≤
      2*Q*R*exp (-((ε/(100*R))^2/16)*T.card) := by
  let U := Fine.selected I B T
  let c := (ε/(100*R))^2/16
  let b := (R:ℝ)*exp (-c*T.card)
  have hc : 0 ≤ c := by unfold c; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have ht : prob (lossPrefix N A f σ T T.card r J ε) ≤ b :=
    Fine.prefix_tail scale simple degree lists hq (by omega) hs h.test h.inside
  have each (j : V) (hj : j ∈ U) : prob (lossPrefix N A f σ (B j) Q r J ε) ≤ b := by
    obtain ⟨hj',meet⟩ := mem_filter.mp hj
    obtain ⟨sched,_,ini⟩ := h.group j hj' meet
    refine (Fine.prefix_tail scale simple degree lists hq
      (Fine.block_size blocks scale.asmall hj') le_rfl sched ini).trans ?_
    refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (Nat.cast_nonneg _)
    exact mul_le_mul_of_nonpos_left (Nat.cast_le.mpr hs) (neg_nonpos.mpr hc)
  unfold lossEvent
  refine (prob_or _ _).trans ((add_le_add ht ((prob_exists U
    (fun j => lossPrefix N A f σ (B j) Q r J ε)).trans (sum_le_sum each))).trans ?_)
  rw [sum_const,nsmul_eq_mul,← one_add_mul]
  have h₁ : (1:ℝ) ≤ Q := by exact_mod_cast hq
  have h₂ : (U.card:ℝ) ≤ Q := Nat.cast_le.mpr ((Fine.selected_card blocks T).trans hs)
  refine (mul_le_mul_of_nonneg_right (show 1+(U.card:ℝ) ≤ 2*Q by linarith) hb).trans ?_
  exact le_of_eq (mul_assoc _ _ _).symm

end
end PCF
