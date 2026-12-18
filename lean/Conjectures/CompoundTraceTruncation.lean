import Conjectures.CompoundTraceUnit
import Conjectures.CompoundTraceSupport

namespace CompoundTrace
open Finset
noncomputable section

open scoped Classical

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {R C S T : Finset I} {M N : Finset (I × I)} {i j k l : I}
  {E F : I → I → ℝ} {r c u v : I → ℝ}

variable [Fintype I] [Fintype J] [Fintype K]
  {a b : J ↪ I}

variable {A B : Matrix I I ℝ} {z : ℂ} {d : I → ℝ} {t : ℕ} {L : ℝ}

variable {k m : Degree I} {s : ℝ}

theorem truncate_grand (hE : Positive E) (hs : 1 ≤ s)
    (h : ∀ j : Degree I, k ≤ j → (compound E j).trace ≤ 0) :
    grand (stretch E s) 1 ≤ s ^ (k.val-1) * grand E 1 := by
  rw [scale_grand]
  simp only [grand,pow_one,mul_sum]
  apply sum_le_sum
  intro j _
  by_cases hj : k ≤ j
  · rw [le_antisymm (h j hj) (trace_nn hE j),mul_zero,mul_zero]
  have hl : j.val < k.val := lt_of_not_ge (show ¬ k.val ≤ j.val from hj)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hs (Nat.le_sub_one_of_lt hl)) (trace_nn hE _)

/-- At time one the trace inequality already detects all possible degrees.
Allowing the positive scale to increase rules out growth of degree k if the
trace polynomial has degree less than k. -/
theorem find_trace (hE : Positive E) (hk : 0 < rho E k) :
    ∃ j : Degree I, k ≤ j ∧ 0 < (compound E j).trace := by
  by_cases hk0 : k.val = 0
  · exact ⟨0,show k.val ≤ 0 from hk0.le,(zeroth E).1.symm ▸ zero_lt_one⟩
  by_contra! h
  let D := 2 ^ Fintype.card I * grand E 1
  let s := D / rho E k + 1
  have hd : 0 ≤ D := mul_nonneg (by positivity) (zero_le_one.trans (grand_pos hE))
  have hs : 1 ≤ s := le_add_of_nonneg_left (div_nonneg hd hk.le)
  have h0 : 0 < s := zero_lt_one.trans_le hs
  have ht : s ^ k.val * rho E k ≤ s ^ (k.val-1) * D := by
    rw [← scale_rho E k h0]
    refine (limited (hE.stretch h0) k).trans ?_
    refine (mul_le_mul_of_nonneg_left (truncate_grand hE hs h) (by positivity)).trans_eq ?_
    exact mul_left_comm _ _ _
  have hl : s * rho E k ≤ D := by
    apply le_of_mul_le_mul_left _ (pow_pos h0 (k.val-1))
    rw [← mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ k.val)]
    exact ht
  unfold s at hl
  rw [add_mul,div_mul_cancel₀ _ hk.ne',one_mul] at hl
  exact (lt_add_of_pos_right _ hk).not_ge hl

theorem trace_root (h : 0 < (compound E m).trace) : 0 < rho E m := by
  have hp := h.trans_le (trace_bound (compound E m))
  exact pos_of_mul_pos_right hp (by positivity)

theorem prefix_bound (hE : Positive E) (h0 : L ≤ 1)
    (hm : L ≤ rho E m) (hk : k ≤ m) : L ≤ rho E k := by
  rw [← pad_val (rho E) k]
  refine between_lower (padded (log_roots hE) (rho_nn E)) (pad_nn (rho_nn E)) ?_ ?_
    (show k.val ≤ m.val from hk)
  · change L ≤ pad (rho E) (0 : Degree I).val
    rwa [pad_val,(zeroth E).2]
  rwa [pad_val]

theorem positive_iff (hE : Positive E) (k : Degree I) :
    0 < rho E k ↔ ∃ m : Degree I, k ≤ m ∧ 0 < (compound E m).trace := by
  refine ⟨find_trace hE,?_⟩
  rintro ⟨m,hk,hm⟩
  exact (lt_min zero_lt_one (trace_root hm)).trans_le
    (prefix_bound hE (min_le_left _ _) (min_le_right _ _) hk)

end
end CompoundTrace
