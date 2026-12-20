import Conjectures.PCFSurviveLog
import Conjectures.PCFSurviveCount

namespace PCF
open Finset Real CliqueFreePacking CliqueFreePacking.Sampling CliqueFreePacking.Drift
  CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {f g : V → Option C} {R i j : ℕ}
  {σ : V → Fin R} {ω : Tape V C} {x y : V} {c : C} {U : Finset V}
variable {Q q m r J : ℕ} {a α ε : ℝ} {I T : Finset V} {B : V → Finset V}

variable [NeZero R]

omit [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] [NeZero R] in
theorem Scheduled.slot_ratio {S : Finset V} {d : ℝ}
    (h : Scheduled f σ S T.card (ε^2)) (hi : i < R)
    (hd : (S.card:ℝ) ≤ d*T.card) (dp : 0 ≤ d) (hs : T.card ≤ Q) :
    ((slot f σ i S).card:ℝ) ≤ (d + ε^2)*Q/R := by
  refine (h.slot_bound i hi).trans (div_le_div_of_nonneg_right ?_ (by positivity))
  calc
    _ ≤ d*T.card + ε^2*T.card := add_le_add_left hd _
    _ = (d+ε^2)*T.card := (add_mul _ _ _).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hs) (by positivity)

theorem common_cost (z : Scale a α ε R q m r J) (h : Fine N A I B f σ Q a α ε T)
    (degree : ∀ x, (N x).card ≤ Q) (lists : ∀ x, (A x).card = Q)
    (hq : 0 < Q) (hs : T.card ≤ Q) (ω : Tape V C) (hi : i < r) :
    cost N A (stage N A f σ ω i) (slot f σ i T) ≤
      (1+6*α)*(1/R/remain R i) := by
  have hR := hi.trans_le z.rR
  have ht := z.pos.trans_le (z.remain_ge hi.le)
  have b : 0 < 1-3*α := by linarith [z.alpha_max]
  have size := h.test.slot_ratio hR (d:=1) (by simp) (by norm_num) hs
  refine (cost_bound hq b ht size ?_).trans ?_
  · intro x hx
    exact (h.inside x (mem_filter.mp hx).1).lower (lists x) (degree x) z.pos z.small
      ω i hR.le (z.remain_ge hi.le)
  refine mul_le_mul_of_nonneg_right ((div_le_iff₀ b).mpr ?_) (by positivity)
  nlinarith [z.eps_sq,mul_le_mul_of_nonneg_left z.alpha_max z.alpha_pos.le]

end
end PCF
