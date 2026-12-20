import Conjectures.PCFSurviveIter
import Conjectures.PCFSurviveLarge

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

theorem Fine.initial_flow (z : Scale a α ε R q m r J) (h : Fine N A I B f σ Q a α ε T)
    (degree : ∀ x, (N x).card ≤ Q) (lists : ∀ x, (A x).card = Q)
    (hq : 0 < Q) (hs : T.card ≤ Q) (ω : Tape V C) (hi : i < r) :
    factor R i (i+1) (1+10*α) ≤
      1 - cost N A (stage N A f σ ω i) (slot f σ i T) := by
  have p := z.alpha_pos
  have t := z.log_step_estimate hi (b:=1+10*α) (c:=1+6*α) (by positivity)
    (by positivity) (by
      have a' : 1+10*α ≤ 3/2 := by linarith [z.alpha_max]
      have l := mul_le_mul_of_nonneg_right a' p.le
      have hh := mul_le_mul_of_nonneg_left (add_le_add_right l 1) (by positivity : 0 ≤ 1+6*α)
      nlinarith [mul_le_mul_of_nonneg_left z.alpha_max p.le])
  exact t.trans (sub_le_sub_left (common_cost z h degree lists hq hs ω hi) _)

theorem Fine.flex_flow (z : Scale a α ε R q m r J) (h : Fine N A I B f σ Q a α ε T)
    (degree : ∀ x, (N x).card ≤ Q) (lists : ∀ x, (A x).card = Q)
    (hq : 0 < Q) (hs : T.card ≤ Q) (ω : Tape V C) (hi : i < r)
    (hm : m ≤ i) (blocks : Blocks N A Q a I B)
    (few : 100*((T ∩ I.biUnion B).card:ℝ) ≤ 99*(T.card:ℝ)) :
    factor R i (i+1) (998/1000) ≤
      1 - cost N A (stage N A f σ ω i) (slot f σ i T) := by
  have t := z.log_step_estimate hi (b:=998/1000) (c:=996/1000) (by norm_num)
    (by norm_num) (by linarith [z.alpha_max])
  exact t.trans (sub_le_sub_left (cheap_cost z h degree lists hq hs ω hi hm blocks few) _)

end
end PCF
