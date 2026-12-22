import Conjectures.FourierInfoObservation
import Conjectures.FourierInfoEntropy
import Mathlib.Tactic.Linarith

/-! The one-step information loss of a stationary walk with a hidden label. -/

namespace FourierDim.Info.Walk
open Finset Filter
noncomputable section

variable {X E Y O : Type} [Fintype X] [Fintype E] [Fintype O] (T : Walk X E Y)

def loss (v : X → O → ℝ) := ∑ x, T.p x * mi (T.step x) v

theorem contraction (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {X E Y : Type} [Fintype X] [Fintype E]
    [Fintype Y] [Nonempty Y] [DecidableEq Y] (T : Walk X E Y) {q : ℕ},
    Fintype.card Y = n → 0 < q → (n:ℝ)^(0.495:ℝ) ≤ q →
    (∀ x j, push (T.edge x) (T.label x) j ≤ C * (n:ℝ)^(-0.506:ℝ)) →
    ∀ {O : Type} [Fintype O] {v : X → O → ℝ}, (∀ x, Law (v x)) →
    mi T.p (T.extend q v) ≤ mi T.p v - 0.0000625 * T.loss v + (n:ℝ)^(-0.00025:ℝ) := by
  filter_upwards [recorded_bound C] with n b X E Y fx fe fy ne dec T q card hq hsize cap O fo v hv
  let unif := fun _ : Fin q → Y => (Fintype.card (Fin q → Y) : ℝ)⁻¹
  have law : ∀ x o, Law (T.lists q v x o) :=
    fun x => recorded_law hq (T.edge_law x) (fun e => hv (T.dest x e)) (T.label x)
  have each (x : X) :
      (∑ o, comp T.step v x o * KL (T.lists q v x o) unif) ≤
      (n:ℝ)^(-0.00025:ℝ) + (1-0.0000625) * mi (T.step x) v := by
    unfold comp
    rw [← T.future_mix, ← T.future_mi]
    exact b card hq hsize (T.edge_law x) (fun e => hv (T.dest x e)) (T.label x) (cap x)
  have first := joint_mi_le T.law (fun x => (T.step_law x).mix_law hv)
    law (uniform_law (X := Fin q → Y)) (fun _ => uniform_pos (X := Fin q → Y))
  apply first.trans
  have avg := sum_le_sum (s:=univ) (fun x _ => mul_le_mul_of_nonneg_left (each x) (T.law.nn x))
  apply (add_le_add le_rfl avg).trans
  simp only [mul_add, sum_add_distrib, ← sum_mul, T.law.mass, one_mul]
  have idn := mi_stationary T.law T.step_law hv T.stationary
  unfold loss
  simp only [mul_left_comm (T.p _) (1-0.0000625:ℝ), ← mul_sum]
  unfold comp at idn
  linarith only [idn]

end
end FourierDim.Info.Walk
