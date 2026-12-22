import Conjectures.FourierNoiseSize
import Conjectures.FourierVariationResult

namespace FourierDim.Info
open Finset Filter
noncomputable section

variable {X E Y G : Type} [Fintype X] [Fintype E] [Fintype Y] [Nonempty Y] [DecidableEq Y]
    [AddCommGroup G] [Fintype G]

def shifted (e : Y → G) (q t : ℕ) (b : G) :=
  push (flat (Tape Y q t)) (fun z => b + tSum e t z)

theorem Walk.approximate (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, ∀ {X E Y G : Type} [Fintype X] [Fintype E] [Fintype Y]
      [Nonempty Y] [DecidableEq Y] [AddCommGroup G] [Fintype G]
      (T : Walk X E Y) (a : X → G) (e : Y → G) (other : X → E → Y) {q : ℕ},
    Fintype.card Y = n → 0 < q → (n:ℝ)^(0.495:ℝ) ≤ q →
    (∀ x i, a (T.dest x i) + e (T.label x i) = a x + e (other x i)) →
    (∀ x j, push (T.edge x) (other x) j ≤ C * (n:ℝ)^(-0.506:ℝ)) →
    ∀ t < steps n, ∀ x,
      tv (push (T.observe q t x) (oSum a e t)) (shifted e q t (a x)) ≤ 1/12 := by
  filter_upwards [small_tape_error,substitute_error C] with n small b X E Y G fx fe fy ny dy ag fg
    T a e other q card hq hs rel cap t st x
  apply tv_test
  intro f hf
  unfold av shifted
  rw [push_avg, push_avg]
  have aux := T.sum_error a e other rel hq
    (fun u => b card hq hs (T.edge_law u) (other u) (cap u)) t x f hf
  refine ((le_abs_self _).trans aux).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (small t st) (by norm_num)

end
end FourierDim.Info
