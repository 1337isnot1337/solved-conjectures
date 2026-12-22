import Conjectures.FourierListEntropy
import Conjectures.FourierInfoProjection

/-! Finite stationary steps with edge labels. Parallel edges may carry
different labels even when they have the same destination. -/

namespace FourierDim.Info
open Finset
noncomputable section

structure Walk (X E Y : Type) [Fintype X] [Fintype E] where
  p : X → ℝ
  law : Law p
  edge : X → E → ℝ
  edge_law : ∀ x, Law (edge x)
  dest : X → E → X
  label : X → E → Y
  stationary : mix p (fun x => push (edge x) (dest x)) = p

namespace Walk
variable {X E Y O : Type} [Fintype X] [Fintype E] [Fintype O] (T : Walk X E Y)

def step (x : X) := push (T.edge x) (T.dest x)

theorem step_law (x : X) : Law (T.step x) :=
  (T.edge_law x).push_law _

def future (v : X → O → ℝ) (x : X) (e : E) := v (T.dest x e)

omit [Fintype O] in
theorem future_mix (v : X → O → ℝ) (x : X) :
    mix (T.edge x) (T.future v x) = mix (T.step x) v := by
  ext o
  exact (push_avg (T.edge x) (T.dest x) (fun y => v y o)).symm

theorem future_mi (v : X → O → ℝ) (x : X) :
    mi (T.edge x) (T.future v x) = mi (T.step x) v := by
  unfold mi
  rw [T.future_mix]
  exact (push_avg (T.edge x) (T.dest x) (fun y => KL (v y) (mix (T.step x) v))).symm

variable [Fintype Y] [DecidableEq Y]

def lists (q : ℕ) (v : X → O → ℝ) (x : X) :=
  recorded q (T.edge x) (T.future v x) (T.label x)

def extend (q : ℕ) (v : X → O → ℝ) (x : X) :=
  joint (comp T.step v x) (T.lists q v x)

theorem extend_law {q : ℕ} (hq : 0 < q) {v : X → O → ℝ} (hv : ∀ x, Law (v x))
    (x : X) : Law (T.extend q v x) :=
  joint_law ((T.step_law x).mix_law hv)
    (recorded_law hq (T.edge_law x) (fun e => hv (T.dest x e)) _)

theorem extend_eq (q : ℕ) {v : X → O → ℝ} (hv : ∀ x, Law (v x)) (x : X) (o : O)
    (w : Fin q → Y) :
    T.extend q v x (o,w) =
      ∑ e, T.edge x e * v (T.dest x e) o * K q (T.label x e) w := by
  unfold extend joint comp
  rw [← T.future_mix]
  exact recorded_mul q (T.edge_law x) (fun e => hv (T.dest x e)) (T.label x) o w

end Walk
end
end FourierDim.Info
