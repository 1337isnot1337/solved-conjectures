import Conjectures.FourierNoiseJoint

/-! Replacing the planted label, then averaging over the uniform tape. -/

namespace FourierDim.Info
open Finset
noncomputable section

variable {Y G : Type} [Fintype Y] [Nonempty Y] [DecidableEq Y]
    [AddCommGroup G] {q : ℕ}

def refAvg (e : Y → G) (q t : ℕ) (b : G) (f : G → ℝ) :=
  av (flat (Tape Y q t)) (fun w => f (b + tSum e t w))

omit [DecidableEq Y] in
theorem ref_bound (e : Y → G) (q t : ℕ) (b : G) {f : G → ℝ} (hf : ∀ g, |f g| ≤ 1) :
    |refAvg e q t b f| ≤ 1 := av_abs uniform_law (fun _ => hf _)

omit [Nonempty Y] [DecidableEq Y] in
theorem ref_step (e : Y → G) (q t : ℕ) (b : G) (f : G → ℝ) :
    refAvg e q (t+1) b f =
      av (flat (Fin q → Y)) (fun w => refAvg e q t b (fun g => f (g + ∑ i, e (w i)))) := by
  unfold refAvg
  have h := flat_prod (fun z : Tape Y q t × (Fin q → Y) =>
    f (b + tSum e t z.1 + ∑ i, e (z.2 i)))
  simp only [add_assoc] at h
  simp only [add_assoc]
  exact h

omit [Nonempty Y] in
theorem ref_swap (e : Y → G) (t : ℕ) (x y : Y) {a b : G}
    (h : a + e y = b + e x) (f : G → ℝ) :
    av (K q y) (fun w => refAvg e q t a (fun g => f (g + ∑ i, e (w i)))) =
    av (K q x) (fun w => refAvg e q t b (fun g => f (g + ∑ i, e (w i)))) := by
  simp only [av,refAvg,mul_sum,← mul_assoc]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  simp only [mul_comm _ (flat (Tape Y q t) u), mul_assoc, ← mul_sum]
  refine congrArg (flat (Tape Y q t) u * ·) ?_
  exact av_swap (q:=q) e x y
    (show a + tSum e t u + e y = b + tSum e t u + e x by
      rw [add_right_comm, h, add_right_comm]) f

end
end FourierDim.Info
