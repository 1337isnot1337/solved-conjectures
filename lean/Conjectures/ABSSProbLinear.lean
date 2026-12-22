import Conjectures.ABSSProbMarkov

namespace ABSS
open Finset Real
open scoped Classical
noncomputable section

variable {V S : Type} [Fintype V] [DecidableEq V] [Fintype S] {p : V → S → ℝ} {G : V → S → ℝ} {b v : ℝ}

theorem linear_tail (hp : ∀ z s, 0 ≤ p z s) (hs : ∀ z, ∑ s, p z s = 1)
    (pos : ∀ z s, 0 ≤ G z s) (cap : ∀ z s, G z s ≤ b)
    (charge : (∑ z, avg (p z) (G z)) ≤ v) (hb : 0 < b) :
    chance (law p) (fun ω => 2*v ≤ ∑ z, G z (ω z)) ≤ exp (-v/(4*b)) := by
  let f (ω : V → S) := (-1:ℝ) * ∑ z, G z (ω z)
  have h : Envelope G f := by
    intro z x y eq
    have same : ∑ i ∈ univ.erase z, G i (x i) = ∑ i ∈ univ.erase z, G i (y i) :=
      sum_congr rfl fun i hi => congrArg (G i) (eq i (mem_erase.mp hi).1)
    unfold f
    rw [← add_sum_erase _ _ (mem_univ z),← add_sum_erase _ (fun i => G i (y i)) (mem_univ z),same]
    linarith only [pos z (x z)]
  have a : avg (law p) f = -1 * ∑ z, avg (p z) (G z) := by
    unfold f
    rw [avg_mul,avg_sum (law p) univ (fun z ω => G z (ω z))]
    exact congrArg (-1 * ·) (sum_congr rfl fun z _ => law_at hs z _)
  have sm : 1/(2*b) * b ≤ 1 := by
    rw [div_mul_eq_mul_div]
    exact (div_le_iff₀ (by positivity)).mpr (by linarith)
  have m := h.lower hp hs cap charge hb.le (by positivity) sm v
  have e : (1/(2*b))^2 * b * v - 1/(2*b) * v = -v/(4*b) := by
    field_simp
    ring
  rw [e] at m
  refine le_trans (chance_mono (law_nonneg hp) ?_) m
  intro ω hw
  rw [a]
  unfold f
  linarith only [hw,charge]

end
end ABSS
