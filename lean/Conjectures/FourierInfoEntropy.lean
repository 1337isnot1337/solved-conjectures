import Conjectures.FourierInfoStart

/-! The initial observation reveals the starting point, hence its
information is at most the logarithm of the number of vertices. -/

namespace FourierDim.Info
open Finset Real
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X]

theorem kl_start_uniform (x : X) :
    KL (start x) (fun _ : X => (Fintype.card X : ℝ)⁻¹) = log (Fintype.card X) := by
  rw [KL,sum_eq_single x]
  · simp [start]
  · intro y _ hy
    simp [start,Ne.symm hy]
  · simp

theorem mi_start [Nonempty X] {p : X → ℝ} (hp : Law p) :
    mi p start ≤ log (Fintype.card X) := by
  apply (mutual_le hp start_law uniform_law (fun _ _ => uniform_pos)).trans_eq
  simp only [kl_start_uniform,← sum_mul,hp.mass,one_mul]

end
end FourierDim.Info
