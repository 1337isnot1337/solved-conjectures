import Conjectures.MooreTestTrace

namespace MooreGap.Test
open Matrix
noncomputable section

theorem lower {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d m : ℕ} {c : G.Coloring (Fin 2)} {σ : ℝ}
    (hm : m = 3 ∨ m = 5) (hd : 2 ≤ d) (hs : |σ| = 1)
    (h : EvenWalk.Data G d m c σ) (U : Joint.Data G d m c σ)
    (ha : 1 ≤ Joint.gap V d m) {L : ℕ} (hl : (2*Joint.gap V d m)^8 ≤ (L:ℝ))
    (err : Joint.gap V d m * (2/((d:ℝ)-1)) * (1+2^L) ≤ 1/100) :
    72/100*((EvenWalk.E G d m c σ).rank:ℝ) ≤
      ∑ l, Scalar.R ((d:ℝ)-1) m (U.herm.eigenvalues l) *
        Kernel.weight (Joint.gap V d m) L (U.e l) := by
  have hd' : 1 ≤ d := by omega
  have base := Kernel.trace_lower (Joint.hermitian hd' h) (Joint.integral hd' hs h)
    (rows h) ha hl
  have penalty := (abs_le.mp (error hm hd hs h ha err)).1
  rw [← trace U L,Matrix.add_mul,Matrix.one_mul,Matrix.trace_add]
  linarith only [base,penalty]

end
end MooreGap.Test
