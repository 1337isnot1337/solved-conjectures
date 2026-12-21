import Conjectures.MooreTestBasic
import Conjectures.MooreJointMatrix
import Conjectures.MooreKernelRank

namespace MooreGap.Test
open Matrix
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d m : ℕ} {c : G.Coloring (Fin 2)} {σ : ℝ}

theorem trace (U : Joint.Data G d m c σ) (L : ℕ) :
    Matrix.trace ((1 + T ((d:ℝ)-1) (G.adjMatrix ℝ) m) *
      Kernel.H (EvenWalk.E G d m c σ) (Joint.gap V d m) L) =
    ∑ l, Scalar.R ((d:ℝ)-1) m (U.herm.eigenvalues l) *
      Kernel.weight (Joint.gap V d m) L (U.e l) := by
  apply Joint.trace U.herm
  intro l
  rw [← Matrix.mulVec_mulVec,Kernel.mul_H (U.eig l),mulVec_smul,
    eval (Spectrum.eigen U.herm l),smul_smul,mul_comm]

theorem rows (h : EvenWalk.Data G d m c σ) (i : V) :
    ∑ j, |EvenWalk.E G d m c σ i j| ≤ Joint.gap V d m := by
  simp only [abs_of_nonneg (h.nonneg i _),h.error,Joint.gap,le_refl]

theorem error (hm : m = 3 ∨ m = 5) (hd : 2 ≤ d) (hs : |σ| = 1)
    (h : EvenWalk.Data G d m c σ) (ha : 1 ≤ Joint.gap V d m) {L : ℕ}
    (err : Joint.gap V d m * (2/((d:ℝ)-1)) * (1+2^L) ≤ 1/100) :
    |Matrix.trace (T ((d:ℝ)-1) (G.adjMatrix ℝ) m *
      Kernel.H (EvenWalk.E G d m c σ) (Joint.gap V d m) L)| ≤
      ((EvenWalk.E G d m c σ).rank:ℝ)/100 := by
  have hd' : 1 ≤ d := by omega
  have hp : 0 < (d:ℝ)-1 := by
    have hc : (2:ℝ) ≤ d := by exact_mod_cast hd
    linarith
  have lo := Kernel.rank_lower (a := Joint.gap V d m)
    (Joint.hermitian hd' h) (Joint.integral hd' hs h) h.nonneg h.error
    (by linarith only [ha])
  refine (Kernel.trace_error (rows h) ha L _ (entry hm hd h)).trans ?_
  let r := ((EvenWalk.E G d m c σ).rank:ℝ)
  calc
    _ ≤ r * Joint.gap V d m * (2/((d:ℝ)-1)) * (1 + 2^L) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right lo (by positivity))
        (by positivity)
    _ = r * (Joint.gap V d m * (2/((d:ℝ)-1)) * (1 + 2^L)) := by ring
    _ ≤ r * (1/100) := mul_le_mul_of_nonneg_left err (Nat.cast_nonneg _)
    _ = r/100 := by ring

end
end MooreGap.Test
