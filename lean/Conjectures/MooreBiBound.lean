import Conjectures.MooreBiEntry
import Conjectures.MooreSpectrumBound

namespace MooreGap.Bi
open Finset Matrix EvenWalk Spectrum
noncomputable section

variable {V : Type} [Fintype V] [Nonempty V] [DecidableEq V] {G : SimpleGraph V}
  [DecidableRel G.Adj] {d m : ℕ} {c : G.Coloring (Fin 2)} {σ : ℝ}

theorem bound (hs : |σ| = 1) (h : Data G d m c σ)
    {x : V → ℝ} {a : ℝ} (ex : G.adjMatrix ℝ *ᵥ x = a • x)
    (wx : (1 : V → ℝ) ⬝ᵥ x = 0) (sx : signs c ⬝ᵥ x = 0) (nx : x ≠ 0) :
    |Roots.P ((d:ℝ)-1) m a| ≤ |(Fintype.card V:ℝ) - 2*T d m|/2 := by
  let U : Matrix V V ℝ := Matrix.of fun _ _ => 1
  have ux : U *ᵥ x = 0 := funext fun _ => wx
  have ev : (E G d m c σ + U) *ᵥ x = (σ * -Roots.P ((d:ℝ)-1) m a) • x := by
    rw [add_mulVec,ux,add_zero,E,smul_mulVec,sub_mulVec,kill c m wx sx,mul_walk ex,zero_sub,
      mul_smul,neg_smul]
  have rows (i : V) : ∑ j, |(E G d m c σ + U) i j - 1| =
      |(Fintype.card V:ℝ) - 2*T d m|/2 := by
    rw [← h.error i]
    refine sum_congr rfl fun j _ => ?_
    rw [Matrix.add_apply,show U i j = 1 from rfl,add_sub_cancel_right,
      abs_of_nonneg (h.nonneg i j)]
  rw [one_dotProduct] at wx
  simpa only [abs_mul,hs,one_mul,abs_neg] using row_bound rows ev wx nx

end
end MooreGap.Bi
