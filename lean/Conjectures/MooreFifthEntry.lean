import Conjectures.MooreFifthBasic
import Conjectures.MooreJointMatrix

namespace MooreGap.Fifth
open Finset Matrix Spectrum EvenWalk
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} {c : G.Coloring (Fin 2)} {σ : ℝ}

theorem shifted_entries (h : Data G d 4 c σ) (u v : V) :
    |(Y G d + ((d:ℝ)-1) • (1 : Matrix V V ℝ)) u v| ≤ 2 := by
  rw [Y,sub_add_cancel,Matrix.smul_apply,smul_eq_mul]
  rcases h.binary 2 (by decide) u v with z|o <;> simp [*]

theorem integral (h : Data G d 4 c σ) (u v : V) : ∃ n : ℤ, Y G d u v = (n:ℝ) := by
  simp only [Y,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.one_apply]
  rcases h.binary 2 (by decide) u v with z|o
  · exact ⟨-((d:ℤ)-1)*(if u=v then 1 else 0),by simp [z]; split <;> simp⟩
  · exact ⟨2-((d:ℤ)-1)*(if u=v then 1 else 0),by simp [o]⟩

theorem sum_y (h : Data G d 4 c σ) (U : Joint.Data G d 4 c σ) :
    ∑ l, y U l = (Fintype.card V:ℝ)*(2-((d:ℝ)-1)) := by
  have diag (u : V) : Y G d u u = 2 - ((d:ℝ)-1) := by
    simp [Y,h.diag 2 (by decide) u,show Even 2 by decide]
  rw [← Joint.trace U.herm (y_eig U)]
  simp [Matrix.trace,diag,mul_sub]

theorem sum_e (h : Data G d 4 c σ) (U : Joint.Data G d 4 c σ) :
    ∑ l, U.e l = 0 := by
  have diag (u : V) : E G d 4 c σ u u = 0 := by
    simp [E,J,h.diag 4 (by decide) u,show Even 4 by decide]
  rw [← Joint.trace U.herm U.eig]
  simp [Matrix.trace,diag]

end
end MooreGap.Fifth
