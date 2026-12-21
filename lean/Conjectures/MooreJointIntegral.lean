import Conjectures.MooreJointBasic

/-! Entrywise integrality and symmetry of the error matrix. -/

namespace MooreGap.Joint
open Finset Matrix Spectrum EvenWalk
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {d m : ℕ} {c : G.Coloring (Fin 2)} {σ : ℝ}

theorem integral (hd : 1 ≤ d) (hs : |σ| = 1) (h : EvenWalk.Data G d m c σ) :
    ∀ i j, ∃ n : ℤ, E G d m c σ i j = (n:ℝ) := by
  intro i j
  let a : ℤ := if Even m ↔ c i = c j then 1 else 0
  have ha : J c m i j = (a:ℝ) := by simp [J,a,apply_ite Int.cast]
  rw [E,Matrix.smul_apply,Matrix.sub_apply,smul_eq_mul,ha,row_poly hd h.regular]
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hs with rfl | rfl
  · exact ⟨a - (EvenWalk.row G m i j).card,by simp⟩
  · exact ⟨-(a - (EvenWalk.row G m i j).card),by simp⟩

theorem hermitian (hd : 1 ≤ d) (h : EvenWalk.Data G d m c σ) :
    (E G d m c σ).IsHermitian := by
  apply Matrix.isHermitian_iff_isSymm.mpr
  ext i j
  simp only [Matrix.transpose_apply,E,Matrix.smul_apply,Matrix.sub_apply,
    row_poly hd h.regular,row_symm hd h.regular m j i,J,Matrix.of_apply,eq_comm]

end
end MooreGap.Joint
