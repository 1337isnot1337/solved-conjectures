import Conjectures.MooreFifthRank
import Conjectures.MooreKernelScale

namespace MooreGap.Fifth
open Finset Matrix Spectrum EvenWalk
open scoped Classical
noncomputable section

open Kernel

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} {c : G.Coloring (Fin 2)} {σ : ℝ}

def shift (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ)
    (c : G.Coloring (Fin 2)) (σ : ℝ) (b : ℤ) :=
  E G d 4 c σ - (b:ℝ) • (1 : Matrix V V ℝ)

theorem shift_eig (U : Joint.Data G d 4 c σ) (b : ℤ) (l : V) :
    shift G d c σ b *ᵥ column U.herm l = (U.e l - (b:ℝ)) • column U.herm l := by
  rw [shift,sub_mulVec,smul_mulVec,one_mulVec,U.eig,sub_smul]

theorem shift_rank (U : Joint.Data G d 4 c σ) (b : ℤ) :
    (shift G d c σ b).rank = (active U b).card := by
  rw [Joint.rank U.herm (shift_eig U b)]
  simp only [active,ne_eq,sub_eq_zero]

theorem shift_integral (hd : 1 ≤ d) (hs : |σ| = 1) (h : Data G d 4 c σ)
    (b : ℤ) (u v : V) : ∃ n : ℤ, shift G d c σ b u v = (n:ℝ) := by
  obtain ⟨n,hn⟩ := Joint.integral hd hs h u v
  refine ⟨n-b*(if u=v then 1 else 0),?_⟩
  simp [shift,hn,Matrix.one_apply]

theorem shift_herm (hd : 1 ≤ d) (h : Data G d 4 c σ) (b : ℤ) :
    (shift G d c σ b).IsHermitian := by
  exact (Joint.hermitian hd h).sub (Matrix.isHermitian_one.smul (show IsSelfAdjoint (b:ℝ) by simp [IsSelfAdjoint]))

theorem shift_rows (h : Data G d 4 c σ) {b : ℤ} (ub : |(b:ℝ)| ≤ Joint.gap V d 4) (u : V) :
    ∑ v, |shift G d c σ b u v| ≤ 2*Joint.gap V d 4 := calc
  _ ≤ ∑ v, (|E G d 4 c σ u v| + |(b:ℝ)| * |(1 : Matrix V V ℝ) u v|) := by
    apply sum_le_sum
    intro v _
    rw [shift,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,← abs_mul]
    exact abs_sub _ _
  _ = Joint.gap V d 4 + |(b:ℝ)| := by
    simp_rw [abs_of_nonneg (h.nonneg u _)]
    rw [sum_add_distrib,← mul_sum,row_identity,mul_one,h.error]
    rfl
  _ ≤ _ := by linarith

end
end MooreGap.Fifth
