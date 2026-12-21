import Conjectures.MooreJointBasic
import Conjectures.MooreGapCore

/-! At girth ten both parts may be kept together. The two principal
eigenvalues of the transformed adjacency matrix are equal and positive. -/

namespace MooreGap.Fifth
open Finset Matrix Spectrum EvenWalk
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} {c : G.Coloring (Fin 2)} {σ : ℝ}

def Y (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) :=
  (2 : ℝ) • Walk.P ((d:ℝ)-1) (G.adjMatrix ℝ) 2 - ((d:ℝ)-1) • (1 : Matrix V V ℝ)

def y (U : Joint.Data G d 4 c σ) (i : V) := 2*(U.herm.eigenvalues i)^2 - 3*((d:ℝ)-1)

def other (U : Joint.Data G d 4 c σ) := (univ.erase U.i).erase U.j

theorem mem_other (U : Joint.Data G d 4 c σ) (l : V) :
    l ∈ other U ↔ l ≠ U.i ∧ l ≠ U.j := by
  simp [other,and_comm]

theorem y_eig (U : Joint.Data G d 4 c σ) (l : V) :
    Y G d *ᵥ column U.herm l = y U l • column U.herm l := by
  have eq : Walk.P ((d:ℝ)-1) (G.adjMatrix ℝ) 2 =
      G.adjMatrix ℝ * G.adjMatrix ℝ - ((d:ℝ)-1) • (1 : Matrix V V ℝ) := rfl
  rw [Y,eq,sub_mulVec,smul_mulVec,smul_mulVec,sub_mulVec,smul_mulVec,
    one_mulVec,← mulVec_mulVec,eigen U.herm,mulVec_smul,eigen U.herm,
    smul_smul,← sub_smul,smul_smul,← sub_smul,y]
  congr 1
  ring

theorem principal (U : Joint.Data G d 4 c σ) (l : V) (h : l ∉ other U) :
    y U l = ((2*(d:ℤ)^2-3*((d:ℤ)-1):ℤ):ℝ) := by
  simp only [mem_other,not_and_or,not_not] at h
  rcases h with rfl|rfl <;> simp [y,U.pos,U.neg]

theorem principal_pos (U : Joint.Data G d 4 c σ) (l : V) (h : l ∉ other U) :
    0 ≤ y U l := by
  rw [principal U l h]
  push_cast
  nlinarith [sq_nonneg ((d:ℝ)-1),sq_nonneg (d:ℝ)]

theorem relation (hs : |σ| = 1) (U : Joint.Data G d 4 c σ) {l : V}
    (h : l ∈ other U) : (y U l)^2 = 5*((d:ℝ)-1)^2 - 4*σ*U.e l := by
  obtain ⟨hi,hj⟩ := (mem_other U l).mp h
  rw [U.outside l hi hj]
  have eq (z x : ℝ) : Roots.P z 4 x = x^4-3*z*x^2+z^2 := by
    rw [show 4=2+2 from rfl,Roots.P_step,Roots.P_step z 1,Roots.P_step z 0,
      Roots.P_zero,Roots.P_one]
    ring
  rw [eq,y]
  rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp hs with rfl|rfl <;> ring

end
end MooreGap.Fifth
