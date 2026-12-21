import Conjectures.MooreFifthPoly
import Conjectures.MooreFifthRoots

namespace MooreGap.Fifth
open Finset Matrix Spectrum EvenWalk
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} {c : G.Coloring (Fin 2)} {σ : ℝ}

def nonlinear (U : Joint.Data G d 4 c σ) :=
  (other U).filter fun l => ¬ ∃ t : ℤ, y U l = (t:ℝ)

def Small (U : Joint.Data G d 4 c σ) : Prop :=
  (Joint.gap V d 4 + 1)*|∑ l ∈ nonlinear U, y U l| ≤
    1/1000 * Fintype.card V * ((d:ℝ)-1)

theorem linear (h : Data G d 4 c σ) (U : Joint.Data G d 4 c σ)
    (hz : 8 ≤ (d:ℝ)-1) (sm : Small U) :
    ∃ l ∈ other U, ∃ t : ℤ, y U l = (t:ℝ) := by
  by_contra! none
  have eq : nonlinear U = other U := by
    apply filter_true_of_mem
    intro l hl
    exact fun ⟨t,ht⟩ => none l hl t ht
  unfold Small at sm
  rw [eq] at sm
  have a : 0 ≤ Joint.gap V d 4 := by unfold Joint.gap; positivity
  have le : (∑ l ∈ other U, y U l) ≤ ∑ l, y U l :=
    sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun l _ hl => principal_pos U l hl)
  rw [sum_y h] at le
  have pos : 0 < (Fintype.card V:ℝ) := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨U.i⟩)
  have neg := neg_le_abs (∑ l ∈ other U, y U l)
  have low := mul_nonneg a (abs_nonneg (∑ l ∈ other U, y U l))
  nlinarith

end
end MooreGap.Fifth
