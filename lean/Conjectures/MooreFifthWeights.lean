import Conjectures.MooreFifthShift

namespace MooreGap.Fifth
open Finset Matrix Spectrum EvenWalk
open scoped Classical
noncomputable section

open Kernel

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} {c : G.Coloring (Fin 2)} {σ : ℝ}

def weights (U : Joint.Data G d 4 c σ) (b : ℤ) (L : ℕ) (l : V) :=
  weight (2*Joint.gap V d 4) L (U.e l - (b:ℝ))

theorem w_eig (U : Joint.Data G d 4 c σ) (b : ℤ) (L : ℕ) (l : V) :
    H (shift G d c σ b) (2*Joint.gap V d 4) L *ᵥ column U.herm l =
    weights U b L l • column U.herm l := mul_H (shift_eig U b l) _ _

theorem w_limits (U : Joint.Data G d 4 c σ) {b : ℤ}
    (hb : 1 ≤ |(b:ℝ)|) (ub : |(b:ℝ)| ≤ Joint.gap V d 4)
    (L : ℕ) (l : V) : 0 ≤ weights U b L l ∧
    weights U b L l ≤ if l ∈ active U b then 1 else 0 := by
  have h : |U.e l - (b:ℝ)| ≤ 2*Joint.gap V d 4 :=
    (abs_sub _ _).trans ((add_le_add (U.bound l) ub).trans_eq (two_mul _).symm)
  obtain ⟨lo,hi⟩ := weight_bounds (by linarith) L h
  refine ⟨lo,?_⟩
  split
  · exact hi
  next out =>
    have eq : U.e l = (b:ℝ) := by simpa [active] using out
    rw [weights,eq,sub_self,weight_zero]

theorem w_lower (hd : 1 ≤ d) (hs : |σ| = 1) (h : Data G d 4 c σ)
    (U : Joint.Data G d 4 c σ) {b : ℤ} (hb : 1 ≤ |(b:ℝ)|)
    (ub : |(b:ℝ)| ≤ Joint.gap V d 4) {L : ℕ} (low : (2*(2*Joint.gap V d 4))^8 ≤ (L:ℝ)) :
    73/100 * (active U b).card ≤ ∑ l, weights U b L l := by
  have tr := trace_lower (shift_herm hd h b) (shift_integral hd hs h b)
    (shift_rows h ub) (by linarith) low
  rwa [shift_rank U,Joint.trace U.herm (w_eig U b L)] at tr

theorem w_upper (h : Data G d 4 c σ) (U : Joint.Data G d 4 c σ) {b : ℤ}
    (hb : 1 ≤ |(b:ℝ)|) (ub : |(b:ℝ)| ≤ Joint.gap V d 4) (L : ℕ) :
    ∑ l, (y U l + ((d:ℝ)-1)) * weights U b L l ≤ Fintype.card V * 2 * (1 + 2^L) := by
  have ev (l : V) : ((Y G d + ((d:ℝ)-1) • (1 : Matrix V V ℝ)) *
      H (shift G d c σ b) (2*Joint.gap V d 4) L) *ᵥ column U.herm l =
      ((y U l + ((d:ℝ)-1)) * weights U b L l) • column U.herm l := by
    rw [← mulVec_mulVec,w_eig U b L,mulVec_smul,add_mulVec,y_eig U,smul_mulVec,
      one_mulVec,← add_smul,smul_smul,mul_comm]
  rw [← Joint.trace U.herm ev]
  exact (le_abs_self _).trans (trace_error (shift_rows h ub) (by linarith) L _
    (shifted_entries h))

end
end MooreGap.Fifth
