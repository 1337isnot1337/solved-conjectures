import Conjectures.MooreJointResult
import Conjectures.MooreDetResult
import Conjectures.MooreKernelRank

/-! The active eigenvalues of the adjacency matrix have nonnegative
total log modulus, even when its determinant vanishes. -/

namespace MooreGap.Even
open Finset Matrix Spectrum EvenWalk Joint Real Roots
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
  {G : SimpleGraph V} [DecidableRel G.Adj] {d m : ℕ} {c : G.Coloring (Fin 2)} {σ : ℝ}

theorem supported (hd : 1 ≤ d) (hs : |σ| = 1) (h : EvenWalk.Data G d m c σ)
    (U : Joint.Data G d m c σ) (ha : 0 < Joint.gap V d m)
    (l : V) : U.e l ≠ 0 ↔ P ((d:ℝ)-1) m (U.herm.eigenvalues l) ≠ 0 := by
  have pos : (0:ℝ) < T d m := by
    have t := term_le d (show 0 ≤ m by omega)
    rw [pow_zero] at t
    exact_mod_cast t
  by_cases li : l = U.i
  · rw [li,U.pos,Joint.principal hd h,U.first]
    exact iff_of_true ha.ne' pos.ne'
  by_cases lj : l = U.j
  · rw [lj,U.neg,Joint.parity,Joint.principal hd h,U.second]
    split <;> simp [ha.ne',pos.ne']
  have ns : σ ≠ 0 := abs_pos.mp (by rw [hs]; norm_num)
  rw [U.outside l li lj]
  simp [ns]

theorem determinant (hm : m = 3 ∨ m = 5) (hd : 1 ≤ d) (hs : |σ| = 1)
    (h : EvenWalk.Data G d m c σ) (U : Joint.Data G d m c σ)
    (ha : 0 < Joint.gap V d m) :
    0 ≤ ∑ l ∈ univ.filter (fun l => U.e l ≠ 0), log |U.herm.eigenvalues l| := by
  have integ (i j) : ∃ z : ℤ, G.adjMatrix ℝ i j = (z:ℝ) := by
    refine ⟨G.adjMatrix ℤ i j,?_⟩
    simp
  obtain ⟨p,mon,sp,eq⟩ := Joint.charpoly U.herm (eigen U.herm) integ
  have b := Det.nonneg hm (d-1) mon sp eq
  rw [Nat.cast_sub hd,Nat.cast_one] at b
  simpa only [supported hd hs h U ha] using b

end
end MooreGap.Even
