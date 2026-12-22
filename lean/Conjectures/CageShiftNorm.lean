import Conjectures.CageShiftStep

namespace MooreGap.Cage.Shift
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d r j : ℕ} {x y : V} {D : Matrix V V ℝ}

def sqError (G : SimpleGraph V) (r : ℕ) (D : Matrix V V ℝ) (j : ℕ) :=
  ∑ p ∈ shell G j, H G r D p ^ 2

def absError (G : SimpleGraph V) (r : ℕ) (D : Matrix V V ℝ) (j : ℕ) :=
  ∑ p ∈ shell G j, |H G r D p|

theorem sq_step (hg : Long G r) (reg : G.IsRegularOfDegree d) (hd : 2 ≤ d)
    (comm : G.adjMatrix ℝ * D = D * G.adjMatrix ℝ)
    (le : j+3 ≤ r) : sqError G r D j ≤ sqError G r D (j+2) :=
  (sum_le_sum fun _ hp => extension_sq hg reg hd comm le hp).trans
    (sum_extensions hg le (fun q => H G r D q ^ 2) (fun _ => sq_nonneg _))

theorem abs_step (hg : Long G r) (reg : G.IsRegularOfDegree d)
    (comm : G.adjMatrix ℝ * D = D * G.adjMatrix ℝ)
    (le : j+3 ≤ r) : (↑(d-1:ℕ) : ℝ) * absError G r D j ≤ absError G r D (j+2) := by
  rw [absError,mul_sum]
  exact (sum_le_sum fun _ hp => extension_abs hg reg comm le hp).trans
    (sum_extensions hg le (fun q => |H G r D q|) (fun _ => abs_nonneg _))

theorem sq_iterate (hg : Long G r) (reg : G.IsRegularOfDegree d) (hd : 2 ≤ d)
    (comm : G.adjMatrix ℝ * D = D * G.adjMatrix ℝ)
    (k : ℕ) (le : j+1+2*k ≤ r) : sqError G r D j ≤ sqError G r D (j+2*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show j+2*(k+1) = (j+2*k)+2 by omega]
    exact (ih (by omega)).trans (sq_step hg reg hd comm (by omega))

theorem abs_iterate (hg : Long G r) (reg : G.IsRegularOfDegree d)
    (comm : G.adjMatrix ℝ * D = D * G.adjMatrix ℝ) (k : ℕ) (le : j+1+2*k ≤ r) :
    (↑(d-1:ℕ) : ℝ)^k * absError G r D j ≤ absError G r D (j+2*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show j+2*(k+1) = (j+2*k)+2 by omega,pow_succ',mul_assoc]
    exact (mul_le_mul_of_nonneg_left (ih (by omega)) (Nat.cast_nonneg _)).trans
      (abs_step hg reg comm (by omega))
end
end MooreGap.Cage.Shift
