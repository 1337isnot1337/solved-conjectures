import Conjectures.EightCycleBoundaryZero
import Conjectures.EightCycleBoundaryCells

namespace EightCycle.Boundary
open Finset Quad
open scoped Classical
noncomputable section

variable {A B : Type} [Fintype A] [Fintype B] {R S : A → B → Prop}
  {a x y z : A} {b c d : B} {h k n t C D : ℕ}

open PCF Real

def live (C t : ℕ) (U : Finset (A × B)) (w : A × B → Fin ((t^64)^2)) :=
  ¬ ∀ p ∈ U, ¬ Random.draw C t w p.1 p.2

omit [Fintype A] [Fintype B] in
theorem live_reads (C t : ℕ) (U : Finset (A × B)) : Reads U (live C t U) := by
  intro u v e
  refine not_congr (forall_congr' fun p => forall_congr' fun hp => ?_)
  simp only [Random.draw,Prod.mk.eta,e p hp]

theorem live_prob [NeZero t] (ht : 2 ≤ t) (hc : C ≤ t) {U : Finset (A × B)}
    (size : U.card ≤ (D*t^64)^2) : prob (live C t U) ≤ exp (-room C D) := by
  unfold live
  rw [prob_complement,miss_all (Random.room (by omega) hc)]
  exact le_trans (by linarith [miss_lower ht hc size] :
    _ ≤ -room C D + 1) (add_one_le_exp _)

theorem cells_prob [NeZero t] (ht : 2 ≤ t) (hc : C ≤ t)
    (d : Degrees R t D) (e : Degrees (flip R) t D) (X : Fin t → A) (Y : Fin t → B) :
    prob (fun w => ∀ p ∈ univ, live C t (cell R X Y p) w) ≤
      exp (-room C D * (t:ℝ)^2) := by
  rw [prob_all_indep univ (cell R X Y) (fun p => live C t (cell R X Y p))
    (fun _ _ => live_reads _ _ _) (cell_disjoint R X Y)]
  refine le_trans (prod_le_prod₀ (fun _ _ => prob_nonneg _) (fun p _ => live_prob ht hc (cell_size d e X Y p))) ?_
  rw [prod_const,← exp_nat_mul,card_univ,Fintype.card_prod,Fintype.card_fin,
    Nat.cast_mul,← sq,mul_comm]

end
end EightCycle.Boundary
