import Conjectures.Erdos1033DegreeBounds

/-!
# Edge and triangle estimates for the rounded butterfly

The APX and AWW triangles have ideal degree sum y. For WWW the inequality
is strict. At least one fourth of all vertices earn the positive correction.
-/
namespace Erdos1033
open scoped Classical
open Finset SimpleGraph
noncomputable section

variable {n a p x w k d : ℕ}

lemma target_triangle {u v z : Blocks a p x w}
    (huv : linked k d u v) (hvz : linked k d v z) (hzu : linked k d z u) :
    target u + target v + target z ≤ yConst := by
  have ht : 3*tOpt < yConst := butterfly_feasibility.2.2.2.2.2.2.2.2.2
  rcases u with i | i | i | i <;> rcases v with j | j | j | j <;>
    simp only [linked] at huv
  all_goals
    rcases z with r | r | r | r <;> simp only [linked] at hvz hzu
  all_goals
    simp only [target, DOpt]
    linarith only [ht]

theorem Rounded.triangle (H : Rounded n a p x w k d) (u v z : Blocks a p x w)
    (huv : linked k d u v) (hvz : linked k d v z) (hzu : linked k d z u) :
    let G := butterfly a p x w k d
    (G.degree u : ℝ) + G.degree v + G.degree z ≤ yConst * n + 300 := by
  have eq := mul_le_mul_of_nonneg_right (target_triangle huv hvz hzu) (Nat.cast_nonneg n : (0:ℝ) ≤ n)
  dsimp only
  linarith only [eq, (H.bounds u).2, (H.bounds v).2, (H.bounds z).2]

lemma Rounded.total_target (H : Rounded n a p x w k d) :
    (n : ℝ)/2 - 3 ≤ ∑ u : Blocks a p x w, target u := by
  have mean : aOpt * DOpt + pOpt * (tOpt+sOpt) + xOpt * (tOpt-sOpt) + wOpt*tOpt = 1/2 := by
    unfold wOpt
    linarith only [mean_degree_eq_half]
  have hd : 0 ≤ DOpt ∧ DOpt ≤ 1 := by constructor <;> linarith [DOpt_bounds.1, DOpt_bounds.2]
  have ht : 0 ≤ tOpt := by unfold tOpt; linarith [aOpt_bounds.1, cOpt_bounds.1]
  have hp : 0 ≤ tOpt+sOpt ∧ tOpt+sOpt ≤ 1 := by
    rw [← P_target]
    constructor <;> linarith [aOpt_bounds.1, aOpt_bounds.2, xOpt_bounds.1, xOpt_bounds.2]
  have hx : 0 ≤ tOpt-sOpt ∧ tOpt-sOpt ≤ 1 := by
    have hs : sOpt = xOpt - cOpt := by unfold xOpt; ring
    unfold tOpt
    constructor <;> linarith [aOpt_bounds.1, aOpt_bounds.2, cOpt_bounds.1, cOpt_bounds.2,
      xOpt_bounds.1, xOpt_bounds.2]
  simp [Fintype.sum_sum_type, target]
  linarith only [mul_le_mul_of_nonneg_right H.aLo.le hd.1, hd.2,
    mul_le_mul_of_nonneg_right H.pLo.le hp.1, hp.2,
    mul_le_mul_of_nonneg_right H.xLo.le hx.1, hx.2,
    mul_le_mul_of_nonneg_right H.wLo ht, congrArg (· * (n : ℝ)) mean]

lemma Rounded.total_allowance (H : Rounded n a p x w k d) (hn : 0 < n) :
    3*(n : ℝ) < ∑ u : Blocks a p x w, allowance u := by
  have hw : 1/4 < wOpt := butterfly_feasibility.2.2.2.2.2.2.2.2.1
  have count : (a : ℝ) + p + x + w = n := by exact_mod_cast H.count
  have pos : (0 : ℝ) < n := by exact_mod_cast hn
  simp [Fintype.sum_sum_type, allowance]
  linarith only [count, pos, H.wLo, mul_lt_mul_of_pos_right hw pos]

theorem Rounded.total (H : Rounded n a p x w k d) (hn : 0 < n) :
    (n : ℝ)^2 / 2 < ∑ u : Blocks a p x w, ((butterfly a p x w k d).degree u : ℝ) := by
  have lo : (∑ u : Blocks a p x w, (target u * n + allowance u)) ≤
      ∑ u : Blocks a p x w, ((butterfly a p x w k d).degree u : ℝ) :=
    sum_le_sum fun u _ ↦ (H.bounds u).1
  rw [sum_add_distrib, ← sum_mul] at lo
  linarith only [lo, H.total_allowance hn, mul_le_mul_of_nonneg_right H.total_target (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

end
end Erdos1033
