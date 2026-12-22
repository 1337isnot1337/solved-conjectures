import Conjectures.MooreWalkUnique

/-! Diagonal entries supply moments in the P-polynomial basis. -/

namespace MooreGap.Walk
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d k : ℕ}

theorem diagonal (hd : 1 ≤ d) (reg : G.IsRegularOfDegree d)
    (unique : ∀ j < k, ∀ u, (ball G j u u).card ≤ 1) (j : ℕ) (hj : j < k) (u : V) :
    P ((d:ℝ)-1) (G.adjMatrix ℝ) j u u = if Even j then 1 else 0 := by
  induction j with
  | zero => simp [P_zero]
  | succ j ih =>
    have one : (ball G (j+1) u u).card = 1 :=
      (unique _ hj _).antisymm (card_pos.mpr ⟨.nil,mem_ball.mpr ⟨Nat.zero_le _,trivial⟩⟩)
    have eq : B G (j+1) u u = 1 := by simp [B,one]
    rw [polynomial hd reg j,Matrix.add_apply,ih (by omega)] at eq
    by_cases h : Even j <;> simpa [Nat.even_add_one,h] using eq

theorem sum_ball (reg : G.IsRegularOfDegree d) (k : ℕ) (u : V) :
    ∑ v, B G k u v = M d k := by
  change ∑ v, ((ball G k u v).card : ℝ) = _
  rw [← Nat.cast_sum]
  exact congrArg Nat.cast (volume_regular reg k u)

theorem error_girth (reg : G.IsRegularOfDegree d) (girth : ↑(2*k+1:ℕ) ≤ G.egirth) (u : V) :
    ∑ v, |B G k u v - 1| = |(Fintype.card V:ℝ) - M d k| := by
  have nonpos (v : V) : B G k u v ≤ 1 := Nat.cast_le_one.mpr (girth_le_one girth u v)
  have nonneg : 0 ≤ (Fintype.card V:ℝ) - M d k := sub_nonneg.mpr
    (Nat.cast_le.mpr ((volume_regular reg _ u).ge.trans (volume_girth girth u)))
  simp_rw [abs_sub_comm (B G k u _),abs_of_nonneg (sub_nonneg.mpr (nonpos _))]
  rw [sum_sub_distrib,sum_ball reg,abs_of_nonneg nonneg]
  simp

theorem error_diam (reg : G.IsRegularOfDegree d) (diam : G.ediam ≤ ↑k) (u : V) :
    ∑ v, |B G k u v - 1| = |(Fintype.card V:ℝ) - M d k| := by
  have nonneg (v : V) : 1 ≤ B G k u v := Nat.one_le_cast.mpr (diam_one_le diam u v)
  have nonpos : (Fintype.card V:ℝ) ≤ M d k :=
    Nat.cast_le.mpr ((volume_diam diam u).trans_eq (volume_regular reg _ u))
  simp_rw [abs_of_nonneg (sub_nonneg.mpr (nonneg _))]
  rw [sum_sub_distrib,sum_ball reg,abs_sub_comm (Fintype.card V:ℝ),
    abs_of_nonneg (sub_nonneg.mpr nonpos)]
  simp

end
end MooreGap.Walk
