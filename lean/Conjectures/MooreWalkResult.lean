import Conjectures.MooreWalkTrace

/-! Finite graph reduction for the fixed-radius Moore bounds. Both graph
hypotheses give the same matrix estimates in the small-gap regime. -/

namespace MooreGap.Walk
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

structure Data (G : SimpleGraph V) [DecidableRel G.Adj] (d k : ℕ) : Prop where
  regular : G.IsRegularOfDegree d
  error : ∀ u, ∑ v, |(P ((d:ℝ)-1) (G.adjMatrix ℝ) k +
    P ((d:ℝ)-1) (G.adjMatrix ℝ) (k-1)) u v - 1| = |(Fintype.card V:ℝ) - M d k|
  diag : ∀ j < k, ∀ u, P ((d:ℝ)-1) (G.adjMatrix ℝ) j u u =
    if Even j then 1 else 0

variable [Nonempty V] {G : SimpleGraph V} [DecidableRel G.Adj] {d k : ℕ}

theorem of_girth (hd : 3 ≤ d) (hk : 2 ≤ k) (mind : ∀ v, d ≤ G.degree v)
    (girth : ↑(2*k+1:ℕ) ≤ G.egirth) (near : Fintype.card V < M d k + (d-2)) :
    M d k ≤ Fintype.card V ∧ Data G d k := by
  have reg := regular_girth hk mind girth near
  refine ⟨moore_girth mind girth,reg,?_,diagonal (by omega) reg ?_⟩
  · obtain _|m := k
    · omega
    intro u
    simpa only [polynomial (by omega) reg m,Nat.add_sub_cancel] using error_girth reg girth u
  intro j hj u
  exact girth_le_one (k:=j)
    ((Nat.cast_le.mpr (show 2*j+1 ≤ 2*k+1 by omega)).trans girth) u u

theorem of_diam (hd : 3 ≤ d) (hk : 2 ≤ k) (maxd : ∀ v, G.degree v ≤ d)
    (diam : G.ediam ≤ ↑k) (near : M d k < Fintype.card V + (d-2)) :
    Fintype.card V ≤ M d k ∧ Data G d k := by
  have reg := regular_diam hk maxd diam near
  refine ⟨moore_diam maxd diam,reg,?_,diagonal (by omega) reg ?_⟩
  · obtain _|m := k
    · omega
    intro u
    simpa only [polynomial (by omega) reg m,Nat.add_sub_cancel] using error_diam reg diam u
  exact fun _ hj u => diam_unique (by omega) reg diam near hj u u

end
end MooreGap.Walk
