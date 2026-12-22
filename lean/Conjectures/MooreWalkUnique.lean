import Conjectures.MooreWalkEntry
import Conjectures.MooreWalkGap

/-! A direct replacement for the short-cycle exclusion in the diameter
case. A repeated endpoint at a smaller radius would cost at least d−2
units of defect after extending at the first vertex. -/

namespace MooreGap.Walk
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d k j : ℕ}

theorem diam_unique (hd : 1 ≤ d) (reg : G.IsRegularOfDegree d)
    (diam : G.ediam ≤ ↑k) (near : M d k < Fintype.card V + (d-2)) (hj : j < k) (u v : V) :
    (ball G j u v).card ≤ 1 := by
  apply card_le_one.mpr
  intro p hp q hq
  by_contra ne
  let S := ((G.neighborFinset u).erase p.snd).erase q.snd
  have size : d-2 ≤ S.card := by
    rw [← reg u,← card_neighborFinset_eq_degree,show 2 = 1+1 from rfl,← Nat.sub_sub]
    apply le_trans _ pred_card_le_card_erase
    exact Nat.sub_le_sub_right pred_card_le_card_erase _
  obtain ⟨lp,rp⟩ := mem_ball.mp hp
  obtain ⟨lq,rq⟩ := mem_ball.mp hq
  have twice (w : V) (hw : w ∈ S) : 1 < (ball G k v w).card := by
    obtain ⟨qdiff,hw⟩ := mem_erase.mp hw
    obtain ⟨pdiff,adj⟩ := mem_erase.mp hw
    have e := ((G.mem_neighborFinset _ _).mp adj).symm
    rw [ball_symm hd reg k v w]
    refine one_lt_card.mpr ⟨p.cons e,mem_ball.mpr ⟨?_,pdiff.symm,rp⟩,
      q.cons e,mem_ball.mpr ⟨?_,qdiff.symm,rq⟩,?_⟩
    · rw [SimpleGraph.Walk.length_cons]
      omega
    · rw [SimpleGraph.Walk.length_cons]
      omega
    · simpa using ne
  have low : Fintype.card V + S.card ≤ volume G k v := calc
    _ = ∑ w : V, (1 + if w ∈ S then 1 else 0 : ℕ) := by simp [sum_add_distrib]
    _ ≤ _ := by
      apply sum_le_sum
      intro w _
      split
      · exact twice w ‹_›
      · exact diam_one_le diam v w
  rw [volume_regular reg] at low
  omega

end
end MooreGap.Walk
