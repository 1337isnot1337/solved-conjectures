import Conjectures.MooreWalkDefs

/-! The girth hypothesis separates the endpoints of reduced walks.
The diameter hypothesis guarantees at least one walk to every vertex. -/

namespace MooreGap.Walk
open Finset SimpleGraph
open scoped Classical
noncomputable section

variable {V : Type} {G : SimpleGraph V} {u v : V}

theorem reduced_path {p : G.Walk u v} (h : p.IsPath) : Reduced p := by
  induction p with
  | nil => trivial
  | @cons a b c ha p ih =>
    obtain ⟨hp,out⟩ := (SimpleGraph.Walk.cons_isPath_iff ha p).mp h
    exact ⟨fun eq => out (eq ▸ p.getVert_mem_support 1),ih hp⟩

theorem unique_paths {p q : G.Walk u v} (hp : p.IsPath) (hq : q.IsPath)
    (small : (↑(p.length+q.length : ℕ)) < G.egirth) : p = q := by
  by_contra ne
  obtain ⟨_,_,_,c,cyc,len⟩ := hp.exists_isCycle_length_le_add_of_ne hq ne
  exact small.not_ge (cyc.egirth_le_length.trans (Nat.cast_le.mpr len))

theorem reduced_is_path {p : G.Walk u v} (red : Reduced p)
    (small : (p.length : ℕ∞) < G.egirth) : p.IsPath := by
  induction p with
  | nil => exact .nil
  | @cons a b c h p ih =>
    rw [reduced_cons] at red
    rw [SimpleGraph.Walk.length_cons] at small
    have hp := ih red.2 ((Nat.cast_le.mpr (Nat.le_succ _)).trans_lt small)
    refine hp.cons ?_
    intro mem
    obtain ⟨q,r,hq,_,eq⟩ := hp.mem_support_iff_exists_append.mp mem
    have sz : q.length + h.symm.toWalk.length ≤ p.length + 1 := by
      rw [eq,SimpleGraph.Walk.length_append,h.symm.length_toWalk]
      omega
    have same := unique_paths hq h.symm.isPath_toWalk ((Nat.cast_le.mpr sz).trans_lt small)
    apply red.1
    rw [eq,same]
    simp [SimpleGraph.Adj.toWalk]

variable [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {k : ℕ}

theorem girth_le_one (girth : ↑(2*k+1:ℕ) ≤ G.egirth) (u v : V) :
    (ball G k u v).card ≤ 1 := by
  apply card_le_one.mpr
  intro p hp q hq
  obtain ⟨sp,rp⟩ := mem_ball.mp hp
  obtain ⟨sq,rq⟩ := mem_ball.mp hq
  exact unique_paths
    (reduced_is_path rp ((Nat.cast_lt.mpr (by omega)).trans_le girth))
    (reduced_is_path rq ((Nat.cast_lt.mpr (by omega)).trans_le girth))
    ((Nat.cast_lt.mpr (by omega)).trans_le girth)

theorem diam_one_le (diam : G.ediam ≤ ↑k) (u v : V) :
    1 ≤ (ball G k u v).card := by
  have le : G.edist u v ≤ k := edist_le_ediam.trans diam
  have reach := reachable_of_edist_ne_top (le.trans_lt (ENat.natCast_lt_top _)).ne
  obtain ⟨p,path,len⟩ := reach.exists_path_of_dist
  exact card_pos.mpr ⟨p,mem_ball.mpr ⟨len.le.trans
    (Nat.cast_le.mp (reach.coe_dist_eq_edist.trans_le le)),reduced_path path⟩⟩

end
end MooreGap.Walk
