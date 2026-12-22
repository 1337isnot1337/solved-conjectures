import Conjectures.CageGraphBound

namespace MooreGap.Cage.Graph
open Finset SimpleGraph EvenWalk
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d m : ℕ}

theorem diag_girth (hd : 1 ≤ d) (reg : G.IsRegularOfDegree d)
    (girth : ↑(2*(m+1):ℕ) ≤ G.egirth) (j : ℕ) (hj : j ≤ m) (u : V) :
    Walk.P ((d:ℝ)-1) (G.adjMatrix ℝ) j u u = if Even j then 1 else 0 := by
  have uniq := Walk.girth_le_one (G:=G) (k:=j)
    ((Nat.cast_le.mpr (show 2*j+1 ≤ 2*(m+1) by omega)).trans girth) u u
  have eq : Walk.ball G j u u = {.nil} := by
    have nil : SimpleGraph.Walk.nil ∈ Walk.ball G j u u := Walk.mem_ball.mpr ⟨Nat.zero_le _,trivial⟩
    ext p
    rw [mem_singleton]
    exact ⟨fun hp => card_le_one_iff.mp uniq hp nil, fun ep => ep.symm ▸ nil⟩
  rw [row_poly hd reg, row, eq, filter_singleton]
  by_cases h : Even j <;> simp [h]

theorem diag_diam (hd : 3 ≤ d) (hm : 8 ≤ m) (reg : G.IsRegularOfDegree d)
    (c : G.Coloring (Fin 2)) (diam : G.ediam ≤ ↑(m+1:ℕ))
    (near : 2*(T d m:ℝ) < Fintype.card V + slack d m)
    (j : ℕ) (hj : j ≤ m) (u : V) :
    Walk.P ((d:ℝ)-1) (G.adjMatrix ℝ) j u u = if Even j then 1 else 0 := by
  rw [row_poly (by omega) reg]
  split
  next ev =>
    have eq : row G j u u = {.nil} := by
      ext p
      rw [mem_singleton]
      refine ⟨fun hp => ?_,?_⟩
      · obtain ⟨le,rp,par⟩ := mem_row.mp hp
        cases p with
        | nil => rfl
        | @cons _ v _ e p =>
          exfalso
          obtain ⟨r,h⟩ := par.mpr ev
          have diff : (p.cons e).snd ≠ (SimpleGraph.Walk.nil : G.Walk u u).snd := by
            rw [SimpleGraph.Walk.snd_cons]
            exact e.ne.symm
          obtain ⟨w,a,b,la,lb,ra,rb,ne⟩ := midpoint rp (q:=.nil) (k:=r) (r:=r)
            trivial diff h (Nat.zero_add _)
          have one := unique_half hd hm reg c diam near (j:=r) (by omega) w u
          apply ne
          apply card_le_one.mp one
          · exact mem_row.mpr ⟨la.le,ra,by rw [la]⟩
          · exact mem_row.mpr ⟨lb.le,rb,by rw [lb]⟩
      · rintro rfl
        exact mem_row.mpr ⟨Nat.zero_le _,trivial,by simp [ev]⟩
    simp [eq]
  next odd =>
    have eq : (row G j u u).card = 0 :=
      Nat.eq_zero_of_not_pos fun pos => odd ((row_color c pos).mpr rfl)
    simp [eq]

end
end MooreGap.Cage.Graph
