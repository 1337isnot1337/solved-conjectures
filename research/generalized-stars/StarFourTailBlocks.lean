import StarFourTailDefs

/-! # Nontrivial components of the graph of F-pairs -/

namespace Stars.FourTail
open Finset

variable {V : Type*} [DecidableEq V] {F G : Finset V → Prop}
  {S T P Q : Finset V} {x y z : V}

theorem System.linear (h : System F G) (fs : F S) (cs : S.card = 3)
    (ft : F T) (ct : T.card = 3) (ne : S ≠ T) : (S ∩ T).card ≤ 1 := by
  have lt : (S ∩ T).card < 3 := by
    by_contra hn
    exact ne ((eq_of_subset_of_card_le inter_subset_left (by omega : S.card ≤ (S ∩ T).card)).symm.trans
      (eq_of_subset_of_card_le inter_subset_right (by omega : T.card ≤ (S ∩ T).card)))
  by_contra fail
  have := card_union_add_card_inter S T
  exact h.avoid (h.fc fs ft) (by omega) (h.inc fs) cs subset_union_left

/-- A pair that meets an F-triple cannot leave that triple. -/
theorem System.triple_closed (h : System F G) (ft : F T) (ct : T.card = 3)
    (xt : x ∈ T) (edge : F {x,y}) : y ∈ T := by
  by_contra yt
  have eq : {x,y} ∪ T = insert y T := by
    rw [insert_union, singleton_union, insert_comm, insert_eq_of_mem xt]
  have bigger := h.fc edge ft
  rw [eq] at bigger
  exact h.avoid bigger (by rw [card_insert_of_notMem yt, ct]) (h.inc ft) ct (subset_insert _ _)

/-- Start with a pair. If there is an edge to an extra point, adjoining
that point already gives a closed set. -/
theorem System.block (h : System F G) (ne : x ≠ y) (edge : F {x,y}) :
    ∃ P, Block F P ∧ x ∈ P ∧ y ∈ P := by
  let P : Finset V := {x,y}
  have xp : x ∈ P := mem_insert_self ..
  have yp : y ∈ P := by simp [P]
  have cp : P.card = 2 := card_pair ne
  have each : ∀ u ∈ P, ∃ v ∈ P, u ≠ v ∧ F {u,v} := by
    intro u hu
    simp only [P, mem_insert, mem_singleton] at hu
    rcases hu with rfl | rfl
    · exact ⟨y, yp, ne, edge⟩
    · exact ⟨x, xp, ne.symm, by rw [pair_comm]; exact edge⟩
  by_cases more : ∃ u ∈ P, ∃ v, F {u,v} ∧ v ∉ P
  · obtain ⟨u, up, v, uv, vp⟩ := more
    have eq : {u,v} ∪ P = insert v P := by
      rw [insert_union, singleton_union, insert_comm, insert_eq_of_mem up]
    have full : F (insert v P) := eq ▸ h.fc uv (show F P from edge)
    have size : (insert v P).card = 3 := by rw [card_insert_of_notMem vp, cp]
    refine ⟨insert v P, ⟨by omega, size.le, full, ?_, h.triple_closed full size⟩,
      mem_insert_of_mem xp, mem_insert_of_mem yp⟩
    intro w hw
    rcases mem_insert.mp hw with rfl | wp
    · exact ⟨u, mem_insert_of_mem up, fun e => vp (e.symm ▸ up), by rw [pair_comm]; exact uv⟩
    obtain ⟨t, tp, wt, et⟩ := each w wp
    exact ⟨t, mem_insert_of_mem tp, wt, et⟩
  refine ⟨P, ⟨cp.ge, by omega, edge, each, ?_⟩, xp, yp⟩
  intro u v up uv
  by_contra vp
  exact more ⟨u, up, v, uv, vp⟩

/-- In a block on at most three points, a set closed under pairs
contains either the entire block or none of it. -/
private theorem Block.le_of_meets (bp : Block F P)
    (closed : ∀ {u v}, u ∈ T → F {u,v} → v ∈ T) (xp : x ∈ P) (xt : x ∈ T) :
    P ⊆ T := by
  intro y yp
  by_contra yt
  obtain ⟨u, up, xu, eu⟩ := bp.edge x xp
  obtain ⟨v, vp, yv, ev⟩ := bp.edge y yp
  have ut := closed xt eu
  have vt : v ∉ T := fun t => yt (closed t (by rw [pair_comm]; exact ev))
  have apart : Disjoint ({x,u} : Finset V) {y,v} := by
    refine disjoint_left.mpr ?_
    intro w hw ht
    have wt : w ∈ T := (show ({x,u} : Finset V) ⊆ T by simp [insert_subset_iff, xt, ut]) hw
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl
    · exact yt wt
    · exact vt wt
  have large : ({x,u} ∪ {y,v} : Finset V).card ≤ P.card :=
    card_le_card (union_subset (by simp [insert_subset_iff, xp, up]) (by simp [insert_subset_iff, yp, vp]))
  rw [card_union_of_disjoint apart, card_pair xu, card_pair yv] at large
  exact (show ¬ (2 + 2 : ℕ) ≤ 3 by decide) (large.trans bp.hi)

theorem Block.inside (bp : Block F P) (h : System F G) (ft : F T) (ct : T.card = 3)
    (xp : x ∈ P) (xt : x ∈ T) : P ⊆ T :=
  bp.le_of_meets (h.triple_closed ft ct) xp xt

theorem Block.apart (bp : Block F P) (bq : Block F Q) (ne : P ≠ Q) : Disjoint P Q := by
  refine disjoint_left.mpr ?_
  intro x xp xq
  exact ne (Subset.antisymm (bp.le_of_meets bq.closed xp xq)
    (bq.le_of_meets bp.closed xq xp))

/-- A G-triple cannot consist of an F-pair and a point on a disjoint F-pair. -/
private theorem Block.forbidden (bp : Block F P) (bq : Block F Q) (h : System F G)
    (pq : Disjoint P Q) (xp : x ∈ P) (yq : y ∈ Q)
    (force : ∀ u, F {x,u} → G (insert y {x,u})) : False := by
  obtain ⟨u, up, xu, eu⟩ := bp.edge x xp
  obtain ⟨v, vq, yv, ev⟩ := bq.edge y yq
  have sub : ({x,u} : Finset V) ⊆ P := by simp [insert_subset_iff, xp, up]
  have apt : Disjoint ({x,u} : Finset V) {y,v} :=
    pq.mono sub (by simp [insert_subset_iff, yq, vq])
  have ny : y ∉ ({x,u} : Finset V) := fun hy => disjoint_left.mp pq (sub hy) yq
  refine h.avoid (h.fc eu ev) ?_ (force u eu) ?_ ?_
  · rw [card_union_of_disjoint apt, card_pair xu, card_pair yv]
  · rw [card_insert_of_notMem ny, card_pair xu]
  · exact insert_subset_iff.mpr ⟨mem_union_right _ (mem_insert_self ..), subset_union_left⟩

theorem Block.no_single (bp : Block F P) (bq : Block F Q) (h : System F G)
    (pq : Disjoint P Q) (xp : x ∈ P) : ¬ G {x} := by
  obtain ⟨y,yq⟩ := card_pos.mp ((by decide : 0 < 2).trans_le bq.lo)
  intro gx
  apply bq.forbidden bp h pq.symm yq xp
  intro u eu
  rw [← singleton_union]
  exact h.gc gx (h.inc eu)

theorem Block.no_pair (bp : Block F P) (bq : Block F Q) (h : System F G)
    (pq : Disjoint P Q) (xp : x ∈ P) (yq : y ∈ Q) : ¬ G {x,y} := by
  intro gxy
  apply bp.forbidden bq h pq xp yq
  intro u eu
  have g := h.gc gxy (h.inc eu)
  rwa [pair_comm x y, insert_union, singleton_union, insert_eq_of_mem (mem_insert_self ..)] at g

theorem Block.no_triple (bp : Block F P) (h : System F G) (xp : x ∈ P)
    (yp : y ∉ P) (zp : z ∉ P) : ¬ F {x,y,z} := by
  intro f
  obtain ⟨u, up, xu, eu⟩ := bp.edge x xp
  have ut : u ∈ ({x,y,z} : Finset V) := by
    by_cases eq : y = z
    · rw [eq, insert_eq_of_mem (mem_singleton_self z)] at f
      exact (zp (bp.closed xp f)).elim
    have nt : x ∉ ({y,z} : Finset V) := by
      simp only [mem_insert, mem_singleton]
      exact fun ht => ht.elim (fun e => yp (e ▸ xp)) (fun e => zp (e ▸ xp))
    exact h.triple_closed f (by rw [card_insert_of_notMem nt, card_pair eq]) (mem_insert_self ..) eu
  simp only [mem_insert, mem_singleton] at ut
  rcases ut with rfl | rfl | rfl
  · exact xu rfl
  · exact yp up
  · exact zp up

end Stars.FourTail
