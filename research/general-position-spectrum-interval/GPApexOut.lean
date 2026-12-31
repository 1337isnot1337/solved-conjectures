import GPApexLeafDefs

/-! # The outward cut after extending the path by one vertex

Order the remaining clique by first-entry distance from the start of
the path. Adding the new last vertex x to the selection can only fail
on a shortest path from x through the start to z. A backward chord to
a positive rank up to the first neighbour of z would shorten that path.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U D : Arcs V} {t : ℕ}
    {z e x p : V} {X P H : Finset V} {r : V → ℕ}

/-- The extra selected vertex x sees every member of the terminal set
except z. No geodesic from p to that set visits x. -/
private theorem out_failure (st : Bip.State U H D) (hx : x ∉ H)
    (isolated : ∀ v ∈ H, ¬ U v z) (adj : ∀ v ∈ H, v ≠ z → U x v)
    (early : ∀ w ∈ H, ¬ Between D p x w)
    (gen : General D (insert p H)) (bad : ¬ General D (insert x (insert p H))) :
    Between D x p z := by
  by_contra none
  apply bad
  intro u hu v hv w hw uv vw uw bt
  obtain ⟨i,j,left,right,whole⟩ := Two.geo_between bt
  have := Two.geo_pos left uv
  have := Two.geo_pos right vw
  have wh : w ∈ H := by
    by_contra out
    have vout : v ∉ H := fun h => out (bridge_closed st h right.1)
    have uout : u ∉ H := fun h => vout (bridge_closed st h left.1)
    have pair {a : V} (ha : a ∈ insert x (insert p H)) (na : a ∉ H) :
        a ∈ ({x,p} : Finset V) := by simpa [na] using ha
    exact card_le_two.not_gt (two_lt_card_iff.mpr
      ⟨u,v,w,pair hu uout,pair hv vout,pair hw out,uv,uw,vw⟩)
  rcases mem_insert.mp hu with rfl | hu0
  · by_cases wz : w = z
    · subst w
      have vout : v ∉ H := by
        intro vh
        cases j with
        | zero => exact vw right.1
        | succ k =>
          obtain ⟨a,va,az⟩ := Two.last_arc right.1
          exact isolated a (bridge_closed st vh va) ((st.o _ _).1 az)
      have vp := (mem_insert.mp ((mem_insert.mp hv).resolve_left uv.symm)).resolve_right vout
      exact none (vp ▸ bt)
    exact whole.2 1 (by omega) ⟨w, st.into hx wh (adj w wh wz), rfl⟩
  rcases mem_insert.mp hv with rfl | hv0
  · have up := (mem_insert.mp hu0).resolve_right (fun h => hx (bridge_closed st h left.1))
    exact early w wh (up ▸ bt)
  exact gen u hu0 v hv0 w (mem_insert_of_mem wh) uv vw uw bt

private theorem out_cover (ctx : LeafCtx U t z X P r e x p) :
    univ \ insert z (X.erase x) = insert x P := by
  have xz : x ≠ z := fun h => ctx.out (h ▸ ctx.hx)
  rw [ctx.cover]
  ext v
  by_cases vx : v = x
  · simp [vx,xz]
  simp [vx]

private theorem out_isolated (ctx : LeafCtx U t z X P r e x p)
    (v : V) (hv : v ∈ insert z (X.erase x)) : ¬ U v z := by
  rcases mem_insert.mp hv with rfl | h
  · exact ctx.loopless _
  exact fun edge => ctx.anti v (mem_of_mem_erase h) ((ctx.sym _ _).mp edge)

/-- The path from j to c can be empty, including when the candidate
chord ends at the first neighbour of z. -/
private theorem out_along (ctx : LeafCtx U t z X P r e x p)
    (rank : Ranked D (insert x P) r (insert x P).card)
    {j c : V} (hj : j ∈ P) (hc : c ∈ P) (le : r j ≤ r c) :
    Walk D (r c - r j) j c := by
  rcases le.eq_or_lt with eq | lt
  · rw [eq, Nat.sub_self]
    exact ctx.ord.inj j hj c hc eq
  exact walk_up rank (mem_insert_of_mem hj) (mem_insert_of_mem hc) lt

/-- At the outward cut the missing score forces a shortest path
from x through the beginning of P to z. -/
theorem apex_out_obstruction (ctx : LeafCtx U t z X P r e x p)
    (all : ∀ y ∈ X.erase x, ∃ v ∈ P, U v y) :
    ∃ D, Bip.State U (insert z (X.erase x)) D ∧
      Ranked D (insert x P) r (insert x P).card ∧ Between D x p z := by
  let H := insert z (X.erase x)
  have comp : univ \ H = insert x P := out_cover ctx
  have away (a) (ha : a ∈ insert x P) : a ∉ H := (mem_sdiff.mp (comp.symm ▸ ha)).2
  have xp : x ≠ p := fun eq => (ctx.ord.lt x (eq.symm ▸ ctx.hp)).ne ctx.next
  have nx := away x (mem_insert_self ..)
  have np := away p (mem_insert_of_mem ctx.hp)
  have path : PathOrder U (univ \ H) r := by rw [comp]; exact ctx.ext
  have isolate : ∀ v ∈ H, ¬ U v z := out_isolated ctx
  obtain ⟨D,st,rank,gen⟩ := entry_start_order ctx.sym ctx.loopless path p np (by
    intro f _ _
    obtain ⟨F,o,dec,shortcut⟩ := key_order ctx.sym ctx.loopless f
    refine ⟨F,o,?_,fun a _ b _ => dec a b⟩
    intro a ha b hb c hc ab bc
    have az : a ≠ z := fun e => isolate b hb (e ▸ (ctx.sym a b).mp ((o _ _).1 ab))
    have cz : c ≠ z := fun e => isolate b hb (e ▸ (o _ _).1 bc)
    obtain ⟨ac,close⟩ := shortcut a b c ab bc
    exact close (ctx.cl a (mem_of_mem_erase ((mem_insert.mp ha).resolve_left az))
      c (mem_of_mem_erase ((mem_insert.mp hc).resolve_left cz)) ac))
  rw [comp] at rank
  refine ⟨D,st,rank,out_failure st nx isolate ?_ ?_ gen ?_⟩
  · intro v hv vz
    obtain ⟨vx,vX⟩ := mem_erase.mp ((mem_insert.mp hv).resolve_left vz)
    exact ctx.cl _ ctx.hx v vX vx.symm
  · intro w hw bt
    obtain ⟨i,j,left,right,whole⟩ := Two.geo_between bt
    have rise := (walk_bound rank (mem_insert_self ..) left.1).2
    obtain ⟨v,hv,vw⟩ : ∃ v ∈ P, U v w := by
      rcases mem_insert.mp hw with rfl | wy
      · obtain ⟨v,hv,zv⟩ := ctx.hit
        exact ⟨v,hv,(ctx.sym _ _).mp zv⟩
      exact all w wy
    have := ctx.first
    have := ctx.next
    have := ctx.ord.lt v hv
    have := Two.geo_pos right (show x ≠ w from fun eq => nx (eq.symm ▸ hw))
    have pv := out_along ctx rank ctx.hp hv (by omega)
    have last : Walk D 1 v w := ⟨w,st.into (away v (mem_insert_of_mem hv)) hw vw,rfl⟩
    exact whole.2 _ (by omega) (Two.append pv last)
  intro g
  have size : H.card + 2 = t := by
    rw [show H = insert z (X.erase x) from rfl,
      card_insert_of_notMem (fun h => ctx.out (mem_of_mem_erase h)), card_erase_add_one ctx.hx]
    exact ctx.size
  have low := score_bound D _ g
  rw [card_insert_of_notMem (by simp [xp,nx]), card_insert_of_notMem np] at low
  exact ctx.cut_gap st (mem_insert_self ..) (insert_subset_insert z (erase_subset _ _)) size
    ((le_antisymm st.bound low).trans size)

/-- No backward chord from x ends strictly after the start and at or
before the first neighbour c of z. The path edge ex is excluded. -/
theorem apex_out (ctx : LeafCtx U t z X P r e x p)
    (all : ∀ y ∈ X.erase x, ∃ v ∈ P, U v y)
    {c : V} (hc : c ∈ P) (zc : U z c) (first : ∀ v ∈ P, U z v → r c ≤ r v) :
    ∀ j ∈ P, 1 ≤ r j → r j ≤ r c → r j < r e → ¬ U x j := by
  obtain ⟨D,st,rank,bt⟩ := apex_out_obstruction ctx all
  obtain ⟨i,k,left,right,whole⟩ := Two.geo_between bt
  have xp : x ≠ p := fun eq => (ctx.ord.lt x (eq.symm ▸ ctx.hp)).ne ctx.next
  have := Two.geo_pos left xp
  have := ctx.first
  have := ctx.next
  have := ctx.last
  have comp := out_cover ctx
  have cp : c ∈ univ \ insert z (X.erase x) := by rw [comp]; exact mem_insert_of_mem hc
  have cz := st.into (mem_sdiff.mp cp).2 (mem_insert_self ..) ((ctx.sym _ _).mp zc)
  cases k with
  | zero =>
    have pz : p = z := right.1
    have hp := ctx.hp
    rw [ctx.cover,pz] at hp
    simp at hp
  | succ n =>
    obtain ⟨v,pv,vz⟩ := Two.last_arc right.1
    have edge := (st.o _ _).1 vz
    have vq : v ∈ insert x P := by
      rw [← comp]
      exact mem_sdiff.mpr ⟨mem_univ _,fun h => out_isolated ctx v h edge⟩
    have zv := (ctx.sym _ _).mp edge
    have vp := (mem_insert.mp vq).resolve_left (fun eq => ctx.anti _ ctx.hx (eq ▸ zv))
    have := first v vp zv
    have := (walk_bound rank vq pv).2
    intro j hj pos le lt xj
    have arc : D x j := by
      apply ((st.o _ _).2.2 xj).resolve_right
      intro jx
      have := (rank.step _ _ (mem_insert_self ..) jx).2
      omega
    have jc := out_along ctx rank hj hc le
    have shorter : Walk D (r c - r j + 1 + 1) x z :=
      ⟨j,arc,Two.append jc (show Walk D 1 c z from ⟨z,cz,rfl⟩)⟩
    exact whole.2 _ (by omega) shorter

end GPInterval.Rank.Pair.Top
