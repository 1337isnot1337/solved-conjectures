import GPApexCycleDefs
import GPApexLeafDefs

/-!
# Attaining the score after opening the cycle

Orient the new path forward and all its chords backward. Every two-step
walk through the terminal set has a shortcut. To exclude the last path
vertex as an internal point, use an earlier contact with the destination.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} {U D : Arcs V} {W Y H : Finset V} {r : V → ℕ} {z c b x y w : V}

/-- A vertex whose every two-step passage has a shortcut cannot be
internal to a shortest walk. -/
private theorem bypass (short : ∀ u v, D u y → D y v → D u v)
    (xy : x ≠ y) (yw : y ≠ w) (bet : Between D x y w) : False := by
  obtain ⟨m,n,p,q,least⟩ := bet
  cases m with
  | zero => exact xy p
  | succ m =>
    cases n with
    | zero => exact yw q
    | succ n =>
      obtain ⟨u,pre,uy⟩ := Two.last_arc p
      obtain ⟨v,yv,post⟩ := q
      exact least (m+(n+1)) (by omega)
        (Two.append pre (show Walk D (n+1) u w from ⟨v,short u v uy yv,post⟩))

/-- Turning at any contact before the last vertex saves at least one step. -/
private theorem early_contact (ord : PathOrder U W r) (rank : Ranked D W r W.card)
    (hz : z ∈ W) (first : r z = 0) (hb : b ∈ W) (last : r b + 1 = W.card)
    (contact : ∃ u ∈ W, u ≠ b ∧ D u w) (bw : b ≠ w) (bet : Between D z b w) : False := by
  obtain ⟨m,n,left,right,least⟩ := bet
  have hn : n ≠ 0 := by rintro rfl; exact bw right
  have bound := (walk_bound rank hb left).2
  obtain ⟨u,hu,ub,uw⟩ := contact
  have earlier : r u < r b := by
    have := ord.lt u hu
    have ne : r u ≠ r b := fun eq => ub (ord.inj u hu b hb eq)
    omega
  have pre : Walk D (r u - r z) z u := by
    rcases lt_or_eq_of_le (show r z ≤ r u by omega) with lt | eq
    · exact walk_up rank hz hu lt
    rw [eq, Nat.sub_self]
    exact ord.inj z hz u hu eq
  exact least (r u - r z + 1) (by omega) (Two.append pre (show Walk D 1 u w from ⟨w,uw,rfl⟩))

variable [Fintype V] [DecidableEq V]

/-- Select the whole terminal set and both path endpoints. -/
private theorem terminal_endpoints (st : Bip.State U H D)
    (ord : PathOrder U (univ \ H) r) (rank : Ranked D (univ \ H) r (univ \ H).card)
    (hz : z ∈ univ \ H) (first : r z = 0) (hb : b ∈ univ \ H)
    (last : r b + 1 = (univ \ H).card) (zb : z ≠ b) (source : ∀ u, ¬ D u z)
    (short : ∀ y ∈ H, ∀ u v, D u y → D y v → D u v)
    (early : ∀ w ∈ H, ∃ u ∈ univ \ H, u ≠ b ∧ D u w) :
    score D = H.card + 2 ∧ General D (insert z (insert b H)) := by
  have zh := (mem_sdiff.mp hz).2
  have bh := (mem_sdiff.mp hb).2
  have size : (insert z (insert b H)).card = H.card + 2 := by
    rw [card_insert_of_notMem (by simp [zb,zh]), card_insert_of_notMem bh]
  suffices gen : General D (insert z (insert b H)) from
    ⟨le_antisymm st.bound (size.symm.trans_le (score_bound D _ gen)),gen⟩
  intro x hx y hy w hw xy yw xw bet
  rcases mem_insert.mp hy with rfl | hy
  · exact bypass (fun u _ e => (source u e).elim) xy yw bet
  rcases mem_insert.mp hy with rfl | hy
  · have eq : x = z := by
      apply (mem_insert.mp hx).resolve_right
      intro mem
      obtain ⟨_,_,p,_,_⟩ := bet
      exact bh (bridge_closed st ((mem_insert.mp mem).resolve_left xy) p)
    subst x
    have wh := (mem_insert.mp ((mem_insert.mp hw).resolve_left xw.symm)).resolve_left yw.symm
    exact early_contact ord rank hz first hb last (early w wh) yw bet
  exact bypass (short _ hy) xy yw bet

/-- The path starting at the leaf gives the exact score when the omitted
vertices consist of the clique Y and the isolated vertex a. -/
theorem apex_geo_selected (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (leaf : ∀ v, U z v → v = c) (cl : Clique U Y) (cfg : LeafRoute U z c Y) :
    ∃ D S, Orients U D ∧ (∀ v, ¬ D v z) ∧ General D S ∧ z ∈ S ∧
      S.card = Y.card + 3 ∧ score D = Y.card + 3 := by
  obtain ⟨a,b,r,ay,_,_,sep,ord,hz,first,hc,second,hb,last,cb,ca,_,same,u,hu,ub,all⟩ := cfg
  let H := insert a Y
  have isolated (v) (hv : v ∈ H) : ¬ U a v :=
    (mem_insert.mp hv).elim (fun eq => eq.symm ▸ loopless a) (sep v)
  have pair {v w : V} (hv : v ∈ H) (hw : w ∈ H) (vw : U v w) : v ∈ Y ∧ w ∈ Y := by
    refine ⟨(mem_insert.mp hv).resolve_left ?_, (mem_insert.mp hw).resolve_left ?_⟩
    · rintro rfl
      exact isolated w hw vw
    · rintro rfl
      exact isolated v hv ((sym v w).mp vw)
  obtain ⟨F,of',_,forward⟩ := key_order sym loopless (fun _ => 0)
  have tr : TransitiveOn F H := by
    intro x hx y hy w hw xy yw
    obtain ⟨ne,dir⟩ := forward _ _ _ xy yw
    exact dir (cl x (pair hx hy ((of' _ _).1 xy)).1 w (pair hy hw ((of' _ _).1 yw)).2 ne)
  obtain ⟨D,st,rank,inside,_⟩ := Bip.start_order sym ord of' tr
  have zb : z ≠ b := by
    have := ord.lt c hc
    intro eq
    have := congrArg r eq
    omega
  have source (v) (vz : D v z) : False := by
    obtain rfl := leaf v ((sym v z).mp ((st.o _ _).1 vz))
    exact (st.o _ _).2.1 vz (rank.next _ hz _ hc (by omega))
  have score_eq : score D = H.card + 2 ∧ General D (insert z (insert b H)) := by
    refine terminal_endpoints st ord rank hz first hb last zb source ?_ ?_
    · intro y hy v w vy yw
      have hw := st.closed hy yw
      by_cases hv : v ∈ H
      · exact (inside _ hv _ hw).mpr (tr v hv y hy w hw
          ((inside _ hv _ hy).mp vy) ((inside _ hy _ hw).mp yw))
      obtain ⟨yy,wy⟩ := pair hy hw ((st.o _ _).1 yw)
      exact st.into hv hw (same v (mem_sdiff.mpr ⟨mem_univ _,hv⟩) y yy ((st.o _ _).1 vy) w wy)
    · intro w hw
      rcases mem_insert.mp hw with rfl | wy
      · exact ⟨c,hc,cb,st.into (mem_sdiff.mp hc).2 hw ca⟩
      exact ⟨u,hu,ub,st.into (mem_sdiff.mp hu).2 hw (all w wy)⟩
  have bh : b ∉ H := (mem_sdiff.mp hb).2
  have zh : z ∉ H := (mem_sdiff.mp hz).2
  have hs : H.card = Y.card + 1 := card_insert_of_notMem ay
  refine ⟨D,_,st.o,source,score_eq.2,mem_insert_self ..,?_,by rw [score_eq.1,hs]⟩
  rw [card_insert_of_notMem (by simp [zb,zh]),card_insert_of_notMem bh,hs]

/-- The same exact score without prescribing the selected set. -/
theorem apex_geo (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (leaf : ∀ v, U z v → v = c) (cl : Clique U Y) (cfg : LeafRoute U z c Y) :
    ∃ D, Orients U D ∧ score D = Y.card + 3 := by
  obtain ⟨D,_,o,_,_,_,_,eq⟩ := apex_geo_selected sym loopless leaf cl cfg
  exact ⟨D,o,eq⟩

end GPInterval.Rank.Pair.Top
