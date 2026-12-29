import GPApexCycleDefs
import GPApexLeafDefs

/-!
# Opening the cycle at the neighbour of the leaf

The initial clique condition applies to *every* order on the graph
without z. Rotating the cycle to start at a contact and placing the
clique first shows that this contact sees the entire clique.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} {U : Arcs V} {C Y : Finset V} {r : V → ℕ} {z c a y : V}

/-- Rotate as in `rotate_cycle`, here on a subset, retaining the closing edge. -/
private theorem cycle_from (ord : PathOrder U C r)
    (close : ∀ x ∈ C, ∀ y ∈ C, r x + 1 = C.card → r y = 0 → U x y)
    (hc : c ∈ C) :
    ∃ s, PathOrder U C s ∧ s c = 0 ∧ ∀ x ∈ C, s x + 1 = C.card → U x c := by
  let s (x : V) := if r x < r c then C.card - r c + r x else r x - r c
  have := ord.lt c hc
  refine ⟨s, ⟨?_, ?_, ?_, ?_⟩, by simp [s], ?_⟩
  · intro x hx
    have := ord.lt x hx
    unfold s
    split <;> omega
  · intro i hi
    by_cases h : i < C.card - r c
    · obtain ⟨x,hx,eq⟩ := ord.onto (r c + i) (by omega)
      exact ⟨x,hx,by unfold s; split <;> omega⟩
    obtain ⟨x,hx,eq⟩ := ord.onto (i - (C.card - r c)) (by omega)
    exact ⟨x,hx,by unfold s; split <;> omega⟩
  · intro x hx y hy eq
    have := ord.lt x hx
    have := ord.lt y hy
    apply ord.inj x hx y hy
    unfold s at eq
    split_ifs at eq <;> omega
  · intro x hx y hy next
    have := ord.lt x hx
    have := ord.lt y hy
    by_cases adj : r x + 1 = r y
    · exact ord.next x hx y hy adj
    unfold s at next
    apply close x hx y hy <;> split_ifs at next <;> omega
  intro x hx last
  have := ord.lt x hx
  unfold s at last
  split at last
  · exact ord.next x hx c hc (by omega)
  exact close x hx c hc (by omega) (by omega)

/-- A spanning order of a clique can start at a prescribed vertex. -/
private theorem clique_from (cl : Clique U Y) (hy : y ∈ Y) :
    ∃ s, PathOrder U Y s ∧ s y = 0 := by
  classical
  let zero : Fin Y.card := ⟨0,card_pos.mpr ⟨y,hy⟩⟩
  let e := Y.equivFin.trans (Equiv.swap (Y.equivFin ⟨y,hy⟩) zero)
  let s (x : V) := if h : x ∈ Y then (e ⟨x,h⟩).val else 0
  refine ⟨s, ⟨?_, ?_, ?_, ?_⟩, by simp [s,hy,e,zero]⟩
  · intro x hx
    simp only [s,dite_eq_left hx]
    exact Fin.isLt _
  · intro i hi
    obtain ⟨⟨x,hx⟩,eq⟩ := e.surjective ⟨i,hi⟩
    exact ⟨x,hx,by simpa only [s,dite_eq_left hx] using congrArg Fin.val eq⟩
  · intro x hx w hw eq
    simp only [s,dite_eq_left hx,dite_eq_left hw] at eq
    exact congrArg Subtype.val (e.injective (Fin.ext eq))
  intro x hx w hw next
  exact cl x hx w hw (by rintro rfl; omega)

variable [DecidableEq V]

private theorem prepend_leaf (ord : PathOrder U C r) (hc : c ∈ C) (first : r c = 0)
    (zc : U z c) (hz : z ∉ C) :
    ∃ s, PathOrder U (insert z C) s ∧ s z = 0 ∧ ∀ w ∈ C, s w = 1 + r w := by
  have cl : Clique U {z} := by
    intro x hx y hy ne
    exact (ne ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)).elim
  obtain ⟨s,one,sz⟩ := clique_from cl (mem_singleton_self z)
  obtain ⟨f,path,left,right⟩ := concatenate one ord (by simp [hz]) (by
    intro x hx _ y hy zero
    rw [mem_singleton.mp hx,ord.inj y hy c hc (zero.trans first.symm)]
    exact zc)
  rw [singleton_union] at path
  exact ⟨f,path,(left z (mem_singleton_self _)).trans sz,by simpa using right⟩

private theorem omit_last (ord : PathOrder U C r) (ha : a ∈ C) (last : r a + 1 = C.card) :
    PathOrder U (C.erase a) r := by
  have eq : C.erase a = before C r (r a) := by
    ext x
    rw [mem_erase,before,mem_filter]
    constructor
    · rintro ⟨ne,hx⟩
      have diff : r x ≠ r a := fun e => ne (ord.inj x hx a ha e)
      have := ord.lt x hx
      exact ⟨hx,by omega⟩
    rintro ⟨hx,lt⟩
    exact ⟨fun e => lt.ne (congrArg r e),hx⟩
  rw [eq]
  exact (path_parts ord (ord.lt a ha).le).2.2

variable [Fintype V]

/-- If Y were empty, or the last cycle vertex could enter Y, the path
through the cycle starting at c could be extended to span the graph. -/
private theorem blocked_last (ord : PathOrder U C r) (hc : c ∈ C) (first : r c = 0)
    (ha : a ∈ C) (last : r a + 1 = C.card) (zc : U z c)
    (cover : C ∪ Y = univ \ {z}) (dis : Disjoint C Y) (cl : Clique U Y)
    (no : ¬ HasPath U univ) : Y.Nonempty ∧ ∀ y ∈ Y, ¬ U a y := by
  have bad (s) (order : PathOrder U Y s) (link : ∀ y ∈ Y, s y = 0 → U a y) : False := by
    obtain ⟨f,p,left,_⟩ := concatenate ord order dis (by
      intro x hx endx
      rw [ord.inj x hx a ha (by omega)]
      exact link)
    have hc' := mem_union_left Y hc
    obtain ⟨g,path,_,_⟩ := prepend_leaf p hc' ((left c hc).trans first) zc (by simp [cover])
    rw [cover,sdiff_singleton_eq_erase,insert_erase (mem_univ z)] at path
    exact no ⟨g,path⟩
  rcases Y.eq_empty_or_nonempty with rfl | ne
  · exact (bad (fun _ => 0) (by constructor <;> simp) (by simp)).elim
  refine ⟨ne, ?_⟩
  intro y hy hit
  obtain ⟨s,path,sy⟩ := clique_from cl hy
  apply bad s path
  intro v hv zero
  rw [path.inj v hv y hy (zero.trans sy.symm)]
  exact hit

/-- Traverse the clique ending at y, then open the cycle at w.
The first |Y|+1 vertices include w and all of Y. -/
private theorem cycle_contact (sym : ∀ u v, U u v ↔ U v u)
    (ord : PathOrder U C r)
    (close : ∀ x ∈ C, ∀ y ∈ C, r x + 1 = C.card → r y = 0 → U x y)
    (cover : C ∪ Y = univ \ {z}) (dis : Disjoint C Y) (cl : Clique U Y)
    (ends : ∀ s, PathOrder U (univ \ {z}) s →
      let A := before (univ \ {z}) s (Y.card+1)
      Clique U A ∧ ∀ x ∈ A, ¬ U z x)
    {w : V} (hw : w ∈ C) (hy : y ∈ Y) (hit : U w y) :
    ¬ U z w ∧ ∀ v ∈ Y, U w v ∧ ¬ U z v := by
  obtain ⟨s,cy,first,_⟩ := cycle_from ord close hw
  obtain ⟨t,py,ty⟩ := clique_from cl hy
  obtain ⟨f,path,left,right⟩ := concatenate (turn_segment sym py) cy dis.symm (by
    intro v hv last u hu start
    have := py.lt v hv
    rw [py.inj v hv y hy (by omega),cy.inj u hu w hw (start.trans first.symm)]
    exact (sym _ _).mp hit)
  rw [union_comm,cover] at path
  obtain ⟨full,miss⟩ := ends f path
  let A := before (univ \ {z}) f (Y.card+1)
  have wa : w ∈ A := mem_filter.mpr
    ⟨cover ▸ mem_union_left Y hw,by rw [right w hw,first]; omega⟩
  refine ⟨miss w wa, ?_⟩
  intro v hv
  have va : v ∈ A := mem_filter.mpr
    ⟨cover ▸ mem_union_right C hv,by rw [left v hv]; omega⟩
  exact ⟨full w wa v va (disjoint_iff_ne.mp dis w hw v hv),miss v va⟩

/-- Open the cycle at c, omit its predecessor a and prepend the leaf.
At least one common contact of the clique occurs before the path ends. -/
theorem apex_cycle (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (ord : PathOrder U C r)
    (close : ∀ x ∈ C, ∀ y ∈ C, r x + 1 = C.card → r y = 0 → U x y)
    (size : 3 ≤ C.card) (cover : C ∪ Y = univ \ {z}) (dis : Disjoint C Y)
    (cl : Clique U Y) (hc : c ∈ C) (zc : U z c)
    (two : ∀ y ∈ Y, ∃ u ∈ C, ∃ v ∈ C, u ≠ v ∧ U u y ∧ U v y)
    (no : ¬ HasPath U univ)
    (ends : ∀ s, PathOrder U (univ \ {z}) s →
      let A := before (univ \ {z}) s (Y.card+1)
      Clique U A ∧ ∀ x ∈ A, ¬ U z x) : LeafRoute U z c Y := by
  obtain ⟨s,cy,first,back⟩ := cycle_from ord close hc
  obtain ⟨a,ha,sa⟩ := cy.onto (C.card - 1) (by omega)
  obtain ⟨b,hb,sb⟩ := cy.onto (C.card - 2) (by omega)
  have last : s a + 1 = C.card := by omega
  have ca := (sym a c).mp (back a ha last)
  have ba := cy.next b hb a ha (by omega)
  obtain ⟨⟨y,hy⟩,away⟩ := blocked_last cy hc first ha last zc cover dis cl no
  have cn : c ∈ C.erase a := mem_erase.mpr ⟨fun e => loopless a (e ▸ ca),hc⟩
  have bn : b ∈ C.erase a := mem_erase.mpr ⟨fun e => loopless a (e ▸ ba),hb⟩
  have out : z ∉ C ∪ Y := by simp [cover]
  have zc' : z ∉ C := fun h => out (mem_union_left Y h)
  have zy : z ∉ Y := fun h => out (mem_union_right C h)
  have za : z ≠ a := fun e => zc' (e.symm ▸ ha)
  let W := univ \ insert a Y
  have eq : W = insert z (C.erase a) := by
    ext x
    have mem : x ∈ C ∨ x ∈ Y ↔ x ≠ z := by rw [← mem_union,cover]; simp
    simp only [W,mem_sdiff,mem_univ,true_and,mem_insert,mem_erase,not_or]
    constructor
    · rintro ⟨xa,xy⟩
      exact or_iff_not_imp_left.mpr fun xz => ⟨xa,(mem.mpr xz).resolve_right xy⟩
    rintro (rfl | ⟨xa,xc⟩)
    · exact ⟨za,zy⟩
    exact ⟨xa,disjoint_left.mp dis xc⟩
  have zz : z ∉ C.erase a := fun h => zc' (mem_of_mem_erase h)
  obtain ⟨f,path,fz,step⟩ := prepend_leaf (omit_last cy ha last) cn first zc zz
  rw [← eq] at path
  have cw : c ∈ W := eq.symm ▸ mem_insert_of_mem cn
  have bw : b ∈ W := eq.symm ▸ mem_insert_of_mem bn
  obtain ⟨u,hu,v,hv,uv,uy,vy⟩ := two y hy
  have common {w d} (hw : w ∈ C) (hd : d ∈ Y) (hit : U w d) :=
    cycle_contact sym ord close cover dis cl ends hw hd hit
  have miss (d) (hd : d ∈ Y) : ¬ U z d := ((common hu hy uy).2 d hd).2
  have all (w) (hw : w ∈ W) (d) (hd : d ∈ Y) (hit : U w d) (e) (he : e ∈ Y) : U w e := by
    rw [eq] at hw
    rcases mem_insert.mp hw with rfl | wc
    · exact (miss d hd hit).elim
    exact ((common (mem_of_mem_erase wc) hd hit).2 e he).1
  refine ⟨a,b,f,disjoint_left.mp dis ha,za,zy,away,path,?_,fz,cw,?_,bw,?_,?_,ca,ba,all,?_⟩
  · simp [za,zy]
  · rw [step c cn,first]
  · change f b + 1 = W.card
    rw [step b bn,eq,card_insert_of_notMem zz,card_erase_of_mem ha]
    omega
  · intro e
    rw [e] at first
    omega
  obtain ⟨w,hw,ne,hit⟩ : ∃ w ∈ C, w ≠ b ∧ U w y := by
    by_cases ub : u = b
    · exact ⟨v,hv,ub ▸ uv.symm,vy⟩
    exact ⟨u,hu,ub,uy⟩
  have wa : w ≠ a := fun e => away y hy (e ▸ hit)
  have ww : w ∈ W := eq.symm ▸ mem_insert_of_mem (mem_erase.mpr ⟨wa,hw⟩)
  exact ⟨w,ww,ne,all w ww y hy hit⟩

end GPInterval.Rank.Pair.Top
