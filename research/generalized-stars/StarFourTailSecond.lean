import StarFourTailBlocks

/-! # Covered triples and two nontrivial components

Fix one vertex in each component. Each other vertex is isolated and
either gives a G-singleton or forms a G-pair with a fixed vertex.
A G-pair rules out singletons at the other isolated vertices and uses
up one of the two fixed vertices. Thus three or more isolated vertices
give only singletons, and every three of them form an F-triple.
-/

namespace Stars.FourTail
open Finset

variable {V : Type*} [DecidableEq V] {F G : Finset V → Prop}
    {P Q Z : Finset V} {x y z : V}

private theorem options (hit : ∃ S ⊆ ({x,y,z} : Finset V), S.Nonempty ∧ F S) :
    F {x} ∨ F {y} ∨ F {z} ∨ F {x,y} ∨ F {x,z} ∨ F {y,z} ∨ F {x,y,z} := by
  obtain ⟨S, sub, ne, fs⟩ := hit
  have hp := mem_powerset.mpr sub
  simp [powerset_insert, or_and_right, exists_or, or_assoc, ne.ne_empty] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [fs]

private theorem whole (ns : ∀ x, ¬ F {x}) (cover : Covered F G)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (np : NoPairs F x y z)
    (g : G {x,y,z}) : F {x,y,z} := by
  have c := card_eq_three.mpr ⟨x,y,z,xy,xz,yz,rfl⟩
  simpa [ns, np.1, np.2.1, np.2.2] using options (cover _ c g)

private theorem singletons (h : System F G) (ns : ∀ x, ¬ F {x}) (cover : Covered F G)
    (iso : ∀ z ∈ Z, Isolated F z) (sg : ∀ z ∈ Z, G {z})
    (ax : x ∈ Z) (ay : y ∈ Z) (az : z ∈ Z)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) : F {x,y,z} := by
  apply whole ns cover xy xz yz ⟨iso x ax y xy, iso x ax z xz, iso y ay z yz⟩
  simpa only [singleton_union] using h.gc (sg x ax) (h.gc (sg y ay) (sg z az))

/-- Four isolated G-singletons would give two F-triples sharing a pair. -/
private theorem three_only (h : System F G) (ns : ∀ x, ¬ F {x}) (cover : Covered F G)
    (iso : ∀ z ∈ Z, Isolated F z) (sg : ∀ z ∈ Z, G {z})
    (many : 2 < Z.card) : Z.card = 3 ∧ F Z := by
  obtain ⟨a,ha,b,hb,c,hc,ab,ac,bc⟩ := two_lt_card.mp many
  have t := singletons h ns cover iso sg ha hb hc ab ac bc
  have size : ({a,b,c} : Finset V).card = 3 := card_eq_three.mpr ⟨a,b,c,ab,ac,bc,rfl⟩
  suffices Z = {a,b,c} by rw [this]; exact ⟨size,t⟩
  have sub : ({a,b,c} : Finset V) ⊆ Z := by simp [insert_subset_iff,ha,hb,hc]
  by_contra ne
  obtain ⟨d,hd,dm⟩ := ssubset_iff_of_subset sub |>.mp ⟨sub,fun rev => ne (Subset.antisymm rev sub)⟩
  have da := ne_of_mem_of_not_mem (show a ∈ ({a,b,c} : Finset V) by simp) dm
  have db := ne_of_mem_of_not_mem (show b ∈ ({a,b,c} : Finset V) by simp) dm
  have u := singletons h ns cover iso sg ha hb hd ab da db
  have ff : F (insert d {a,b,c}) := by
    simpa [insert_comm] using h.fc u t
  exact h.avoid ff (by rw [card_insert_of_notMem dm, size]) (h.inc t) size (subset_insert _ _)

/-- An F-pair is necessary on the two points outside a block if
they give a G-triple together with a point of the block. -/
private theorem no_crossing (h : System F G) (ns : ∀ x, ¬ F {x}) (cover : Covered F G)
    (bp : Block F P) (xp : x ∈ P) (yp : y ∉ P) (zp : z ∉ P)
    (yz : y ≠ z) (miss : ¬ F {y,z}) : ¬ G {x,y,z} := by
  intro g
  apply bp.no_triple h xp yp zp
  exact whole ns cover (ne_of_mem_of_not_mem xp yp) (ne_of_mem_of_not_mem xp zp) yz
    ⟨fun e => yp (bp.closed xp e), fun e => zp (bp.closed xp e), miss⟩ g

private theorem outside (h : System F G) (ns : ∀ x, ¬ F {x}) (cover : Covered F G)
    (bp : Block F P) (bq : Block F Q) (pq : Disjoint P Q)
    (xp : x ∈ P) (yq : y ∈ Q) (zp : z ∉ P) (zq : z ∉ Q) :
    ¬ G {x,y,z} ∧ (G {z} ∨ G {x,z} ∨ G {y,z}) := by
  have yp := disjoint_right.mp pq yq
  have yz := ne_of_mem_of_not_mem yq zq
  have miss := no_crossing h ns cover bp xp yp zp yz (fun e => zq (bq.closed yq e))
  have c := card_eq_three.mpr
    ⟨x,y,z,ne_of_mem_of_not_mem xp yp,ne_of_mem_of_not_mem xp zp,yz,rfl⟩
  refine ⟨miss, ?_⟩
  simpa [bp.no_single bq h pq xp, bq.no_single bp h pq.symm yq,
    bp.no_pair bq h pq xp yq, miss] using options (h.hitG _ c)

/-- A third component cannot meet any of the three alternatives. -/
private theorem isolated_outside (h : System F G)
    (bp : Block F P) (bq : Block F Q)
    (xp : x ∈ P) (yq : y ∈ Q) (zp : z ∉ P) (zq : z ∉ Q)
    (hit : G {z} ∨ G {x,z} ∨ G {y,z}) : Isolated F z := by
  intro w zw e
  obtain ⟨R,br,zr,_⟩ := h.block zw e
  have pr := bp.apart br (fun eq => zp (eq.symm ▸ zr))
  have qr := bq.apart br (fun eq => zq (eq.symm ▸ zr))
  rcases hit with single | xz | yz
  · exact br.no_single bp h pr.symm zr single
  · exact bp.no_pair br h pr xp zr xz
  · exact bq.no_pair br h qr yq zr yz

/-- A G-pair to one isolate excludes both a singleton and a second
pair to the same vertex at any other isolate. -/
private theorem exclusion (h : System F G) (ns : ∀ x, ¬ F {x}) (cover : Covered F G)
    (bp : Block F P) (xp : x ∈ P) (sep : ∀ z ∈ Z, z ∉ P) (iso : ∀ z ∈ Z, Isolated F z)
    {u v : V} (hu : u ∈ Z) (hv : v ∈ Z) (uv : u ≠ v) (xu : G {x,u}) :
    ¬ G {v} ∧ ¬ G {x,v} := by
  have miss := no_crossing h ns cover bp xp (sep u hu) (sep v hv) uv (iso u hu v uv)
  constructor
  · intro gv
    exact miss (by simpa [insert_comm] using h.gc xu gv)
  · intro xv
    exact miss (by simpa [insert_comm] using h.gc xu xv)

/-- With three or more isolates, a G-pair to x would force the other
two to form G-pairs to y, which is impossible. -/
private theorem no_link (h : System F G) (ns : ∀ x, ¬ F {x}) (cover : Covered F G)
    (bp : Block F P) (bq : Block F Q) (xp : x ∈ P) (yq : y ∈ Q)
    (sp : ∀ z ∈ Z, z ∉ P) (sq : ∀ z ∈ Z, z ∉ Q) (iso : ∀ z ∈ Z, Isolated F z)
    (hit : ∀ z ∈ Z, G {z} ∨ G {x,z} ∨ G {y,z}) (many : 2 < Z.card)
    (hz : z ∈ Z) : ¬ G {x,z} := by
  intro xz
  have force (w : V) (hw : w ∈ Z.erase z) : G {y,w} := by
    obtain ⟨wz,hw'⟩ := mem_erase.mp hw
    obtain ⟨sg,xw⟩ := exclusion h ns cover bp xp sp iso hz hw' wz.symm xz
    exact ((hit w hw').resolve_left sg).resolve_left xw
  have rem : 1 < (Z.erase z).card := by rw [card_erase_of_mem hz]; omega
  obtain ⟨u,hu,v,hv,uv⟩ := one_lt_card.mp rem
  exact (exclusion h ns cover bq yq sq iso (mem_of_mem_erase hu) (mem_of_mem_erase hv)
    uv (force u hu)).2 (force v hv)

variable [Fintype V]

private theorem ordered (h : System F G) (large : 8 ≤ Fintype.card V)
    (ns : ∀ x, ¬ F {x}) (cover : Covered F G)
    (bp : Block F P) (bq : Block F Q) (pq : Disjoint P Q) (ord : Q.card ≤ P.card) :
    Fintype.card V ≤ 9 ∧ ∃ x y z, Transversal F G x y z := by
  let Z := (P ∪ Q)ᶜ
  have total : P.card + Q.card + Z.card = Fintype.card V := by
    rw [← card_union_of_disjoint pq]
    exact card_add_card_compl _
  have cp := bp.hi
  have cq := bq.hi
  have sp (z : V) (hz : z ∈ Z) : z ∉ P := fun m => mem_compl.mp hz (mem_union_left _ m)
  have sq (z : V) (hz : z ∈ Z) : z ∉ Q := fun m => mem_compl.mp hz (mem_union_right _ m)
  obtain ⟨x,xp⟩ := card_pos.mp ((by decide : 0 < 2).trans_le bp.lo)
  obtain ⟨y,yq⟩ := card_pos.mp ((by decide : 0 < 2).trans_le bq.lo)
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < Z.card by omega)
  have yp := disjoint_right.mp pq yq
  have xq := disjoint_left.mp pq xp
  have zp := sp z hz
  have zq := sq z hz
  have xy := ne_of_mem_of_not_mem xp yp
  have xz := ne_of_mem_of_not_mem xp zp
  have yz := ne_of_mem_of_not_mem yq zq
  have miss := (outside h ns cover bp bq pq xp yq zp zq).1
  have no := bp.no_pair bq h pq xp yq
  by_cases many : 2 < Z.card
  · have hit (w : V) (hw : w ∈ Z) :=
      (outside h ns cover bp bq pq xp yq (sp w hw) (sq w hw)).2
    have iso (w : V) (hw : w ∈ Z) :=
      isolated_outside h bp bq xp yq (sp w hw) (sq w hw) (hit w hw)
    have nx {w : V} (hw : w ∈ Z) :=
      no_link h ns cover bp bq xp yq sp sq iso hit many hw
    have ny {w : V} (hw : w ∈ Z) :=
      no_link h ns cover bq bp yq xp sq sp iso
        (fun u hu => (hit u hu).imp_right Or.symm) many hw
    have sg (w : V) (hw : w ∈ Z) : G {w} :=
      (hit w hw).resolve_right (not_or.mpr ⟨nx hw,ny hw⟩)
    obtain ⟨cz,fz⟩ := three_only h ns cover iso sg many
    refine ⟨by omega, x,z,y,xz,xy,yz.symm,bp.no_triple h xp zp yp,
      ⟨P,by omega,bp.full,xp,zp,yp⟩, ⟨Z,cz,fz,hz,fun m => sp x m xp,fun m => sq y m yq⟩,
      Or.inr ⟨?_,Or.inl ⟨nx hz,no,?_⟩⟩⟩
    · rwa [pair_comm z y]
    · rw [pair_comm z y]
      exact ny hz
  · exact ⟨by omega, x,y,z,xy,xz,yz,bp.no_triple h xp yp zp,
      ⟨P,by omega,bp.full,xp,yp,zp⟩, ⟨Q,by omega,bq.full,yq,xq,zq⟩,
      Or.inr ⟨miss,Or.inr ⟨no,bp.no_single bq h pq xp,bq.no_single bp h pq.symm yq⟩⟩⟩

/-- Covered triples and two disjoint nontrivial components force at most
nine vertices and a transversal with two F-triples. -/
theorem case_two (h : System F G) (large : 8 ≤ Fintype.card V)
    (ns : ∀ x, ¬ F {x}) (cover : Covered F G)
    {P Q : Finset V} (bp : Block F P) (bq : Block F Q) (pq : Disjoint P Q) :
    Fintype.card V ≤ 9 ∧ ∃ x y z, Transversal F G x y z := by
  rcases le_total Q.card P.card with ord | ord
  · exact ordered h large ns cover bp bq pq ord
  · exact ordered h large ns cover bq bp pq.symm ord

end Stars.FourTail
