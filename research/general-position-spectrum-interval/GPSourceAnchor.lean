import GPPairChoice
import GPPairEnds

/-!
# An extremal transitive set containing a prescribed vertex

Suppose the capacity of a terminal set H is missing. Each vertex e of H
must belong to an extremal transitive subset in which e is a sink.
For an induced path e,v,z, put e first and use the neighbour priorities
of the terminal cut argument on the rest of H. Every forward transitive
set gains a vertex while retaining or acquiring e.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [DecidableEq V] {U D : Arcs V} {H T S : Finset V}
  {e v z : V}

private theorem anchor_insert (sym : ∀ a b, U a b ↔ U b a) (loopless : ∀ a, ¬ U a a)
    (o : Orients U D) (tr : TransitiveOn D T)
    (pred : ∀ x ∈ T, ∀ y ∈ T, D x y → U e y → U e x) :
    Anchored U e (insert e T) := by
  obtain ⟨E,oe,te,_,sink⟩ := insert_sink sym loopless o tr e
    (fun x hx _ y hy xy ye => (sym _ _).mp (pred x hx y hy xy ((sym _ _).mp ye)))
  exact ⟨E,oe,te,fun _ x _ => sink x⟩

/-- Adjoin z as a sink. If z sees e, reverse before adjoining e as a sink. -/
private theorem anchor_pair (sym : ∀ a b, U a b ↔ U b a) (loopless : ∀ a, ¬ U a a)
    (o : Orients U D) (tr : TransitiveOn D T)
    (same : ∀ x ∈ T, ∀ y ∈ T, D x y → (U e x ↔ U e y))
    (pred : ∀ x ∈ T, ∀ y ∈ T, D x y → U z y → U z x) :
    Anchored U e (insert e (insert z T)) := by
  obtain ⟨E,oe,te,keep,sink⟩ := insert_sink sym loopless o tr z
    (fun x hx _ y hy xy yz => (sym _ _).mp (pred x hx y hy xy ((sym _ _).mp yz)))
  have rel (x) (hx : x ∈ insert z T) (y) (hy : y ∈ insert z T) (xy : E x y)
      (yz : y ≠ z) : U e x ↔ U e y := by
    have xz : x ≠ z := fun eq => sink y (eq ▸ xy)
    exact same _ ((mem_insert.mp hx).resolve_left xz) _ ((mem_insert.mp hy).resolve_left yz)
      ((keep x y xz yz).mpr xy)
  by_cases ez : U e z
  · refine anchor_insert sym loopless (Bip.orients_rev sym oe)
      (fun a ha b hb c hc ab bc => te c hc b hb a ha bc ab) ?_
    intro x hx y hy xy ey
    by_cases xz : x = z
    · exact xz.symm ▸ ez
    exact (rel y hy x hx xy xz).mp ey
  exact anchor_insert sym loopless oe te
    fun x hx y hy xy ey => (rel x hx y hy xy (fun h => ez (h ▸ ey))).mpr ey

variable [Fintype V]

/-- For an induced path e,v,z there is an order in which every forward
transitive set can be enlarged by one vertex to include e as a sink. -/
theorem anchor_extension (sym : ∀ a b, U a b ↔ U b a) (loopless : ∀ a, ¬ U a a)
    (he : e ∈ H) (hv : v ∈ H) (hz : z ∈ H) (ev : U e v) (vz : U v z)
    (ne : e ≠ z) (ez : ¬ U e z) :
    ∃ r : V → ℕ, Function.Injective r ∧ (∀ x ∈ H, x ≠ e → r e < r x) ∧
      ∀ S ⊆ H, ∀ D, Orients U D → TransitiveOn D S →
        (∀ x ∈ S, ∀ y ∈ S, D x y → r x < r y) →
        ∃ M ⊆ H, S ⊆ M ∧ e ∈ M ∧ Anchored U e M ∧ M.card = S.card + 1 := by
  classical
  let k (x : V) := if x = z then 4 else
    (if U e x then 0 else 5) + (if U z x then 0 else 2) + (if U v x then 0 else 1)
  obtain ⟨r,inj,mono⟩ := refine_blocks (fun x => if x = e then 0 else k x + 1)
  have first (x : V) (xe : x ≠ e) : r e < r x := mono _ _ (by simp [xe])
  refine ⟨r,inj,fun x _ => first x,?_⟩
  intro S sub D o tr fwd
  let T := S.erase e
  have old : T ⊆ S := erase_subset _ _
  have out : e ∉ T := notMem_erase _ _
  have step (x) (hx : x ∈ T) (y) (hy : y ∈ T) (xy : D x y) : k x ≤ k y := by
    by_contra! lt
    exact (fwd x (old hx) y (old hy) xy).asymm (mono y x (by
      simp [(mem_erase.mp hx).1,(mem_erase.mp hy).1,lt]))
  have pred (x) (hx : x ∈ T) (y) (hy : y ∈ T) (xy : D x y) (ey : U e y) : U e x := by
    by_contra ex
    have yz : y ≠ z := fun eq => ez (eq ▸ ey)
    have bad := step x hx y hy xy
    simp only [k,ex,ey,yz,ite_false,ite_true] at bad
    split_ifs at bad <;> omega
  have tt : TransitiveOn D T := fun _ a _ b _ c => tr _ (old a) _ (old b) _ (old c)
  by_cases es : e ∈ S
  case neg =>
    have eq : T = S := erase_eq_of_notMem es
    have add := anchor_insert sym loopless o tt pred
    rw [eq] at add
    exact ⟨insert e S,insert_subset he sub,subset_insert _ _,mem_insert_self ..,add,
      card_insert_of_notMem es⟩
  have same (x) (hx : x ∈ T) (y) (hy : y ∈ T) (xy : D x y) : U e x ↔ U e y := by
    refine ⟨fun ex => ?_,pred x hx y hy xy⟩
    have arc := ((o e x).2.2 ex).resolve_right
      (fun h => (first x (mem_erase.mp hx).1).asymm (fwd x (old hx) e es h))
    exact (o e y).1 (tr e es x (old hx) y (old hy) arc xy)
  have add (a : V) (ha : a ∈ H) (ae : a ≠ e) (miss : a ∉ T)
      (down : ∀ x ∈ T, ∀ y ∈ T, D x y → U a y → U a x) :
      ∃ M ⊆ H, S ⊆ M ∧ e ∈ M ∧ Anchored U e M ∧ M.card = S.card + 1 := by
    have good := anchor_pair sym loopless o tt same down
    rw [insert_comm,show insert e T = S from insert_erase es] at good
    exact ⟨insert a S,insert_subset ha sub,subset_insert _ _,mem_insert_of_mem es,good,
      card_insert_of_notMem (fun h => miss (mem_erase.mpr ⟨ae,h⟩))⟩
  have zfirst (x) (hx : x ∈ T) (y) (hy : y ∈ T) (xy : D x y)
      (xz : x ≠ z) (yz : y ≠ z) (zy : U z y) : U z x := by
    by_contra zx
    have bad := step x hx y hy xy
    simp only [k,xz,yz,zx,zy,same x hx y hy xy,ite_false,ite_true] at bad
    split_ifs at bad <;> omega
  by_cases zt : z ∈ T
  case neg =>
    exact add z hz ne.symm zt fun x hx y hy xy =>
      zfirst x hx y hy xy (fun eq => zt (eq ▸ hx)) (fun eq => zt (eq ▸ hy))
  have vt : v ∉ T := by
    intro vt
    rcases (o v z).2.2 vz with h | h
    · exact ez ((same v vt z zt h).mp ev)
    exact ez ((same z zt v vt h).mpr ev)
  have early (x) (hx : x ∈ T) (xz : x ≠ z) (xz' : D x z) : False := by
    have ex : ¬ U e x := fun h => ez ((same _ hx _ zt xz').mp h)
    have bad := step _ hx _ zt xz'
    simp only [k,xz,ex,ite_false,ite_true] at bad
    omega
  refine add v hv (fun eq => loopless e (eq ▸ ev)) vt ?_
  intro x hx y hy xy vy
  by_cases xz : x = z
  · exact xz.symm ▸ vz
  have yz : y ≠ z := fun eq => early x hx xz (eq ▸ xy)
  have eq : U z x ↔ U z y := by
    refine ⟨fun zx => ?_,zfirst x hx y hy xy xz yz⟩
    have start := ((o z x).2.2 zx).resolve_right (early x hx xz)
    exact (o z y).1 (tt _ zt _ hx _ hy start xy)
  by_contra vx
  have bad := step x hx y hy xy
  simp only [k,xz,yz,vx,vy,same x hx y hy xy,eq,ite_false,ite_true] at bad
  omega

/-- If the terminal capacity is missing, each prescribed vertex belongs
to a maximum transitive subset as a sink. No connectivity is needed. -/
theorem compulsory_anchor (sym : ∀ a b, U a b ↔ U b a) (loopless : ∀ a, ¬ U a a)
    (path : HasPath U (univ \ H)) (miss : Bip.Missing U (cap U H)) (he : e ∈ H) :
    ∃ M ⊆ H, e ∈ M ∧ Anchored U e M ∧ M.card = cap U H := by
  have finish (M : Finset V) (sub : M ⊆ H) (em : e ∈ M) (ok : Anchored U e M)
      (le : cap U H ≤ M.card) : ∃ M ⊆ H, e ∈ M ∧ Anchored U e M ∧ M.card = cap U H := by
    refine ⟨M,sub,em,ok,le_antisymm ?_ le⟩
    obtain ⟨_,o,tr,_⟩ := ok
    exact trans_bound o sub tr
  by_cases crossing : ∃ v ∈ H, ∃ z ∈ H, U e v ∧ U v z ∧ e ≠ z ∧ ¬ U e z
  · obtain ⟨v,hv,z,hz,ev,vz,ne,ez⟩ := crossing
    obtain ⟨r,inj,_,gain⟩ := anchor_extension sym loopless he hv hz ev vz ne ez
    obtain ⟨_,ord⟩ := path
    obtain ⟨D,R,s,_,_,n,g⟩ := initial U sym loopless H ord
    have high := n.symm.trans_le (score_bound D R g)
    obtain ⟨S,sub,E,o,tr,fwd,lo⟩ :=
      selected_order U sym H r (fun _ _ _ _ eq => inj eq) s high miss
    obtain ⟨M,mh,_,em,ok,size⟩ := gain S sub E o tr fwd
    exact finish M mh em ok (lo.trans_eq size.symm)
  -- Every edge avoiding e has ends with the same adjacency to e.
  obtain ⟨D,o⟩ := simple_orientation U sym loopless
  obtain ⟨T,E,sub,oe,tr,size⟩ := cap_attained U D o H
  obtain ⟨F,of',tf,_,sink⟩ := insert_sink sym loopless oe tr e (by
    intro x hx xe y hy xy ye
    by_contra no
    exact crossing ⟨y,sub hy,x,sub hx,(sym _ _).mp ye,(sym _ _).mp ((oe _ _).1 xy),
      xe.symm,fun ex => no ((sym _ _).mp ex)⟩)
  exact finish _ (insert_subset he sub) (mem_insert_self ..)
    ⟨F,of',tf,fun _ x _ => sink x⟩ (size.symm.trans_le (card_le_card (subset_insert e T)))

theorem compulsory_cap (sym : ∀ a b, U a b ↔ U b a) (loopless : ∀ a, ¬ U a a)
    (path : HasPath U (univ \ H)) (miss : Bip.Missing U (cap U H)) (he : e ∈ H) :
    anchoredCap U e H = cap U H := by
  obtain ⟨M,sub,_,ok,size⟩ := compulsory_anchor sym loopless path miss he
  refine le_antisymm ?_ (size.symm.trans_le (anchored_le sub ok))
  obtain ⟨_,o,_⟩ := ok
  obtain ⟨_,incl,⟨_,oe,tr,_⟩,n⟩ := anchored_max o e H
  exact n.symm.trans_le (trans_bound oe incl tr)

/-- To attain the terminal capacity it suffices to rule out a maximum
transitive subset containing a chosen e as a sink. -/
theorem anchor_score (sym : ∀ a b, U a b ↔ U b a) (loopless : ∀ a, ¬ U a a)
    (path : HasPath U (univ \ H)) (he : e ∈ H)
    (bad : ∀ M ⊆ H, e ∈ M → Anchored U e M → M.card < cap U H) :
    ∃ D, Orients U D ∧ score D = cap U H := by
  by_contra no
  obtain ⟨M,sub,em,ok,size⟩ :=
    compulsory_anchor sym loopless path (fun D o eq => no ⟨D,o,eq⟩) he
  exact (bad M sub em ok).ne size

/-- If deleting e gives a transitive graph, two obstructions to making e
a sink that only overlap at e force the terminal capacity to occur. -/
theorem anchor_obstructions (sym : ∀ a b, U a b ↔ U b a) (loopless : ∀ a, ¬ U a a)
    (path : HasPath U (univ \ H)) (he : e ∈ H)
    (good : ∃ D, Orients U D ∧ TransitiveOn D (H.erase e))
    (sh : S ⊆ H) (th : T ⊆ H) (meet : S ∩ T ⊆ {e})
    (left : ¬ Anchored U e S) (right : ¬ Anchored U e T) :
    ∃ D, Orients U D ∧ score D = cap U H := by
  apply anchor_score sym loopless path he
  rintro M sub em ⟨E,oe,tr,sink⟩
  have omitted (A : Finset V) (bad : ¬ Anchored U e A) : ∃ a ∈ A, a ∉ M := by
    by_contra! all
    exact bad ⟨E,oe,fun _ x _ y _ z => tr _ (all _ x) _ (all _ y) _ (all _ z),
      fun _ a ha => sink em a (all a ha)⟩
  obtain ⟨a,ha,am⟩ := omitted S left
  obtain ⟨b,hb,bm⟩ := omitted T right
  have ne : a ≠ b := by
    rintro rfl
    exact am ((mem_singleton.mp (meet (mem_inter.mpr ⟨ha,hb⟩))).symm ▸ em)
  have le := card_le_card (insert_subset (sh ha) (insert_subset (th hb) sub))
  rw [card_insert_of_notMem (show a ∉ insert b M by simp [ne,am]),
    card_insert_of_notMem bm] at le
  obtain ⟨D,o,td⟩ := good
  have := trans_bound o (erase_subset e H) td
  have := card_erase_add_one he
  omega

omit [Fintype V] [DecidableEq V] in
/-- The cycle e,a,b,c,d,e forbids e as a sink when all diagonals except
possibly a,d are absent. The four missing shortcuts force alternating arcs. -/
theorem anchor_path_obstruction {a b c d : V} (sym : ∀ x y, U x y ↔ U y x)
    (he : e ∈ S) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hd : d ∈ S)
    (ea : U e a) (ab : U a b) (bc : U b c) (cd : U c d) (de : U d e)
    (eb : ¬ U e b) (ac : ¬ U a c) (bd : ¬ U b d) (ec : ¬ U e c) :
    ¬ Anchored U e S := by
  rintro ⟨D,o,tr,sink⟩
  have ae := ((o a e).2.2 ((sym _ _).mp ea)).resolve_right (sink he a ha)
  have ab' := ((o a b).2.2 ab).resolve_right
    (fun h => eb ((sym _ _).mp ((o b e).1 (tr _ hb _ ha _ he h ae))))
  have cb := ((o b c).2.2 bc).resolve_left
    (fun h => ac ((o a c).1 (tr _ ha _ hb _ hc ab' h)))
  have cd' := ((o c d).2.2 cd).resolve_right
    (fun h => bd ((sym _ _).mp ((o d b).1 (tr _ hd _ hc _ hb h cb))))
  have de' := ((o d e).2.2 de).resolve_right (sink he d hd)
  exact ec ((sym _ _).mp ((o c e).1 (tr _ hc _ hd _ he cd' de')))

end GPInterval.Rank.Pair
