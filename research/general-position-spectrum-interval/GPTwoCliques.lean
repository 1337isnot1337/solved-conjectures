import GPSuffixScores

/-! # A sink separating several cliques -/

namespace GPInterval.Rank
open Finset

variable {V : Type*} [Fintype V] {U : Arcs V} {H C D : Finset V} {v : V}

/-- Put the neighbours of v first and v last. Each two-edge path ending
at v begins at a neighbour, and every other one lies in a single clique. -/
private theorem cluster_orientation (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (parts : ∀ x, x ∈ H ↔ x = v ∨ x ∈ C ∨ x ∈ D)
    (cl : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → U a b)
    (dl : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, U a b → U b c → a ≠ c → U a c)
    (sep : ∀ a ∈ C, ∀ b ∈ D, ¬ U a b) :
    ∃ E, Orients U E ∧ TransitiveOn E H ∧ ∀ x ∈ H, ¬ E v x := by
  classical
  let f (x : V) : ℕ := if x = v then 0 else if U v x then 2 else 1
  obtain ⟨E, o, dec, chain⟩ := key_order sym loopless f
  have sink (x : V) : ¬ E v x := by
    intro e
    have xv : x ≠ v := fun h => loopless v ((o v v).1 (h ▸ e))
    have := dec v x e
    simp only [f, xv, (o v x).1 e, ite_true, ite_false] at this
    omega
  refine ⟨E, o, ?_, fun x _ => sink x⟩
  intro x hx y hy z hz xy yz
  obtain ⟨ne, shortcut⟩ := chain x y z xy yz
  have xv : x ≠ v := fun h => sink y (h ▸ xy)
  have yv : y ≠ v := fun h => sink z (h ▸ yz)
  apply shortcut
  by_cases zv : z = v
  · subst z
    apply (sym v x).mp
    by_contra vx
    have vy := (sym y v).mp ((o y v).1 yz)
    have := dec x y xy
    simp only [f, xv, yv, vx, vy, ite_false, ite_true] at this
    omega
  have adj (u : V) (hu : u ∈ H) (uv : u ≠ v) (uy : U u y) : u ∈ C ↔ y ∈ C := by
    constructor
    · intro h
      exact (((parts y).mp hy).resolve_left yv).resolve_right (fun yd => sep u h y yd uy)
    intro h
    exact (((parts u).mp hu).resolve_left uv).resolve_right fun ud =>
      sep y h u ud ((sym u y).mp uy)
  have xC := adj x hx xv ((o x y).1 xy)
  have zC := adj z hz zv ((sym y z).mp ((o y z).1 yz))
  by_cases h : y ∈ C
  · exact cl x (xC.mpr h) z (zC.mpr h) ne
  exact dl x ((((parts x).mp hx).resolve_left xv).resolve_left (mt xC.mp h))
    y ((((parts y).mp hy).resolve_left yv).resolve_left h)
    z ((((parts z).mp hz).resolve_left zv).resolve_left (mt zC.mp h)) ((o x y).1 xy) ((o y z).1 yz) ne

/-- The special case with a single clique on each side of v. -/
theorem two_orientation (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (parts : ∀ x, x ∈ H ↔ x = v ∨ x ∈ C ∨ x ∈ D)
    (cl : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → U a b)
    (dl : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → U a b)
    (sep : ∀ a ∈ C, ∀ b ∈ D, ¬ U a b) :
    ∃ E, Orients U E ∧ TransitiveOn E H ∧ ∀ x ∈ H, ¬ E v x := by
  exact cluster_orientation sym loopless parts cl
    (fun a ha _ _ c hc _ _ => dl a ha c hc) sep

end GPInterval.Rank

/-!
# Reversing an arc into a selected sink

If u was omitted and v was a selected sink, reverse the arc u → v.
Provided that u now has a direct arc to every other reachable vertex,
deleting v from the selection preserves general position.
-/

namespace GPInterval.Rank
open Finset

variable {V : Type*} {U D E : Arcs V} {a b u v : V} {n : ℕ} {S : Finset V}

/-- A walk ending away from a sink never uses an arc incident to it. -/
private theorem away_sink (out : Outside D E v) (sink : ∀ y, ¬ D v y)
    (bv : b ≠ v) (path : Walk D n a b) : Walk E n a b := by
  induction n generalizing b with
  | zero => exact path
  | succ n ih =>
    obtain ⟨z, az, zb⟩ := Two.last_arc path
    have zv : z ≠ v := fun e => sink b (e ▸ zb)
    exact Two.append (ih zv az) (show Walk E 1 z b from ⟨b, (out z b zv bv).mp zb, rfl⟩)

/-- Split at the first use of the new arc. The prefix belongs to both orientations. -/
private theorem first_reverse (path : Walk (Flip.reverse D u v) n a b) :
    Walk D n a b ∨ ∃ i j, n = i + 1 + j ∧ Walk D i a v ∧
      Walk (Flip.reverse D u v) i a v ∧ Walk (Flip.reverse D u v) j u b := by
  induction n generalizing a with
  | zero => exact .inl path
  | succ n ih =>
    obtain ⟨z, az, zb⟩ := path
    rcases az with ⟨d, keep⟩ | ⟨av, zu⟩
    · rcases ih zb with old | ⟨i,j,len,old,new,tail⟩
      · exact .inl ⟨z,d,old⟩
      exact .inr ⟨i+1,j,by omega,⟨z,d,old⟩,⟨z,.inl ⟨d,keep⟩,new⟩,tail⟩
    exact .inr ⟨0,n,by omega,av,av,zu ▸ zb⟩

private theorem reverse_outside (D : Arcs V) (u v : V) : Outside D (Flip.reverse D u v) v := by
  intro x y xv yv
  exact ⟨fun e => .inl ⟨e,.inr yv⟩, fun h => h.elim And.left (fun k => (xv k.1).elim)⟩

/-- A walk to the old sink either survives or reached u one step earlier. -/
private theorem to_sink (sink : ∀ y, ¬ D v y) (path : Walk D n a v) :
    Walk (Flip.reverse D u v) n a v ∨ ∃ i, n = i+1 ∧ Walk (Flip.reverse D u v) i a u := by
  cases n with
  | zero => exact .inl path
  | succ n =>
    obtain ⟨z, az, zv⟩ := Two.last_arc path
    have zv' : z ≠ v := fun e => sink v (e ▸ zv)
    have new := away_sink (reverse_outside D u v) sink zv' az
    by_cases e : z = u
    · exact .inr ⟨n,rfl,e ▸ new⟩
    exact .inl (Two.append new (show Walk (Flip.reverse D u v) 1 z v from
      ⟨v,.inl ⟨zv,.inl e⟩,rfl⟩))

/-- If a new shortest walk through a selected y uses v → u, then y must
occur before v. This gives an old shortest walk through y to the selected v. -/
private theorem reverse_general [DecidableEq V] (sink : ∀ y, ¬ D v y)
    (gp : General D S) (us : u ∉ S) (vs : v ∈ S)
    (direct : ∀ (b : V) (k : ℕ), Walk (Flip.reverse D u v) k u b → u ≠ b →
      Flip.reverse D u v u b) : General (Flip.reverse D u v) (S.erase v) := by
  rintro x hx y hy z hz xy yz xz ⟨m,n,left,right,short⟩
  obtain ⟨xv,xs⟩ := mem_erase.mp hx
  obtain ⟨yv,ys⟩ := mem_erase.mp hy
  obtain ⟨zv,zs⟩ := mem_erase.mp hz
  have old : Walk D m x y := by
    rcases first_reverse left with old | ⟨i,j,len,_,pref,tail⟩
    · exact old
    have uy : u ≠ y := fun e => us (e.symm ▸ ys)
    have uz : u ≠ z := fun e => us (e.symm ▸ zs)
    have hj : 0 < j := Nat.pos_of_ne_zero (by rintro rfl; exact uy tail)
    have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact yz right)
    have arc := direct z _ (Two.append tail right) uz
    exact (short (i+2) (by omega) (Two.append pref
      (show Walk (Flip.reverse D u v) 2 v z from ⟨u,.inr ⟨rfl,rfl⟩,z,arc,rfl⟩))).elim
  rcases first_reverse right with tail | ⟨i,j,len,pref,_,tail⟩
  · exact gp x xs y ys z zs xy yz xz
      ⟨m,n,old,tail,fun k hk w => short k hk (away_sink (reverse_outside D u v) sink zv w)⟩
  apply gp x xs y ys v vs xy yv xv
  refine ⟨m,i,old,pref,?_⟩
  intro k hk walk
  rcases to_sink (u := u) sink walk with new | ⟨l,_,new⟩
  · have step : Walk (Flip.reverse D u v) (j+1) v z := ⟨u,.inr ⟨rfl,rfl⟩,tail⟩
    exact short _ (by omega : k + (j+1) < m+n) (Two.append new step)
  exact short _ (by omega : l+j < m+n) (Two.append new tail)

/-- A walk starting away from u either survives the sink move or
splits into two walks at u. -/
private theorem split_at (out : Outside D E u) (au : a ≠ u) (path : Walk D n a b) :
    Walk E n a b ∨ ∃ i j, i+j = n ∧ Walk D i a u ∧ Walk D j u b := by
  induction n generalizing a with
  | zero => exact .inl path
  | succ n ih =>
    obtain ⟨z, az, zb⟩ := path
    by_cases h : z = u
    · subst z
      exact .inr ⟨1,n,by omega,⟨u,az,rfl⟩,zb⟩
    rcases ih h zb with old | ⟨i,j,len,left,right⟩
    · exact .inl ⟨z,(out a z au h).mp az,old⟩
    exact .inr ⟨i+1,j,by omega,⟨z,az,left⟩,right⟩

variable [Fintype V] [DecidableEq V] {H : Finset V}

/-- Changes inside H preserve the orientation of the initial geodesic. -/
private theorem same_cut (st : Bip.State U H D) (o : Orients U E)
    (keep : ∀ x y, y ∉ H → (D x y ↔ E x y)) : Bip.State U H E := by
  obtain ⟨r,path,rank⟩ := st.rank
  exact ⟨o,r,path,rank.lt,rank.onto,
    fun x hx y hy step => (keep x y (mem_sdiff.mp hy).2).mp (rank.next x hx y hy step),
    fun x y hy xy => rank.step x y hy ((keep x y (mem_sdiff.mp hy).2).mpr xy)⟩

/-- Make u a sink using the specified full selection. This is the direct
sink version of the selected source argument in GPTraceable. -/
private theorem move_selected (sym : ∀ x y, U x y ↔ U y x) (st : Bip.State U H D)
    (gp : General D S) (us : u ∈ S) (uh : u ∈ H) :
    ∃ E, Bip.State U H E ∧ Outside D E u ∧ (∀ x, U x u → E x u) ∧ General E (S.erase u) := by
  classical
  let E : Arcs V := fun x y => x ≠ u ∧ if y = u then U x y else D x y
  have out : Outside D E u := by
    intro x y xu yu
    simp [E,xu,yu]
  have inwards (x) (e : U x u) : E x u := by
    have xu : x ≠ u := by
      rintro rfl
      obtain d | d := (st.o x x).2.2 e <;> exact (st.o x x).2.1 d d
    simp [E,xu,e]
  have sink (y) : ¬ E u y := fun e => e.1 rfl
  have orients : Orients U E := by
    intro x y
    by_cases xu : x = u
    · subst x
      exact ⟨fun e => (sink _ e).elim, fun e => (sink _ e).elim,
        fun e => .inr (inwards _ ((sym _ _).mp e))⟩
    by_cases yu : y = u
    · subst y
      exact ⟨fun e => by simpa [E,xu] using e, fun _ => sink _, fun e => .inl (inwards x e)⟩
    simpa [E,xu,yu] using st.o x y
  have keep (x y : V) (hy : y ∉ H) : D x y ↔ E x y := by
    by_cases xu : x = u
    · subst x
      exact ⟨fun e => (hy (st.closed uh e)).elim, fun e => (sink _ e).elim⟩
    exact out x y xu (fun h => hy (h.symm ▸ uh))
  refine ⟨E,same_cut st orients keep,out,inwards,?_⟩
  rintro x hx y hy z hz xy yz xz ⟨m,n,left,right,short⟩
  obtain ⟨xu,xs⟩ := mem_erase.mp hx
  obtain ⟨yu,ys⟩ := mem_erase.mp hy
  obtain ⟨zu,zs⟩ := mem_erase.mp hz
  have back : Outside E D u := fun x y a b => (out x y a b).symm
  refine gp x xs y ys z zs xy yz xz
    ⟨m,n,away_sink back sink yu left,away_sink back sink zu right,?_⟩
  intro k hk walk
  have ex : ∃ i, Walk D i x z := ⟨k,walk⟩
  rcases split_at out xu (Nat.find_spec ex) with path | ⟨i,j,len,l,r⟩
  · exact short _ (lt_of_le_of_lt (Nat.find_min' ex walk) hk) path
  exact gp x xs u us z zs xu zu.symm xz
    ⟨i,j,l,r,fun _ h => Nat.find_min ex (len ▸ h)⟩

private theorem large_selection (missing : Bip.Missing U H.card) (st : Bip.State U H D)
    (hi : H.card ≤ score D) :
    ∃ S, General D S ∧ H.card < S.card ∧ ∀ x ∈ H, ∀ y ∈ H, x ≠ y → x ∈ S ∨ y ∈ S := by
  obtain ⟨S,g,size⟩ := score_max D
  have gt := missing D st.o
  have cap := st.path_count g
  have part := card_inter_add_card_sdiff S H
  have rest := card_inter_add_card_sdiff H S
  rw [inter_comm] at rest
  have one : (H \ S).card ≤ 1 := by omega
  refine ⟨S,g,by omega,?_⟩
  intro x hx y hy ne
  by_cases xs : x ∈ S
  · exact .inl xs
  right
  by_contra ys
  exact ne (card_le_one_iff.mp one (mem_sdiff.mpr ⟨hx,xs⟩) (mem_sdiff.mpr ⟨hy,ys⟩))

/-- A chordless directed two-edge path uses the one possible omission. -/
private theorem force_fourth (st : Bip.State U H D) (g : General D S)
    (pair : ∀ x ∈ H, ∀ y ∈ H, x ≠ y → x ∈ S ∨ y ∈ S)
    {x y z d : V} (hx : x ∈ H) (hd : d ∈ H) (xy : D x y) (yz : D y z)
    (no : ¬ U x z) (xd : x ≠ d) (yd : y ≠ d) (zd : z ≠ d) : d ∈ S := by
  have hy := st.closed hx xy
  have hz := st.closed hy yz
  have ab : x ≠ y := by rintro rfl; exact (st.o x x).2.1 xy xy
  have bc : y ≠ z := by rintro rfl; exact (st.o y y).2.1 yz yz
  have ac : x ≠ z := by rintro rfl; exact (st.o x y).2.1 xy yz
  by_contra miss
  have sel {a : V} (ah : a ∈ H) (ne : a ≠ d) := (pair a ah d hd ne).resolve_right miss
  apply g x (sel hx xd) y (sel hy yd) z (sel hz zd) ab bc ac
  refine ⟨1,1,⟨y,xy,rfl⟩,⟨z,yz,rfl⟩,?_⟩
  intro k hk walk
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · exact ac walk
  exact no ((st.o _ _).1 (by simpa [Walk] using walk))

/-- A three-edge geodesic in H would need at least two omissions. -/
private theorem no_chain (missing : Bip.Missing U H.card)
    (st : Bip.State U H D) (hi : H.card ≤ score D)
    {w c : V} (wh : w ∈ H) (wv : D w v) (vu : D v u) (uc : D u c)
    (wu : ¬ U w u) (vc : ¬ U v c) (wc : w ≠ c) (no : ¬ U w c)
    (sep : ∀ x ∈ H, U w x → ¬ U x c) : False := by
  obtain ⟨S,g,_,pair⟩ := large_selection missing st hi
  have vh := st.closed wh wv
  have uh := st.closed vh vu
  have ch := st.closed uh uc
  have wv' : w ≠ v := by rintro rfl; exact (st.o w w).2.1 wv wv
  have vu' : v ≠ u := by rintro rfl; exact (st.o v v).2.1 vu vu
  have uc' : u ≠ c := by rintro rfl; exact (st.o u u).2.1 uc uc
  have wu' : w ≠ u := by rintro rfl; exact (st.o w v).2.1 wv vu
  have vc' : v ≠ c := by rintro rfl; exact (st.o v u).2.1 vu uc
  have ws := force_fourth st g pair vh wh vu uc vc wv'.symm wu'.symm wc.symm
  have cs := force_fourth st g pair wh ch wv vu wu wc vc' uc'
  have shortest : ∀ k < 3, ¬ Walk D k w c := by
    intro k hk walk
    rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
    · exact wc walk
    · exact no ((st.o _ _).1 (by simpa [Walk] using walk))
    obtain ⟨x,wx,xc⟩ := walk
    exact sep x (st.closed wh wx) ((st.o _ _).1 wx) ((st.o _ _).1 (by simpa [Walk] using xc))
  rcases pair v vh u uh vu' with vs | us
  · exact g w ws v vs c cs wv' vc' wc
      ⟨1,2,⟨v,wv,rfl⟩,⟨u,vu,c,uc,rfl⟩,shortest⟩
  exact g w ws u us c cs wu' uc' wc
    ⟨2,1,⟨v,wv,u,vu,rfl⟩,⟨c,uc,rfl⟩,shortest⟩

end GPInterval.Rank

namespace GPInterval.Rank
open Finset

/-- A sink joining a partially adjacent clique to a disjoint union of
other cliques. Only the first clique is used by the sink moves and the
final arc reversal. The complementary path may be empty. -/
theorem cluster_cliques {V : Type*} [Fintype V] [DecidableEq V]
    {U : Arcs V} {H C D : Finset V} {v c w : V}
    (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (path : HasPath U (univ \ H)) (hv : v ∈ H)
    (parts : ∀ x, x ∈ H ↔ x = v ∨ x ∈ C ∨ x ∈ D)
    (vc : v ∉ C) (_vd : v ∉ D) (dis : Disjoint C D)
    (cl : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → U a b)
    (dl : ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D, U a b → U b c → a ≠ c → U a c)
    (sep : ∀ a ∈ C, ∀ b ∈ D, ¬ U a b)
    (hc : c ∈ C) (miss : ¬ U v c) (adj : ∃ u ∈ C, U v u)
    (hw : w ∈ D) (vw : U v w) : ∃ E, Orients U E ∧ score E = H.card := by
  by_contra absent
  have missing : Bip.Missing U H.card := fun E o eq => absent ⟨E,o,eq⟩
  obtain ⟨F,of',tr,sink⟩ := cluster_orientation sym loopless parts cl dl sep
  obtain ⟨E,st,inner,hi⟩ := Bip.start sym path of' tr
  obtain ⟨S,g,big,pair⟩ := large_selection missing st hi
  have ch : C ⊆ H := fun a ha => (parts a).mpr (.inr (.inl ha))
  have wh := (parts w).mpr (.inr (.inr hw))
  have sinkE (x) (e : E v x) : False := by
    have xh := st.closed hv e
    exact sink x xh ((inner v hv x xh).mp e)
  have wv := ((st.o v w).2.2 vw).resolve_left (sinkE w)
  have apart (a) (ha : a ∈ C) : ¬ U w a := fun e => sep a ha w hw ((sym _ _).mp e)
  have distinct (a) (ha : a ∈ C) : w ≠ a := fun e => disjoint_left.mp dis ha (e ▸ hw)
  have notv (a) (ha : a ∈ C) : v ≠ a := fun e => vc (e.symm ▸ ha)
  have far (x) (xh : x ∈ H) (wx : U w x) : ¬ U x c := by
    rcases (parts x).mp xh with rfl | xc | xd
    · exact miss
    · exact (apart x xc wx).elim
    exact fun e => sep c hc x xd ((sym _ _).mp e)
  -- A selected neighbour in C permits two sink moves, giving a geodesic of length three.
  have excluded (a) (ha : a ∈ C) (va : U v a) : a ∉ S := by
    intro sa
    have ac : a ≠ c := fun e => miss (e ▸ va)
    obtain ⟨G,sg,keep,into,gen⟩ := move_selected sym st g sa (ch ha)
    have old := score_bound G _ gen
    have := card_erase_add_one sa
    have hg : H.card ≤ score G := by omega
    have wv' := (keep w v (distinct a ha) (notv a ha)).mp wv
    have va' := into v va
    obtain ⟨T,gt,bt,pt⟩ := large_selection missing sg hg
    have ct := force_fourth sg gt pt wh (ch hc) wv' va' (apart a ha)
      (distinct c hc) (notv c hc) ac
    obtain ⟨J,sj,same,last,gen'⟩ := move_selected sym sg gt ct (ch hc)
    have next := score_bound J _ gen'
    have := card_erase_add_one ct
    exact no_chain missing sj (by omega) wh
      ((same w v (distinct c hc) (notv c hc)).mp wv') ((same v a (notv c hc) ac).mp va')
      (last a (cl a ha c hc ac)) (apart a ha) miss (distinct c hc) (apart c hc) far
  -- The only neighbour u of v in C is omitted. Reverse u → v.
  obtain ⟨u,hu,vu⟩ := adj
  have uh := ch hu
  have us := excluded u hu vu
  have vs := (pair v hv u uh (notv u hu)).resolve_right us
  have uniq (a) (ha : a ∈ C) (va : U v a) : a = u := by
    by_contra ne
    exact excluded a ha va ((pair a (ch ha) u uh ne).resolve_right us)
  have uv := ((st.o v u).2.2 vu).resolve_left (sinkE u)
  let G := Flip.reverse E u v
  have sg : Bip.State U H G := by
    refine same_cut st (Flip.orients st.o sym uv) ?_
    intro x y yh
    have yu : y ≠ u := fun e => yh (e.symm ▸ uh)
    have yv : y ≠ v := fun e => yh (e.symm ▸ hv)
    exact ⟨fun e => .inl ⟨e,.inr yv⟩, fun h => h.elim And.left (fun k => (yu k.2).elim)⟩
  -- Transitivity and uniqueness force all arcs out of u within C.
  have send (a) (ha : a ∈ C) (ua : u ≠ a) : G u a := by
    have edge : E u a := by
      refine ((st.o u a).2.2 (cl u hu a ha ua)).resolve_right ?_
      intro au
      have av := tr a (ch ha) u uh v hv
        ((inner a (ch ha) u uh).mp au) ((inner u uh v hv).mp uv)
      exact ua (uniq a ha ((sym _ _).mp ((of' _ _).1 av))).symm
    exact .inl ⟨edge,.inr (notv a ha).symm⟩
  have stay {a b : V} (ha : a ∈ C) (ab : G a b) : b ∈ C := by
    rcases (parts b).mp (sg.closed (ch ha) ab) with rfl | h | h
    · have eq := uniq a ha ((sym _ _).mp ((sg.o _ _).1 ab))
      exact ((sg.o _ _).2.1 ab (show G b a from .inr ⟨rfl,eq⟩)).elim
    · exact h
    exact (sep a ha b h ((sg.o _ _).1 ab)).elim
  have reach (b : V) (k : ℕ) (walk : Walk G k u b) : b ∈ C := by
    induction k generalizing b with
    | zero => exact (show u = b from walk) ▸ hu
    | succ k ih =>
      obtain ⟨a,ua,ab⟩ := Two.last_arc walk
      exact stay (ih a ua) ab
  have gp := reverse_general sinkE g us vs (fun b k p ne => send b (reach b k p) ne)
  have bound := score_bound G _ gp
  have := card_erase_add_one vs
  have wv' : G w v := .inl ⟨wv,.inl (distinct u hu)⟩
  have vu' : G v u := .inr ⟨rfl,rfl⟩
  exact no_chain missing sg (by omega) wh wv' vu'
    (send c hc (fun e => miss (e ▸ vu))) (apart u hu) miss (distinct c hc) (apart c hc) far

/-- A sink joining two cliques, with at least one missing adjacency
to the first clique. The complementary path may be empty. -/
theorem two_cliques {V : Type*} [Fintype V] [DecidableEq V]
    {U : Arcs V} {H C D : Finset V} {v c w : V}
    (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (path : HasPath U (univ \ H)) (hv : v ∈ H)
    (parts : ∀ x, x ∈ H ↔ x = v ∨ x ∈ C ∨ x ∈ D)
    (vc : v ∉ C) (_vd : v ∉ D) (dis : Disjoint C D)
    (cl : ∀ a ∈ C, ∀ b ∈ C, a ≠ b → U a b)
    (dl : ∀ a ∈ D, ∀ b ∈ D, a ≠ b → U a b)
    (sep : ∀ a ∈ C, ∀ b ∈ D, ¬ U a b)
    (hc : c ∈ C) (miss : ¬ U v c) (adj : ∃ u ∈ C, U v u)
    (hw : w ∈ D) (vw : U v w) : ∃ E, Orients U E ∧ score E = H.card := by
  exact cluster_cliques sym loopless path hv parts vc _vd dis cl
    (fun a ha _ _ b hb _ _ => dl a ha b hb) sep hc miss adj hw vw

end GPInterval.Rank
