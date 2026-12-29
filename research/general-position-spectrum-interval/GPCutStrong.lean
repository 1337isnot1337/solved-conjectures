import GPMiddleReposition
import GPAnticompleteCuts

/-!
# Score two at a directed cut

In a predecessor-closed side X, distances to the head of a crossing arc
are distinct. They exceed the distances to its tail by exactly one.
As in the source argument of GPApexLeafTwo, successive distances give
a Hamilton order. Applying this on both sides gives a directed spanning
path through any prescribed crossing arc.
-/

namespace GPInterval.Rank
open Finset

variable {V : Type*} {U D : Arcs V} {X : Finset V} {x y : V}

private theorem cut_entry (cut : ∀ u v, v ∈ X → D u v → u ∈ X)
    {a b : V} {n : ℕ} (hb : b ∈ X) (w : Walk D n a b) : a ∈ X := by
  induction n generalizing a with
  | zero => exact (show a = b from w) ▸ hb
  | succ n ih =>
    obtain ⟨u,e,p⟩ := w
    exact cut a u (ih p) e

variable [Fintype V]

private theorem cut_collinear (small : score D ≤ 2)
    (cut : ∀ u v, v ∈ X → D u v → u ∈ X) (hy : y ∉ X)
    {a b : V} (ha : a ∈ X) (hb : b ∈ X) (ne : a ≠ b) :
    Between D a b y ∨ Between D b a y := by
  have col := Two.score_triples D univ small a (mem_univ _) b (mem_univ _)
    y (mem_univ _) ne (ne_of_mem_of_not_mem ha hy) (ne_of_mem_of_not_mem hb hy)
  rcases col with h | ⟨_,_,_,w,_⟩ | h | ⟨_,_,_,w,_⟩ | ⟨_,_,w,_,_⟩ | ⟨_,_,w,_,_⟩
  · exact .inl h
  · exact (hy (cut_entry cut hb w)).elim
  · exact .inr h
  · exact (hy (cut_entry cut ha w)).elim
  · exact (hy (cut_entry cut ha w)).elim
  · exact (hy (cut_entry cut hb w)).elim

/-- Each point in X can reach y by a shortest walk ending with the
prescribed arc. Its prefix to x lies entirely in X. -/
private theorem cut_distances (small : score D ≤ 2)
    (cut : ∀ u v, v ∈ X → D u v → u ∈ X) (hx : x ∈ X) (hy : y ∉ X) (edge : D x y)
    (u : V) : ∃ n, u ∈ X → Two.Geo D u x n ∧ Two.Geo D u y (n+1) := by
  by_cases hu : u ∈ X
  · have one : Two.Geo D x y 1 := by
      refine ⟨⟨y, edge, rfl⟩, ?_⟩
      intro k lt w
      rw [show k = 0 by omega] at w
      exact ne_of_mem_of_not_mem hx hy w
    by_cases eq : u = x
    · subst u
      exact ⟨0, fun _ => ⟨Two.geo_zero D x, one⟩⟩
    rcases cut_collinear small cut hy hu hx eq with h | h
    · obtain ⟨m,n,ux,xy,uy⟩ := Two.geo_between h
      rw [Two.geo_unique xy one] at uy
      exact ⟨m, fun _ => ⟨ux,uy⟩⟩
    obtain ⟨m,n,xu,uy,xy⟩ := Two.geo_between h
    have := Two.geo_unique xy one
    have := Two.geo_pos xu (Ne.symm eq)
    have := Two.geo_pos uy (ne_of_mem_of_not_mem hu hy)
    omega
  exact ⟨0,fun h => (hu h).elim⟩

private theorem cut_backward_order (small : score D ≤ 2)
    (cut : ∀ u v, v ∈ X → D u v → u ∈ X) (hx : x ∈ X) (hy : y ∉ X) (edge : D x y) :
    ∃ d, PathOrder (Bip.rev D) X d ∧ d x = 0 := by
  classical
  choose d geo using cut_distances small cut hx hy edge
  have zero := Two.geo_unique (geo x hx).1 (Two.geo_zero D x)
  have lt {a b : V} (ha : a ∈ X) (hb : b ∈ X) (ne : a ≠ b)
      (h : Between D a b y) : d b < d a := by
    obtain ⟨m,n,ab,by',ay⟩ := Two.geo_between h
    have := Two.geo_unique (geo a ha).2 ay
    have := Two.geo_unique (geo b hb).2 by'
    have := Two.geo_pos ab ne
    omega
  have inj : Set.InjOn d ↑X := by
    intro a ha b hb eq
    by_contra ne
    rcases cut_collinear small cut hy ha hb ne with h | h
    · exact (lt ha hb ne h).ne eq.symm
    exact (lt hb ha (Ne.symm ne) h).ne eq
  have prev (v : V) (hv : v ∈ X) (i : ℕ) (eq : d v = i + 1) :
      ∃ u ∈ X, d u = i ∧ D v u := by
    obtain ⟨u,vu,g⟩ := Two.geo_front (show Two.Geo D v x (i+1) by
      rw [← eq]; exact (geo v hv).1)
    have hu := cut_entry cut hx g.1
    exact ⟨u,hu,Two.geo_unique (geo u hu).1 g,vu⟩
  have below (i : ℕ) (v : V) (hv : v ∈ X) (le : i ≤ d v) : ∃ u ∈ X, d u = i := by
    induction he : d v generalizing v with
    | zero => exact ⟨v,hv,by omega⟩
    | succ k ih =>
      by_cases eq : i = k+1
      · exact ⟨v,hv,he.trans eq.symm⟩
      obtain ⟨u,hu,du,_⟩ := prev v hv k he
      exact ih u hu (by omega) du
  obtain ⟨b,hb,last⟩ := exists_max_image X d ⟨x,hx⟩
  have full : X.image d = range (d b + 1) := by
    ext i
    rw [mem_image,mem_range]
    constructor
    · rintro ⟨u,hu,rfl⟩
      exact Nat.lt_succ_of_le (last u hu)
    exact fun h => below i b hb (Nat.le_of_lt_succ h)
  have size := congrArg card full
  rw [card_image_of_injOn inj,card_range] at size
  refine ⟨d,⟨?_,?_,fun _ ha _ hb => inj ha hb,?_⟩,zero⟩
  · intro u hu
    rw [size]
    exact Nat.lt_succ_of_le (last u hu)
  · exact fun i hi => below i b hb (by omega)
  intro u hu v hv step
  obtain ⟨a,ha,da,va⟩ := prev v hv _ step.symm
  exact (inj ha hu da) ▸ va

/-- In any digraph of score at most two, a side with no entering arcs
has a directed Hamilton path ending at the tail of any chosen exit. -/
theorem directed_cut_order (small : score D ≤ 2)
    (cut : ∀ u v, v ∈ X → D u v → u ∈ X) (hx : x ∈ X) (hy : y ∉ X) (edge : D x y) :
    ∃ r, PathOrder D X r ∧ r x + 1 = X.card := by
  obtain ⟨d,o,first⟩ := cut_backward_order small cut hx hy edge
  have pos := card_pos.mpr (show X.Nonempty from ⟨x,hx⟩)
  refine ⟨fun u => X.card - 1 - d u,⟨?_,?_,?_,?_⟩,by dsimp only; omega⟩
  · exact fun _ _ => by omega
  · intro i hi
    obtain ⟨u,hu,du⟩ := o.onto (X.card - 1 - i) (by omega)
    exact ⟨u,hu,by omega⟩
  · intro u hu v hv eq
    have := o.lt u hu
    have := o.lt v hv
    exact o.inj u hu v hv (by omega)
  intro u hu v hv step
  have := o.lt u hu
  have := o.lt v hv
  exact o.next v hv u hu (by omega)

/-- The paths on the two sides concatenate through the specified arc.
The rank of the head records the size of the first side. -/
theorem directed_cut_path (small : score D ≤ 2)
    (cut : ∀ u v, v ∈ X → D u v → u ∈ X) (hx : x ∈ X) (hy : y ∉ X) (edge : D x y) :
    ∃ r, PathOrder D univ r ∧ r x + 1 = r y ∧ r y = X.card := by
  classical
  obtain ⟨r,left,last⟩ := directed_cut_order small cut hx hy edge
  have low : score (Bip.rev D) ≤ 2 := by
    obtain ⟨S,g,eq⟩ := score_max (Bip.rev D)
    rw [← eq]
    exact (score_bound D S (Bip.general_rev g)).trans small
  have back : ∀ u v, v ∈ univ \ X → Bip.rev D u v → u ∈ univ \ X :=
    fun u v hv e => mem_sdiff.mpr ⟨mem_univ _,fun hu => (mem_sdiff.mp hv).2 (cut v u hu e)⟩
  have yb : y ∈ univ \ X := mem_sdiff.mpr ⟨mem_univ _,hy⟩
  have xa : x ∉ univ \ X := fun h => (mem_sdiff.mp h).2 hx
  obtain ⟨s,right,first⟩ := cut_backward_order low back yb xa edge
  obtain ⟨f,path,fr,fs⟩ := Pair.concatenate left right disjoint_sdiff (by
    intro u hu endu v hv startv
    rw [left.inj u hu x hx (Nat.succ.inj (endu.trans last.symm)),
      right.inj v hv y yb (startv.trans first.symm)]
    exact edge)
  rw [union_sdiff_of_subset (subset_univ X)] at path
  exact ⟨f,path,by rw [fr x hx,fs y yb,last,first,add_zero],by rw [fs y yb,first,add_zero]⟩

/-- In a connected graph a score-two orientation is strongly connected
or the graph has a Hamilton path. Use the set of points reaching a
fixed target to obtain the directed cut when strong connectivity fails. -/
theorem strong_or_path (o : Orients U D) (small : score D ≤ 2)
    (conn : ∀ X : Finset V, X.Nonempty → X ≠ univ → ∃ x ∈ X, ∃ y ∉ X, U x y) :
    (∀ a b, ∃ n, Walk D n a b) ∨ HasPath U univ := by
  classical
  refine or_iff_not_imp_left.mpr fun weak => ?_
  obtain ⟨a,ha⟩ := not_forall.mp weak
  obtain ⟨b,hb⟩ := not_forall.mp ha
  let X := univ.filter fun u => ∃ n, Walk D n u b
  have mem (u) : u ∈ X ↔ ∃ n, Walk D n u b := by simp [X]
  have first : X.Nonempty := ⟨b,(mem b).mpr ⟨0,rfl⟩⟩
  have proper : X ≠ univ := fun eq => hb ((mem a).mp (eq.symm ▸ mem_univ a))
  have cut (u v) (hv : v ∈ X) (uv : D u v) : u ∈ X := by
    obtain ⟨n,w⟩ := (mem v).mp hv
    exact (mem u).mpr ⟨n+1,v,uv,w⟩
  obtain ⟨x,hx,y,hy,adj⟩ := conn X first proper
  have edge := ((o x y).2.2 adj).resolve_right (fun yx => hy (cut y x hx yx))
  obtain ⟨r,path,_⟩ := directed_cut_path small cut hx hy edge
  exact ⟨r,path.lt,path.onto,path.inj,
    fun u hu v hv step => (o u v).1 (path.next u hu v hv step)⟩

/-- Equivalent connectivity hypothesis in the symmetric case. -/
theorem strong_or_path_connected (sym : ∀ u v, U u v ↔ U v u)
    (o : Orients U D) (small : score D ≤ 2) (conn : ¬ DisconnectedOn U univ) :
    (∀ a b, ∃ n, Walk D n a b) ∨ HasPath U univ := by
  classical
  apply strong_or_path o small
  intro X nonempty proper
  obtain ⟨a,ha⟩ := nonempty
  obtain ⟨b,_,hb⟩ := not_subset.mp
    (show ¬ univ ⊆ X from fun sub => proper (Subset.antisymm (subset_univ X) sub))
  by_contra missing
  apply conn
  refine ⟨↑X,a,mem_univ _,b,mem_univ _,ha,hb,?_⟩
  intro u _ v _ edge
  constructor
  · exact fun hu => by_contra fun hv => missing ⟨u,hu,v,hv,edge⟩
  exact fun hv => by_contra fun hu => missing ⟨v,hv,u,hu,(sym u v).mp edge⟩

end GPInterval.Rank
