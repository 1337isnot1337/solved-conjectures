import GPSplitDefs
import GPSplitScore
import GPScatteredJoin

/-!
# Two selections with a fixed sink

A sink incompatible with every pair orders the vertices by
betweenness on geodesics to the sink. Hence the side has score at
most two. In this case a contact is a Hamilton endpoint.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [DecidableEq V] {U E : Arcs V} {A B : Finset V} {a b : V}

omit [DecidableEq V] in
private theorem sink_chain {D : Arcs V} {x y z : V}
    (xy : Between D x y a) (yz : Between D y z a) : Between D x y z := by
  obtain ⟨i,j,p,q,xp⟩ := Two.geo_between xy
  obtain ⟨k,l,r,s,yp⟩ := Two.geo_between yz
  have := Two.geo_unique q yp
  exact ⟨i,k,p.1,r.1,fun m lt w => xp.2 (m+l) (by omega) (Two.append w s.1)⟩

private theorem sink_aligned (out : a ∉ B) (low : sinkScore U E B a < 2)
    {x y : V} (hx : x ∈ B) (hy : y ∈ B) (xy : x ≠ y) :
    Between (sideWithSink U E B a) x y a ∨ Between (sideWithSink U E B a) y x a := by
  let F := sideWithSink U E B a
  have inside {u v : V} {n : ℕ} (ne : u ≠ v) (walk : Walk F n u v) : u ∈ B := by
    cases n with
    | zero => exact (ne walk).elim
    | succ _ =>
      obtain ⟨_,edge,_⟩ := walk
      exact edge.elim (fun h => h.2.1) (fun h => h.1)
  by_contra bad
  have gen : General F (insert a {x,y}) := by
    rintro u hu v hv w hw uv vw uw bet
    obtain ⟨_,_,p,q,_⟩ := Two.geo_between bet
    have ua := ne_of_mem_of_not_mem (inside uv p.1) out
    have va := ne_of_mem_of_not_mem (inside vw q.1) out
    change ¬ (Between F x y a ∨ Between F y x a) at bad
    simp only [mem_insert,mem_singleton] at hu hv hw
    grind
  have sub : ({x,y} : Finset V) ⊆ B := insert_subset hx (singleton_subset_iff.mpr hy)
  exact low.not_ge ((card_pair xy).symm.trans_le (sinkScore_bound U E B a _ sub gen))

variable [Fintype V]

/-- In a general position triple at least one pair can be selected with
the sink. Otherwise two of the comparisons form a chain. -/
theorem split_three (cut : SplitCut U A B a b) (_e : Orients U E)
    (big : 3 ≤ scoreOn E B) : 2 ≤ sinkScore U E B a := by
  by_contra! low
  obtain ⟨S,sub,g,size⟩ := scoreOn_max E B
  have out := disjoint_left.mp cut.dis cut.ha
  have h := (module_sink_general (U := U) out sub).mpr g
  obtain ⟨x,y,z,hx,hy,hz,xy,xz,yz⟩ := two_lt_card_iff.mp (show 2 < S.card by omega)
  have step {u v w : V} (hu : u ∈ S) (hv : v ∈ S) (hw : w ∈ S)
      (uv : u ≠ v) (vw : v ≠ w) (uw : u ≠ w)
      (p : Between (sideWithSink U E B a) u v a)
      (q : Between (sideWithSink U E B a) v w a) : False :=
    h u hu v hv w hw uv vw uw (sink_chain p q)
  have first := sink_aligned out low (sub hx) (sub hy) xy
  have second := sink_aligned out low (sub hy) (sub hz) yz
  have third := sink_aligned out low (sub hx) (sub hz) xz
  rcases first with p | p <;> rcases second with q | q
  · exact step hx hy hz xy yz xz p q
  · rcases third with r | r
    · exact step hx hz hy xz yz.symm xy r q
    exact step hz hx hy xz.symm xy yz.symm r p
  · rcases third with r | r
    · exact step hy hx hz xy.symm xz yz p r
    exact step hy hz hx yz xz.symm xy.symm q r
  exact step hz hy hx yz.symm xy.symm xz.symm q p

/-- In the absence of a compatible pair, a Hamilton order starts at
a contact. This is the single-sink argument of GPModuleMiddle. -/
theorem split_start (cut : SplitCut U A B a b) {D : Arcs V} (o : Orients U D)
    (two : scoreOn D A ≤ 2) (low : sinkScore U D A b ≤ 1) :
    ∃ r, PathOrder U A r ∧ ∃ v ∈ A, r v = 0 ∧ U v b := by
  have out := disjoint_right.mp cut.dis cut.hb
  let H := insert b A
  let W : Arcs ↥H := fun x y => U x y
  let F : Arcs ↥H := fun x y => sideWithSink U D A b x y
  let z : ↥H := ⟨b,mem_insert_self ..⟩
  let x : ↥H := ⟨a,mem_insert_of_mem cut.ha⟩
  have small : score F ≤ 2 := by
    rw [show score F = _ from module_sink_subtype U D out]
    omega
  have oe : Orients W F := subtype_orients cut.sym cut.loopless o out
  have edge : W z x := (cut.sym a b).mp cut.ab
  have sink : ∀ y, ¬ F z y := by
    intro y
    simp [F,z,sideWithSink,restricted,out]
  obtain ⟨_,order,first⟩ := extreme_geodesic_path (U := W)
    (fun u v => cut.sym u v) oe small edge (.inr sink)
  obtain ⟨s,whole,eq⟩ := module_subtype_path (U := U) order
  have zero : s b = 0 := (eq z).trans first
  have tail := drop_start whole (mem_insert_self ..) zero
  rw [erase_insert out] at tail
  obtain ⟨v,hv,sv⟩ := tail.onto 0 (card_pos.mpr ⟨a,cut.ha⟩)
  have ne : s v ≠ s b := fun e =>
    out ((whole.inj v (mem_insert_of_mem hv) b (mem_insert_self ..) e) ▸ hv)
  have bv := whole.next b (mem_insert_self ..) v (mem_insert_of_mem hv) (by omega)
  exact ⟨_,tail,v,hv,sv,(cut.sym b v).mp bv⟩

/-- A path with no endpoint at a contact can contribute two vertices
to the joint selection. -/
theorem split_pair (cut : SplitCut U A B a b) (path : HasPath U A)
    (hard : ∀ r, PathOrder U A r → ∀ x ∈ A, r x = 0 → ¬ U x b) :
    ∃ F, Orients U F ∧ scoreOn F A = 2 ∧ sinkScore U F A b = 2 := by
  obtain ⟨r,ord⟩ := path
  have big : 2 ≤ A.card := by
    have := ord.lt _ cut.ha
    have ne : r a ≠ 0 := fun first => hard _ ord _ cut.ha first cut.ab
    omega
  obtain ⟨D,o,two⟩ := dual_two cut.sym cut.loopless ord big
  have out := disjoint_right.mp cut.dis cut.hb
  refine ⟨D,o,two,le_antisymm ((sinkScore_le U D out).trans_eq two) ?_⟩
  by_contra! low
  obtain ⟨s,tail,v,hv,sv,vb⟩ := split_start cut o two.le (by omega)
  exact hard _ tail v hv sv vb

end GPInterval.Rank.Pair.Top

/-!
## Restrictions on a missing low score across a split

If no Hamilton endpoint of A is a contact, a missing score t forces
opposite conditions on the sink scores of B at t - 2 and t - 1.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
  {U E : Arcs V} {A B : Finset V} {a b : V}

/-- Make a noncontact endpoint a sink in A and the remaining path a
geodesic. The endpoint alone cannot reach the extra sink. -/
private theorem endpoint_away (cut : SplitCut U A B a b) (path : HasPath U A)
    (hard : ∀ r, PathOrder U A r → ∀ x ∈ A, r x = 0 → ¬ U x b) :
    ∃ D, Orients U D ∧ scoreOn D A ≤ 3 ∧ 1 ≤ awayScore U D A b := by
  obtain ⟨r,ord⟩ := path
  obtain ⟨y,hy,first⟩ := ord.onto 0 (card_pos.mpr ⟨a,cut.ha⟩)
  have tail := drop_start ord hy first
  obtain ⟨F,o⟩ := simple_orientation U cut.sym cut.loopless
  obtain ⟨D,d,_,rank⟩ := prepare_order U F ∅ (A.erase y) ∅ ⟨cut.sym,by simp⟩ o
    (by simp) (by simp [TransitiveOn]) _ tail
  have piece : SourcePiece D D (A.erase y) :=
    fun u v hv => ⟨fun edge => ⟨(rank.step u v hv edge).1,edge⟩,And.right⟩
  refine ⟨D,d,?_,?_⟩
  · have dis : Disjoint (A.erase y) {y} := by simp
    have bound := (join_bounds (F := D) dis piece (fun _ _ _ _ => Iff.rfl)).2.2
    rw [union_comm,singleton_union,insert_erase hy] at bound
    have small := path_score_le tail rank
    obtain ⟨S,sub,_,size⟩ := scoreOn_max D {y}
    have one := card_le_card sub
    rw [card_singleton] at one
    omega
  have no : Away U D A b {y} := by
    intro x hx n walk
    obtain rfl := mem_singleton.mp hx
    cases n with
    | zero => exact ne_of_mem_of_not_mem hy (disjoint_right.mp cut.dis cut.hb) walk
    | succ _ =>
      obtain ⟨v,edge,_⟩ := walk
      rcases edge with ⟨edge,_,hv⟩ | ⟨_,_,touch⟩
      · have ne : v ≠ x := by
          rintro rfl
          exact cut.loopless _ ((d _ _).1 edge)
        exact notMem_erase _ _ (rank.step _ _ (mem_erase.mpr ⟨ne,hv⟩) edge).1
      exact hard r ord _ hy first touch
  simpa using awayScore_bound U D A b {y} (singleton_subset_iff.mpr hy) (by simp [General]) no

/-- If all three contributions are at most a missing value, each is
strictly smaller. Only the last two strict inequalities will be used. -/
private theorem split_strict {D : Arcs V} {t : ℕ} (cut : SplitCut U A B a b)
    (miss : Bip.Missing U t) (o : Orients U D) (e : Orients U E)
    (left : scoreOn D A + awayScore U E B a ≤ t)
    (right : awayScore U D A b + scoreOn E B ≤ t)
    (both : sinkScore U D A b + sinkScore U E B a ≤ t) :
    awayScore U D A b + scoreOn E B < t ∧ sinkScore U D A b + sinkScore U E B a < t := by
  obtain ⟨F,f,size⟩ := split_glue cut o e
  have lt := lt_of_le_of_ne (max_le (max_le left right) both) (fun h => miss F f (size.trans h))
  exact ⟨(max_lt_iff.mp (max_lt_iff.mp lt).1).2,(max_lt_iff.mp lt).2⟩

/-- For every orientation on B, a maximum selection cannot be kept
with the sink at score t - 2, and can be kept at score t - 1. -/
theorem split_reduce (cut : SplitCut U A B a b) (path : HasPath U A) (other : HasPath U B)
    (hard : ∀ r, PathOrder U A r → ∀ x ∈ A, r x = 0 → ¬ U x b)
    (t : ℕ) (lo : 4 ≤ t) (hi : t ≤ cap U B + 1) (miss : Bip.Missing U t) (e : Orients U E) :
    (scoreOn E B = t - 2 → sinkScore U E B a ≤ t - 3) ∧
      (scoreOn E B = t - 1 → sinkScore U E B a = t - 1) := by
  have out := disjoint_left.mp cut.dis cut.ha
  have off := disjoint_right.mp cut.dis cut.hb
  obtain ⟨D,o,two,pair⟩ := split_pair cut path hard
  have rd := awayScore_le U D off
  have first (G : Arcs V) (g : Orients U G) (size : scoreOn G B = t - 2) :
      awayScore U D A b ≤ 1 ∧ sinkScore U G B a ≤ t - 3 := by
    have rg := awayScore_le U G out
    have sg := sinkScore_le U G out
    have := split_strict cut miss o g (by omega) (by omega) (by omega)
    omega
  refine ⟨fun size => (first E e size).2,?_⟩
  intro high
  by_contra ne
  obtain ⟨G,g,size⟩ := module_induced cut.sym cut.loopless other (t - 2) (by omega) (by omega)
  obtain ⟨rsmall,sg⟩ := first G g size
  have re := awayScore_le U E out
  have se := sinkScore_le U E out
  have small : sinkScore U E B a ≤ t - 3 := by
    have := split_strict cut miss o e (by omega) (by omega) (by omega)
    omega
  have big := split_three cut e (by omega : 3 ≤ scoreOn E B)
  obtain ⟨P,p,pg,pos⟩ := endpoint_away cut path hard
  have rp := awayScore_le U P off
  have sp := sinkScore_le U P off
  -- Fill the balance t - r(P) with an orientation on B.
  have fill {H : Arcs V} (h : Orients U H) (eq : awayScore U P A b + scoreOn H B = t)
      (sh : sinkScore U H B a ≤ t - 3) : False := by
    have rh := awayScore_le U H out
    exact eq.not_lt (split_strict cut miss p h (by omega) eq.le (by omega)).1
  by_cases one : awayScore U P A b = 1
  · exact fill e (by omega) small
  by_cases two : awayScore U P A b = 2
  · exact fill g (by omega) sg
  obtain ⟨H,h,hsize⟩ := module_induced cut.sym cut.loopless other (t - 3) (by omega) (by omega)
  exact fill h (by omega) ((sinkScore_le U H out).trans_eq hsize)

end GPInterval.Rank.Pair.Top
