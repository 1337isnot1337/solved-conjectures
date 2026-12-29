import GPCycleTransit

/-!
# Selecting signed classes in cycles with copies

Select all sources and sinks, together with one sign of transit copies.
A shortest walk with an internal selected copy cannot have another
selected copy of this position at either endpoint.
-/

namespace GPInterval.Copies.Cycle
open Finset

variable {V : Type*} {m : ℕ} {D : Arcs V} {x y z : V}

/-- Look at the arcs next to the middle vertex and at the two ends
of a shortest walk. Jumping straight from x to the successor of y,
or from the predecessor of y to z, would shorten it. -/
private theorem no_bypass (xy : x ≠ y) (yz : y ≠ z) (bet : Between D x y z) :
    ∃ p q r s, D x p ∧ D q y ∧ D y r ∧ D s z ∧ ¬ D x r ∧ ¬ D q z := by
  obtain ⟨i,j,left,right,short⟩ := bet
  cases i with
  | zero => exact (xy left).elim
  | succ i =>
    cases j with
    | zero => exact (yz right).elim
    | succ j =>
      obtain ⟨q,h,qy⟩ := Two.last_arc left
      obtain ⟨s,_,sz⟩ := Two.last_arc right
      obtain ⟨p,xp,_⟩ := left
      obtain ⟨r,yr,t⟩ := right
      exact ⟨p,q,r,s,xp,qy,yr,sz,
        fun a => short (j+1) (by omega) ⟨r,a,t⟩,
        fun a => short (i+1) (by omega) (Two.append h (show Walk D 1 q z from ⟨z,a,rfl⟩))⟩

variable (C : Cycle V m) {i : ℕ} {s : Bool}

/-- The two singleton neighbours of an enlarged position fix the exit
of any transit copy once its sign is specified. -/
private theorem signed_exit (o : Orients C.graph D) (big : ¬ C.Single i)
    {p q : V} (hx : C.Signed D i s x) (xp : D x p) (qx : D q x) :
    p = if s then C.rep (post m i) else C.rep (prev m i) := by
  obtain ⟨xi, notOpp⟩ := hx
  have big' : ¬ C.Single (C.pos x) := xi.symm ▸ big
  have hp := (C.neighbors big' ((o x p).1 xp)).symm
  have hq := (C.neighbors big' ((C.sym q x).mp ((o q x).1 qx))).symm
  rw [xi] at hp hq
  have ne : p ≠ q := fun eq => (o x p).2.1 xp (eq.symm ▸ qx)
  unfold Transit at notOpp
  rw [xi] at notOpp
  cases s
  · refine hp.resolve_left fun e => ?_
    have w := hq.resolve_left fun h => ne (e.trans h.symm)
    exact notOpp ⟨w ▸ qx,e ▸ xp⟩
  · refine hp.resolve_right fun e => ?_
    have w := hq.resolve_right fun h => ne (e.trans h.symm)
    exact notOpp ⟨w ▸ qx,e ▸ xp⟩

/-- Consecutive appearances of a position at an endpoint and internally
on a shortest path would force opposite signs. -/
private theorem incompatible (o : Orients C.graph D)
    {p q r : V} (hx : C.Signed D i s x) (hy : C.Signed D i s y) (xy : x ≠ y)
    (xp : D x p) (rx : D r x) (yr : D y r) (qy : D q y) : False := by
  have big : ¬ C.Single i := fun h => xy ((h x hx.1).trans (h y hy.1).symm)
  have ep := C.signed_exit o big hx xp rx
  have er := C.signed_exit o big hy yr qy
  exact (o x r).2.1 ((ep.trans er.symm) ▸ xp) rx

private theorem signed_ends (o : Orients C.graph D) (xy : x ≠ y) (yz : y ≠ z)
    (hy : C.Signed D i s y) (bet : Between D x y z) :
    ¬ C.Signed D i s x ∧ ¬ C.Signed D i s z := by
  obtain ⟨p,q,r,t,xp,qy,yr,tz,nxr,nqz⟩ := no_bypass xy yz bet
  constructor
  · intro hx
    have adj : C.graph x r := by
      unfold graph
      rw [hx.1,← hy.1]
      exact (o _ _).1 yr
    exact C.incompatible o hx hy xy xp (((o x r).2.2 adj).resolve_left nxr) yr qy
  intro hz
  have adj : C.graph q z := by
    unfold graph
    rw [hz.1,← hy.1]
    exact (o _ _).1 qy
  exact C.incompatible o hy hz yz yr qy (((o q z).2.2 adj).resolve_left nqz) tz

/-- The first and last arcs at a split position can be linked through
one of its two transit signs. -/
private theorem split_short (o : Orients C.graph D) (sp : C.Split D i)
    (xi : C.pos x = i) (zi : C.pos z = i) (ne : x ≠ z)
    {p q : V} (xp : D x p) (qz : D q z) : Walk D 2 x z ∨ Walk D 4 x z := by
  have big : ¬ C.Single i := fun h => ne ((h x xi).trans (h z zi).symm)
  have hp := C.neighbors (xi.symm ▸ big) ((o x p).1 xp)
  have hq := C.neighbors (zi.symm ▸ big) ((C.sym q z).mp ((o q z).1 qz))
  rw [xi] at hp
  rw [zi] at hq
  obtain ⟨u,hu,tu⟩ := sp true
  obtain ⟨v,hv,tv⟩ := sp false
  simp only [Transit,hu,hv,Bool.false_eq_true,↓reduceIte] at tu tv
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl
  · exact .inl ⟨_,xp,z,qz,rfl⟩
  · exact .inr ⟨_,xp,u,tu.1,_,tu.2,z,qz,rfl⟩
  · exact .inr ⟨_,xp,v,tv.1,_,tv.2,z,qz,rfl⟩
  exact .inl ⟨_,xp,z,qz,rfl⟩

private theorem away_length (o : Orients C.graph D) (far : Apart m (C.pos x) (C.pos y))
    {k : ℕ} (w : Walk D k x y) : 2 ≤ k := by
  by_contra! low
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · exact far.1 (congrArg C.pos w)
  have adj := (o x y).1 (by simpa [Walk] using w)
  exact adj.elim far.2.1 far.2.2

/-- At a split position a shortest walk through a non-neighbour would
have length four, with the two singleton neighbours in positions one
and three. Those neighbours have no other common position. -/
private theorem split_avoids (hm : 5 ≤ m) (o : Orients C.graph D) (sp : C.Split D i)
    (xi : C.pos x = i) (zi : C.pos z = i) (ne : x ≠ z)
    (far : Apart m i (C.pos y)) : ¬ Between D x y z := by
  intro bet
  have xy : x ≠ y := fun e => far.1 (xi.symm.trans (congrArg C.pos e))
  have yz : y ≠ z := fun e => far.1 (zi.symm.trans (congrArg C.pos e.symm))
  obtain ⟨u,_,_,v,xu,_,_,vz,_⟩ := no_bypass xy yz bet
  obtain ⟨k,n,first,last,short⟩ := bet
  have hk := C.away_length o (xi.symm ▸ far) first
  have hn := C.away_length o (by rw [zi]; exact ⟨far.1.symm,far.2.2,far.2.1⟩) last
  have bound : k+n ≤ 4 := by
    by_contra! big
    exact (C.split_short o sp xi zi ne xu vz).elim (short 2 (by omega)) (short 4 big)
  rw [show k = 2 by omega] at first
  rw [show n = 2 by omega] at last
  obtain ⟨p,xp,t,pt,ty⟩ := first
  obtain ⟨q,yq,w,qw,wz⟩ := last
  have py : D p y := (show t = y from ty) ▸ pt
  have qz : D q z := (show w = z from wz) ▸ qw
  have axp := (o _ _).1 xp
  have aqx : C.graph q x := by rw [graph,xi,← zi]; exact (o _ _).1 qz
  have eq := C.common_position hm axp ((o _ _).1 py) ((o _ _).1 yq) aqx
    (fun e => far.1 (xi.symm.trans e))
  have big : ¬ C.Single (C.pos x) := by
    rw [xi]
    exact fun h => ne ((h x xi).trans (h z zi).symm)
  have one : C.Single (C.pos p) := by
    rcases axp with f | b
    · exact (C.sparse _ (C.lt x) _ (C.lt p) f).resolve_left big
    exact (C.sparse _ (C.lt p) _ (C.lt x) b).resolve_right big
  have pq := (one p rfl).trans (one q eq.symm).symm
  exact (o p y).2.1 py (pq.symm ▸ yq)

private theorem apart_big {j : ℕ} (hi : i < m) (hj : j < m)
    (bi : ¬ C.Single i) (bj : ¬ C.Single j) (ne : i ≠ j) : Apart m i j :=
  ⟨ne, fun e => (C.sparse _ hi _ hj e).elim bi bj, fun e => (C.sparse _ hj _ hi e).elim bj bi⟩

variable [Fintype V]

/-- All extremes and the copies of a prescribed sign can be selected together. -/
theorem chosen_general (D : Arcs V) (o : Orients C.graph D) {i : ℕ} (_hi : i < m)
    (_big : ¬ C.Single i) (s : Bool) : General D (C.chosen D i s) := by
  intro a ha b hb c _ ab bc _ bet
  exact (C.signed_ends o ab bc ((C.mem_chosen ..).mp hb) bet).1 ((C.mem_chosen ..).mp ha)

variable [DecidableEq V]

/-- At a split position, add an arbitrary vertex outside that position
and its two neighbours. -/
theorem chosen_one (D : Arcs V) (o : Orients C.graph D) (hm : 5 ≤ m) {i : ℕ} (_hi : i < m)
    (_big : ¬ C.Single i) (sp : C.Split D i) (s : Bool) (z : V) (away : Apart m i (C.pos z)) :
    General D (insert z (C.chosen D i s)) := by
  intro a ha b hb c hc ab bc ac bet
  simp only [mem_insert,mem_chosen] at ha hb hc
  rcases hb with rfl | hb
  · exact C.split_avoids hm o sp (ha.resolve_left ab).1 (hc.resolve_left bc.symm).1 ac away bet
  obtain ⟨left,right⟩ := C.signed_ends o ab bc hb bet
  exact ac ((ha.resolve_right left).trans (hc.resolve_right right).symm)

/-- For the union of two signed classes it remains only to rule out
a selected middle at the first position between two copies of the second. -/
private theorem chosen_union (o : Orients C.graph D) (hm : 5 ≤ m) {j : ℕ}
    (apart : Apart m i j) (sp : C.Split D i) (s t : Bool)
    (outside : ∀ {x y z : V}, C.pos x = j → C.Signed D i s y → C.pos z = j →
      x ≠ z → ¬ Between D x y z) :
    General D (C.chosen D i s ∪ C.chosen D j t) := by
  intro a ha b hb c hc ab bc ac bet
  simp only [mem_union,mem_chosen] at ha hb hc
  rcases hb with hb | hb
  · obtain ⟨left,right⟩ := C.signed_ends o ab bc hb bet
    exact outside (ha.resolve_left left).1 hb (hc.resolve_left right).1 ac bet
  obtain ⟨left,right⟩ := C.signed_ends o ab bc hb bet
  have away : Apart m i (C.pos b) := by rw [hb.1]; exact apart
  exact C.split_avoids hm o sp (ha.resolve_right left).1 (hc.resolve_right right).1 ac away bet

/-- At two split positions the signs can be chosen independently. -/
theorem chosen_two (D : Arcs V) (o : Orients C.graph D) (hm : 5 ≤ m) {i j : ℕ}
    (hi : i < m) (hj : j < m) (bi : ¬ C.Single i) (bj : ¬ C.Single j) (ne : i ≠ j)
    (si : C.Split D i) (sj : C.Split D j) (s t : Bool) :
    General D (C.chosen D i s ∪ C.chosen D j t) := by
  have apart := C.apart_big hi hj bi bj ne
  apply C.chosen_union o hm apart si s t
  intro a b c aj hb cj ac
  exact C.split_avoids hm o sj aj cj ac (by rw [hb.1]; exact ⟨ne.symm,apart.2.2,apart.2.1⟩)

/-- At an unsplit position we can select the entire fibre. A shortest
walk between two of its vertices can only traverse the split position
in a fixed direction, so choose the opposite sign there. -/
theorem chosen_full (D : Arcs V) (o : Orients C.graph D) (hm : 5 ≤ m) {i j : ℕ}
    (hi : i < m) (hj : j < m) (bi : ¬ C.Single i) (bj : ¬ C.Single j) (ne : i ≠ j)
    (si : C.Split D i) (sj : ¬ C.Split D j) :
    ∃ s : Bool, General D (C.chosen D i s ∪ C.fiber j) := by
  have apart := C.apart_big hi hj bi bj ne
  obtain ⟨t,route⟩ := C.unsplit_middle o hm hi hj bi bj apart sj
  obtain ⟨u,missing⟩ := not_forall.mp sj
  have full : C.fiber j = C.chosen D j (!u) := by
    ext v
    rw [C.mem_fiber,C.mem_chosen,Signed,Bool.not_not]
    exact ⟨fun h => ⟨h,fun tr => missing ⟨v,h,tr⟩⟩,And.left⟩
  refine ⟨!t, ?_⟩
  rw [full]
  apply C.chosen_union o hm apart si
  intro a b c aj hb cj ac bet
  exact hb.2 (by simpa using route aj hb.1 cj ac bet)

end GPInterval.Copies.Cycle

/-! # Lower bounds and equality for two enlarged cycle positions

The two sign choices at a position cover its entire fibre. A source
or sink contributes to both choices. Below the usual bound, the four
pairwise score inequalities must all be equalities, so the choices at
each position are disjoint and have the same size.
-/

namespace GPInterval.Copies.Cycle
open Finset Two

variable {V : Type*} {m : ℕ} (C : Cycle V m) {D : Arcs V}

private theorem counts {M L s : ℕ} {a b : Bool → ℕ}
    (ma : M ≤ a true + a false) (lb : L ≤ b true + b false)
    (pairs : ∀ p q, a p + b q ≤ s) (low : s < min M ((M+L+2)/2)) :
    L < M ∧ M%2 = 0 ∧ L%2 = 0 ∧ 2*s = M+L ∧
      (∀ p, 2*a p = M) ∧ (∀ q, 2*b q = L) := by
  have tt := pairs true true
  have tf := pairs true false
  have ft := pairs false true
  have ff := pairs false false
  refine ⟨by omega, by omega, by omega, by omega, ?_, ?_⟩
  all_goals
    intro p
    cases p <;> omega

variable [Fintype V]

private theorem chosen_counts (o : Orients C.graph D) (i : ℕ) (p : Bool) :
    C.size i ≤ (C.chosen D i p).card + (C.chosen D i (!p)).card ∧
    ((C.chosen D i p).card + (C.chosen D i (!p)).card = C.size i →
      ∀ x, C.Signed D i p x → C.Transit D x p) := by
  classical
  have both : C.chosen D i p ∪ C.chosen D i (!p) = C.fiber i := by
    ext x
    simp only [mem_union, mem_chosen, Signed, Bool.not_not, mem_fiber]
    refine ⟨fun h => h.elim And.left And.left, fun hx => ?_⟩
    by_cases h : C.Transit D x p
    · exact Or.inl ⟨hx, C.sign_unique o h⟩
    exact Or.inr ⟨hx, h⟩
  have h := card_union_add_card_inter (C.chosen D i p) (C.chosen D i (!p))
  rw [both] at h
  unfold size
  refine ⟨by omega, ?_⟩
  intro eq x hx
  by_contra hn
  have mem : x ∈ C.chosen D i p ∩ C.chosen D i (!p) := by
    refine mem_inter.mpr ⟨(C.mem_chosen ..).mpr hx, (C.mem_chosen ..).mpr ⟨hx.1, ?_⟩⟩
    simpa only [Bool.not_not] using hn
  have := card_pos.mpr ⟨x,mem⟩
  omega

private theorem whole {i : ℕ} (one : ¬ C.Split D i) :
    ∃ p, C.chosen D i p = C.fiber i := by
  unfold Split at one
  obtain ⟨p,h⟩ := not_forall.mp one
  refine ⟨!p, ?_⟩
  ext x
  simp only [mem_chosen, Signed, Bool.not_not, mem_fiber]
  exact ⟨And.left, fun hx => ⟨hx, fun hp => h ⟨x,hx,hp⟩⟩⟩

omit [Fintype V] in
private theorem split_enlarged (o : Orients C.graph D) {i : ℕ} (sp : C.Split D i) :
    ¬ C.Single i := by
  intro h
  obtain ⟨x,hx,tx⟩ := sp true
  obtain ⟨y,hy,ty⟩ := sp false
  obtain rfl : x = y := (h x hx).trans (h y hy).symm
  exact C.sign_unique o tx ty

private theorem single_size_le {i : ℕ} (one : C.Single i) : C.size i ≤ 1 := by
  have sub : C.fiber i ⊆ {C.rep i} :=
    fun x hx => mem_singleton.mpr (one x (C.mem_fiber.mp hx))
  exact (card_le_card sub).trans (card_singleton _).le

private theorem disjoint_chosen {i j : ℕ} (ij : i ≠ j) (p : Bool)
    {T : Finset V} (sub : ∀ x ∈ T, C.pos x = j) : Disjoint (C.chosen D i p) T := by
  refine disjoint_left.mpr fun x hx xt => ij ?_
  exact ((C.mem_chosen ..).mp hx).1.symm.trans (sub x xt)

variable [DecidableEq V]

/-- If a maximum set consists of two parts and a new point can be
adjoined to each part separately, every obstruction uses both parts. -/
private theorem cross_col {A B : Finset V} {z : V} (maximal : (A ∪ B).card = score D)
    (ab : General D (A ∪ B)) (fresh : z ∉ A ∪ B)
    (ga : General D (insert z A)) (gb : General D (insert z B)) :
    ∃ x ∈ A, ∃ y ∈ B, Col D x y z := by
  by_contra! no
  have gen : General D (insert z (A ∪ B)) := by
    intro x hx y hy w hw xy yw xw bet
    simp only [mem_insert, mem_union] at hx hy hw
    simp only [General, mem_insert, mem_union] at ab ga gb
    unfold Col at no
    grind
  have more := score_bound D _ gen
  rw [card_insert_of_notMem fresh, maximal] at more
  omega

/-- A split position can be supplemented by a vertex two positions ahead. -/
private theorem one_more (hm : 5 ≤ m) (o : Orients C.graph D) {i : ℕ} (hi : i < m)
    (sp : C.Split D i) (p : Bool) : (C.chosen D i p).card + 1 ≤ score D := by
  let t := if i+2 < m then i+2 else i+2-m
  have ht : t < m := by
    unfold t
    split <;> omega
  have away : Apart m i (C.pos (C.rep t)) := by
    rw [C.at_rep t ht]
    unfold Apart Next t
    split <;> omega
  have fresh : C.rep t ∉ C.chosen D i p :=
    fun h => away.1 ((C.mem_chosen ..).mp h).1.symm
  have h := score_bound D _ (C.chosen_one D o hm hi (C.split_enlarged o sp) sp p _ away)
  rwa [card_insert_of_notMem fresh] at h

/-- This estimate also handles a singleton second position. In that case
one may choose any vertex two positions ahead of the first position. -/
private theorem add_unsplit (hm : 5 ≤ m) (o : Orients C.graph D) {i j : ℕ}
    (hi : i < m) (hj : j < m) (ij : i ≠ j) (si : C.Split D i) (sj : ¬ C.Split D j) :
    ∃ p, (C.chosen D i p).card + C.size j ≤ score D := by
  by_cases bj : C.Single j
  · exact ⟨true, (Nat.add_le_add_left (C.single_size_le bj) _).trans (C.one_more hm o hi si _)⟩
  obtain ⟨p,gen⟩ := C.chosen_full D o hm hi hj (C.split_enlarged o si) bj ij si sj
  have h := score_bound D _ gen
  have dis : Disjoint (C.chosen D i p) (C.fiber j) :=
    C.disjoint_chosen ij p fun _ hx => C.mem_fiber.mp hx
  rw [card_union_of_disjoint dis] at h
  exact ⟨p,h⟩

/-- Both leading positions must split if the proposed bound fails. -/
private theorem must_split {i j k : ℕ} (hm : 5 ≤ m) (o : Orients C.graph D)
    (top : C.Top i j k) (low : score D < min (C.size i) ((C.size i + C.size j + 2)/2)) :
    C.Split D i ∧ C.Split D j := by
  have si : C.Split D i := by
    by_contra one
    have big : ¬ C.Single i := by
      intro h
      have := C.single_size_le h
      have := C.two_le D
      omega
    obtain ⟨p,eq⟩ := C.whole one
    have h := score_bound D _ (C.chosen_general D o top.hi big p)
    rw [eq] at h
    exact (lt_min_iff.mp low).1.not_ge h
  refine ⟨si, ?_⟩
  by_contra one
  obtain ⟨p,h⟩ := C.add_unsplit hm o top.hi top.hj top.ij si one
  have := C.one_more hm o top.hi si (!p)
  have := (C.chosen_counts o i p).1
  omega

/-- Below the ordinary upper construction, both leading positions have
even size and consist entirely of two equal transit classes. Their sizes
determine the score, and every signed pair of classes is maximal. A third
unsplit position contributes at most half the size of the second. -/
theorem saturated {i j k : ℕ} (hm : 5 ≤ m) (o : Orients C.graph D)
    (top : C.Top i j k) (low : score D < min (C.size i) ((C.size i + C.size j + 2)/2)) :
    C.Split D i ∧ C.Split D j ∧ C.size j < C.size i ∧ C.size i % 2 = 0 ∧
    C.size j % 2 = 0 ∧ 2 * score D = C.size i + C.size j ∧
    (∀ p, 2 * (C.chosen D i p).card = C.size i ∧ ∀ x, C.Signed D i p x → C.Transit D x p) ∧
    (∀ q, 2 * (C.chosen D j q).card = C.size j ∧ ∀ y, C.Signed D j q y → C.Transit D y q) ∧
    (¬ C.Split D k → 2 * C.size k ≤ C.size j) ∧
    (∀ p q z, Apart m i (C.pos z) → Apart m j (C.pos z) →
      ∃ x y, C.Signed D i p x ∧ C.Signed D j q y ∧ Col D x y z) := by
  obtain ⟨si,sj⟩ := C.must_split hm o top low
  have bi := C.split_enlarged o si
  have bj := C.split_enlarged o sj
  have gen := C.chosen_two D o hm top.hi top.hj bi bj top.ij si sj
  have card (p q : Bool) : (C.chosen D i p ∪ C.chosen D j q).card =
      (C.chosen D i p).card + (C.chosen D j q).card :=
    card_union_of_disjoint (C.disjoint_chosen top.ij p fun _ h => ((C.mem_chosen ..).mp h).1)
  have pairs (p q : Bool) : (C.chosen D i p).card + (C.chosen D j q).card ≤ score D := by
    rw [← card p q]
    exact score_bound D _ (gen p q)
  obtain ⟨gt,ei,ej,exactScore,ci,cj⟩ := counts
    (a := fun p => (C.chosen D i p).card) (b := fun q => (C.chosen D j q).card)
    (C.chosen_counts o i true).1 (C.chosen_counts o j true).1 pairs low
  refine ⟨si,sj,gt,ei,ej,exactScore,?_,?_,?_,?_⟩
  · intro p
    refine ⟨ci p,(C.chosen_counts o i p).2 ?_⟩
    have := ci p
    have := ci (!p)
    omega
  · intro q
    refine ⟨cj q,(C.chosen_counts o j q).2 ?_⟩
    have := cj q
    have := cj (!q)
    omega
  · intro sk
    obtain ⟨p,h⟩ := C.add_unsplit hm o top.hi top.hk top.ik si sk
    have := ci p
    omega
  intro p q z zi zj
  have eq : (C.chosen D i p ∪ C.chosen D j q).card = score D := by
    rw [card p q]
    have := ci p
    have := cj q
    omega
  have fresh : z ∉ C.chosen D i p ∪ C.chosen D j q := by
    intro hz
    rcases mem_union.mp hz with hz | hz
    · exact zi.1 ((C.mem_chosen ..).mp hz).1.symm
    exact zj.1 ((C.mem_chosen ..).mp hz).1.symm
  obtain ⟨x,hx,y,hy,col⟩ := cross_col eq (gen p q) fresh
    (C.chosen_one D o hm top.hi bi si p z zi)
    (C.chosen_one D o hm top.hj bj sj q z zj)
  exact ⟨x,y,(C.mem_chosen ..).mp hx,(C.mem_chosen ..).mp hy,col⟩

end GPInterval.Copies.Cycle

/-! # Interchanging transit copies of the same sign -/

namespace GPInterval.Copies.Cycle
open Two

variable {V : Type*} {m : ℕ} (C : Cycle V m) {D : Arcs V}

/-- Two distinct copies of the same sign have identical incoming and outgoing arcs. -/
private theorem arcs_twin (o : Orients C.graph D) {x x' : V} {p : Bool}
    (same : C.pos x' = C.pos x) (tx : C.Transit D x p) (tx' : C.Transit D x' p) :
    (∀ v, D x v → D x' v) ∧ (∀ v, D v x → D v x') := by
  by_cases eq : x' = x
  · subst x'
    exact ⟨fun _ => id,fun _ => id⟩
  have big : ¬ C.Single (C.pos x) := fun h => eq ((h x' same).trans (h x rfl).symm)
  have agree (v : V) (adj : C.graph x v) : D x v ↔ D x' v := by
    have h := C.neighbors big adj
    cases p <;> simp [Transit, same] at tx tx' <;> rcases h with rfl | rfl
    · exact iff_of_true tx.2 tx'.2
    · exact iff_of_false ((o _ _).2.1 tx.1) ((o _ _).2.1 tx'.1)
    · exact iff_of_false ((o _ _).2.1 tx.1) ((o _ _).2.1 tx'.1)
    exact iff_of_true tx.2 tx'.2
  refine ⟨fun v h => (agree v ((o _ _).1 h)).mp h, ?_⟩
  intro v h
  have adj := (o _ _).1 h
  have adj' : C.graph v x' := by rw [graph,same]; exact adj
  exact ((o _ _).2.2 adj').resolve_right (fun e =>
    (o _ _).2.1 h ((agree v ((C.sym _ _).mp adj)).mpr e))

/-- The transposition of two such copies preserves every directed walk length. -/
private theorem swap_col [DecidableEq V] (o : Orients C.graph D) {x x' : V} {p : Bool}
    (same : C.pos x' = C.pos x) (tx : C.Transit D x p) (tx' : C.Transit D x' p)
    {a b c : V} (col : Col D a b c) :
    Col D (Equiv.swap x x' a) (Equiv.swap x x' b) (Equiv.swap x x' c) := by
  let f := Equiv.swap x x'
  have h := C.arcs_twin o same tx tx'
  have g := C.arcs_twin o same.symm tx' tx
  have keep (P : V → Prop) (a : P x → P x') (b : P x' → P x) (v : V) (pv : P v) : P (f v) := by
    unfold f
    rw [Equiv.swap_apply_def]
    split
    · subst v
      exact a pv
    split
    · subst v
      exact b pv
    exact pv
  have arc (v w : V) (vw : D v w) : D (f v) (f w) :=
    keep (D (f v)) (h.2 _) (g.2 _) w (keep (fun u => D u w) (h.1 _) (g.1 _) v vw)
  have map (n : ℕ) (v w : V) : Walk D n v w → Walk D n (f v) (f w) := by
    induction n generalizing v with
    | zero => exact congrArg f
    | succ n ih =>
      rintro ⟨u,vu,uw⟩
      exact ⟨f u,arc v u vu,ih u uw⟩
  have walks (n : ℕ) (v w : V) : Walk D n (f v) (f w) ↔ Walk D n v w :=
    ⟨fun h => by simpa only [f, Equiv.swap_apply_self] using map n _ _ h, map n v w⟩
  change Col D (f a) (f b) (f c)
  simpa only [Col,Between,walks] using col

/-- Collinearity with one transit copy from each of two positions implies
collinearity for every pair of the same respective signs. -/
theorem col_twin (o : Orients C.graph D) {x y z x' y' : V} {p q : Bool}
    (a : Apart m (C.pos x) (C.pos y)) (b : Apart m (C.pos x) (C.pos z))
    (c : Apart m (C.pos y) (C.pos z)) (px : C.pos x' = C.pos x) (py : C.pos y' = C.pos y)
    (tx : C.Transit D x p) (ty : C.Transit D y q)
    (tx' : C.Transit D x' p) (ty' : C.Transit D y' q) (col : Col D x y z) : Col D x' y' z := by
  classical
  have keep {u u' w : V} (same : C.pos u' = C.pos u) (ne : C.pos u ≠ C.pos w) :
      Equiv.swap u u' w = w :=
    Equiv.swap_apply_of_ne_of_ne (ne_of_apply_ne C.pos ne.symm)
      (ne_of_apply_ne C.pos (fun eq => ne (same.symm.trans eq.symm)))
  have first := C.swap_col o px tx tx' col
  rw [Equiv.swap_apply_left, keep px a.1, keep px b.1] at first
  have second := C.swap_col o py ty ty' first
  rwa [keep py (show C.pos y ≠ C.pos x' by rw [px]; exact a.1.symm),
    Equiv.swap_apply_left, keep py c.1] at second

end GPInterval.Copies.Cycle
