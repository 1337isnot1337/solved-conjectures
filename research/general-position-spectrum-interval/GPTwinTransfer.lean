import GPTwinDefs

/-!
# Moving a true twin from a source to the start of a ranked path

In D the selected vertex x is a source. In E the path starts with x,
then the other clique vertices except y, then p. A new geodesic
through x either ends inside that path or uses the two attachments
on opposite sides of x. In the latter case its prefix redirected to y
and its suffix starting at x were shortest in D.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} {U D E : Arcs V} {A X S : Finset V} {x y p q a b c v w : V}
    {ρ : V → ℕ} {i j k n : ℕ}

private def Minimal (F : Arcs V) (n : ℕ) (a b : V) := ∀ k < n, ¬ Walk F k a b

private theorem Minimal.left (h : Minimal E (i+j) a c) (tail : Walk E j b c) :
    Minimal E i a b :=
  fun k hk path => h (k+j) (by omega) (Two.append path tail)

private theorem Minimal.right (h : Minimal E (i+j) a c) (start : Walk E i a b) :
    Minimal E j b c :=
  fun k hk path => h (i+k) (by omega) (Two.append start path)

variable [DecidableEq V]

private structure Move (U D E : Arcs V) (A X : Finset V) (x y p q : V) (ρ : V → ℕ) : Prop where
  sym : ∀ u v, U u v ↔ U v u
  o : Orients U D
  e : Orients U E
  ear : Ear U X p q
  xp : x ∈ X
  yp : y ∈ X
  xy : x ≠ y
  xa : x ∉ A
  ya : y ∉ A
  pa : p ∈ A
  early : ∀ z ∈ X, z ≠ x → z ≠ y → z ∈ A ∧ ρ z < ρ p
  later : q ∈ A → ρ p < ρ q
  src : ∀ z, ¬ D z x
  same : Outside D E x
  ord : PathOrder U (insert x A) ρ
  rank : Ranked E (insert x A) ρ (insert x A).card
  first : ρ x = 0

namespace Move

variable (h : Move U D E A X x y p q ρ)
include h

private theorem follow (endpt : b ∈ insert x A) (path : Walk E n a b) : a ∈ insert x A := by
  induction n generalizing a with
  | zero => exact (show a = b from path).symm ▸ endpt
  | succ n ih =>
    obtain ⟨z, az, zb⟩ := path
    exact (h.rank.step _ _ (ih zb) az).1

private theorem out (ha : a ∈ insert x A) (hb : b ∉ insert x A) (ab : U a b) : E a b :=
  ((h.e a b).2.2 ab).resolve_right fun ba => hb (h.rank.step _ _ ha ba).1

private theorem incoming (ax : E a x) : a ∈ A ∧ D a y ∧ E a y := by
  have ne : a ≠ x := by
    rintro rfl
    exact (h.e _ _).2.1 ax ax
  have inside := (h.rank.step _ _ (mem_insert_self ..) ax).1
  have ha := (mem_insert.mp inside).resolve_left ne
  have no : y ∉ insert x A := by simp [h.xy.symm, h.ya]
  have ay : U a y := by
    apply (h.sym a y).mpr
    apply (h.ear.adj y h.yp a).mpr
    exact ((h.ear.adj x h.xp a).mp ((h.sym a x).mp ((h.e _ _).1 ax))).imp_left
      fun z => ⟨z.1, fun e => h.ya (e ▸ ha)⟩
  have edge := h.out inside no ay
  exact ⟨ha, (h.same _ _ ne h.xy.symm).mpr edge, edge⟩

/-- Every old walk starting away from the source survives. -/
private theorem persist (ax : a ≠ x) (path : Walk D n a b) : Walk E n a b := by
  induction n generalizing a with
  | zero => exact path
  | succ n ih =>
    obtain ⟨u, au, ub⟩ := path
    have ux : u ≠ x := fun e => h.src a (e ▸ au)
    exact ⟨u, (h.same _ _ ax ux).mp au, ih ux ub⟩

/-- Every new walk that was unavailable before has a positive-length
prefix to x. -/
private theorem split (path : Walk E n a b) : Walk D n a b ∨
    ∃ i j, n = i+j ∧ 0 < i ∧ Walk E i a x ∧ Walk E j x b := by
  induction n generalizing a with
  | zero => exact .inl path
  | succ n ih =>
    obtain ⟨u, au, ub⟩ := path
    by_cases ux : u = x
    · subst u
      exact .inr ⟨1, n, by omega, by decide, ⟨x, au, rfl⟩, ub⟩
    have old : D a u := by
      by_cases ax : a = x
      · subst a
        exact ((h.o _ _).2.2 ((h.e _ _).1 au)).resolve_right (h.src u)
      exact (h.same _ _ ax ux).mpr au
    rcases ih ub with prior | ⟨i, j, len, pos, left, right⟩
    · exact .inl ⟨u, old, prior⟩
    exact .inr ⟨i+1, j, by omega, by omega, ⟨u, au, left⟩, right⟩

private theorem redirect (ax : a ≠ x) (path : Walk E n a x) (short : Minimal E n a x) :
    Walk D n a y := by
  cases n with
  | zero => exact (ax path).elim
  | succ n =>
    obtain ⟨u, au, ux⟩ := Two.last_arc path
    rcases h.split au with old | ⟨i, j, len, _, left, _⟩
    · exact Two.append old (show Walk D 1 u y from ⟨y, (h.incoming ux).2.1, rfl⟩)
    exact (short i (by omega) left).elim

/-- Once a walk leaves x, another visit to x would be a shortcut. -/
private theorem from_x (path : Walk E i x a) (tail : Walk E j a b)
    (short : Minimal E (i+j) x b) : Walk D i x a ∧ Walk D j a b := by
  rcases h.split path with old | ⟨u, v, len, pos, _, rest⟩
  · rcases h.split tail with prior | ⟨u, v, len, pos, _, rest⟩
    · exact ⟨old, prior⟩
    exact (short v (by omega) rest).elim
  exact (short (v+j) (by omega) (Two.append rest tail)).elim

/-- Every incoming arc starts after the first two ranks. -/
private theorem after (ax : E a x) : 1 < ρ a := by
  have ma : a ∈ insert x A := mem_insert_of_mem (h.incoming ax).1
  have mx : x ∈ insert x A := mem_insert_self ..
  have ne : ρ a ≠ ρ x := by
    intro eq
    exact h.xa (h.ord.inj a ma x mx eq ▸ (h.incoming ax).1)
  have skip : ρ x + 1 ≠ ρ a :=
    fun eq => (h.e _ _).2.1 ax (h.rank.next _ mx _ ma eq)
  have := h.first
  omega

private theorem start (hb : b ∈ A) (xb : E x b) : ρ b = 1 := by
  have mb : b ∈ insert x A := mem_insert_of_mem hb
  have ne : ρ b ≠ ρ x :=
    fun eq => h.xa (h.ord.inj b mb x (mem_insert_self ..) eq ▸ hb)
  have := (h.rank.step _ _ mb xb).2
  have := h.first
  omega

/-- An exit through a clique vertex b on the path would repeat the
predecessor of x at rank two, or allow a direct shortcut from x. -/
private theorem leave (ax : E a x) (xb : E x b) (tail : Walk E n b w)
    (short : Minimal E (n+2) a w) (outw : w ∉ insert x A) : b ∉ X := by
  intro bx
  have gap : ¬ E a b := fun ab => short (n+1) (by omega) ⟨b, ab, tail⟩
  have by' : b ≠ y := fun e => gap (e.symm ▸ (h.incoming ax).2.2)
  have ne : b ≠ x := by
    rintro rfl
    exact (h.e _ _).2.1 xb xb
  have ba := (h.early _ bx ne by').1
  have rb := h.start ba xb
  have ma : a ∈ insert x A := mem_insert_of_mem (h.incoming ax).1
  have mb : b ∈ insert x A := mem_insert_of_mem ba
  have ab : a ≠ b := by
    rintro rfl
    exact (h.e _ _).2.1 ax xb
  have ua : U b a := (h.ear.adj b bx a).mpr
    (((h.ear.adj x h.xp a).mp ((h.sym a x).mp ((h.e _ _).1 ax))).imp_left
      fun z => ⟨z.1, ab⟩)
  have := (h.rank.step _ _ ma (((h.e _ _).2.2 ua).resolve_right gap)).2
  have := h.after ax
  cases n with
  | zero => exact outw ((show b = w from tail) ▸ mb)
  | succ n =>
    obtain ⟨c, bc, rest⟩ := tail
    have cx : c ≠ x := by
      rintro rfl
      exact (h.e _ _).2.1 xb bc
    by_cases mc : c ∈ insert x A
    · have diff : ρ c ≠ ρ b := by
        intro eq
        have := h.ord.inj c mc b mb eq
        subst c
        exact (h.e _ _).2.1 bc bc
      have pos : ρ c ≠ ρ x := fun eq => cx (h.ord.inj c mc x (mem_insert_self ..) eq)
      have := h.first
      have := (h.rank.step _ _ mc bc).2
      have eq := h.ord.inj c mc a ma (by omega)
      exact short n (by omega) (eq ▸ rest)
    have uc := (h.ear.adj x h.xp c).mpr
      (((h.ear.adj b bx c).mp ((h.e _ _).1 bc)).imp_left fun z => ⟨z.1, cx⟩)
    exact short (n+2) (by omega) ⟨x, ax, c, h.out (mem_insert_self ..) mc uc, rest⟩

/-- The two neighbours of x on the walk are exactly the attachments,
and every earlier clique vertex can go directly to the second one. -/
private theorem ports (ax : E a x) (xb : E x b) (tail : Walk E n b w)
    (short : Minimal E (n+2) a w) (outw : w ∉ insert x A) :
    (∀ d, d = p ∨ d = q → d = a ∨ d = b) ∧
    ∀ d ∈ X, d ≠ x → d ≠ y → E d b := by
  have bx := h.leave ax xb tail short outw
  have ext := ((h.ear.adj x h.xp b).mp ((h.e _ _).1 xb)).resolve_left (fun e => bx e.1)
  have chord (d : V) (hd : d ∈ X) (dx : d ≠ x) (dy : d ≠ y) : E d b := by
    obtain ⟨da, dp⟩ := h.early d hd dx dy
    have ma : d ∈ insert x A := mem_insert_of_mem da
    have ub := (h.ear.adj d hd b).mpr (.inr ext)
    by_cases mb : b ∈ insert x A
    · have ba := (mem_insert.mp mb).resolve_left (fun e => bx (e.symm ▸ h.xp))
      have bp : ρ p ≤ ρ b := by
        rcases ext with rfl | rfl
        · exact le_rfl
        exact (h.later ba).le
      have ne : ρ d ≠ ρ x := fun eq => dx (h.ord.inj d ma x (mem_insert_self ..) eq)
      have := h.start ba xb
      have := h.first
      omega
    exact h.out ma mb ub
  have aa := (h.incoming ax).1
  have gap : ¬ E a b := fun ab => short (n+1) (by omega) ⟨b, ab, tail⟩
  have aa' := ((h.ear.adj x h.xp a).mp ((h.sym a x).mp ((h.e _ _).1 ax))).resolve_left
    (fun e => gap (chord a e.1 e.2 (fun ay => h.ya (ay ▸ aa))))
  have ne : a ≠ b := by
    rintro rfl
    exact (h.e _ _).2.1 ax xb
  refine ⟨?_, chord⟩
  intro d hd
  rcases aa' with rfl | rfl <;> rcases ext with e | e <;> grind

/-- After the first exit of an old walk from the clique all its arcs
survive, since none can enter the old source. -/
private theorem exit (ha : a ∈ X) (outw : w ∉ X) (walk : Walk D n a w) :
    ∃ d, (d = p ∨ d = q) ∧ ∃ k < n, Walk E k d w := by
  induction n generalizing a with
  | zero => exact (outw ((show a = w from walk) ▸ ha)).elim
  | succ n ih =>
    obtain ⟨d, ad, rest⟩ := walk
    rcases (h.ear.adj _ ha _).mp ((h.o _ _).1 ad) with hd | hd
    · obtain ⟨z, port, k, lt, tail⟩ := ih hd.1 rest
      exact ⟨z, port, k, by omega, tail⟩
    have dx : d ≠ x := fun eq => h.src a (eq ▸ ad)
    exact ⟨d, hd, n, by omega, h.persist dx rest⟩

private theorem away (vx : v ≠ x) (left : Walk E i v x) : v ≠ y := by
  have va := (mem_insert.mp (h.follow (mem_insert_self ..) left)).resolve_left vx
  exact fun eq => h.ya (eq ▸ va)

/-- Redirect the prefix to y and keep the suffix from x. A shorter
old walk for either part would give a shorter new walk from v to w. -/
private theorem compare (vx : v ≠ x) (outw : w ∉ insert x A)
    (left : Walk E i v x) (right : Walk E j x w) (short : Minimal E (i+j) v w) :
    Minimal D i v y ∧ Minimal D j x w := by
  have vy := h.away vx left
  have wx : w ≠ x := fun e => outw (mem_insert.mpr (.inl e))
  cases i with
  | zero => exact (vx left).elim
  | succ i =>
    cases j with
    | zero => exact (wx (show x = w from right).symm).elim
    | succ j =>
      obtain ⟨a, va, ax⟩ := Two.last_arc left
      obtain ⟨b, xb, tail⟩ := right
      have small : Minimal E (j+2) a w :=
        (show Minimal E (i+(j+2)) v w by rwa [show i+(j+2) = i.succ+j.succ by omega]).right va
      obtain ⟨port, chord⟩ := h.ports ax xb tail small outw
      constructor
      · intro k lt path
        cases k with
        | zero => exact vy path
        | succ k =>
          obtain ⟨d, vd, dy⟩ := Two.last_arc path
          have keep := h.persist vx vd
          rcases (h.ear.adj _ h.yp d).mp ((h.sym _ _).mp ((h.o _ _).1 dy)) with hd | hd
          · by_cases dx : d = x
            · exact short (k+(j+1)) (by omega)
                (Two.append (dx ▸ keep) (show Walk E (j+1) x w from ⟨b, xb, tail⟩))
            exact short (k+(j+1)) (by omega) (Two.append keep
              (show Walk E (j+1) d w from ⟨b, chord d hd.1 dx hd.2, tail⟩))
          rcases port d hd with da | db
          · exact short (k+(j+2)) (by omega) (Two.append (da ▸ keep)
              (show Walk E (j+2) a w from ⟨x, ax, b, xb, tail⟩))
          exact short (k+j) (by omega) (Two.append (db ▸ keep) tail)
      have wy : w ≠ y := by
        rintro rfl
        exact small 1 (by omega) ⟨w, (h.incoming ax).2.2, rfl⟩
      have outside : w ∉ X := fun hw =>
        outw (mem_insert_of_mem (h.early _ hw wx wy).1)
      intro k lt path
      obtain ⟨d, hd, l, le, keep⟩ := h.exit h.xp outside path
      rcases port d hd with da | db
      · exact small l (by omega) (da ▸ keep)
      exact small (l+2) (by omega) ⟨x, ax, b, xb, db ▸ keep⟩

/-- Split at a use of x on either side of a purported third selected
vertex. In each case one of the old geodesics contains three selections. -/
private theorem safe (g : General D S) (xs : x ∈ S) (ys : y ∈ S)
    (two : (S ∩ A).card ≤ 2) : General E (S.erase x) := by
  rintro v hv b hb w hw vb bw vw ⟨m, n, left, right, short⟩
  obtain ⟨vx, vs⟩ := mem_erase.mp hv
  obtain ⟨bx, bs⟩ := mem_erase.mp hb
  obtain ⟨wx, ws⟩ := mem_erase.mp hw
  have outw : w ∉ insert x A := by
    intro inside
    have mid := h.follow inside right
    have start := h.follow mid left
    have sub : insert v ({b,w} : Finset V) ⊆ S ∩ A := by
      refine insert_subset (mem_inter.mpr ⟨vs, (mem_insert.mp start).resolve_left vx⟩) ?_
      refine insert_subset (mem_inter.mpr ⟨bs, (mem_insert.mp mid).resolve_left bx⟩) ?_
      exact singleton_subset_iff.mpr (mem_inter.mpr ⟨ws, (mem_insert.mp inside).resolve_left wx⟩)
    have bound := (card_le_card sub).trans two
    rw [card_insert_of_notMem (show v ∉ ({b,w} : Finset V) by simp [vb, vw]),
      card_pair bw] at bound
    omega
  rcases h.split left with old | ⟨i, j, len, _, start, rest⟩
  · rcases h.split right with prior | ⟨i, j, len, _, mid, tail⟩
    · exact g v vs b bs w ws vb bw vw
        ⟨m, n, old, prior, fun k hk walk => short k hk (h.persist vx walk)⟩
    have best : Minimal E (m+i+j) v w := by rwa [show m+i+j = m+n by omega]
    have before := (h.compare vx outw (Two.append left mid) tail best).1
    exact g v vs b bs y ys vb (h.away bx mid) (h.away vx (Two.append left mid))
      ⟨m, i, old, h.redirect bx mid ((best.left tail).right left), before⟩
  have best : Minimal E (i+(j+n)) v w := by rwa [show i+(j+n) = m+n by omega]
  have after := (h.compare vx outw start (Two.append rest right) best).2
  obtain ⟨first, last⟩ := h.from_x rest right (best.right start)
  exact g x xs b bs w ws bx.symm bw wx.symm ⟨j, n, first, last, after⟩

end Move

/-- Move a selected source to the front of a path that begins with
the remaining twins other than y. Dropping only x preserves general
position when y is selected and at most two path vertices were selected. -/
theorem twin_transfer (sym : ∀ u v, U u v ↔ U v u) (o : Orients U D) (e : Orients U E)
    (ear : Ear U X p q) (xp : x ∈ X) (yp : y ∈ X) (xy : x ≠ y)
    (xa : x ∉ A) (ya : y ∉ A) (pa : p ∈ A)
    (early : ∀ z ∈ X, z ≠ x → z ≠ y → z ∈ A ∧ ρ z < ρ p)
    (later : q ∈ A → ρ p < ρ q)
    (src : ∀ z, ¬ D z x) (same : Outside D E x)
    (ord : PathOrder U (insert x A) ρ) (rank : Ranked E (insert x A) ρ (insert x A).card)
    (first : ρ x = 0) (g : General D S) (xs : x ∈ S) (ys : y ∈ S)
    (two : (S ∩ A).card ≤ 2) : General E (S.erase x) :=
  Move.safe (show Move U D E A X x y p q ρ from
    ⟨sym, o, e, ear, xp, yp, xy, xa, ya, pa, early, later, src, same, ord, rank, first⟩)
    g xs ys two

end GPInterval.Rank.Pair
