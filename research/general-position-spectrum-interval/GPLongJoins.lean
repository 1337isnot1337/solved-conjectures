import GPShortJoins

/-!
# Collinear triples in joins with a long directed distance

Choose a maximum finite directed distance of at least five within the
independent part X. Each vertex of X lies on a geodesic between the chosen
endpoints. Only the central distance layer can hold two vertices of X.
Counting successors of occupied layers bounds the size of X by one plus
the size of its complement, even if some pairs of vertices are unreachable.
-/

namespace GPInterval.Two
open Finset

/-! A long geodesic separates the outgoing profiles of its endpoints. -/

section

variable {V : Type*} {U D : Arcs V} {X : Finset V} {a b : V} {n : ℕ}

/-- At least one of the vertices at positions two and three lies outside X.
It cannot receive an arc from a or send one to b, since either arc would
shorten the walk. Hence b sends an arc to it that a does not. -/
theorem far_distinct (j : Join U X) (o : Orients U D) (_ha : a ∈ X) (hb : b ∈ X)
    (h : Geo D a b n) (big : 5 ≤ n) : ¬ Incl D b a := by
  intro le
  have internal (v) (left : ¬ D a v) (right : ¬ D v b) : v ∈ X := by
    by_contra out
    have adj := (j.adj b hb v).mpr out
    exact left (le v (((o b v).2.2 adj).resolve_right right))
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le big
  rw [Nat.add_comm] at hm
  subst n
  obtain ⟨⟨w, aw, u, wu, v, uv, tail⟩, short⟩ := h
  have hu := internal u
    (fun e => short (m+4) (by omega) ⟨u, e, v, uv, tail⟩)
    (fun e => short 3 (by omega) ⟨w, aw, u, wu, b, e, rfl⟩)
  have hv := internal v
    (fun e => short (m+3) (by omega) ⟨v, e, tail⟩)
    (fun e => short 4 (by omega) ⟨w, aw, u, wu, v, uv, b, e, rfl⟩)
  exact (j.adj u hu v).mp ((o u v).1 uv) hv

end

section

variable {V : Type*} {U D : Arcs V} {X : Finset V} {u v : V} {d : ℕ}

/-- Among the six possible orders, two would extend the maximum,
two are ruled out by profile inclusion, and the reverse geodesic
has length only two. -/
private theorem interior (j : Join U X) (o : Orients U D) (tri : Triples D X)
    (h : Long D X u v d) (uv : u ≠ v) (rev : Geo D v u 2)
    (x : V) (hx : x ∈ X) (xu : x ≠ u) (xv : x ≠ v) : Between D u x v := by
  have incl : Incl D u v := by
    by_contra hn
    have eq := geo_unique h.geo ((geo_two_iff j o h.left h.right).mpr hn)
    have big := h.big
    omega
  rcases tri u h.left x hx v h.right xu.symm uv xv with h₁ | h₂ | h₃ | h₄ | h₅ | h₆
  · exact h₁
  · obtain ⟨m, n, a, b, c⟩ := geo_between h₂
    have eq := geo_unique h.geo a
    have pos := geo_pos b xv.symm
    have upper := h.max u h.left x hx _ c
    omega
  · obtain ⟨m, n, a, b, c⟩ := geo_between h₃
    have eq := geo_unique h.geo b
    have pos := geo_pos a xu
    have upper := h.max x hx v h.right _ c
    omega
  · exact (no_end j o h.right h.left xv uv.symm incl h₄).elim
  · exact (no_start j o h.right h.left uv.symm xu.symm incl h₅).elim
  · obtain ⟨m, n, a, b, c⟩ := geo_between h₆
    have eq := geo_unique rev c
    have lower := walk_two j o h.right hx xv.symm a.1
    have pos := geo_pos b xu
    omega

/-- Assign the shortest distance from u as rank wherever it exists. -/
theorem make_layers (j : Join U X) (o : Orients U D)
    (tr : Triples D X) (long : Long D X u v d) :
    ∃ l, Layers D X u v d l := by
  have uv : u ≠ v := by
    rintro rfl
    have eq := geo_unique long.geo (geo_zero D u)
    have big := long.big
    omega
  have rev := (geo_two_iff j o long.right long.left).mpr
    (far_distinct j o long.left long.right long.geo long.big)
  have mid := interior j o tr long uv rev
  have assign (y : V) : ∃ k, ∀ n, Geo D u y n → k = n := by
    by_cases hy : ∃ n, Geo D u y n
    · obtain ⟨n, hn⟩ := hy
      exact ⟨n, fun _ hn' => geo_unique hn hn'⟩
    · exact ⟨0, fun n hn => (hy ⟨n, hn⟩).elim⟩
  choose l rank using assign
  have split (x : V) (hx : x ∈ X) :
      l x ≤ d ∧ Geo D u x (l x) ∧ Geo D x v (d - l x) := by
    by_cases xu : x = u
    · subst x
      rw [rank u 0 (geo_zero D u), Nat.sub_zero]
      exact ⟨Nat.zero_le _, geo_zero D u, long.geo⟩
    by_cases xv : x = v
    · subst x
      rw [rank v d long.geo, Nat.sub_self]
      exact ⟨le_rfl, long.geo, geo_zero D v⟩
    obtain ⟨m, n, a, b, c⟩ := geo_between (mid x hx xu xv)
    rw [rank x m a, geo_unique long.geo c, Nat.add_sub_cancel_left]
    exact ⟨Nat.le_add_right _ _, a, b⟩
  refine ⟨l, rank, fun x hx => (split x hx).1, fun x hx => (split x hx).2.1,
    fun x hx => (split x hx).2.2, ?_, ?_⟩
  · intro x hx xu
    by_cases xv : x = v
    · exact xv.symm ▸ rev
    exact (geo_two_iff j o hx long.left).mpr fun le =>
      no_start j o long.left hx xu.symm xv le (mid x hx xu xv)
  · intro x hx xv
    by_cases xu : x = u
    · exact xu.symm ▸ rev
    exact (geo_two_iff j o long.right hx).mpr fun le =>
      no_end j o hx long.right (Ne.symm xu) xv le (mid x hx xu xv)

end

/-! ## The size of a distance layer -/

section

variable {V : Type*} {U D : Arcs V} {X : Finset V} {a b u v : V}
  {d m n : ℕ} {l : V → ℕ}

/-- If the distances from u agree and the distances to u agree, then
only u can be the middle vertex of the triple. -/
private theorem forced_middle (ab : a ≠ b) (col : Col D u a b)
    (ua : Geo D u a m) (ub : Geo D u b m)
    (au : Geo D a u n) (bu : Geo D b u n) :
    Geo D a b (n+m) ∨ Geo D b a (n+m) := by
  have start {x y} (ne : x ≠ y) (p : Geo D u x m) (q : Geo D u y m) :
      ¬ Between D u x y := by
    intro h
    obtain ⟨i, k, first, last, whole⟩ := geo_between h
    have := geo_unique first p
    have := geo_unique whole q
    have := geo_pos last ne
    omega
  have finish {x y} (ne : x ≠ y) (p : Geo D x u n) (q : Geo D y u n) :
      ¬ Between D x y u := by
    intro h
    obtain ⟨i, k, first, last, whole⟩ := geo_between h
    have := geo_unique last q
    have := geo_unique whole p
    have := geo_pos first ne
    omega
  rcases col with h | h | h | h | h | h
  · exact (start ab ua ub h).elim
  · exact (start ab.symm ub ua h).elim
  · obtain ⟨i, k, p, q, r⟩ := geo_between h
    rw [geo_unique p au, geo_unique q ub] at r
    exact .inl r
  · exact (finish ab au bu h).elim
  · obtain ⟨i, k, p, q, r⟩ := geo_between h
    rw [geo_unique p bu, geo_unique q ua] at r
    exact .inr r
  · exact (finish ab.symm bu au h).elim

/-- With one direction of length two, both longer distances must
use the opposite direction. -/
private theorem opposite (short : Geo D a b 2) (hm : 2 < m) (hn : 2 < n)
    (p : Geo D a b m ∨ Geo D b a m) (q : Geo D a b n ∨ Geo D b a n) :
    m = n ∧ Geo D b a m := by
  have first := p.resolve_left fun g => hm.ne (geo_unique short g)
  have last := q.resolve_left fun g => hn.ne (geo_unique short g)
  exact ⟨geo_unique first last, first⟩

/-- Using the two endpoints gives lengths l(a)+2 and d-l(a)+2.
One of these lengths reaches five or more, forcing a return distance of two.
The two longer lengths therefore agree. -/
private theorem same_layer (j : Join U X) (o : Orients U D)
    (tr : Triples D X) (long : Long D X u v d) (lay : Layers D X u v d l)
    (ha : a ∈ X) (hb : b ∈ X) (ab : a ≠ b) (eq : l a = l b) :
    2 * l a = d ∧ (¬ Incl D a b ∨ ¬ Incl D b a) ∧
      ∀ n, Geo D a b n → n = 2 ∨ n = l a + 2 := by
  have ua := lay.first a ha
  have ub := lay.first b hb
  have av := lay.last a ha
  have bv := lay.last b hb
  rw [← eq] at ub bv
  have left : 0 < l a := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at ua ub
    exact ab ((show u = a from ua.1).symm.trans ub.1)
  have right : 0 < d - l a := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h] at av bv
    exact ab ((show a = v from av.1).trans (show b = v from bv.1).symm)
  have au : a ≠ u := by rintro rfl; exact left.ne (geo_unique (geo_zero D a) ua)
  have bu : b ≠ u := by rintro rfl; exact left.ne (geo_unique (geo_zero D b) ub)
  have va : a ≠ v := by rintro rfl; exact right.ne (geo_unique (geo_zero D a) av)
  have vb : b ≠ v := by rintro rfl; exact right.ne (geo_unique (geo_zero D b) bv)
  have p := forced_middle ab (tr u long.left a ha b hb au.symm bu.symm ab)
    ua ub (lay.back a ha au) (lay.back b hb bu)
  rw [Nat.add_comm 2] at p
  have q := forced_middle ab (tr v long.right a ha b hb va.symm vb.symm ab)
    (lay.forth a ha va) (lay.forth b hb vb) av bv
  have sep {k} (big : 5 ≤ k) (g : Geo D a b k ∨ Geo D b a k) :
      ¬ Incl D a b ∨ ¬ Incl D b a :=
    g.elim (fun h => .inr (far_distinct j o ha hb h big))
      (fun h => .inl (far_distinct j o hb ha h big))
  have distinct : ¬ Incl D a b ∨ ¬ Incl D b a := by
    have := long.big
    by_cases big : 5 ≤ l a + 2
    · exact sep big p
    exact sep (by omega) q
  rcases distinct with h | h
  · have short := (geo_two_iff j o ha hb).mpr h
    have := (opposite short (by omega) (by omega) p q).1
    exact ⟨by omega, .inl h, fun _ g => .inl (geo_unique g short)⟩
  · have short := (geo_two_iff j o hb ha).mpr h
    obtain ⟨e, far⟩ := opposite short (by omega) (by omega) p.symm q.symm
    exact ⟨by omega, .inr h, fun _ g => .inr (geo_unique g far)⟩

/-- Only the central layer can have two vertices in X. Their profiles
differ, and no layer has a third vertex in X. -/
theorem central {l : V → ℕ} (j : Join U X) (o : Orients U D)
    (tr : Triples D X) (long : Long D X u v d) (lay : Layers D X u v d l) :
    (∀ x ∈ X, ∀ y ∈ X, x ≠ y → l x = l y →
      2 * l x = d ∧ (¬ Incl D x y ∨ ¬ Incl D y x)) ∧
    (∀ i, (X.filter fun w => l w = i).card ≤ 2) := by
  constructor
  · intro a ha b hb ab eq
    have h := same_layer j o tr long lay ha hb ab eq
    exact ⟨h.1, h.2.1⟩
  intro i
  -- A distance between distinct vertices here is two or i+2, with i+2 at least five.
  -- No sum of two such distances can equal a third.
  have no {a b c} (ha : a ∈ X.filter fun w => l w = i)
      (hb : b ∈ X.filter fun w => l w = i) (hc : c ∈ X.filter fun w => l w = i)
      (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : ¬ Between D a b c := by
    intro h
    obtain ⟨m, n, p, q, r⟩ := geo_between h
    obtain ⟨xa, sa⟩ := mem_filter.mp ha
    obtain ⟨xb, sb⟩ := mem_filter.mp hb
    obtain ⟨xc, sc⟩ := mem_filter.mp hc
    have h₁ := same_layer j o tr long lay xa xb ab (sa.trans sb.symm)
    have h₂ := same_layer j o tr long lay xb xc bc (sb.trans sc.symm)
    have h₃ := same_layer j o tr long lay xa xc ac (sa.trans sc.symm)
    have := h₁.1
    have := h₁.2.2 m p
    have := h₂.2.2 n q
    have := h₃.2.2 (m+n) r
    have := long.big
    omega
  apply le_of_not_gt
  intro over
  obtain ⟨a, ha, b, hb, c, hc, ab, ac, bc⟩ := two_lt_card.mp over
  rcases tr a (mem_filter.mp ha).1 b (mem_filter.mp hb).1 c (mem_filter.mp hc).1 ab ac bc
    with h | h | h | h | h | h
  · exact no ha hb hc ab ac bc h
  · exact no ha hc hb ac ab bc.symm h
  · exact no hb ha hc ab.symm bc ac h
  · exact no hb hc ha bc ab.symm ac.symm h
  · exact no hc ha hb ac.symm bc.symm ab h
  · exact no hc hb ha bc.symm ac.symm ab.symm h

end

/-! ## Vertices adjacent to occupied layers

Every occupied layer except the last has a successor outside the independent
part, and every positive occupied layer has a predecessor there. A pair of
vertices in one layer forces either an outside vertex in that layer or two
outside vertices in a common layer.
-/

section

variable {V : Type*} [Fintype V] [DecidableEq V] {U D : Arcs V} {X : Finset V}
  {u v x z : V} {d : ℕ} {l : V → ℕ}

private theorem successor (j : Join U X) (o : Orients U D)
    (long : Long D X u v d) (lay : Layers D X u v d l) (hx : x ∈ X) (lt : l x < d) :
    ∃ y ∈ univ \ X, l y = l x + 1 ∧ D x y := by
  have tail := lay.last x hx
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (show d - l x ≠ 0 by omega)
  rw [hn] at tail
  obtain ⟨y, hxy, gyv⟩ := geo_front tail
  have hy := (j.adj x hx y).mp ((o x y).1 hxy)
  have path := long.geo
  rw [show d = l x + 1 + n by omega] at path
  have step : Walk D 1 x y := ⟨y, hxy, rfl⟩
  have gy := (geo_split path (append (lay.first x hx).1 step) gyv.1).1
  exact ⟨y, mem_sdiff.mpr ⟨mem_univ _, hy⟩, lay.rank y _ gy, hxy⟩

private theorem predecessor (j : Join U X) (o : Orients U D)
    (lay : Layers D X u v d l) (hx : x ∈ X) (pos : 0 < l x) :
    ∃ y ∈ univ \ X, l y + 1 = l x ∧ D y x := by
  have path := lay.first x hx
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt pos)
  rw [hn] at path
  obtain ⟨y, gy, hyx⟩ := geo_back path
  have hy := (j.adj x hx y).mp ((j.sym y x).mp ((o y x).1 hyx))
  exact ⟨y, mem_sdiff.mpr ⟨mem_univ _, hy⟩, by rw [lay.rank y _ gy, hn], hyx⟩

/-- A separating vertex on a two-step walk from x to z has distance within
one of their common distance. At either extreme it cannot coincide with the
corresponding geodesic neighbour because the arc has the opposite direction. -/
private theorem separating (j : Join U X) (o : Orients U D)
    (long : Long D X u v d) (lay : Layers D X u v d l)
    (hx : x ∈ X) (hz : z ∈ X) (eq : l x = l z) (mid : 2 * l x = d)
    (diff : ¬ Incl D x z) :
    (∃ y ∈ univ \ X, l y = l x) ∨
    (∃ y ∈ univ \ X, ∃ w ∈ univ \ X, y ≠ w ∧ l y = l w) := by
  classical
  unfold Incl at diff
  push Not at diff
  obtain ⟨y, hxy, hzy⟩ := diff
  have hy := (j.adj x hx y).mp ((o x y).1 hxy)
  have hY := mem_sdiff.mpr ⟨mem_univ y, hy⟩
  have hyz := ((o z y).2.2 ((j.adj z hz y).mpr hy)).resolve_left hzy
  have step : Walk D 1 x y := ⟨y, hxy, rfl⟩
  have walk := append (lay.first x hx).1 step
  have reach : ∃ n, Walk D n u y := ⟨_, walk⟩
  have gy : Geo D u y (Nat.find reach) :=
    ⟨Nat.find_spec reach, fun _ h => Nat.find_min reach h⟩
  have rank := lay.rank y _ gy
  have hi := Nat.find_min' reach walk
  have lo : l z ≤ Nat.find reach + 1 := by
    apply le_of_not_gt
    intro shorter
    exact (lay.first z hz).2 _ shorter (append gy.1 (show Walk D 1 y z from ⟨z, hyz, rfl⟩))
  have big := long.big
  rcases lt_trichotomy (l y) (l x) with lt | same | gt
  · obtain ⟨w, hw, level, hwx⟩ := predecessor j o lay hx (by omega)
    exact Or.inr ⟨y, hY, w, hw, fun e => (o x y).2.1 hxy (e.symm ▸ hwx), by omega⟩
  · exact Or.inl ⟨y, hY, same⟩
  · obtain ⟨w, hw, level, hzw⟩ := successor j o long lay hz (by omega)
    exact Or.inr ⟨y, hY, w, hw, fun e => hzy (e.symm ▸ hzw), by omega⟩

/-- Find predecessors and successors outside X. A repeated layer of X forces
either an outside vertex in that same layer or two outside vertices of equal rank. -/
theorem adjacent_layers (j : Join U X) (o : Orients U D)
    (long : Long D X u v d) (lay : Layers D X u v d l)
    (sep : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → l x = l y →
      2 * l x = d ∧ (¬ Incl D x y ∨ ¬ Incl D y x)) :
    (∀ x ∈ X, l x < d → ∃ y ∈ univ \ X, l y = l x + 1) ∧
    (∀ x ∈ X, 0 < l x → ∃ y ∈ univ \ X, l y + 1 = l x) ∧
    (∀ x ∈ X, ∀ z ∈ X, x ≠ z → l x = l z →
      (∃ y ∈ univ \ X, l y = l x) ∨
      (∃ y ∈ univ \ X, ∃ w ∈ univ \ X, y ≠ w ∧ l y = l w)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro x hx lt
    obtain ⟨y, hy, eq, _⟩ := successor j o long lay hx lt
    exact ⟨y, hy, eq⟩
  · intro x hx pos
    obtain ⟨y, hy, eq, _⟩ := predecessor j o lay hx pos
    exact ⟨y, hy, eq⟩
  · intro x hx z hz ne eq
    obtain ⟨mid, diff | diff⟩ := sep x hx z hz ne eq
    · exact separating j o long lay hx hz eq mid diff
    · rw [eq] at mid ⊢
      exact separating j o long lay hz hx eq.symm mid diff

end

/-! Counting occupied layers in the long-distance case. -/

section

variable {V : Type*} {X Y : Finset V} {l : V → ℕ}

/-- A positive occupied layer has a predecessor on the opposite side.
When the successor witnesses exhaust that side, the preceding occupied
layer is two steps earlier. -/
private theorem parity_of_cover
    (prev : ∀ x ∈ X, 0 < l x → ∃ y ∈ Y, l y + 1 = l x)
    (cover : ∀ y ∈ Y, ∃ x ∈ X, l y = l x + 1) :
    (∀ x ∈ X, l x % 2 = 0) ∧ (∀ y ∈ Y, l y % 2 = 1) := by
  have even : ∀ x ∈ X, l x % 2 = 0 := by
    intro x hx
    by_contra bad
    let S := X.filter (fun z => l z % 2 ≠ 0)
    obtain ⟨z, hz, low⟩ := exists_min_image S l ⟨x, mem_filter.mpr ⟨hx, bad⟩⟩
    obtain ⟨hzX, odd⟩ := mem_filter.mp hz
    obtain ⟨y, hy, step⟩ := prev z hzX (by omega)
    obtain ⟨w, hw, down⟩ := cover y hy
    have := low w (mem_filter.mpr ⟨hw, by omega⟩)
    omega
  refine ⟨even, ?_⟩
  intro y hy
  obtain ⟨x, hx, step⟩ := cover y hy
  have := even x hx
  omega

/-- Only the central layer can contain a second vertex. If the occupied
layers require all successor witnesses, their distances are distinct and
their parity separates the two sides. Neither alternative in `extra` can
then hold for a repeated layer. -/
theorem layer_size (X Y : Finset V) (l : V → ℕ) (d : ℕ)
    (bound : ∀ x ∈ X, l x ≤ d)
    (center : ∀ x ∈ X, ∀ y ∈ X, x ≠ y → l x = l y → 2 * l x = d)
    (fib : ∀ i, (X.filter fun w => l w = i).card ≤ 2)
    (succ : ∀ x ∈ X, l x < d → ∃ y ∈ Y, l y = l x + 1)
    (pred : ∀ x ∈ X, 0 < l x → ∃ y ∈ Y, l y + 1 = l x)
    (extra : ∀ x ∈ X, ∀ z ∈ X, x ≠ z → l x = l z →
      (∃ y ∈ Y, l y = l x) ∨ (∃ y ∈ Y, ∃ w ∈ Y, y ≠ w ∧ l y = l w)) :
    X.card ≤ Y.card + 1 := by
  classical
  -- Each occupied layer other than the last forces a distinct successor rank.
  let L := X.image l
  let K := (L.erase d).image Nat.succ
  have sub : K ⊆ Y.image l := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    obtain ⟨notLast, hjL⟩ := mem_erase.mp hj
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hjL
    obtain ⟨y, hy, step⟩ := succ x hx (lt_of_le_of_ne (bound x hx) notLast)
    exact mem_image.mpr ⟨y, hy, step⟩
  have size : L.card ≤ K.card + 1 := by
    dsimp [K]
    rw [card_image_of_injective _ Nat.succ_injective]
    by_cases h : d ∈ L
    · exact (card_erase_add_one h).ge
    · rw [erase_eq_of_notMem h]
      omega
  have num := card_le_card sub
  have side : (Y.image l).card ≤ Y.card := card_image_le
  by_contra large
  have dup : ∃ a ∈ X, ∃ b ∈ X, a ≠ b ∧ l a = l b := by
    by_contra no
    have inj : Set.InjOn l ↑X := by
      intro a ha b hb eq
      by_contra ne
      exact no ⟨a, ha, b, hb, ne, eq⟩
    have : L.card = X.card := card_image_iff.mpr inj
    omega
  obtain ⟨a, ha, b, hb, ne, eq⟩ := dup
  have middle := center a ha b hb ne eq
  -- Removing one of the repeated vertices leaves at most one per layer.
  have inj : Set.InjOn l ↑(X.erase a) := by
    intro x hx y hy same
    obtain ⟨xa, hxX⟩ := mem_erase.mp hx
    obtain ⟨ya, hyX⟩ := mem_erase.mp hy
    by_contra xy
    have := center x hxX y hyX xy same
    have ax : l x = l a := by omega
    have three : ({a, x, y} : Finset V) ⊆ X.filter (fun w => l w = l a) := by
      simp only [insert_subset_iff, singleton_subset_iff, mem_filter]
      exact ⟨⟨ha, trivial⟩, ⟨hxX, ax⟩, hyX, same.symm.trans ax⟩
    have tooMany := (card_le_card three).trans (fib (l a))
    simp [xa.symm, ya.symm, xy] at tooMany
  have small : (X.erase a).card ≤ L.card := by
    rw [← card_image_iff.mpr inj]
    exact card_le_card (image_mono l (erase_subset a X))
  have erased := card_erase_add_one ha
  -- The assumed size forces equality throughout the successor count.
  have all := eq_of_subset_of_card_le sub (by omega)
  have cover : ∀ y ∈ Y, ∃ x ∈ X, l y = l x + 1 := by
    intro y hy
    have hyK : l y ∈ K := all.symm ▸ mem_image_of_mem l hy
    obtain ⟨i, hi, hiy⟩ := mem_image.mp hyK
    obtain ⟨x, hx, rfl⟩ := mem_image.mp (mem_erase.mp hi).2
    exact ⟨x, hx, hiy.symm⟩
  rcases extra a ha b hb ne eq with ⟨y, hy, same⟩ | ⟨y, hy, w, hw, yw, same⟩
  · obtain ⟨even, odd⟩ := parity_of_cover pred cover
    have := even a ha
    have := odd y hy
    omega
  · have injY : Set.InjOn l ↑Y := card_image_iff.mp (by omega)
    exact yw (injY hy hw same)

end

end GPInterval.Two
