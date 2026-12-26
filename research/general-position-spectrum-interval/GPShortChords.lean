import GPComparability

/-!
# A shortest suffix of prescribed transitive capacity

The first vertex of a shortest such suffix is essential. Every chord
avoiding both endpoints witnesses two adjacent vertices of degree at
least three within the suffix.
-/

namespace GPInterval.Rank
open Finset

variable {V : Type*} {U D : Arcs V} {H : Finset V} {r : V → ℕ}

/-- The predecessor and successor of an internal vertex x are two
distinct neighbours, both different from a nonconsecutive vertex y. -/
private theorem chord_neighbours (sym : ∀ u v, U u v ↔ U v u) (ord : PathOrder U H r)
    {x y : V} (hx : x ∈ H) (pos : 0 < r x) (last : r x + 1 < H.card)
    (gap : r x + 1 < r y ∨ r y + 1 < r x) :
    ∃ a ∈ H, ∃ b ∈ H, a ≠ b ∧ a ≠ y ∧ b ≠ y ∧ U x a ∧ U x b := by
  obtain ⟨a, ha, ea⟩ := ord.onto (r x - 1) (by omega)
  obtain ⟨b, hb, eb⟩ := ord.onto (r x + 1) last
  refine ⟨a, ha, b, hb, ?_, ?_, ?_, (sym _ _).mpr (ord.next a ha x hx (by omega)),
    ord.next x hx b hb eb.symm⟩
  · intro eq
    have := congrArg r eq
    omega
  · intro eq
    have := congrArg r eq
    omega
  · intro eq
    have := congrArg r eq
    omega

variable [Fintype V] [DecidableEq V]

/-- Along a spanning path, take the shortest suffix with capacity t.
It has a spanning path in its own ranks, its complement has a spanning
path, and deleting its first vertex reduces the capacity. -/
theorem shortest_suffix (sym : ∀ u v, U u v ↔ U v u) (o : Orients U D)
    (ord : PathOrder U univ r) {t : ℕ} (lo : 0 < t) (hi : t ≤ cap U univ) :
    ∃ (H : Finset V) (p : V → ℕ) (z : V),
      (∀ x, x ∈ H ↔ Fintype.card V - H.card ≤ r x) ∧
      PathOrder U H p ∧ HasPath U (univ \ H) ∧ z ∈ H ∧ p z = 0 ∧
      cap U H = t ∧ cap U (H.erase z) < t := by
  classical
  let n := Fintype.card V
  let q := reverseRank r
  have rev : PathOrder U univ q := reverse_order sym ord
  have all : front q n = univ := by
    ext x
    rw [mem_front]
    exact ⟨fun _ => mem_univ _, fun h => by simpa [n] using rev.lt x h⟩
  have ex : ∃ k ≤ n, cap U (front q k) = t :=
    prefix_cut rev o n t le_rfl (all.symm ▸ hi)
  let k := Nat.find ex
  obtain ⟨kn, eq⟩ : k ≤ n ∧ cap U (front q k) = t := Nat.find_spec ex
  let H := front q k
  have size : H.card = k := card_front rev k kn
  have pos : 0 < k := by
    obtain ⟨T, _, sub, _, _, sz⟩ := cap_attained U D o H
    have := card_le_card sub
    change cap U H = t at eq
    omega
  have bound (x : V) : r x < n := by simpa [n] using ord.lt x (mem_univ _)
  have suffix (x : V) : x ∈ H ↔ n - k ≤ r x := by
    have := bound x
    rw [mem_front]
    change n - 1 - r x < k ↔ _
    omega
  have inside : PathOrder U H (fun x => r x - (n-k)) := by
    apply middle_order ord H (n-k) n (by omega) le_rfl
    intro x
    simp [suffix x, bound x]
  have before : HasPath U (univ \ H) := by
    refine ⟨_, middle_order ord _ 0 (n-k) (by omega) (Nat.sub_le ..) ?_⟩
    intro x
    simp [suffix x]
    omega
  obtain ⟨z, hz, zero⟩ := inside.onto 0 (by omega)
  have last : q z = k - 1 := by
    have := (suffix z).mp hz
    change n - 1 - r z = k - 1
    omega
  refine ⟨H, _, z, ?_, inside, before, hz, zero, eq, ?_⟩
  · rw [size]
    exact suffix
  have erase : H.erase z = front q (k-1) := by
    ext x
    have same : x = z ↔ q x = q z :=
      ⟨congrArg q, rev.inj x (mem_univ _) z (mem_univ _)⟩
    rw [mem_erase, Ne, same, mem_front, mem_front]
    omega
  rw [erase]
  by_contra! lower
  obtain ⟨i, ik, ci⟩ := prefix_cut rev o (k-1) t ((Nat.sub_le ..).trans kn) lower
  exact Nat.find_min ex (show i < k by omega) ⟨by omega, ci⟩

omit [Fintype V] [DecidableEq V] in
/-- An internal chord gives two adjacent vertices with two further
neighbours each. Otherwise every chord touches the first or last vertex. -/
theorem chord_cases (sym : ∀ u v, U u v ↔ U v u) (ord : PathOrder U H r) :
    (∃ x ∈ H, ∃ y ∈ H, U x y ∧
      (∃ a ∈ H, ∃ b ∈ H, a ≠ b ∧ a ≠ y ∧ b ≠ y ∧ U x a ∧ U x b) ∧
      (∃ a ∈ H, ∃ b ∈ H, a ≠ b ∧ a ≠ x ∧ b ≠ x ∧ U y a ∧ U y b)) ∨
    (∀ x ∈ H, ∀ y ∈ H, 0 < r x → r x + 1 < r y → r y + 1 < H.card → ¬ U x y) := by
  apply or_iff_not_imp_left.mpr
  intro no x hx y hy pos gap last xy
  exact no ⟨x, hx, y, hy, xy, chord_neighbours sym ord hx pos (by omega) (.inl gap),
    chord_neighbours sym ord hy (by omega) last (.inr gap)⟩

end GPInterval.Rank

/-! # Sparse chords on a path with no triangles or five-cycles -/

namespace GPInterval.Rank
open Finset

variable {V : Type*} [Fintype V] {U : Arcs V} {H S T : Finset V} {r : V → ℕ}

omit [Fintype V] in
private theorem sparse_capacity {D : Arcs V} (sub : S ⊆ T) (o : Orients U D)
    (tr : TransitiveOn D S) : S.card ≤ cap U T := by
  classical
  unfold cap
  exact Finset.le_sup (mem_filter.mpr ⟨mem_powerset.mpr sub, D, o, tr⟩)

/-- If every edge on S changes rank parity, orient by parity. No directed
two-edge walk can stay in S, so S contributes its size to the capacity of T. -/
private theorem parity_bound (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (ord : PathOrder U H r) (inside : S ⊆ H) (sub : S ⊆ T)
    (alt : ∀ u ∈ S, ∀ v ∈ S, U u v → r u < r v → r u % 2 ≠ r v % 2) :
    S.card ≤ cap U T := by
  classical
  have change {u v : V} (hu : u ∈ S) (hv : v ∈ S) (edge : U u v) :
      r u % 2 ≠ r v % 2 := by
    rcases lt_trichotomy (r u) (r v) with lt | eq | gt
    · exact alt u hu v hv edge lt
    · have e := ord.inj u (inside hu) v (inside hv) eq
      exact (loopless v (e ▸ edge)).elim
    exact (alt v hv u hu ((sym u v).mp edge) gt).symm
  obtain ⟨D, o, dec, _⟩ := key_order sym loopless (fun u => r u % 2)
  have tr : TransitiveOn D S := by
    intro u hu v hv w hw uv vw
    have left := change hu hv ((o u v).1 uv)
    have right := change hv hw ((o v w).1 vw)
    have := dec u v uv
    have := dec v w vw
    omega
  exact sparse_capacity sub o tr

omit [Fintype V] in
/-- An edge joining equal parities at gap two or four closes a short odd cycle. -/
private theorem even_chord_gap (sym : ∀ u v, U u v ↔ U v u)
    (tri : ∀ x y z, U x y → U y z → ¬ U z x)
    (five : ∀ a b c d e, U a b → U b c → U c d → U d e → ¬ U e a)
    (ord : PathOrder U H r) {x y : V} (hx : x ∈ H) (hy : y ∈ H)
    (xy : U x y) (lt : r x < r y) (eq : r x % 2 = r y % 2) : r x + 6 ≤ r y := by
  by_contra small
  have gap : r x + 2 = r y ∨ r x + 4 = r y := by omega
  have := ord.lt y hy
  obtain ⟨p, hp, rp⟩ := ord.onto (r x + 1) (by omega)
  have xp := ord.next x hx p hp rp.symm
  have yx := (sym x y).mp xy
  rcases gap with two | four
  · exact tri x p y xp (ord.next p hp y hy (by omega)) yx
  obtain ⟨q, hq, rq⟩ := ord.onto (r x + 2) (by omega)
  obtain ⟨s, hs, rs⟩ := ord.onto (r x + 3) (by omega)
  exact five x p q s y xp (ord.next p hp q hq (by omega))
    (ord.next q hq s hs (by omega)) (ord.next s hs y hy (by omega)) yx

/-- Suppose every chord of H touches a path endpoint, and deleting the
first vertex z leaves a set of capacity below its order. There is then
an even-gap chord to the last vertex. Deleting that vertex too restores
the parity bipartition. The gap is at least six and is forced at order eight. -/
theorem sparse_chords {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V}
    {H : Finset V} {r : V → ℕ} (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (tri : ∀ x y z, U x y → U y z → ¬ U z x)
    (five : ∀ a b c d e, U a b → U b c → U c d → U d e → ¬ U e a)
    (ord : PathOrder U H r) {z : V} (hz : z ∈ H) (zero : r z = 0)
    (thin : ∀ x ∈ H, ∀ y ∈ H, 0 < r x → r x + 1 < r y → r y + 1 < H.card → ¬ U x y)
    (low : cap U (H.erase z) < (H.erase z).card) :
    H.card ≤ cap U (H.erase z) + 2 ∧ 8 ≤ H.card ∧
      (H.card = 8 → ∃ x ∈ H, ∃ y ∈ H, r x = 1 ∧ r y = 7 ∧ U x y) := by
  have pos {u : V} (hu : u ∈ H.erase z) : 0 < r u := by
    have ne : r u ≠ r z := fun e => ne_of_mem_erase hu (ord.inj u (mem_of_mem_erase hu) z hz e)
    omega
  have chord : ∃ x ∈ H.erase z, ∃ y ∈ H.erase z,
      U x y ∧ r x < r y ∧ r x % 2 = r y % 2 := by
    by_contra none
    exact low.not_ge (parity_bound sym loopless ord (erase_subset _ _) (Subset.refl _)
      (fun x hx y hy xy lt eq => none ⟨x, hx, y, hy, xy, lt, eq⟩))
  obtain ⟨x, hx, y, hy, xy, lt, eq⟩ := chord
  have xH := mem_of_mem_erase hx
  have yH := mem_of_mem_erase hy
  have positive := pos hx
  have gap := even_chord_gap sym tri five ord xH yH xy lt eq
  have last : r y + 1 = H.card := by
    have := ord.lt y yH
    by_contra earlier
    exact thin x xH y yH positive (by omega) (by omega) xy
  refine ⟨?_, by omega, fun h => ⟨x, xH, y, yH, by omega, by omega, xy⟩⟩
  have lower : ((H.erase z).erase y).card ≤ cap U (H.erase z) := by
    refine parity_bound sym loopless ord ((erase_subset _ _).trans (erase_subset _ _))
      (erase_subset _ _) ?_
    intro u hu v hv uv lt' eq'
    have uH := mem_of_mem_erase (mem_of_mem_erase hu)
    have vH := mem_of_mem_erase (mem_of_mem_erase hv)
    have ne : r v ≠ r y := fun e => ne_of_mem_erase hv (ord.inj v vH y yH e)
    have := ord.lt v vH
    exact thin u uH v vH (pos (mem_of_mem_erase hu)) (by omega) (by omega) uv
  have := card_erase_add_one hy
  have := card_erase_add_one hz
  omega

end GPInterval.Rank

/-! # Transitive sets directed forward along a triangle-free path -/

namespace GPInterval.Rank
open Finset

variable {V : Type*} {U D : Arcs V} {H S : Finset V} {r : V → ℕ}

/-- A forward two-edge path inside S would force a triangle. -/
private theorem no_forward_triple (sym : ∀ u v, U u v ↔ U v u)
    (tri : ∀ x y z, U x y → U y z → ¬ U z x)
    (o : Orients U D) (tr : TransitiveOn D S)
    (fwd : ∀ u ∈ S, ∀ v ∈ S, D u v → r u < r v)
    {x y z : V} (xy : U x y) (yz : U y z) (lt : r x < r y) (gt : r y < r z)
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∈ S) : False := by
  have dxy := ((o x y).2.2 xy).resolve_right fun e => lt_asymm lt (fwd y hy x hx e)
  have dyz := ((o y z).2.2 yz).resolve_right fun e => lt_asymm gt (fwd z hz y hy e)
  exact tri x y z xy yz ((sym _ _).mp ((o x z).1 (tr x hx y hy z hz dxy dyz)))

/-- Every block of three consecutive ranks contains an omission. -/
private theorem missed_rank [DecidableEq V] (sym : ∀ u v, U u v ↔ U v u)
    (tri : ∀ x y z, U x y → U y z → ¬ U z x)
    (ord : PathOrder U H r) (o : Orients U D) (tr : TransitiveOn D S)
    (fwd : ∀ u ∈ S, ∀ v ∈ S, D u v → r u < r v)
    (i : ℕ) (hi : i + 3 ≤ H.card) : ∃ x ∈ H \ S, i ≤ r x ∧ r x < i + 3 := by
  obtain ⟨x, hx, rx⟩ := ord.onto i (by omega)
  obtain ⟨y, hy, ry⟩ := ord.onto (i+1) (by omega)
  obtain ⟨z, hz, rz⟩ := ord.onto (i+2) (by omega)
  by_contra all
  have sel (u : V) (hu : u ∈ H) (low : i ≤ r u) (high : r u < i + 3) : u ∈ S := by
    by_contra out
    exact all ⟨u, mem_sdiff.mpr ⟨hu, out⟩, low, high⟩
  exact no_forward_triple sym tri o tr fwd (ord.next x hx y hy (by omega))
    (ord.next y hy z hz (by omega)) (by omega) (by omega)
    (sel x hx (by omega) (by omega)) (sel y hy (by omega) (by omega))
    (sel z hz (by omega) (by omega))

/-- A transitive subset oriented in path order omits at least one vertex
for every full block of three ranks. -/
theorem forward_path_bound (sym : ∀ u v, U u v ↔ U v u)
    (tri : ∀ x y z, U x y → U y z → ¬ U z x)
    (ord : PathOrder U H r) (sub : S ⊆ H) (o : Orients U D) (tr : TransitiveOn D S)
    (fwd : ∀ u ∈ S, ∀ v ∈ S, D u v → r u < r v) :
    S.card + H.card / 3 ≤ H.card := by
  classical
  have lower : (range (H.card / 3)).card ≤ (H \ S).card := by
    apply card_le_card_of_surjOn (fun x => r x / 3)
    intro i hi
    have := mem_range.mp hi
    obtain ⟨x, hx, lo, up⟩ := missed_rank sym tri ord o tr fwd (3*i) (by omega)
    exact ⟨x, hx, show r x / 3 = i by omega⟩
  rw [card_range] at lower
  have := card_sdiff_add_card_eq_card sub
  omega

/-- Two omitted vertices already used by the blocks starting at i and
i+3 leave all ranks outside their union selected. -/
private theorem outside_six [DecidableEq V] (sym : ∀ u v, U u v ↔ U v u)
    (tri : ∀ x y z, U x y → U y z → ¬ U z x)
    (ord : PathOrder U H r) (o : Orients U D) (tr : TransitiveOn D S)
    (fwd : ∀ u ∈ S, ∀ v ∈ S, D u v → r u < r v)
    (few : (H \ S).card ≤ 2) (i : ℕ) (hi : i + 6 ≤ H.card)
    {z : V} (hz : z ∈ H) (out : r z < i ∨ i + 6 ≤ r z) : z ∈ S := by
  by_contra miss
  obtain ⟨x, hx, lx, ux⟩ := missed_rank sym tri ord o tr fwd i (by omega)
  obtain ⟨y, hy, ly, uy⟩ := missed_rank sym tri ord o tr fwd (i+3) (by omega)
  apply (not_lt_of_ge few)
  refine two_lt_card_iff.mpr ⟨x, y, z, hx, hy, mem_sdiff.mpr ⟨hz, miss⟩, ?_, ?_, ?_⟩
  all_goals rintro rfl; omega

/-- Nine or more vertices give three disjoint triples. At order eight
the two end pairs must both be selected if there are only two omissions.
Use the blocks starting at 2 and 5, then those starting at 0 and 3.
The chord from rank 1 to rank 7 now forces a forbidden triple 0,1,7. -/
theorem forward_path (sym : ∀ u v, U u v ↔ U v u)
    (tri : ∀ x y z, U x y → U y z → ¬ U z x)
    (ord : PathOrder U H r) (size : 8 ≤ H.card)
    (special : H.card = 8 → ∃ x ∈ H, ∃ y ∈ H, r x = 1 ∧ r y = 7 ∧ U x y)
    (sub : S ⊆ H) (o : Orients U D) (tr : TransitiveOn D S)
    (fwd : ∀ u ∈ S, ∀ v ∈ S, D u v → r u < r v) :
    S.card + 3 ≤ H.card := by
  classical
  have := forward_path_bound sym tri ord sub o tr fwd
  by_contra! large
  obtain ⟨x, hx, y, hy, rx, ry, chord⟩ := special (by omega)
  obtain ⟨z, hz, rz⟩ := ord.onto 0 (by omega)
  have few : (H \ S).card ≤ 2 := by
    have := card_sdiff_add_card_eq_card sub
    omega
  have keep := outside_six sym tri ord o tr fwd few
  exact no_forward_triple sym tri o tr fwd (ord.next z hz x hx (by omega)) chord
    (by omega) (by omega) (keep 2 (by omega) hz (by omega))
    (keep 2 (by omega) hx (by omega)) (keep 0 (by omega) hy (by omega))

end GPInterval.Rank
