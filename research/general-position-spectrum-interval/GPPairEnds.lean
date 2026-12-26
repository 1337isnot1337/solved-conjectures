import GPPairClique

/-!
# Terminal cliques and path cuts

The first noncomplete path segment supplies an induced three-vertex
path and is itself transitively orientable. A terminal clique together
with the preceding two vertices supplies the low scores.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V} {r : V → ℕ}
    {i j k : ℕ} {p q : V} {A W : Finset V}

omit [Fintype V] [DecidableEq V] in
theorem trans_bound {D : Arcs V} (o : Orients U D) (sub : A ⊆ W) (tr : TransitiveOn D A) :
    A.card ≤ cap U W := by
  classical
  unfold cap
  exact Finset.le_sup (mem_filter.mpr ⟨mem_powerset.mpr sub, D, o, tr⟩)

structure Gap (U : Arcs V) (r : V → ℕ) (i k : ℕ) : Prop where
  lo : 2 ≤ k
  hi : k < i
  cl : Clique U (front r k)
  p3 : ContainsP3 U (front r (k+1))
  size : cap U (front r (k+1)) ≤ k+1
  big : k+1 ≤ cap U (front r i)

/-- Track the preceding clique and both capacity bounds in the first
noncomplete prefix argument of the cut-vertex theorem. -/
theorem first_gap (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (ord : PathOrder U univ r) (size : i ≤ Fintype.card V) (inc : ¬ Clique U (front r i)) :
    ∃ k, Gap U r i k := by
  classical
  have ex : ∃ k, ¬ Clique U (front r k) := ⟨i, inc⟩
  let k := Nat.find ex
  have ki : k ≤ i := Nat.find_min' ex inc
  have kd := ki.trans size
  have p : ContainsP3 U (front r k) :=
    (clique_or_path sym ⟨_, front_order ord k kd⟩).resolve_left (Nat.find_spec ex)
  have lo : 3 ≤ k := by
    obtain ⟨a, ha, b, hb, c, hc, ab, bc, ac, _⟩ := p
    have ab' : a ≠ b := by rintro rfl; exact loopless _ ab
    have bc' : b ≠ c := by rintro rfl; exact loopless _ bc
    have sub : ({a,b,c} : Finset V) ⊆ front r k := by simp [insert_subset_iff, ha, hb, hc]
    simpa [ab', bc', ac] using (card_le_card sub).trans_eq (card_front ord k kd)
  obtain ⟨v, _, hv⟩ := ord.onto (k-1) (by rw [card_univ]; omega)
  have split : front r k = insert v (front r (k-1)) := by
    ext x
    have same : x = v ↔ r x = r v := ⟨congrArg r, ord.inj x (mem_univ _) v (mem_univ _)⟩
    rw [mem_insert, mem_front, mem_front, same]
    omega
  have cl : Clique U (front r (k-1)) :=
    not_not.mp (Nat.find_min ex (show k-1 < k by omega))
  obtain ⟨D, o, tr⟩ := clique_add_transitive U sym loopless _ cl v
    (by rw [mem_front, hv]; exact lt_irrefl _)
  obtain ⟨_, _, sub, _, _, sz⟩ := cap_attained U D o (front r k)
  have big : k ≤ cap U (front r i) := by
    have incl : front r k ⊆ front r i := fun _ x =>
      mem_front.mpr ((mem_front.mp x).trans_le ki)
    have tr' : TransitiveOn D (front r k) := by rwa [split]
    rw [← card_front ord k kd]
    exact trans_bound o incl tr'
  refine ⟨k-1, by omega, by omega, cl, ?_, ?_, ?_⟩ <;>
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)]
  · exact p
  · exact sz.symm.trans_le ((card_le_card sub).trans_eq (card_front ord k kd))
  exact big

theorem terminal_low (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (ord : PathOrder U univ r) (size : k+2 ≤ Fintype.card V)
    (cl : Clique U (front (reverseRank r) k)) (t : ℕ) (lo : 2 ≤ t) (hi : t ≤ k+2) :
    ∃ D, Orients U D ∧ score D = t := by
  have rev := reverse_order sym ord
  obtain ⟨y, _, ey⟩ := rev.onto (k+1) (by rw [card_univ]; omega)
  obtain ⟨z, _, ez⟩ := rev.onto k (by rw [card_univ]; omega)
  have oy : y ∉ front (reverseRank r) k := by rw [mem_front, ey]; omega
  have oz : z ∉ front (reverseRank r) k := by rw [mem_front, ez]; omega
  have ne : y ≠ z := by rintro rfl; omega
  let H := insert y (insert z (front (reverseRank r) k))
  have card : H.card = k+2 := by
    unfold H
    rw [card_insert_of_notMem (by simp [ne, oy]),
      card_insert_of_notMem oz, card_front rev _ (by omega)]
  refine suffix_comparability_band U sym loopless ord H ?_
    (clique_two sym loopless cl y z oy oz ne) t lo (by rwa [card])
  intro x
  have same (u) : x = u ↔ reverseRank r x = reverseRank r u :=
    ⟨congrArg _, rev.inj _ (mem_univ _) _ (mem_univ _)⟩
  rw [card]
  simp only [H, mem_insert, mem_front, same, ey, ez]
  unfold reverseRank
  omega

omit [DecidableEq V] in
/-- The suffix of size j has its own path ranks. Its k last vertices
coincide with the first k ranks in the reverse order. -/
theorem terminal_path (sym : ∀ u v, U u v ↔ U v u)
    (ord : PathOrder U univ r) (size : j ≤ Fintype.card V) (he : k ≤ j) :
    let W := front (reverseRank r) j
    let f := fun x => r x - (Fintype.card V - j)
    PathOrder U W f ∧ W.card = j ∧ ∀ x, x ∈ front (reverseRank r) k ↔
      x ∈ W ∧ W.card ≤ f x + k := by
  intro W f
  have card : W.card = j := card_front (reverse_order sym ord) _ size
  refine ⟨middle_order ord W _ _ (Nat.sub_le _ _) le_rfl ?_, card, ?_⟩
  · intro x
    have lt : r x < Fintype.card V := by simpa using ord.lt x (mem_univ _)
    rw [mem_front]
    unfold reverseRank
    omega
  intro x
  have lt : r x < Fintype.card V := by simpa using ord.lt x (mem_univ _)
  rw [card, mem_front, mem_front]
  unfold reverseRank f
  omega

theorem cut_without_contact (base : Cut U A ∅ W p q r)
    (ne : W.Nonempty) (none : ¬ ∃ x ∈ W, U p x) : DisconnectedOn U (univ.erase q) := by
  obtain ⟨y, hy⟩ := ne
  have side (x) (hx : x ∈ univ.erase q) : x ∈ A ∨ x ∈ W := by
    rcases base.cover x with a | a | a | a
    · exact .inl a
    · exact (notMem_empty _ a).elim
    · exact .inr a
    exact ((mem_erase.mp hx).1 a).elim
  have sep (x) (hx : x ∈ A) (y) (hy : y ∈ W) (e : U x y) : False :=
    none ⟨y, hy, (base.gate x hx y hy e) ▸ e⟩
  refine ⟨↑A, p, mem_erase.mpr ⟨fun e => base.qa (e ▸ base.hp), mem_univ _⟩,
    y, mem_erase.mpr ⟨fun e => base.qw (e ▸ hy), mem_univ _⟩,
    base.hp, disjoint_left.mp base.aw.symm hy, ?_⟩
  intro x hx z hz edge
  exact ⟨fun h => (side z hz).resolve_right fun a => sep x h z a edge,
    fun h => (side x hx).resolve_right fun a => sep z h x a ((base.sym x z).mp edge)⟩

/-- For two anticomplete sides with two omitted vertices, only the
two greatest scores can exceed the sum of their capacities. -/
theorem finish_pair (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (ord : PathOrder U univ r) (left : A.Nonempty) (right : W.Nonempty)
    (dis : Disjoint A W) (size : A.card + W.card + 2 = Fintype.card V)
    (sep : ∀ x ∈ A, ∀ y ∈ W, ¬ U x y) (t : ℕ)
    (band : 2 ≤ t → t ≤ cap U univ → t ≤ cap U A + cap U W → ∃ D, Orients U D ∧ score D = t) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ := by
  obtain ⟨bound, _, top, _⟩ :=
    Track.traceable_no_consecutive U sym loopless ⟨_, ord⟩ (by omega)
  constructor
  · rintro ⟨D, o, rfl⟩
    exact bound D o
  rintro ⟨lo, hi⟩
  by_cases max : t = cap U univ
  · rwa [max]
  by_cases pen : t = cap U univ - 1
  · obtain ⟨a, ha⟩ := left
    obtain ⟨b, hb⟩ := right
    have ne : a ≠ b := fun eq => disjoint_left.mp dis ha (eq.symm ▸ hb)
    obtain ⟨_, _, _, _, _, _, ab, bc, ac, no⟩ :=
      (clique_or_path sym ⟨_, ord⟩).resolve_left
        (fun cl => sep a ha b hb (cl a (mem_univ _) b (mem_univ _) ne))
    rw [pen]
    exact penultimate U sym loopless ab bc ac no
  obtain ⟨D, o⟩ := simple_orientation U sym loopless
  have step := cap_growth U D o _ univ (subset_univ (A ∪ W))
  rw [anticomplete_cap sym o dis sep, card_sdiff_of_subset (subset_univ _),
    card_univ, card_union_of_disjoint dis] at step
  exact band lo hi (by omega)

end GPInterval.Rank.Pair
