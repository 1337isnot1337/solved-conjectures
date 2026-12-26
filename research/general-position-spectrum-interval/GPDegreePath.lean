import GPDegreeGate
import GPDegreeRotation
import GPDegreeDetour
import GPDegreeSplit

/-!
# Prefixes starting at a neighbour of a degree-two vertex

If a path P starts at p and reaches q only at its last position, each
proper prefix separates the two neighbours of x. We choose a prefix at
the target capacity. Its remaining suffix and the two paths off P and x
cover the remainder. If none contains an induced three-vertex path, the
clique bound would make the capacity too small.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [DecidableEq V] {U D : Arcs V} {P L W : Finset V}
    {r : V → ℕ} {x p q : V} {k t : ℕ}

private theorem capacity_sum (o : Orients U D) (L W : Finset V) :
    cap U (L ∪ W) ≤ cap U L + cap U W := by
  obtain ⟨S, F, sub, of', tr, sz⟩ := cap_attained U D o (L ∪ W)
  have sw : S \ L ⊆ W := fun _ h =>
    (mem_union.mp (sub (mem_sdiff.mp h).1)).resolve_left (mem_sdiff.mp h).2
  rw [← sz, ← card_inter_add_card_sdiff S L]
  exact Nat.add_le_add
    (trans_bound of' inter_subset_right fun u hu v hv w hw =>
      tr u (mem_inter.mp hu).1 v (mem_inter.mp hv).1 w (mem_inter.mp hw).1)
    (trans_bound of' sw fun u hu v hv w hw =>
      tr u (sdiff_subset hu) v (sdiff_subset hv) w (sdiff_subset hw))

/-- A set covered by three paths with no induced three-vertex path
is covered by three cliques. Keep the actual end sizes when smaller. -/
private theorem three_paths {B : Finset V} (sym : ∀ u v, U u v ↔ U v u)
    (bound : ∀ H, Clique U H → H.card ≤ k) (left : HasPath U L) (right : HasPath U W)
    (rest : HasPath U P) (eq : B = L ∪ W ∪ P) (big : min k L.card + min k W.card + k < B.card) :
    ContainsP3 U B := by
  subst B
  by_contra bad
  have small (H : Finset V) (path : HasPath U H) (sub : H ⊆ L ∪ W ∪ P) : H.card ≤ k := by
    apply bound H
    apply (clique_or_path sym path).resolve_right
    rintro ⟨a, ha, b, hb, c, hc, h⟩
    exact bad ⟨a, sub ha, b, sub hb, c, sub hc, h⟩
  have := small L left (subset_union_left.trans subset_union_left)
  have := small W right (subset_union_right.trans subset_union_left)
  have := small P rest subset_union_right
  have := card_union_le L W
  have := card_union_le (L ∪ W) P
  omega

variable [Fintype V]

private theorem choose_prefix (o : Orients U D) (ord : PathOrder U P r)
    (last : q ∈ P → r q + 1 = P.card)
    (endcap : cap U (univ \ P.erase q) ≤ t) (hi : t < cap U univ) :
    ∃ m, 0 < m ∧ m ≤ P.card ∧ q ∉ before P r m ∧ cap U (univ \ before P r m) = t := by
  classical
  let n := if q ∈ P then r q else P.card
  have nle : n ≤ P.card := by unfold n; split <;> [exact (ord.lt _ ‹q ∈ P›).le; exact le_rfl]
  have finish : before P r n = P.erase q := by
    ext y
    simp only [before, mem_filter, mem_erase, n]
    by_cases hy : y ∈ P
    · have := ord.lt _ hy
      split
      · next hq =>
          have := last hq
          have eq : y = q ↔ r y = r q := ⟨congrArg r, ord.inj _ hy _ hq⟩
          rw [ne_eq, eq]
          simp only [hy, true_and, and_true]
          omega
      · next hq =>
          have ne : y ≠ q := fun e => hq (e ▸ hy)
          simp [hy, ne, this]
    simp [hy]
  let f := fun m => cap U (univ \ before P r m)
  have fn : f n ≤ t := by simpa only [f, finish] using endcap
  have ex : ∃ m, f m ≤ t := ⟨_, fn⟩
  obtain ⟨j, eq⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find ex ≠ 0 by
    intro e
    have h := Nat.find_spec ex
    rw [e] at h
    exact hi.not_ge (by simpa [f, before] using h))
  have mn : j+1 ≤ n := by rw [← Nat.succ_eq_add_one, ← eq]; exact Nat.find_min' ex fn
  have le := mn.trans nle
  have big : t < f j := Nat.lt_of_not_le (Nat.find_min ex (by omega))
  have low : f (j+1) ≤ t := by rw [← Nat.succ_eq_add_one, ← eq]; exact Nat.find_spec ex
  refine ⟨j+1, by omega, le, ?_, le_antisymm low ?_⟩
  · intro e
    have hq := (mem_filter.mp e).1
    have := (mem_filter.mp e).2
    simp only [n, ite_eq_left hq] at mn
    omega
  obtain ⟨y, hy, ry⟩ := ord.onto j le
  have sub : univ \ before P r (j+1) ⊆ univ \ before P r j := by
    intro u hu
    simp only [before, mem_sdiff, mem_univ, true_and, mem_filter] at hu ⊢
    exact fun h => hu ⟨h.1, by omega⟩
  have dif : (univ \ before P r j) \ (univ \ before P r (j+1)) ⊆ {y} := by
    intro u hu
    simp only [before, mem_sdiff, mem_univ, true_and, mem_filter, not_not] at hu
    have lo : j ≤ r u := Nat.le_of_not_lt fun h => hu.1 ⟨hu.2.1, h⟩
    have := hu.2.2
    exact mem_singleton.mpr (ord.inj _ hu.2.1 _ hy (by omega))
  have step : f j ≤ f (j+1) + 1 :=
    (cap_growth U D o _ _ sub).trans (Nat.add_le_add_left ((card_le_card dif).trans_eq
      (card_singleton _)) _)
  change t ≤ f (j+1)
  omega

/-- Apply the degree-two argument to the prefix where the remaining
capacity first drops to the target. The second neighbour q may lie
off the path, or be its last vertex. -/
private theorem route (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (bound : ∀ H, Clique U H → H.card ≤ k)
    (ord : PathOrder U P r) (hp : p ∈ P) (first : r p = 0)
    (last : q ∈ P → r q + 1 = P.card) (adj : ∀ y, U x y ↔ y = p ∨ y = q)
    (left : HasPath U L) (right : HasPath U W)
    (out : x ∉ L ∪ W) (cover : univ \ P = insert x (L ∪ W))
    (lo : min k L.card + min k W.card + k + 2 ≤ t) (hi : t < cap U univ)
    (target : cap U L + cap U W + 2 ≤ t) : ∃ D, Orients U D ∧ score D = t := by
  obtain ⟨D, o⟩ := simple_orientation U sym loopless
  have hx : x ∉ P := by
    have : x ∈ univ \ P := by rw [cover]; exact mem_insert_self _ _
    exact (mem_sdiff.mp this).2
  have qx : q ≠ x := by
    intro e
    exact loopless x ((adj x).mpr (.inr e.symm))
  have endcap : cap U (univ \ P.erase q) ≤ t := by
    have sub : L ∪ W ⊆ univ \ P.erase q := by
      intro u hu
      have h : u ∈ univ \ P := by rw [cover]; exact mem_insert_of_mem hu
      exact mem_sdiff.mpr ⟨mem_univ _, fun e => (mem_sdiff.mp h).2 (mem_of_mem_erase e)⟩
    have dif : (univ \ P.erase q) \ (L ∪ W) ⊆ {x,q} := by
      intro u hu
      obtain ⟨h, outside⟩ := mem_sdiff.mp hu
      by_cases eq : u = q
      · simp [eq]
      have up : u ∈ univ \ P := mem_sdiff.mpr
        ⟨mem_univ _, fun e => (mem_sdiff.mp h).2 (mem_erase.mpr ⟨eq,e⟩)⟩
      rw [cover] at up
      exact mem_insert.mpr (.inl ((mem_insert.mp up).resolve_right outside))
    have := cap_growth U D o _ _ sub
    have := (card_le_card dif).trans card_le_two
    have := capacity_sum o L W
    omega
  obtain ⟨m, pos, le, hq, eq⟩ := choose_prefix o ord last endcap hi
  let A := before P r m
  have sub : A ⊆ P := filter_subset _ _
  have pa : p ∈ A := mem_filter.mpr ⟨hp, first.trans_lt pos⟩
  have xa : x ∉ A := fun e => hx (sub e)
  obtain ⟨_, back, front⟩ := path_parts ord le
  let B := (univ \ A).erase x
  have parts : B = L ∪ W ∪ (P \ A) := by
    ext u
    have part := Finset.ext_iff.mp cover u
    have excl : u = x → u ∉ L ∪ W := fun e => e.symm ▸ out
    have cut : u ∈ A → u ∈ P := @sub u
    simp only [B, mem_erase, mem_sdiff, mem_univ, true_and, mem_insert] at part ⊢
    rw [mem_union]
    grind
  have big : min k L.card + min k W.card + k < B.card := by
    obtain ⟨S, _, incl, _, _, sz⟩ := cap_attained U D o (univ \ A)
    have := card_le_card incl
    have bs : B.card + 1 = (univ \ A).card :=
      card_erase_add_one (mem_sdiff.mpr ⟨mem_univ _, xa⟩)
    change cap U (univ \ A) = t at eq
    omega
  have p3 := three_paths sym bound left right ⟨_, back⟩ parts big
  rw [← eq]
  exact degree_gate sym loopless front pa first xa hq qx adj rfl p3

/-- If the second part of the spanning path is a clique, run the
prefix construction in the other part alone, starting at p. -/
theorem one_complete (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (ord : PathOrder U univ r) (px : r p + 1 = r x) (xq : r x + 1 = r q)
    (adj : ∀ y, U x y ↔ y = p ∨ y = q)
    (bound : ∀ H, Clique U H → H.card ≤ k)
    (cl : Clique U (front (reverseRank r) (reverseRank r q + 1)))
    (lo : 2*k + 2 ≤ t) (hi : t < cap U univ) : ∃ D, Orients U D ∧ score D = t := by
  have lt (u : V) : r u < Fintype.card V := by simpa using ord.lt u (mem_univ _)
  obtain ⟨s, path, first⟩ := straight_path sym ord p
  have empty : HasPath U (∅ : Finset V) := by
    simpa [front] using (show HasPath U (front r 0) from ⟨_, front_order ord _ (by omega)⟩)
  have right := front_order (reverse_order sym ord) (reverseRank r q + 1)
    (by have := lt q; unfold reverseRank; omega)
  refine route sym loopless bound path (mem_front.mpr (by omega : r p < r p + 1))
    first (q := q) (fun h => ?_) adj empty ⟨_,right⟩ ?_ ?_ (by rw [card_empty]; omega) hi ?_
  · have := mem_front.mp h
    omega
  · have := lt q
    simp only [empty_union, mem_front, reverseRank]
    omega
  · ext u
    have eq : u = x ↔ r u = r x := ⟨congrArg r, ord.inj _ (mem_univ _) _ (mem_univ _)⟩
    have := lt u
    have := lt q
    simp only [empty_union, mem_insert, mem_sdiff, mem_univ, true_and, mem_front,
      reverseRank, eq]
    omega
  · rw [clique_cap sym loopless cl, clique_cap sym loopless
      (show Clique U ∅ by simp [Clique]), card_empty]
    have := bound _ cl
    omega

private theorem via_edge {a b : V} (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (ord : PathOrder U univ r) (px : r p + 1 = r x) (xq : r x + 1 = r q)
    (adj : ∀ y, U x y ↔ y = p ∨ y = q)
    (bound : ∀ H, Clique U H → H.card ≤ k)
    (ap : r a ≤ r p) (qb : r q ≤ r b) (edge : U a b)
    (lo : min k (front r (r a)).card +
      min k (front (reverseRank r) (reverseRank r b)).card + k + 2 ≤ t)
    (target : cap U (front r (r a)) + cap U (front (reverseRank r) (reverseRank r b)) + 2 ≤ t)
    (hi : t < cap U univ) : ∃ D, Orients U D ∧ score D = t := by
  have lt (u : V) : r u < Fintype.card V := by simpa using ord.lt u (mem_univ _)
  have rev := reverse_order sym ord
  have hq := lt q
  obtain ⟨s, path, first, last⟩ := degree_detour sym ord px xq ap qb edge
  have beforeB := lt b
  have hp : p ∈ univ \ insert x (front r (r a) ∪ front (reverseRank r) (reverseRank r b)) := by
    have ne : p ≠ x := fun e => (by omega : r p ≠ r x) (congrArg r e)
    simp only [mem_sdiff, mem_univ, true_and, mem_insert, mem_union, mem_front, reverseRank, ne, false_or]
    omega
  refine route sym loopless bound path hp first (fun _ => last) adj
    ⟨_, front_order ord _ (lt a).le⟩
    ⟨_, front_order rev _ (by unfold reverseRank; omega)⟩ ?_
    (Finset.sdiff_sdiff_eq_self (subset_univ _)) lo hi target
  simp only [mem_union, mem_front, reverseRank]
  omega

omit [Fintype V] [DecidableEq V] in
theorem triangle_clique (tri : ∀ x y z, U x y → U y z → ¬ U z x) :
    ∀ H, Clique U H → H.card ≤ 2 := by
  intro H cl
  by_contra! big
  obtain ⟨a, ha, b, hb, c, hc, ab, ac, bc⟩ := two_lt_card.mp big
  exact tri a b c (cl a ha b hb ab) (cl b hb c hc bc) (cl c hc a ha ac.symm)

omit [Fintype V] [DecidableEq V] in
theorem capacity_le_card (U : Arcs V) (H : Finset V) : cap U H ≤ H.card := by
  classical
  unfold cap
  exact Finset.sup_le fun _ h => card_le_card (mem_powerset.mp (mem_filter.mp h).1)

/-- A cross edge leaving at most t−4 vertices in the two outer segments
allows a detour, since the remaining path can contribute at most two
more vertices if it is a clique. -/
theorem short_detour {a b : V} (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (ord : PathOrder U univ r) (tri : ∀ x y z, U x y → U y z → ¬ U z x)
    (px : r p + 1 = r x) (xq : r x + 1 = r q)
    (adj : ∀ y, U x y ↔ y = p ∨ y = q)
    (ap : r a ≤ r p) (qb : r q ≤ r b) (edge : U a b)
    (close : r a + reverseRank r b + 4 ≤ t) (hi : t < cap U univ) :
    ∃ D, Orients U D ∧ score D = t := by
  have left := card_front ord (r a) (by simpa using (ord.lt a (mem_univ _)).le)
  have right := card_front (reverse_order sym ord) (reverseRank r b)
    (by unfold reverseRank; omega)
  have := capacity_le_card U (front r (r a))
  have := capacity_le_card U (front (reverseRank r) (reverseRank r b))
  exact via_edge sym loopless ord px xq adj (triangle_clique tri) ap qb edge
    (by omega) (by omega) hi

/-- If all cross edges are far enough from the two outside ends, split
the target between those ends. A closer edge provides the detour from p
to q which lowers the residual capacity sufficiently. -/
theorem degree_internal (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (ord : PathOrder U univ r) (px : r p + 1 = r x) (xq : r x + 1 = r q)
    (adj : ∀ y, U x y ↔ y = p ∨ y = q)
    (bound : ∀ H, Clique U H → H.card ≤ k)
    (lo : 3*k + 2 ≤ t) (hi : t < cap U univ) : ∃ D, Orients U D ∧ score D = t := by
  have lt (u : V) : r u < Fintype.card V := by simpa using ord.lt u (mem_univ _)
  let L := front r (r p + 1)
  let W := front (reverseRank r) (reverseRank r q + 1)
  have rev := reverse_order sym ord
  have hq := lt q
  by_cases cw : Clique U W
  · exact one_complete sym loopless ord px xq adj bound cw (by omega) hi
  by_cases cl : Clique U L
  · have back : reverseRank (reverseRank r) = r := by
      funext y
      have := lt y
      unfold reverseRank
      omega
    exact one_complete sym loopless rev (p := q) (x := x) (q := p)
      (by unfold reverseRank; omega) (by unfold reverseRank; omega)
      (fun y => (adj y).trans or_comm) bound (by rw [back]; exact cl) (by omega) hi
  have span : (r p + 1) + (reverseRank r q + 1) ≤ Fintype.card V := by
    unfold reverseRank
    omega
  have hsum : t ≤ cap U L + cap U W := by
    obtain ⟨D, o⟩ := simple_orientation U sym loopless
    have sub : univ \ (L ∪ W) ⊆ {x} := by
      intro y hy
      have := lt y
      simp only [L, W, mem_sdiff, mem_univ, true_and, mem_union, mem_front, reverseRank] at hy
      exact mem_singleton.mpr (ord.inj _ (mem_univ _) _ (mem_univ _) (by omega))
    have := (card_le_card sub).trans_eq (card_singleton _)
    have := cap_growth U D o _ _ (subset_univ (L ∪ W))
    have := capacity_sum o L W
    omega
  by_cases far : ∀ a ∈ L, ∀ b ∈ W, U a b →
      t ≤ cap U (front r (r a)) + cap U (front (reverseRank r) (reverseRank r b)) + 1
  · exact degree_split sym loopless ord span bound cl cw t (by omega) hsum far
  push Not at far
  obtain ⟨a, ha, b, hb, edge, close⟩ := far
  have ap : r a ≤ r p := Nat.le_of_lt_succ (mem_front.mp ha)
  have qb : r q ≤ r b := by
    have h := mem_front.mp hb
    unfold reverseRank at h
    omega
  exact via_edge sym loopless ord px xq adj bound ap qb edge (by omega) (by omega) hi

end GPInterval.Rank.Pair

namespace GPInterval.Rank
open Finset
open scoped Classical

variable {V : Type*} [Fintype V]

/-- In a traceable graph with a degree-two vertex and clique number at
most k, all scores from 3k+2 through the transitive capacity occur. -/
theorem traceable_degree_two_band (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (path : HasPath U univ) {k : ℕ}
    (bound : ∀ H, Pair.Clique U H → H.card ≤ k)
    (degree : ∃ x, (univ.filter (U x)).card = 2) (t : ℕ)
    (lo : 3*k + 2 ≤ t) (hi : t ≤ cap U univ) : ∃ D, Orients U D ∧ score D = t := by
  obtain ⟨x, dx⟩ := degree
  rcases lt_or_eq_of_le hi with lt | rfl
  · obtain ⟨r,p,q,ord,px,xq,adj⟩ := Pair.degree_rotation sym loopless path dx
    exact Pair.degree_internal sym loopless ord px xq adj bound lo lt
  have two := dx.symm.trans_le (card_le_univ _)
  exact (Track.traceable_no_consecutive U sym loopless path two).2.2.1

/-- Triangle-free specialization of the upper interval. -/
theorem triangle_degree_two_band (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (path : HasPath U univ)
    (tri : ∀ x y z, U x y → U y z → ¬ U z x)
    (degree : ∃ x, (univ.filter (U x)).card = 2) (t : ℕ)
    (lo : 8 ≤ t) (hi : t ≤ cap U univ) : ∃ D, Orients U D ∧ score D = t := by
  exact traceable_degree_two_band U sym loopless path (Pair.triangle_clique tri) degree t lo hi

end GPInterval.Rank
