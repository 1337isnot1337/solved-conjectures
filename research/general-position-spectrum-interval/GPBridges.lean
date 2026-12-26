import GPWeightedOrder

/-!
# General position spectra of traceable graphs with a bridge

For finite simple graphs with a Hamilton path and a bridge, the spectrum
is the full interval from two to the transitive capacity. This proves a
special case of Chandran et al., arXiv:2604.15909v1, Conjecture 4.30.

The main results are `GPInterval.Rank.traceable_bridge_spectrum` and
`GPInterval.Rank.traceable_bridge_interval`. A leaf supplies a bridge,
giving `GPInterval.Rank.traceable_leaf_spectrum` as a direct corollary.

The bridge splits the Hamilton path into two sides. We first attain scores
using an end segment on either side. For higher scores up to the full
capacity minus two, we combine segments from both ends. The two largest
scores are handled separately.
-/

/-! # Initial segments of a spanning path and scores below a bridge -/

namespace GPInterval.Rank
open Finset

variable {V : Type*} [Fintype V] {U D : Arcs V} {r : V → ℕ} {H : Finset V} {m : ℕ}

/-- The first k vertices of the path. -/
def front (r : V → ℕ) (k : ℕ) : Finset V := univ.filter fun v => r v < k

theorem mem_front {x : V} {k : ℕ} : x ∈ front r k ↔ r x < k := by simp [front]

def reverseRank (r : V → ℕ) (x : V) := Fintype.card V - 1 - r x

theorem reverse_order (sym : ∀ u v, U u v ↔ U v u) (ord : PathOrder U univ r) :
    PathOrder U univ (reverseRank r) := by
  have lt (u : V) : r u < Fintype.card V := by simpa using ord.lt u (mem_univ _)
  constructor
  · intro u _
    rw [card_univ]
    have := lt u
    unfold reverseRank
    omega
  · intro i hi
    rw [card_univ] at hi
    obtain ⟨u, hu, eq⟩ := ord.onto (Fintype.card V - 1 - i) (by rw [card_univ]; omega)
    exact ⟨u, hu, by unfold reverseRank; omega⟩
  · intro u hu v hv eq
    have := lt u
    have := lt v
    unfold reverseRank at eq
    exact ord.inj u hu v hv (by omega)
  · intro u hu v hv eq
    have := lt u
    have := lt v
    unfold reverseRank at eq
    exact (sym _ _).mpr (ord.next v hv u hu (by omega))

/-- Restrict the spanning path to ranks k through l−1. -/
theorem middle_order (ord : PathOrder U univ r) (H : Finset V) (k l : ℕ)
    (_kl : k ≤ l) (hl : l ≤ Fintype.card V) (inside : ∀ x, x ∈ H ↔ k ≤ r x ∧ r x < l) :
    PathOrder U H (fun x => r x - k) := by
  have lt (x : V) (hx : x ∈ H) : r x - k < l - k := by
    have := (inside x).mp hx
    omega
  have onto (i : ℕ) (hi : i < l - k) : ∃ u ∈ H, r u - k = i := by
    obtain ⟨u, _, eq⟩ := ord.onto (i+k) (by rw [card_univ]; omega)
    exact ⟨u, (inside u).mpr (by omega), by omega⟩
  have inj (u : V) (hu : u ∈ H) (v : V) (hv : v ∈ H) (eq : r u - k = r v - k) : u = v := by
    have := (inside u).mp hu
    have := (inside v).mp hv
    exact ord.inj u (mem_univ _) v (mem_univ _) (by omega)
  have size : H.card = l - k :=
    (card_bij (s := H) (t := range (l - k)) (fun x _ => r x - k)
      (fun x hx => mem_range.mpr (lt x hx)) inj
      (fun i hi => let ⟨u, hu, eq⟩ := onto i (mem_range.mp hi); ⟨u, hu, eq⟩)).trans
      (card_range _)
  refine ⟨?_, ?_, inj, ?_⟩
  · rw [size]
    exact lt
  · rw [size]
    exact onto
  intro u hu v hv eq
  have := (inside u).mp hu
  have := (inside v).mp hv
  exact ord.next u (mem_univ _) v (mem_univ _) (by omega)

theorem front_order (ord : PathOrder U univ r) (k : ℕ) (hk : k ≤ Fintype.card V) :
    PathOrder U (front r k) r := by
  simpa using middle_order ord (front r k) 0 k (Nat.zero_le _) hk
    (fun _ => by simp [mem_front])

theorem card_front (ord : PathOrder U univ r) (k : ℕ) (hk : k ≤ Fintype.card V) :
    (front r k).card = k := by
  refine (card_bij (t := range k) (fun x _ => r x)
    (fun _ hx => mem_range.mpr (mem_front.mp hx))
    (fun u _ v _ => ord.inj u (mem_univ _) v (mem_univ _)) ?_).trans (card_range _)
  intro i hi
  have lt := mem_range.mp hi
  obtain ⟨u, _, eq⟩ := ord.onto i (by rw [card_univ]; omega)
  exact ⟨u, mem_front.mpr (eq.trans_lt lt), eq⟩

omit [Fintype V] in
/-- On a path without an induced three-vertex path, adjacency propagates
one rank at a time until every two distinct vertices are adjacent. -/
theorem clique_or_path (sym : ∀ u v, U u v ↔ U v u) (path : HasPath U H) :
    (∀ a ∈ H, ∀ b ∈ H, a ≠ b → U a b) ∨
    ∃ a ∈ H, ∃ b ∈ H, ∃ c ∈ H, U a b ∧ U b c ∧ a ≠ c ∧ ¬ U a c := by
  apply or_iff_not_imp_right.mpr
  intro no
  obtain ⟨f, ord⟩ := path
  have up (a : V) (ha : a ∈ H) (c : V) (hc : c ∈ H) (lt : f a < f c) : U a c := by
    induction eqn : f c generalizing c with
    | zero => omega
    | succ n ih =>
      by_cases e : f a = n
      · exact ord.next a ha c hc (by omega)
      obtain ⟨b, hb, nb⟩ := ord.onto n (by have := ord.lt c hc; omega)
      have ab := ih b hb (by omega) nb
      have bc := ord.next b hb c hc (by omega)
      have ac : a ≠ c := fun eq => (ne_of_lt lt) (congrArg f eq)
      by_contra gap
      exact no ⟨a, ha, b, hb, c, hc, ab, bc, ac, gap⟩
  intro a ha c hc ne
  rcases lt_trichotomy (f a) (f c) with lt | eq | gt
  · exact up _ ha _ hc lt
  · exact (ne (ord.inj a ha c hc eq)).elim
  exact (sym a c).mpr (up _ hc _ ha gt)

omit [Fintype V] in
private theorem capacity_lower (o : Orients U D) (trans : TransitiveOn D H) :
    H.card ≤ cap U H := by
  classical
  unfold cap
  exact Finset.le_sup (mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl H), D, o, trans⟩)

/-- The increasing orientation in any numbering is transitive on a clique. -/
theorem clique_cap (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (clique : ∀ a ∈ H, ∀ b ∈ H, a ≠ b → U a b) : cap U H = H.card := by
  classical
  let f := Fintype.equivFin V
  let E : Arcs V := fun u v => U u v ∧ f u < f v
  have o : Orients U E := by
    intro u v
    refine ⟨And.left, fun h h' => lt_asymm h.2 h'.2, ?_⟩
    intro e
    rcases lt_trichotomy (f u) (f v) with lt | eq | gt
    · exact .inl ⟨e, lt⟩
    · exact (loopless v (f.injective eq ▸ e)).elim
    exact .inr ⟨(sym u v).mp e, gt⟩
  have trans : TransitiveOn E H := by
    intro u hu v _ w hw uv vw
    have lt := uv.2.trans vw.2
    exact ⟨clique u hu w hw (fun eq => (ne_of_lt lt) (congrArg f eq)), lt⟩
  obtain ⟨R, _, sub, _, _, eq⟩ := cap_attained U E o H
  exact le_antisymm (eq ▸ card_le_card sub) (capacity_lower o trans)

omit [Fintype V] in
/-- A bridge directed forward prevents every walk from crossing backwards. -/
theorem bridge_walk (o : Orients U D)
    (bridge : ∀ x y, m ≤ r x → r y < m → U x y → r y + 1 = r x)
    (step : ∀ u v, r u + 1 = m → r v = m → D u v) {x y : V} {n : ℕ}
    (hx : m ≤ r x) (w : Walk D n x y) : m ≤ r y := by
  induction n generalizing x with
  | zero => exact (show x = y from w) ▸ hx
  | succ n ih =>
    obtain ⟨v, xv, vy⟩ := w
    refine ih (x := v) ?_ vy
    by_contra! lt
    have eq := bridge x v hx lt ((o x v).1 xv)
    exact (o x v).2.1 xv (step v x (by omega) (by omega))

variable [DecidableEq V]

/-- As the initial segment grows, its transitive capacity never skips an integer. -/
theorem prefix_cut (ord : PathOrder U univ r) (o : Orients U D) (k t : ℕ)
    (hk : k ≤ Fintype.card V) (ht : t ≤ cap U (front r k)) :
    ∃ i ≤ k, cap U (front r i) = t := by
  induction k with
  | zero =>
    obtain ⟨_, _, sub, _, _, size⟩ := cap_attained U D o (front r 0)
    have := card_le_card sub
    have := card_front ord 0 hk
    exact ⟨0, le_rfl, by omega⟩
  | succ k ih =>
    by_cases h : t ≤ cap U (front r k)
    · obtain ⟨i, hi, eq⟩ := ih (by omega) h
      exact ⟨i, by omega, eq⟩
    have sub : front r k ⊆ front r (k+1) :=
      fun _ hv => mem_front.mpr (Nat.lt_succ_of_lt (mem_front.mp hv))
    have step := cap_growth U D o _ _ sub
    rw [card_sdiff_of_subset sub, card_front ord _ hk, card_front ord k (by omega)] at step
    exact ⟨k+1, le_rfl, by omega⟩

variable {R P : Finset V}

theorem bridge_closed (s : Bip.State U H D) {x y : V} {n : ℕ}
    (hx : x ∈ H) (w : Walk D n x y) : y ∈ H := by
  induction n generalizing x with
  | zero => exact (show x = y from w) ▸ hx
  | succ n ih =>
    obtain ⟨z, e, tail⟩ := w
    exact ih (s.closed hx e) tail

/-- Add two vertices of the path when each reachable selected vertex in H
can be reached directly from either added vertex that reaches it. -/
theorem bridge_enlarge (s : Bip.State U H D) (sub : R ⊆ H) (g : General D R)
    (out : ∀ a ∈ P, a ∉ H) (two : P.card ≤ 2)
    (direct : ∀ a ∈ P, ∀ c ∈ R, ∀ n, Walk D n a c → D a c) :
    General D (P ∪ R) := by
  rintro a ha b hb c hc ab bc ac ⟨m, n, p, q, shortest⟩
  rcases mem_union.mp ha with ap | ar
  · rcases mem_union.mp hc with cp | cr
    · have bp := (mem_union.mp hb).resolve_right fun br => out c cp (bridge_closed s (sub br) q)
      exact (not_lt_of_ge two)
        (two_lt_card_iff.mpr ⟨a, b, c, ap, bp, cp, ab, ac, bc⟩)
    have hm : 0 < m := by cases m with
                          | zero => exact (ab p).elim
                          | succ k => exact Nat.succ_pos _
    have hn : 0 < n := by cases n with
                          | zero => exact (bc q).elim
                          | succ k => exact Nat.succ_pos _
    exact shortest 1 (by omega) ⟨c, direct a ap c cr (m+n) (Two.append p q), rfl⟩
  have bh := bridge_closed s (sub ar) p
  have ch := bridge_closed s bh q
  have br := (mem_union.mp hb).resolve_left fun bp => out b bp bh
  have cr := (mem_union.mp hc).resolve_left fun cp => out c cp ch
  exact g a ar b br c cr ab bc ac ⟨m, n, p, q, shortest⟩

/-- The far endpoint of the bridge cannot reach the initial segment. We
can select it, and also the first vertex of the geodesic if that vertex
is adjacent to the entire initial segment. -/
private theorem front_bonus (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (ord : PathOrder U univ r) (hm : m < Fintype.card V)
    (bridge : ∀ x y, m ≤ r x → r y < m → U x y → r y + 1 = r x)
    (k : ℕ) (hk : k < m) :
    ∃ E, Bip.State U (front r k) E ∧ cap U (front r k) + 1 ≤ score E ∧
      ∀ p, r p = k → (∀ z ∈ front r k, U p z) → cap U (front r k) + 2 ≤ score E := by
  have path := middle_order ord (univ \ front r k) k (Fintype.card V) (by omega) le_rfl
    (fun x => by
      have lt : r x < Fintype.card V := by simpa using ord.lt x (mem_univ _)
      simp [mem_front, lt])
  obtain ⟨E, R, st, rank, sub, size, gen⟩ := initial U sym loopless _ path
  have step (u v : V) (hu : r u + 1 = m) (hv : r v = m) : E u v := by
    apply rank.next u _ v _ (by omega)
    · simp [mem_front]; omega
    · simp [mem_front]; omega
  obtain ⟨q, _, eq⟩ := ord.onto m (by rw [card_univ]; omega)
  have nq : q ∉ front r k := by simp [mem_front, eq, hk.le]
  have far (z : V) (hz : z ∈ R) (n : ℕ) (w : Walk E n q z) : E q z := by
    have := bridge_walk st.o bridge step eq.ge w
    have := mem_front.mp (sub hz)
    omega
  refine ⟨E, st, ?_, ?_⟩
  · have out (v : V) (h : v ∈ ({q} : Finset V)) : v ∉ front r k := (mem_singleton.mp h).symm ▸ nq
    have g := bridge_enlarge st sub gen out (by simp)
      (fun v h => (mem_singleton.mp h).symm ▸ far)
    have dis : Disjoint {q} R := disjoint_left.mpr fun _ h h' => out _ h (sub h')
    have := score_bound E _ g
    rw [card_union_of_disjoint dis, card_singleton, size] at this
    omega
  intro p hp adj
  have np : p ∉ front r k := by simp [mem_front, hp]
  have ne : p ≠ q := by rintro rfl; omega
  have out (v : V) (h : v ∈ ({p,q} : Finset V)) : v ∉ front r k := by
    rcases mem_insert.mp h with rfl | h
    · exact np
    exact (mem_singleton.mp h).symm ▸ nq
  have g : General E ({p,q} ∪ R) := by
    refine bridge_enlarge st sub gen out card_le_two ?_
    intro v h z hz n w
    rcases mem_insert.mp h with rfl | h
    · exact st.into np (sub hz) (adj z (sub hz))
    rw [mem_singleton.mp h] at w ⊢
    exact far z hz n w
  have dis : Disjoint {p,q} R := disjoint_left.mpr fun _ h h' => out _ h (sub h')
  have := score_bound E _ g
  rw [card_union_of_disjoint dis, card_pair ne, size] at this
  omega

/-- Let the sole edge across a split of the Hamilton path join ranks m−1
and m. Every score through one above the capacity of the vertices strictly
before the first endpoint is attained. -/
theorem bridge_low (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (ord : PathOrder U univ r) (m : ℕ) (hm : m < Fintype.card V)
    (bridge : ∀ x y, m ≤ r x → r y < m → U x y → r y + 1 = r x)
    (t : ℕ) (lo : 2 ≤ t) (hi : t ≤ cap U (front r (m-1)) + 1) :
    ∃ D, Orients U D ∧ score D = t := by
  obtain ⟨G, o⟩ := simple_orientation U sym loopless
  obtain ⟨k, bound, eq⟩ := prefix_cut ord o (m-1) (t-1) (by omega) (by omega)
  have size := card_front ord k (by omega)
  have pos : 0 < k := by
    obtain ⟨_, _, sub, _, _, card⟩ := cap_attained U G o (front r k)
    have := card_le_card sub
    omega
  rcases clique_or_path sym ⟨r, front_order ord k (by omega)⟩ with clique |
    ⟨a, ha, b, hb, c, hc, ab, bc, ac, gap⟩
  · -- Move the last clique vertex into the geodesic and select both path vertices.
    have full := clique_cap sym loopless clique
    have sub : front r (k-1) ⊆ front r k :=
      fun _ hx => mem_front.mpr (lt_of_lt_of_le (mem_front.mp hx) (Nat.sub_le k 1))
    have small := clique_cap (H := front r (k-1)) sym loopless
      (fun u hu v hv => clique u (sub hu) v (sub hv))
    have card := card_front ord (k-1) (by omega)
    obtain ⟨p, _, hp⟩ := ord.onto (k-1) (by rw [card_univ]; omega)
    obtain ⟨E, st, _, both⟩ := front_bonus sym loopless ord hm bridge (k-1) (by omega)
    have low := both p hp (fun z hz =>
      clique p (mem_front.mpr (by omega)) z (sub hz)
        (fun e => by have := mem_front.mp hz; subst z; omega))
    have high := st.bound
    exact ⟨E, st.o, by omega⟩
  -- Otherwise the induced three-vertex path and the ordered sink criterion suffice.
  obtain ⟨_, st, low, _⟩ := front_bonus sym loopless ord hm bridge k (by omega)
  obtain ⟨E, oe, scoreE⟩ := cut_score U sym loopless _ ha hb hc ab bc ac gap st low
  exact ⟨E, oe, by omega⟩

end GPInterval.Rank

/-! # Scores using both ends of the Hamilton path -/

namespace GPInterval.Rank
open Finset

variable {V : Type*} {U D : Arcs V} {A B S : Finset V}

private theorem bridge_trans_sub (tr : TransitiveOn D S) (sub : A ⊆ S) : TransitiveOn D A :=
  fun u hu v hv w hw => tr u (sub hu) v (sub hv) w (sub hw)

private theorem bridge_trans_le (o : Orients U D) (sub : S ⊆ A) (tr : TransitiveOn D S) :
    S.card ≤ cap U A := by
  classical
  unfold cap
  exact Finset.le_sup (mem_filter.mpr ⟨mem_powerset.mpr sub, D, o, tr⟩)

variable [DecidableEq V]

private theorem bridge_cap_le (o : Orients U D) (A B : Finset V) :
    cap U (A ∪ B) ≤ cap U A + cap U B := by
  obtain ⟨T, E, sub, oe, tr, sz⟩ := cap_attained U D o (A ∪ B)
  have subB : T \ A ⊆ B := fun x h =>
    (mem_union.mp (sub (mem_sdiff.mp h).1)).resolve_left (mem_sdiff.mp h).2
  have a := bridge_trans_le oe (show T ∩ A ⊆ A from inter_subset_right)
    (bridge_trans_sub tr inter_subset_left)
  have b := bridge_trans_le oe subB (bridge_trans_sub tr sdiff_subset)
  have := card_inter_add_card_sdiff T A
  omega

/-- Orient each side optimally. A two-edge path within the union must
stay on one side, so the two transitive sets can be combined. -/
private theorem bridge_cap_add (sym : ∀ u v, U u v ↔ U v u) (o : Orients U D)
    (dis : Disjoint A B) (sep : ∀ a ∈ A, ∀ b ∈ B, ¬ U a b) :
    cap U (A ∪ B) = cap U A + cap U B := by
  apply le_antisymm (bridge_cap_le o A B)
  obtain ⟨X, E, sx, oe, tx, cx⟩ := cap_attained U D o A
  obtain ⟨Y, F, sy, of', ty, cy⟩ := cap_attained U D o B
  let G : Arcs V := fun u v => if u ∈ A ∧ v ∈ A then E u v else F u v
  have og : Orients U G := by
    intro u v
    by_cases h : u ∈ A ∧ v ∈ A
    · simpa [G, h.1, h.2] using oe u v
    have h' : ¬ (v ∈ A ∧ u ∈ A) := fun e => h e.symm
    simpa [G, h, h'] using of' u v
  have out (u : V) (hu : u ∈ Y) : u ∉ A := fun e => disjoint_left.mp dis e (sy hu)
  have tr : TransitiveOn G (X ∪ Y) := by
    intro u hu v hv w hw uv vw
    rcases mem_union.mp hv with vx | vy
    · have ux := (mem_union.mp hu).resolve_right fun uy =>
        sep v (sx vx) u (sy uy) ((sym u v).mp ((og u v).1 uv))
      have wx := (mem_union.mp hw).resolve_right fun wy =>
        sep v (sx vx) w (sy wy) ((og v w).1 vw)
      simp only [G, sx ux, sx vx, sx wx, and_self, ite_true] at uv vw ⊢
      exact tx u ux v vx w wx uv vw
    · have uy := (mem_union.mp hu).resolve_left fun ux =>
        sep u (sx ux) v (sy vy) ((og u v).1 uv)
      have wy := (mem_union.mp hw).resolve_left fun wx =>
        sep w (sx wx) v (sy vy) ((sym v w).mp ((og v w).1 vw))
      simp only [G, out u uy, out v vy, false_and, ite_false] at uv vw ⊢
      exact ty u uy v vy w wy uv vw
  have sum := bridge_trans_le og (union_subset_union sx sy) tr
  rwa [card_union_of_disjoint (dis.mono sx sy), cx, cy] at sum

variable [Fintype V] {H : Finset V}

/-- A state uses at most the transitive capacity of H off its geodesic. -/
private theorem bridge_state_bound (s : Bip.State U H D) : score D ≤ cap U H + 2 := by
  obtain ⟨T, gen, sz⟩ := score_max D
  have g : General D (T ∩ H) :=
    fun a ha b hb c hc => gen a (mem_inter.mp ha).1 b (mem_inter.mp hb).1 c (mem_inter.mp hc).1
  have := cap_upper U D s.o H (T ∩ H) inter_subset_right g
  have := s.path_count gen
  have := card_inter_add_card_sdiff T H
  omega

variable {r : V → ℕ} {m i j : ℕ}

omit [DecidableEq V] in
private theorem bridge_lt (ord : PathOrder U univ r) (x : V) : r x < Fintype.card V := by
  simpa using ord.lt x (mem_univ _)

omit [DecidableEq V] in
private theorem bridge_rev_rev (ord : PathOrder U univ r) :
    reverseRank (reverseRank r) = r := by
  funext x
  have := bridge_lt ord x
  unfold reverseRank
  omega

omit [DecidableEq V] in
private theorem bridge_rev (sym : ∀ u v, U u v ↔ U v u) (ord : PathOrder U univ r)
    (bridge : ∀ x y, m ≤ r x → r y < m → U x y → r y + 1 = r x) :
    ∀ x y, Fintype.card V - m ≤ reverseRank r x → reverseRank r y < Fintype.card V - m →
      U x y → reverseRank r y + 1 = reverseRank r x := by
  intro x y hx hy xy
  have := bridge_lt ord x
  have := bridge_lt ord y
  unfold reverseRank at hx hy ⊢
  have := bridge y x (by omega) (by omega) ((sym x y).mp xy)
  omega

omit [DecidableEq V] in
private theorem bridge_separate (sym : ∀ u v, U u v ↔ U v u)
    (bridge : ∀ x y, m ≤ r x → r y < m → U x y → r y + 1 = r x)
    (hi : i ≤ m - 1) (hj : j ≤ Fintype.card V - m - 1) :
    Disjoint (front r i) (front (reverseRank r) j) ∧
    ∀ a ∈ front r i, ∀ b ∈ front (reverseRank r) j, ¬ U a b := by
  have left (a : V) (ha : a ∈ front r i) : r a + 1 < m := by
    have := mem_front.mp ha
    omega
  have right (b : V) (hb : b ∈ front (reverseRank r) j) : m < r b := by
    have := mem_front.mp hb
    unfold reverseRank at this
    omega
  refine ⟨disjoint_left.mpr ?_, ?_⟩
  · intro x hx hy
    have := left x hx
    have := right x hy
    omega
  intro a ha b hb ab
  have := left a ha
  have := right b hb
  have := bridge b a (by omega) (by omega) ((sym a b).mp ab)
  omega

private theorem bridge_middle (ord : PathOrder U univ r)
    (span : i + j ≤ Fintype.card V) :
    PathOrder U (univ \ (front r i ∪ front (reverseRank r) j)) (fun x => r x - i) := by
  apply middle_order ord _ i (Fintype.card V - j) (by omega) (by omega)
  intro x
  have := bridge_lt ord x
  simp only [mem_sdiff, mem_univ, true_and, mem_union, mem_front, reverseRank]
  omega

/-- If one end segment is complete, move its first two vertices onto the
geodesic directed toward that end. They cannot reach the opposite end, and
each points directly to every vertex left in the clique. -/
private theorem bridge_clique (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (ord : PathOrder U univ r) (hm : 1 ≤ m) (mn : m < Fintype.card V)
    (bridge : ∀ x y, m ≤ r x → r y < m → U x y → r y + 1 = r x)
    (hi : i ≤ m - 1) (hj : j ≤ Fintype.card V - m - 1)
    (big : 2 ≤ cap U (front (reverseRank r) j))
    (clique : ∀ a ∈ front (reverseRank r) j, ∀ b ∈ front (reverseRank r) j, a ≠ b → U a b) :
    ∃ D, Orients U D ∧ score D = cap U (front r i) + cap U (front (reverseRank r) j) := by
  let C := front (reverseRank r) j
  let B := front (reverseRank r) (j-2)
  let H := front r i ∪ B
  let P := C \ B
  have rev := reverse_order sym ord
  have szC : C.card = j := card_front rev j (by omega)
  have szB : B.card = j-2 := card_front rev _ (by omega)
  have capC : cap U C = j := (clique_cap sym loopless clique).trans szC
  change 2 ≤ cap U C at big
  have bc : B ⊆ C := by
    intro x hx
    have := mem_front.mp hx
    exact mem_front.mpr (by omega)
  have szP : P.card = 2 := by
    rw [show P = C \ B from rfl, card_sdiff_of_subset bc, szC, szB]
    omega
  have capB : cap U B = j-2 :=
    (clique_cap sym loopless (fun a ha b hb => clique a (bc ha) b (bc hb))).trans szB
  have path : PathOrder U (univ \ H) (fun x => r x - i) := bridge_middle ord (by omega)
  obtain ⟨E, R, s, rank, sub, size, gen⟩ := initial U sym loopless H path
  obtain ⟨dis, sep⟩ := bridge_separate sym bridge hi (show j-2 ≤ Fintype.card V - m - 1 by omega)
  have capH : cap U H = cap U (front r i) + (j-2) := by
    rw [show H = front r i ∪ B from rfl, bridge_cap_add sym s.o dis sep, capB]
  have inside (x : V) (hx : r x + 1 = m ∨ r x = m) : x ∈ univ \ H := by
    simp only [H, B, mem_sdiff, mem_univ, true_and, mem_union, mem_front, reverseRank]
    omega
  have step (u v : V) (hu : r u + 1 = m) (hv : r v = m) : E u v :=
    rank.next u (inside u (.inl hu)) v (inside v (.inr hv)) (by omega)
  have right (x : V) (hx : x ∈ P) : m ≤ r x := by
    have := mem_front.mp (mem_sdiff.mp hx).1
    unfold reverseRank at this
    omega
  have out (a : V) (ha : a ∈ P) : a ∉ H := by
    intro h
    have := mem_front.mp ((mem_union.mp h).resolve_right (mem_sdiff.mp ha).2)
    have := right a ha
    omega
  have direct (a : V) (ha : a ∈ P) (c : V) (hc : c ∈ R) (n : ℕ) (w : Walk E n a c) :
      E a c := by
    have := bridge_walk s.o bridge step (right a ha) w
    have cb := (mem_union.mp (sub hc)).resolve_left fun h => by
      have := mem_front.mp h
      omega
    exact s.into (out a ha) (sub hc)
      (clique a (mem_sdiff.mp ha).1 c (bc cb) (fun eq => out a ha (eq.symm ▸ sub hc)))
  have g := bridge_enlarge s sub gen out szP.le direct
  have low := score_bound E _ g
  have pr : Disjoint P R := disjoint_left.mpr fun _ ha hr => out _ ha (sub hr)
  rw [card_union_of_disjoint pr, szP, size] at low
  have high := bridge_state_bound s
  refine ⟨E, s.o, ?_⟩
  change score E = cap U (front r i) + cap U C
  omega

/-- Interleave the two excluding orders using even and odd ranks.
A missing score would force an ordered transitive set losing at most
one vertex in total, whereas the two parts each lose at least one. -/
private theorem bridge_two_paths (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (dis : Disjoint A B) (sep : ∀ a ∈ A, ∀ b ∈ B, ¬ U a b)
    (path : HasPath U (univ \ (A ∪ B)))
    (left : ∃ a ∈ A, ∃ b ∈ A, ∃ c ∈ A, U a b ∧ U b c ∧ a ≠ c ∧ ¬ U a c)
    (right : ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, U a b ∧ U b c ∧ a ≠ c ∧ ¬ U a c) :
    ∃ D, Orients U D ∧ score D = cap U A + cap U B := by
  by_contra miss
  obtain ⟨_, ha, _, hb, _, hc, ab, bc, ac, no⟩ := left
  obtain ⟨f, fi, fx⟩ := excluding_order U sym loopless A ha hb hc ab bc ac no
  obtain ⟨_, hx, _, hy, _, hz, xy, yz, xz, gap⟩ := right
  obtain ⟨g, gi, gx⟩ := excluding_order U sym loopless B hx hy hz xy yz xz gap
  let q (v : V) := if v ∈ A then 2 * f v else 2 * g v + 1
  have qi (u : V) (hu : u ∈ A ∪ B) (v : V) (hv : v ∈ A ∪ B) (eq : q u = q v) : u = v := by
    by_cases ua : u ∈ A <;> by_cases va : v ∈ A <;> simp only [q, ua, va, ite_true, ite_false] at eq
    · exact fi u ua v va (by omega)
    · omega
    · omega
    exact gi u ((mem_union.mp hu).resolve_left ua) v ((mem_union.mp hv).resolve_left va) (by omega)
  obtain ⟨_, ord⟩ := path
  obtain ⟨D, R, st, _, _, size, gen⟩ := initial U sym loopless _ ord
  have low := score_bound D R gen
  rw [size, bridge_cap_add sym st.o dis sep] at low
  obtain ⟨T, sub, E, o, tr, fwd, sz⟩ :=
    selected_order U sym _ q qi st low (fun F ofF eq => miss ⟨F, ofF, eq⟩)
  have lessA : (T ∩ A).card < cap U A := by
    apply fx _ inter_subset_right E o (bridge_trans_sub tr inter_subset_left)
    intro u hu v hv uv
    obtain ⟨ut, ua⟩ := mem_inter.mp hu
    obtain ⟨vt, va⟩ := mem_inter.mp hv
    have := fwd u ut v vt uv
    simp only [q, ua, va, ite_true] at this
    omega
  have subB : T \ A ⊆ B := fun _ h =>
    (mem_union.mp (sub (mem_sdiff.mp h).1)).resolve_left (mem_sdiff.mp h).2
  have lessB : (T \ A).card < cap U B := by
    apply gx _ subB E o (bridge_trans_sub tr sdiff_subset)
    intro u hu v hv uv
    obtain ⟨ut, ua⟩ := mem_sdiff.mp hu
    obtain ⟨vt, va⟩ := mem_sdiff.mp hv
    have := fwd u ut v vt uv
    simp only [q, ua, va, ite_false] at this
    omega
  have := card_inter_add_card_sdiff T A
  omega

/-- Two end segments of capacity at least two contribute the sum of their
capacities as an exact score. -/
private theorem bridge_ends (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (ord : PathOrder U univ r) (hm : 1 ≤ m) (mn : m < Fintype.card V)
    (bridge : ∀ x y, m ≤ r x → r y < m → U x y → r y + 1 = r x)
    (hi : i ≤ m - 1) (hj : j ≤ Fintype.card V - m - 1)
    (left : 2 ≤ cap U (front r i)) (right : 2 ≤ cap U (front (reverseRank r) j)) :
    ∃ D, Orients U D ∧ score D = cap U (front r i) + cap U (front (reverseRank r) j) := by
  have rev := reverse_order sym ord
  rcases clique_or_path sym ⟨_, front_order rev j (by omega)⟩ with clique | rightPath
  · exact bridge_clique sym loopless ord hm mn bridge hi hj right clique
  rcases clique_or_path sym ⟨_, front_order ord i (by omega)⟩ with clique | leftPath
  · rw [Nat.add_comm]
    have back := bridge_rev sym ord bridge
    have step := bridge_clique (j := i) sym loopless rev (by omega) (by omega) back hj (by omega)
    rw [bridge_rev_rev ord] at step
    exact step left clique
  obtain ⟨dis, sep⟩ := bridge_separate sym bridge hi hj
  exact bridge_two_paths sym loopless dis sep ⟨_, bridge_middle ord (by omega)⟩ leftPath rightPath

/-- Delete the two bridge endpoints. Keeping the entire initial segment,
grow the final one just enough to make the two capacities sum to t.
Both are at least two when neither one-sided construction suffices. -/
private theorem bridge_high (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (ord : PathOrder U univ r) (hm : 1 ≤ m) (mn : m < Fintype.card V)
    (bridge : ∀ x y, m ≤ r x → r y < m → U x y → r y + 1 = r x)
    (t : ℕ) (hi : t + 2 ≤ cap U univ)
    (left : cap U (front r (m-1)) + 1 < t)
    (right : cap U (front (reverseRank r) (Fintype.card V - m - 1)) + 1 < t) :
    ∃ D, Orients U D ∧ score D = t := by
  obtain ⟨D, o⟩ := simple_orientation U sym loopless
  have rev := reverse_order sym ord
  let A := front r (m-1)
  let B := front (reverseRank r) (Fintype.card V - m - 1)
  change cap U A + 1 < t at left
  change cap U B + 1 < t at right
  have dis : Disjoint A B := (bridge_separate sym bridge le_rfl le_rfl).1
  have enough : t ≤ cap U A + cap U B := by
    have ca : A.card = m-1 := card_front ord _ (by omega)
    have cb : B.card = Fintype.card V - m - 1 := card_front rev _ (by omega)
    have step := cap_growth U D o _ univ (subset_univ (A ∪ B))
    rw [card_sdiff_of_subset (subset_univ _), card_univ, card_union_of_disjoint dis, ca, cb] at step
    have := bridge_cap_le o A B
    omega
  obtain ⟨j, hj, size⟩ := prefix_cut rev o (Fintype.card V - m - 1)
    (t - cap U A) (by omega) (by change _ ≤ cap U B; omega)
  obtain ⟨E, oe, scoreE⟩ := bridge_ends sym loopless ord hm mn bridge (i := m-1) le_rfl hj
    (by change 2 ≤ cap U A; omega) (by omega)
  rw [size] at scoreE
  exact ⟨E, oe, scoreE.trans (Nat.add_sub_of_le (by change cap U A ≤ t; omega))⟩

/-- Assemble the one-sided and two-sided constructions for a Hamilton
path with a single edge crossing between ranks below m and ranks at least m. -/
private theorem bridge_order_spectrum (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (ord : PathOrder U univ r)
    (hm : 1 ≤ m) (mn : m < Fintype.card V)
    (bridge : ∀ x y, m ≤ r x → r y < m → U x y → r y + 1 = r x)
    (t : ℕ) : (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ := by
  have path : HasPath U univ := ⟨r, ord⟩
  obtain ⟨bounds, two, top, _⟩ :=
    Track.traceable_no_consecutive U sym loopless path (by omega)
  constructor
  · rintro ⟨D, o, rfl⟩
    exact bounds D o
  rintro ⟨lo, hi⟩
  by_cases eq : t = 2
  · exact eq.symm ▸ two
  by_cases max : t = cap U univ
  · exact max.symm ▸ top
  by_cases pen : t = cap U univ - 1
  · rw [pen]
    rcases clique_or_path sym path with clique | ⟨_, _, _, _, _, _, ab, bc, ac, no⟩
    · have size := clique_cap sym loopless clique
      rw [card_univ] at size
      obtain ⟨x, hx, ex⟩ := ord.onto (Fintype.card V - 1) (by rw [card_univ]; omega)
      obtain ⟨y, hy, ey⟩ := ord.onto 0 (by rw [card_univ]; omega)
      have ne : x ≠ y := fun e => by rw [e] at ex; omega
      have := bridge x y (by omega) (by omega) (clique x hx y hy ne)
      omega
    exact penultimate U sym loopless ab bc ac no
  by_cases left : t ≤ cap U (front r (m-1)) + 1
  · exact bridge_low U sym loopless ord m mn bridge t lo left
  by_cases right : t ≤ cap U (front (reverseRank r) (Fintype.card V - m - 1)) + 1
  · exact bridge_low U sym loopless (reverse_order sym ord) (Fintype.card V - m)
      (by omega) (bridge_rev sym ord bridge) t lo right
  exact bridge_high sym loopless ord hm mn bridge t (by omega) (lt_of_not_ge left) (lt_of_not_ge right)

end GPInterval.Rank

/-! # From the cut to the Hamilton path

A bridge is an edge that is the sole edge of some nontrivial cut.
Its position in a Hamilton path follows from that cut alone. -/

namespace GPInterval.Rank
open Finset

variable {V : Type*} [Fintype V] {U : Arcs V} {r : V → ℕ} {C : Set V} {a b : V}

/-- A path segment from C to its complement has a consecutive pair
crossing in that direction. -/
private theorem bridge_cross (ord : PathOrder U univ r) (ha : a ∈ C) (hb : b ∉ C)
    (lt : r a < r b) : ∃ x ∈ C, ∃ y ∉ C, U x y ∧ r x + 1 = r y := by
  induction index : r b generalizing b with
  | zero => omega
  | succ n ih =>
    obtain ⟨x, hx, eq⟩ := ord.onto n (by have := ord.lt b (mem_univ _); omega)
    by_cases inside : x ∈ C
    · have step : r x + 1 = r b := by omega
      exact ⟨x, inside, b, hb, ord.next x hx b (mem_univ _) step, step⟩
    have ne : r a ≠ r x := fun e =>
      inside ((ord.inj a (mem_univ _) x hx e) ▸ ha)
    exact ih inside (by omega) eq

/-- If the endpoint in C is earlier, every vertex of C comes before every
vertex outside C. A crossing in the reverse direction would have to use
the same pair of vertices in the reverse order. -/
private theorem bridge_position (sym : ∀ u v, U u v ↔ U v u)
    (ord : PathOrder U univ r) (ha : a ∈ C) (hb : b ∉ C)
    (unique : ∀ x ∈ C, ∀ y ∉ C, U x y → x = a ∧ y = b) (lt : r a < r b) :
    ∃ m, 1 ≤ m ∧ m < Fintype.card V ∧
      ∀ x y, m ≤ r x → r y < m → U x y → r y + 1 = r x := by
  obtain ⟨u, hu, v, hv, uv, step⟩ := bridge_cross ord ha hb lt
  obtain ⟨rfl, rfl⟩ := unique u hu v hv uv
  have before (x : V) (hx : x ∈ C) (y : V) (hy : y ∉ C) : r x < r y := by
    rcases lt_trichotomy (r x) (r y) with h | h | h
    · exact h
    · exact (hy (ord.inj x (mem_univ _) y (mem_univ _) h ▸ hx)).elim
    obtain ⟨w, hw, z, hz, wz, rev⟩ :=
      bridge_cross (C := Cᶜ) ord hy (fun h => h hx) h
    obtain ⟨ez, ew⟩ := unique z (not_not.mp hz) w hw ((sym w z).mp wz)
    rw [ez, ew] at rev
    omega
  refine ⟨r v, by omega, bridge_lt ord v, ?_⟩
  intro x y hx hy xy
  have out : x ∉ C := fun e => hx.not_gt (before x e v hv)
  have inside : y ∈ C := by
    by_contra e
    have := before u hu y e
    omega
  obtain ⟨ey, ex⟩ := unique y inside x out ((sym x y).mp xy)
  rwa [ey, ex]

/-- In any finite simple graph with a Hamilton path and a bridge, the
general position scores of orientations run from two to the transitive
capacity, inclusive. The cut has exactly one crossing edge a b. -/
theorem traceable_bridge_spectrum (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (path : HasPath U univ)
    (cut : ∃ A : Set V, ∃ a ∈ A, ∃ b ∉ A, U a b ∧
      ∀ x ∈ A, ∀ y ∉ A, U x y → x = a ∧ y = b) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ := by
  classical
  obtain ⟨r, ord⟩ := path
  obtain ⟨A, a, ha, b, hb, _, unique⟩ := cut
  have index : ∃ m, 1 ≤ m ∧ m < Fintype.card V ∧
      ∀ x y, m ≤ r x → r y < m → U x y → r y + 1 = r x := by
    rcases lt_trichotomy (r a) (r b) with lt | eq | gt
    · exact bridge_position sym ord ha hb unique lt
    · exact (hb (ord.inj a (mem_univ _) b (mem_univ _) eq ▸ ha)).elim
    refine bridge_position (C := Aᶜ) sym ord hb (fun h => h ha) ?_ gt
    intro x hx y hy xy
    exact (unique y (not_not.mp hy) x hx ((sym x y).mp xy)).symm
  obtain ⟨_, hm, mn, bridge⟩ := index
  exact bridge_order_spectrum sym loopless ord hm mn bridge t

/-- The interval formulation for a traceable graph with a bridge. -/
theorem traceable_bridge_interval (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (path : HasPath U univ)
    (cut : ∃ A : Set V, ∃ a ∈ A, ∃ b ∉ A, U a b ∧
      ∀ x ∈ A, ∀ y ∉ A, U x y → x = a ∧ y = b) : Interval U := by
  intro D E od oe t lo hi
  have spec := traceable_bridge_spectrum U sym loopless path cut
  exact (spec t).mpr ⟨((spec _).mp ⟨D, od, rfl⟩).1.trans lo,
    hi.trans ((spec _).mp ⟨E, oe, rfl⟩).2⟩

/-- A leaf separates from the rest of the graph by its unique edge. -/
theorem traceable_leaf_spectrum (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (path : HasPath U univ)
    (leaf : ∃ q p, ∀ v, U q v ↔ v = p) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ := by
  apply traceable_bridge_spectrum U sym loopless path _ t
  obtain ⟨q, p, deg⟩ := leaf
  have pq : p ≠ q := fun e => loopless q ((deg q).mpr e.symm)
  refine ⟨{q}, q, rfl, p, pq, (deg p).mpr rfl, ?_⟩
  intro x hx y _ xy
  obtain rfl : x = q := hx
  exact ⟨rfl, (deg y).mp xy⟩

end GPInterval.Rank
