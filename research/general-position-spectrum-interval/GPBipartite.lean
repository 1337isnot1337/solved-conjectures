import GPTraceable

/-!
# General position spectra of traceable bipartite graphs

For every finite simple bipartite graph of order n ≥ 2 with a Hamilton path,
`GPInterval.Bip.traceable_bipartite_spectrum` gives the exact spectrum [2, n].
`GPInterval.Bip.traceable_bipartite_interval` states the interval property
including the two trivial orders. These results give a special case of
Chandran et al., arXiv:2604.15909v1, Conjecture 4.30.

The proof uses the path orientation of their Lemma 4.9 and makes selected
vertices into sinks while preserving the geodesic on the initial path.
The lemma `GPInterval.Bip.three` also gives score three for any traceable
graph of order at least three. The sufficient condition in
`GPInterval.Bip.disjoint_paths` also works without bipartiteness.
-/

/-! # The initial path, a prescribed terminal orientation and sink moves -/

namespace GPInterval.Bip
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {U D E : Arcs V} {H : Finset V} {t : ℕ}

structure State (U : Arcs V) (H : Finset V) (D : Arcs V) : Prop where
  o : Orients U D
  rank : ∃ r, PathOrder U (univ \ H) r ∧ Ranked D (univ \ H) r (univ \ H).card

def Missing (U : Arcs V) (t : ℕ) : Prop := ∀ D, Orients U D → score D ≠ t

def orient (U : Arcs V) (part : V → Bool) (b : Bool) : Arcs V :=
  fun u v => U u v ∧ part u = b

omit [Fintype V] [DecidableEq V] in
theorem orient_ok (sym : ∀ u v, U u v ↔ U v u) (part : V → Bool)
    (bip : ∀ u v, U u v → part u ≠ part v) (b : Bool) : Orients U (orient U part b) := by
  intro u v
  refine ⟨And.left, fun uv vu => bip u v uv.1 (uv.2.trans vu.2.symm), ?_⟩
  intro uv
  by_cases h : part u = b
  · exact .inl ⟨uv, h⟩
  refine .inr ⟨(sym u v).mp uv, ?_⟩
  have ne := bip u v uv
  revert h ne
  cases part u <;> cases part v <;> cases b <;> decide

omit [Fintype V] [DecidableEq V] in
theorem orient_trans (part : V → Bool) (bip : ∀ u v, U u v → part u ≠ part v) (b : Bool)
    (H : Finset V) : TransitiveOn (orient U part b) H := by
  intro u _ v _ w _ uv vw
  exact (bip u v uv.1 (uv.2.trans vw.2.symm)).elim

theorem State.closed (s : State U H D) {u v : V} (hu : u ∈ H) (edge : D u v) : v ∈ H := by
  obtain ⟨_, _, rank⟩ := s.rank
  by_contra hv
  exact (mem_sdiff.mp (rank.step u v (mem_sdiff.mpr ⟨mem_univ _, hv⟩) edge).1).2 hu

theorem State.into (s : State U H D) {u v : V} (hu : u ∉ H) (hv : v ∈ H) (uv : U u v) :
    D u v :=
  ((s.o u v).2.2 uv).resolve_right (fun vu => hu (s.closed hv vu))

omit [Fintype V] [DecidableEq V] in
private theorem restrict {S T : Finset V} (g : General D S) (sub : T ⊆ S) : General D T :=
  fun u hu v hv w hw => g u (sub hu) v (sub hv) w (sub hw)

theorem State.path_count (s : State U H D) {S : Finset V} (g : General D S) :
    (S \ H).card ≤ 2 := by
  obtain ⟨r, order, rank⟩ := s.rank
  have sub : S \ H ⊆ univ \ H := fun _ h => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp h).2⟩
  refine rank_count D (S \ H) r 1 (restrict g sdiff_subset) ?_ ?_
  · intro u hu v hv w hw
    exact ranked_between D _ _ _ rank (sub hu) (sub hv) (sub hw)
  · intro j
    apply card_le_one_iff.mpr
    intro u v hu hv
    obtain ⟨hu, eu⟩ := mem_filter.mp hu
    obtain ⟨hv, ev⟩ := mem_filter.mp hv
    exact order.inj u (sub hu) v (sub hv) (eu.trans ev.symm)

theorem State.bound (s : State U H D) : score D ≤ H.card + 2 := by
  obtain ⟨S, gen, eq⟩ := score_max D
  have cap := s.path_count gen
  have part := card_inter_add_card_sdiff S H
  have sub : (S ∩ H).card ≤ H.card := card_le_card inter_subset_right
  omega

/-- Prescribe the internal orientation on H and direct the complementary
path as a geodesic. No walk can return to the path after entering H. -/
theorem start_order (sym : ∀ u v, U u v ↔ U v u) {r : V → ℕ}
    (path : PathOrder U (univ \ H) r) (o : Orients U D) (trans : TransitiveOn D H) :
    ∃ E, State U H E ∧ Ranked E (univ \ H) r (univ \ H).card ∧
      (∀ u ∈ H, ∀ v ∈ H, E u v ↔ D u v) ∧ H.card ≤ score E := by
  let A := univ \ H
  have join : Join U ∅ := ⟨sym, by simp⟩
  have out : ∀ v ∈ H, v ∉ (∅ : Finset V) ∧ v ∉ A := by
    intro v hv
    simp [A, hv]
  obtain ⟨G, og, prep, ranked⟩ := prepare_order U D ∅ A H join o out trans r path
  let E : Arcs V := fun u v => if u ∈ H ∧ v ∈ H then D u v else G u v
  have inner : ∀ u ∈ H, ∀ v ∈ H, E u v ↔ D u v := by
    intro u hu v hv
    simp [E, hu, hv]
  have stay (u v : V) (hv : v ∈ A) : E u v ↔ G u v := by
    simp [E, (mem_sdiff.mp hv).2]
  have oe : Orients U E := by
    intro u v
    by_cases h : u ∈ H ∧ v ∈ H
    · simpa [E, h.1, h.2] using o u v
    have h' : ¬ (v ∈ H ∧ u ∈ H) := fun h' => h h'.symm
    simpa [E, h, h'] using og u v
  have rank : Ranked E A r A.card :=
    ⟨ranked.lt, ranked.onto,
      fun u hu v hv eq => (stay u v hv).mpr (ranked.next u hu v hv eq),
      fun u v hv uv => ranked.step u v hv ((stay u v hv).mp uv)⟩
  refine ⟨E, ⟨oe, r, path, rank⟩, rank, inner, ?_⟩
  have pe : Prepared U E ∅ A H := by
    refine ⟨fun _ hv => (out _ hv).2, ?_, by simp, ?_, ?_⟩
    · intro u hu v hv uv
      simpa [E, (mem_sdiff.mp hu).2] using prep.out u hu v hv uv
    · intro u hu v _ _
      simpa [A] using hu
    · intro u hu v hv w hw uv vw
      exact (inner u hu w hw).mpr
        (trans u hu v hv w hw ((inner u hu v hv).mp uv) ((inner v hv w hw).mp vw))
  have g := prepared_general U E ∅ A H ∅ join oe pe (empty_subset _) (empty_subset _) (by simp)
  simpa using score_bound E _ g

theorem start (sym : ∀ u v, U u v ↔ U v u) (path : HasPath U (univ \ H))
    (o : Orients U D) (trans : TransitiveOn D H) :
    ∃ E, State U H E ∧ (∀ u ∈ H, ∀ v ∈ H, E u v ↔ D u v) ∧ H.card ≤ score E := by
  obtain ⟨r, order⟩ := path
  obtain ⟨E, s, _, inner, hi⟩ := start_order sym order o trans
  exact ⟨E, s, inner, hi⟩

private def rev (D : Arcs V) : Arcs V := fun u v => D v u

omit [Fintype V] [DecidableEq V] in
private theorem walk_rev {u v : V} {n : ℕ} :
    Walk (rev D) n u v ↔ Walk D n v u := by
  induction n generalizing u v with
  | zero => exact eq_comm
  | succ n ih =>
    constructor
    · rintro ⟨z, uz, zv⟩
      exact Two.append (ih.mp zv) (show Walk D 1 z u from ⟨u, uz, rfl⟩)
    · intro p
      obtain ⟨z, vz, zu⟩ := Two.last_arc p
      exact ⟨z, zu, ih.mpr vz⟩

omit [Fintype V] [DecidableEq V] in
private theorem general_rev {S : Finset V} (g : General D S) : General (rev D) S := by
  rintro a ha b hb c hc ab bc ac ⟨m, n, p, q, short⟩
  exact g c hc b hb a ha bc.symm ab.symm ac.symm
    ⟨n, m, walk_rev.mp q, walk_rev.mp p,
      fun k hk w => short k (by omega) (walk_rev.mpr w)⟩

omit [Fintype V] [DecidableEq V] in
private theorem orients_rev (sym : ∀ u v, U u v ↔ U v u) (o : Orients U D) :
    Orients U (rev D) := by
  intro u v
  exact ⟨fun e => (sym v u).mp ((o v u).1 e), (o v u).2.1, fun e => ((o u v).2.2 e).symm⟩

/-- Apply the selected source lemma in the orientation with all arcs reversed.
The new sink belongs to H, so no path vertex gains a new incoming arc. -/
private theorem make_sink (sym : ∀ u v, U u v ↔ U v u) (s : State U H D)
    {S : Finset V} (g : General D S) {x : V} (hx : x ∈ S) (xh : x ∈ H) :
    ∃ E, State U H E ∧ Outside D E x ∧ (∀ u, ¬ E x u) ∧ General E (S.erase x) := by
  obtain ⟨E, oe, out, src, gen⟩ :=
    Track.make_source U (rev D) sym (orients_rev sym s.o) x S (general_rev g) hx
  have same : Outside D (rev E) x := fun u v hu hv => out v u hv hu
  refine ⟨rev E, ⟨orients_rev sym oe, ?_⟩, same, src, general_rev gen⟩
  obtain ⟨r, order, rank⟩ := s.rank
  have ne (u : V) (hu : u ∈ univ \ H) : u ≠ x := fun e => (mem_sdiff.mp hu).2 (e.symm ▸ xh)
  refine ⟨r, order, rank.lt, rank.onto, ?_, ?_⟩
  · intro u hu v hv eq
    exact (same u v (ne u hu) (ne v hv)).mp (rank.next u hu v hv eq)
  · intro u v hv e
    have ux : u ≠ x := by
      rintro rfl
      exact src v e
    exact rank.step u v hv ((same u v ux (ne v hv)).mpr e)

/-- If t is missing and a state attains at least t, a maximum set supplies
at least t−1 selected vertices in H. Any one of them may become a sink
and the same lower bound remains available for the next choice. -/
theorem choose (sym : ∀ u v, U u v ↔ U v u) (missing : Missing U t)
    (s : State U H D) (hi : t ≤ score D) :
    ∃ S ⊆ H, General D S ∧ t ≤ S.card + 1 ∧
      ∀ x ∈ S, ∃ E, State U H E ∧ t ≤ score E ∧ Outside D E x ∧ (∀ u, ¬ E x u) ∧
        (∀ u, U u x → E u x) := by
  obtain ⟨S, g, size⟩ := score_max D
  have jump := missing D s.o
  have top := s.path_count g
  have count := card_inter_add_card_sdiff S H
  refine ⟨S ∩ H, inter_subset_right, restrict g inter_subset_left, by omega, ?_⟩
  intro x hx
  obtain ⟨xs, xh⟩ := mem_inter.mp hx
  obtain ⟨E, state, out, sink, gen⟩ := make_sink sym s g xs xh
  have remain := score_bound E _ gen
  have drop := card_erase_add_one xs
  exact ⟨E, state, by omega, out, sink, fun u e => ((state.o u x).2.2 e).resolve_right (sink u)⟩

end GPInterval.Bip

/-! # Scores three and four via a geodesic path with a small terminal set. -/

namespace GPInterval.Bip
open Finset

variable {V : Type*} {U D : Arcs V} {a b c x p q : V} {m : ℕ}

private theorem first_of_walk (w : Walk D m a b) (ab : a ≠ b) : ∃ v, D a v := by
  cases m with
  | zero => exact (ab w).elim
  | succ m =>
    obtain ⟨v, av, _⟩ := w
    exact ⟨v, av⟩

private theorem no_shortcut (w : Between D a b c) (ab : a ≠ b) (bc : b ≠ c) :
    ¬ D a c := by
  intro e
  obtain ⟨i, j, l, r, geo⟩ := Two.geo_between w
  have := Two.geo_pos l ab
  have := Two.geo_pos r bc
  exact geo.2 1 (by omega) ⟨c, e, rfl⟩

variable [Fintype V] [DecidableEq V]

/-- Select a sink, one of its in-neighbours, and either another in-neighbour
or another sink. Any forbidden triple would have to end at the first sink. -/
private theorem select_three (xp : x ≠ p) (xq : x ≠ q) (pq : p ≠ q)
    (sink : ∀ v, ¬ D x v) (px : D p x) (alt : D q x ∨ ∀ v, ¬ D q v) :
    3 ≤ score D := by
  have size : ({x, p, q} : Finset V).card = 3 := by
    rw [card_insert_of_notMem (by simp [xp, xq]), card_pair pq]
  rw [← size]
  apply score_bound
  intro u hu v hv w hw uv vw uw h
  have shortcut := no_shortcut h uv vw
  obtain ⟨_, _, l, r, _⟩ := h
  obtain ⟨i, ui⟩ := first_of_walk l uv
  obtain ⟨j, vj⟩ := first_of_walk r vw
  have ux : u ≠ x := fun e => sink i (e ▸ ui)
  have vx : v ≠ x := fun e => sink j (e ▸ vj)
  have up := (mem_insert.mp hu).resolve_left ux
  have vp := (mem_insert.mp hv).resolve_left vx
  have wx : w = x := by
    apply (mem_insert.mp hw).resolve_right
    intro wp
    exact (not_lt_of_ge card_le_two) (two_lt_card_iff.mpr ⟨u, v, w, up, vp, wp, uv, uw, vw⟩)
  subst w
  rcases mem_insert.mp up with rfl | uq
  · exact shortcut px
  have e := mem_singleton.mp uq
  exact alt.elim (fun qx => shortcut (e.symm ▸ qx)) (fun s => s i (e ▸ ui))

/-- Remove either Hamilton endpoint. The remaining ranks start at offset b,
so subtracting b gives a path order and puts an upper bound of three on the score. -/
private theorem peel (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    {r : V → ℕ} (ord : PathOrder U univ r) (x : V) (b : ℕ)
    (endpt : (r x = 0 ∧ b = 1) ∨ (r x + 1 = Fintype.card V ∧ b = 0)) :
    ∃ E, Orients U E ∧ score E ≤ 3 ∧ (∀ v, ¬ E x v) ∧ (∀ v, U v x → E v x) ∧
      ∀ u v, u ≠ x → v ≠ x → r u + 1 = r v → E u v := by
  let A := univ \ {x}
  let s := fun u => r u - b
  have off (u : V) (hu : u ∈ A) : b ≤ r u ∧ r u < A.card + b := by
    have lt := ord.lt u (mem_univ _)
    have ne : r u ≠ r x := fun e =>
      (mem_sdiff.mp hu).2 (mem_singleton.mpr (ord.inj u (mem_univ _) x (mem_univ _) e))
    simp only [A, sdiff_singleton_eq_erase, card_erase_of_mem (mem_univ _), card_univ] at lt ⊢
    omega
  have order : PathOrder U A s := by
    constructor
    · intro u hu
      have := off u hu
      unfold s
      omega
    · intro i hi
      simp only [A, sdiff_singleton_eq_erase, card_erase_of_mem (mem_univ _), card_univ] at hi
      obtain ⟨u, hu, e⟩ := ord.onto (i + b) (by rw [card_univ]; omega)
      have ne : u ≠ x := by rintro rfl; omega
      exact ⟨u, mem_sdiff.mpr ⟨hu, by simpa⟩, by unfold s; omega⟩
    · intro u hu v hv e
      have := off u hu
      have := off v hv
      unfold s at e
      exact ord.inj u (mem_univ _) v (mem_univ _) (by omega)
    · intro u hu v hv e
      have := off u hu
      have := off v hv
      unfold s at e
      exact ord.next u (mem_univ _) v (mem_univ _) (by omega)
  obtain ⟨G, o⟩ := simple_orientation U sym loopless
  obtain ⟨E, oe, _, rank⟩ := prepare_order U G ∅ A ∅ ⟨sym, by simp⟩ o
    (by simp) (by simp [TransitiveOn]) s order
  have st : State U {x} E := ⟨oe, s, order, rank⟩
  have inA {v : V} (h : v ≠ x) : v ∈ A := by simp [A, h]
  have sink (v : V) (e : E x v) : False := by
    have h := mem_singleton.mp (st.closed (mem_singleton_self x) e)
    exact loopless x ((oe x x).1 (h ▸ e))
  refine ⟨E, oe, by simpa using st.bound, sink,
    fun v e => ((oe v x).2.2 e).resolve_right (sink v), ?_⟩
  intro u v hu hv eq
  have := off u (inA hu)
  exact rank.next u (inA hu) v (inA hv) (by unfold s; omega)

/-- Score three is attained in every traceable graph of order at least three. -/
theorem three (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (path : HasPath U univ) (size : 3 ≤ Fintype.card V) :
    ∃ E, Orients U E ∧ score E = 3 := by
  classical
  obtain ⟨r, ord⟩ := path
  obtain ⟨z, hz, rz⟩ := ord.onto (Fintype.card V - 1) (by rw [card_univ]; omega)
  obtain ⟨y, hy, ry⟩ := ord.onto (Fintype.card V - 2) (by rw [card_univ]; omega)
  have yz := ord.next y hy z hz (by omega)
  by_cases extra : ∃ v, U v z ∧ v ≠ y
  · obtain ⟨v, vz, vy⟩ := extra
    obtain ⟨E, o, top, sink, into, _⟩ := peel sym loopless ord z 0 (.inr ⟨by omega, rfl⟩)
    have zy : z ≠ y := by rintro rfl; omega
    have zv : z ≠ v := fun e => loopless z (e.symm ▸ vz)
    exact ⟨E, o, top.antisymm (select_three zy zv vy.symm sink (into y yz) (.inl (into v vz)))⟩
  -- The last vertex is a leaf. Direct the path towards it and make the first vertex a sink.
  obtain ⟨x, hx, rx⟩ := ord.onto 0 (by rw [card_univ]; omega)
  obtain ⟨p, hp, rp⟩ := ord.onto 1 (by rw [card_univ]; omega)
  obtain ⟨E, o, top, sink, into, step⟩ := peel sym loopless ord x 1 (.inl ⟨rx, rfl⟩)
  have last := step y z (by rintro rfl; omega) (by rintro rfl; omega) (by omega)
  have endSink (v : V) (e : E z v) : False := by
    have vy : v = y := by
      by_contra ne
      exact extra ⟨v, (sym z v).mp ((o z v).1 e), ne⟩
    exact (o y z).2.1 last (vy ▸ e)
  have px := into p ((sym x p).mp (ord.next x hx p hp (by omega)))
  exact ⟨E, o, top.antisymm (select_three (by rintro rfl; omega) (by rintro rfl; omega)
    (by rintro rfl; omega) sink px (.inr endSink))⟩

variable {H : Finset V}

/-- All arcs within H go from one side of the bipartition to the other.
We may add a to H if, for each such arc, either a can go directly to its
head or its tail cannot be reached from outside H. -/
private theorem add_one (sym : ∀ u v, U u v ↔ U v u) (path : HasPath U (univ \ H))
    (size : H.card = 3) (part : V → Bool) (bip : ∀ u v, U u v → part u ≠ part v)
    (colour : Bool) (ha : a ∉ H) (safe : ∀ u ∈ H, ∀ v ∈ H, U u v → part u = colour →
      U a v ∨ ∀ w, w ∉ H → ¬ U w u) :
    ∃ E, State U H E ∧ 4 ≤ score E := by
  obtain ⟨E, st, inner, _⟩ := start sym path (orient_ok sym part bip colour)
    (orient_trans part bip colour H)
  have side {u v : V} (hu : u ∈ H) (e : E u v) : part u = colour :=
    ((inner u hu v (st.closed hu e)).mp e).2
  have terminal {u v : V} {n : ℕ} (hu : u ∈ H) (w : Walk E n u v) (uv : u ≠ v) :
      E u v ∧ ∀ z, ¬ E v z := by
    cases n with
    | zero => exact (uv w).elim
    | succ n =>
      obtain ⟨p, up, pv⟩ := w
      have sink (z : V) (e : E p z) : False :=
        bip u p ((st.o u p).1 up) ((side hu up).trans (side (st.closed hu up) e).symm)
      have eq : p = v := by
        by_contra ne
        obtain ⟨z, pz⟩ := first_of_walk pv ne
        exact sink z pz
      subst p
      exact ⟨up, sink⟩
  refine ⟨E, st, ?_⟩
  have card : (insert a H).card = 4 := by rw [card_insert_of_notMem ha, size]
  rw [← card]
  apply score_bound
  intro u hu v hv w _ uv vw _ h
  have shortcut := no_shortcut h uv vw
  obtain ⟨m, _, l, r, _⟩ := h
  have vh : v ∈ H := by
    rcases mem_insert.mp hv with rfl | vh
    · have uh := (mem_insert.mp hu).resolve_left uv
      exact st.closed uh (terminal uh l uv).1
    exact vh
  have e := (terminal vh r vw).1
  rcases mem_insert.mp hu with rfl | uh
  · rcases safe v vh w (st.closed vh e) ((st.o v w).1 e) (side vh e) with aw | block
    · exact shortcut (st.into ha (st.closed vh e) aw)
    cases m with
    | zero => exact uv l
    | succ m =>
      obtain ⟨z, _, zv⟩ := Two.last_arc l
      have notin : z ∉ H := fun hz =>
        bip z v ((st.o z v).1 zv) ((side hz zv).trans (side vh e).symm)
      exact block z notin ((st.o z v).1 zv)
  exact (terminal uh l uv).2 w e

/-- A terminal three-vertex path in a bipartite graph supplies score four.
The remaining vertices need only support a path of their own. -/
theorem four (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u) (H : Finset V)
    (path : HasPath U (univ \ H)) (f : Fin 3 ↪ V) (mem : ∀ v, v ∈ H ↔ ∃ i, f i = v)
    (size : H.card = 3) (big : 4 ≤ Fintype.card V)
    (next : ∀ i j : Fin 3, i.val + 1 = j.val → U (f i) (f j))
    (part : V → Bool) (bip : ∀ u v, U u v → part u ≠ part v) :
    ∃ E, Orients U E ∧ score E = 4 := by
  classical
  have inside (i : Fin 3) : f i ∈ H := (mem _).mpr ⟨i, rfl⟩
  have ne (i j : Fin 3) (h : i ≠ j) : f i ≠ f j := fun e => h (f.injective e)
  have xy := next 0 1 rfl
  have yz := next 1 2 rfl
  have dx := bip _ _ xy
  have dz := (bip _ _ yz).symm
  have middle (v : V) (hv : v ∈ H) (e : part v = part (f 1)) : v = f 1 := by
    obtain ⟨i, rfl⟩ := (mem v).mp hv
    rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
    · exact (dx e).elim
    · rfl
    exact (dz e).elim
  have init : ∃ D, State U H D ∧ 4 ≤ score D := by
    by_cases extra : ∃ a, a ∉ H ∧ U a (f 1)
    · obtain ⟨a, ha, ay⟩ := extra
      refine add_one sym path size part bip (part (f 0)) ha ?_
      intro u _ v hv uv col
      have eq := (Bool.eq_not_of_ne (bip u v uv).symm).trans
        ((congrArg Bool.not col).trans (Bool.eq_not_of_ne dx.symm).symm)
      exact .inl ((middle v hv eq).symm ▸ ay)
    obtain ⟨a, _, ha⟩ := exists_mem_notMem_of_card_lt_card
      (show H.card < (univ : Finset V).card by rw [card_univ]; omega)
    refine add_one sym path size part bip (part (f 1)) ha ?_
    intro u hu _ _ _ col
    exact .inr (fun w hw e => extra ⟨w, hw, middle u hu col ▸ e⟩)
  by_contra absent
  have miss : Missing U 4 := fun D o h => absent ⟨D, o, h⟩
  -- Missing four forces all of H into a maximum set after every move.
  have all_three {D : Arcs V} (s : State U H D) (hi : 4 ≤ score D) :
      General D H ∧ ∀ x ∈ H, ∃ E, State U H E ∧ 4 ≤ score E ∧ Outside D E x ∧
        (∀ u, ¬ E x u) ∧ (∀ u, U u x → E u x) := by
    obtain ⟨S, sub, g, card, move⟩ := choose sym miss s hi
    have eq := eq_of_subset_of_card_le sub (by omega)
    subst S
    exact ⟨g, move⟩
  obtain ⟨D, sd, hd⟩ := init
  obtain ⟨E, se, he, _, _, intoY⟩ := (all_three sd hd).2 _ (inside 1)
  obtain ⟨F, sf, hf, out, _, intoX⟩ := (all_three se he).2 _ (inside 0)
  have zx := ne 2 0 (by decide)
  have yx := ne 1 0 (by decide)
  have zy := (out _ _ zx yx).mp (intoY _ ((sym _ _).mp yz))
  have step := intoX _ ((sym _ _).mp xy)
  apply (all_three sf hf).1 _ (inside 2) _ (inside 1) _ (inside 0) (ne 2 1 (by decide)) yx zx
  refine ⟨1, 1, ⟨_, zy, rfl⟩, ⟨_, step, rfl⟩, ?_⟩
  intro k hk walk
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · exact zx walk
  have edge : F (f 2) (f 0) := by simpa [Walk] using walk
  exact bip _ _ ((sf.o _ _).1 edge) ((Bool.eq_not_of_ne dz).trans (Bool.eq_not_of_ne dx).symm)

end GPInterval.Bip

/-! # Score five from a five-vertex path in a bipartite graph -/

namespace GPInterval.Bip
open Finset

variable {V : Type*} {U D : Arcs V} {a b c d : V} {part : V → Bool}

private theorem two_colours (bip : ∀ u v, U u v → part u ≠ part v)
    (ab : U a b) (bc : U b c) : part a = part c :=
  (Bool.eq_not_of_ne (bip a b ab)).trans (Bool.eq_not_of_ne (bip b c bc).symm).symm

private theorem edge_ne (bip : ∀ u v, U u v → part u ≠ part v)
    (ab : U a b) : a ≠ b := fun eq => bip a b ab (congrArg part eq)

private theorem ends_ne (o : Orients U D) (ab : D a b) (bc : D b c) : a ≠ c :=
  fun eq => (o a b).2.1 ab (eq.symm ▸ bc)

/-- In a bipartite graph, a three-arc walk with nonadjacent endpoints is shortest. -/
private theorem three_arc_between (o : Orients U D) (bip : ∀ u v, U u v → part u ≠ part v)
    (ab : D a b) (bc : D b c) (cd : D c d) (ad : ¬ U a d) :
    Between D a b d ∧ Between D a c d := by
  have same {u v w : V} (uv : D u v) (vw : D v w) : part u = part w :=
    two_colours bip ((o u v).1 uv) ((o v w).1 vw)
  have diff : part a ≠ part d := (same ab bc).symm ▸ bip c d ((o c d).1 cd)
  have short : ∀ k < 3, ¬ Walk D k a d := by
    intro k hk walk
    match k with
    | 0 => exact diff (congrArg part (show a = d from walk))
    | 1 => exact ad ((o a d).1 (by simpa [Walk] using walk))
    | 2 =>
      obtain ⟨v, av, vd⟩ := walk
      exact diff (same av (by simpa [Walk] using vd))
    | _+3 => omega
  exact ⟨⟨1, 2, ⟨b, ab, rfl⟩, ⟨c, bc, d, cd, rfl⟩, short⟩,
    ⟨2, 1, ⟨b, ab, c, bc, rfl⟩, ⟨d, cd, rfl⟩, short⟩⟩

variable [Fintype V] [DecidableEq V] {H S : Finset V}

/-- At most one vertex of H is absent. -/
private structure Selection (U D : Arcs V) (H S : Finset V) : Prop where
  state : State U H D
  gen : General D S
  pair : ∀ a ∈ H, ∀ b ∈ H, a ≠ b → a ∈ S ∨ b ∈ S
  sink : ∀ x ∈ S, ∃ E, State U H E ∧ 5 ≤ score E ∧ Outside D E x ∧ (∀ u, U u x → E u x)

private theorem select_five (sym : ∀ u v, U u v ↔ U v u) (missing : Missing U 5)
    (size : H.card = 5) (s : State U H D) (hi : 5 ≤ score D) :
    ∃ S, Selection U D H S := by
  obtain ⟨S, sub, gen, bound, move⟩ := choose sym missing s hi
  refine ⟨S, s, gen, ?_, ?_⟩
  · have count := card_sdiff_add_card_eq_card sub
    have one : (H \ S).card ≤ 1 := by omega
    intro a ha b hb ne
    by_cases sel : a ∈ S
    · exact .inl sel
    right
    by_contra out
    exact ne (card_le_one_iff.mp one (mem_sdiff.mpr ⟨ha, sel⟩) (mem_sdiff.mpr ⟨hb, out⟩))
  intro x hx
  obtain ⟨E, st, high, keep, _, into⟩ := move x hx
  exact ⟨E, st, high, keep, into⟩

private theorem Selection.exclude (q : Selection U D H S)
    (bip : ∀ u v, U u v → part u ≠ part v) (ab : D a b) (bc : D b c) :
    a ∈ S → b ∈ S → c ∈ S → False := by
  intro ha hb hc
  have o := q.state.o
  have e := (o a b).1 ab
  have f := (o b c).1 bc
  have ac := ends_ne o ab bc
  apply q.gen a ha b hb c hc (edge_ne bip e) (edge_ne bip f) ac
  refine ⟨1, 1, ⟨b, ab, rfl⟩, ⟨c, bc, rfl⟩, ?_⟩
  intro k hk walk
  match k with
  | 0 => exact ac walk
  | 1 => exact bip a c ((o a c).1 (by simpa [Walk] using walk)) (two_colours bip e f)
  | _+2 => omega

/-- A two-arc walk forces every other vertex of H into the selected set. -/
private theorem Selection.force (q : Selection U D H S)
    (bip : ∀ u v, U u v → part u ≠ part v) (ha : a ∈ H) (ab : D a b) (bc : D b c)
    (hd : d ∈ H) (ad : a ≠ d) (bd : b ≠ d) (cd : c ≠ d) : d ∈ S := by
  have hb := q.state.closed ha ab
  have hc := q.state.closed hb bc
  by_contra missing
  exact q.exclude bip ab bc ((q.pair _ ha _ hd ad).resolve_right missing)
    ((q.pair _ hb _ hd bd).resolve_right missing) ((q.pair _ hc _ hd cd).resolve_right missing)

/-- Make c a sink to obtain a → b → c. Now d is selected, so make d a sink
too. This is impossible if a and d are nonadjacent, or if b and d have
another common neighbour z distinct from a and c. -/
private theorem chain (sym : ∀ u v, U u v ↔ U v u)
    (bip : ∀ u v, U u v → part u ≠ part v) (missing : Missing U 5) (size : H.card = 5)
    (q : Selection U D H S) (ha : a ∈ H) (hd : d ∈ H)
    (ab : D a b) (bc : U b c) (cd : U c d) (ac : a ≠ c) (bd : b ≠ d) (sel : c ∈ S)
    (last : ¬ U a d ∨ ∃ z ∈ H, a ≠ z ∧ c ≠ z ∧ U b z ∧ U d z) : False := by
  have neAB := edge_ne bip ((q.state.o a b).1 ab)
  have neBC := edge_ne bip bc
  have neCD := edge_ne bip cd
  have neAD : a ≠ d := by
    intro e
    exact bip c d cd ((two_colours bip ((q.state.o a b).1 ab) bc).symm.trans (congrArg part e))
  have hb := q.state.closed ha ab
  obtain ⟨E, st, hi, out, into⟩ := q.sink c sel
  have e₁ := (out a b ac neBC).mp ab
  have e₂ := into b bc
  have hc := st.closed hb e₂
  obtain ⟨T, r⟩ := select_five sym missing size st hi
  have sd := r.force bip ha e₁ e₂ hd neAD bd neCD
  obtain ⟨F, st', hi', out', into'⟩ := r.sink d sd
  have f₁ := (out' a b neAD bd).mp e₁
  have f₂ := (out' b c bd neCD).mp e₂
  have f₃ := into' c cd
  obtain ⟨R, p⟩ := select_five sym missing size st' hi'
  rcases last with gap | ⟨z, hz, az, cz, bz, dz⟩
  · -- The two end triples force a and d, but neither inner vertex can join them.
    have sa := p.force bip hb f₂ f₃ ha neAB.symm ac.symm neAD.symm
    have sd' := p.force bip ha f₁ f₂ hd neAD bd neCD
    obtain ⟨left, right⟩ := three_arc_between st'.o bip f₁ f₂ f₃ gap
    rcases p.pair b hb c hc neBC with sb | sc
    · exact p.gen a sa b sb d sd' neAB bd neAD left
    exact p.gen a sa c sc d sd' ac neCD neAD right
  · -- One further sink move gives b → c → d, c → d → z and a → b → z.
    have neBZ := edge_ne bip bz
    have neDZ := edge_ne bip dz
    have sz := p.force bip hb f₂ f₃ hz neBZ cz neDZ
    obtain ⟨G, st'', hi'', keep, sink⟩ := p.sink z sz
    have g₁ := (keep a b az neBZ).mp f₁
    have g₂ := (keep b c neBZ cz).mp f₂
    have g₃ := (keep c d cz neDZ).mp f₃
    obtain ⟨_, l⟩ := select_five sym missing size st'' hi''
    have sa := l.force bip hb g₂ g₃ ha neAB.symm ac.symm neAD.symm
    have sb := l.force bip hc g₃ (sink d dz) hb neBC.symm bd.symm neBZ.symm
    have sz' := l.force bip hb g₂ g₃ hz neBZ cz neDZ
    exact l.exclude bip g₁ (sink b bz) sa sb sz'

/-- A five-vertex path with traceable complement in a bipartite graph
suffices for score five. Edges between the path and its complement are arbitrary. -/
theorem five (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u) (H : Finset V)
    (path : HasPath U (univ \ H)) (f : Fin 5 ↪ V) (mem : ∀ v, v ∈ H ↔ ∃ i, f i = v)
    (size : H.card = 5) (next : ∀ i j : Fin 5, i.val + 1 = j.val → U (f i) (f j))
    (part : V → Bool) (bip : ∀ u v, U u v → part u ≠ part v) :
    ∃ E, Orients U E ∧ score E = 5 := by
  by_contra h
  have miss : Missing U 5 := fun D o e => h ⟨D, o, e⟩
  have inside (i : Fin 5) := (mem (f i)).mpr ⟨i, rfl⟩
  have ne {i j : Fin 5} (e : i ≠ j) : f i ≠ f j := f.injective.ne e
  have init (i : Fin 5) : ∃ D S, Selection U D H S ∧
      ∀ j k : Fin 5, part (f j) = part (f i) → U (f j) (f k) → D (f j) (f k) := by
    obtain ⟨D, st, inner, hi⟩ := start sym path (orient_ok sym part bip (part (f i)))
      (orient_trans part bip _ H)
    obtain ⟨S, q⟩ := select_five sym miss size st (size ▸ hi)
    exact ⟨D, S, q, fun j k eq edge =>
      (inner _ (inside j) _ (inside k)).mpr ⟨edge, eq⟩⟩
  have e01 := next 0 1 rfl
  have e12 := next 1 2 rfl
  have e23 := next 2 3 rfl
  have e34 := next 3 4 rfl
  have e10 := (sym _ _).mp e01
  have e21 := (sym _ _).mp e12
  have e32 := (sym _ _).mp e23
  have e43 := (sym _ _).mp e34
  -- Each chord gives a four-cycle. Either of two opposite vertices can play
  -- the role of c in the chain, with the other available for the final sink.
  by_cases e03 : U (f 0) (f 3)
  · obtain ⟨_, _, q, src⟩ := init 4
    have step {c : V} :=
      chain (c := c) sym bip miss size q (inside 4) (inside 1) (src 4 3 rfl e43)
    have e30 := (sym _ _).mp e03
    rcases q.pair _ (inside 0) _ (inside 2) (ne (by decide)) with x | x
    · exact step e30 e01 (ne (by decide)) (ne (by decide)) x
        (.inr ⟨_, inside 2, ne (by decide), ne (by decide), e32, e12⟩)
    exact step e32 e21 (ne (by decide)) (ne (by decide)) x
      (.inr ⟨_, inside 0, ne (by decide), ne (by decide), e30, e10⟩)
  by_cases e14 : U (f 1) (f 4)
  · obtain ⟨_, _, q, src⟩ := init 0
    have step {c : V} :=
      chain (c := c) sym bip miss size q (inside 0) (inside 3) (src 0 1 rfl e01)
    rcases q.pair _ (inside 4) _ (inside 2) (ne (by decide)) with x | x
    · exact step e14 e43 (ne (by decide)) (ne (by decide)) x
        (.inr ⟨_, inside 2, ne (by decide), ne (by decide), e12, e32⟩)
    exact step e12 e23 (ne (by decide)) (ne (by decide)) x
      (.inr ⟨_, inside 4, ne (by decide), ne (by decide), e14, e34⟩)
  -- With no chord, either selected inner source yields a three-arc geodesic.
  obtain ⟨_, _, q, src⟩ := init 3
  rcases q.pair _ (inside 1) _ (inside 3) (ne (by decide)) with x | x
  · exact chain sym bip miss size q (inside 3) (inside 0) (src 3 2 rfl e32)
      e21 e10 (ne (by decide)) (ne (by decide)) x (.inl (fun e => e03 ((sym _ _).mp e)))
  exact chain sym bip miss size q (inside 1) (inside 4) (src 1 2 (two_colours bip e12 e23) e12)
    e23 e34 (ne (by decide)) (ne (by decide)) x (.inl e14)

end GPInterval.Bip

/-! # Two disjoint induced three-vertex paths suffice for a score equal to the
order of a transitively orientable set with a traceable complement. -/

namespace GPInterval.Bip
open Finset

variable {V : Type*} {U D E : Arcs V} {H S : Finset V}

/-- An induced path a, b, c inside the terminal set H. -/
private structure Fork (U : Arcs V) (H : Finset V) where
  a : V
  b : V
  c : V
  ha : a ∈ H
  hb : b ∈ H
  hc : c ∈ H
  ab : U a b
  bc : U b c
  ac : a ≠ c
  gap : ¬ U a c

private theorem arc_ne (o : Orients U D) {a b : V} (e : D a b) : a ≠ b := by
  rintro rfl
  exact (o a a).2.1 e e

variable [DecidableEq V]

private def Fork.points (P : Fork U H) : Finset V := {P.a, P.b, P.c}

private theorem Fork.sub (P : Fork U H) : P.points ⊆ H := by
  intro x hx
  simp only [points, mem_insert, mem_singleton] at hx
  rcases hx with rfl | rfl | rfl
  · exact P.ha
  · exact P.hb
  · exact P.hc

/-- A directed two-edge path with nonadjacent ends forces an omission. -/
private def Blocked (D : Arcs V) (P : Fork U H) : Prop :=
  ∃ a ∈ P.points, ∃ b ∈ P.points, ∃ c ∈ P.points, D a b ∧ D b c ∧ ¬ U a c

private theorem Blocked.keep {P : Fork U H} (blocked : Blocked D P)
    (preserve : ∀ a ∈ P.points, ∀ b ∈ P.points, D a b → E a b) : Blocked E P := by
  obtain ⟨a, ha, b, hb, c, hc, ab, bc, gap⟩ := blocked
  exact ⟨a, ha, b, hb, c, hc, preserve a ha b hb ab, preserve b hb c hc bc, gap⟩

private theorem Blocked.omit {P : Fork U H} (blocked : Blocked D P)
    (o : Orients U D) (g : General D S) : ¬ P.points ⊆ S := by
  obtain ⟨a, ha, b, hb, c, hc, ab, bc, gap⟩ := blocked
  have ac : a ≠ c := by
    rintro rfl
    exact (o a b).2.1 ab bc
  intro sub
  apply g a (sub ha) b (sub hb) c (sub hc) (arc_ne o ab) (arc_ne o bc) ac
  refine ⟨1, 1, ⟨b, ab, rfl⟩, ⟨c, bc, rfl⟩, ?_⟩
  intro k hk walk
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · exact ac walk
  exact gap ((o a c).1 (by simpa [Walk] using walk))

private theorem one_selected (sub : S ⊆ H) (bound : H.card ≤ S.card + 1)
    {a b : V} (ha : a ∈ H) (hb : b ∈ H) (ab : a ≠ b) : a ∈ S ∨ b ∈ S := by
  have card : (H \ S).card ≤ 1 := by rw [card_sdiff_of_subset sub]; omega
  by_cases h : a ∈ S
  · exact .inl h
  right
  by_contra k
  exact ab (card_le_one_iff.mp card (mem_sdiff.mpr ⟨ha, h⟩) (mem_sdiff.mpr ⟨hb, k⟩))

/-- If one path already needs an omission, the other must be fully selected. -/
private theorem Blocked.force {P Q : Fork U H} (blocked : Blocked D P)
    (sep : Disjoint P.points Q.points) (o : Orients U D)
    (sub : S ⊆ H) (g : General D S) (bound : H.card ≤ S.card + 1) :
    Q.points ⊆ S := by
  intro x hx
  by_contra out
  apply blocked.omit o g
  intro y hy
  have ne : y ≠ x := fun e => disjoint_left.mp sep hy (e.symm ▸ hx)
  exact (one_selected sub bound (P.sub hy) (Q.sub hx) ne).resolve_right out

variable [Fintype V]

/-- Make the selected middle a sink, then make one of the two ends a sink.
The resulting directed path forces an omission. Both moves preserve every
arc disjoint from the triple. -/
private theorem block (sym : ∀ u v, U u v ↔ U v u) (missing : Missing U H.card)
    (P : Fork U H) (move : ∃ E, State U H E ∧ H.card ≤ score E ∧ Outside D E P.b ∧
      (∀ u, ¬ E P.b u) ∧ (∀ u, U u P.b → E u P.b)) :
    ∃ F, State U H F ∧ H.card ≤ score F ∧ Blocked F P ∧
      ∀ a b, a ∉ P.points → b ∉ P.points → D a b → F a b := by
  obtain ⟨E, s, hi, out, _, into⟩ := move
  obtain ⟨S, sub, _, bound, sink⟩ := choose sym missing s hi
  obtain ⟨x, hx, endpt⟩ : ∃ x ∈ S, x = P.a ∨ x = P.c := by
    rcases one_selected sub bound P.ha P.hc P.ac with sel | sel
    · exact ⟨P.a, sel, .inl rfl⟩
    exact ⟨P.c, sel, .inr rfl⟩
  obtain ⟨F, t, hi', out', _, into'⟩ := sink x hx
  refine ⟨F, t, hi', ?_, ?_⟩
  · have ha : P.a ∈ P.points := by simp [Fork.points]
    have hb : P.b ∈ P.points := by simp [Fork.points]
    have hc : P.c ∈ P.points := by simp [Fork.points]
    rcases endpt with rfl | rfl
    · have ba := into' _ ((sym _ _).mp P.ab)
      have cb := into _ ((sym _ _).mp P.bc)
      exact ⟨P.c, hc, P.b, hb, P.a, ha, (out' _ _ P.ac.symm (arc_ne t.o ba)).mp cb, ba,
        mt (sym _ _).mp P.gap⟩
    have bc := into' _ P.bc
    exact ⟨P.a, ha, P.b, hb, P.c, hc, (out' _ _ P.ac (arc_ne t.o bc)).mp (into _ P.ab),
      bc, P.gap⟩
  intro a b ha hb ab
  have hx' : x ∈ P.points := by rcases endpt with rfl | rfl <;> simp [Fork.points]
  have mid : P.b ∈ P.points := by simp [Fork.points]
  have ne {u v : V} (hu : u ∉ P.points) (hv : v ∈ P.points) : u ≠ v :=
    fun e => hu (e.symm ▸ hv)
  exact (out' _ _ (ne ha hx') (ne hb hx')).mp ((out _ _ (ne ha mid) (ne hb mid)).mp ab)

/-- Starting above the missing score, some middle vertex is selected.
Block that triple, then use the forced selection in the other triple. -/
private theorem two_forks (sym : ∀ u v, U u v ↔ U v u) (missing : Missing U H.card)
    (s : State U H D) (hi : H.card ≤ score D) (P Q : Fork U H)
    (sep : Disjoint P.points Q.points) : False := by
  obtain ⟨S, sub, _, bound, sink⟩ := choose sym missing s hi
  have first (X Y : Fork U H) (disj : Disjoint X.points Y.points) (sel : X.b ∈ S) : False := by
    obtain ⟨E, e, he, x, _⟩ := block sym missing X (sink _ sel)
    obtain ⟨T, subT, gT, bdT, move⟩ := choose sym missing e he
    have allY := x.force disj e.o subT gT bdT
    obtain ⟨F, f, hf, y, keep⟩ := block sym missing Y (move _ (allY (by simp [Fork.points])))
    have kept : Blocked F X := x.keep (fun a ha b hb =>
      keep a b (disjoint_left.mp disj ha) (disjoint_left.mp disj hb))
    obtain ⟨R, subR, gR, bdR, _⟩ := choose sym missing f hf
    exact y.omit f.o gR (kept.force disj f.o subR gR bdR)
  have ne : P.b ≠ Q.b := by
    intro eq
    apply disjoint_left.mp sep (show P.b ∈ P.points by simp [Fork.points])
    rw [eq]
    simp [Fork.points]
  exact (one_selected sub bound P.hb Q.hb ne).elim (first P Q sep) (first Q P sep.symm)

/-- Two vertex-disjoint induced three-vertex paths in a transitively orientable
terminal set H suffice for the score |H|. Edges between the paths are allowed. -/
theorem disjoint_paths {V : Type*} [Fintype V] [DecidableEq V]
    (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u) (H : Finset V)
    (path : HasPath U (univ \ H)) (D : Arcs V) (o : Orients U D) (trans : TransitiveOn D H)
    (f : Fin 6 ↪ V) (mem : ∀ i, f i ∈ H)
    (ab : U (f 0) (f 1)) (bc : U (f 1) (f 2)) (de : U (f 3) (f 4)) (ef : U (f 4) (f 5))
    (no : ¬ U (f 0) (f 2)) (no' : ¬ U (f 3) (f 5)) :
    ∃ E, Orients U E ∧ score E = H.card := by
  let P : Fork U H := ⟨f 0, f 1, f 2, mem 0, mem 1, mem 2,
    ab, bc, fun eq => (by decide : (0 : Fin 6) ≠ 2) (f.injective eq), no⟩
  let Q : Fork U H := ⟨f 3, f 4, f 5, mem 3, mem 4, mem 5,
    de, ef, fun eq => (by decide : (3 : Fin 6) ≠ 5) (f.injective eq), no'⟩
  have sep : Disjoint P.points Q.points := by
    simp [P, Q, Fork.points, f.injective.eq_iff]
  by_contra h
  have missing : Missing U H.card := fun E oe eq => h ⟨E, oe, eq⟩
  obtain ⟨E, s, _, hi⟩ := start sym path o trans
  exact two_forks sym missing s hi P Q sep

/-- Apply the two-path criterion to six consecutive vertices. -/
theorem six {V : Type*} [Fintype V] [DecidableEq V]
    (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u) (H : Finset V)
    (path : HasPath U (univ \ H)) (D : Arcs V) (o : Orients U D) (trans : TransitiveOn D H)
    (f : Fin 6 ↪ V) (mem : ∀ i, f i ∈ H)
    (next : ∀ i j : Fin 6, i.val + 1 = j.val → U (f i) (f j))
    (no : ¬ U (f 0) (f 2)) (no' : ¬ U (f 3) (f 5)) :
    ∃ E, Orients U E ∧ score E = H.card :=
  disjoint_paths U sym H path D o trans f mem (next 0 1 rfl) (next 1 2 rfl)
    (next 3 4 rfl) (next 4 5 rfl) no no'

end GPInterval.Bip

/-! # Hamilton path suffixes and the full spectrum -/

namespace GPInterval.Bip

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V}

/-- Cut off k final vertices from a spanning path. Their indexing keeps
the path order, and the remaining initial vertices still form a path. -/
private theorem suffix {k : ℕ} (path : HasPath U univ) (hk : k ≤ Fintype.card V) :
    ∃ (H : Finset V) (f : Fin k ↪ V), HasPath U (univ \ H) ∧
      (∀ v, v ∈ H ↔ ∃ i, f i = v) ∧ H.card = k ∧
      ∀ i j : Fin k, i.val + 1 = j.val → U (f i) (f j) := by
  obtain ⟨r, order⟩ := path
  let cut := Fintype.card V - k
  have indices (i : Fin k) : ∃ v, r v = cut + i.val := by
    have lo : cut + i.val < (univ : Finset V).card := by
      rw [card_univ]
      unfold cut
      omega
    obtain ⟨v, _, eq⟩ := order.onto _ lo
    exact ⟨v, eq⟩
  let f : Fin k ↪ V := ⟨fun i => Classical.choose (indices i), by
    intro i j he
    have eq := congrArg r he
    change r (Classical.choose (indices i)) = r (Classical.choose (indices j)) at eq
    rw [Classical.choose_spec (indices i), Classical.choose_spec (indices j)] at eq
    exact Fin.ext (Nat.add_left_cancel eq)⟩
  have index (i : Fin k) : r (f i) = cut + i.val := Classical.choose_spec (indices i)
  let H := univ.map f
  have mem (v : V) : v ∈ H ↔ ∃ i, f i = v := by simp [H]
  have size : H.card = k := by simp [H]
  refine ⟨H, f, ?_, mem, size, ?_⟩
  · have count : (univ \ H).card = cut := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ, size]
    have first (v : V) : v ∈ univ \ H ↔ r v < cut := by
      simp only [mem_sdiff, mem_univ, true_and, mem]
      constructor
      · intro h
        by_contra! late
        have lt := order.lt v (mem_univ _)
        rw [card_univ] at lt
        let i : Fin k := ⟨r v - cut, by unfold cut; omega⟩
        exact h ⟨i, order.inj _ (mem_univ _) _ (mem_univ _) ((index i).trans
          (Nat.add_sub_of_le late))⟩
      · rintro early ⟨i, rfl⟩
        rw [index] at early
        omega
    refine ⟨r, ?_, ?_, ?_, ?_⟩
    · intro v hv
      rw [count]
      exact (first v).mp hv
    · intro i hi
      rw [count] at hi
      obtain ⟨v, _, eq⟩ := order.onto i (by rw [card_univ]; unfold cut at hi; omega)
      exact ⟨v, (first v).mpr (eq.trans_lt hi), eq⟩
    · intro u _ v _
      exact order.inj u (mem_univ _) v (mem_univ _)
    · intro u _ v _
      exact order.next u (mem_univ _) v (mem_univ _)
  · intro i j eq
    apply order.next _ (mem_univ _) _ (mem_univ _)
    rw [index, index]
    omega

omit [Fintype V] [DecidableEq V] in
private theorem no_triangle (part : V → Bool) (bip : ∀ u v, U u v → part u ≠ part v)
    {u v w : V} (uv : U u v) (vw : U v w) : ¬ U u w :=
  fun uw => bip u w uw (two_colours bip uv vw)

/-- Two induced paths on three vertices arise from the first six vertices
of the chosen suffix, regardless of chords between the triples. -/
theorem long_score (sym : ∀ u v, U u v ↔ U v u) (part : V → Bool)
    (bip : ∀ u v, U u v → part u ≠ part v) (path : HasPath U univ)
    {k : ℕ} (lo : 6 ≤ k) (hi : k ≤ Fintype.card V) :
    ∃ D, Orients U D ∧ score D = k := by
  obtain ⟨H, f, startPath, mem, size, step⟩ := suffix path hi
  let g : Fin 6 ↪ V :=
    ⟨fun i => f (i.castLE lo), fun _ _ eq => Fin.ext (congrArg (@Fin.val k) (f.injective eq))⟩
  have inside (i : Fin 6) : g i ∈ H := (mem _).mpr ⟨i.castLE lo, rfl⟩
  have next (i j : Fin 6) (e : i.val + 1 = j.val) : U (g i) (g j) :=
    step (i.castLE lo) (j.castLE lo) e
  have h := six U sym H startPath _ (orient_ok sym part bip false) (orient_trans part bip false H)
    g inside next (no_triangle part bip (next 0 1 rfl) (next 1 2 rfl))
    (no_triangle part bip (next 3 4 rfl) (next 4 5 rfl))
  rwa [size] at h

omit [DecidableEq V] in
/-- A bipartite graph on at least two vertices with a Hamilton path has
every general position score from two to its order, inclusive. -/
theorem traceable_bipartite_spectrum (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (part : V → Bool) (bip : ∀ u v, U u v → part u ≠ part v)
    (path : HasPath U univ) (size : 2 ≤ Fintype.card V) (k : ℕ) :
    (∃ D, Orients U D ∧ score D = k) ↔ 2 ≤ k ∧ k ≤ Fintype.card V := by
  classical
  have loopless : ∀ u, ¬ U u u := fun u h => bip u u h rfl
  obtain ⟨bounds, two, _, _⟩ := Track.traceable_no_consecutive U sym loopless path size
  constructor
  · rintro ⟨D, o, rfl⟩
    obtain ⟨S, _, heq⟩ := score_max D
    exact ⟨(bounds D o).1, heq ▸ card_le_univ S⟩
  rintro ⟨lo, hi⟩
  rcases (show k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ 6 ≤ k by omega) with rfl | rfl | rfl | rfl | big
  · exact two
  · exact three U sym loopless path hi
  · obtain ⟨H, f, rem, mem, card, step⟩ := suffix (k := 3) path (by omega)
    exact four U sym H rem f mem card hi step part bip
  · obtain ⟨H, f, rem, mem, card, step⟩ := suffix path hi
    exact five U sym H rem f mem card step part bip
  · exact long_score sym part bip path big hi

omit [DecidableEq V] in
/-- Interval form, including the trivial orders zero and one. -/
theorem traceable_bipartite_interval (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (part : V → Bool) (bip : ∀ u v, U u v → part u ≠ part v)
    (path : HasPath U univ) : Interval U := by
  intro D E od oe k lo hi
  by_cases n : 2 ≤ Fintype.card V
  · have spec := traceable_bipartite_spectrum U sym part bip path n
    exact (spec k).mpr ⟨((spec _).mp ⟨D, od, rfl⟩).1.trans lo,
      hi.trans ((spec _).mp ⟨E, oe, rfl⟩).2⟩
  obtain ⟨S, _, heq⟩ := score_max E
  have := card_le_univ S
  by_cases eq : score D = k
  · exact ⟨D, od, eq⟩
  exact ⟨E, oe, by omega⟩

end GPInterval.Bip
