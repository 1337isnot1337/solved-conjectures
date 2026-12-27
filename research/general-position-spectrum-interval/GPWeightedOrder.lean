import GPBipartite

/-!
# Orders excluding maximum transitive sets and the penultimate score

The general position score of an orientation is at most the transitive
capacity c(G), and some orientation attains that bound (Chandran et al.,
arXiv:2604.15909v1, Theorem 4.4, formalized in GPPaths).

If G contains an induced three-vertex path, `GPInterval.Rank.penultimate`
gives an orientation of score c(G) − 1. The proof applies to disconnected
graphs. On a prescribed terminal vertex set H with such a path,
`GPInterval.Rank.cut_score` gives a criterion for attaining c(G[H]) + 1.

Two induced three-vertex paths with disjoint closed neighbourhoods in H
give a stronger exclusion order and the exact score c(G[H]) whenever
the complement admits a spanning path. See `GPInterval.Rank.separated_order`
and `GPInterval.Rank.separated_score`.

We compare forward arc counts in increasing order of the tail rank.
Lexicographic maximization gives the same priority to earlier ranks as
exponentially decreasing weights.
-/

/-! # Orders excluding large transitive sets via one or two induced paths -/

namespace GPInterval.Rank
open Finset

variable {V : Type*}

/-- Refine an arbitrary block order to distinct natural-number ranks. -/
theorem refine_blocks [Fintype V] (k : V → ℕ) :
    ∃ r : V → ℕ, Function.Injective r ∧ ∀ u v, k u < k v → r u < r v := by
  let e := Fintype.equivFin V
  let r := fun u => k u * Fintype.card V + (e u).val
  have mono (u v : V) (h : k u < k v) : r u < r v := by
    have step := Nat.mul_le_mul_right (Fintype.card V) (show (k u).succ ≤ k v from h)
    rw [Nat.succ_mul] at step
    have := (e u).isLt
    unfold r
    omega
  refine ⟨r, ?_, mono⟩
  intro u v eq
  have same : k u = k v := by
    rcases lt_trichotomy (k u) (k v) with h | h | h
    · exact ((mono u v h).ne eq).elim
    · exact h
    exact ((mono v u h).ne eq.symm).elim
  unfold r at eq
  rw [same] at eq
  exact e.injective (Fin.ext (Nat.add_left_cancel eq))

variable [DecidableEq V] {U D : Arcs V} {S H : Finset V}

/-- To include x as a sink, it suffices that every arc of the remaining
set ending at a neighbour of x starts at another neighbour of x.
The same rule permits moving a vertex already in S to the end. -/
theorem insert_sink (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (o : Orients U D) (tr : TransitiveOn D S) (x : V)
    (pred : ∀ u ∈ S, u ≠ x → ∀ v ∈ S, D u v → U v x → U u x) :
    ∃ E, Orients U E ∧ TransitiveOn E (insert x S) ∧ Outside D E x ∧ ∀ v, ¬ E x v := by
  let E : Arcs V := fun u v => u ≠ x ∧ if v = x then U u v else D u v
  have same : Outside D E x := by
    intro u v hu hv
    simp [E, hu, hv]
  refine ⟨E, ?_, ?_, same, fun _ h => h.1 rfl⟩
  · intro u v
    by_cases hu : u = x
    · subst u
      by_cases hv : v = x
      · subst v
        simp [E, loopless]
      simp [E, hv, sym x v]
    by_cases hv : v = x
    · subst v
      simp [E, hu]
    simpa [E, hu, hv] using o u v
  intro u hu v hv w hw uv vw
  have us := (mem_insert.mp hu).resolve_left uv.1
  have vs := (mem_insert.mp hv).resolve_left vw.1
  have d := (same u v uv.1 vw.1).mpr uv
  by_cases e : w = x
  · subst w
    have vx : U v x := by simpa [E, vw.1] using vw
    exact ⟨uv.1, by simpa using pred u us uv.1 v vs d vx⟩
  exact (same u w uv.1 e).mp (tr u us v vs w ((mem_insert.mp hw).resolve_left e)
    d ((same v w vw.1 e).mpr vw))

/-- The two endpoints a, c occupy singleton blocks. The other four
blocks separate the possible adjacencies to them. -/
private structure Position (U : Arcs V) (a c u : V) (i : ℕ) : Prop where
  first : i = 0 ↔ u = a
  middle : i = 3 ↔ u = c
  left : U u a ↔ i = 1 ∨ i = 2
  right : U u c ↔ i = 1 ∨ i = 4
  bound : i ≤ 5

omit [DecidableEq V] in
private theorem blocks (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    {a c : V} (ac : a ≠ c) (no : ¬ U a c) :
    ∃ k : V → ℕ, ∀ u, Position U a c u (k u) := by
  classical
  let k (u : V) := if u = a then 0 else if U u a then
      (if U u c then 1 else 2) else if u = c then 3 else if U u c then 4 else 5
  refine ⟨k, fun u => ?_⟩
  have ca : ¬ U c a := fun e => no ((sym c a).mp e)
  by_cases ha : u = a
  · subst u
    constructor <;> simp [k, ac, no, loopless]
  by_cases hc : u = c
  · subst u
    constructor <;> simp [k, ac.symm, ca, loopless]
  by_cases ua : U u a <;> by_cases uc : U u c <;>
    constructor <;> simp [k, ha, hc, ua, uc]

/-- Membership in the union of the three closed neighbourhoods. -/
def Near (U : Arcs V) (a b c u : V) : Prop :=
  u = a ∨ u = b ∨ u = c ∨ U u a ∨ U u b ∨ U u c

/-- Each arc on T was already present on S or points into N. -/
def LocalChange (N : V → Prop) (D E : Arcs V) (S T : Finset V) : Prop :=
  ∀ u ∈ T, ∀ v ∈ T, E u v → (u ∈ S ∧ v ∈ S ∧ D u v) ∨ N v

omit [DecidableEq V] in
private theorem LocalChange.trans {N : V → Prop} {E F : Arcs V} {T R : Finset V}
    (p : LocalChange N D E S T) (q : LocalChange N E F T R) : LocalChange N D F S R := by
  intro u hu v hv e
  rcases q u hu v hv e with ⟨ut, vt, uv⟩ | h
  · exact p u ut v vt uv
  exact .inr h

private theorem local_sink {E : Arcs V} {a b c x : V}
    (point : x = a ∨ x = b ∨ x = c) (same : Outside D E x)
    (sink : ∀ u, ¬ E x u) : LocalChange (fun v => v = a ∨ v = b ∨ v = c) D E S (insert x S) := by
  intro u hu v hv e
  have ux : u ≠ x := fun h => sink v (h ▸ e)
  by_cases vx : v = x
  · exact .inr (vx.symm ▸ point)
  exact .inl ⟨(mem_insert.mp hu).resolve_left ux, (mem_insert.mp hv).resolve_left vx,
    (same u v ux vx).mpr e⟩

/-- Split the six blocks according to adjacency to b. The resulting keys
lie in [0,11], with the last key reserved for vertices outside the closed
neighbourhood of the path. Every transitive set respecting these keys
can gain one vertex, with all new arcs directed into the path. -/
theorem one_extension (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    {a b c : V} (ha : a ∈ H) (hb : b ∈ H) (hc : c ∈ H)
    (ab : U a b) (bc : U b c) (ac : a ≠ c) (no : ¬ U a c) :
    ∃ j : V → ℕ, (∀ u, j u ≤ 11) ∧ (∀ u, ¬ Near U a b c u → j u = 11) ∧
      ∀ S ⊆ H, ∀ D, Orients U D → TransitiveOn D S →
        (∀ u ∈ S, ∀ v ∈ S, D u v → j u ≤ j v) →
        ∃ T ⊆ H, S ⊆ T ∧ T.card = S.card + 1 ∧ ∃ E, Orients U E ∧ TransitiveOn E T ∧
          LocalChange (fun v => v = a ∨ v = b ∨ v = c) D E S T := by
  classical
  obtain ⟨k, pos⟩ := blocks sym loopless ac no
  let j (u : V) := 2 * k u + if U u b then 0 else 1
  have window (u : V) : 2 * k u ≤ j u ∧ j u ≤ 2 * k u + 1 := by
    unfold j
    split <;> omega
  refine ⟨j, ?_, ?_, ?_⟩
  · intro u
    have := (pos u).bound
    have := window u
    omega
  · intro u far
    simp only [Near, not_or] at far
    obtain ⟨ua, _, uc, xa, xb, xc⟩ := far
    have last : k u = 5 := by
      have := mt (pos u).first.mp ua
      have := mt (pos u).middle.mp uc
      have := mt (pos u).left.mpr xa
      have := mt (pos u).right.mpr xc
      have := (pos u).bound
      omega
    simp [j, xb, last]
  intro S sub D o tr forward
  have tie (u v : V) (lt : j u ≤ j v) (eq : k u = k v) (vb : U v b) : U u b := by
    by_contra ub
    simp [j, ub, vb, eq] at lt
  have ka := (pos a).first.mpr rfl
  have kc := (pos c).middle.mpr rfl
  have step {u v : V} (hu : u ∈ S) (hv : v ∈ S) (e : D u v) : k u ≤ k v := by
    have := window u
    have := window v
    have := forward u hu v hv e
    omega
  have arc {u v : V} (hu : u ∈ S) (hv : v ∈ S) (adj : U u v) (lt : k u < k v) :
      D u v := ((o u v).2.2 adj).resolve_right (fun e => lt.not_ge (step hv hu e))
  -- An earlier selected vertex adjacent to u is also adjacent to every successor of u.
  have propagate {t u v : V} (ht : t ∈ S) (hu : u ∈ S) (hv : v ∈ S)
      (ut : U u t) (lt : k t < k u) (e : D u v) : U v t :=
    (sym t v).mp ((o t v).1 (tr t ht u hu v hv (arc ht hu ((sym u t).mp ut) lt) e))
  -- All neighbours of a precede its non-neighbours other than a itself.
  have predA (u : V) (hu : u ∈ S) (ua : u ≠ a) (v : V) (hv : v ∈ S)
      (uv : D u v) (va : U v a) : U u a := by
    have := step hu hv uv
    have := (pos v).left.mp va
    have := mt (pos u).first.mp ua
    exact (pos u).left.mpr (by omega)
  obtain ⟨E, oe, te, same, sink⟩ := insert_sink sym loopless o tr a predA
  have change : LocalChange (fun v => v = a ∨ v = b ∨ v = c) D E S (insert a S) :=
    local_sink (.inl rfl) same sink
  by_cases sa : a ∈ S
  case neg =>
    exact ⟨insert a S, insert_subset ha sub, subset_insert _ _, card_insert_of_notMem sa, E, oe, te, change⟩
  rw [insert_eq_of_mem sa] at te change
  -- Move a to the end. An arc into a neighbour of c cannot start in
  -- block 2, since propagation from a would put its head in block 1.
  have predC : ∀ u ∈ S, u ≠ c → ∀ v ∈ S, E u v → U v c → U u c := by
    intro u hu uc v hv uv vc
    have ua : u ≠ a := fun h => sink v (h ▸ uv)
    have va : v ≠ a := fun h => no (h ▸ vc)
    have d := (same u v ua va).mpr uv
    have le := step hu hv d
    have right := (pos v).right.mp vc
    have not0 := mt (pos u).first.mp ua
    have not3 := mt (pos u).middle.mp uc
    have not2 : k u ≠ 2 := by
      intro two
      have adj := (pos u).left.mpr (.inr two)
      have := (pos v).left.mp (propagate sa hu hv adj (by omega) d)
      omega
    exact (pos u).right.mpr (by omega)
  by_cases sc : c ∈ S
  case neg =>
    obtain ⟨F, ofF, tf, same', sink'⟩ := insert_sink sym loopless oe te c predC
    exact ⟨insert c S, insert_subset hc sub, subset_insert _ _, card_insert_of_notMem sc, F, ofF, tf,
      change.trans (local_sink (.inr (.inr rfl)) same' sink')⟩
  -- Back in the original order, every common neighbour would force the
  -- missing shortcut a → c. In particular b cannot be selected.
  have excluded (u : V) (hu : u ∈ S) : k u ≠ 1 := by
    intro one
    have au := (sym u a).mp ((pos u).left.mpr (.inl one))
    have uc := (pos u).right.mpr (.inl one)
    exact no ((o a c).1 (tr a sa u hu c sc (arc sa hu au (by omega)) (arc hu sc uc (by omega))))
  -- Arcs starting away from a and c stay inside one block, so their
  -- tails inherit adjacency to b by the within-block order.
  have predB : ∀ u ∈ S, u ≠ b → ∀ v ∈ S, D u v → U v b → U u b := by
    intro u hu _ v hv uv vb
    by_cases ua : u = a
    · exact ua.symm ▸ ab
    by_cases uc : u = c
    · exact uc.symm ▸ (sym b c).mp bc
    refine tie u v (forward u hu v hv uv) ?_ vb
    have le := step hu hv uv
    have not0 := mt (pos u).first.mp ua
    have not1 := excluded u hu
    have not3 := mt (pos u).middle.mp uc
    have bound := (pos v).bound
    by_cases two : k u = 2
    · have adj := (pos u).left.mpr (.inr two)
      have := (pos v).left.mp (propagate sa hu hv adj (by omega) uv)
      omega
    by_cases four : k u = 4
    · have adj := (pos u).right.mpr (.inr four)
      have := (pos v).right.mp (propagate sc hu hv adj (by omega) uv)
      omega
    omega
  have sb : b ∉ S := by
    intro h
    have := (pos b).left.mp ((sym a b).mp ab)
    have := (pos b).right.mp bc
    exact excluded b h (by omega)
  obtain ⟨F, ofF, tf, same', sink'⟩ := insert_sink sym loopless o tr b predB
  exact ⟨insert b S, insert_subset hb sub, subset_insert _ _, card_insert_of_notMem sb, F, ofF, tf,
    local_sink (.inr (.inl rfl)) same' sink'⟩

omit [DecidableEq V] in
private theorem extension_bound (sub : S ⊆ H) (o : Orients U D) (tr : TransitiveOn D S) :
    S.card ≤ cap U H := by
  classical
  unfold cap
  exact Finset.le_sup (mem_filter.mpr ⟨mem_powerset.mpr sub, D, o, tr⟩)

/-- If H contains an induced path a, b, c, there is a linear order for
which every forward transitive subset of H is smaller than the capacity. -/
theorem excluding_order {V : Type*} [Fintype V] [DecidableEq V] (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (H : Finset V) {a b c : V} (ha : a ∈ H) (hb : b ∈ H)
    (hc : c ∈ H) (ab : U a b) (bc : U b c) (ac : a ≠ c) (no : ¬ U a c) :
    ∃ r : V → ℕ, (∀ u ∈ H, ∀ v ∈ H, r u = r v → u = v) ∧
      ∀ S ⊆ H, ∀ D, Orients U D → TransitiveOn D S →
        (∀ u ∈ S, ∀ v ∈ S, D u v → r u < r v) → S.card < cap U H := by
  obtain ⟨j, _, _, extend⟩ := one_extension sym loopless ha hb hc ab bc ac no
  obtain ⟨r, inj, mono⟩ := refine_blocks j
  refine ⟨r, fun _ _ _ _ h => inj h, ?_⟩
  intro S sub D o tr forward
  obtain ⟨T, subT, _, size, E, oe, te, _⟩ := extend S sub D o tr
    (fun u hu v hv e => Nat.le_of_not_lt (fun h => (forward u hu v hv e).not_ge (mono v u h).le))
  have := extension_bound subT oe te
  omega

/-- For two induced three-vertex paths whose closed neighbourhoods in H
are disjoint, one order excludes the two largest possible subset sizes. -/
theorem separated_order {V : Type*} [Fintype V] [DecidableEq V] (U : Arcs V)
    (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u) (H : Finset V)
    {a b c d e f : V} (ha : a ∈ H) (hb : b ∈ H) (hc : c ∈ H)
    (ab : U a b) (bc : U b c) (ac : a ≠ c) (no : ¬ U a c)
    (hd : d ∈ H) (he : e ∈ H) (hf : f ∈ H)
    (de : U d e) (ef : U e f) (df : d ≠ f) (gap : ¬ U d f)
    (sep : ∀ u ∈ H, (u = a ∨ u = b ∨ u = c ∨ U u a ∨ U u b ∨ U u c) →
      ¬ (u = d ∨ u = e ∨ u = f ∨ U u d ∨ U u e ∨ U u f)) :
    ∃ r : V → ℕ, (∀ u ∈ H, ∀ v ∈ H, r u = r v → u = v) ∧
      ∀ S ⊆ H, ∀ D, Orients U D → TransitiveOn D S →
        (∀ u ∈ S, ∀ v ∈ S, D u v → r u < r v) → S.card + 2 ≤ cap U H := by
  obtain ⟨k, bk, fk, left⟩ := one_extension sym loopless ha hb hc ab bc ac no
  obtain ⟨l, bl, fl, right⟩ := one_extension sym loopless hd he hf de ef df gap
  -- The first neighbourhood comes first. The second comes last in reverse order.
  let joint (u : V) := k u + (11 - l u)
  have apart (u : V) (hu : u ∈ H) : k u = 11 ∨ l u = 11 := by
    by_cases h : Near U a b c u
    · exact .inr (fl u (sep u hu h))
    exact .inl (fk u h)
  obtain ⟨r, inj, mono⟩ := refine_blocks joint
  refine ⟨r, fun _ _ _ _ h => inj h, ?_⟩
  intro S sub D o tr forward
  have both (u : V) (hu : u ∈ S) (v : V) (hv : v ∈ S) (edge : D u v) :
      k u ≤ k v ∧ l v ≤ l u := by
    have le : joint u ≤ joint v :=
      Nat.le_of_not_lt (fun h => (forward u hu v hv edge).not_ge (mono v u h).le)
    unfold joint at le
    have := apart u (sub hu)
    have := apart v (sub hv)
    have := bk u
    have := bk v
    have := bl u
    have := bl v
    omega
  obtain ⟨T, subT, _, sizeT, E, oe, te, changed⟩ :=
    left S sub D o tr (fun u hu v hv edge => (both u hu v hv edge).1)
  -- Every changed arc has both ends in the first neighbourhood, so
  -- both have the same second key. Reverse and apply the extension again.
  let rev : Arcs V := fun u v => E v u
  have orev : Orients U rev := by
    intro u v
    exact ⟨fun edge => (sym v u).mp ((oe v u).1 edge), (oe v u).2.1,
      fun edge => ((oe u v).2.2 edge).symm⟩
  have trev : TransitiveOn rev T :=
    fun u hu v hv w hw uv vw => te w hw v hv u hu vw uv
  have back (u : V) (hu : u ∈ T) (v : V) (hv : v ∈ T) (edge : rev u v) : l u ≤ l v := by
    rcases changed v hv u hu edge with ⟨vs, us, old⟩ | point
    · exact (both v vs u us old).2
    have adj := (oe v u).1 edge
    have ⟨nv, nu⟩ : Near U a b c v ∧ Near U a b c u := by
      rcases point with rfl | rfl | rfl <;> simp [Near, adj]
    exact ((fl u (sep u (subT hu) nu)).trans (fl v (sep v (subT hv) nv)).symm).le
  obtain ⟨R, subR, _, sizeR, F, ofF, tf, _⟩ := right T subT rev orev trev back
  have := extension_bound subR ofF tf
  omega

end GPInterval.Rank

/-! # Lexicographic maximization and selected vertices -/

namespace GPInterval.Rank
open Finset

/-- Maximize a finite sequence of natural numbers lexicographically.
An alternative which does as well at all preceding indices cannot improve
the current index. -/
private theorem lex_max {α : Type*} [Fintype α] (P : α → Prop) (ex : ∃ x, P x)
    (f : α → ℕ → ℕ) (n : ℕ) :
    ∃ x, P x ∧ ∀ y, P y → ∀ i < n, (∀ j < i, f x j ≤ f y j) → f y i ≤ f x i := by
  classical
  induction n with
  | zero =>
    obtain ⟨x, hx⟩ := ex
    exact ⟨x, hx, fun _ _ _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨x, hx, best⟩ := ih
    let F := univ.filter (fun y => P y ∧ ∀ j < n, f x j ≤ f y j)
    have hf : x ∈ F := mem_filter.mpr ⟨mem_univ _, hx, fun _ _ => le_rfl⟩
    obtain ⟨z, hz, top⟩ := exists_max_image F (fun u => f u n) ⟨x, hf⟩
    obtain ⟨pz, le⟩ := (mem_filter.mp hz).2
    refine ⟨z, pz, ?_⟩
    intro y py i hi h
    have good : ∀ j < i, f x j ≤ f y j :=
      fun j hj => (le j (by omega)).trans (h j hj)
    rcases (Nat.lt_succ_iff.mp hi).eq_or_lt with rfl | lt
    · exact top y (mem_filter.mpr ⟨mem_univ _, py, good⟩)
    exact (best y py i lt good).trans (le i lt)

variable {V : Type*} [Fintype V]

/-- Forward arcs from rank i inside H. -/
private noncomputable def forward (H : Finset V) (r : V → ℕ) (D : Arcs V) (i : ℕ) :
    Finset (V × V) := by
  classical
  exact (H ×ˢ H).filter (fun p => r p.1 = i ∧ i < r p.2 ∧ D p.1 p.2)

omit [Fintype V] in
private theorem mem_forward {H : Finset V} {r : V → ℕ} {D : Arcs V} {i : ℕ} {u v : V} :
    (u, v) ∈ forward H r D i ↔ u ∈ H ∧ v ∈ H ∧ r u = i ∧ i < r v ∧ D u v := by
  classical
  simp [forward, and_assoc]

/-- Choose an orientation satisfying P. Any vertex that can be made a sink
while preserving P has all its outgoing edges inside H pointing forward.
Otherwise a move at x adds a forward arc at an earlier rank r y, and no
forward arc is lost at any rank up to and including r y. -/
theorem extremal (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (H : Finset V) (r : V → ℕ) (inj : ∀ u ∈ H, ∀ v ∈ H, r u = r v → u = v)
    (P : Arcs V → Prop) (ex : ∃ D, P D) (orient : ∀ D, P D → Orients U D) :
    ∃ D, P D ∧ ∀ x ∈ H, ∀ E, P E → Outside D E x → (∀ u, U u x → E u x) →
      ∀ y ∈ H, D x y → r x < r y := by
  classical
  obtain ⟨D, pd, best⟩ :=
    lex_max P ex (fun D i => (forward H r D i).card) (H.sup r + 1)
  refine ⟨D, pd, ?_⟩
  intro x hx E pe out intoX y hy dxy
  have o := orient D pd
  have ne : r x ≠ r y := by
    intro eq
    obtain rfl := inj x hx y hy eq
    exact (o x x).2.1 dxy dxy
  by_contra! le
  have lt : r y < r x := lt_of_le_of_ne le ne.symm
  have sub (i : ℕ) (hi : i ≤ r y) : forward H r D i ⊆ forward H r E i := by
    rintro ⟨u, v⟩ h
    obtain ⟨hu, hv, ru, rv, duv⟩ := mem_forward.mp h
    refine mem_forward.mpr ⟨hu, hv, ru, rv, ?_⟩
    have ux : u ≠ x := fun eq => by rw [eq] at ru; omega
    by_cases vx : v = x
    · subst v
      exact intoX u ((o u x).1 duv)
    exact (out u v ux vx).mp duv
  have added : forward H r D (r y) ⊂ forward H r E (r y) := by
    refine (ssubset_iff_of_subset (sub _ le_rfl)).mpr ⟨(y, x), ?_, ?_⟩
    · exact mem_forward.mpr ⟨hy, hx, rfl, lt, intoX y ((sym x y).mp ((o x y).1 dxy))⟩
    intro h
    exact (o x y).2.1 dxy (mem_forward.mp h).2.2.2.2
  have hi := Nat.lt_succ_of_le (Finset.le_sup (f := r) hy)
  exact (card_lt_card added).not_ge (best E pe _ hi (fun j hj => card_le_card (sub j hj.le)))

omit [Fintype V] in
/-- The two-step argument underlying cap_upper, retaining transitivity. -/
theorem general_transitive {U D : Arcs V} (o : Orients U D) {S : Finset V}
    (g : General D S) : TransitiveOn D S := by
  intro a ha b hb c hc ab bc
  have ne {u v : V} (uv : D u v) : u ≠ v := by
    rintro rfl
    exact (o u u).2.1 uv uv
  have ac : a ≠ c := fun eq => (o a b).2.1 ab (eq.symm ▸ bc)
  by_contra gap
  apply g a ha b hb c hc (ne ab) (ne bc) ac
  refine ⟨1, 1, ⟨b, ab, rfl⟩, ⟨c, bc, rfl⟩, ?_⟩
  intro k hk w
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · exact ac w
  obtain ⟨z, az, zc⟩ := w
  exact gap ((show z = c from zc) ▸ az)

/-- Under an omitted score, any prescribed order captures a transitive set
of at least t−1 vertices in H, as soon as one initial state reaches t. -/
theorem selected_order [DecidableEq V] (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (H : Finset V) (r : V → ℕ) (inj : ∀ u ∈ H, ∀ v ∈ H, r u = r v → u = v)
    {D : Arcs V} (s : Bip.State U H D) {t : ℕ} (hi : t ≤ score D) (missing : Bip.Missing U t) :
    ∃ S ⊆ H, ∃ E, Orients U E ∧ TransitiveOn E S ∧
      (∀ u ∈ S, ∀ v ∈ S, E u v → r u < r v) ∧ t ≤ S.card + 1 := by
  let P : Arcs V → Prop := fun E => Bip.State U H E ∧ t ≤ score E
  obtain ⟨E, ⟨st, big⟩, best⟩ :=
    extremal U sym H r inj P ⟨D, s, hi⟩ (fun _ h => h.1.o)
  obtain ⟨S, sub, g, lo, sink⟩ := Bip.choose sym missing st big
  refine ⟨S, sub, E, st.o, general_transitive st.o g, ?_, lo⟩
  intro u hu v hv
  obtain ⟨F, sf, lf, same, _, into⟩ := sink u hu
  exact best u (sub hu) F ⟨sf, lf⟩ same into v (sub hv)

/-- With no initial path, all selected vertices contribute to the bound.
Maximize on the reversed orientations so the selected source operation
on the original orientation is a sink operation for the extremal lemma. -/
theorem global_order (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (r : V → ℕ) (inj : ∀ u ∈ univ, ∀ v ∈ univ, r u = r v → u = v)
    {D : Arcs V} (o : Orients U D) {t : ℕ} (hi : t ≤ score D) (missing : Bip.Missing U t) :
    ∃ S, ∃ E, Orients U E ∧ TransitiveOn E S ∧
      (∀ u ∈ S, ∀ v ∈ S, E u v → r u < r v) ∧ t < S.card := by
  classical
  let op : Arcs V → Arcs V := fun G x y => G y x
  let P : Arcs V → Prop := fun E => Orients U (op E) ∧ t ≤ score (op E)
  have orient (E : Arcs V) (h : P E) : Orients U E := by
    intro u v
    exact ⟨fun e => (sym v u).mp ((h.1 v u).1 e), (h.1 v u).2.1,
      fun e => ((h.1 u v).2.2 e).symm⟩
  obtain ⟨E, pe, best⟩ := extremal U sym univ r inj P ⟨op D, o, hi⟩ orient
  obtain ⟨S, g, size⟩ := score_max (op E)
  have high : t < S.card := size.symm ▸ lt_of_le_of_ne pe.2 (missing (op E) pe.1).symm
  have tr := general_transitive pe.1 g
  refine ⟨S, E, orient E pe, ?_, ?_, high⟩
  · exact fun u hu v hv w hw uv vw => tr w hw v hv u hu vw uv
  intro u hu v _
  obtain ⟨F, ofF, out, src, keep⟩ := Track.make_source U (op E) sym pe.1 u S g hu
  have big : t ≤ score F := by
    have remain := score_bound F _ keep
    have drop := card_erase_add_one hu
    omega
  apply best u (mem_univ _) (op F) ⟨ofF, big⟩ (fun a b ha hb => out b a hb ha) _ v (mem_univ _)
  exact fun a adj => ((ofF u a).2.2 ((sym a u).mp adj)).resolve_right (src a)

end GPInterval.Rank

/-! # Initial orientations and exact scores -/

namespace GPInterval.Rank
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The complement is an initial directed geodesic, while a largest
transitively orientable part of H is in general position. -/
theorem initial (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (H : Finset V) {r : V → ℕ} (path : PathOrder U (univ \ H) r) :
    ∃ (E : Arcs V) (R : Finset V), Bip.State U H E ∧
      Ranked E (univ \ H) r (univ \ H).card ∧ R ⊆ H ∧ R.card = cap U H ∧ General E R := by
  have join : Join U ∅ := ⟨sym, by simp⟩
  obtain ⟨G, og⟩ := simple_orientation U sym loopless
  obtain ⟨R, D, sub, o, trans, size⟩ := cap_attained U G og H
  have out : ∀ v ∈ R, v ∉ (∅ : Finset V) ∧ v ∉ univ \ H := by
    intro v hv
    simp [sub hv]
  obtain ⟨E, oe, prep, rank⟩ := prepare_order U D ∅ (univ \ H) R join o out trans r path
  have g := prepared_general U E ∅ (univ \ H) _ ∅ join oe prep
    (empty_subset _) (empty_subset _) (by simp)
  exact ⟨E, R, ⟨oe, r, path, rank⟩, rank, sub, size, by simpa using g⟩

end GPInterval.Rank

namespace GPInterval.Rank
open Finset

variable {V : Type*} [Fintype V]

/-- If H contains an induced three-vertex path and some orientation with
an initial geodesic outside H reaches capacity plus one, the exact score
capacity plus one is attained. -/
theorem cut_score [DecidableEq V] (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (H : Finset V) {a b c : V}
    (ha : a ∈ H) (hb : b ∈ H) (hc : c ∈ H)
    (ab : U a b) (bc : U b c) (ac : a ≠ c) (no : ¬ U a c)
    {D : Arcs V} (s : Bip.State U H D) (hi : cap U H + 1 ≤ score D) :
    ∃ E, Orients U E ∧ score E = cap U H + 1 := by
  by_contra miss
  obtain ⟨r, inj, exclude⟩ := excluding_order U sym loopless H ha hb hc ab bc ac no
  obtain ⟨S, sub, E, o, tr, fwd, size⟩ :=
    selected_order U sym H r inj s hi (fun F ofF eq => miss ⟨F, ofF, eq⟩)
  have := exclude S sub E o tr fwd
  omega

/-- Every graph with an induced three-vertex path attains the score just
below its maximum, without any spanning path hypothesis. -/
theorem penultimate (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) {a b c : V} (ab : U a b) (bc : U b c)
    (ac : a ≠ c) (no : ¬ U a c) :
    ∃ E, Orients U E ∧ score E = cap U univ - 1 := by
  classical
  by_contra miss
  obtain ⟨r, inj, exclude⟩ := excluding_order U sym loopless univ
    (mem_univ _) (mem_univ _) (mem_univ _) ab bc ac no
  obtain ⟨G, og⟩ := simple_orientation U sym loopless
  obtain ⟨D, od, top⟩ := attain_max U G og ∅ ⟨sym, by simp⟩
  have hi : cap U univ - 1 ≤ score D := by
    rw [top]
    simp [joinMax]
  obtain ⟨S, E, o, tr, fwd, size⟩ :=
    global_order U sym r inj od hi (fun F ofF eq => miss ⟨F, ofF, eq⟩)
  have := exclude S (subset_univ _) E o tr fwd
  omega

/-- If the complement of H admits a spanning path (possibly empty)
and H contains two induced three-vertex paths with disjoint closed
neighbourhoods in H, its transitive capacity is a score of the full graph. -/
theorem separated_score [DecidableEq V] (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (H : Finset V) (path : HasPath U (univ \ H))
    {a b c d e f : V} (ha : a ∈ H) (hb : b ∈ H) (hc : c ∈ H)
    (ab : U a b) (bc : U b c) (ac : a ≠ c) (no : ¬ U a c)
    (hd : d ∈ H) (he : e ∈ H) (hf : f ∈ H)
    (de : U d e) (ef : U e f) (df : d ≠ f) (gap : ¬ U d f)
    (sep : ∀ u ∈ H, (u = a ∨ u = b ∨ u = c ∨ U u a ∨ U u b ∨ U u c) →
      ¬ (u = d ∨ u = e ∨ u = f ∨ U u d ∨ U u e ∨ U u f))
    {t : ℕ} (target : cap U H = t) : ∃ E, Orients U E ∧ score E = t := by
  by_contra miss
  obtain ⟨r, inj, exclude⟩ :=
    separated_order U sym loopless H ha hb hc ab bc ac no hd he hf de ef df gap sep
  obtain ⟨_, order⟩ := path
  obtain ⟨D, R, state, _, _, card, gen⟩ := initial U sym loopless H order
  have hi : t ≤ score D := by rw [← target, ← card]; exact score_bound D R gen
  obtain ⟨S, sub, E, o, tr, fwd, size⟩ :=
    selected_order U sym H r inj state hi (fun F ofF eq => miss ⟨F, ofF, eq⟩)
  have := exclude S sub E o tr fwd
  omega

end GPInterval.Rank
