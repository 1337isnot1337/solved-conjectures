import GPPairSideBridge

/-!
# Orienting a path with a terminal clique

The first one or two vertices of the clique complete a directed geodesic.
The rest of the clique receives every edge of the cut. Two different
directions of the geodesic either give the required reachability, or
exhibit bridges where the path can be split.
-/

namespace GPInterval.Rank.Pair
open Finset

namespace Tail

variable {V : Type*} {U F : Arcs V} {W : Finset V} {r : V → ℕ} {m j : ℕ} {p : V}

/-- The rank used on the first j vertices of the path. -/
private def idx (r : V → ℕ) (j : ℕ) (rev : Bool) (x : V) : ℕ :=
  if rev then j - 1 - r x else r x

private def step (s : V → ℕ) (x y : V) : Prop :=
  s y = s x + 1 ∨ s y + 1 < s x

private def rule (r : V → ℕ) (j : ℕ) (rev : Bool) (x y : V) : Prop :=
  if r x < j ∧ r y < j then step (idx r j rev) x y else r x < r y

private structure Design (U F : Arcs V) (W : Finset V) (r : V → ℕ)
    (j : ℕ) (rev : Bool) : Prop where
  o : Orients U F
  arc : ∀ x ∈ W, ∀ y ∈ W, F x y ↔ U x y ∧ rule r j rev x y

private theorem design [Fintype V] (sym : ∀ x y, U x y ↔ U y x)
    (loopless : ∀ x, ¬ U x x) (path : PathOrder U W r) (j : ℕ) (rev : Bool) :
    ∃ F, Design U F W r j rev := by
  classical
  obtain ⟨D, od⟩ := simple_orientation U sym loopless
  let F : Arcs V := fun x y => if x ∈ W ∧ y ∈ W then U x y ∧ rule r j rev x y else D x y
  have arc : ∀ x ∈ W, ∀ y ∈ W, F x y ↔ U x y ∧ rule r j rev x y := by
    intro x hx y hy
    simp [F, hx, hy]
  refine ⟨F, ?_, arc⟩
  intro x y
  by_cases h : x ∈ W ∧ y ∈ W
  · rw [arc x h.1 y h.2, arc y h.2 x h.1]
    have ne (e : U x y) : r x ≠ r y :=
      fun eq => loopless y (path.inj x h.1 y h.2 eq ▸ e)
    refine ⟨And.left, fun a b => ?_, fun e => ?_⟩
    · have a' := a.2
      have b' := b.2
      unfold rule at a' b'
      split at a' <;> split at b' <;> unfold step at * <;> omega
    · have n := ne e
      have d := (sym x y).mp e
      suffices rule r j rev x y ∨ rule r j rev y x from
        this.imp (fun t => ⟨e, t⟩) (fun t => ⟨d, t⟩)
      cases rev <;> simp only [rule, step, idx] <;> split_ifs <;> omega
  have g : ¬ (y ∈ W ∧ x ∈ W) := fun a => h a.symm
  simpa only [F, ite_eq_right h, ite_eq_right g] using od x y

private theorem card_initial (path : PathOrder U W r) (le : j ≤ W.card) :
    (W.filter fun x => r x < j).card = j := by
  let A := W.filter fun x => r x < j
  have im : A.image r = range j := by
    ext i
    rw [mem_image, mem_range]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact (mem_filter.mp hx).2
    intro hi
    obtain ⟨x, hx, eq⟩ := path.onto i (hi.trans_le le)
    exact ⟨x, mem_filter.mpr ⟨hx, eq ▸ hi⟩, eq⟩
  have inj : Set.InjOn r A := by
    intro x hx y hy eq
    exact path.inj x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 eq
  change A.card = j
  rw [← card_image_of_injOn inj, im, card_range]

private theorem card_final (path : PathOrder U W r) (le : j ≤ W.card) :
    (W.filter fun x => j ≤ r x).card + j = W.card := by
  have e := card_filter_add_card_filter_not (s := W) (fun x => r x < j)
  rw [card_initial path le, add_comm] at e
  simpa only [not_lt] using e

variable {rev : Bool}

private theorem ranked (sym : ∀ x y, U x y ↔ U y x)
    (path : PathOrder U W r) (le : j ≤ W.card) (d : Design U F W r j rev) :
    Ranked (restricted F W) (W.filter fun x => r x < j) (idx r j rev) j := by
  constructor
  · intro x hx
    have := (mem_filter.mp hx).2
    cases rev <;> simp [idx] <;> omega
  · intro i hi
    let t := if rev then j - 1 - i else i
    have lt : t < j := by cases rev <;> simp [t] <;> omega
    obtain ⟨x, hx, e⟩ := path.onto t (lt.trans_le le)
    refine ⟨x, mem_filter.mpr ⟨hx, e ▸ lt⟩, ?_⟩
    simp only [idx, e, t]
    cases rev <;> simp
    omega
  · intro x hx y hy e
    obtain ⟨hx, lx⟩ := mem_filter.mp hx
    obtain ⟨hy, ly⟩ := mem_filter.mp hy
    refine ⟨(d.arc x hx y hy).mpr ⟨?_, ?_⟩, hx, hy⟩
    · cases rev
      · exact path.next x hx y hy e
      · exact (sym y x).mp (path.next y hy x hx (by simp [idx] at e; omega))
    · rw [rule, ite_eq_left ⟨lx, ly⟩]
      exact .inl e.symm
  · rintro x y hy ⟨f, hx, hy'⟩
    have ly := (mem_filter.mp hy).2
    have a := ((d.arc x hx y hy').mp f).2
    have lx : r x < j := by
      by_contra h
      simp [rule, h] at a
      omega
    refine ⟨mem_filter.mpr ⟨hx, lx⟩, ?_⟩
    rw [rule, ite_eq_left ⟨lx, ly⟩, step] at a
    omega

private theorem count (sym : ∀ x y, U x y ↔ U y x)
    (path : PathOrder U W r) (le : j ≤ W.card) (d : Design U F W r j rev)
    {S : Finset V} (gen : General (restricted F W) S)
    (sub : S ⊆ W.filter fun x => r x < j) : S.card ≤ 2 := by
  have rank := ranked sym path le d
  refine rank_count _ S (idx r j rev) 1 gen ?_ ?_
  · intro x hx y hy z hz
    exact ranked_between _ _ _ _ rank (sub hx) (sub hy) (sub hz)
  intro i
  apply card_le_one_iff.mpr
  intro x y hx hy
  obtain ⟨hx, ex⟩ := mem_filter.mp hx
  obtain ⟨hy, ey⟩ := mem_filter.mp hy
  obtain ⟨hx, lx⟩ := mem_filter.mp (sub hx)
  obtain ⟨hy, ly⟩ := mem_filter.mp (sub hy)
  apply path.inj x hx y hy
  cases rev <;> simp [idx] at ex ey <;> omega

private theorem upper [DecidableEq V] (sym : ∀ x y, U x y ↔ U y x)
    (path : PathOrder U W r) (le : j ≤ W.card) (d : Design U F W r j rev) :
    scoreOn F W + j ≤ W.card + 2 := by
  obtain ⟨S, sub, gen, eq⟩ := scoreOn_max F W
  let A := W.filter fun x => r x < j
  have g : General (restricted F W) (S ∩ A) :=
    fun x hx y hy z hz => gen x (mem_inter.mp hx).1 y (mem_inter.mp hy).1 z (mem_inter.mp hz).1
  have left := count sym path le d g inter_subset_right
  have right : S \ A ⊆ W.filter fun x => j ≤ r x := by
    intro x hx
    obtain ⟨hs, h⟩ := mem_sdiff.mp hx
    exact mem_filter.mpr ⟨sub hs, le_of_not_gt (fun t => h (mem_filter.mpr ⟨sub hs, t⟩))⟩
  have := card_le_card right
  have := card_final path le
  have := card_inter_add_card_sdiff S A
  omega

private theorem monotone_tail (d : Design U F W r j rev)
    {n : ℕ} {x y : V} (hx : j ≤ r x) (w : Walk (restricted F W) n x y) :
    r x ≤ r y := by
  induction n generalizing x with
  | zero => exact (congrArg r (show x = y from w)).le
  | succ n ih =>
    obtain ⟨z, ⟨f, hx', hz⟩, w⟩ := w
    have a := ((d.arc x hx' z hz).mp f).2
    simp [rule, not_lt.mpr hx] at a
    exact a.le.trans (ih (hx.trans a.le) w)

/-- A geodesic between two clique vertices can only run against the
clique order if both are among the one or two initial vertices. -/
private theorem lower (path : PathOrder U W r)
    (cl : Clique U (W.filter fun x => m ≤ r x)) (le : m ≤ W.card)
    (small : j ≤ m + 2) (d : Design U F W r j rev) :
    W.card ≤ scoreOn F W + m := by
  have g : General (restricted F W) (W.filter fun x => m ≤ r x) := by
    rintro x hx y hy z hz xy yz xz ⟨a, b, l, t, short⟩
    have ax : 0 < a := Nat.pos_of_ne_zero (by rintro rfl; exact xy l)
    have by' : 0 < b := Nat.pos_of_ne_zero (by rintro rfl; exact yz t)
    have e := cl x hx z hz xz
    obtain ⟨hx, lx⟩ := mem_filter.mp hx
    obtain ⟨hy, ly⟩ := mem_filter.mp hy
    obtain ⟨hz, lz⟩ := mem_filter.mp hz
    have nx : r x ≠ r y := fun h => xy (path.inj x hx y hy h)
    have ny : r y ≠ r z := fun h => yz (path.inj y hy z hz h)
    have nz : r x ≠ r z := fun h => xz (path.inj x hx z hz h)
    have h1 : j ≤ r x → r x ≤ r y := fun h => monotone_tail d h l
    have h2 : j ≤ r y → r y ≤ r z := fun h => monotone_tail d h t
    have right : j ≤ r z := by omega
    apply short 1 (by omega)
    exact ⟨z, ⟨(d.arc x hx z hz).mpr ⟨e, by simp [rule, not_lt.mpr right]; omega⟩, hx, hz⟩, rfl⟩
  have := scoreOn_bound F W _ (filter_subset _ _) g
  have := card_final path le
  omega

private def Found (U F : Arcs V) (W : Finset V) (p x : V) : Prop :=
  ∃ n, Walk (sideWithSource U F W p) n p x

private theorem direct {x : V} (hx : x ∈ W) (e : U p x) : Found U F W p x :=
  ⟨1, x, .inr ⟨rfl, hx, e⟩, rfl⟩

private theorem follow {x y : V} (h : Found U F W p x)
    (hx : x ∈ W) (hy : y ∈ W) (f : F x y) : Found U F W p y := by
  obtain ⟨n, w⟩ := h
  exact ⟨n+1, Two.append w (show Walk _ 1 x y from ⟨y, .inl ⟨f, hx, hy⟩, rfl⟩)⟩

private theorem all_found (lo : 3 ≤ scoreOn F W)
    (all : ∀ x ∈ W, Found U F W p x) : AvoidBound U F W p := by
  intro S sub _ miss
  have e : S = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨n, w⟩ := all x (sub hx)
    exact miss x hx n w
  simpa [e]

/-- Reachability restricted to the geodesic, expressed by closure under
the initial neighbours and the directed edges. -/
private def Reach (U : Arcs V) (W : Finset V) (p : V) (r : V → ℕ)
    (j : ℕ) (rev : Bool) (x : V) : Prop :=
  ∀ P : V → Prop,
    (∀ y ∈ W, r y < j → U p y → P y) →
    (∀ y ∈ W, ∀ z ∈ W, r y < j → r z < j → U y z →
      step (idx r j rev) y z → P y → P z) → P x

private theorem seed {x : V} (hx : x ∈ W) (lx : r x < j) (e : U p x) :
    Reach U W p r j rev x :=
  fun _ base _ => base x hx lx e

private theorem move {x y : V} (h : Reach U W p r j rev x)
    (hx : x ∈ W) (hy : y ∈ W) (lx : r x < j) (ly : r y < j)
    (e : U x y) (s : step (idx r j rev) x y) :
    Reach U W p r j rev y :=
  fun P base f => f x hx y hy lx ly e s (h P base f)

private theorem found (d : Design U F W r j rev)
    {x : V} (h : Reach U W p r j rev x) : Found U F W p x := by
  apply h
  · exact fun _ hy _ py => direct hy py
  intro y hy z hz ly lz e s g
  exact follow g hy hz ((d.arc y hy z hz).mpr ⟨e, by rwa [rule, ite_eq_left ⟨ly, lz⟩]⟩)

private theorem climb (path : PathOrder U W r) (P : V → Prop)
    (next : ∀ x ∈ W, ∀ y ∈ W, r x + 1 = r y → r y < j → P x → P y)
    {x y : V} (hx : x ∈ W) (hy : y ∈ W) (xy : r x ≤ r y) (ly : r y < j)
    (s : P x) : P y := by
  induction h : r y - r x generalizing y with
  | zero => exact path.inj x hx y hy (by omega) ▸ s
  | succ n ih =>
    have := path.lt y hy
    obtain ⟨z, hz, ez⟩ := path.onto (r y - 1) (by omega)
    exact next z hz y hy (by omega) ly (ih hz (by omega) (by omega) (by omega))

private theorem descend (path : PathOrder U W r) (P : V → Prop)
    (next : ∀ x ∈ W, ∀ y ∈ W, r y + 1 = r x → r x < j → P x → P y)
    {x y : V} (hx : x ∈ W) (hy : y ∈ W) (xy : r y ≤ r x) (lx : r x < j)
    (s : P x) : P y := by
  induction h : r x - r y generalizing y with
  | zero => exact path.inj x hx y hy (by omega) ▸ s
  | succ n ih =>
    have := path.lt x hx
    obtain ⟨z, hz, ez⟩ := path.onto (r y + 1) (by omega)
    exact next z hz y hy ez.symm (by omega) (ih hz (by omega) (by omega))

private theorem backward {D E : Arcs V} (eq : ∀ x y, D x y → E y x) {x y : V} {n : ℕ}
    (w : Walk D n x y) : Walk E n y x := by
  induction n generalizing x with
  | zero => exact Eq.symm (show x = y from w)
  | succ n ih =>
    obtain ⟨z, e, w⟩ := w
    exact Two.append (ih w) (show Walk E 1 z x from ⟨x, eq _ _ e, rfl⟩)

private theorem reverse_bound {D E : Arcs V} (eq : ∀ x y, D x y ↔ E y x) (W : Finset V) :
    scoreOn D W ≤ scoreOn E W := by
  have trans (x y : V) : restricted D W x y ↔ restricted E W y x :=
    ⟨fun a => ⟨(eq x y).mp a.1, a.2.2, a.2.1⟩, fun a => ⟨(eq x y).mpr a.1, a.2.2, a.2.1⟩⟩
  obtain ⟨S, sub, gen, h⟩ := scoreOn_max D W
  rw [← h]
  apply scoreOn_bound E W S sub
  rintro x hx y hy z hz xy yz xz ⟨a, b, l, t, short⟩
  apply gen z hz y hy x hx yz.symm xy.symm xz.symm
  exact ⟨b, a, backward (fun u v => (trans v u).mpr) t,
    backward (fun u v => (trans v u).mpr) l, fun n lt w =>
      short n (by omega) (backward (fun u v => (trans u v).mp) w)⟩

private def Good (U : Arcs V) (W : Finset V) (p : V) (k : ℕ) : Prop :=
  ∃ F, Orients U F ∧ k ≤ scoreOn F W ∧ scoreOn F W ≤ k + 1 ∧ AvoidBound U F W p

/-- If the last vertex is a neighbour of p, reverse the entire orientation. -/
private theorem last_neighbour [Fintype V] [DecidableEq V]
    (sym : ∀ x y, U x y ↔ U y x) (loopless : ∀ x, ¬ U x x)
    (path : PathOrder U W r) (cl : Clique U (W.filter fun x => m ≤ r x))
    {k : ℕ} (size : m + k = W.card) (lo : 3 ≤ k)
    {v : V} (hv : v ∈ W) (last : r v + 1 = W.card) (adj : U p v) :
    Good U W p k := by
  obtain ⟨F, d⟩ := design sym loopless path (m+2) false
  let E : Arcs V := fun x y => F y x
  have o : Orients U E := by
    intro x y
    exact ⟨fun e => (sym y x).mp ((d.o y x).1 e), (d.o y x).2.1,
      fun e => ((d.o x y).2.2 e).symm⟩
  have := reverse_bound (D := F) (E := E) (fun _ _ => Iff.rfl) W
  have := reverse_bound (D := E) (E := F) (fun _ _ => Iff.rfl) W
  have := upper sym path (by omega) d
  have := lower path cl (by omega) (by omega) d
  refine ⟨E, o, by omega, by omega, all_found (by omega) ?_⟩
  intro x hx
  have := path.lt x hx
  refine descend (j := W.card) path (Found U E W p) ?_ hv hx (by omega)
    (path.lt v hv) (direct hv adj)
  intro y hy z hz e _ h
  apply follow h hy hz
  apply (d.arc z hz y hy).mpr
  refine ⟨path.next z hz y hy e, ?_⟩
  unfold rule
  split
  · exact .inl e.symm
  omega

/-- Change the position of a chosen vertex inside the terminal clique,
leaving the first clique vertex and its predecessors fixed. -/
private theorem put (path : PathOrder U W r)
    (cl : Clique U (W.filter fun x => m ≤ r x))
    {v : V} (hv : v ∈ W) (lv : m < r v) (i : ℕ) (mi : m < i) (hi : i < W.card) :
    ∃ s, PathOrder U W s ∧ Clique U (W.filter fun x => m ≤ s x) ∧ s v = i ∧
      ∀ x, s x = r x ∨ (m < s x ∧ m < r x) := by
  let e := Equiv.swap (r v) i
  let s := e ∘ r
  have rv := path.lt v hv
  have lt (t : ℕ) (h : t < W.card) : e t < W.card := by
    simp only [e, Equiv.swap_apply_def]
    split_ifs <;> omega
  have same (x : V) : s x = r x ∨ (m < s x ∧ m < r x) := by
    simp only [s, Function.comp_apply, e, Equiv.swap_apply_def]
    split_ifs <;> omega
  refine ⟨s, ⟨fun x hx => lt _ (path.lt x hx), ?_, ?_, ?_⟩, ?_, Equiv.swap_apply_left _ _, same⟩
  · intro t ht
    obtain ⟨x, hx, ex⟩ := path.onto _ (lt _ ht)
    refine ⟨x, hx, ?_⟩
    change e (r x) = t
    rw [ex]
    exact congrArg (fun f : ℕ ≃ ℕ => f t) (Equiv.swap_swap _ _)
  · intro x hx y hy eq
    exact path.inj x hx y hy (e.injective eq)
  · intro x hx y hy eq
    have := same x
    have := same y
    by_cases h : m ≤ s x
    · exact cl x (mem_filter.mpr ⟨hx, by omega⟩) y (mem_filter.mpr ⟨hy, by omega⟩)
        (fun h => by subst y; omega)
    exact path.next x hx y hy (by omega)
  intro x hx y hy ne
  obtain ⟨hx, lx⟩ := mem_filter.mp hx
  obtain ⟨hy, ly⟩ := mem_filter.mp hy
  have := same x
  have := same y
  exact cl x (mem_filter.mpr ⟨hx, by omega⟩) y (mem_filter.mpr ⟨hy, by omega⟩) ne

variable {a b k : ℕ}

/-- Forward reachability is a final interval of the geodesic. -/
private theorem forward (path : PathOrder U W r)
    {x : V} (hx : x ∈ W) (lx : r x < j) (px : U p x) :
    ∃ a, a ≤ r x ∧
      ∀ y ∈ W, r y < j → (Reach U W p r j false y ↔ a ≤ r y) := by
  classical
  let A := W.filter fun y => r y < j ∧ Reach U W p r j false y
  have h : x ∈ A := mem_filter.mpr ⟨hx, lx, seed hx lx px⟩
  obtain ⟨z, hz, first⟩ := exists_min_image A r ⟨x, h⟩
  obtain ⟨hz, _, has⟩ := mem_filter.mp hz
  refine ⟨r z, first x h, ?_⟩
  intro y hy ly
  refine ⟨fun g => first y (mem_filter.mpr ⟨hy, ly, g⟩), fun hzy => ?_⟩
  refine climb path (Reach U W p r j false) ?_ hz hy hzy ly has
  intro u hu v hv e lv g
  exact move g hu hv (by omega) lv (path.next u hu v hv e) (.inl e.symm)

/-- Reverse reachability is an initial interval of the geodesic. -/
private theorem reverse (sym : ∀ x y, U x y ↔ U y x) (path : PathOrder U W r)
    {x : V} (hx : x ∈ W) (lx : r x < j) (px : U p x) :
    ∃ b, r x < b ∧ b ≤ j ∧
      ∀ y ∈ W, r y < j → (Reach U W p r j true y ↔ r y < b) := by
  classical
  let A := W.filter fun y => r y < j ∧ Reach U W p r j true y
  have h : x ∈ A := mem_filter.mpr ⟨hx, lx, seed hx lx px⟩
  obtain ⟨z, hz, last⟩ := exists_max_image A r ⟨x, h⟩
  obtain ⟨hz, lz, has⟩ := mem_filter.mp hz
  refine ⟨r z + 1, Nat.lt_succ_of_le (last x h), lz, ?_⟩
  intro y hy ly
  refine ⟨fun g => Nat.lt_succ_of_le (last y (mem_filter.mpr ⟨hy, ly, g⟩)), fun hyz => ?_⟩
  refine descend path (Reach U W p r j true) ?_ hz hy (by omega) lz has
  intro u hu v hv e lu g
  refine move g hu hv lu (by omega) ((sym v u).mp (path.next v hv u hu e)) (.inl ?_)
  simp [idx]
  omega

/-- The second clique vertex has a neighbour at least as early as
any prefix neighbour of any clique vertex after the first. -/
private def Earliest (U : Arcs V) (W : Finset V) (r : V → ℕ) (m : ℕ) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, r x < m → m < r y → U x y →
    ∃ u ∈ W, ∃ v ∈ W, r u ≤ r x ∧ r v = m + 1 ∧ U u v

private theorem choose_second (path : PathOrder U W r)
    (cl : Clique U (W.filter fun x => m ≤ r x)) (le : m + 1 < W.card) :
    ∃ s, PathOrder U W s ∧ Clique U (W.filter fun x => m ≤ s x) ∧ Earliest U W s m ∧
      ∀ x, r x ≤ m → s x = r x := by
  classical
  let A := W.filter fun x => ∃ y ∈ W, m < r y ∧ U x y
  obtain ⟨z, hz, rz⟩ := path.onto m (by omega)
  obtain ⟨w, hw, rw'⟩ := path.onto (m+1) le
  have hz' : z ∈ A := mem_filter.mpr ⟨hz, w, hw, by omega,
    cl z (mem_filter.mpr ⟨hz, by omega⟩) w (mem_filter.mpr ⟨hw, by omega⟩)
      (by rintro rfl; omega)⟩
  obtain ⟨u, hu, first⟩ := exists_min_image A r ⟨z, hz'⟩
  have ru := first z hz'
  obtain ⟨hu, v, hv, lv, uv⟩ := mem_filter.mp hu
  obtain ⟨s, order, clique, sv, same⟩ := put path cl hv lv (m+1) (by omega) le
  refine ⟨s, order, clique, ?_, fun x h => (same x).resolve_right (fun t => not_lt.mpr h t.2)⟩
  intro x hx y hy lx ly xy
  have := same x
  have := same y
  have := same u
  have := first x (mem_filter.mpr ⟨hx, y, hy, by omega, xy⟩)
  exact ⟨u, hu, v, hv, by omega, sv, uv⟩

private theorem tail_found (path : PathOrder U W r)
    (cl : Clique U (W.filter fun x => m ≤ r x)) (mj : m < j) (le : j ≤ W.card)
    (d : Design U F W r j rev) (last : ∀ x ∈ W, r x + 1 = j → Found U F W p x) :
    ∀ y ∈ W, j ≤ r y → Found U F W p y := by
  obtain ⟨x, hx, rx⟩ := path.onto (j-1) (by omega)
  intro y hy ly
  apply follow (last x hx (by omega)) hx hy
  apply (d.arc x hx y hy).mpr
  refine ⟨cl x (mem_filter.mpr ⟨hx, by omega⟩) y (mem_filter.mpr ⟨hy, by omega⟩)
    (by rintro rfl; omega), ?_⟩
  simp [rule, not_lt.mpr ly]
  omega

/-- In the forward orientation, an avoiding set is on the geodesic
and also inside the initial a vertices. -/
private theorem forward_good [Fintype V] [DecidableEq V]
    (sym : ∀ x y, U x y ↔ U y x) (loopless : ∀ x, ¬ U x x)
    (path : PathOrder U W r) (cl : Clique U (W.filter fun x => m ≤ r x))
    (size : m + k = W.card) (lo : 3 ≤ k) (le : a ≤ m)
    (fwd : ∀ y ∈ W, r y < m+2 → (Reach U W p r (m+2) false y ↔ a ≤ r y))
    (enough : 5 ≤ k ∨ a + 3 ≤ k) : Good U W p k := by
  obtain ⟨F, d⟩ := design sym loopless path (m+2) false
  have := upper sym path (by omega) d
  have := lower path cl (by omega) (by omega) d
  have tail : ∀ y ∈ W, m+2 ≤ r y → Found U F W p y := by
    apply tail_found path cl (by omega) (by omega) d
    intro x hx e
    exact found d ((fwd x hx (by omega)).mpr (by omega))
  refine ⟨F, d.o, by omega, by omega, ?_⟩
  intro S sub gen avoid
  have small : S ⊆ W.filter fun x => r x < a := by
    intro x hx
    have hw := sub hx
    refine mem_filter.mpr ⟨hw, ?_⟩
    by_contra! h
    have g : Found U F W p x := by
      rcases lt_or_ge (r x) (m+2) with l | l
      · exact found d ((fwd x hw l).mpr h)
      exact tail x hw l
    obtain ⟨n, w⟩ := g
    exact avoid x hx n w
  have := (card_le_card small).trans_eq (card_initial path (by omega))
  have c : S.card ≤ 2 := by
    apply count sym path (by omega) d gen
    intro x hx
    have := (mem_filter.mp (small hx)).2
    exact mem_filter.mpr ⟨sub hx, by omega⟩
  omega

/-- If the reverse geodesic misses at most its last vertex, let exactly
the reachable prefix be the new geodesic. -/
private theorem reverse_good [Fintype V] [DecidableEq V]
    (sym : ∀ x y, U x y ↔ U y x) (loopless : ∀ x, ¬ U x x)
    (path : PathOrder U W r) (cl : Clique U (W.filter fun x => m ≤ r x))
    (size : m + k = W.card) (lo : 3 ≤ k) (mb : m < b) (le : b ≤ m+2)
    (rev : ∀ y ∈ W, r y < m+2 → (Reach U W p r (m+2) true y ↔ r y < b)) :
    Good U W p k := by
  obtain ⟨F, d⟩ := design sym loopless path b true
  have := upper sym path (by omega) d
  have := lower path cl (by omega) le d
  have init (x : V) (hx : x ∈ W) (lx : r x < b) : Found U F W p x := by
    let R := Reach U W p r (m+2) true
    have h : R x := (rev x hx (by omega)).mpr lx
    suffices R x ∧ Found U F W p x from this.2
    apply h (fun y => R y ∧ Found U F W p y)
    · intro y hy ly e
      exact ⟨seed hy ly e, direct hy e⟩
    rintro y hy z hz ly lz e s ⟨ry, g⟩
    have rz := move ry hy hz ly lz e s
    have by' := (rev y hy ly).mp ry
    have bz := (rev z hz lz).mp rz
    refine ⟨rz, follow g hy hz ((d.arc y hy z hz).mpr ⟨e, ?_⟩)⟩
    rw [rule, ite_eq_left ⟨by', bz⟩]
    simp [step, idx] at s ⊢
    omega
  refine ⟨F, d.o, by omega, by omega, all_found (by omega) ?_⟩
  intro x hx
  rcases lt_or_ge (r x) b with l | l
  · exact init x hx l
  exact tail_found path cl mb (by omega) d (fun y hy e => init y hy (by omega)) x hx l

private theorem bridge_good [Fintype V] [DecidableEq V]
    (sym : ∀ x y, U x y ↔ U y x) (loopless : ∀ x, ¬ U x x)
    (path : PathOrder U W r) (out : p ∉ W) (early : Earliest U W r m)
    (size : m + k = W.card) (lo : 3 ≤ k) (la : 1 ≤ a) (ab : a < b) (bm : b ≤ m)
    (hcase : k = 3 ∨ (k = 4 ∧ 2 ≤ a))
    (fwd : ∀ y ∈ W, r y < m+2 → (Reach U W p r (m+2) false y ↔ a ≤ r y))
    (back : ∀ y ∈ W, r y < m+2 → (Reach U W p r (m+2) true y ↔ r y < b)) :
    Good U W p k := by
  have cuts : ∀ i, i = a ∨ i = b → ∀ x ∈ W, ∀ y ∈ W,
      r x < i → i ≤ r y → U x y → r y = r x + 1 := by
    intro i hi x hx y hy lx ly xy
    by_contra ne
    by_cases h : m < r y
    · obtain ⟨u, hu, v, hv, lu, ev, uv⟩ := early x hx y hy (by omega) h xy
      have ru := (back u hu (by omega)).mpr (by omega)
      have s : step (idx r (m+2) true) u v := by simp [step, idx]; omega
      have rv := move ru hu hv (by omega) (by omega) uv s
      have := (back v hv (by omega)).mp rv
      omega
    rcases hi with rfl | rfl
    · have ry := (fwd y hy (by omega)).mpr ly
      have rx := move ry hy hx (by omega) (by omega) ((sym x y).mp xy)
        (.inr (show r x + 1 < r y by omega))
      exact not_le.mpr lx ((fwd x hx (by omega)).mp rx)
    have rx := (back x hx (by omega)).mpr lx
    have s : step (idx r (m+2) true) x y := by simp [step, idx]; omega
    have ry := move rx hx hy (by omega) (by omega) xy s
    exact not_lt.mpr ly ((back y hy (by omega)).mp ry)
  apply two_bridge_orientation sym loopless path out k a b lo (by omega) la ab hcase cuts
  intro x hx ax bx P base advance
  let R := Reach U W p r (m+2) false
  have rx : R x := (fwd x hx (by omega)).mpr ax
  suffices R x ∧ (r x < b → P x) from this.2 bx
  apply rx (fun y => R y ∧ (r y < b → P y))
  · intro y hy ly py
    have ry : R y := seed hy ly py
    exact ⟨ry, fun by' => base y hy ((fwd y hy ly).mp ry) by' py⟩
  rintro y hy z hz ly lz yz d ⟨ry, ih⟩
  have rz := move ry hy hz ly lz yz d
  refine ⟨rz, fun bz => ?_⟩
  have by' : r y < b := by
    by_contra! h
    have := cuts b (.inr rfl) z hz y hy bz h ((sym y z).mp yz)
    simp [step, idx] at d
    omega
  exact advance y hy z hz ((fwd y hy ly).mp ry) by' ((fwd z hz lz).mp rz) bz yz d (ih by')

end Tail

open Tail

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {U : Arcs V} {W : Finset V} {r : V → ℕ} {p : V}

/-- An orientation of the side with score k or k+1. Every general
position set avoiding the vertices reachable from the adjoined source
falls short of the score by at least three. -/
theorem side_orientation (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (path : PathOrder U W r) (out : p ∉ W) (adj : ∃ x ∈ W, U p x)
    (k : ℕ) (lo : 3 ≤ k) (hi : k < W.card)
    (cl : Clique U (W.filter fun x => W.card ≤ r x + k)) :
    ∃ F, Orients U F ∧ k ≤ scoreOn F W ∧ scoreOn F W ≤ k + 1 ∧ AvoidBound U F W p := by
  let m := W.card - k
  have size : m + k = W.card := by unfold m; omega
  have clique : Clique U (W.filter fun x => m ≤ r x) := by
    have eq : (W.filter fun x => m ≤ r x) = (W.filter fun x => W.card ≤ r x + k) := by
      ext x
      simp only [mem_filter, and_congr_right_iff]
      intro _
      omega
    rwa [eq]
  by_cases h : ∃ v ∈ W, m < r v ∧ U p v
  · obtain ⟨v, hv, lv, pv⟩ := h
    obtain ⟨s, order, c, eq, _⟩ := put path clique hv lv (W.card-1) (by omega) (by omega)
    exact last_neighbour sym loopless order c size lo hv (by omega) pv
  obtain ⟨x, hx, px⟩ := adj
  have lx : r x ≤ m := le_of_not_gt (fun t => h ⟨x, hx, t, px⟩)
  obtain ⟨s, order, c, early, same⟩ := choose_second path clique (by omega)
  have := same x lx
  obtain ⟨a, ax, fwd⟩ := forward (j := m+2) order hx (by omega) px
  by_cases enough : 5 ≤ k ∨ a + 3 ≤ k
  · exact forward_good sym loopless order c size lo (by omega) fwd enough
  obtain ⟨b, xb, le, back⟩ := Tail.reverse (j := m+2) sym order hx (by omega) px
  rcases lt_or_ge m b with mb | bm
  · exact reverse_good sym loopless order c size lo mb le back
  exact bridge_good sym loopless order out early size lo (by omega) (by omega) bm
    (by omega) fwd back

end GPInterval.Rank.Pair
