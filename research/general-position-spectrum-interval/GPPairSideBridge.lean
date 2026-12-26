import GPPairDefs

/-!
# Orienting the path outwards at a bridge

Use the first vertex after the first cut as the common start of two
geodesics. The two outer parts separated by the cuts are closed under
directed walks, so we can select up to two vertices in each of them.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} {U F D : Arcs V} {W : Finset V} {r : V → ℕ} {p : V}

/-- The rank increases by at most one on every arc, including arcs
outside this part of the path. -/
private structure Arm (D : Arcs V) (P : V → Prop) (r : V → ℕ) (n : ℕ) : Prop where
  lt : ∀ x, P x → r x < n
  onto : ∀ i < n, ∃ x, P x ∧ r x = i
  inj : ∀ x, P x → ∀ y, P y → r x = r y → x = y
  next : ∀ x, P x → ∀ y, P y → r x + 1 = r y → D x y
  step : ∀ x y, D x y → r y ≤ r x + 1

variable {P : V → Prop} {n : ℕ}

private theorem Arm.walk (a : Arm D P r n) {x y : V}
    (hx : P x) (hy : P y) (le : r x ≤ r y) : Walk D (r y - r x) x y := by
  induction h : r y - r x generalizing x with
  | zero => exact a.inj x hx y hy (by omega)
  | succ i ih =>
    have := a.lt y hy
    obtain ⟨z, hz, ez⟩ := a.onto (r x + 1) (by omega)
    exact ⟨z, a.next x hx z hz ez.symm, ih hz (by omega) (by omega)⟩

private theorem Arm.bound (a : Arm D P r n) {x y : V} {k : ℕ}
    (w : Walk D k x y) : r y ≤ r x + k := by
  induction k generalizing x with
  | zero => rw [show x = y from w, Nat.add_zero]
  | succ i ih =>
    obtain ⟨z, e, tail⟩ := w
    have := a.step x z e
    have := ih tail
    omega

private theorem Arm.count (a : Arm D P r n) {S : Finset V}
    (g : General D S) (sub : ∀ x ∈ S, P x) : S.card ≤ 2 := by
  refine rank_count D S r 1 g ?_ ?_
  · intro x hx y hy z hz xy yz
    refine ⟨_, _, a.walk (sub x hx) (sub y hy) xy.le, a.walk (sub y hy) (sub z hz) yz.le, ?_⟩
    intro m hm w
    have := a.bound w
    omega
  · intro j
    apply card_le_one_iff.mpr
    intro x y hx hy
    obtain ⟨hx, ex⟩ := mem_filter.mp hx
    obtain ⟨hy, ey⟩ := mem_filter.mp hy
    exact a.inj x (sub x hx) y (sub y hy) (ex.trans ey.symm)

/-- The first cut is directed towards smaller ranks. Within each
part the path leads away from the cut and the chords point back. -/
private def splitArc (a i j : ℕ) : Prop :=
  (j < a ∧ (a ≤ i ∨ i = j + 1 ∨ i + 1 < j)) ∨
  (a ≤ i ∧ a ≤ j ∧ (j = i + 1 ∨ j + 1 < i))

private theorem split_orientation [Fintype V] (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (path : PathOrder U W r) (a : ℕ) :
    ∃ F, Orients U F ∧ ∀ x ∈ W, ∀ y ∈ W, F x y ↔ U x y ∧ splitArc a (r x) (r y) := by
  classical
  obtain ⟨E, o⟩ := simple_orientation U sym loopless
  let H : Arcs V := fun x y =>
    if x ∈ W ∧ y ∈ W then U x y ∧ splitArc a (r x) (r y) else E x y
  refine ⟨H, ?_, fun x hx y hy => by simp [H, hx, hy]⟩
  intro x y
  by_cases h : x ∈ W ∧ y ∈ W
  · have h' := And.intro h.2 h.1
    simp only [H, ite_eq_left h, ite_eq_left h']
    refine ⟨And.left, fun e f => ?_, fun e => ?_⟩
    · have := e.2
      have := f.2
      unfold splitArc at *
      omega
    · have ne : r x ≠ r y := by
        intro eq
        exact loopless y (path.inj x h.1 y h.2 eq ▸ e)
      have d : splitArc a (r x) (r y) ∨ splitArc a (r y) (r x) := by
        unfold splitArc
        omega
      exact d.imp (And.intro e) (And.intro ((sym x y).mp e))
  have h' : ¬ (y ∈ W ∧ x ∈ W) := fun e => h ⟨e.2, e.1⟩
  simp only [H, ite_eq_right h, ite_eq_right h']
  exact o x y

private theorem ends_closed {x y : V} {k : ℕ}
    (step : ∀ u v, D u v → P u → P v) (hx : P x) (w : Walk D k x y) : P y := by
  induction k generalizing x with
  | zero => rwa [show y = x from (show x = y from w).symm]
  | succ i ih =>
    obtain ⟨z, e, tail⟩ := w
    exact ih (step x z e hx) tail

private theorem ends_general [DecidableEq V] (L R : Finset V) (a b : ℕ)
    (ab : a < b) (lc : L.card ≤ 2) (rc : R.card ≤ 2)
    (ls : ∀ x ∈ L, r x < a) (rs : ∀ x ∈ R, b ≤ r x)
    (left : ∀ x y, D x y → r x < a → r y < a)
    (right : ∀ x y, D x y → b ≤ r x → b ≤ r y) :
    General D (L ∪ R) := by
  have l (x : V) (hx : x ∈ L ∪ R) (h : r x < a) : x ∈ L :=
    (mem_union.mp hx).resolve_right fun hr => (ab.trans_le (rs x hr)).not_ge h.le
  have t (x : V) (hx : x ∈ L ∪ R) (h : b ≤ r x) : x ∈ R :=
    (mem_union.mp hx).resolve_left fun hl => ((ls x hl).trans ab).not_ge h
  rintro x hx y hy z hz xy yz xz ⟨m, n, w, v, _⟩
  rcases mem_union.mp hx with h | h
  · have h' := ends_closed (P := fun x => r x < a) left (ls x h) w
    have h'' := ends_closed (P := fun x => r x < a) left h' v
    exact (not_lt_of_ge lc) (two_lt_card_iff.mpr ⟨x, y, z, h, l y hy h', l z hz h'', xy, xz, yz⟩)
  · have h' := ends_closed (P := fun x => b ≤ r x) right (rs x h) w
    have h'' := ends_closed (P := fun x => b ≤ r x) right h' v
    exact (not_lt_of_ge rc) (two_lt_card_iff.mpr ⟨x, y, z, h, t y hy h', t z hz h'', xy, xz, yz⟩)

/-- Select the first one or two vertices and two beyond the second cut. -/
private theorem ends_lower [DecidableEq V] (path : PathOrder U W r) (k a b : ℕ)
    (lo : 3 ≤ k) (hi : b + k ≤ W.card) (la : 1 ≤ a) (ab : a < b)
    (hcase : k = 3 ∨ (k = 4 ∧ 2 ≤ a))
    (left : ∀ x y, restricted F W x y → r x < a → r y < a)
    (right : ∀ x y, restricted F W x y → b ≤ r x → b ≤ r y) :
    k ≤ scoreOn F W := by
  obtain ⟨x, hx, rx⟩ := path.onto 0 (by omega)
  obtain ⟨y, hy, ry⟩ := path.onto (k - 3) (by omega)
  obtain ⟨u, hu, ru⟩ := path.onto b (by omega)
  obtain ⟨v, hv, rv⟩ := path.onto (b + 1) (by omega)
  let L : Finset V := {x, y}
  let R : Finset V := {u, v}
  have ls (z) (hz : z ∈ L) : r z < a := by
    simp only [L, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> omega
  have rs (z) (hz : z ∈ R) : b ≤ r z := by
    simp only [R, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> omega
  have dis : Disjoint L R := disjoint_left.mpr fun z l t => ((ls z l).trans ab).not_ge (rs z t)
  have sub : L ∪ R ⊆ W := union_subset (by simp [L, insert_subset_iff, hx, hy])
    (by simp [R, insert_subset_iff, hu, hv])
  have hR : R.card = 2 := by
    have ne : u ≠ v := fun h => by have := congrArg r h; omega
    simp [R, ne]
  have hL : L.card + 2 = k := by
    rcases hcase with h | ⟨h, _⟩
    · have e := path.inj x hx y hy (by omega)
      simp [L, e, h]
    · have ne : x ≠ y := fun e => by have := congrArg r e; omega
      simp [L, ne, h]
  have sz : (L ∪ R).card = k := by rw [card_union_of_disjoint dis, hR, hL]
  exact sz.ge.trans (scoreOn_bound F W _ sub
    (ends_general L R a b ab card_le_two card_le_two ls rs left right))

private theorem split_arms (sym : ∀ u v, U u v ↔ U v u) (path : PathOrder U W r)
    (a : ℕ) (size : a < W.card)
    (cut : ∀ x ∈ W, ∀ y ∈ W, r x < a → a ≤ r y → U x y → r y = r x + 1)
    (arc : ∀ x ∈ W, ∀ y ∈ W, F x y ↔ U x y ∧ splitArc a (r x) (r y)) :
    Arm (restricted F W) (fun x => x ∈ W ∧ r x ≤ a) (fun x => a - r x) (a + 1) ∧
    Arm (restricted F W) (fun x => x ∈ W ∧ a ≤ r x) (fun x => r x - a) (W.card - a) := by
  constructor
  · constructor
    · intro x hx
      omega
    · intro i hi
      obtain ⟨x, hx, e⟩ := path.onto (a - i) (by omega)
      exact ⟨x, ⟨hx, by omega⟩, by omega⟩
    · rintro x ⟨hx, h⟩ y ⟨hy, h'⟩ eq
      exact path.inj x hx y hy (by omega)
    · rintro x ⟨hx, h⟩ y ⟨hy, h'⟩ eq
      have e := (sym y x).mp (path.next y hy x hx (by omega))
      exact ⟨(arc x hx y hy).mpr ⟨e, by unfold splitArc; omega⟩, hx, hy⟩
    · rintro x y ⟨e, hx, hy⟩
      obtain ⟨edge, d⟩ := (arc x hx y hy).mp e
      by_cases cross : r y < a ∧ a ≤ r x
      · have := cut y hy x hx cross.1 cross.2 ((sym x y).mp edge)
        omega
      unfold splitArc at d
      omega
  · constructor
    · rintro x ⟨hx, h⟩
      have := path.lt x hx
      omega
    · intro i hi
      obtain ⟨x, hx, e⟩ := path.onto (a + i) (by omega)
      exact ⟨x, ⟨hx, by omega⟩, by omega⟩
    · rintro x ⟨hx, h⟩ y ⟨hy, h'⟩ eq
      exact path.inj x hx y hy (by omega)
    · rintro x ⟨hx, h⟩ y ⟨hy, h'⟩ eq
      have e := path.next x hx y hy (by omega)
      exact ⟨(arc x hx y hy).mpr ⟨e, by unfold splitArc; omega⟩, hx, hy⟩
    · rintro x y ⟨e, hx, hy⟩
      have d := ((arc x hx y hy).mp e).2
      unfold splitArc at d
      omega

private theorem arms_upper (a : ℕ)
    (left : Arm (restricted F W) (fun x => x ∈ W ∧ r x ≤ a) (fun x => a - r x) (a + 1))
    (right : Arm (restricted F W) (fun x => x ∈ W ∧ a ≤ r x) (fun x => r x - a) (W.card - a)) :
    scoreOn F W ≤ 4 := by
  obtain ⟨S, sub, gen, eq⟩ := scoreOn_max F W
  have g (T : Finset V) (s : T ⊆ S) : General (restricted F W) T :=
    fun x hx y hy z hz => gen x (s hx) y (s hy) z (s hz)
  rw [← eq, ← card_filter_add_card_filter_not (s := S) (fun x => r x < a)]
  refine Nat.add_le_add (left.count (g _ (filter_subset _ _)) ?_)
    (right.count (g _ (filter_subset _ _)) ?_)
  · intro x hx
    obtain ⟨h, lt⟩ := mem_filter.mp hx
    exact ⟨sub h, lt.le⟩
  · intro x hx
    obtain ⟨h, lt⟩ := mem_filter.mp hx
    exact ⟨sub h, le_of_not_gt lt⟩

private theorem along_arm {x y : V} (a : Arm (restricted F W) P r n)
    (hx : P x) (hy : P y) (start : r x = 0)
    (h : ∃ m, Walk (sideWithSource U F W p) m p x) :
    ∃ m, Walk (sideWithSource U F W p) m p y := by
  have lift {u v : V} {k : ℕ} (w : Walk (restricted F W) k u v) :
      Walk (sideWithSource U F W p) k u v := by
    induction k generalizing u with
    | zero => exact w
    | succ i ih =>
      obtain ⟨z, e, tail⟩ := w
      exact ⟨z, .inl e, ih tail⟩
  obtain ⟨m, w⟩ := h
  exact ⟨_, Two.append w (lift (a.walk hx hy (by omega)))⟩

/-- Suppose two cuts are crossed only by their respective path edges.
If the source reaches the middle part in the forward orientation, we
can reverse the path before that part to reach the whole side. -/
theorem two_bridge_orientation [Fintype V] [DecidableEq V]
    (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (path : PathOrder U W r) (_out : p ∉ W) (k a b : ℕ) (lo : 3 ≤ k)
    (hi : b + k ≤ W.card) (la : 1 ≤ a) (ab : a < b) (hcase : k = 3 ∨ (k = 4 ∧ 2 ≤ a))
    (cuts : ∀ i, i = a ∨ i = b → ∀ x ∈ W, ∀ y ∈ W,
      r x < i → i ≤ r y → U x y → r y = r x + 1)
    (reach : ∀ x ∈ W, a ≤ r x → r x < b → ∀ P : V → Prop,
      (∀ y ∈ W, a ≤ r y → r y < b → U p y → P y) →
      (∀ y ∈ W, ∀ z ∈ W, a ≤ r y → r y < b → a ≤ r z → r z < b → U y z →
        (r z = r y + 1 ∨ r z + 1 < r y) → P y → P z) → P x) :
    ∃ F, Orients U F ∧ k ≤ scoreOn F W ∧ scoreOn F W ≤ k + 1 ∧ AvoidBound U F W p := by
  obtain ⟨F, o, arc⟩ := split_orientation sym loopless path a
  obtain ⟨left, right⟩ := split_arms sym path a (by omega) (cuts a (.inl rfl)) arc
  have lower : k ≤ scoreOn F W := by
    apply ends_lower path k a b lo hi la ab hcase
    · rintro x y ⟨e, hx, hy⟩ lt
      have d := ((arc x hx y hy).mp e).2
      unfold splitArc at d
      omega
    · rintro x y ⟨e, hx, hy⟩ le
      obtain ⟨edge, d⟩ := (arc x hx y hy).mp e
      by_contra! lt
      have := cuts b (.inr rfl) y hy x hx lt le ((sym x y).mp edge)
      unfold splitArc at d
      omega
  refine ⟨F, o, lower, (arms_upper a left right).trans (by omega), ?_⟩
  let reached (y : V) := ∃ m, Walk (sideWithSource U F W p) m p y
  obtain ⟨x, hx, rx⟩ := path.onto a (by omega)
  have root : reached x := by
    apply reach x hx rx.ge (by omega) reached
    · intro y hy _ _ e
      exact ⟨1, y, .inr ⟨rfl, hy, e⟩, rfl⟩
    · rintro y hy z hz ay _ az _ e d ⟨m, w⟩
      have f := (arc y hy z hz).mpr ⟨e, .inr ⟨ay, az, d⟩⟩
      have t : Walk (sideWithSource U F W p) 1 y z := ⟨z, .inl ⟨f, hy, hz⟩, rfl⟩
      exact ⟨_, Two.append w t⟩
  have all (y : V) (hy : y ∈ W) : reached y := by
    rcases le_total (r y) a with le | le
    · exact along_arm left ⟨hx, rx.le⟩ ⟨hy, le⟩ (by omega) root
    · exact along_arm right ⟨hx, rx.ge⟩ ⟨hy, le⟩ (by omega) root
  intro S sub _ avoid
  have empty : S = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨m, w⟩ := all y (sub hy)
    exact avoid y hy m w
  rw [empty, card_empty]
  omega

end GPInterval.Rank.Pair
