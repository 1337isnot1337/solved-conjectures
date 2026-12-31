import GPFourTriple

/-!
# The obstruction at a single internal contact

A suitable orientation has score at most three. Either a compatible
triple or two vertices unable to reach the contact will suffice.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [DecidableEq V]

def SingleGood (U : Arcs V) (A : Finset V) (b : V) : Prop :=
  ∃ D, Orients U D ∧ scoreOn D A ≤ 3 ∧ (3 ≤ sinkScore U D A b ∨ 2 ≤ awayScore U D A b)

structure SingleGap (U : Arcs V) (A : Finset V) (z b : V) : Prop where
  sym : ∀ x y, U x y ↔ U y x
  loopless : ∀ x, ¬ U x x
  out : b ∉ A
  hz : z ∈ A
  zb : U z b
  only : ∀ x ∈ A, U x b → x = z
  size : 4 ≤ A.card
  hard : ∀ r, PathOrder U A r → r z ≠ 0
  gap : ¬ SingleGood U A b
  chord : ∀ {r}, PathOrder U A r → ∀ {L}, L ∈ A → r L = 0 →
    ∃ x ∈ A, U x L ∧ 1 < r x ∧ r x + 1 < A.card

variable {U D : Arcs V} {A : Finset V} {z b v : V} {r : V → ℕ}

/-- A failed test must have compatible score below three. -/
theorem SingleGap.low (h : SingleGap U A z b) (d : FourSide U D A b v r) :
    sinkScore U D A b < 3 :=
  lt_of_not_ge fun hi => h.gap ⟨D,d.o,d.small,.inl hi⟩

theorem SingleGap.miss (h : SingleGap U A z b) (ord : PathOrder U A r)
    (hv : v ∈ A) (endp : r v = 0 ∨ r v + 1 = A.card) : ¬ U v b := by
  intro vb
  have eq := h.only v hv vb
  rw [eq] at endp
  rcases endp with e | e
  · exact h.hard _ ord e
  exact h.hard _ (turn_segment h.sym ord) (by omega)

theorem SingleGap.side [Fintype V] (h : SingleGap U A z b) (ord : PathOrder U A r)
    (hv : v ∈ A) (endp : r v = 0 ∨ r v + 1 = A.card) :
    ∃ D, FourSide U D A b v r :=
  four_side h.sym h.loopless h.out hv (h.miss ord hv endp) ord endp

end GPInterval.Rank.Pair.Top

/-!
# Vertices unable to reach the contact

A set closed under outgoing arcs and missing the contact supplies any
pair inside it. Reversing the order after deleting an endpoint gives
two applications, both requiring a chord from the remaining endpoint.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [DecidableEq V] {U D : Arcs V} {A B : Finset V}
    {z b x y : V} {r : V → ℕ}

/-- A closed region containing two distinct vertices certifies the
second alternative in the single contact lemma. -/
theorem single_closed (o : Orients U D) (small : scoreOn D A ≤ 3)
    (out : b ∉ A) (T : V → Prop) (away : ∀ v ∈ A, T v → ¬ U v b)
    (step : ∀ v ∈ A, ∀ w ∈ A, T v → D v w → T w)
    (hx : x ∈ A) (hy : y ∈ A) (tx : T x) (ty : T y) (xy : x ≠ y) :
    SingleGood U A b := by
  have no (v) (hv : v ∈ A) (tv : T v) (n) : ¬ Walk (sideWithSink U D A b) n v b := by
    induction n generalizing v with
    | zero => exact ne_of_mem_of_not_mem hv out
    | succ n ih =>
      rintro ⟨w,e | e,p⟩
      · exact ih w e.2.2 (step _ hv _ e.2.2 tv e.1) p
      exact away _ hv tv e.2.2
  have g : General (restricted D A) {x,y} := by
    intro u hu v hv w hw uv vw uw _
    simp only [mem_insert,mem_singleton] at hu hv hw
    grind
  refine ⟨D,o,small,.inr ?_⟩
  rw [← card_pair xy]
  refine awayScore_bound _ _ _ _ _ (insert_subset hx (singleton_subset_iff.mpr hy)) g ?_
  intro v hv
  rcases mem_insert.mp hv with rfl | e
  · exact no _ hx tx
  rw [mem_singleton.mp e]
  exact no _ hy ty

variable [Fintype V]

theorem single_gap (cut : SplitCut U A B z b) (only : ∀ v ∈ A, U v b → v = z)
    (size : 4 ≤ A.card) (hard : ∀ r, PathOrder U A r → ∀ v ∈ A, r v = 0 → ¬ U v b)
    (gap : ¬ SingleGood U A b) : SingleGap U A z b := by
  have out := disjoint_right.mp cut.dis cut.hb
  refine ⟨cut.sym,cut.loopless,out,cut.ha,cut.ab,only,size,
    fun r ord eq => hard r ord _ cut.ha eq cut.ab,gap,?_⟩
  intro r ord L hL rL
  obtain ⟨R,hR,rR⟩ := ord.onto (A.card-1) (by omega)
  have lr : L ≠ R := ne_of_apply_ne r (by omega)
  have back := turn_segment cut.sym ord
  have miss := hard _ back R hR (by omega)
  obtain ⟨D,d⟩ := four_side cut.sym cut.loopless out hR miss back (.inl (by omega))
  by_contra bad
  apply gap
  refine single_closed d.o d.small out (fun v => v = L ∨ v = R) ?_ ?_ hL hR (.inl rfl)
    (.inr rfl) lr
  · rintro v _ (rfl | rfl)
    · exact hard _ ord _ hL rL
    exact miss
  rintro v hv w hw (rfl | rfl) e
  · by_cases wr : w = R
    · exact .inr wr
    have := ord.lt w hw
    obtain ⟨edge,step⟩ := (d.inner _ hv w hw lr wr).mp e
    have ne : r w ≠ r R := fun same => wr (ord.inj w hw R hR same)
    exact (bad ⟨w,hw,(cut.sym _ _).mp edge,by omega,by omega⟩).elim
  exact (d.sink w (.inl ⟨e,hv,hw⟩)).elim

/-- When z is penultimate, it must also meet a vertex strictly
before its predecessor. Otherwise all vertices except z are closed. -/
theorem SingleGap.penChord (h : SingleGap U A z b) (ord : PathOrder U A r)
    (pen : r z + 2 = A.card) : ∃ x ∈ A, U x z ∧ r x + 1 < r z := by
  have size := h.size
  obtain ⟨R,hR,rR⟩ := ord.onto (A.card-1) (by omega)
  obtain ⟨L,hL,rL⟩ := ord.onto 0 (by omega)
  have back := turn_segment h.sym ord
  obtain ⟨D,d⟩ := h.side back hR (.inl (by omega))
  by_contra bad
  apply h.gap
  refine single_closed d.o d.small h.out (fun v => v ≠ z)
    (fun v hv ne edge => ne (h.only v hv edge)) ?_ hL hR (ne_of_apply_ne r (by omega))
    (ne_of_apply_ne r (by omega)) (ne_of_apply_ne r (by omega))
  intro v hv w hw ne e wz
  subst w
  have vr : v ≠ R := fun eq => d.sink z (.inl ⟨eq ▸ e,hR,hw⟩)
  have zr : z ≠ R := ne_of_apply_ne r (by omega)
  obtain ⟨edge,step⟩ := (d.inner _ hv _ hw vr zr).mp e
  have lt := ord.lt _ hv
  have diff : r v ≠ r R := fun eq => vr (ord.inj _ hv _ hR eq)
  exact bad ⟨v,hv,edge,by omega⟩

end GPInterval.Rank.Pair.Top

/-! # Turning a path on an arbitrary vertex set at a chord -/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} {U : Arcs V} {A : Finset V} {r : V → ℕ}

/-- The prefix turn from `turn_prefix`, now on a single side of a split.
Reverse all vertices strictly before p and join the old start L to p. -/
theorem prefix_rotate (sym : ∀ x y, U x y ↔ U y x) (ord : PathOrder U A r)
    {L p : V} (hL : L ∈ A) (hp : p ∈ A) (first : r L = 0) (edge : U L p) :
    PathOrder U A (fun v => if r v < r p then r p - 1 - r v else r v) := by
  have := ord.lt p hp
  constructor
  · intro u hu
    have := ord.lt u hu
    split <;> omega
  · intro j hj
    by_cases left : j < r p
    · obtain ⟨u, hu, eq⟩ := ord.onto (r p - 1 - j) (by omega)
      exact ⟨u, hu, by split <;> omega⟩
    obtain ⟨u, hu, eq⟩ := ord.onto j hj
    exact ⟨u, hu, by split <;> omega⟩
  · intro u hu v hv eq
    apply ord.inj u hu v hv
    split_ifs at eq <;> omega
  intro u hu v hv step
  by_cases forward : r u + 1 = r v
  · exact ord.next u hu v hv forward
  by_cases backward : r v + 1 = r u
  · exact (sym u v).mpr (ord.next v hv u hu backward)
  have uL := ord.inj u hu L hL (by split_ifs at step <;> omega)
  have vp := ord.inj v hv p hp (by split_ifs at step <;> omega)
  rwa [uL, vp]

/-- Read the path backwards to turn the suffix strictly after p. -/
theorem suffix_rotate (sym : ∀ x y, U x y ↔ U y x) (ord : PathOrder U A r)
    {p R : V} (hp : p ∈ A) (hR : R ∈ A) (last : r R + 1 = A.card) (edge : U p R) :
    PathOrder U A (fun v => if r v ≤ r p then r v else A.card + r p - r v) := by
  let s v := A.card - 1 - r v
  let t v := A.card - 1 - (if s v < s p then s p - 1 - s v else s v)
  have rot : PathOrder U A t := turn_segment sym
    (prefix_rotate sym (turn_segment sym ord) hR hp (by omega) ((sym _ _).mp edge))
  have eq (v) (hv : v ∈ A) : t v = if r v ≤ r p then r v else A.card + r p - r v := by
    have := ord.lt v hv
    have := ord.lt p hp
    unfold t s
    split_ifs <;> omega
  constructor
  · intro u hu
    exact eq u hu ▸ rot.lt u hu
  · intro j hj
    obtain ⟨u, hu, e⟩ := rot.onto j hj
    exact ⟨u, hu, (eq u hu).symm.trans e⟩
  · intro u hu v hv e
    exact rot.inj u hu v hv (by rw [eq _ hu, eq _ hv]; exact e)
  intro u hu v hv step
  exact rot.next u hu v hv (by rw [eq _ hu, eq _ hv]; exact step)

end GPInterval.Rank.Pair.Top
