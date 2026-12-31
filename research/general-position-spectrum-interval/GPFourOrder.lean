import GPSplit

/-!
# A path with two internal contacts

The endpoints L and R are noncontacts for the extra sink b.
The first step goes to p, and the first and last contacts are q and w.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*}

/-- The path data for the compatible triple construction. -/
structure FourOrder (U : Arcs V) (A : Finset V) (b : V) (r : V → ℕ)
    (L p q w R : V) : Prop where
  ord : PathOrder U A r
  sym : ∀ x y, U x y ↔ U y x
  loopless : ∀ x, ¬ U x x
  out : b ∉ A
  hL : L ∈ A
  hp : p ∈ A
  hq : q ∈ A
  hw : w ∈ A
  hR : R ∈ A
  rL : r L = 0
  rp : r p = 1
  rR : r R + 1 = A.card
  qb : U q b
  wb : U w b
  first : ∀ x ∈ A, U x b → r q ≤ r x
  last : ∀ x ∈ A, U x b → r x ≤ r w
  mid : 0 < r q ∧ r q < r w ∧ r w < r R
  missL : ¬ U L b
  missR : ¬ U R b

/-- The orientation of A has a sink at the endpoint v. All other
path ranks advance by one along the path and decrease along chords. -/
structure FourSide (U D : Arcs V) (A : Finset V) (b v : V) (r : V → ℕ) : Prop where
  o : Orients U D
  hv : v ∈ A
  out : b ∉ A
  miss : ¬ U v b
  sink : ∀ x, ¬ sideWithSink U D A b v x
  inner : ∀ x ∈ A, ∀ y ∈ A, x ≠ v → y ≠ v →
    (D x y ↔ U x y ∧ (r x + 1 = r y ∨ r y + 1 < r x))
  forward : ∀ x ∈ A, ∀ y ∈ A, x ≠ v → y ≠ v → r x ≤ r y →
    Two.Geo (sideWithSink U D A b) x y (r y - r x)
  small : scoreOn D A ≤ 3

end GPInterval.Rank.Pair.Top

/-! # The endpoints and the extreme contact ranks -/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]
    {U : Arcs V} {A B : Finset V} {a b : V}

/-- With at least two contacts the first and last ones have distinct
ranks. If no order starts at a contact then both are internal. -/
theorem four_order (cut : SplitCut U A B a b) (path : HasPath U A)
    (hard : ∀ r, PathOrder U A r → ∀ x ∈ A, r x = 0 → ¬ U x b)
    (left : ¬ ∀ x ∈ A, U x b → x = a) :
    ∃ r L p q w R, FourOrder U A b r L p q w R := by
  classical
  obtain ⟨r,ord⟩ := path
  have pos : 0 < r a := Nat.pos_of_ne_zero fun eq => hard r ord a cut.ha eq cut.ab
  have lt := ord.lt a cut.ha
  obtain ⟨L,hL,rL⟩ := ord.onto 0 (by omega)
  obtain ⟨p,hp,rp⟩ := ord.onto 1 (by omega)
  obtain ⟨R,hR,last⟩ := ord.onto (A.card-1) (by omega)
  have rR : r R + 1 = A.card := by omega
  have missR : ¬ U R b :=
    hard _ (turn_segment cut.sym ord) R hR (by omega)
  let C := A.filter fun x => U x b
  have ne : C.Nonempty := ⟨a,mem_filter.mpr ⟨cut.ha,cut.ab⟩⟩
  obtain ⟨q,hq,first⟩ := exists_min_image C r ne
  obtain ⟨w,hw,top⟩ := exists_max_image C r ne
  obtain ⟨qa,qb⟩ := mem_filter.mp hq
  obtain ⟨wa,wb⟩ := mem_filter.mp hw
  have positive : 0 < r q := Nat.pos_of_ne_zero fun eq => hard r ord q qa eq qb
  have diff : r q < r w := by
    by_contra! back
    apply left
    intro x hx xb
    have xc : x ∈ C := mem_filter.mpr ⟨hx,xb⟩
    have ac : a ∈ C := mem_filter.mpr ⟨cut.ha,cut.ab⟩
    have := first x xc
    have := top x xc
    have := first a ac
    have := top a ac
    exact ord.inj x hx a cut.ha (by omega)
  have less : r w < r R := by
    have := ord.lt w wa
    have neq : r w ≠ r R := fun eq => missR (ord.inj w wa R hR eq ▸ wb)
    omega
  exact ⟨r,L,p,q,w,R,ord,cut.sym,cut.loopless,disjoint_right.mp cut.dis cut.hb,
    hL,hp,qa,wa,hR,rL,rp,rR,qb,wb,
    fun x hx xb => first x (mem_filter.mpr ⟨hx,xb⟩),
    fun x hx xb => top x (mem_filter.mpr ⟨hx,xb⟩),
    ⟨positive,diff,less⟩,hard r ord L hL rL,missR⟩

end GPInterval.Rank.Pair.Top

/-! # A path with one endpoint made a sink

Deleting the endpoint leaves a path whose ranks differ from the
original ranks by a constant. Orient its edges forwards and its chords
backwards. Neither the deleted endpoint nor the added sink can occur
internally on a directed walk. The remaining path is therefore geodesic.
-/

namespace GPInterval.Rank.Pair.Top
open Finset Two

variable {V : Type*} [DecidableEq V] {U D : Arcs V} {A : Finset V} {r s : V → ℕ}
    {b v : V}

private theorem drop_endpoint (hv : v ∈ A) (ord : PathOrder U A r)
    (endp : r v = 0 ∨ r v + 1 = A.card) :
    ∃ s k, PathOrder U (A.erase v) s ∧ ∀ x ∈ A.erase v, r x = s x + k := by
  let k := if r v = 0 then 1 else 0
  let s (x : V) := r x - k
  have alt : (r v = 0 ∧ k = 1) ∨ (r v + 1 = A.card ∧ k = 0) := by
    unfold k
    split <;> omega
  have count := card_erase_add_one hv
  have shift (x) (hx : x ∈ A.erase v) : r x = s x + k := by
    obtain ⟨ne, ha⟩ := mem_erase.mp hx
    have diff : r x ≠ r v := fun eq => ne (ord.inj _ ha _ hv eq)
    unfold s
    omega
  refine ⟨s, k, ⟨?_, ?_, ?_, ?_⟩, shift⟩
  · intro x hx
    have := shift _ hx
    obtain ⟨ne, ha⟩ := mem_erase.mp hx
    have diff : r x ≠ r v := fun eq => ne (ord.inj _ ha _ hv eq)
    have := ord.lt _ ha
    omega
  · intro i hi
    obtain ⟨x, hx, eq⟩ := ord.onto (i + k) (by omega)
    have ne : x ≠ v := by rintro rfl; omega
    exact ⟨x, mem_erase.mpr ⟨ne, hx⟩, by unfold s; omega⟩
  · intro x hx y hy eq
    exact ord.inj _ (mem_of_mem_erase hx) _ (mem_of_mem_erase hy)
      (by rw [shift _ hx, shift _ hy, eq])
  intro x hx y hy eq
  exact ord.next _ (mem_of_mem_erase hx) _ (mem_of_mem_erase hy)
    (by rw [shift _ hx, shift _ hy]; omega)

private theorem side_small (out : b ∉ A) (ord : PathOrder U (A.erase v) s)
    (rank : Ranked (sideWithSink U D A b) (A.erase v) s (A.erase v).card) :
    scoreOn D A ≤ 3 := by
  obtain ⟨S, sub, g, size⟩ := scoreOn_max D A
  have full := (module_sink_general (U := U) out sub).mpr g
  have small : General (sideWithSink U D A b) (S.erase v) := by
    intro x hx y hy z hz
    exact full _ (mem_of_mem_erase hx) _ (mem_of_mem_erase hy) _ (mem_of_mem_erase hz)
  have sub' : S.erase v ⊆ A.erase v := erase_subset_erase v sub
  have two : (S.erase v).card ≤ 2 := by
    refine rank_count _ _ s 1 small ?_ ?_
    · intro x hx y hy z hz
      exact ranked_between _ _ _ _ rank (sub' hx) (sub' hy) (sub' hz)
    intro j
    apply card_le_one_iff.mpr
    intro x y hx hy
    obtain ⟨hx, ex⟩ := mem_filter.mp hx
    obtain ⟨hy, ey⟩ := mem_filter.mp hy
    exact ord.inj _ (sub' hx) _ (sub' hy) (ex.trans ey.symm)
  by_cases hv : v ∈ S
  · have := card_erase_add_one hv
    omega
  rw [erase_eq_of_notMem hv] at two
  omega

/-- Either endpoint may be made a sink while keeping all forward
distances between the remaining vertices and a score at most three. -/
theorem four_side [Fintype V] (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (out : b ∉ A) (hv : v ∈ A) (miss : ¬ U v b) (ord : PathOrder U A r)
    (endp : r v = 0 ∨ r v + 1 = A.card) : ∃ D, FourSide U D A b v r := by
  obtain ⟨s, k, path, shift⟩ := drop_endpoint hv ord endp
  obtain ⟨E, eo⟩ := simple_orientation U sym loopless
  obtain ⟨F, fo, _, rank⟩ := prepare_order U E ∅ (A.erase v) ∅
    ⟨sym, by simp⟩ eo (by simp) (by simp [TransitiveOn]) s path
  obtain ⟨G, go, same, src, _⟩ := Track.make_source U (Bip.rev F) sym
    (Bip.orients_rev sym fo) v {v} (by simp [General]) (mem_singleton_self v)
  let D := Bip.rev G
  have sink (x) : ¬ sideWithSink U D A b v x :=
    fun e => e.elim (fun a => src x a.1) (fun a => miss a.2.2)
  have fixed {x y} (nx : x ≠ v) (ny : y ≠ v) : F x y ↔ D x y := same y x ny nx
  have core : Ranked (sideWithSink U D A b) (A.erase v) s (A.erase v).card := by
    refine ⟨path.lt, path.onto, ?_, ?_⟩
    · intro x hx y hy next
      have edge := (fixed (mem_erase.mp hx).1 (mem_erase.mp hy).1).mp (rank.next x hx y hy next)
      exact .inl ⟨edge, mem_of_mem_erase hx, mem_of_mem_erase hy⟩
    intro x y hy edge
    have nx : x ≠ v := by rintro rfl; exact sink y edge
    rcases edge with e | ⟨_, eq, _⟩
    · exact rank.step x y hy ((fixed nx (mem_erase.mp hy).1).mpr e.1)
    exact (out (eq ▸ mem_of_mem_erase hy)).elim
  refine ⟨D, Bip.orients_rev sym go, hv, out, miss, sink, ?_, ?_, side_small out path core⟩
  · intro x hx y hy nx ny
    have px := mem_erase.mpr ⟨nx, hx⟩
    have py := mem_erase.mpr ⟨ny, hy⟩
    rw [← fixed nx ny, ← step_eq_out path fo rank px py, shift x px, shift y py]
    simp only [Step, px, py, true_and]
    apply and_congr_right
    intro edge
    have diff : s x ≠ s y := fun eq => loopless y (path.inj _ px _ py eq ▸ edge)
    omega
  intro x hx y hy nx ny le
  have px := mem_erase.mpr ⟨nx, hx⟩
  have py := mem_erase.mpr ⟨ny, hy⟩
  rcases le.eq_or_lt with eq | lt
  · have same := ord.inj x hx y hy eq
    subst y
    rw [Nat.sub_self]
    exact geo_zero _ _
  have := shift x px
  have := shift y py
  rw [show r y - r x = s y - s x by omega]
  refine ⟨walk_up core px py (by omega), ?_⟩
  intro n short walk
  have := (walk_bound core py walk).2
  omega

end GPInterval.Rank.Pair.Top
