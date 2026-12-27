import GPTwinCrossTerminal
import GPTwinFar
import GPTwinUpper

/-!
# Moving a clique with two outside neighbours to the middle of a path

If a score up to the capacity outside X were missing, neither attachment
could be an endpoint of a Hamilton path. A prefix reversal then puts all
of X strictly between the attachments.
-/

namespace GPInterval.Rank.Pair.Gap
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V} {X : Finset V}
  {p q : V} {r : V → ℕ} {t : ℕ}

private theorem ear_cut (sym : ∀ u v, U u v ↔ U v u) (ear : Ear U X p q)
    (ne : X.Nonempty) (out : 3 ≤ (univ \ X).card) :
    DisconnectedOn U ((univ.erase p).erase q) := by
  obtain ⟨x, hx⟩ := ne
  obtain ⟨z, hz, zp, zq⟩ : ∃ z, z ∉ X ∧ z ≠ p ∧ z ≠ q := by
    by_contra! h
    have sub : univ \ X ⊆ ({p,q} : Finset V) := by
      intro z hz
      by_cases zp : z = p
      · simp [zp]
      exact mem_insert_of_mem (mem_singleton.mpr (h z (mem_sdiff.mp hz).2 zp))
    have := (card_le_card sub).trans_eq (card_pair ear.pq)
    omega
  have xp : x ≠ p := fun eq => ear.px (eq ▸ hx)
  have xq : x ≠ q := fun eq => ear.qx (eq ▸ hx)
  refine ⟨↑X, x, by simp [xp, xq], z, by simp [zp, zq], hx, hz, ?_⟩
  have stay (a b : V) (ha : a ∈ X) (hb : b ∈ (univ.erase p).erase q) (e : U a b) :
      b ∈ X := by
    simp only [mem_erase] at hb
    exact ((ear.adj _ ha _).mp e).elim And.left (fun h => (h.elim hb.2.1 hb.1).elim)
  exact fun a ha b hb e => ⟨fun h => stay _ _ h hb e, fun h => stay _ _ h ha ((sym a b).mp e)⟩

private theorem not_first (m : MissingDegree U t) (ear : Ear U X p q) (ne : X.Nonempty)
    (high : t ≤ cap U (univ \ X)) (ord : PathOrder U univ r) : r p ≠ 0 := by
  have := high.trans (capacity_le_card U _)
  have := m.low
  intro zero
  exact m.miss ((endpoint_cut_spectrum U m.sym m.loopless ord q p zero
    (ear_cut m.sym ear ne (by omega)) t).mpr ⟨by omega, m.high.le⟩)

omit [DecidableEq V] in
/-- Membership propagates back along an interval, provided no attachment
is the predecessor of a clique vertex in that interval. -/
private theorem propagate (sym : ∀ u v, U u v ↔ U v u) (ear : Ear U X p q)
    (ord : PathOrder U univ r) (a b : V) (hb : b ∈ X) (ab : r a ≤ r b)
    (stop : ∀ v w, r a ≤ r v → r v + 1 = r w → r w ≤ r b → w ∈ X → v = p ∨ v = q → False) :
    a ∈ X := by
  induction k : r b - r a generalizing b with
  | zero =>
    rwa [ord.inj a (mem_univ _) b (mem_univ _) (by omega)]
  | succ k ih =>
    have := ord.lt b (mem_univ _)
    obtain ⟨v, hv, rv⟩ := ord.onto (r b - 1) (by omega)
    have eq : r v + 1 = r b := by omega
    have vb := (sym v b).mp (ord.next v hv b (mem_univ _) eq)
    have vx := ((ear.adj b hb v).mp vb).resolve_right (stop v b (by omega) eq le_rfl hb)
    exact ih v vx.1 (by omega) (fun u w lo step hi => stop u w lo step (by omega)) (by omega)

/-- If a Hamilton path starts in X, every clique vertex lies before
both attachments. Otherwise turn the prefix before a later clique
vertex to put an attachment first. -/
private theorem turn_ear (m : MissingDegree U t) (ear : Ear U X p q)
    (high : t ≤ cap U (univ \ X)) (ord : PathOrder U univ r)
    (pq : r p < r q) {x : V} (hx : x ∈ X) (first : r x = 0) :
    ∃ s, PathOrder U univ s ∧ ∀ z ∈ X, 0 < s z ∧ s z + 1 < Fintype.card V := by
  have below (z : V) (hz : z ∈ X) : r z < r p := by
    by_contra! h
    apply ear.px
    apply propagate m.sym ear ord p z hz h
    intro v w _ step _ hw att
    have xw : x ≠ w := fun eq => by have := congrArg r eq; omega
    have alt := turn_prefix m.sym ord first (ear.cl x hx w hw xw)
    have zero : (if r v < r w then r w - 1 - r v else r v) = 0 := by split <;> omega
    rcases att with rfl | rfl
    · exact not_first m ear ⟨x,hx⟩ high alt zero
    · exact not_first m ear.rev ⟨x,hx⟩ high alt zero
  refine ⟨_, turn_prefix m.sym ord first ((ear.adj x hx _).mpr (.inr (.inr rfl))), ?_⟩
  intro z hz
  have := below z hz
  have : r q < Fintype.card V := by simpa using ord.lt q (mem_univ _)
  split_ifs <;> omega

private theorem turn_from (m : MissingDegree U t) (ear : Ear U X p q)
    (high : t ≤ cap U (univ \ X)) (ord : PathOrder U univ r)
    {x : V} (hx : x ∈ X) (first : r x = 0) :
    ∃ s, PathOrder U univ s ∧ ∀ z ∈ X, 0 < s z ∧ s z + 1 < Fintype.card V := by
  rcases lt_or_gt_of_ne (show r p ≠ r q from fun h =>
    ear.pq (ord.inj p (mem_univ _) q (mem_univ _) h)) with h | h
  · exact turn_ear m ear high ord h hx first
  exact turn_ear m ear.rev high ord h hx first

omit [DecidableEq V] in
private theorem inside_ear (sym : ∀ u v, U u v ↔ U v u) (ear : Ear U X p q)
    (ord : PathOrder U univ r) (pq : r p < r q) (start : ∀ z ∈ X, 0 < r z)
    (z : V) (hz : z ∈ X) : r p < r z := by
  have zp : r z ≠ r p := fun eq => ear.px ((ord.inj z (mem_univ _) p (mem_univ _) eq) ▸ hz)
  by_contra! h
  obtain ⟨a, _, zero⟩ := ord.onto 0 (by have := ord.lt z (mem_univ _); omega)
  have ax := propagate sym ear ord a z hz (by omega) (by
    intro v w _ step hi _ att
    rcases att with rfl | rfl <;> omega)
  exact (start a ax).ne' zero

private theorem position (m : MissingDegree U t) (ear : Ear U X p q)
    (ne : X.Nonempty) (high : t ≤ cap U (univ \ X)) (ord : PathOrder U univ r)
    (pq : r p < r q) (inner : ∀ z ∈ X, 0 < r z ∧ r z + 1 < Fintype.card V) :
    GapPath U t r X p q := by
  have lt (z : V) : r z < Fintype.card V := by simpa using ord.lt z (mem_univ _)
  have rpq : reverseRank r q < reverseRank r p := by have := lt q; unfold reverseRank; omega
  have rev := reverse_order m.sym ord
  have left := inside_ear m.sym ear ord pq (fun z hz => (inner z hz).1)
  have right := inside_ear m.sym ear.rev rev rpq (fun z hz => by
    have := (inner z hz).2; unfold reverseRank; omega)
  have bound (z : V) (hz : z ∈ X) : r p < r z ∧ r z < r q := by
    have := right z hz
    unfold reverseRank at this
    exact ⟨left z hz, by omega⟩
  obtain ⟨x, hx⟩ := ne
  have := bound x hx
  refine ⟨ord, ear, by omega, ?_, ?_, high⟩
  · intro z
    refine ⟨bound z, fun ⟨pz,zq⟩ => ?_⟩
    rcases le_total (r z) (r x) with h | h
    · exact propagate m.sym ear ord z x hx h (by
        intro v w lo step hi _ att
        rcases att with rfl | rfl <;> omega)
    apply propagate m.sym ear.rev rev z x hx (by unfold reverseRank; omega)
    intro v w lo step hi _ att
    have lv := lt v
    unfold reverseRank at lo step hi
    rcases att with rfl | rfl <;> omega
  intro _
  have := not_first m ear ⟨x,hx⟩ high ord
  have := not_first m ear.rev ⟨x,hx⟩ high rev
  omega

/-- The endpoint theorem and at most one prefix reversal put the clique
strictly between its attachments, with nonempty outer tails. -/
theorem reposition (m : MissingDegree U t) (ear : Ear U X p q)
    (ne : X.Nonempty) (high : t ≤ cap U (univ \ X)) (path : HasPath U univ) :
    ∃ s a b, GapPath U t s X a b := by
  obtain ⟨r, ord⟩ := path
  obtain ⟨s, alt, inner⟩ : ∃ s, PathOrder U univ s ∧
      ∀ z ∈ X, 0 < s z ∧ s z + 1 < Fintype.card V := by
    by_cases h : ∀ z ∈ X, 0 < r z ∧ r z + 1 < Fintype.card V
    · exact ⟨r, ord, h⟩
    push Not at h
    obtain ⟨x, hx, bad⟩ := h
    by_cases first : r x = 0
    · exact turn_from m ear high ord hx first
    exact turn_from m ear high (reverse_order m.sym ord) hx (by unfold reverseRank; omega)
  rcases lt_or_gt_of_ne (show s p ≠ s q from fun h =>
    ear.pq (alt.inj p (mem_univ _) q (mem_univ _) h)) with h | h
  · exact ⟨_, _, _, position m ear ne high alt h inner⟩
  exact ⟨_, _, _, position m ear.rev ne high alt h inner⟩


/-- Minimize the strict outer length among all admissible crossings.
The path may be reversed and its ends reordered. -/
private theorem no_gap (m : MissingDegree U t) (path : GapPath U t r X p q) : False := by
  classical
  apply far_impossible m path
  intro s Y u v z w good edge
  let occurs (n : ℕ) := ∃ (r : V → ℕ) (X : Finset V) (p q a b : V),
    GapPath U t r X p q ∧ Admissible U t r p q a b ∧ r a + reverseRank r b = n
  have ex : ∃ n, occurs n := ⟨_, s, Y, u, v, z, w, good, edge, rfl⟩
  obtain ⟨f, Z, h, k, a, b, ord, e, eq⟩ := Nat.find_spec ex
  apply earliest_impossible m ord e
  intro s' Y' u' v' z' w' ord' e'
  rw [eq]
  exact Nat.find_min' ex ⟨s', Y', u', v', z', w', ord', e', rfl⟩

end GPInterval.Rank.Pair.Gap

namespace GPInterval.Rank
open Finset
variable {V : Type*} [Fintype V]

/-- The spectrum of a traceable graph with a nonempty clique whose
vertices all have the same two outside neighbours is the integer
interval from two to the maximum induced comparability order. -/
theorem traceable_ear_spectrum (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (path : HasPath U univ)
    (X : Finset V) (p q : V) (ne : X.Nonempty) (ear : Pair.Ear U X p q) (t : ℕ) :
    (∃ D, Orients U D ∧ score D = t) ↔ 2 ≤ t ∧ t ≤ cap U univ := by
  classical
  have size : 2 ≤ Fintype.card V :=
    (card_pair ear.pq).symm.trans_le (card_le_univ _)
  have basic := Track.traceable_no_consecutive U sym loopless path size
  constructor
  · rintro ⟨D, o, rfl⟩
    exact basic.1 D o
  rintro ⟨lo, hi⟩
  have limit : cap U univ ≤ Fintype.card V := by simpa using Pair.capacity_le_card U univ
  rcases lt_or_eq_of_le hi with lt | rfl
  · by_cases small : t ≤ 4
    · exact traceable_through_four U sym loopless path t lo (le_min small (hi.trans limit))
    by_cases low : t ≤ cap U (univ \ X)
    · by_contra miss
      have m : Pair.MissingDegree U t := ⟨sym, loopless, by omega, lt, miss⟩
      obtain ⟨_, _, _, ord⟩ := Pair.Gap.reposition m ear ne low path
      exact Pair.Gap.no_gap m ord
    obtain ⟨D, o⟩ := simple_orientation U sym loopless
    have total := cap_growth U D o (univ \ X) univ (subset_univ _)
    rw [Finset.sdiff_sdiff_eq_self (subset_univ X)] at total
    rcases lt_or_eq_of_le limit with gap | full
    · exact Pair.twin_upper_gap sym loopless ear.cl ear.hom (by omega) gap t (by omega) hi
    obtain ⟨S,E,_,oe,tr,cs⟩ := cap_attained U D o univ
    have eq : S = univ := eq_univ_of_card S (cs.trans full)
    subst S
    exact (traceable_comparability_spectrum U sym loopless path ⟨E,oe,tr⟩ size t).mpr
      ⟨lo, hi.trans limit⟩
  exact basic.2.2.1

theorem traceable_ear_interval (U : Arcs V) (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (path : HasPath U univ)
    (X : Finset V) (p q : V) (ne : X.Nonempty) (ear : Pair.Ear U X p q) : Interval U := by
  intro D E od oe t lo hi
  have spec := traceable_ear_spectrum U sym loopless path X p q ne ear
  exact (spec t).mpr ⟨((spec _).mp ⟨D, od, rfl⟩).1.trans lo,
    hi.trans ((spec _).mp ⟨E, oe, rfl⟩).2⟩

end GPInterval.Rank
