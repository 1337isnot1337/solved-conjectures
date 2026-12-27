import GPProfiles

/-! # The upper interval on a join

A directed geodesic in a core gives a precise score. Removing one vertex
at a time from the core fills the interval up to the maximum. The
principal conclusions are spanning_band and alternating_band. -/

/-! Ordered vertex sets for the upper interval. -/

namespace GPInterval
open Finset

variable {V : Type*}

structure Ranked (D : Arcs V) (C : Finset V) (r : V → ℕ) (n : ℕ) : Prop where
  lt : ∀ u ∈ C, r u < n
  onto : ∀ j < n, ∃ u ∈ C, r u = j
  next : ∀ u ∈ C, ∀ v ∈ C, r u + 1 = r v → D u v
  step : ∀ u v, v ∈ C → D u v → u ∈ C ∧ r v ≤ r u + 1

structure PathOrder (U : Arcs V) (C : Finset V) (r : V → ℕ) : Prop where
  lt : ∀ u ∈ C, r u < C.card
  onto : ∀ j < C.card, ∃ u ∈ C, r u = j
  inj : ∀ u ∈ C, ∀ v ∈ C, r u = r v → u = v
  next : ∀ u ∈ C, ∀ v ∈ C, r u + 1 = r v → U u v

def HasPath (U : Arcs V) (C : Finset V) : Prop := ∃ r, PathOrder U C r

end GPInterval

/-! Joins and the transitive part of a general position set. -/

namespace GPInterval
open Finset
noncomputable section
variable {V : Type*}

/-- All vertices in X have precisely the complement of X as neighbours. -/
structure Join (U : Arcs V) (X : Finset V) : Prop where
  sym : ∀ v w, U v w ↔ U w v
  adj : ∀ v ∈ X, ∀ w, U v w ↔ w ∉ X

def TransitiveOn (D : Arcs V) (T : Finset V) : Prop :=
  ∀ u ∈ T, ∀ v ∈ T, ∀ w ∈ T, D u v → D v w → D u w

/-- Largest order of an induced transitively orientable subset of S. -/
def cap (U : Arcs V) (S : Finset V) : ℕ := by
  classical
  exact (S.powerset.filter (fun T => ∃ D, Orients U D ∧ TransitiveOn D T)).sup Finset.card

/-- The path core C sends all edges outward. Within its complement the
remaining X vertices are sources and a transitive set R has no incoming
arcs from outside R. -/
structure Prepared (U D : Arcs V) (X C R : Finset V) : Prop where
  sep : ∀ u ∈ R, u ∉ C
  out : ∀ u ∈ C, ∀ v, v ∉ C → U u v → D u v
  source : ∀ u ∈ X, u ∉ C → ∀ v, v ∉ C → ¬ D v u
  barrier : ∀ u, u ∉ C → ∀ v ∈ R, D u v → u ∈ R
  trans : TransitiveOn D R

def Interval (U : Arcs V) [Fintype V] : Prop :=
  ∀ D E, Orients U D → Orients U E → ∀ k, score D ≤ k → k ≤ score E →
    ∃ H, Orients U H ∧ score H = k

end
end GPInterval

/-! The path-core formula and the maximum on a join. -/

namespace GPInterval
open Finset
noncomputable section
variable {V : Type*} [Fintype V] [DecidableEq V]

def pathScore (U : Arcs V) (X C : Finset V) : ℕ :=
  2 + (X \ C).card + cap U ((univ \ X) \ C)

def joinMax (U : Arcs V) (X : Finset V) : ℕ :=
  X.card + cap U (univ \ X)

end
end GPInterval

/-! Geodesics through prescribed vertices of increasing rank. -/

namespace GPInterval
open Finset

variable {V : Type*} {D : Arcs V} {C : Finset V} {r : V → ℕ} {n : ℕ}

/-- A walk ending in C must start there and advances at most one rank per arc. -/
private theorem walk_bound (rank : Ranked D C r n)
    {a b : V} {k : ℕ} (hb : b ∈ C) (h : Walk D k a b) : a ∈ C ∧ r b ≤ r a + k := by
  induction k generalizing a with
  | zero =>
    rw [Walk] at h
    exact h.symm ▸ ⟨hb, le_rfl⟩
  | succ k ih =>
    rw [Walk] at h
    obtain ⟨v, hav, hvb⟩ := h
    obtain ⟨hv, htail⟩ := ih hvb
    obtain ⟨ha, hstep⟩ := rank.step a v hv hav
    exact ⟨ha, by omega⟩

/-- All intermediate ranks occur. The last step can go to the specified
endpoint even when several vertices have that rank. -/
private theorem walk_up (rank : Ranked D C r n)
    {a b : V} (ha : a ∈ C) (hb : b ∈ C) (ab : r a < r b) :
    Walk D (r b - r a) a b := by
  induction h : r b - r a generalizing a with
  | zero => omega
  | succ k ih =>
    rw [Walk]
    by_cases hk : k = 0
    · subst k
      exact ⟨b, rank.next a ha b hb (by omega), rfl⟩
    have := rank.lt b hb
    obtain ⟨v, hv, he⟩ := rank.onto (r a + 1) (by omega)
    exact ⟨v, rank.next a ha v hv he.symm, ih hv (by omega) (by omega)⟩

/-- Every three prescribed vertices at strictly increasing ranks in C
lie in that order on a shortest directed walk in the full graph. -/
theorem ranked_between (D : Arcs V) (C : Finset V) (r : V → ℕ) (n : ℕ)
    (rank : Ranked D C r n) {u v w : V} (hu : u ∈ C) (hv : v ∈ C) (hw : w ∈ C)
    (huv : r u < r v) (hvw : r v < r w) : Between D u v w := by
  refine ⟨r v - r u, r w - r v, walk_up rank hu hv huv, walk_up rank hv hw hvw, ?_⟩
  intro k hk h
  have := (walk_bound rank hw h).2
  omega

end GPInterval

/-!
# Counting the occupied ranks on a directed geodesic

A general position set can meet only the first and last ranks it
occupies. Each rank may contain several vertices.
-/

namespace GPInterval
open Finset
variable {V : Type*}

/-- If no triple has strictly increasing ranks then every occupied rank
equals either the smallest one or the largest one. -/
private theorem two_ranks (S : Finset V) (r : V → ℕ)
    (h : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, r x < r y → r y < r z → False) :
    (S.image r).card ≤ 2 := by
  obtain hs | hs := S.eq_empty_or_nonempty
  · simp [hs]
  obtain ⟨x, hx, hlo⟩ := exists_min_image S r hs
  obtain ⟨z, hz, hhi⟩ := exists_max_image S r hs
  refine (card_le_card (t := {r x, r z}) ?_).trans card_le_two
  intro b hb
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hb
  rcases (hlo y hy).eq_or_lt with hxy | hxy
  · exact mem_insert.mpr (.inl hxy.symm)
  rcases (hhi y hy).eq_or_lt with hyz | hyz
  · exact mem_insert.mpr (.inr (mem_singleton.mpr hyz))
  exact (h x hx y hy z hz hxy hyz).elim

/-- When strictly increasing ranks give directed betweenness, a general
position set contains at most twice the maximum number of vertices per rank. -/
theorem rank_count (D : Arcs V) (S : Finset V) (r : V → ℕ) (q : ℕ)
    (gen : General D S)
    (bet : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, r u < r v → r v < r w → Between D u v w)
    (fib : ∀ j, (S.filter (fun v => r v = j)).card ≤ q) : S.card ≤ 2*q := by
  have h : (S.image r).card ≤ 2 := by
    apply two_ranks
    intro u hu v hv w hw huv hvw
    exact gen u hu v hv w hw (fun e => huv.ne (congrArg r e)) (fun e => hvw.ne (congrArg r e))
      (fun e => (huv.trans hvw).ne (congrArg r e)) (bet u hu v hv w hw huv hvw)
  rw [mul_comm]
  exact (card_le_mul_card_image (f := r) S q (fun j _ => fib j)).trans (Nat.mul_le_mul_left q h)

end GPInterval

/-!
# Transitive subsets of an orientation

A general position set induces a transitive orientation. Optimizing
over orientations on the whole graph gives a bound that increases by
at most one when a vertex is added to the allowed set.
-/

namespace GPInterval
open Finset

variable {V : Type*}

/-- The empty set supplies a candidate even when the allowed set is empty. -/
theorem cap_attained (U D : Arcs V) (o : Orients U D) (S : Finset V) :
    ∃ (T : Finset V) (E : Arcs V), T ⊆ S ∧ Orients U E ∧ TransitiveOn E T ∧ T.card = cap U S := by
  classical
  have ne : (S.powerset.filter (fun T => ∃ E, Orients U E ∧ TransitiveOn E T)).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset S), D, o, by simp [TransitiveOn]⟩⟩
  obtain ⟨T, hT, heq⟩ := exists_mem_eq_sup _ ne card
  obtain ⟨hs, E, ho, ht⟩ := mem_filter.mp hT
  exact ⟨T, E, mem_powerset.mp hs, ho, ht, heq.symm⟩

private theorem transitive_bound {U D : Arcs V} {S T : Finset V}
    (o : Orients U D) (sub : T ⊆ S) (trans : TransitiveOn D T) :
    T.card ≤ cap U S := by
  classical
  unfold cap
  exact Finset.le_sup (mem_filter.mpr ⟨mem_powerset.mpr sub, D, o, trans⟩)

/-- Two consecutive arcs inside a general position set force the shortcut.
Otherwise the two-step walk is shortest. -/
theorem cap_upper (U D : Arcs V) (o : Orients U D) (S T : Finset V) (sub : T ⊆ S)
    (gen : General D T) : T.card ≤ cap U S := by
  refine transitive_bound o sub ?_
  intro u hu v hv w hw huv hvw
  have distinct {x y : V} (h : D x y) : x ≠ y := by
    rintro rfl
    exact (o x x).2.1 h h
  have huw : u ≠ w := by
    rintro rfl
    exact (o u v).2.1 huv hvw
  by_contra h
  apply gen u hu v hv w hw (distinct huv) (distinct hvw) huw
  refine ⟨1, 1, ⟨v, huv, rfl⟩, ⟨w, hvw, rfl⟩, ?_⟩
  intro k hk walk
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · exact huw walk
  · obtain ⟨z, huz, hzw⟩ := walk
    exact h ((show z = w from hzw) ▸ huz)

/-- Restrict an optimal transitive set to the old vertex set. Only the
new vertices can be lost. -/
theorem cap_growth [DecidableEq V] (U D : Arcs V) (o : Orients U D) (S T : Finset V)
    (sub : S ⊆ T) : cap U T ≤ cap U S + (T \ S).card := by
  obtain ⟨A, E, ha, ho, ht, heq⟩ := cap_attained U D o T
  have hi : TransitiveOn E (A ∩ S) := by
    intro u hu v hv w hw
    exact ht u (mem_inter.mp hu).1 v (mem_inter.mp hv).1 w (mem_inter.mp hw).1
  have hcap := transitive_bound ho inter_subset_right hi
  have hsize := card_le_card (union_subset ha sub)
  have hsum := card_union_add_card_inter A S
  have hdiff := card_sdiff_add_card_eq_card sub
  omega

end GPInterval

/-! General position for at most two selected vertices of the core and
a transitive remainder. All walks are in the full oriented graph. -/

namespace GPInterval
open Finset

variable {V : Type*}

/-- Starting outside the core prevents a return. If the destination lies in R,
the barrier keeps the whole walk in R and transitivity gives a shortcut. -/
private theorem outside_walk {U D : Arcs V} {X C R : Finset V}
    (join : Join U X) (o : Orients U D) (prep : Prepared U D X C R)
    {u v : V} {n : ℕ} (hu : u ∉ C) (walk : Walk D n u v) :
    v ∉ C ∧ (v ∈ R → u ∈ R ∧ (u = v ∨ D u v)) := by
  induction n generalizing u with
  | zero =>
    change u = v at walk
    subst u
    exact ⟨hu, fun hv => ⟨hv, Or.inl rfl⟩⟩
  | succ n ih =>
    obtain ⟨w, huw, tail⟩ := walk
    have hw : w ∉ C := fun h =>
      (o u w).2.1 huw (prep.out w h u hu ((join.sym u w).mp ((o u w).1 huw)))
    obtain ⟨hv, last⟩ := ih hw tail
    refine ⟨hv, fun hvr => ?_⟩
    obtain ⟨hwr, hshort⟩ := last hvr
    have hur := prep.barrier u hu w hwr huw
    refine ⟨hur, Or.inr ?_⟩
    rcases hshort with rfl | hwv
    · exact huw
    exact prep.trans u hur w hwr v hvr huw hwv

/-- Choose at most two core vertices from X, together with the transitive
remainder. For a destination in X outside the core, a path through another
selected core vertex can be shortened after its first arc. -/
theorem prepared_general [DecidableEq V] (U D : Arcs V) (X C R L : Finset V)
    (join : Join U X) (o : Orients U D) (prep : Prepared U D X C R)
    (lx : L ⊆ X) (lc : L ⊆ C) (small : L.card ≤ 2) : General D (L ∪ R) := by
  rintro a ha b hb c hc hab hbc hac ⟨m, n, left, right, shortest⟩
  have hm : 0 < m := by
    cases m with
    | zero => exact False.elim (hab left)
    | succ m => exact Nat.succ_pos _
  have hn : 0 < n := by
    cases n with
    | zero => exact False.elim (hbc right)
    | succ n => exact Nat.succ_pos _
  have no_arc : ¬ D a c := fun h => shortest 1 (by omega) ⟨c, h, rfl⟩
  rcases mem_union.mp hc with hc | hc
  · -- All three would have to be selected in the core.
    have hbl : b ∈ L := (mem_union.mp hb).resolve_right fun h =>
      (outside_walk join o prep (prep.sep b h) right).1 (lc hc)
    have hal : a ∈ L := (mem_union.mp ha).resolve_right fun h =>
      (outside_walk join o prep (prep.sep a h) left).1 (lc hbl)
    exact (Nat.not_lt_of_ge small)
      (two_lt_card_iff.mpr ⟨a, b, c, hal, hbl, hc, hab, hac, hbc⟩)
  rcases mem_union.mp ha with ha | ha
  · have hcout := prep.sep c hc
    by_cases hcx : c ∈ X
    · have hbl : b ∈ L := by
        apply (mem_union.mp hb).resolve_right
        intro hbr
        have hbc' := ((outside_walk join o prep (prep.sep b hbr) right).2 hc).2.resolve_left hbc
        exact prep.source c hcx hcout b (prep.sep b hbr) hbc'
      cases m with
      | zero => exact False.elim (hab left)
      | succ m =>
        obtain ⟨v, hav, tail⟩ := left
        have hv : v ∉ X := (join.adj a (lx ha) v).mp ((o a v).1 hav)
        have hvc : v ∈ C := by
          by_contra hvout
          exact (outside_walk join o prep hvout tail).1 (lc hbl)
        have hlast := prep.out v hvc c hcout ((join.sym c v).mp ((join.adj c hcx v).mpr hv))
        have hm' : 0 < m := by
          cases m with
          | zero =>
            change v = b at tail
            exact False.elim (hv (tail.symm ▸ lx hbl))
          | succ m => exact Nat.succ_pos _
        exact shortest 2 (by omega) ⟨v, hav, c, hlast, rfl⟩
    exact no_arc (prep.out a (lc ha) c hcout ((join.adj a (lx ha) c).mpr hcx))
  · have hbo := (outside_walk join o prep (prep.sep a ha) left).1
    obtain ⟨hbr, hbc'⟩ := (outside_walk join o prep hbo right).2 hc
    have hab' := ((outside_walk join o prep (prep.sep a ha) left).2 hbr).2
    exact no_arc (prep.trans a ha b hbr c hc (hab'.resolve_left hab) (hbc'.resolve_left hbc))

end GPInterval

/-! Orient a path as a geodesic and put the residual vertices in ordered blocks. -/
namespace GPInterval
open Finset

variable {V : Type*}

/-- Ranks of the path go forward by one along the path and backward on chords.
The remaining blocks are the other vertices of X, then T, then all others.
Arcs between blocks go forward, and D is used inside each residual block. -/
theorem prepare_order [DecidableEq V] (U D : Arcs V) (X C T : Finset V)
    (join : Join U X) (o : Orients U D) (outside : ∀ u ∈ T, u ∉ X ∧ u ∉ C)
    (trans : TransitiveOn D T) (r : V → ℕ) (path : PathOrder U C r) :
    ∃ E, Orients U E ∧ Prepared U E X C ((X \ C) ∪ T) ∧ Ranked E C r C.card := by
  let block : V → ℕ := fun u => if u ∈ C then 0 else if u ∈ X then 1 else if u ∈ T then 2 else 3
  let E : Arcs V := fun u v => U u v ∧ (block u < block v ∨ block u = block v ∧
    if u ∈ C ∧ v ∈ C then r u + 1 = r v ∨ r v + 1 < r u else D u v)
  have mono {u v} (e : E u v) : block u ≤ block v :=
    e.2.elim le_of_lt (fun h => h.1.le)
  have tie {u v} (eq : block u = block v) :
      E u v ↔ U u v ∧ (if u ∈ C ∧ v ∈ C then r u + 1 = r v ∨ r v + 1 < r u else D u v) := by
    simp [E, eq]
  have ori : Orients U E := by
    intro u v
    refine ⟨And.left, ?_, ?_⟩
    · intro e f
      have eq := (mono e).antisymm (mono f)
      have h := ((tie eq).mp e).2
      have k := ((tie eq.symm).mp f).2
      by_cases c : u ∈ C ∧ v ∈ C
      · rw [ite_eq_left c] at h
        rw [ite_eq_left c.symm] at k
        omega
      · rw [ite_eq_right c] at h
        rw [ite_eq_right (fun h => c h.symm)] at k
        exact (o u v).2.1 h k
    · intro a
      have b := (join.sym u v).mp a
      rcases lt_trichotomy (block u) (block v) with h | h | h
      · exact .inl ⟨a, .inl h⟩
      · rw [tie h, tie h.symm]
        by_cases c : u ∈ C ∧ v ∈ C
        · rw [ite_eq_left c, ite_eq_left c.symm]
          have ne : r u ≠ r v := by
            intro eq
            obtain rfl := path.inj u c.1 v c.2 eq
            have d := ((o u u).2.2 a).elim id id
            exact (o u u).2.1 d d
          by_cases e : r u + 1 = r v ∨ r v + 1 < r u
          · exact .inl ⟨a, e⟩
          · exact .inr ⟨b, by omega⟩
        · rw [ite_eq_right c, ite_eq_right (fun h => c h.symm)]
          exact ((o u v).2.2 a).imp (And.intro a) (And.intro b)
      · exact .inr ⟨b, .inl h⟩
  have zero (u : V) : block u = 0 ↔ u ∈ C := by
    unfold block
    split_ifs <;> simp_all only [not_false_eq_true, iff_self]
  have one (u) (ux : u ∈ X) (uc : u ∉ C) : block u = 1 := by simp [block, uc, ux]
  have two (u) (ut : u ∈ T) : block u = 2 := by
    simp [block, (outside u ut).1, (outside u ut).2, ut]
  have within {u v} (hu : u ∈ T) (hv : v ∈ T) : E u v ↔ D u v := by
    rw [tie ((two u hu).trans (two v hv).symm), ite_eq_right (fun h => (outside u hu).2 h.1)]
    exact ⟨And.right, fun d => ⟨(o u v).1 d, d⟩⟩
  let R := (X \ C) ∪ T
  have sep (u) (hu : u ∈ R) : u ∉ C :=
    (mem_union.mp hu).elim (fun h => (mem_sdiff.mp h).2) (fun h => (outside u h).2)
  have source (u) (ux : u ∈ X) (uc : u ∉ C) (v) (vc : v ∉ C) : ¬ E v u := by
    intro e
    have vx := (join.adj u ux v).mp ((join.sym v u).mp e.1)
    have h := mono e
    rw [one u ux uc] at h
    simp only [block, ite_eq_right vc, ite_eq_right vx] at h
    split_ifs at h <;> omega
  have enters {u v} (uc : u ∉ C) (vr : v ∈ R) (e : E u v) : v ∈ T := by
    rcases mem_union.mp vr with h | h
    · exact False.elim (source v (mem_sdiff.mp h).1 (sep v vr) u uc e)
    · exact h
  refine ⟨E, ori, ⟨sep, ?_, source, ?_, ?_⟩, ⟨path.lt, path.onto, ?_, ?_⟩⟩
  · intro u hu v hv a
    have ne := mt (zero v).mp hv
    exact ⟨a, .inl (by rw [(zero u).mpr hu]; omega)⟩
  · intro u uc v vr e
    have le := mono e
    rw [two v (enters uc vr e)] at le
    by_cases ux : u ∈ X
    · exact mem_union.mpr (.inl (mem_sdiff.mpr ⟨ux, uc⟩))
    by_cases ut : u ∈ T
    · exact mem_union.mpr (.inr ut)
    simp [block, uc, ux, ut] at le
  · intro u hu v hv w hw e f
    have vt := enters (sep u hu) hv e
    have wt := enters (sep v hv) hw f
    rcases mem_union.mp hu with h | h
    · obtain ⟨ux, uc⟩ := mem_sdiff.mp h
      exact ⟨(join.adj u ux w).mpr (outside w wt).1, .inl (by rw [one u ux uc, two w wt]; decide)⟩
    · exact (within h wt).mpr (trans u h v vt w wt ((within h vt).mp e) ((within vt wt).mp f))
  · intro u hu v hv h
    rw [tie (((zero u).mpr hu).trans ((zero v).mpr hv).symm), ite_eq_left ⟨hu, hv⟩]
    exact ⟨path.next u hu v hv h, .inl h⟩
  · intro u v hv e
    have eq := (zero v).mpr hv
    have le := mono e
    have h : block u = block v := by omega
    have hu := (zero u).mp (h.trans eq)
    have a := ((tie h).mp e).2
    rw [ite_eq_left ⟨hu, hv⟩] at a
    exact ⟨hu, by omega⟩

end GPInterval

/-! ## The general position number for a path core

A general position set takes at most two core vertices. It can take both
from X, all remaining vertices of X, and an optimal transitive subset of
the remaining complement. The empty core gives the maximum on the join. -/

namespace GPInterval
open Finset

variable {V : Type*}

private theorem restrict_general {D : Arcs V} {S T : Finset V} (g : General D S)
    (h : T ⊆ S) : General D T :=
  fun u hu v hv w hw => g u (h hu) v (h hv) w (h hw)

variable [Fintype V] [DecidableEq V]

private theorem outside_bound (U D : Arcs V) (o : Orients U D)
    (X C S : Finset V) (g : General D S) :
    S.card ≤ (S ∩ C).card + (X \ C).card + cap U ((univ \ X) \ C) := by
  have left : (S \ C) ∩ X ⊆ X \ C := by
    intro v hv
    exact mem_sdiff.mpr ⟨(mem_inter.mp hv).2, (mem_sdiff.mp (mem_inter.mp hv).1).2⟩
  have right : (S \ C) \ X ⊆ (univ \ X) \ C := by
    intro v hv
    obtain ⟨vs, vx⟩ := mem_sdiff.mp hv
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, vx⟩, (mem_sdiff.mp vs).2⟩
  have sub : (S \ C) \ X ⊆ S :=
    fun _ hv => (mem_sdiff.mp (mem_sdiff.mp hv).1).1
  have a := card_le_card left
  have b := cap_upper U D o _ _ right (restrict_general g sub)
  have h₁ := card_inter_add_card_sdiff S C
  have h₂ := card_inter_add_card_sdiff (S \ C) X
  omega

private theorem core_construction (U D : Arcs V) (o : Orients U D)
    (X C L : Finset V) (join : Join U X) (path : HasPath U C)
    (lx : L ⊆ X) (lc : L ⊆ C) (small : L.card ≤ 2) :
    ∃ (E : Arcs V) (r : V → ℕ), Orients U E ∧ PathOrder U C r ∧ Ranked E C r C.card ∧
      L.card + (X \ C).card + cap U ((univ \ X) \ C) ≤ score E := by
  obtain ⟨r, hr⟩ := path
  obtain ⟨T, D', sub, od, trans, count⟩ := cap_attained U D o ((univ \ X) \ C)
  have out : ∀ u ∈ T, u ∉ X ∧ u ∉ C := by
    intro u hu
    obtain ⟨hy, hc⟩ := mem_sdiff.mp (sub hu)
    exact ⟨(mem_sdiff.mp hy).2, hc⟩
  obtain ⟨E, oe, prep, rank⟩ := prepare_order U D' X C T join od out trans r hr
  refine ⟨E, r, oe, hr, rank, ?_⟩
  have low := score_bound E _ (prepared_general U E X C _ L join oe prep lx lc small)
  have h₁ : Disjoint (X \ C) T := disjoint_left.mpr fun _ hv ht =>
    (out _ ht).1 (mem_sdiff.mp hv).1
  have h₂ : Disjoint L ((X \ C) ∪ T) := disjoint_left.mpr fun _ hl ht =>
    prep.sep _ ht (lc hl)
  rw [card_union_of_disjoint h₂, card_union_of_disjoint h₁, count, ← add_assoc] at low
  exact low

/-- No orientation exceeds the sum of the independent part and the
largest transitively orientable induced subset of the complementary part. -/
theorem score_upper (U D : Arcs V) (o : Orients U D) (X : Finset V) :
    score D ≤ joinMax U X := by
  obtain ⟨S, g, size⟩ := score_max D
  rw [← size]
  simpa [joinMax] using outside_bound U D o X ∅ S g

theorem attain_max (U D : Arcs V) (o : Orients U D) (X : Finset V) (join : Join U X) :
    ∃ E, Orients U E ∧ score E = joinMax U X := by
  have path : HasPath U ∅ := ⟨fun _ => 0, by constructor <;> simp⟩
  obtain ⟨E, _, oe, _, _, low⟩ := core_construction U D o X ∅ ∅ join path
    (empty_subset _) (empty_subset _) (by simp)
  exact ⟨E, oe, le_antisymm (score_upper U E oe X) (by simpa [joinMax] using low)⟩

/-- Each path through two vertices of X supplies its exact score. -/
theorem path_attained (U D : Arcs V) (o : Orients U D) (X C : Finset V)
    (join : Join U X) (path : HasPath U C) (hx : 2 ≤ (X ∩ C).card) :
    ∃ E, Orients U E ∧ score E = pathScore U X C := by
  obtain ⟨a, ha, b, hb, ne⟩ := one_lt_card.mp hx
  have sub : ({a,b} : Finset V) ⊆ X ∩ C := by
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact ha
    · exact hb
  have size : ({a,b} : Finset V).card = 2 := by simp [ne]
  obtain ⟨E, r, oe, hr, rank, low⟩ := core_construction U D o X C {a,b} join path
    (fun _ hv => (mem_inter.mp (sub hv)).1) (fun _ hv => (mem_inter.mp (sub hv)).2) size.le
  rw [size] at low
  refine ⟨E, oe, le_antisymm ?_ low⟩
  obtain ⟨S, g, eq⟩ := score_max E
  have top : (S ∩ C).card ≤ 2*1 := by
    refine rank_count E (S ∩ C) r 1 (restrict_general g (fun _ hv => (mem_inter.mp hv).1)) ?_ ?_
    · intro u hu v hv w hw
      exact ranked_between E C r C.card rank (mem_inter.mp hu).2 (mem_inter.mp hv).2
        (mem_inter.mp hw).2
    · intro j
      apply card_le_one_iff.mpr
      intro u v hu hv
      obtain ⟨hu', eu⟩ := mem_filter.mp hu
      obtain ⟨hv', ev⟩ := mem_filter.mp hv
      exact hr.inj u (mem_inter.mp hu').2 v (mem_inter.mp hv').2 (eu.trans ev.symm)
  rw [← eq]
  exact (outside_bound U E oe X C S g).trans
    (Nat.add_le_add_right (Nat.add_le_add_right top _) _)

end GPInterval

/-! How the path-core formula changes when vertices leave the core. -/

namespace GPInterval
open Finset

variable {V : Type*}

/-- The core and the two parts of its complement partition the vertices. -/
private theorem core_partition [Fintype V] [DecidableEq V] (X C : Finset V) :
    C.card + (X \ C).card + ((univ \ X) \ C).card = Fintype.card V := by
  have h : (univ \ X) \ C = univ \ (X ∪ C) := by
    ext v
    simp [not_or]
  rw [h, ← card_univ]
  have h₁ := card_sdiff_add_card_eq_card (subset_univ (X ∪ C))
  have h₂ := card_sdiff_add_card_inter X C
  have h₃ := card_union_add_card_inter X C
  omega

/-- Releasing a set of core vertices increases the formula by at most
the size of that set. The cap can gain only vertices outside X. -/
private theorem core_growth [Fintype V] [DecidableEq V] (U D : Arcs V) (o : Orients U D)
    (X C T : Finset V) (sub : T ⊆ C) :
    pathScore U X T + T.card ≤ pathScore U X C + C.card := by
  have incl := sdiff_subset_sdiff_right (univ \ X) sub
  have hc := cap_growth U D o _ _ incl
  have hd := card_sdiff_add_card_eq_card incl
  have h₁ := core_partition X C
  have h₂ := core_partition X T
  unfold pathScore
  omega

theorem path_step [Fintype V] [DecidableEq V] (U D : Arcs V) (o : Orients U D)
    (X C : Finset V) (v : V) (hv : v ∈ C) :
    pathScore U X (C.erase v) ≤ pathScore U X C + 1 := by
  have h := core_growth U D o X C _ (erase_subset v C)
  have size := card_erase_add_one hv
  omega

theorem path_end [Fintype V] [DecidableEq V] (U D : Arcs V) (o : Orients U D)
    (X C : Finset V) (small : C.card ≤ 3) :
    joinMax U X ≤ pathScore U X C + 1 := by
  have h := core_growth U D o X C ∅ (empty_subset _)
  have he : pathScore U X ∅ = 2 + joinMax U X := by
    simp [pathScore, joinMax, Nat.add_assoc]
  rw [he] at h
  omega

end GPInterval

/-! Shorten a path while retaining at least two vertices of the independent part. -/

namespace GPInterval
open Finset
variable {V : Type*}

/-- Skip one rank and shift every subsequent rank down by one. For an
interior deletion the old predecessor must be adjacent to the successor. -/
private theorem erase_path [DecidableEq V] {U : Arcs V} {C : Finset V} {r : V → ℕ}
    (path : PathOrder U C r) (v : V) (hv : v ∈ C)
    (bridge : ∀ a ∈ C, ∀ b ∈ C, r a + 1 = r v → r v + 1 = r b → U a b) :
    HasPath U (C.erase v) := by
  have skip (u : V) (hu : u ∈ C.erase v) : r u ≠ r v :=
    fun h => ne_of_mem_erase hu (path.inj u (mem_of_mem_erase hu) v hv h)
  refine ⟨fun u => if r u < r v then r u else r u - 1, ?_, ?_, ?_, ?_⟩
  · intro u hu
    rw [card_erase_of_mem hv]
    have := path.lt v hv
    have := path.lt u (mem_of_mem_erase hu)
    have := skip u hu
    split <;> omega
  · intro i hi
    rw [card_erase_of_mem hv] at hi
    obtain ⟨u, hu, he⟩ := path.onto (if i < r v then i else i + 1) (by split <;> omega)
    have hne : u ≠ v := by
      rintro rfl
      split at he <;> omega
    refine ⟨u, mem_erase.mpr ⟨hne, hu⟩, ?_⟩
    split_ifs at he ⊢ <;> omega
  · intro u hu w hw he
    have := skip u hu
    have := skip w hw
    apply path.inj u (mem_of_mem_erase hu) w (mem_of_mem_erase hw)
    split_ifs at he <;> omega
  · intro u hu w hw he
    have := skip u hu
    have := skip w hw
    have alt : r u + 1 = r w ∨ (r u + 1 = r v ∧ r v + 1 = r w) := by
      split_ifs at he <;> omega
    rcases alt with h | ⟨h, h'⟩
    · exact path.next u (mem_of_mem_erase hu) w (mem_of_mem_erase hw) h
    · exact bridge u (mem_of_mem_erase hu) w (mem_of_mem_erase hw) h h'

/-- If neither endpoint can be removed, they are the only two members
of X on the path. The join then permits skipping the second vertex. -/
theorem trim [DecidableEq V] (U : Arcs V) (X C : Finset V) (join : Join U X)
    (path : HasPath U C) (hx : 2 ≤ (X ∩ C).card) (big : 3 < C.card) :
    ∃ v ∈ C, HasPath U (C.erase v) ∧ 2 ≤ (X ∩ C.erase v).card := by
  obtain ⟨r, order⟩ := path
  by_contra no
  have forced (v : V) (hv : v ∈ C) (hp : HasPath U (C.erase v)) :
      v ∈ X ∩ C ∧ (X ∩ C).card = 2 := by
    have bad : ¬ 2 ≤ (X ∩ C.erase v).card := fun h => no ⟨v, hv, hp, h⟩
    rw [inter_erase, card_erase_eq_ite] at bad
    split at bad
    · exact ⟨by assumption, by omega⟩
    · exact (bad hx).elim
  obtain ⟨a, ha, hra⟩ := order.onto 0 (by omega)
  obtain ⟨b, hb, hrb⟩ := order.onto (C.card - 1) (by omega)
  obtain ⟨ax, size⟩ := forced a ha (erase_path order a ha (by
    intro u _ w _ h _
    omega))
  have bx := (forced b hb (erase_path order b hb (by
    intro u _ w hw _ h
    have := order.lt w hw
    omega))).1
  have hab : a ≠ b := by rintro rfl; omega
  have ends : X ∩ C = {a, b} := by
    apply Eq.symm
    apply eq_of_subset_of_card_le
    · exact insert_subset_iff.mpr ⟨ax, singleton_subset_iff.mpr bx⟩
    · rw [card_pair hab, size]
  have middle (w : V) (hw : w ∈ C) (lo : 0 < r w) (hi : r w < C.card - 1) : w ∉ X := by
    intro h
    have hw' := mem_inter.mpr ⟨h, hw⟩
    rw [ends, mem_insert, mem_singleton] at hw'
    rcases hw' with rfl | rfl <;> omega
  obtain ⟨v, hv, hrv⟩ := order.onto 1 (by omega)
  have hp : HasPath U (C.erase v) := by
    apply erase_path order v hv
    intro u hu w hw h h'
    have he : u = a := order.inj u hu a ha (by omega)
    subst u
    exact (join.adj a (mem_inter.mp ax).1 w).mpr (middle w hw (by omega) (by omega))
  exact middle v hv (by omega) (by omega) (mem_inter.mp (forced v hv hp).1).1

end GPInterval

/-! ## Alternating paths in a join -/

namespace GPInterval

open Finset

variable {V : Type*}

/- Start with the larger side, assigning its elements the even positions.
Equality of the side sizes and the case of one extra vertex both work. -/
private theorem interleave [DecidableEq V] (U : Arcs V) (A B : Finset V)
    (disj : Disjoint A B) (lo : B.card ≤ A.card) (hi : A.card ≤ B.card + 1)
    (sym : ∀ v w, U v w ↔ U w v) (cross : ∀ u ∈ A, ∀ v ∈ B, U u v) :
    HasPath U (A ∪ B) := by
  let idx (S : Finset V) (v : V) := if h : v ∈ S then (S.equivFin ⟨v, h⟩).val else 0
  have lt (S : Finset V) (u : V) (hu : u ∈ S) : idx S u < S.card := by
    simp only [idx, dite_eq_left hu]
    exact Fin.isLt _
  have inj (S : Finset V) (u : V) (hu : u ∈ S) (v : V) (hv : v ∈ S)
      (h : idx S u = idx S v) : u = v := by
    simp only [idx, dite_eq_left hu, dite_eq_left hv] at h
    exact congrArg Subtype.val (S.equivFin.injective (Fin.ext h))
  let r (u : V) := if u ∈ A then 2 * idx A u else 2 * idx B u + 1
  have even (u : V) (hu : u ∈ A) : r u = 2 * idx A u := ite_eq_left hu
  have odd (u : V) (hu : u ∈ B) : r u = 2 * idx B u + 1 :=
    ite_eq_right (disjoint_left.mp disj.symm hu)
  have bound (u : V) (hu : u ∈ A ∪ B) : r u < (A ∪ B).card := by
    rw [card_union_of_disjoint disj]
    rcases mem_union.mp hu with hu | hu
    · rw [even u hu]
      have := lt A u hu
      omega
    · rw [odd u hu]
      have := lt B u hu
      omega
  have unique : Set.InjOn r ↑(A ∪ B) := by
    intro u hu v hv he
    rcases mem_union.mp hu with hu | hu <;> rcases mem_union.mp hv with hv | hv
    · rw [even u hu, even v hv] at he
      exact inj A u hu v hv (by omega)
    · rw [even u hu, odd v hv] at he
      omega
    · rw [odd u hu, even v hv] at he
      omega
    · rw [odd u hu, odd v hv] at he
      exact inj B u hu v hv (by omega)
  refine ⟨r, bound, ?_, fun _ hu _ hv => unique hu hv, ?_⟩
  · have full : (A ∪ B).image r = range (A ∪ B).card := by
      apply eq_of_subset_of_card_le (image_subset_iff.mpr fun u hu => mem_range.mpr (bound u hu))
      rw [card_range, card_image_of_injOn unique]
    intro j hj
    exact mem_image.mp (full.symm ▸ mem_range.mpr hj)
  · intro u hu v hv step
    rcases mem_union.mp hu with hu | hu <;> rcases mem_union.mp hv with hv | hv
    · rw [even u hu, even v hv] at step
      omega
    · exact cross u hu v hv
    · exact (sym u v).mpr (cross v hv u hu)
    · rw [odd u hu, odd v hv] at step
      omega

/-- Include the entire complement of X and as many X vertices as can alternate
with it. Either side may be the first, including when a side is empty. -/
theorem alternating_path [Fintype V] [DecidableEq V] (U : Arcs V) (X : Finset V)
    (join : Join U X) (large : (univ \ X).card ≤ X.card + 1) :
    ∃ C, HasPath U C ∧ (univ \ X) ⊆ C ∧
      (X ∩ C).card = min X.card ((univ \ X).card + 1) := by
  let B : Finset V := univ \ X
  obtain ⟨A, sub, size⟩ := exists_subset_card_eq (min_le_left X.card (B.card + 1))
  have disj : Disjoint X B := disjoint_left.mpr fun _ hx hb => (mem_sdiff.mp hb).2 hx
  have cross (u : V) (hu : u ∈ A) (v : V) (hv : v ∈ B) : U u v :=
    (join.adj u (sub hu) v).mpr (mem_sdiff.mp hv).2
  refine ⟨A ∪ B, ?_, subset_union_right, ?_⟩
  · change B.card ≤ X.card + 1 at large
    by_cases h : B.card ≤ A.card
    · exact interleave U A B (disj.mono_left sub) h (by omega) join.sym cross
    rw [union_comm]
    exact interleave U B A (disj.mono_left sub).symm (by omega) (by omega) join.sym
      (fun v hv u hu => (join.sym v u).mpr (cross u hu v hv))
  · rw [inter_union_distrib_left, inter_eq_right.mpr sub,
      disjoint_iff_inter_eq_empty.mp disj, union_empty]
    exact size

end GPInterval

/-! ## Trimming a path gives the upper interval on a join. -/

namespace GPInterval
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Trimming increases the displayed bound by at most one at each step. -/
theorem path_band (U D : Arcs V) (o : Orients U D) (X C : Finset V)
    (join : Join U X) (path : HasPath U C) (hx : 2 ≤ (X ∩ C).card)
    {k : ℕ} (lo : pathScore U X C ≤ k) (hi : k ≤ joinMax U X) :
    ∃ E, Orients U E ∧ score E = k := by
  rcases lo.eq_or_lt with eq | lt
  · rw [← eq]
    exact path_attained U D o X C join path hx
  by_cases small : C.card ≤ 3
  · have h := path_end U D o X C small
    rw [show k = joinMax U X by omega]
    exact attain_max U D o X join
  obtain ⟨v, hv, hp, hn⟩ := trim U X C join path hx (by omega)
  have step := path_step U D o X C v hv
  exact path_band U D o X (C.erase v) join hp hn (step.trans lt) hi
termination_by C.card
decreasing_by exact card_erase_lt_of_mem hv

omit [Fintype V] [DecidableEq V] in
private theorem cap_empty (U D : Arcs V) (o : Orients U D) : cap U ∅ = 0 := by
  obtain ⟨T, _, sub, _, _, size⟩ := cap_attained U D o ∅
  rw [← size, subset_empty.mp sub, card_empty]

/-- A spanning path realizes the full range allowed by the transitive bound. -/
theorem spanning_band (U D : Arcs V) (o : Orients U D) (X : Finset V)
    (join : Join U X) (hx : 2 ≤ X.card) (path : HasPath U univ)
    {k : ℕ} (lo : 2 ≤ k) (hi : k ≤ joinMax U X) : ∃ E, Orients U E ∧ score E = k := by
  apply path_band U D o X univ join path (by simpa) _ hi
  simpa [pathScore, cap_empty U D o, sdiff_eq_empty_iff_subset.mpr (subset_univ X)]

/-- When X dominates, an alternating path covers the complementary side
and one more vertex in X than in that side. -/
theorem alternating_band (U D : Arcs V) (o : Orients U D) (X : Finset V)
    (join : Join U X) (hy : 0 < (univ \ X).card) (big : (univ \ X).card + 1 < X.card)
    {k : ℕ} (lo : X.card - (univ \ X).card < k) (hi : k ≤ joinMax U X) :
    ∃ E, Orients U E ∧ score E = k := by
  obtain ⟨C, path, sub, num⟩ := alternating_path U X join (by omega)
  rw [min_eq_right big.le] at num
  apply path_band U D o X C join path (by omega) _ hi
  rw [pathScore, sdiff_eq_empty_iff_subset.mpr sub, cap_empty U D o]
  have := card_inter_add_card_sdiff X C
  omega

end GPInterval
