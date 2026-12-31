import GPSplitDefs
import GPModuleHigh

/-!
# A split with one or two contacts on the path side

With one contact the representative is an added leaf. Reverse every
arc when needed to make it a sink, then project the score to the path
side. With at least two contacts a pair can always be selected together
with the sink.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [Fintype V] {U : Arcs V}

private theorem split_reverse (D : Arcs V) : score (Bip.rev D) = score D := by
  have le (E : Arcs V) : score E ≤ score (Bip.rev E) := by
    obtain ⟨S, gen, size⟩ := score_max E
    exact size.symm.trans_le (score_bound _ _ (Bip.general_rev gen))
  exact le_antisymm (le (Bip.rev D)) (le D)

/-- A leaf has only one incident edge, so an orientation of a given
score can always be chosen with the leaf as a sink. -/
private theorem split_leaf_sink (sym : ∀ x y, U x y ↔ U y x) {z c : V}
    (zc : U z c) (only : ∀ x, U z x → x = c) {v : ℕ}
    (has : ∃ D, Orients U D ∧ score D = v) :
    ∃ D, Orients U D ∧ (∀ x, ¬ D z x) ∧ score D = v := by
  obtain ⟨D, o, size⟩ := has
  rcases (o z c).2.2 zc with out | into
  · refine ⟨Bip.rev D, Bip.orients_rev sym o, ?_, (split_reverse D).trans size⟩
    intro x xz
    have eq := only x ((sym _ _).mpr ((o x z).1 xz))
    exact (o z c).2.1 out (eq ▸ (show D x z from xz))
  refine ⟨D, o, ?_, size⟩
  intro x zx
  have eq := only x ((o z x).1 zx)
  exact (o c z).2.1 into (eq ▸ zx)

variable [DecidableEq V] {A B : Finset V} {a b : V}

/-- For a unique contact, the score on B with a sink adjoined takes
every value from three through the capacity of B. -/
theorem split_leaf (cut : SplitCut U A B a b) (other : HasPath U B)
    (leaf : ∀ y ∈ B, U y a → y = b) (v : ℕ) (lo : 3 ≤ v) (hi : v ≤ cap U B) :
    ∃ E, Orients U E ∧ max (scoreOn E B) (sinkScore U E B a + 1) = v := by
  have out := disjoint_left.mp cut.dis cut.ha
  let H := insert a B
  let W : Arcs ↥H := fun x y => U x y
  let z : ↥H := ⟨a,mem_insert_self ..⟩
  let c : ↥H := ⟨b,mem_insert_of_mem cut.hb⟩
  let Q : Finset ↥H := univ \ {z}
  have sub : B ⊆ H := subset_insert _ _
  have mem (x : ↥H) : x ∈ Q ↔ (x : V) ∈ B := by
    simp only [Q, mem_sdiff, mem_univ, true_and, mem_singleton, Subtype.ext_iff, z]
    exact ⟨fun h => (mem_insert.mp x.2).resolve_left h, fun h => ne_of_mem_of_not_mem h out⟩
  have count : Q.card = B.card := by
    rw [show Q = _ from sdiff_singleton_eq_erase _ _, card_erase_of_mem (mem_univ _),
      card_univ, Fintype.card_coe, show H = insert a B from rfl, card_insert_of_notMem out]
    omega
  have path : HasPath W Q := by
    obtain ⟨r, ord⟩ := other
    exact ⟨fun x => r x, (outer_order mem sub count fun _ => rfl).mpr ord⟩
  have adj : W z c := cut.ab
  have only (x : ↥H) (zx : W z x) : x = c := by
    have xa : (x : V) ≠ a := by
      intro eq
      have ax : U a x := zx
      rw [eq] at ax
      exact cut.loopless a ax
    exact Subtype.ext (leaf x ((mem_insert.mp x.2).resolve_left xa) ((cut.sym a x).mp zx))
  obtain ⟨F, f⟩ := simple_orientation U cut.sym cut.loopless
  obtain ⟨S, _, sb, o, tr, size⟩ := cap_attained U F f B
  have upper : v ≤ cap W univ :=
    hi.trans ((size.symm.trans_le (trans_bound o (sb.trans sub) tr)).trans (induced_capacity f H))
  have sym (x y) : W x y ↔ W y x := cut.sym x y
  obtain ⟨D, d, sink, eq⟩ := split_leaf_sink sym adj only
    (omitted_leaf_band W sym (fun x => cut.loopless x) z c adj only path v lo upper)
  obtain ⟨E, e, agree⟩ := extend_sink cut.sym cut.loopless (A := B) (z := a) d sink
  have same : (fun x y : ↥H => sideWithSink U E B a x y) = D :=
    funext fun x => funext fun y => propext (agree x y)
  exact ⟨E, e, (module_sink_subtype U E out).symm.trans ((congrArg score same).trans eq)⟩

/-- Two contacts can be selected with the sink in every orientation.
Each has a direct arc to it, and no path leaves it. -/
theorem split_contacts (cut : SplitCut U A B a b) (many : ¬ ∀ y ∈ B, U y a → y = b)
    (D : Arcs V) : 2 ≤ sinkScore U D B a := by
  push Not at many
  obtain ⟨c, hc, ca, ne⟩ := many
  have out := disjoint_left.mp cut.dis cut.ha
  have sub : ({c,b} : Finset V) ⊆ B := insert_subset hc (singleton_subset_iff.mpr cut.hb)
  have edge (x) (hx : x ∈ ({c,b} : Finset V)) : U x a := by
    rcases mem_insert.mp hx with rfl | h
    · exact ca
    rw [mem_singleton.mp h]
    exact (cut.sym _ _).mp cut.ab
  have start {x y n} (hx : x ∈ insert a ({c,b} : Finset V)) (xy : x ≠ y)
      (g : Two.Geo (sideWithSink U D B a) x y n) : x ∈ ({c,b} : Finset V) := by
    cases n with
    | zero => exact (xy g.1).elim
    | succ n =>
      obtain ⟨_, arc, _⟩ := Two.geo_front g
      have xb := arc.elim (fun h => h.2.1) (fun h => h.1)
      exact (mem_insert.mp hx).resolve_left (ne_of_mem_of_not_mem xb out)
  rw [← card_pair ne]
  apply sinkScore_bound _ _ _ _ _ sub
  intro x hx y hy z hz xy yz xz bt
  obtain ⟨i, j, p, q, best⟩ := Two.geo_between bt
  have xs := start hx xy p
  have ys := start hy yz q
  rcases mem_insert.mp hz with rfl | zs
  · have := Two.geo_pos p xy
    have := Two.geo_pos q yz
    exact best.2 1 (by omega) ⟨_, .inr ⟨sub xs, rfl, edge x xs⟩, rfl⟩
  exact card_le_two.not_gt (two_lt_card_iff.mpr ⟨x,y,z,xs,ys,zs,xy,xz,yz⟩)

/-- With two contacts, the path orientation of score two on B also
has compatible score two. -/
theorem split_four_pair (cut : SplitCut U A B a b) (other : HasPath U B)
    (many : ¬ ∀ y ∈ B, U y a → y = b) :
    ∃ E, Orients U E ∧ scoreOn E B = 2 ∧ sinkScore U E B a = 2 := by
  have out := disjoint_left.mp cut.dis cut.ha
  obtain ⟨D, _, eq⟩ := module_capacity cut.sym cut.loopless B
  have hi := (split_contacts cut many D).trans ((sinkScore_le U D out).trans_eq eq)
  obtain ⟨E, e, two⟩ := module_induced cut.sym cut.loopless other 2 le_rfl hi
  exact ⟨E, e, two, le_antisymm ((sinkScore_le U E out).trans_eq two) (split_contacts cut many E)⟩

end GPInterval.Rank.Pair.Top
