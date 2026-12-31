import GPSplitDefs

/-!
# Transitive capacity at a split boundary

In the orientation used with a sink a, the contacts with a precede
the noncontacts. A transitive set respecting that order stays transitive
on adjoining the sink. The second side is reversed when gluing the split.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} {U D E : Arcs V} {A B S T : Finset V} {a b : V}

/-- The vertices of B with no edge to the representative a. -/
noncomputable def splitShadow (U : Arcs V) (B : Finset V) (a : V) : Finset V := by
  classical
  exact B.filter fun x => ¬ U x a

/-- Maximum transitive size subject to the contacts coming first. -/
noncomputable def boundaryCap (U : Arcs V) (B : Finset V) (a : V) : ℕ := by
  classical
  exact (B.powerset.filter fun S => ∃ D, Orients U D ∧ TransitiveOn D S ∧
    ∀ x ∈ S, ∀ y ∈ S, D x y → U y a → U x a).sup Finset.card

private theorem boundary_bound (o : Orients U D) (sub : S ⊆ B) (tr : TransitiveOn D S)
    (first : ∀ x ∈ S, ∀ y ∈ S, D x y → U y a → U x a) :
    S.card ≤ boundaryCap U B a := by
  classical
  unfold boundaryCap
  exact Finset.le_sup (mem_filter.mpr ⟨mem_powerset.mpr sub, D, o, tr, first⟩)

private theorem selected_transitive (o : Orients U E) (sub : S ⊆ B)
    (g : General (restricted E B) S) : TransitiveOn E S := by
  have orient : Orients (restricted U B) (restricted E B) := by
    intro x y
    refine ⟨fun h => ⟨(o x y).1 h.1, h.2⟩, fun h k => (o x y).2.1 h.1 k.1, ?_⟩
    rintro ⟨xy, hx, hy⟩
    exact ((o x y).2.2 xy).imp (fun e => ⟨e, hx, hy⟩) (fun e => ⟨e, hy, hx⟩)
  intro x hx y hy z hz xy yz
  exact (general_transitive orient g x hx y hy z hz
    ⟨xy, sub hx, sub hy⟩ ⟨yz, sub hy, sub hz⟩).1

/-- Choose a maximizing set away from the contacts when doing so costs nothing. -/
private theorem boundary_witness (o : Orients U D) (B : Finset V) (a : V) :
    ∃ (S : Finset V) (E : Arcs V), S ⊆ B ∧ Orients U E ∧ TransitiveOn E S ∧
      (∀ x ∈ S, ∀ y ∈ S, E x y → U y a → U x a) ∧ S.card = boundaryCap U B a ∧
      (cap U (splitShadow U B a) = boundaryCap U B a → ∀ x ∈ S, ¬ U x a) := by
  classical
  by_cases eq : cap U (splitShadow U B a) = boundaryCap U B a
  · obtain ⟨S, E, sub, e, tr, size⟩ := cap_attained U D o (splitShadow U B a)
    have no (x) (hx : x ∈ S) : ¬ U x a := (mem_filter.mp (sub hx)).2
    exact ⟨S, E, fun _ h => (mem_filter.mp (sub h)).1, e, tr,
      fun _ _ y hy _ ya => (no y hy ya).elim, size.trans eq, fun _ => no⟩
  have ne : (B.powerset.filter fun S => ∃ E, Orients U E ∧ TransitiveOn E S ∧
      ∀ x ∈ S, ∀ y ∈ S, E x y → U y a → U x a).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), D, o, by simp [TransitiveOn]⟩⟩
  obtain ⟨S, hS, size⟩ := exists_mem_eq_sup _ ne card
  obtain ⟨sub, E, e, tr, first⟩ := mem_filter.mp hS
  exact ⟨S, E, mem_powerset.mp sub, e, tr, first, size.symm, fun h => (eq h).elim⟩

/-- A walk between vertices of a transitive level cannot leave that level. -/
private theorem level_shortcut (k : V → ℕ) (level : ∀ x, k x = 1 ↔ x ∈ T)
    (step : ∀ x y, E x y → k y ≤ k x) (tr : TransitiveOn E T)
    {x y : V} (hx : x ∈ T) (hy : y ∈ T) {n : ℕ} (w : Walk E n x y) :
    x = y ∨ E x y := by
  have monotone {u : V} {l : ℕ} (p : Walk E l u y) : k y ≤ k u := by
    induction l generalizing u with
    | zero => exact le_of_eq (congrArg k (show u = y from p).symm)
    | succ l ih =>
      obtain ⟨v, uv, tail⟩ := p
      exact (ih tail).trans (step _ _ uv)
  induction n generalizing x with
  | zero => exact .inl w
  | succ n ih =>
    obtain ⟨v, xv, tail⟩ := w
    have hv := (level v).mp (le_antisymm
      ((step x v xv).trans_eq ((level x).mpr hx))
      (((level y).mpr hy).symm.trans_le (monotone tail)))
    rcases ih hv tail with rfl | vy
    · exact .inr xv
    exact .inr (tr x hx v hv y hy xv vy)

variable [Fintype V] [DecidableEq V]

theorem boundary_bounds (cut : SplitCut U A B a b) :
    cap U (splitShadow U B a) ≤ boundaryCap U B a ∧ boundaryCap U B a ≤ cap U B := by
  classical
  obtain ⟨E, o⟩ := simple_orientation U cut.sym cut.loopless
  obtain ⟨S, F, sub, f, tr, size⟩ := cap_attained U E o (splitShadow U B a)
  constructor
  · rw [← size]
    exact boundary_bound f (fun _ h => (mem_filter.mp (sub h)).1) tr
      (fun _ _ _ hy _ ya => ((mem_filter.mp (sub hy)).2 ya).elim)
  obtain ⟨T, D, sb, d, td, _, count, _⟩ := boundary_witness o B a
  exact count.symm.trans_le (trans_bound d sb td)

/-- A selected arc into a contact forces its tail to be a contact,
by the two-step path ending at the selected sink. -/
theorem boundary_score (cut : SplitCut U A B a b) (o : Orients U E) :
    sinkScore U E B a ≤ boundaryCap U B a ∧
    awayScore U E B a ≤ cap U (splitShadow U B a) := by
  classical
  have out := disjoint_left.mp cut.dis cut.ha
  constructor
  · obtain ⟨S, sub, g, size⟩ := sinkScore_max U E B a
    have inner : General (restricted E B) S := (module_sink_general out sub).mp
      (fun x hx y hy z hz =>
        g x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) z (mem_insert_of_mem hz))
    rw [← size]
    refine boundary_bound o sub (selected_transitive o sub inner) ?_
    intro x hx y hy xy ya
    have xa : x ≠ a := fun eq => out (eq ▸ sub hx)
    have ne : y ≠ a := fun eq => out (eq ▸ sub hy)
    by_contra no
    apply g x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) a (mem_insert_self ..)
      (fun eq => cut.loopless y (eq ▸ (o x y).1 xy)) ne xa
    refine ⟨1, 1, ⟨y, .inl ⟨xy, sub hx, sub hy⟩, rfl⟩, ⟨a, .inr ⟨sub hy, rfl, ya⟩, rfl⟩, ?_⟩
    intro k hk w
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · exact xa w
    obtain ⟨z, xz, za⟩ := w
    exact xz.elim (fun h => out ((show z = a from za) ▸ h.2.2)) (fun h => no h.2.2)
  obtain ⟨S, sub, g, away, size⟩ := awayScore_max U E B a
  rw [← size]
  exact trans_bound o (fun x hx => mem_filter.mpr
    ⟨sub hx, fun xa => away x hx 1 ⟨a, .inr ⟨sub hx, rfl, xa⟩, rfl⟩⟩)
    (selected_transitive o sub g)

/-- On a union of cliques the contact order costs no capacity. -/
theorem boundary_cluster (cut : SplitCut U A B a b) (lt : boundaryCap U B a < cap U B) :
    ContainsP3 U B := by
  classical
  by_contra no
  obtain ⟨E, o, key, chain⟩ :=
    key_order cut.sym cut.loopless (fun x => if U x a then 1 else 0)
  obtain ⟨T, _, tb, _, _, size⟩ := cap_attained U E o B
  apply lt.not_ge
  rw [← size]
  refine (card_le_card tb).trans (boundary_bound o (Subset.refl B) ?_ ?_)
  · intro x hx y hy z hz xy yz
    obtain ⟨ne, shortcut⟩ := chain x y z xy yz
    exact shortcut (by_contra fun gap =>
      no ⟨x, hx, y, hy, z, hz, (o x y).1 xy, (o y z).1 yz, ne, gap⟩)
  intro x _ y _ xy ya
  by_contra xa
  simpa [xa, ya] using key x y xy

/-- Give the witness and sink level one, the other contacts level two
and all remaining vertices level zero. Keep the witness orientation
within its level. All walks then have nonincreasing levels. -/
private theorem boundary_extension (cut : SplitCut U A B a b) (sub : S ⊆ B)
    (o : Orients U D) (tr : TransitiveOn D S)
    (first : ∀ x ∈ S, ∀ y ∈ S, D x y → U y a → U x a) :
    ∃ E, Orients U E ∧ scoreOn E B ≤ boundaryCap U B a ∧
      General (sideWithSink U E B a) (insert a S) ∧
      ((∀ x ∈ S, ¬ U x a) → Away U E B a S) := by
  classical
  have out := disjoint_left.mp cut.dis cut.ha
  let k (x : V) : ℕ := if x ∈ insert a S then 1 else if U x a then 2 else 0
  have level (x) : k x = 1 ↔ x ∈ insert a S := by
    unfold k
    split
    · next h => exact ⟨fun _ => h, fun _ => rfl⟩
    · next h => exact iff_of_false (by split <;> decide) h
  obtain ⟨F, f, step, _⟩ := key_order cut.sym cut.loopless k
  let E : Arcs V := fun x y => if x ∈ S ∧ y ∈ S then D x y else F x y
  have e : Orients U E := by
    intro x y
    by_cases h : x ∈ S ∧ y ∈ S
    · simpa [E, h.1, h.2] using o x y
    have back : ¬ (y ∈ S ∧ x ∈ S) := fun k => h k.symm
    simpa [E, h, back] using f x y
  have pred (x) (hx : x ∈ B) (y) (hy : y ∈ B) (xy : E x y) (ya : U y a) : U x a := by
    by_cases both : x ∈ S ∧ y ∈ S
    · exact first x both.1 y both.2 (by simpa only [E, ite_eq_left both] using xy) ya
    have le := step x y (by simpa only [E, ite_eq_right both] using xy)
    have nx : x ≠ a := fun eq => out (eq ▸ hx)
    have ny : y ≠ a := fun eq => out (eq ▸ hy)
    by_contra xa
    by_cases xs : x ∈ S <;> by_cases ys : y ∈ S <;>
      simp [k, nx, ny, xs, ys, xa, ya] at le both
  have small : scoreOn E B ≤ boundaryCap U B a := by
    obtain ⟨T, tb, g, size⟩ := scoreOn_max E B
    rw [← size]
    exact boundary_bound e tb (selected_transitive e tb g) (fun x hx y hy => pred x (tb hx) y (tb hy))
  have down (x y) (xy : sideWithSink U E B a x y) : k y ≤ k x := by
    rcases xy with ⟨xy, _, _⟩ | ⟨_, rfl, xa⟩
    · by_cases both : x ∈ S ∧ y ∈ S
      · rw [(level x).mpr (mem_insert_of_mem both.1), (level y).mpr (mem_insert_of_mem both.2)]
      exact step x y (by simpa only [E, ite_eq_right both] using xy)
    rw [(level _).mpr (mem_insert_self ..)]
    simp [k, xa]
    split <;> decide
  have trans : TransitiveOn (sideWithSink U E B a) (insert a S) := by
    intro x hx y hy z hz xy yz
    have yb : y ∈ B := yz.elim (fun h => h.2.1) And.left
    have edge := xy.resolve_right (fun h => out (h.2.1 ▸ yb))
    have xs := (mem_insert.mp hx).resolve_left (fun eq => out (eq ▸ edge.2.1))
    have ys := (mem_insert.mp hy).resolve_left (fun eq => out (eq ▸ yb))
    rcases yz with ⟨yz, _, zb⟩ | ⟨_, rfl, ya⟩
    · have zs := (mem_insert.mp hz).resolve_left (fun eq => out (eq ▸ zb))
      refine .inl ⟨?_, sub xs, zb⟩
      have xy := edge.1
      simp only [E, xs, ys, zs, and_self, ite_true] at xy yz ⊢
      exact tr x xs y ys z zs xy yz
    exact .inr ⟨sub xs, rfl, pred x (sub xs) y yb edge.1 ya⟩
  refine ⟨E, e, small, ?_, ?_⟩
  · rintro x hx y _ z hz xy yz xz ⟨i, j, left, right, short⟩
    have pi : i ≠ 0 := by rintro rfl; exact xy left
    have pj : j ≠ 0 := by rintro rfl; exact yz right
    have edge := (level_shortcut k level down trans hx hz (Two.append left right)).resolve_left xz
    exact short 1 (by omega) ⟨z, edge, rfl⟩
  intro no x hx n w
  have xa : x ≠ a := fun eq => out (eq ▸ sub hx)
  have edge := (level_shortcut k level down trans (mem_insert_of_mem hx)
    (mem_insert_self ..) w).resolve_left xa
  exact edge.elim (fun h => out h.2.2) (fun h => no x hx h.2.2)

/-- The ordinary and compatible scores both attain the boundary
capacity. When the shadow has that capacity, the same orientation
even has an optimal selection unable to reach the sink. -/
theorem boundary_realize (cut : SplitCut U A B a b) :
    ∃ E, Orients U E ∧ scoreOn E B = boundaryCap U B a ∧
      sinkScore U E B a = boundaryCap U B a ∧
      (cap U (splitShadow U B a) = boundaryCap U B a → awayScore U E B a = boundaryCap U B a) := by
  obtain ⟨F, f⟩ := simple_orientation U cut.sym cut.loopless
  obtain ⟨S, D, sub, o, tr, first, size, no⟩ := boundary_witness f B a
  obtain ⟨E, e, small, g, away⟩ := boundary_extension cut sub o tr first
  have out := disjoint_left.mp cut.dis cut.ha
  have large := size.symm.trans_le (sinkScore_bound U E B a S sub g)
  have le := sinkScore_le U E out
  refine ⟨E, e, le_antisymm small (large.trans le), le_antisymm (le.trans small) large, ?_⟩
  intro eq
  have inner := (module_sink_general (U := U) (D := E) out sub).mp
    (fun x hx y hy z hz =>
      g x (mem_insert_of_mem hx) y (mem_insert_of_mem hy) z (mem_insert_of_mem hz))
  exact le_antisymm ((boundary_score cut e).2.trans_eq eq)
    (size.symm.trans_le (awayScore_bound U E B a S sub inner (away (no eq))))

end GPInterval.Rank.Pair.Top
