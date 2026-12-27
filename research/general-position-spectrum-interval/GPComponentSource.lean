import GPComponentDefs
import GPPairUpper

/-!
# Combining orientations on components with outward boundaries

Keep the prescribed arcs on each component. Walks ending in that
component stay inside it. This both bounds a general position set
and allows independent choices of vertices on distinct components.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} {U D E F : Arcs V} {X Y S T : Finset V} {p : V}

/-- E agrees with D on X and has no arc into X from its complement. -/
def SourcePiece (D E : Arcs V) (X : Finset V) : Prop :=
  ∀ u v, v ∈ X → (E u v ↔ u ∈ X ∧ D u v)

/-- Install D on X, keeping F off X and directing the boundary outward. -/
theorem add_source (sym : ∀ u v, U u v ↔ U v u)
    (o : Orients U D) (f : Orients U F) (X : Finset V) :
    ∃ E, Orients U E ∧ SourcePiece D E X ∧
      (∀ u v, u ∉ X → v ∉ X → (E u v ↔ F u v)) := by
  classical
  let E : Arcs V := fun u v =>
    if u ∈ X then if v ∈ X then D u v else U u v else v ∉ X ∧ F u v
  refine ⟨E, ?_, ?_, ?_⟩
  · intro u v
    by_cases hu : u ∈ X
    · by_cases hv : v ∈ X
      · simpa only [E, ite_eq_left hu, ite_eq_left hv] using o u v
      simp [E, hu, hv]
    by_cases hv : v ∈ X
    · simp [E, hu, hv, sym u v]
    simpa [E, hu, hv] using f u v
  · intro u v hv
    by_cases hu : u ∈ X <;> simp [E, hu, hv]
  intro u v hu hv
  simp [E, hu, hv]

/-- Changing the orientation on a separate component preserves X. -/
theorem SourcePiece.preserve (piece : SourcePiece D F X) (oe : Orients U E)
    (dis : Disjoint X Y) (sep : ∀ x ∈ X, ∀ y ∈ Y, ¬ U x y)
    (sym : ∀ u v, U u v ↔ U v u) (same : ∀ u v, u ∉ Y → v ∉ Y → (E u v ↔ F u v)) :
    SourcePiece D E X := by
  intro u v hv
  by_cases hu : u ∈ Y
  · exact iff_of_false (fun e => sep _ hv _ hu ((sym _ _).mp ((oe _ _).1 e)))
      (fun h => disjoint_right.mp dis hu h.1)
  exact (same _ _ hu (disjoint_left.mp dis hv)).trans (piece _ _ hv)

private theorem SourcePiece.inside (piece : SourcePiece D E X) {a b : V} {n : ℕ}
    (hb : b ∈ X) (w : Walk E n a b) : a ∈ X ∧ Walk (restricted D X) n a b := by
  induction n generalizing a with
  | zero =>
    obtain rfl : a = b := w
    exact ⟨hb, rfl⟩
  | succ n ih =>
    obtain ⟨c, e, tail⟩ := w
    obtain ⟨hc, walk⟩ := ih tail
    obtain ⟨ha, edge⟩ := (piece _ _ hc).mp e
    exact ⟨ha, c, ⟨edge, ha, hc⟩, walk⟩

theorem SourcePiece.separate (piece : SourcePiece D E X) (dis : Disjoint X Y)
    (v) (vx : v ∈ X) (u) (uy : u ∈ Y) (n) : ¬ Walk E n u v :=
  fun w => disjoint_right.mp dis uy (piece.inside vx w).1

private theorem SourcePiece.lift (piece : SourcePiece D E X) {a b : V} {n : ℕ}
    (w : Walk (restricted D X) n a b) : Walk E n a b :=
  lift_walk (fun _ _ e => (piece _ _ e.2.2).mpr ⟨e.2.1, e.1⟩) w

variable [DecidableEq V]

private theorem SourcePiece.restrict (piece : SourcePiece D E X) (g : General E S) :
    General (restricted D X) (S ∩ X) := by
  rintro a ha b hb c hc ab bc ac ⟨i, j, left, right, short⟩
  exact g a (mem_inter.mp ha).1 b (mem_inter.mp hb).1 c (mem_inter.mp hc).1 ab bc ac
    ⟨i, j, piece.lift left, piece.lift right,
      fun k hk w => short k hk (piece.inside (mem_inter.mp hc).2 w).2⟩

theorem SourcePiece.bound (piece : SourcePiece D E X) (g : General E S) :
    (S ∩ X).card ≤ scoreOn D X :=
  scoreOn_bound D X _ inter_subset_right (piece.restrict g)

/-- Selecting p precludes a largest selection in its designated piece.
The two arcs through a selected neighbour would require a missing shortcut. -/
theorem SourcePiece.loss (piece : SourcePiece D E X) (oe : Orients U E)
    (hp : p ∉ X) (loss : Loss U D p X) (g : General E S) (ps : p ∈ S) :
    (S ∩ X).card < scoreOn D X := by
  refine (piece.bound g).lt_of_ne ?_
  intro eq
  obtain ⟨d, hd, a, ha, no, yes, da⟩ :=
    loss _ inter_subset_right (piece.restrict g) eq
  have ax := (mem_inter.mp ha).2
  have edge := (piece _ _ ax).mpr ⟨(mem_inter.mp hd).2, da⟩
  have ap := ((oe _ _).2.2 yes).resolve_right (fun e => hp ((piece _ _ ax).mp e).1)
  exact no ((oe _ _).1 (general_transitive oe g _ (mem_inter.mp hd).1
    _ (mem_inter.mp ha).1 _ ps edge ap))

omit [DecidableEq V] in
theorem SourcePiece.realize (piece : SourcePiece D E X) :
    ∃ S ⊆ X, General E S ∧ S.card = scoreOn D X := by
  obtain ⟨S, sub, g, size⟩ := scoreOn_max D X
  refine ⟨S, sub, ?_, size⟩
  rintro a ha b hb c hc ab bc ac ⟨i, j, left, right, short⟩
  exact g a ha b hb c hc ab bc ac
    ⟨i, j, (piece.inside (sub hb) left).2, (piece.inside (sub hc) right).2,
      fun k hk w => short k hk (piece.lift w)⟩

/-- A path joining selected vertices cannot cross between the pieces. -/
theorem SourcePiece.union (piece : SourcePiece D E X)
    (sub : S ⊆ X) (g : General E S) (h : General E T)
    (outside : ∀ v ∈ T, ∀ u ∈ X, ∀ n, ¬ Walk E n u v) : General E (S ∪ T) := by
  have stay {a b : V} {n : ℕ} (ha : a ∈ S ∪ T) (hb : b ∈ S) (w : Walk E n a b) : a ∈ S := by
    have ax := (piece.inside (sub hb) w).1
    exact (mem_union.mp ha).resolve_right fun at' => outside _ at' _ ax 0 rfl
  have out {a b : V} {n : ℕ} (ha : a ∈ S ∪ T) (hb : b ∈ T) (w : Walk E n a b) : a ∈ T :=
    (mem_union.mp ha).resolve_left fun hs => outside _ hb _ (sub hs) _ w
  rintro a ha b hb c hc ab bc ac ⟨i, j, left, right, short⟩
  rcases mem_union.mp hc with cs | ct
  · have bs := stay hb cs right
    exact g _ (stay ha bs left) _ bs _ cs ab bc ac ⟨i, j, left, right, short⟩
  have bt := out hb ct right
  exact h _ (out ha bt left) _ bt _ ct ab bc ac ⟨i, j, left, right, short⟩

omit [DecidableEq V] in
/-- Inside a transitive set every nontrivial walk has a direct shortcut. -/
theorem transitive_score (tr : TransitiveOn D X) : scoreOn D X = X.card := by
  obtain ⟨S, sub, _, size⟩ := scoreOn_max D X
  refine le_antisymm (size.symm.trans_le (card_le_card sub))
    (scoreOn_bound _ _ _ (Subset.refl _) ?_)
  have direct {a b : V} {n : ℕ} (w : Walk (restricted D X) n a b) :
      a = b ∨ restricted D X a b := by
    induction n generalizing a with
    | zero => exact .inl w
    | succ n ih =>
      obtain ⟨v, e, tail⟩ := w
      rcases ih tail with rfl | f
      · exact .inr e
      exact .inr ⟨tr _ e.2.1 _ e.2.2 _ f.2.2 e.1 f.1, e.2.1, f.2.2⟩
  rintro a ha b hb c hc ab bc _ ⟨i, j, left, right, short⟩
  have ni : i ≠ 0 := by rintro rfl; exact ab left
  have nj : j ≠ 0 := by rintro rfl; exact bc right
  have edge := tr _ ha _ hb _ hc ((direct left).resolve_left ab).1 ((direct right).resolve_left bc).1
  exact short 1 (by omega) ⟨c, ⟨edge, ha, hc⟩, rfl⟩

end GPInterval.Rank.Pair
