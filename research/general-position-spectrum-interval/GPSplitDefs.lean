import GPModuleMiddle

/-!
# A split with a distinguished crossing edge

The crossing edges form a complete bipartite graph on the contacts.
A fixed crossing edge a b identifies both contact sets. An orientation
on either side is recorded with its representative as a possible sink.
The second side will be reversed when assembling the two orientations.
-/

namespace GPInterval.Rank.Pair.Top
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

structure SplitCut (U : Arcs V) (A B : Finset V) (a b : V) : Prop where
  sym : ∀ u v, U u v ↔ U v u
  loopless : ∀ u, ¬ U u u
  cover : A ∪ B = univ
  dis : Disjoint A B
  ha : a ∈ A
  hb : b ∈ B
  ab : U a b
  cross : ∀ x ∈ A, ∀ y ∈ B, U x y ↔ U x b ∧ U y a

variable {U D : Arcs V} {A B S : Finset V} {a b : V}

theorem SplitCut.swap (cut : SplitCut U A B a b) : SplitCut U B A b a := by
  refine ⟨cut.sym,cut.loopless,(union_comm ..).trans cut.cover,cut.dis.symm,cut.hb,cut.ha,
    (cut.sym _ _).mp cut.ab,?_⟩
  intro y hy x hx
  exact (cut.sym y x).trans ((cut.cross x hx y hy).trans and_comm)

omit [Fintype V] [DecidableEq V] in
/-- None of these vertices can reach the extra sink. -/
def Away (U D : Arcs V) (A : Finset V) (b : V) (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ n, ¬ Walk (sideWithSink U D A b) n x b

/-- Maximum number of selections in A that cannot reach a contact. -/
noncomputable def awayScore (U D : Arcs V) (A : Finset V) (b : V) : ℕ := by
  classical
  exact (A.powerset.filter fun S =>
    General (restricted D A) S ∧ Away U D A b S).sup Finset.card

omit [Fintype V] [DecidableEq V] in
theorem awayScore_max (U D : Arcs V) (A : Finset V) (b : V) :
    ∃ S ⊆ A, General (restricted D A) S ∧ Away U D A b S ∧ S.card = awayScore U D A b := by
  classical
  have ne : (A.powerset.filter fun S =>
      General (restricted D A) S ∧ Away U D A b S).Nonempty :=
    ⟨∅, mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [General,Away]⟩⟩
  obtain ⟨S, hs, size⟩ := exists_mem_eq_sup _ ne card
  obtain ⟨sub,g,no⟩ := mem_filter.mp hs
  exact ⟨S, mem_powerset.mp sub,g,no,size.symm⟩

omit [Fintype V] [DecidableEq V] in
theorem awayScore_bound (U D : Arcs V) (A : Finset V) (b : V) (S : Finset V) (sub : S ⊆ A)
    (g : General (restricted D A) S) (no : Away U D A b S) : S.card ≤ awayScore U D A b := by
  classical
  unfold awayScore
  exact Finset.le_sup (mem_filter.mpr ⟨mem_powerset.mpr sub,g,no⟩)

omit [Fintype V] in
/-- If the chosen vertices cannot reach the sink, adjoining it imposes
no additional shortest-path constraint. -/
theorem awayScore_le (U D : Arcs V) (out : b ∉ A) :
    awayScore U D A b ≤ sinkScore U D A b := by
  obtain ⟨S,sub,g,no,size⟩ := awayScore_max U D A b
  rw [← size]
  apply sinkScore_bound _ _ _ _ _ sub
  rintro x hx y hy z hz xy yz xz ⟨i,j,p,q,short⟩
  have xs : x ∈ S := by
    refine (mem_insert.mp hx).resolve_left ?_
    rintro rfl
    cases i with
    | zero => exact xy p
    | succ _ =>
      obtain ⟨_,e,_⟩ := p
      exact e.elim (fun h => out h.2.1) (fun h => out h.1)
  have ys : y ∈ S := (mem_insert.mp hy).resolve_left fun eq => no _ xs i (eq ▸ p)
  have zs : z ∈ S := (mem_insert.mp hz).resolve_left fun eq => no _ ys j (eq ▸ q)
  exact (module_sink_general (U := U) out sub).mpr g x xs y ys z zs xy yz xz ⟨i,j,p,q,short⟩

end GPInterval.Rank.Pair.Top

/-!
## Walks across a uniformly directed split

A walk from A to B uses exactly one crossing edge. Separate its two
ends, replacing each contact on the opposite side by the designated
sink and reversing the B part. The two lengths then add up to one more
than the original length. Conversely any two such walks can be joined,
since all pairs of opposite contacts are adjacent.
-/

namespace GPInterval.Rank.Pair.Top
open Finset Two

variable {V : Type*} {U D E : Arcs V} {A B : Finset V}
    {a b x y : V} {n i j : ℕ}

theorem split_turn (walk : Walk D n x y) : Walk (Bip.rev D) n y x := by
  induction n generalizing x with
  | zero => exact (show x = y from walk).symm
  | succ n ih =>
    obtain ⟨v, e, tail⟩ := walk
    exact append (ih tail) (show Walk (Bip.rev D) 1 v x from ⟨x, e, rfl⟩)

/-- If every arc ending in A belongs to the induced orientation, then
the same holds for every walk ending in A. -/
private theorem confines (step : ∀ u v, v ∈ A → E u v → restricted D A u v)
    (hy : y ∈ A) (walk : Walk E n x y) :
    x ∈ A ∧ Walk (restricted D A) n x y := by
  induction n generalizing x with
  | zero => exact ⟨(show x = y from walk).symm ▸ hy, walk⟩
  | succ n ih =>
    obtain ⟨v, edge, tail⟩ := walk
    obtain ⟨hv, rest⟩ := ih tail
    have e := step x v hv edge
    exact ⟨e.2.1, v, e, rest⟩

variable [Fintype V] [DecidableEq V] (cut : SplitCut U A B a b)
    (o : Orients U D) (into : ∀ u ∈ A, ∀ v ∈ B, U u v → D u v)
include cut

theorem split_sink_inside (D : Arcs V) (_hx : x ∈ A) (hy : y ∈ A) :
    Walk (sideWithSink U D A b) n x y ↔ Walk (restricted D A) n x y := by
  refine ⟨fun p => (confines ?_ hy p).2, lift_walk (fun _ _ e => .inl e)⟩
  rintro u v hv (e | ⟨_, rfl, _⟩)
  · exact e
  exact (disjoint_left.mp cut.dis hv cut.hb).elim

include into

theorem split_rev : ∀ v ∈ B, ∀ u ∈ A, U v u → Bip.rev D v u :=
  fun v hv u hu e => into u hu v hv ((cut.sym v u).mp e)

include o

private theorem split_stays (hy : y ∈ A) (walk : Walk D n x y) :
    x ∈ A ∧ Walk (restricted D A) n x y := by
  refine confines ?_ hy walk
  intro u v hv e
  refine ⟨e, ?_, hv⟩
  refine (mem_union.mp (cut.cover.symm ▸ mem_univ u : u ∈ A ∪ B)).resolve_right fun hu => ?_
  exact (o u v).2.1 e (split_rev cut into u hu v hv ((o u v).1 e))

theorem split_inside (_hx : x ∈ A) (hy : y ∈ A) :
    Walk D n x y ↔ Walk (restricted D A) n x y :=
  ⟨fun p => (split_stays cut o into hy p).2, lift_walk fun _ _ e => e.1⟩

theorem split_block (hy : y ∈ B) (hx : x ∈ A) : ¬ Walk D n y x :=
  fun p => disjoint_left.mp cut.dis (split_stays cut o into hx p).1 hy

/-- Decompose a mixed walk into two walks to the designated sinks. -/
theorem split_walk (hx : x ∈ A) (hy : y ∈ B) (walk : Walk D n x y) :
    ∃ i j, Walk (sideWithSink U D A b) i x b ∧
      Walk (sideWithSink U (Bip.rev D) B a) j y a ∧ n + 1 = i + j := by
  induction n generalizing x with
  | zero => exact (disjoint_left.mp cut.dis ((show x = y from walk) ▸ hx) hy).elim
  | succ n ih =>
    obtain ⟨v, e, tail⟩ := walk
    rcases mem_union.mp (cut.cover.symm ▸ mem_univ v : v ∈ A ∪ B) with hv | hv
    · obtain ⟨i, j, p, q, eq⟩ := ih hv tail
      exact ⟨i + 1, j, ⟨v, .inl ⟨e, hx, hv⟩, p⟩, q, by omega⟩
    obtain ⟨xb, va⟩ := (cut.cross x hx v hv).mp ((o x v).1 e)
    have rev := split_turn tail
    have inside := (split_inside cut.swap (Bip.orients_rev cut.sym o)
      (split_rev cut into) hy hv).mp rev
    have path := (split_sink_inside cut.swap (Bip.rev D) hy hv).mpr inside
    have last : Walk (sideWithSink U (Bip.rev D) B a) 1 v a :=
      ⟨a, .inr ⟨hv, rfl, va⟩, rfl⟩
    exact ⟨1, n + 1, ⟨b, .inr ⟨hx, rfl, xb⟩, rfl⟩, append path last, by omega⟩

omit into o in
private theorem last_contact (D : Arcs V) (hx : x ∈ A)
    (walk : Walk (sideWithSink U D A b) n x b) :
    ∃ u ∈ A, U u b ∧ ∃ k, Walk D k x u ∧ n = k + 1 := by
  cases n with
  | zero => exact (disjoint_left.mp cut.dis ((show x = b from walk) ▸ hx) cut.hb).elim
  | succ k =>
    obtain ⟨u, pre, e⟩ := last_arc walk
    rcases e with e | ⟨hu, _, ub⟩
    · exact (disjoint_left.mp cut.dis e.2.2 cut.hb).elim
    have inside := (split_sink_inside cut D hx hu).mp pre
    exact ⟨u, hu, ub, k, lift_walk (fun _ _ edge => edge.1) inside, rfl⟩

omit o in
/-- The crossing between the last contacts replaces two sink arcs by one. -/
theorem split_lift (hx : x ∈ A) (hy : y ∈ B)
    (p : Walk (sideWithSink U D A b) i x b)
    (q : Walk (sideWithSink U (Bip.rev D) B a) j y a) :
    Walk D (i + j - 1) x y := by
  obtain ⟨u, hu, ub, k, pre, rfl⟩ := last_contact cut D hx p
  obtain ⟨v, hv, va, l, post, rfl⟩ := last_contact cut.swap (Bip.rev D) hy q
  have uv := into u hu v hv ((cut.cross u hu v hv).mpr ⟨ub, va⟩)
  rw [show k + 1 + (l + 1) - 1 = k + 1 + l by omega]
  exact append (append pre (show Walk D 1 u v from ⟨v, uv, rfl⟩)) (split_turn post)

end GPInterval.Rank.Pair.Top
