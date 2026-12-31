import GPContactEndPath

/-! # Shortest routes across the unique arc into the first part

Adapt the crossing decomposition in GPModuleRoutes.lean.
The split condition allows either f or h at a departure from A.
-/

namespace GPInterval.Rank.Pair.Top.ContactEnd.Arc
open Finset Two

variable {V : Type*} [Fintype V] [DecidableEq V]
  {A B : Finset V} {U D E : Arcs V} {r s : V → ℕ} {L R w f h a b : V} {n : ℕ}

theorem crossing (cover : A ∪ B = univ) (dis : Disjoint A B)
    (ha : a ∈ A) (hb : b ∈ B) (walk : Walk D n a b) :
    ∃ u ∈ A, ∃ v ∈ B, ∃ i j, Walk D i a u ∧ D u v ∧ Walk D j v b ∧ n = i + 1 + j := by
  induction n generalizing a with
  | zero =>
    have eq : a = b := walk
    exact (disjoint_left.mp dis (eq ▸ ha) hb).elim
  | succ n ih =>
    obtain ⟨x, ax, tail⟩ := walk
    have side : x ∈ A ∪ B := by rw [cover]; exact mem_univ x
    rcases mem_union.mp side with hx | hx
    · obtain ⟨u, hu, v, hv, i, j, pre, arc, post, eq⟩ := ih hx tail
      exact ⟨u, hu, v, hv, i + 1, j, ⟨x, ax, pre⟩, arc, post, by omega⟩
    exact ⟨a, ha, x, hx, 0, n, rfl, ax, tail, by omega⟩

variable (d : Arc U D A B r s L R w f h)
include d

/-- This decomposition only uses the unique crossing arc from B to A,
so it survives changes to arcs within either side. -/
theorem crossBA_of (only : ∀ u ∈ B, ∀ v ∈ A, E u v → u = h ∧ v = w)
    (hb : b ∈ B) (ha : a ∈ A) (walk : Walk E n b a) :
    ∃ i j, Walk E i b h ∧ Walk E j w a ∧ n = i + 1 + j := by
  obtain ⟨u, hu, v, hv, i, j, pre, arc, post, eq⟩ :=
    crossing ((union_comm B A).trans d.cover) d.dis.symm hb ha walk
  obtain ⟨rfl, rfl⟩ := only u hu v hv arc
  exact ⟨i, j, pre, post, eq⟩

theorem crossBA (hb : b ∈ B) (ha : a ∈ A) (walk : Walk D n b a) :
    ∃ i j, Walk D i b h ∧ Walk D j w a ∧ n = i + 1 + j :=
  d.crossBA_of d.only hb ha walk

/-- At the first entry into B the walk can always choose f. -/
theorem first_entry (ha : a ∈ A) (hb : b ∈ B) (walk : Walk D n a b) :
    ∃ k ≤ n, Walk D k a f := by
  obtain ⟨u, hu, v, hv, i, j, pre, arc, _, eq⟩ := crossing d.cover d.dis ha hb walk
  have uh := ((d.cross u hu v hv).mp ((d.o u v).1 arc)).1
  have contact := (d.cross u hu f d.hf).mpr ⟨uh, (d.sym w f).mp d.wf⟩
  have ne : f ≠ h := ne_of_apply_ne s d.sf.ne
  exact ⟨i + 1, by omega, append pre (show Walk D 1 u f from
    ⟨f, d.toB hu d.hf contact ne, rfl⟩)⟩

/-- At that same contact a walk can reach h directly, unless it already
reached w. -/
theorem first_exit (ha : a ∈ A) (hb : b ∈ B) (walk : Walk D n a b) :
    ∃ k ≤ n, Walk D k a h ∨ Walk D k a w := by
  obtain ⟨u, hu, v, hv, i, j, pre, arc, _, eq⟩ := crossing d.cover d.dis ha hb walk
  have contact := ((d.cross u hu v hv).mp ((d.o u v).1 arc)).1
  rcases (d.o u h).2.2 contact with uh | hu'
  · exact ⟨i + 1, by omega, .inl (append pre (show Walk D 1 u h from ⟨h, uh, rfl⟩))⟩
  exact ⟨i, by omega, .inr ((d.only h d.hb u hu hu').2 ▸ pre)⟩

/-- Every shortest route leaving B has a shortest suffix starting at w. -/
theorem geoBA_split (hb : b ∈ B) (ha : a ∈ A) (g : Geo D b a n) :
    ∃ j, Geo D w a j ∧ n = B.card - s b + j := by
  obtain ⟨i, j, pre, post, eq⟩ := d.crossBA hb ha g.1
  have edge : Walk D 1 h w := ⟨w, d.back, rfl⟩
  subst n
  obtain ⟨head, tail⟩ := geo_split g (append pre edge) post
  have := d.sh
  have := d.right.lt b hb
  have := geo_unique (geo_split head pre edge).1 (d.geoB hb d.hb (by omega))
  exact ⟨j, tail, by omega⟩

/-- To a target no earlier than w, continue forwards from w. -/
theorem geoBA (hb : b ∈ B) (ha : a ∈ A) (le : r w ≤ r a) :
    Geo D b a (B.card - s b + (r a - r w)) := by
  have := d.sh
  have := d.right.lt b hb
  have edge : Walk D 1 h w := ⟨w, d.back, rfl⟩
  have walk := append (append (d.geoB hb d.hb (by omega)).1 edge) (d.geoA d.ha ha le).1
  rw [show s h - s b + 1 = B.card - s b by omega] at walk
  refine ⟨walk, ?_⟩
  intro k short path
  have := d.boundBA hb ha path
  omega

end GPInterval.Rank.Pair.Top.ContactEnd.Arc
