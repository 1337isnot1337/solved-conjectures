import GPComponentSource

/-!
# Adding an anchored selection to a prescribed general position set

All edges leaving X point outwards. A transitive set T disjoint from
X receives edges from X only at its sink q. No walk starting outside
X can enter X, and no walk from X can enter T beyond q.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} {U D E F : Arcs V} {X T B : Finset V} {q : V}

private theorem union_walk (part : SourcePiece D F X)
    (tr : TransitiveOn E T) (sink : q ∈ T → ∀ z ∈ T, ¬ E q z)
    (entry : ∀ u v, v ∈ T → F u v → (u ∈ X ∧ v = q) ∨ (u ∈ T ∧ E u v))
    {u v : V} {n : ℕ} (endpt : v ∈ X ∨ v ∈ T) (w : Walk F n u v) :
    (u ∈ X ∧ v ∈ X ∧ Walk (restricted D X) n u v) ∨
    (u ∈ X ∧ v = q) ∨ (u ∈ T ∧ v ∈ T ∧ (u = v ∨ E u v)) := by
  induction n generalizing u with
  | zero =>
    obtain rfl : u = v := w
    exact endpt.elim (fun h => .inl ⟨h, h, rfl⟩) (fun h => .inr (.inr ⟨h, h, .inl rfl⟩))
  | succ n ih =>
    obtain ⟨z, e, tail⟩ := w
    rcases ih tail with ⟨zx, vx, path⟩ | ⟨zx, vq⟩ | ⟨zt, vt, short⟩
    · obtain ⟨ux, arc⟩ := (part _ _ zx).mp e
      exact .inl ⟨ux, vx, z, ⟨arc, ux, zx⟩, path⟩
    · exact .inr (.inl ⟨((part _ _ zx).mp e).1, vq⟩)
    rcases entry u z zt e with ⟨ux, rfl⟩ | ⟨ut, edge⟩
    · exact .inr (.inl ⟨ux, (short.resolve_right (sink zt v vt)).symm⟩)
    refine .inr (.inr ⟨ut, vt, .inr ?_⟩)
    rcases short with rfl | zv
    · exact edge
    exact tr _ ut _ zt _ vt edge zv

variable [DecidableEq V]

/-- Put a prescribed orientation on X, with no incoming arc. If every
selected vertex of X meets q, the entire anchored set can be selected
in addition to those vertices. -/
theorem dual_join (sym : ∀ u v, U u v ↔ U v u) (o : Orients U D)
    (sub : B ⊆ X) (g : General (restricted D X) B)
    (dis : Disjoint X T) (out : q ∉ X)
    (only : ∀ x ∈ X, ∀ v ∈ T, U x v → v = q)
    (all : ∀ b ∈ B, U b q) (ok : Anchored U q T) :
    ∃ F, Orients U F ∧ SourcePiece D F X ∧ General F (B ∪ T) := by
  obtain ⟨E, oe, tr, sink⟩ := ok
  obtain ⟨L, ol, tl, _⟩ := add_source sym oe oe T
  obtain ⟨F, of', part, stay⟩ := add_source sym o ol X
  have same (u) (hu : u ∈ T) (v) (hv : v ∈ T) : F u v ↔ E u v :=
    (stay _ _ (disjoint_right.mp dis hu) (disjoint_right.mp dis hv)).trans
      ((tl _ _ hv).trans (and_iff_right hu))
  have entry (u v) (hv : v ∈ T) (uv : F u v) :
      (u ∈ X ∧ v = q) ∨ (u ∈ T ∧ E u v) := by
    by_cases ux : u ∈ X
    · exact .inl ⟨ux, only _ ux _ hv ((of' _ _).1 uv)⟩
    exact .inr ((tl _ _ hv).mp ((stay _ _ ux (disjoint_right.mp dis hv)).mp uv))
  have bx (u) (hu : u ∈ B ∪ T) (ux : u ∈ X) : u ∈ B :=
    (mem_union.mp hu).resolve_right (disjoint_left.mp dis ux)
  have local_walk {u v : V} {n : ℕ} (vx : v ∈ X) (w : Walk F n u v) :
      u ∈ X ∧ Walk (restricted D X) n u v := by
    rcases union_walk part tr sink entry (.inl vx) w with h | ⟨_, rfl⟩ | h
    · exact ⟨h.1, h.2.2⟩
    · exact (out vx).elim
    exact (disjoint_left.mp dis vx h.2.1).elim
  refine ⟨F, of', part, ?_⟩
  rintro a ha b hb c hc ab bc ac ⟨i, j, left, right, short⟩
  have nz : i ≠ 0 := by rintro rfl; exact ab left
  have nz' : j ≠ 0 := by rintro rfl; exact bc right
  have no (e : F a c) : False := short 1 (by omega) ⟨c, e, rfl⟩
  rcases union_walk part tr sink entry ((mem_union.mp hc).imp_left (fun h => sub h))
      (Two.append left right) with ⟨ax, cx, _⟩ | ⟨ax, rfl⟩ | ⟨at', ct, edge⟩
  · obtain ⟨bx', wr⟩ := local_walk cx right
    exact g _ (bx _ ha ax) _ (bx _ hb bx') _ (bx _ hc cx) ab bc ac
      ⟨i, j, (local_walk bx' left).2, wr, fun n hn w => short n hn
        (lift_walk (fun _ _ e => (part _ _ e.2.2).mpr ⟨e.2.1, e.1⟩) w)⟩
  · exact no (((of' _ _).2.2 (all a (bx _ ha ax))).resolve_right
      (fun e => out ((part _ _ ax).mp e).1))
  exact no ((same _ at' _ ct).mpr (edge.resolve_left ac))

end GPInterval.Rank.Pair
