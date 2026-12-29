import GPModuleDefs

/-! # Shortest paths after making an endpoint a source or sink -/

namespace GPInterval.Rank.Pair.Top
open Finset Two

variable {V : Type*} {U D E : Arcs V} {v x y z : V} {n : ℕ}

/-- A change confined to one vertex, making it a sink or a source. -/
structure ModuleMove (U D E : Arcs V) (v : V) : Prop where
  o : Orients U E
  same : Outside D E v
  extreme : (∀ x, ¬ E v x) ∨ (∀ x, ¬ E x v)

private theorem keep_or_visit (same : Outside D E v) (nx : x ≠ v)
    (p : Walk D n x y) :
    Walk E n x y ∨ ∃ i j, i + j = n ∧ Walk D i x v ∧ Walk D j v y := by
  induction n generalizing x with
  | zero => exact .inl p
  | succ n ih =>
    obtain ⟨u, xu, uy⟩ := p
    by_cases eq : u = v
    · subst u
      exact .inr ⟨1, n, by omega, ⟨v, xu, rfl⟩, uy⟩
    rcases ih eq uy with path | ⟨i, j, len, pre, tail⟩
    · exact .inl ⟨u, (same x u nx eq).mp xu, path⟩
    exact .inr ⟨i+1, j, by omega, ⟨u, xu, pre⟩, tail⟩

/-- No new walk between other vertices uses the changed endpoint. -/
theorem ModuleMove.back (mv : ModuleMove U D E v) (nx : x ≠ v) (ny : y ≠ v)
    (p : Walk E n x y) : Walk D n x y := by
  have same : Outside E D v := fun a b ha hb => (mv.same a b ha hb).symm
  rcases mv.extreme with sink | source
  · rcases keep_or_visit same nx p with w | ⟨i, j, _, _, tail⟩
    · exact w
    cases j with
    | zero => exact (ny.symm tail).elim
    | succ j =>
      obtain ⟨u, vu, _⟩ := tail
      exact (sink u vu).elim
  exact Track.source_walk same source nx p

theorem ModuleMove.geo (mv : ModuleMove U D E v) (nx : x ≠ v) (ny : y ≠ v)
    (g : Geo D x y n) (no : ¬ Between D x v y) : Geo E x y n := by
  refine ⟨?_, fun k lt w => g.2 k lt (mv.back nx ny w)⟩
  rcases keep_or_visit mv.same nx g.1 with w | ⟨i, j, len, pre, tail⟩
  · exact w
  exact (no ⟨i, j, pre, tail, fun k lt => g.2 k (by omega)⟩).elim

/-- Failure of an old witness certifies a shortest route through v. -/
theorem ModuleMove.transfer (mv : ModuleMove U D E v) (nx : x ≠ v) (ny : y ≠ v)
    (nz : z ≠ v) (bt : Between D x y z) :
    Between E x y z ∨ Between D x v z := by
  obtain ⟨l, r, pre, tail, least⟩ := bt
  rcases keep_or_visit mv.same nx pre with left | ⟨i, j, len, a, b⟩
  · rcases keep_or_visit mv.same ny tail with right | ⟨i, j, len, a, b⟩
    · exact .inl ⟨l, r, left, right, fun k lt w => least k lt (mv.back nx nz w)⟩
    exact .inr ⟨l+i, j, Two.append pre a, b, fun k lt => least k (by omega)⟩
  exact .inr ⟨i, j+r, a, Two.append b tail, fun k lt => least k (by omega)⟩

/-- Shortest walks into a new sink survive, though they may shorten. -/
theorem ModuleMove.sink_walk (mv : ModuleMove U D E v) (old : Orients U D)
    (sink : ∀ a, ¬ E v a) (g : Geo D x v n) : Walk E n x v := by
  cases n with
  | zero => exact g.1
  | succ n =>
    obtain ⟨u, pre, uv⟩ := geo_back g
    have nx : x ≠ v := fun eq => g.2 0 (by omega) eq
    have nu : u ≠ v := by rintro rfl; exact (old _ _).2.1 uv uv
    have no : ¬ Between D x v u := by
      rintro ⟨i, j, a, _, least⟩
      have : i + j ≤ n := le_of_not_gt fun lt => least n lt pre.1
      exact g.2 i (by omega) a
    have edge := ((mv.o u v).2.2 ((old _ _).1 uv)).resolve_right (sink u)
    exact Two.append (mv.geo nx nu pre no).1 (show Walk E 1 u v from ⟨v, edge, rfl⟩)

/-- The dual statement for walks out of a new source. -/
theorem ModuleMove.source_walk (mv : ModuleMove U D E v) (old : Orients U D)
    (src : ∀ a, ¬ E a v) (g : Geo D v x n) : Walk E n v x := by
  cases n with
  | zero => exact g.1
  | succ n =>
    obtain ⟨u, vu, tail⟩ := geo_front g
    have nx : x ≠ v := fun eq => g.2 0 (by omega) eq.symm
    have nu : u ≠ v := by rintro rfl; exact (old _ _).2.1 vu vu
    have no : ¬ Between D u v x := by
      rintro ⟨i, j, _, b, least⟩
      have : i + j ≤ n := le_of_not_gt fun lt => least n lt tail.1
      exact g.2 j (by omega) b
    have edge := ((mv.o v u).2.2 ((old _ _).1 vu)).resolve_right (src u)
    exact ⟨u, edge, (mv.geo nu nx tail no).1⟩

variable [Fintype V] [DecidableEq V] {A B : Finset V} {r s : V → ℕ} {L R w f h : V}

omit [Fintype V] in
private theorem isolated_source_move (sym : ∀ a b, U a b ↔ U b a)
    (o : Orients U D) (v : V) : ∃ E, Outside D E v ∧ Orients U E ∧ ∀ x, ¬ E x v := by
  have g : General D {v} := by simp [General]
  obtain ⟨E, oe, same, src, _⟩ := Track.make_source U D sym o v _ g (mem_singleton_self _)
  exact ⟨E, same, oe, src⟩

theorem ModuleArc.source (d : ModuleArc U D A B r s L R w f h) :
    ∃ E, ModuleMove U D E R ∧ ∀ x, ¬ E x R := by
  obtain ⟨E, same, oe, src⟩ := isolated_source_move d.sym d.o R
  exact ⟨E, ⟨oe, same, .inr src⟩, src⟩

theorem ModuleArc.sink (d : ModuleArc U D A B r s L R w f h) :
    ∃ E, ModuleMove U D E L ∧ ∀ x, ¬ E L x := by
  obtain ⟨E, same, oe, src⟩ := isolated_source_move d.sym (Bip.orients_rev d.sym d.o) L
  exact ⟨Bip.rev E, ⟨Bip.orients_rev d.sym oe, fun a b ha hb => same b a hb ha,
    .inl src⟩, src⟩

end GPInterval.Rank.Pair.Top
