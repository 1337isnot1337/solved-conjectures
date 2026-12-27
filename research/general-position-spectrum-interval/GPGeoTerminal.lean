import GPGeoCut

/-!
# Terminal sets with a cut vertex

A graph without a transitive orientation still contains an induced
three-vertex path after deletion of any one vertex. Separate such a path from a nonempty
part at the cut vertex. Either both parts contain such paths, or we
can split off a single clique and use the one-attachment theorem.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V}
    {H T W K : Finset V} {e : V}

/-- If deletion of e leaves a union of cliques, put the neighbours
of e first in each clique and then insert e as a sink. -/
private theorem terminal_path_after_erase (sym : ∀ x y, U x y ↔ U y x)
    (loopless : ∀ x, ¬ U x x) (bad : ¬ ∃ D, Orients U D ∧ TransitiveOn D H)
    (eh : e ∈ H) : ContainsP3 U (H.erase e) := by
  classical
  by_contra no
  obtain ⟨D, o, key, step⟩ := key_order sym loopless (fun v => if U v e then 1 else 0)
  have tr : TransitiveOn D (H.erase e) := by
    intro x hx y hy z hz xy yz
    obtain ⟨ne, fwd⟩ := step _ _ _ xy yz
    exact fwd (by_contra fun miss =>
      no ⟨x, hx, y, hy, z, hz, (o _ _).1 xy, (o _ _).1 yz, ne, miss⟩)
  obtain ⟨E, oe, te, _⟩ := insert_sink sym loopless o tr e (by
    intro x _ _ y _ xy ye
    by_contra xe
    simpa [ye, xe] using key _ _ xy)
  exact bad ⟨E, oe, by rwa [insert_erase eh] at te⟩

omit [Fintype V] in
/-- Put a whole induced path on one side, leaving the other nonempty. -/
private theorem terminal_split (cut : DisconnectedOn U T) (p3 : ContainsP3 U T) :
    ∃ B ⊆ T, B.Nonempty ∧ (∀ x ∈ T \ B, ∀ y ∈ B, ¬ U x y) ∧
      ContainsP3 U (T \ B) := by
  classical
  obtain ⟨C, l, hl, r, hr, lc, rc, same⟩ := cut
  obtain ⟨a, ha, b, hb, c, hc, ab, bc, ne, miss⟩ := p3
  let B := T.filter (fun x => ¬ (x ∈ C ↔ a ∈ C))
  have side (x) (hx : x ∈ T) : x ∈ T \ B ↔ (x ∈ C ↔ a ∈ C) := by
    simp [B, hx]
  refine ⟨B, filter_subset _ _, ?_, ?_, ?_⟩
  · by_cases ac : a ∈ C
    · exact ⟨r, mem_filter.mpr ⟨hr, fun h => rc (h.mpr ac)⟩⟩
    exact ⟨l, mem_filter.mpr ⟨hl, fun h => ac (h.mp lc)⟩⟩
  · intro x hx y hy xy
    have xt := (mem_sdiff.mp hx).1
    exact (mem_filter.mp hy).2
      ((same x xt y (mem_filter.mp hy).1 xy).symm.trans ((side x xt).mp hx))
  have ba := (same a ha b hb ab).symm
  exact ⟨a, (side a ha).mpr Iff.rfl, b, (side b hb).mpr ba, c,
    (side c hc).mpr ((same b hb c hc bc).symm.trans ba), ab, bc, ne, miss⟩

omit [Fintype V] in
/-- When the opposite side has no induced path, retain just the
closed neighbourhood of one of its vertices as the clique side. -/
private theorem terminal_sides (sym : ∀ x y, U x y ↔ U y x)
    (cut : DisconnectedOn U T) (p3 : ContainsP3 U T) :
    ∃ K ⊆ T, K.Nonempty ∧ (∀ x ∈ T \ K, ∀ y ∈ K, ¬ U x y) ∧
      ContainsP3 U (T \ K) ∧ (ContainsP3 U K ∨ Clique U K) := by
  classical
  obtain ⟨B, sub, pos, sep, left⟩ := terminal_split cut p3
  by_cases right : ContainsP3 U B
  · exact ⟨B, sub, pos, sep, left, .inl right⟩
  obtain ⟨u, hu⟩ := pos
  let K := B.filter (fun y => y = u ∨ U u y)
  have kb : K ⊆ B := filter_subset _ _
  refine ⟨K, kb.trans sub, ⟨u, mem_filter.mpr ⟨hu, .inl rfl⟩⟩, ?_, ?_, .inr ?_⟩
  · intro x hx y hy xy
    obtain ⟨xt, out⟩ := mem_sdiff.mp hx
    by_cases xb : x ∈ B
    · apply out
      refine mem_filter.mpr ⟨xb, or_iff_not_imp_left.mpr fun ne => ?_⟩
      rcases (mem_filter.mp hy).2 with rfl | uy
      · exact (sym _ _).mp xy
      exact by_contra fun miss =>
        right ⟨u, hu, y, kb hy, x, xb, uy, (sym _ _).mp xy, Ne.symm ne, miss⟩
    exact sep x (mem_sdiff.mpr ⟨xt, xb⟩) y (kb hy) xy
  · obtain ⟨a, ha, b, hb, c, hc, edges⟩ := left
    have incl := sdiff_subset_sdiff (Subset.refl T) kb
    exact ⟨a, incl ha, b, incl hb, c, incl hc, edges⟩
  intro x hx y hy ne
  rcases (mem_filter.mp hx).2 with rfl | ux
  · exact (mem_filter.mp hy).2.resolve_left ne.symm
  rcases (mem_filter.mp hy).2 with rfl | uy
  · exact (sym _ _).mp ux
  exact by_contra fun miss =>
    right ⟨x, kb hx, u, hu, y, kb hy, (sym _ _).mp ux, uy, ne, miss⟩

omit [Fintype V] [DecidableEq V] in
private theorem terminal_exit (sym : ∀ x y, U x y ↔ U y x)
    (conn : ¬ DisconnectedOn U H) (eh : e ∈ H) (sub : T ⊆ H)
    (pos : T.Nonempty) (out : e ∉ T) :
    ∃ x ∈ T, ∃ y ∈ H, y ∉ T ∧ U x y := by
  by_contra no
  obtain ⟨a, ha⟩ := pos
  have stay (x y) (hy : y ∈ H) (xy : U x y) (hx : x ∈ T) : y ∈ T :=
    by_contra fun miss => no ⟨x, hx, y, hy, miss, xy⟩
  exact conn ⟨↑T, a, sub ha, e, eh, ha, out, fun x hx y hy xy =>
    ⟨stay x y hy xy, stay y x hx ((sym _ _).mp xy)⟩⟩

omit [Fintype V] in
/-- Connectivity forces a contact in the clique. The non-neighbours
of e on the other side, when present, have an edge to a neighbour. -/
private theorem terminal_contacts (sym : ∀ x y, U x y ↔ U y x)
    (conn : ¬ DisconnectedOn U (insert e (W ∪ K))) (ew : e ∉ W) (ek : e ∉ K)
    (sep : ∀ x ∈ W, ∀ y ∈ K, ¬ U x y) (pos : K.Nonempty) :
    (∃ u ∈ K, U u e) ∧ ((∀ x ∈ W, U e x) ∨
      ∃ v ∈ W, ∃ z ∈ W, U e v ∧ U v z ∧ ¬ U e z) := by
  classical
  have exit {T : Finset V} := terminal_exit (T := T) sym conn (mem_insert_self e (W ∪ K))
  constructor
  · obtain ⟨u, hu, y, hy, yk, uy⟩ :=
      exit (fun _ h => mem_insert_of_mem (mem_union_right _ h)) pos ek
    rcases mem_insert.mp hy with rfl | h
    · exact ⟨u, hu, uy⟩
    exact (sep y ((mem_union.mp h).resolve_right yk) u hu ((sym _ _).mp uy)).elim
  apply or_iff_not_imp_left.mpr
  intro no
  push Not at no
  obtain ⟨x, hx, ex⟩ := no
  let R := W.filter (fun z => ¬ U e z)
  have sub : R ⊆ W := filter_subset _ _
  obtain ⟨z, hz, v, hv, out, zv⟩ := exit (T := R)
    (fun _ h => mem_insert_of_mem (mem_union_left _ (sub h))) ⟨x, mem_filter.mpr ⟨hx, ex⟩⟩
    (fun h => ew (sub h))
  have vz := (sym _ _).mp zv
  have ez := (mem_filter.mp hz).2
  have vw := (mem_union.mp ((mem_insert.mp hv).resolve_left (fun h => ez (h ▸ vz)))).resolve_right
    (fun vk => sep z (sub hz) v vk zv)
  exact ⟨v, vw, z, sub hz, by_contra fun miss => out (mem_filter.mpr ⟨vw, miss⟩), vz, ez⟩

/-- A connected terminal set admitting no transitive orientation attains
its capacity whenever deleting a vertex disconnects it. -/
theorem terminal_cut
    (sym : ∀ x y, U x y ↔ U y x)
    (loopless : ∀ x, ¬ U x x) (path : HasPath U (univ \ H)) (conn : ¬ DisconnectedOn U H)
    (bad : ¬ ∃ D, Orients U D ∧ TransitiveOn D H) (eh : e ∈ H)
    (cut : DisconnectedOn U (H.erase e)) :
    ∃ D, Orients U D ∧ score D = cap U H := by
  obtain ⟨K, sub, pos, sep, left, right⟩ :=
    terminal_sides sym cut (terminal_path_after_erase sym loopless bad eh)
  let W := H.erase e \ K
  have eq : insert e (W ∪ K) = H := by
    rw [show W ∪ K = H.erase e from sdiff_union_of_subset sub, insert_erase eh]
  have ew : e ∉ W := fun h => notMem_erase _ _ (mem_sdiff.mp h).1
  have ek : e ∉ K := fun h => notMem_erase _ _ (sub h)
  rw [← eq] at path conn ⊢
  rcases right with right | cl
  · obtain ⟨D, o⟩ := simple_orientation U sym loopless
    obtain ⟨M, incl, ⟨E, oe, tr, _⟩, size⟩ := anchored_max o e (insert e (W ∪ K))
    exact dual_score sym loopless disjoint_sdiff_self_left sep ew ek left right path
      (size.symm.trans_le (trans_bound oe incl tr)) le_rfl
  obtain ⟨⟨u, uk, ue⟩, contact⟩ := terminal_contacts sym conn ew ek sep pos
  exact geo_cut ⟨sym, loopless, disjoint_sdiff_self_left, sep, ew, ek, uk, ue⟩ cl path left contact

end GPInterval.Rank.Pair
