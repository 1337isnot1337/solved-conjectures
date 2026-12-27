import GPScatteredJoin
import GPComponentTournament

/-!
# A prescribed clique score with every vertex reachable

For score two a directed geodesic starts at the entry vertex.
For higher scores take this vertex as a source over a tournament
of score one less. Direct the path on the other part into the
clique to make both parts reachable from the adjoined source.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [DecidableEq V] {U D : Arcs V} {I M : Finset V}
    {q x : V} {s : V → ℕ}

omit [DecidableEq V] in
private theorem two_le (D : Arcs V) (size : 2 ≤ I.card) : 2 ≤ scoreOn D I := by
  obtain ⟨T, sub, n⟩ := exists_subset_card_eq size
  refine n.symm.trans_le (scoreOn_bound _ _ _ sub ?_)
  intro u hu v hv w hw uv vw uw
  have := two_lt_card_iff.mpr ⟨u, v, w, hu, hv, hw, uv, uw, vw⟩
  omega

private theorem start_order (cl : Clique U I) (hx : x ∈ I) :
    ∃ s, PathOrder U I s ∧ s x = 0 := by
  let zero : Fin I.card := ⟨0, card_pos.mpr ⟨x, hx⟩⟩
  let e := Fintype.equivFinOfCardEq (Fintype.card_coe I)
  let f := e.trans (Equiv.swap (e ⟨x,hx⟩) zero)
  let r (v : V) := if h : v ∈ I then (f ⟨v,h⟩).val else 0
  have atI (v) (hv : v ∈ I) : r v = (f ⟨v,hv⟩).val := dite_eq_left hv
  refine ⟨r, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · exact fun v hv => (atI v hv).trans_lt (f _).isLt
  · intro j hj
    obtain ⟨⟨v,hv⟩, eq⟩ := f.surjective ⟨j,hj⟩
    exact ⟨v, hv, (atI v hv).trans (congrArg Fin.val eq)⟩
  · intro u hu v hv eq
    rw [atI u hu, atI v hv] at eq
    exact congrArg Subtype.val (f.injective (Fin.ext eq))
  · intro u hu v hv eq
    exact cl u hu v hv (by rintro rfl; omega)
  rw [atI x hx]
  simp [f, zero]

omit [DecidableEq V] in
private theorem geodesic (sym : ∀ u v, U u v ↔ U v u) (o : Orients U D)
    (ord : PathOrder U M s) : ∃ E, Orients U E ∧ Ranked E M s M.card := by
  classical
  obtain ⟨E, oe, _, rank⟩ := prepare_order U D ∅ M ∅ ⟨sym, by simp⟩ o
    (by simp) (by simp [TransitiveOn]) s ord
  exact ⟨E, oe, rank⟩

variable [Fintype V]

private theorem entry_clique (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (cl : Clique U I) (hx : x ∈ I) (r : ℕ) (lo : 1 ≤ r) (hi : r ≤ I.card)
    (two : 2 ≤ I.card → 2 ≤ r) :
    ∃ D, Orients U D ∧ scoreOn D I = r ∧ ∀ v ∈ I, ∃ n, Walk (restricted D I) n x v := by
  obtain ⟨L, ol⟩ := simple_orientation U sym loopless
  by_cases small : I.card ≤ 1
  · have tr : TransitiveOn L I := by
      intro u hu v hv w _ uv
      have eq := card_le_one_iff.mp small hu hv
      exact (loopless v (eq ▸ (ol u v).1 uv)).elim
    refine ⟨L, ol, (transitive_score tr).trans (by omega), ?_⟩
    exact fun _ hv => ⟨0, card_le_one_iff.mp small hx hv⟩
  by_cases low : r = 2
  · obtain ⟨k, ord, first⟩ := start_order cl hx
    obtain ⟨D, o, rank⟩ := geodesic sym ol ord
    refine ⟨D, o, (le_antisymm (path_score_le ord rank) (two_le D (by omega))).trans low.symm, ?_⟩
    intro v hv
    induction eq : k v generalizing v with
    | zero => exact ⟨0, ord.inj _ hx _ hv (first.trans eq.symm)⟩
    | succ j ih =>
      have := ord.lt _ hv
      obtain ⟨u, hu, ku⟩ := ord.onto j (by omega)
      obtain ⟨n, walk⟩ := ih _ hu ku
      exact ⟨n + 1, Two.append walk (show Walk (restricted D I) 1 u v from
        ⟨v, ⟨rank.next _ hu _ hv (by omega), hu, hv⟩, rfl⟩)⟩
  have tail : Clique U (I.erase x) := fun _ a _ b =>
    cl _ (mem_of_mem_erase a) _ (mem_of_mem_erase b)
  obtain ⟨D, od, size⟩ := clique_score sym loopless tail (r - 1) (by omega)
    (by rw [card_erase_of_mem hx]; omega)
  obtain ⟨F, of', out, part⟩ := place_source sym cl hx od
  have count := (extreme_size hx part).1
  refine ⟨F, of', by omega, ?_⟩
  intro v hv
  by_cases vx : v = x
  · exact ⟨0, vx.symm⟩
  exact ⟨1, v, ⟨out _ hv vx, hx, hv⟩, rfl⟩

/-- Place a reachable clique of score r after a directed spanning
geodesic. The score can increase by at most two. -/
theorem scattered_low (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (cl : Clique U I) (ord : PathOrder U M s) (dis : Disjoint I M)
    (hit : ∃ x ∈ M, ∃ y ∈ I, U x y) (start : ∃ z ∈ M, s z = 0 ∧ U q z)
    (r : ℕ) (lo : 1 ≤ r) (hi : r ≤ I.card) (two : 2 ≤ I.card → 2 ≤ r) :
    ∃ F, Orients U F ∧ 2 ≤ scoreOn F (I ∪ M) ∧ r ≤ scoreOn F (I ∪ M) ∧
      scoreOn F (I ∪ M) ≤ r + 2 ∧
      ∀ v ∈ I ∪ M, ∃ n, Walk (sideWithSource U F (I ∪ M) q) n q v := by
  obtain ⟨x, hx, y, hy, xy⟩ := hit
  obtain ⟨D, od, size, reach⟩ := entry_clique sym loopless cl hy r lo hi two
  obtain ⟨E, oe, rank⟩ := geodesic sym od ord
  obtain ⟨F, of', part, same⟩ := add_source sym oe od M
  have edge (u) (hu : u ∈ M) (v) (hv : v ∈ M) (step : s u + 1 = s v) : F u v :=
    (part _ _ hv).mpr ⟨hu, rank.next _ hu _ hv step⟩
  have found := reach_prefix ord (show M ⊆ I ∪ M from subset_union_right) start edge
  obtain ⟨_, lower, upper⟩ := join_bounds dis.symm part same
  rw [union_comm M I, size] at lower upper
  have small := path_score_le ord rank
  have big : 2 ≤ (I ∪ M).card := by
    rw [card_union_of_disjoint dis]
    have : 0 < M.card := card_pos.mpr ⟨x, hx⟩
    omega
  refine ⟨F, of', two_le F big, lower, by omega, ?_⟩
  have arc : F x y :=
    ((of' _ _).2.2 xy).resolve_right (fun e => disjoint_left.mp dis hy ((part _ _ hx).mp e).1)
  obtain ⟨n, initial⟩ := reach_next (K := I ∪ M) (mem_union_right _ hx) (mem_union_left _ hy)
    arc (found x hx)
  intro v hv
  rcases mem_union.mp hv with vi | vm
  · obtain ⟨j, path⟩ := reach v vi
    refine ⟨n + j, Two.append initial (lift_walk ?_ path)⟩
    intro a b e
    obtain ⟨ab, ai, bi⟩ := e
    exact .inl ⟨(same a b (disjoint_left.mp dis ai) (disjoint_left.mp dis bi)).mpr ab,
      mem_union_left _ ai, mem_union_left _ bi⟩
  exact found _ vm

end GPInterval.Rank.Pair
