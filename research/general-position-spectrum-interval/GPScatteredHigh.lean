import GPMiddleProfileCore
import GPScatteredJoin

/-!
# The higher scores for a clique at the start of the path

Read M starting at the end next to q. On I and the first j vertices
of M there is no induced three-vertex path. Orient this set transitively,
optionally adjoining the next vertex as a sink. The remaining path
contributes at most two, and all of M stays reachable from q.
-/

namespace GPInterval.Rank.Pair
open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {U D : Arcs V}
    {I M R : Finset V} {s : V → ℕ} {q : V} {j ε : ℕ}

omit [DecidableEq V] in
/-- On a union of cliques, every order gives a transitive orientation. -/
private theorem cluster_order (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (cluster : ¬ ContainsP3 U R) (key : V → ℕ) :
    ∃ D, Orients U D ∧ TransitiveOn D R ∧ ∀ u v, D u v → key v ≤ key u := by
  obtain ⟨D, o, le, step⟩ := key_order sym loopless key
  refine ⟨D, o, ?_, le⟩
  intro u hu v hv w hw uv vw
  obtain ⟨ne, direct⟩ := step _ _ _ uv vw
  exact direct (by_contra fun miss =>
    cluster ⟨u, hu, v, hv, w, hw, (o _ _).1 uv, (o _ _).1 vw, ne, miss⟩)

/-- Each path step either follows an arc or reaches a vertex already
adjacent to q. When one extra vertex is required, its neighbours go
first and the vertex itself becomes a sink. -/
private theorem cluster_head (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (ord : PathOrder U M s)
    (start : ∃ z ∈ M, s z = 0 ∧ U q z) (qm : q ∉ M)
    (lo : 0 < j) (hi : j + ε ≤ M.card) (cluster : ¬ ContainsP3 U (I ∪ before M s j))
    (cases : ε = 0 ∨ ε = 1 ∧ ¬ ContainsP3 U (insert q (I ∪ before M s j))) :
    ∃ D, Orients U D ∧ TransitiveOn D (I ∪ before M s (j + ε)) ∧
      ∀ u ∈ M, ∀ v ∈ M, s u + 1 = s v → s v < j + ε → U q v ∨ D u v := by
  classical
  rcases cases with rfl | ⟨rfl, more⟩
  · obtain ⟨D, o, tr, key⟩ := cluster_order sym loopless cluster (fun v => M.card - s v)
    refine ⟨D, o, tr, ?_⟩
    intro u hu v hv step _
    apply Or.inr
    apply ((o _ _).2.2 (ord.next u hu v hv step)).resolve_right
    intro e
    have := key _ _ e
    have := ord.lt _ hv
    omega
  obtain ⟨x, hx, pos⟩ := ord.onto j hi
  obtain ⟨D, o, tr, key⟩ := cluster_order sym loopless cluster (fun v => if U v x then 1 else 0)
  obtain ⟨E, oe, te, _, sink⟩ := insert_sink sym loopless o tr x (by
    intro u _ _ v _ uv vx
    by_contra ux
    simpa [ux, vx] using key _ _ uv)
  have eq : I ∪ before M s (j+1) = insert x (I ∪ before M s j) := by
    rw [← Gap.advance ord hx pos]
    ext v
    simp
  refine ⟨E, oe, by rw [eq]; exact te, ?_⟩
  intro u hu v hv step lt
  by_cases endpt : s v = j
  · have e := ord.next u hu v hv step
    obtain rfl := ord.inj _ hv _ hx (endpt.trans pos.symm)
    exact .inr (((oe _ _).2.2 e).resolve_right (sink _))
  obtain ⟨z, hz, zero, qz⟩ := start
  have inR {w} (hw : w ∈ before M s j) : w ∈ I ∪ before M s j := mem_union_right _ hw
  have vy : v ∈ before M s j := mem_filter.mpr ⟨hv, by omega⟩
  have zy : z ∈ before M s j := mem_filter.mpr ⟨hz, zero.trans_lt lo⟩
  have cl : Clique U (before M s j) := by
    apply (clique_or_path sym ⟨_, (path_parts ord (show j ≤ M.card by omega)).2.2⟩).resolve_right
    rintro ⟨a, ha, b, hb, c, hc, edges⟩
    exact cluster ⟨a, inR ha, b, inR hb, c, inR hc, edges⟩
  have zv := cl z zy v vy (by rintro rfl; omega)
  exact .inl (by_contra fun miss => more ⟨q, mem_insert_self _ _, z, mem_insert_of_mem (inR zy),
    v, mem_insert_of_mem (inR vy), qz, zv, fun eq => qm (eq.symm ▸ hv), miss⟩)

omit [DecidableEq V] [Fintype V] in
/-- Consecutive path arcs may be skipped whenever the next vertex is
itself reachable in a single step from the adjoined source. -/
private theorem reach_or_step {A : Finset V} (ord : PathOrder U M s) (sub : M ⊆ A)
    (start : ∃ z ∈ M, s z = 0 ∧ U q z)
    (move : ∀ u ∈ M, ∀ v ∈ M, s u + 1 = s v → U q v ∨ D u v) :
    ∀ v ∈ M, ∃ n, Walk (sideWithSource U D A q) n q v := by
  intro v hv
  induction eq : s v generalizing v with
  | zero =>
    obtain ⟨z, hz, zero, qz⟩ := start
    obtain rfl := ord.inj _ hv _ hz (eq.trans zero.symm)
    exact ⟨1, v, .inr ⟨rfl, sub hv, qz⟩, rfl⟩
  | succ n ih =>
    have := ord.lt _ hv
    obtain ⟨u, hu, su⟩ := ord.onto n (by omega)
    rcases move u hu v hv (by omega) with qv | uv
    · exact ⟨1, v, .inr ⟨rfl, sub hv, qv⟩, rfl⟩
    exact reach_next (sub hu) (sub hv) uv (ih _ hu su)

/-- The transitive piece contributes its full order. The remaining
path contributes at most two, including when it is empty or a singleton. -/
theorem scattered_high (sym : ∀ u v, U u v ↔ U v u)
    (loopless : ∀ u, ¬ U u u) (ord : PathOrder U M s) (dis : Disjoint I M)
    (start : ∃ z ∈ M, s z = 0 ∧ U q z) (qm : q ∉ M)
    (lo : 0 < j) (hi : j + ε ≤ M.card) (cluster : ¬ ContainsP3 U (I ∪ before M s j))
    (cases : ε = 0 ∨ ε = 1 ∧ ¬ ContainsP3 U (insert q (I ∪ before M s j))) :
    ∃ F, Orients U F ∧ I.card + j + ε ≤ scoreOn F (I ∪ M) ∧
      scoreOn F (I ∪ M) ≤ I.card + j + ε + 2 ∧
      ∀ v ∈ M, ∃ n, Walk (sideWithSource U F (I ∪ M) q) n q v := by
  obtain ⟨D, o, tr, step⟩ := cluster_head sym loopless ord start qm lo hi cluster cases
  let R := I ∪ before M s (j + ε)
  let Z := M \ before M s (j + ε)
  obtain ⟨card, path, _⟩ := path_parts ord hi
  have apart : Disjoint R Z := by
    refine disjoint_left.mpr fun v hv hz => ?_
    rcases mem_union.mp hv with a | a
    · exact disjoint_left.mp dis a (mem_sdiff.mp hz).1
    exact (mem_sdiff.mp hz).2 a
  have whole : R ∪ Z = I ∪ M := by
    ext x
    simp only [R, Z, mem_union, mem_sdiff, before, mem_filter]
    tauto
  have size : R.card = I.card + j + ε := by
    have eq := card_union_of_disjoint apart
    rw [whole, card_union_of_disjoint dis] at eq
    change Z.card = M.card - (j + ε) at card
    omega
  obtain ⟨E, oe, _, rank⟩ := prepare_order U D ∅ Z ∅ ⟨sym, by simp⟩ o (by simp)
    (by simp [TransitiveOn]) _ path
  obtain ⟨F, of', piece, same⟩ := add_source sym o oe R
  have bounds := join_bounds apart piece same
  have sz : scoreOn D R = I.card + j + ε := (transitive_score tr).trans size
  have small : scoreOn E Z ≤ 2 := path_score_le path rank
  rw [whole, sz] at bounds
  refine ⟨F, of', bounds.1, bounds.2.2.trans (Nat.add_le_add_left small _),
    reach_or_step ord subset_union_right start ?_⟩
  intro u hu v hv next
  by_cases early : s v < j + ε
  · have ur : u ∈ R := mem_union_right _ (mem_filter.mpr ⟨hu, by omega⟩)
    have vr : v ∈ R := mem_union_right _ (mem_filter.mpr ⟨hv, early⟩)
    exact (step _ hu _ hv next early).imp_right fun d => (piece _ _ vr).mpr ⟨ur, d⟩
  have vz : v ∈ Z := mem_sdiff.mpr ⟨hv, fun h => early (mem_filter.mp h).2⟩
  have vr := disjoint_right.mp apart vz
  apply Or.inr
  by_cases ur : u ∈ R
  · exact ((of' _ _).2.2 (ord.next u hu v hv next)).resolve_right
      fun e => vr ((piece _ _ ur).mp e).1
  have uz : u ∈ Z := mem_sdiff.mpr ⟨hu, fun h => ur (mem_union_right _ h)⟩
  have le : j + ε ≤ s u := le_of_not_gt fun lt =>
    (mem_sdiff.mp uz).2 (mem_filter.mpr ⟨hu, lt⟩)
  exact (same _ _ ur vr).mpr (rank.next u uz v vz (by omega))

end GPInterval.Rank.Pair
