import GPComponentDefs
import GPTwinFull
import GPHamiltonianCut

/-!
# Two attachments and three clique components

If the two exterior paths have no induced three-vertex path in their
union, both are cliques. An edge between them would close a Hamilton
cycle. Each of the three components must meet both attachments, and
a missing score forces distinct components on which the respective
attachments have mixed adjacency.
-/

namespace GPInterval.Rank.Pair
open Finset Gap
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] {U : Arcs V}
    {X W C F : Finset V} {p q : V} {r : V → ℕ} {t : ℕ}

/-- A missing adjacency to an entire component would make the other
attachment a cut vertex. -/
theorem component_touches (m : MissingDegree U t) (path : HasPath U univ)
    (bd : Boundary U X p q) (ne : X.Nonempty) : ∃ x ∈ X, U x p := by
  by_contra no
  obtain ⟨x, hx⟩ := ne
  have stay (a b : V) (ha : a ∈ X) (hb : b ∈ univ.erase q) (edge : U a b) :
      b ∈ X := by
    rcases bd.adj a ha b edge with h | eq | eq
    · exact h
    · exact (no ⟨a, ha, eq ▸ edge⟩).elim
    exact ((mem_erase.mp hb).1 eq).elim
  have cut : DisconnectedOn U (univ.erase q) := by
    have xq : x ≠ q := fun eq => bd.qx (eq ▸ hx)
    refine ⟨↑X, x, by simp [xq], p, by simp [bd.pq], hx, bd.px, ?_⟩
    exact fun a ha b hb edge =>
      ⟨fun h => stay a b h hb edge, fun h => stay b a h ha ((m.sym a b).mp edge)⟩
  exact m.miss ((cut_vertex_spectrum U m.sym m.loopless path ⟨_, cut⟩ t).mpr
    ⟨le_trans (by decide) m.low, m.high.le⟩)

omit [DecidableEq V] in
/-- A clique completely joined to both vertices would be a clique ear. -/
theorem component_missed (m : MissingDegree U t) (path : HasPath U univ)
    (bd : Boundary U X p q) (ne : X.Nonempty) (cl : Clique U X) :
    (∃ x ∈ X, ¬ U x p) ∨ (∃ x ∈ X, ¬ U x q) := by
  by_contra! all
  have ear : Ear U X p q := by
    refine ⟨?_, bd.px, bd.qx, bd.pq⟩
    intro x hx z
    constructor
    · intro edge
      exact (bd.adj x hx z edge).imp_left (fun h => ⟨h, fun e => m.loopless x (e ▸ edge)⟩)
    rintro (⟨hz, ne⟩ | rfl | rfl)
    · exact cl _ hx _ hz ne.symm
    · exact all.1 x hx
    exact all.2 x hx
  exact m.miss ((traceable_ear_spectrum U m.sym m.loopless path X p q ne ear t).mpr
    ⟨le_trans (by decide) m.low, m.high.le⟩)

/-- The vertices away from p and q are a disjoint union of cliques.
If p sees all of them, put q last, with its neighbours before its
non-neighbours within each clique. Put p first when pq is present,
and last together with q otherwise. -/
private theorem not_full (m : MissingDegree U t) (path : HasPath U univ)
    (pq : p ≠ q) (no : ¬ ContainsP3 U ((univ.erase p).erase q))
    (all : ∀ x, x ≠ p → x ≠ q → U x p) : False := by
  let k (z : V) := if z = p then (if U p q then 3 else 0)
    else if z = q then 0 else if U z q then 2 else 1
  obtain ⟨D, o, dec, step⟩ := key_order m.sym m.loopless k
  have sink {a b} (ab : D a b) : a ≠ q := by
    intro eq
    subst a
    have adj := (o q b).1 ab
    have bq : b ≠ q := fun e => m.loopless q (e ▸ adj)
    have le := dec _ _ ab
    have edge := (m.sym _ _).mp adj
    by_cases bp : b = p
    · subst b
      simp [k, pq.symm, edge] at le
    simp [k, pq.symm, bp, bq, edge] at le
  have src {a b} (ab : D a b) (ap : a = p) : U p q := by
    subst a
    by_contra h
    have adj := (o p b).1 ab
    have bp : b ≠ p := fun e => m.loopless p (e ▸ adj)
    have bq : b ≠ q := fun e => h (e ▸ adj)
    have le := dec _ _ ab
    simp only [k, h, bp, bq, ↓reduceIte] at le
    split at le <;> omega
  have tr : TransitiveOn D univ := by
    intro a _ b _ c _ ab bc
    obtain ⟨ac, next⟩ := step _ _ _ ab bc
    apply next
    have edge := (o a b).1 ab
    have edge' := (o b c).1 bc
    have aq := sink ab
    have bq := sink bc
    have le := dec _ _ ab
    have bp : b ≠ p := by
      intro e
      have ap : a ≠ p := fun h => m.loopless p (by rwa [h, e] at edge)
      simp only [k, e, ap, aq, src bc e, ↓reduceIte] at le
      split at le <;> omega
    by_cases cp : c = p
    · exact cp.symm ▸ all a (cp ▸ ac) aq
    by_cases ap : a = p
    · rw [ap]
      by_cases cq : c = q
      · exact cq.symm ▸ src ab ap
      exact (m.sym _ _).mp (all c cp cq)
    by_cases cq : c = q
    · subst c
      by_contra miss
      simp [k, ap, aq, bp, bq, edge', miss] at le
    by_contra miss
    exact no ⟨a, by simp [ap, aq], b, by simp [bp, bq], c, by simp [cp, cq],
      edge, edge', ac, miss⟩
  have := m.low
  have := m.size
  exact m.miss ((traceable_comparability_spectrum U m.sym m.loopless path ⟨D, o, tr⟩
    (by omega) t).mpr ⟨by omega, by omega⟩)

/-- The two exterior cliques contribute their full combined order. -/
theorem ComponentSplit.cap (sym : ∀ u v, U u v ↔ U v u) (loopless : ∀ u, ¬ U u u)
    (split : ComponentSplit U X C F p q) : cap U (C ∪ F) = C.card + F.card := by
  obtain ⟨_, o⟩ := simple_orientation U sym loopless
  rw [anticomplete_cap sym o split.dis split.sep, clique_cap sym loopless split.clC,
    clique_cap sym loopless split.clF]

private theorem some_mixed (m : MissingDegree U t) (path : HasPath U univ)
    (pq : p ≠ q) (no : ¬ ContainsP3 U ((univ.erase p).erase q))
    {S : Finset (Finset V)} (cover : ∀ z, z ≠ p → z ≠ q → ∃ Y ∈ S, z ∈ Y)
    (meets : ∀ Y ∈ S, ∃ a ∈ Y, U a p) :
    ∃ Y ∈ S, Mixed U p Y := by
  by_contra none
  apply not_full m path pq no
  intro z zp zq
  obtain ⟨Y, hy, hz⟩ := cover z zp zq
  exact by_contra fun miss => none ⟨Y, hy, meets Y hy, z, hz, miss⟩

/-- Each attachment has a mixed component. If the same component
serves both, either attachment can be reassigned when another
component has mixed adjacency to it. -/
private theorem assign_components (m : MissingDegree U t) (path : HasPath U univ)
    (pq : p ≠ q) (no : ¬ ContainsP3 U ((univ.erase p).erase q))
    {S : Finset (Finset V)} (cover : ∀ z, z ≠ p → z ≠ q → ∃ Y ∈ S, z ∈ Y)
    (several : ∀ Y, ∃ Z ∈ S, Z ≠ Y)
    (parts : ∀ Y ∈ S, Boundary U Y p q ∧ Y.Nonempty ∧ Clique U Y) :
    ∃ P ∈ S, ∃ Q ∈ S, P ≠ Q ∧ Mixed U p P ∧ Mixed U q Q := by
  have left (Y) (h : Y ∈ S) := component_touches m path (parts Y h).1 (parts Y h).2.1
  have right (Y) (h : Y ∈ S) := component_touches m path (parts Y h).1.rev (parts Y h).2.1
  obtain ⟨P, hp, a⟩ := some_mixed m path pq no cover left
  obtain ⟨Q, hq, b⟩ := some_mixed m path pq.symm (by rw [erase_right_comm]; exact no)
    (fun z zq zp => cover z zp zq) right
  by_cases eq : P = Q
  · subst Q
    obtain ⟨Z, hz, ne⟩ := several P
    obtain ⟨bd, n, cl⟩ := parts Z hz
    rcases component_missed m path bd n cl with x | y
    · exact ⟨Z, hz, P, hp, ne, ⟨left _ hz, x⟩, b⟩
    exact ⟨P, hp, Z, hz, ne.symm, a, ⟨right _ hz, y⟩⟩
  exact ⟨P, hp, Q, hq, eq, a, b⟩

/-- A nonempty side of W anticomplete to the other side has the same
two possible external neighbours as X. -/
private theorem side_boundary (sym : ∀ u v, U u v ↔ U v u)
    (bd : Boundary U X p q) (union : C ∪ F = ((univ \ X).erase p).erase q)
    (sep : ∀ a ∈ C, ∀ b ∈ F, ¬ U a b) : Boundary U C p q := by
  have mem (z) : z ∈ C ∪ F ↔ z ≠ q ∧ z ≠ p ∧ z ∉ X := by simp [union]
  have left (z) (hz : z ∈ C) := (mem z).mp (mem_union_left F hz)
  refine ⟨?_, fun h => (left _ h).2.1 rfl, fun h => (left _ h).1 rfl, bd.pq⟩
  intro a ha b edge
  apply or_iff_not_imp_right.mpr
  intro diff
  have bx : b ∉ X := by
    intro hb
    rcases bd.adj b hb a ((sym _ _).mp edge) with h | h | h
    · exact (left a ha).2.2 h
    · exact (left a ha).2.1 h
    exact (left a ha).1 h
  exact (mem_union.mp ((mem b).mpr ⟨(not_or.mp diff).2, (not_or.mp diff).1, bx⟩)).resolve_right
    (fun h => sep a ha b h edge)

/-- A path of length two avoiding p and q cannot cross the boundary of X. -/
private theorem outside_cluster (sym : ∀ u v, U u v ↔ U v u)
    (bd : Boundary U X p q) (cl : Clique U X)
    (no : ¬ ContainsP3 U (((univ \ X).erase p).erase q)) :
    ¬ ContainsP3 U ((univ.erase p).erase q) := by
  rintro ⟨a, ha, b, hb, c, hc, ab, bc, ne, miss⟩
  have stay (x y) (hy : y ∈ (univ.erase p).erase q) (edge : U x y) (hx : x ∈ X) : y ∈ X :=
    (bd.adj x hx y edge).resolve_right fun h =>
      h.elim (mem_erase.mp (mem_of_mem_erase hy)).1 (mem_erase.mp hy).1
  by_cases bx : b ∈ X
  · exact miss (cl a (stay _ _ ha ((sym _ _).mp ab) bx) c (stay _ _ hc bc bx) ne)
  have away (x) (hx : x ∈ (univ.erase p).erase q) (edge : U x b) :
      x ∈ ((univ \ X).erase p).erase q := by
    simp only [mem_erase, mem_sdiff] at hx ⊢
    exact ⟨hx.1, hx.2.1, hx.2.2, fun h => bx (stay _ _ hb edge h)⟩
  have mid : b ∈ ((univ \ X).erase p).erase q := by simpa [bx] using hb
  exact no ⟨a, away a ha ab, b, mid, c, away c hc ((sym _ _).mp bc), ab, bc, ne, miss⟩

omit [Fintype V] [DecidableEq V] in
/-- In a union of cliques, the closed neighbourhood of either endpoint
of a missing edge separates it from the other. -/
private theorem cluster_cut (sym : ∀ u v, U u v ↔ U v u)
    (no : ¬ ContainsP3 U W) (inc : ¬ Clique U W) : DisconnectedOn U W := by
  unfold Clique at inc
  push Not at inc
  obtain ⟨a, ha, b, hb, ne, miss⟩ := inc
  let S := {x | x = a ∨ U a x}
  have stay (x) (hx : x ∈ W) (y) (hy : y ∈ W) (edge : U x y) (inside : x ∈ S) :
      y ∈ S := by
    by_contra out
    rcases inside with rfl | e
    · exact out (.inr edge)
    exact no ⟨a, ha, x, hx, y, hy, e, edge, fun eq => out (.inl eq.symm),
      fun h => out (.inr h)⟩
  exact ⟨S, a, ha, b, hb, .inl rfl, fun h => h.elim ne.symm miss, fun x hx y hy edge =>
    ⟨stay x hx y hy edge, stay y hy x hx ((sym x y).mp edge)⟩⟩

private theorem assign_split (m : MissingDegree U t) (path : HasPath U univ)
    (bd : Boundary U X p q) (nx : X.Nonempty) (cl : Clique U X)
    (union : C ∪ F = ((univ \ X).erase p).erase q)
    (dis : Disjoint C F) (sep : ∀ c ∈ C, ∀ f ∈ F, ¬ U c f)
    (nc : C.Nonempty) (nf : F.Nonempty) (lc : Clique U C) (lf : Clique U F)
    (no : ¬ ContainsP3 U (((univ \ X).erase p).erase q)) : ComponentSplit U X C F p q := by
  refine ⟨bd, cl, lc, lf, union, dis, sep, ?_⟩
  apply assign_components m path bd.pq (outside_cluster m.sym bd cl no)
  · intro z zp zq
    by_cases zx : z ∈ X
    · exact ⟨X, by simp, zx⟩
    have h : z ∈ C ∪ F := by simp [union, zp, zq, zx]
    rcases mem_union.mp h with a | b
    · exact ⟨C, by simp, a⟩
    exact ⟨F, by simp, b⟩
  · intro Y
    by_cases cy : C = Y
    · refine ⟨F, by simp, ?_⟩
      obtain ⟨z, hz⟩ := nc
      exact fun e => disjoint_left.mp dis hz (by rwa [e, ← cy])
    exact ⟨C, by simp, cy⟩
  intro Y hy
  simp only [mem_insert, mem_singleton] at hy
  rcases hy with rfl | rfl | rfl
  · exact ⟨bd, nx, cl⟩
  · exact ⟨side_boundary m.sym bd union sep, nc, lc⟩
  exact ⟨side_boundary m.sym bd ((union_comm _ _).trans union)
    (fun a ha b hb e => sep b hb a ha ((m.sym _ _).mp e)), nf, lf⟩

/-- When a nonempty clique occupies the whole interval between p and
q, a missing score and the absence of an induced three-vertex path in
W force the two strict exterior paths to be separate cliques. -/
theorem component_split (m : MissingDegree U t) (cl : Clique U X) (ord : PathOrder U univ r)
    (pq : r p + 1 < r q) (inside : ∀ z, z ∈ X ↔ r p < r z ∧ r z < r q)
    (adj : ∀ z ∈ X, ∀ v, U z v → v ∈ X ∨ v = p ∨ v = q)
    (out : 3 ≤ (univ \ X).card) (eq : W = ((univ \ X).erase p).erase q)
    (no : ¬ ContainsP3 U W) : ∃ C F, ComponentSplit U X C F p q := by
  have lt (x : V) : r x < Fintype.card V := by simpa using ord.lt x (mem_univ _)
  have bd : Boundary U X p q := ⟨adj, fun h => lt_irrefl _ ((inside _).mp h).1,
    fun h => lt_irrefl _ ((inside _).mp h).2, fun e => by rw [e] at pq; omega⟩
  obtain ⟨x, _, rx⟩ := ord.onto (r p + 1) (by rw [card_univ]; exact pq.trans (lt q))
  have ne : X.Nonempty := ⟨x, (inside _).mpr (by omega)⟩
  have cut := Boundary.cut m.sym bd ne out
  have target : 2 ≤ t ∧ t ≤ cap U univ := ⟨le_trans (by decide) m.low, m.high.le⟩
  have rev := reverse_order m.sym ord
  have left : r p ≠ 0 := fun h => m.miss
    ((endpoint_cut_spectrum U m.sym m.loopless ord q p h cut t).mpr target)
  have right : reverseRank r q ≠ 0 := fun h => m.miss
    ((endpoint_cut_spectrum U m.sym m.loopless rev p q h
      (by rw [erase_right_comm]; exact cut) t).mpr target)
  let C := front r (r p)
  let F := front (reverseRank r) (reverseRank r q)
  have far (z) : z ∈ F ↔ r q < r z := by
    have := lt q
    have := lt z
    rw [mem_front]
    unfold reverseRank
    omega
  have union : C ∪ F = W := by
    ext z
    have same (v) : z = v ↔ r z = r v := ⟨congrArg r, ord.inj z (mem_univ _) v (mem_univ _)⟩
    rw [mem_union, far, mem_front, eq]
    simp only [mem_erase, mem_sdiff, mem_univ, true_and, Ne, same, inside]
    omega
  have dis : Disjoint C F := by
    refine disjoint_left.mpr fun z hz hf => ?_
    have := mem_front.mp hz
    have := (far _).mp hf
    omega
  have inc : ¬ Clique U W := by
    intro all
    apply m.miss
    refine (hamiltonian_cut_spectrum U m.sym m.loopless ord ?_ q p cut t).mpr target
    intro a b last first
    have ha : a ∈ F := mem_front.mpr (by unfold reverseRank at right ⊢; omega)
    have hb : b ∈ C := mem_front.mpr (by omega)
    rw [← union] at all
    exact all a (mem_union_right C ha) b (mem_union_left F hb)
      (fun e => disjoint_left.mp dis hb (e ▸ ha))
  have lc : HasPath U C := ⟨_, front_order ord (r p) (lt p).le⟩
  have lf : HasPath U F := ⟨_, front_order rev (reverseRank r q) (by unfold reverseRank; omega)⟩
  obtain ⟨nc, nf, sep⟩ := split_paths lc lf (union.symm ▸ cluster_cut m.sym no inc)
  have complete (H : Finset V) (sub : H ⊆ C ∪ F) (path : HasPath U H) : Clique U H := by
    apply (clique_or_path m.sym path).resolve_right
    rintro ⟨a, ha, b, hb, c, hc, e, f, ne, miss⟩
    rw [union] at sub
    exact no ⟨a, sub ha, b, sub hb, c, sub hc, e, f, ne, miss⟩
  exact ⟨C, F, assign_split m ⟨_, ord⟩ bd ne cl (union.trans eq) dis sep nc nf
    (complete C subset_union_left lc) (complete F subset_union_right lf) (eq ▸ no)⟩

end GPInterval.Rank.Pair
