import GPModulePath

/-! # Shortest routes across the exceptional crossing

Every walk from B to A passes through the last vertex h of B and then
through the first contact w. From the other side, w can enter any vertex
of B in one step except h, which it reaches through the predecessor of h.
-/

namespace GPInterval.Rank.Pair.Top.ModuleArc
open Finset Two

variable {V : Type*} [Fintype V] [DecidableEq V]
  {A B : Finset V} {U D E : Arcs V} {r s : V → ℕ} {L R w f h a b : V} {n : ℕ}

private theorem crossing (cover : A ∪ B = univ) (dis : Disjoint A B)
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

variable (d : ModuleArc U D A B r s L R w f h)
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
  have contact := (d.hom u hu v hv f d.hf).mp ((d.o u v).1 arc)
  have ne : f ≠ h := by
    have := d.sh
    have := d.sf
    have := d.big
    intro same
    have := congrArg s same
    omega
  exact ⟨i + 1, by omega, append pre (show Walk D 1 u f from
    ⟨f, d.toB hu d.hf contact ne, rfl⟩)⟩

/-- At that same contact a walk can reach h directly, unless it already
reached w. -/
theorem first_exit (ha : a ∈ A) (hb : b ∈ B) (walk : Walk D n a b) :
    ∃ k ≤ n, Walk D k a h ∨ Walk D k a w := by
  obtain ⟨u, hu, v, hv, i, j, pre, arc, _, eq⟩ := crossing d.cover d.dis ha hb walk
  have contact := (d.hom u hu v hv h d.hh).mp ((d.o u v).1 arc)
  rcases (d.o u h).2.2 contact with uh | hu'
  · exact ⟨i + 1, by omega, .inl (append pre (show Walk D 1 u h from ⟨h, uh, rfl⟩))⟩
  exact ⟨i, by omega, .inr ((d.only h d.hh u hu hu').2 ▸ pre)⟩

/-- Every shortest route leaving B has a shortest suffix starting at w. -/
theorem geoBA_split (hb : b ∈ B) (ha : a ∈ A) (g : Geo D b a n) :
    ∃ j, Geo D w a j ∧ n = B.card - s b + j := by
  obtain ⟨i, j, pre, post, eq⟩ := d.crossBA hb ha g.1
  have edge : Walk D 1 h w := ⟨w, d.back, rfl⟩
  subst n
  obtain ⟨head, tail⟩ := geo_split g (append pre edge) post
  have := d.sh
  have := d.right.lt b hb
  have := geo_unique (geo_split head pre edge).1 (d.geoB hb d.hh (by omega))
  exact ⟨j, tail, by omega⟩

/-- To a target no earlier than w, continue forwards from w. -/
theorem geoBA (hb : b ∈ B) (ha : a ∈ A) (le : r w ≤ r a) :
    Geo D b a (B.card - s b + (r a - r w)) := by
  have := d.sh
  have := d.right.lt b hb
  have edge : Walk D 1 h w := ⟨w, d.back, rfl⟩
  have walk := append (append (d.geoB hb d.hh (by omega)).1 edge) (d.geoA d.hw ha le).1
  rw [show s h - s b + 1 = B.card - s b by omega] at walk
  refine ⟨walk, ?_⟩
  intro k short path
  have := d.boundBA hb ha path
  omega

/-- From a vertex no later than w one can go forwards to w and then
enter B, using two more steps exactly when the target is h. -/
theorem geoAB (ha : a ∈ A) (hb : b ∈ B) (le : r a ≤ r w) :
    Geo D a b (r w - r a + (if b = h then 2 else 1)) := by
  refine ⟨append (d.geoA ha d.hw le).1 ?_, ?_⟩
  · split
    · subst b
      have := d.big
      have := d.sh
      obtain ⟨v, hv, sv⟩ := d.right.onto (B.card - 2) (by omega)
      have ne : v ≠ h := by intro eq; have := congrArg s eq; omega
      exact ⟨v, d.toB d.hw hv (d.contact v hv) ne, h, d.nextB v hv h hb (by omega), rfl⟩
    · rename_i ne
      exact ⟨b, d.toB d.hw hb (d.contact b hb) ne, rfl⟩
  intro k short path
  have := d.boundAB ha hb path
  omega

end GPInterval.Rank.Pair.Top.ModuleArc

/-! ## Cardinality restrictions along the two forward orders -/

namespace GPInterval.Rank.Pair.Top.ModuleArc
open Finset Two

variable {V : Type*} {U D E : Arcs V} {A B S T : Finset V} {r s : V → ℕ}
    {L R w f h x y z : V} {i j k : ℕ}

/-- Distances that add up give a collinearity witness. -/
theorem joined (a : Geo E x y i) (b : Geo E y z j) (c : Geo E x z k) (eq : i+j = k) :
    Between E x y z :=
  ⟨i, j, a.1, b.1, fun n lt => c.2 n (by omega)⟩

variable [DecidableEq V]

/-- Every selected point is first or last in the induced order. -/
private theorem line_bound (gen : General E S) (sub : T ⊆ S)
    (inj : ∀ x ∈ T, ∀ y ∈ T, r x = r y → x = y)
    (geo : ∀ x ∈ T, ∀ y ∈ T, r x ≤ r y → Geo E x y (r y - r x)) :
    T.card ≤ 2 := by
  by_cases empty : T = ∅
  · simp [empty]
  obtain ⟨u, hu, low⟩ := exists_min_image T r (nonempty_iff_ne_empty.mpr empty)
  obtain ⟨v, hv, high⟩ := exists_max_image T r (nonempty_iff_ne_empty.mpr empty)
  have ends : T ⊆ {u, v} := by
    intro x hx
    simp only [mem_insert, mem_singleton]
    by_contra! mid
    have ux := (low x hx).lt_of_ne fun eq => mid.1 (inj x hx u hu eq.symm)
    have xv := (high x hx).lt_of_ne fun eq => mid.2 (inj x hx v hv eq)
    exact gen u (sub hu) x (sub hx) v (sub hv) mid.1.symm mid.2
      (ne_of_apply_ne r (ux.trans xv).ne) (joined (geo _ hu _ hx ux.le)
        (geo _ hx _ hv xv.le) (geo _ hu _ hv (ux.trans xv).le) (by omega))
  exact (card_le_card ends).trans card_le_two

variable [Fintype V] (d : ModuleArc U D A B r s L R w f h)
include d

/-- A common bound before and after changing an endpoint. The set T
contains the vertices of A that retain their forward distances. -/
theorem pair_bounds (sub : T ⊆ A) (gen : General E S)
    (aa : ∀ x ∈ T, ∀ y ∈ T, r x ≤ r y → Geo E x y (r y - r x))
    (bb : ∀ x ∈ B, ∀ y ∈ B, s x ≤ s y → Geo E x y (s y - s x))
    (ab : ∀ x ∈ T, ∀ y ∈ B, r x ≤ r w →
      Geo E x y (r w - r x + (if y = h then 2 else 1)))
    (ba : ∀ x ∈ B, ∀ y ∈ T, r w ≤ r y →
      Geo E x y (B.card - s x + (r y - r w))) :
    (S ∩ T).card ≤ 2 ∧ (S ∩ B).card ≤ 2 ∧
    (∀ a ∈ S ∩ T, ∀ c ∈ S ∩ T, ∀ b ∈ S ∩ B, r a < r c → r a < r w ∧ r w < r c) ∧
    (∀ c ∈ S ∩ T, r w ≤ r c → (S ∩ B).card ≤ 1) := by
  have sep {x y} (hx : x ∈ T) (hy : y ∈ B) : x ≠ y :=
    fun eq => disjoint_left.mp d.dis (sub hx) (eq.symm ▸ hy)
  refine ⟨line_bound (r := r) gen inter_subset_left
    (fun _ hx _ hy => d.left.inj _ (sub (mem_inter.mp hx).2) _ (sub (mem_inter.mp hy).2))
    (fun _ hx _ hy => aa _ (mem_inter.mp hx).2 _ (mem_inter.mp hy).2),
    line_bound (r := s) gen inter_subset_left
      (fun _ hx _ hy => d.right.inj _ (mem_inter.mp hx).2 _ (mem_inter.mp hy).2)
      (fun _ hx _ hy => bb _ (mem_inter.mp hx).2 _ (mem_inter.mp hy).2), ?_, ?_⟩
  · intro a ha c hc b hb ac
    obtain ⟨as', at'⟩ := mem_inter.mp ha
    obtain ⟨cs, ct⟩ := mem_inter.mp hc
    obtain ⟨bs, bt⟩ := mem_inter.mp hb
    have ne := ne_of_apply_ne r ac.ne
    have mid := aa a at' c ct ac.le
    constructor
    · refine lt_of_not_ge fun wa => gen b bs a as' c cs (sep at' bt).symm ne (sep ct bt).symm ?_
      exact joined (ba b bt a at' wa) mid (ba b bt c ct (by omega)) (by omega)
    refine lt_of_not_ge fun cw => gen a as' c cs b bs ne (sep ct bt) (sep at' bt) ?_
    exact joined mid (ab c ct b bt cw) (ab a at' b bt (by omega)) (by omega)
  intro c hc wc
  obtain ⟨cs, ct⟩ := mem_inter.mp hc
  have no (x) (hx : x ∈ S ∩ B) (y) (hy : y ∈ S ∩ B) (xy : s x < s y) : False := by
    obtain ⟨xs, xb⟩ := mem_inter.mp hx
    obtain ⟨ys, yb⟩ := mem_inter.mp hy
    have := d.right.lt y yb
    exact gen x xs y ys c cs (ne_of_apply_ne s xy.ne) (sep ct yb).symm (sep ct xb).symm
      (joined (bb x xb y yb xy.le) (ba y yb c ct wc) (ba x xb c ct wc) (by omega))
  apply card_le_one.mpr
  intro x hx y hy
  exact d.right.inj _ (mem_inter.mp hx).2 _ (mem_inter.mp hy).2
    (le_antisymm (le_of_not_gt (no y hy x hx)) (le_of_not_gt (no x hx y hy)))

theorem base_pairs (gen : General D S) :
    (S ∩ A).card ≤ 2 ∧ (S ∩ B).card ≤ 2 ∧
    (∀ a ∈ S ∩ A, ∀ c ∈ S ∩ A, ∀ b ∈ S ∩ B, r a < r c → r a < r w ∧ r w < r c) ∧
    (∀ c ∈ S ∩ A, r w ≤ r c → (S ∩ B).card ≤ 1) :=
  d.pair_bounds (Subset.refl A) gen (fun _ ha _ hb => d.geoA ha hb)
    (fun _ ha _ hb => d.geoB ha hb) (fun _ ha _ hb => d.geoAB ha hb)
    (fun _ ha _ hb => d.geoBA ha hb)

end GPInterval.Rank.Pair.Top.ModuleArc
