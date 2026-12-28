import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Matching
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.LineGraph

/-!
# Achour's saturation conjecture

Achour conjectured that `s(G) ≤ ⌈Δ(G) · i(G) / 2⌉` for every connected graph `G` with at least
two vertices, where `s` is the least size of a maximal matching, `i` the least size of an
independent dominating set, and `Δ` the maximum degree.  This file proves:

* `theorem_one`: for every `Δ ≥ 3` a connected counterexample on `(Δ+1)(2Δ+1)` vertices with
  `i = 2Δ+1` and `s = Δ(Δ+1)`;
* `theorem_two`: for every `Δ ≥ 3` and `N ≥ 1` a connected graph with `i = N(2Δ+1)` exceeding
  the bound by at least `(N+1)/2`;
* `theorem_three`: the bound holds for connected graphs of maximum degree `1` or `2`;
* `achour_dichotomy`: the bound holds for all connected graphs of maximum degree `Δ ≥ 1`
  exactly when `Δ ≤ 2`;
* `two_mul_satNum_le` and `cDelta_bounds`: `s ≤ (Δ+1) i / 2` for every graph, and the bounds
  `Δ/2 < (Δ²+Δ-1)/(2Δ+1) ≤ c_Δ ≤ (Δ+1)/2` on the best constant.
-/

set_option autoImplicit false

open SimpleGraph Finset

namespace AchourSaturation

/-! ## The two parameters -/

section Defs

variable {V : Type*} (G : SimpleGraph V)

/-- A maximal matching: a matching (as a subgraph) contained in no larger matching. -/
def IsMaximalMatching {G : SimpleGraph V} (M : G.Subgraph) : Prop :=
  Maximal (fun N : G.Subgraph => N.IsMatching) M

/-- The saturation number `s(G)`: the least number of edges of a maximal matching. -/
noncomputable def satNum : ℕ :=
  sInf {k | ∃ M : G.Subgraph, IsMaximalMatching M ∧ M.edgeSet.ncard = k}

/-- `D` is independent and every vertex outside `D` has a neighbour in `D`. -/
def IsIndepDominating (D : Set V) : Prop :=
  G.IsIndepSet D ∧ ∀ v ∉ D, ∃ u ∈ D, G.Adj u v

/-- The independent domination number `i(G)`: the least size of an independent dominating set. -/
noncomputable def indDomNum : ℕ :=
  sInf {k | ∃ D : Set V, IsIndepDominating G D ∧ D.ncard = k}

/-- Independent dominating sets are exactly the maximal independent sets. -/
theorem isIndepDominating_iff_maximal (D : Set V) :
    IsIndepDominating G D ↔ Maximal G.IsIndepSet D := by
  constructor
  · rintro ⟨hi, hd⟩
    refine ⟨hi, fun E hE hDE v hv => ?_⟩
    by_contra hvD
    obtain ⟨u, hu, huv⟩ := hd v hvD
    exact hE (hDE hu) hv huv.ne huv
  · rintro ⟨hi, hmax⟩
    refine ⟨hi, fun v hv => ?_⟩
    by_contra h
    push Not at h
    have hins : G.IsIndepSet (insert v D) := by
      intro a ha b hb hab hadj
      rcases Set.mem_insert_iff.1 ha with rfl | haD
      · rcases Set.mem_insert_iff.1 hb with rfl | hbD
        · exact hab rfl
        · exact h b hbD hadj.symm
      · rcases Set.mem_insert_iff.1 hb with rfl | hbD
        · exact h a haD hadj
        · exact hi haD hbD hab hadj
    exact hv (hmax hins (Set.subset_insert v D) (Set.mem_insert v D))

variable {G}

/-- A matching is maximal exactly when its set of unmatched vertices is independent. -/
theorem isMaximalMatching_iff (M : G.Subgraph) :
    IsMaximalMatching M ↔
      M.IsMatching ∧ ∀ u v, G.Adj u v → u ∈ M.verts ∨ v ∈ M.verts := by
  constructor
  · rintro ⟨hM, hmax⟩
    refine ⟨hM, fun u v huv => ?_⟩
    by_contra h
    push Not at h
    have hN : (M ⊔ G.subgraphOfAdj huv).IsMatching := by
      refine hM.sup (Subgraph.IsMatching.subgraphOfAdj huv) ?_
      rw [hM.support_eq_verts, (Subgraph.IsMatching.subgraphOfAdj huv).support_eq_verts,
        subgraphOfAdj_verts, Set.disjoint_right]
      rintro x (rfl | rfl)
      · exact h.1
      · exact h.2
    have hle := hmax hN le_sup_left
    exact h.1 (hle.1 (Or.inr (Or.inl rfl)))
  · rintro ⟨hM, hcov⟩
    refine ⟨hM, fun N hN hle => ?_⟩
    have hadj : ∀ v w, N.Adj v w → M.Adj v w := by
      intro v w hvw
      rcases hcov v w hvw.adj_sub with hv | hw
      · obtain ⟨x, hx, -⟩ := hM hv
        have : x = w := hN.eq_of_adj_left (hle.2 hx) hvw
        exact this ▸ hx
      · obtain ⟨x, hx, -⟩ := hM hw
        have : x = v := hN.eq_of_adj_left (hle.2 hx) hvw.symm
        exact (this ▸ hx).symm
    refine ⟨fun v hv => ?_, fun v w => hadj v w⟩
    obtain ⟨w, hw, -⟩ := hN hv
    exact M.edge_vert (hadj v w hw)

/-- A matching has twice as many vertices as edges. -/
theorem two_mul_ncard_edgeSet [Finite V] {M : G.Subgraph} (hM : M.IsMatching) :
    2 * M.edgeSet.ncard = M.verts.ncard := by
  classical
  have : Fintype V := Fintype.ofFinite V
  have h1 := M.coe.sum_degrees_eq_twice_card_edges
  have h2 : ∀ v : M.verts, M.coe.degree v = 1 := by
    intro v
    rw [Subgraph.coe_degree]
    convert (Subgraph.isMatching_iff_forall_degree.1 hM) v v.2
  rw [sum_congr rfl fun v _ => (by convert h2 v : _ = 1), sum_const, smul_eq_mul, mul_one,
    card_univ] at h1
  have h3 : M.edgeSet.ncard = M.coe.edgeFinset.card := by
    rw [← Subgraph.image_coe_edgeSet_coe,
      Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
      ← coe_edgeFinset, Set.ncard_coe_finset]
  rw [h3, ← h1, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]

instance [Finite V] : Finite G.Subgraph :=
  Finite.of_injective (fun H : G.Subgraph => (H.verts, H.Adj)) fun _ _ h =>
    Subgraph.ext (congrArg Prod.fst h) (congrArg Prod.snd h)

theorem exists_le_isMaximalMatching [Finite V] {M : G.Subgraph} (hM : M.IsMatching) :
    ∃ N, M ≤ N ∧ IsMaximalMatching N :=
  Finite.exists_le_maximal (p := fun N : G.Subgraph => N.IsMatching) hM

theorem exists_isMaximalMatching [Finite V] : ∃ M : G.Subgraph, IsMaximalMatching M := by
  have h : (⊥ : G.Subgraph).IsMatching := fun v hv => by simp at hv
  obtain ⟨N, -, hN⟩ := exists_le_isMaximalMatching h
  exact ⟨N, hN⟩

theorem satNum_le {M : G.Subgraph} (hM : IsMaximalMatching M) : satNum G ≤ M.edgeSet.ncard :=
  Nat.sInf_le ⟨M, hM, rfl⟩

theorem exists_satNum [Finite V] :
    ∃ M : G.Subgraph, IsMaximalMatching M ∧ M.edgeSet.ncard = satNum G := by
  obtain ⟨M, hM⟩ := exists_isMaximalMatching (G := G)
  exact Nat.sInf_mem (s := {k | ∃ M : G.Subgraph, IsMaximalMatching M ∧ M.edgeSet.ncard = k})
    ⟨_, M, hM, rfl⟩

theorem indDomNum_le {D : Set V} (hD : IsIndepDominating G D) : indDomNum G ≤ D.ncard :=
  Nat.sInf_le ⟨D, hD, rfl⟩

variable (G) in
theorem exists_indDomNum [Finite V] :
    ∃ D : Set V, IsIndepDominating G D ∧ D.ncard = indDomNum G := by
  have h : G.IsIndepSet ∅ := Set.pairwise_empty _
  obtain ⟨D, -, hD⟩ := Finite.exists_le_maximal (p := G.IsIndepSet) h
  exact Nat.sInf_mem (s := {k | ∃ D : Set V, IsIndepDominating G D ∧ D.ncard = k})
    ⟨_, D, (isIndepDominating_iff_maximal G D).2 hD, rfl⟩

/-- Edges `a i — b i` with all endpoints distinct which meet every edge of `G` form a maximal
matching, so `s(G)` is at most their number. -/
theorem satNum_le_of_cover {ι : Type*} [Fintype ι] (a b : ι → V)
    (hadj : ∀ i, G.Adj (a i) (b i)) (hinj : Function.Injective (Sum.elim a b))
    (hcov : ∀ u v, G.Adj u v → (∃ i, a i = u ∨ b i = u) ∨ ∃ i, a i = v ∨ b i = v) :
    satNum G ≤ Fintype.card ι := by
  set M : G.Subgraph := ⨆ i, G.subgraphOfAdj (hadj i) with hMdef
  have hsupp : ∀ i, (G.subgraphOfAdj (hadj i)).support = {a i, b i} := fun i => by
    rw [(Subgraph.IsMatching.subgraphOfAdj (hadj i)).support_eq_verts, subgraphOfAdj_verts]
  have hM : M.IsMatching := by
    refine Subgraph.IsMatching.iSup (fun i => Subgraph.IsMatching.subgraphOfAdj (hadj i)) ?_
    intro i j hij
    show Disjoint _ _
    rw [hsupp, hsupp, Set.disjoint_left]
    rintro x (rfl | rfl) (h | h)
    · exact hij (Sum.inl_injective (@hinj (.inl i) (.inl j) h))
    · exact Sum.inl_ne_inr (@hinj (.inl i) (.inr j) h)
    · exact Sum.inr_ne_inl (@hinj (.inr i) (.inl j) h)
    · exact hij (Sum.inr_injective (@hinj (.inr i) (.inr j) h))
  have hverts : ∀ u, (∃ i, a i = u ∨ b i = u) → u ∈ M.verts := by
    rintro u ⟨i, h⟩
    rw [hMdef, Subgraph.verts_iSup, Set.mem_iUnion]
    exact ⟨i, by rcases h with rfl | rfl <;> simp⟩
  have hmax : IsMaximalMatching M :=
    (isMaximalMatching_iff M).2 ⟨hM, fun u v h => (hcov u v h).imp (hverts u) (hverts v)⟩
  have hE : M.edgeSet = Set.range fun i => s(a i, b i) := by
    rw [hMdef, Subgraph.edgeSet_iSup]
    ext e
    simp [edgeSet_subgraphOfAdj, eq_comm]
  have hinjE : Function.Injective fun i => s(a i, b i) := by
    intro i j h
    rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
    · exact Sum.inl_injective (@hinj (.inl i) (.inl j) h1)
    · exact absurd (@hinj (.inl i) (.inr j) h1) Sum.inl_ne_inr
  refine (satNum_le hmax).trans_eq ?_
  rw [hE, Set.ncard_range_of_injective hinjE, Nat.card_eq_fintype_card]

/-- A vertex dominates at most `Δ + 1` vertices. -/
theorem card_le_mul_indDomNum [Fintype V] [DecidableRel G.Adj] {Δ : ℕ} (hΔ : ∀ v, G.degree v ≤ Δ) :
    Fintype.card V ≤ (Δ + 1) * indDomNum G := by
  classical
  obtain ⟨D, hD, hcard⟩ := exists_indDomNum G
  have hsub : (univ : Finset V) ⊆ D.toFinset.biUnion fun u => insert u (G.neighborFinset u) := by
    intro v _
    rw [mem_biUnion]
    by_cases hv : v ∈ D
    · exact ⟨v, by simpa using hv, mem_insert_self _ _⟩
    · obtain ⟨u, hu, huv⟩ := hD.2 v hv
      exact ⟨u, by simpa using hu, mem_insert_of_mem (by simpa using huv)⟩
  have := (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ (Δ + 1) fun u _ =>
    (card_insert_le _ _).trans (by
      have := hΔ u
      rw [← card_neighborFinset_eq_degree] at this
      omega))
  rw [card_univ, ← Set.ncard_eq_toFinset_card'] at this
  rw [← hcard, mul_comm]
  exact this

theorem two_mul_satNum_le_card [Fintype V] : 2 * satNum G ≤ Fintype.card V := by
  obtain ⟨M, hM, hcard⟩ := exists_satNum (G := G)
  rw [← hcard, two_mul_ncard_edgeSet hM.1, ← Nat.card_eq_fintype_card]
  exact Set.ncard_le_card _

/-- Every graph satisfies `s(G) ≤ (Δ(G)+1) i(G) / 2`. -/
theorem two_mul_satNum_le [Fintype V] [DecidableRel G.Adj] :
    2 * satNum G ≤ (G.maxDegree + 1) * indDomNum G :=
  two_mul_satNum_le_card.trans (card_le_mul_indDomNum G.degree_le_maxDegree)

/-- Each edge of a maximal matching meets at most `2Δ - 1` edges, so `|E| ≤ (2Δ - 1) s(G)`. -/
theorem card_edgeFinset_le [Fintype V] [DecidableEq V] [DecidableRel G.Adj] {Δ : ℕ}
    (hΔ : ∀ v, G.degree v ≤ Δ) : G.edgeFinset.card ≤ (2 * Δ - 1) * satNum G := by
  classical
  obtain ⟨M, hM, hcard⟩ := exists_satNum (G := G)
  have hsub : G.edgeFinset ⊆ M.edgeSet.toFinset.biUnion fun e =>
      (univ.filter fun v => v ∈ e).biUnion fun v => G.incidenceFinset v := by
    intro f hf
    induction f using Sym2.ind with
    | h x y =>
      rw [mem_edgeFinset, mem_edgeSet] at hf
      have key : ∀ w, w ∈ M.verts → w ∈ s(x, y) → s(x, y) ∈ M.edgeSet.toFinset.biUnion
          (fun e => (univ.filter fun v => v ∈ e).biUnion fun v => G.incidenceFinset v) := by
        intro w hw hwf
        obtain ⟨z, hz, -⟩ := hM.1 hw
        simp only [mem_biUnion, Set.mem_toFinset, mem_filter, mem_univ, true_and]
        refine ⟨s(w, z), hz, w, Sym2.mem_mk_left _ _, ?_⟩
        rw [mem_incidenceFinset]
        exact ⟨hf, hwf⟩
      rcases ((isMaximalMatching_iff M).1 hM).2 x y hf with h | h
      · exact key x h (Sym2.mem_mk_left _ _)
      · exact key y h (Sym2.mem_mk_right _ _)
  have hb : ∀ e ∈ M.edgeSet.toFinset,
      ((univ.filter fun v => v ∈ e).biUnion fun v => G.incidenceFinset v).card ≤ 2 * Δ - 1 := by
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      rw [Set.mem_toFinset, Subgraph.mem_edgeSet] at he
      have hf : (univ.filter fun v => v ∈ s(x, y)) = {x, y} := by
        ext v; simp
      rw [hf, biUnion_insert, singleton_biUnion]
      have h1 := card_union_add_card_inter (G.incidenceFinset x) (G.incidenceFinset y)
      have h2 : 0 < (G.incidenceFinset x ∩ G.incidenceFinset y).card := by
        refine card_pos.2 ⟨s(x, y), ?_⟩
        rw [mem_inter, mem_incidenceFinset, mem_incidenceFinset]
        exact ⟨⟨he.adj_sub, Sym2.mem_mk_left _ _⟩, ⟨he.adj_sub, Sym2.mem_mk_right _ _⟩⟩
      rw [card_incidenceFinset_eq_degree, card_incidenceFinset_eq_degree] at h1
      have := hΔ x
      have := hΔ y
      omega
  have := (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ _ hb)
  rw [← Set.ncard_eq_toFinset_card', hcard, mul_comm] at this
  exact this

end Defs

/-! ## Paths and cycles -/

section Paths

variable {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ}

/-- `f` lists the vertices of `G` as a path. -/
def IsPathEnum (G : SimpleGraph V) (f : Fin n ≃ V) : Prop :=
  ∀ i j : Fin n, G.Adj (f i) (f j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val

/-- `f` lists the vertices of `G` as a cycle. -/
def IsCycleEnum (G : SimpleGraph V) (f : Fin n ≃ V) : Prop :=
  ∀ i j : Fin n, G.Adj (f i) (f j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
    (i.val = 0 ∧ j.val + 1 = n) ∨ (j.val = 0 ∧ i.val + 1 = n)

private theorem degree_le_two_of_nbrs (f : Fin n ≃ V) (i : Fin n) (a b : ℕ)
    (h : ∀ j : Fin n, G.Adj (f i) (f j) → j.val = a ∨ j.val = b) : G.degree (f i) ≤ 2 := by
  classical
  rw [← card_neighborFinset_eq_degree]
  have hinj : Set.InjOn (fun w => (f.symm w).val) (G.neighborFinset (f i)) :=
    fun x _ y _ hxy => f.symm.injective (Fin.ext hxy)
  refine (card_le_card_of_injOn (t := {a, b}) _ (fun w hw => ?_) hinj).trans card_le_two
  have hw' : G.Adj (f i) w := by simpa using hw
  have := h (f.symm w) (by simpa using hw')
  simpa using this

theorem degree_le_two_of_path {f : Fin n ≃ V} (h : IsPathEnum G f) (v : V) : G.degree v ≤ 2 := by
  obtain ⟨i, rfl⟩ := f.surjective v
  exact degree_le_two_of_nbrs f i (i.val + 1) (i.val - 1) fun j hj => by
    have := (h i j).1 hj
    omega

theorem degree_le_two_of_cycle {f : Fin n ≃ V} (h : IsCycleEnum G f) (hn : 3 ≤ n) (v : V) :
    G.degree v ≤ 2 := by
  obtain ⟨i, rfl⟩ := f.surjective v
  refine degree_le_two_of_nbrs f i (if i.val + 1 = n then 0 else i.val + 1)
    (if i.val = 0 then n - 1 else i.val - 1) fun j hj => ?_
  have := (h i j).1 hj
  have := i.isLt
  have := j.isLt
  split_ifs <;> omega

omit [Fintype V] [DecidableRel G.Adj] in
/-- The vertices `min (3j+1) (n-1)` dominate both the path and the cycle. -/
private theorem indDomNum_le_third (f : Fin n ≃ V) (hn : 1 ≤ n)
    (hsub : ∀ i j : Fin n, i.val + 1 = j.val → G.Adj (f i) (f j))
    (hsup : ∀ i j : Fin n, G.Adj (f i) (f j) → i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
      (i.val = 0 ∧ j.val + 1 = n) ∨ (j.val = 0 ∧ i.val + 1 = n)) :
    indDomNum G ≤ (n + 2) / 3 := by
  let g : Fin ((n + 2) / 3) → V := fun j => f ⟨min (3 * j.val + 1) (n - 1), by omega⟩
  have hD : IsIndepDominating G (Set.range g) := by
    constructor
    · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne hadj
      have h := hsup _ _ hadj
      have hij : i.val ≠ j.val := fun he => hne (by rw [Fin.ext he])
      have := i.isLt
      have := j.isLt
      simp only at h
      omega
    · intro v hv
      obtain ⟨t, rfl⟩ := f.surjective v
      have := t.isLt
      set j : Fin ((n + 2) / 3) := ⟨min (t.val / 3) ((n + 2) / 3 - 1), by omega⟩ with hj
      refine ⟨g j, ⟨j, rfl⟩, ?_⟩
      have hne : min (3 * j.val + 1) (n - 1) ≠ t.val := by
        intro he
        refine hv ⟨j, ?_⟩
        exact congrArg f (Fin.ext he)
      have hcase : min (3 * j.val + 1) (n - 1) + 1 = t.val ∨
          t.val + 1 = min (3 * j.val + 1) (n - 1) := by
        simp only [hj] at hne ⊢
        omega
      rcases hcase with h | h
      · exact hsub _ _ h
      · exact (hsub _ _ h).symm
  refine (indDomNum_le hD).trans ?_
  rw [← Set.image_univ]
  refine (Set.ncard_image_le (Set.toFinite _)).trans ?_
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin]

private theorem indDomNum_eq_third (f : Fin n ≃ V) (hn : 1 ≤ n) (hdeg : ∀ v, G.degree v ≤ 2)
    (hsub : ∀ i j : Fin n, i.val + 1 = j.val → G.Adj (f i) (f j))
    (hsup : ∀ i j : Fin n, G.Adj (f i) (f j) → i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
      (i.val = 0 ∧ j.val + 1 = n) ∨ (j.val = 0 ∧ i.val + 1 = n)) :
    indDomNum G = (n + 2) / 3 := by
  have h1 := indDomNum_le_third f hn hsub hsup
  have h2 := card_le_mul_indDomNum hdeg
  rw [← Fintype.card_congr f, Fintype.card_fin] at h2
  omega

/-- For a path on `n` vertices, `i = ⌈n/3⌉`. -/
theorem indDomNum_of_path {f : Fin n ≃ V} (h : IsPathEnum G f) (hn : 1 ≤ n) :
    indDomNum G = (n + 2) / 3 :=
  indDomNum_eq_third f hn (degree_le_two_of_path h) (fun i j hij => (h i j).2 (Or.inl hij))
    fun i j hadj => by
      have := (h i j).1 hadj
      omega

/-- For a cycle on `n ≥ 3` vertices, `i = ⌈n/3⌉`. -/
theorem indDomNum_of_cycle {f : Fin n ≃ V} (h : IsCycleEnum G f) (hn : 3 ≤ n) :
    indDomNum G = (n + 2) / 3 :=
  indDomNum_eq_third f (by omega) (degree_le_two_of_cycle h hn)
    (fun i j hij => (h i j).2 (Or.inl hij)) fun i j hadj => (h i j).1 hadj

private theorem card_le_edgeFinset [DecidableEq V] (f : Fin n ≃ V) {m : ℕ} (a b : Fin m → Fin n)
    (hadj : ∀ k, G.Adj (f (a k)) (f (b k)))
    (hinj : ∀ k l, s(a k, b k) = s(a l, b l) → k = l) : m ≤ G.edgeFinset.card := by
  have h : Function.Injective fun k => s(f (a k), f (b k)) := by
    intro k l hkl
    refine hinj k l ?_
    apply Sym2.map.injective f.injective
    simpa using hkl
  have := card_le_card_of_injOn (s := (univ : Finset (Fin m))) (t := G.edgeFinset)
    (fun k => s(f (a k), f (b k))) (fun k _ => by simpa using hadj k) h.injOn
  simpa using this

/-- For a path on `n ≥ 2` vertices, `s = ⌈(n-1)/3⌉`. -/
theorem satNum_of_path {f : Fin n ≃ V} (h : IsPathEnum G f) (hn : 2 ≤ n) :
    satNum G = (n - 1 + 2) / 3 := by
  classical
  have hlow := card_edgeFinset_le (G := G) (degree_le_two_of_path h)
  have hE : n - 1 ≤ G.edgeFinset.card := by
    refine card_le_edgeFinset f (fun k => ⟨k.val, by omega⟩) (fun k => ⟨k.val + 1, by omega⟩)
      (fun k => (h _ _).2 (Or.inl rfl)) fun k l hkl => ?_
    simp only [Sym2.eq_iff, Fin.mk.injEq] at hkl
    exact Fin.ext (by omega)
  have hup : satNum G ≤ Fintype.card (Fin ((n - 1 + 2) / 3)) := by
    refine satNum_le_of_cover (fun j => f ⟨min (3 * j.val + 1) (n - 2), by omega⟩)
      (fun j => f ⟨min (3 * j.val + 1) (n - 2) + 1, by omega⟩)
      (fun j => (h _ _).2 (Or.inl rfl)) ?_ ?_
    · rintro (i | i) (j | j) hij <;>
        simp only [Sum.elim_inl, Sum.elim_inr, f.injective.eq_iff, Fin.mk.injEq] at hij <;>
        have := i.isLt <;> have := j.isLt
      · exact congrArg _ (Fin.ext (by omega))
      · omega
      · omega
      · exact congrArg _ (Fin.ext (by omega))
    · intro u v huv
      obtain ⟨x, rfl⟩ := f.surjective u
      obtain ⟨y, rfl⟩ := f.surjective v
      have hxy := (h x y).1 huv
      have := x.isLt
      have := y.isLt
      have key : ∀ t : ℕ, t + 1 < n → ∃ j : Fin ((n - 1 + 2) / 3),
          ∃ z : Fin n, (z.val = t ∨ z.val = t + 1) ∧
          (min (3 * j.val + 1) (n - 2) = z.val ∨ min (3 * j.val + 1) (n - 2) + 1 = z.val) := by
        intro t ht
        refine ⟨⟨min (t / 3) ((n - 1 + 2) / 3 - 1), by omega⟩, ?_⟩
        simp only
        set a := min (3 * min (t / 3) ((n - 1 + 2) / 3 - 1) + 1) (n - 2) with ha
        have h1 : a ≤ t + 1 := by omega
        have h2 : t ≤ a + 1 := by omega
        have h3 : a + 1 < n := by omega
        by_cases hc : a ≤ t
        · exact ⟨⟨t, by omega⟩, Or.inl rfl, by simp only; omega⟩
        · exact ⟨⟨t + 1, ht⟩, Or.inr rfl, by simp only; omega⟩
      obtain ⟨j, z, hz, hj⟩ := key (min x.val y.val) (by omega)
      have hz' : z = x ∨ z = y := by
        rcases hz with hz | hz
        · rcases Nat.le_total x.val y.val with hl | hl
          · exact Or.inl (Fin.ext (by omega))
          · exact Or.inr (Fin.ext (by omega))
        · rcases Nat.le_total x.val y.val with hl | hl
          · exact Or.inr (Fin.ext (by omega))
          · exact Or.inl (Fin.ext (by omega))
      have hcov : ∃ i : Fin ((n - 1 + 2) / 3),
          f ⟨min (3 * i.val + 1) (n - 2), by omega⟩ = f z ∨
          f ⟨min (3 * i.val + 1) (n - 2) + 1, by omega⟩ = f z :=
        ⟨j, hj.imp (fun e => congrArg f (Fin.ext e)) (fun e => congrArg f (Fin.ext e))⟩
      rcases hz' with rfl | rfl
      · exact Or.inl hcov
      · exact Or.inr hcov
  rw [Fintype.card_fin] at hup
  omega

/-- For a cycle on `n ≥ 3` vertices, `s = ⌈n/3⌉`. -/
theorem satNum_of_cycle {f : Fin n ≃ V} (h : IsCycleEnum G f) (hn : 3 ≤ n) :
    satNum G = (n + 2) / 3 := by
  classical
  have hlow := card_edgeFinset_le (G := G) (degree_le_two_of_cycle h hn)
  have hE : n ≤ G.edgeFinset.card := by
    refine card_le_edgeFinset f id
      (fun k => if hk : k.val + 1 < n then ⟨k.val + 1, hk⟩ else ⟨0, by omega⟩)
      (fun k => (h _ _).2 ?_) fun k l hkl => ?_
    · simp only [id]
      have := k.isLt
      split_ifs <;> dsimp only <;> omega
    · have := k.isLt
      have := l.isLt
      simp only [id, Sym2.eq_iff, Fin.ext_iff] at hkl
      apply Fin.ext
      split_ifs at hkl <;> simp only at hkl <;> omega
  have hup : satNum G ≤ Fintype.card (Fin ((n + 2) / 3)) := by
    refine satNum_le_of_cover (fun j => f ⟨min (3 * j.val) (n - 2), by omega⟩)
      (fun j => f ⟨min (3 * j.val) (n - 2) + 1, by omega⟩)
      (fun j => (h _ _).2 (Or.inl rfl)) ?_ ?_
    · rintro (i | i) (j | j) hij <;>
        simp only [Sum.elim_inl, Sum.elim_inr, f.injective.eq_iff, Fin.mk.injEq] at hij <;>
        have := i.isLt <;> have := j.isLt
      · exact congrArg _ (Fin.ext (by omega))
      · omega
      · omega
      · exact congrArg _ (Fin.ext (by omega))
    · intro u v huv
      obtain ⟨x, rfl⟩ := f.surjective u
      obtain ⟨y, rfl⟩ := f.surjective v
      have hxy := (h x y).1 huv
      have := x.isLt
      have := y.isLt
      have key : ∀ t : ℕ, t + 1 < n → ∃ j : Fin ((n + 2) / 3),
          ∃ z : Fin n, (z.val = t ∨ z.val = t + 1) ∧
          (min (3 * j.val) (n - 2) = z.val ∨ min (3 * j.val) (n - 2) + 1 = z.val) := by
        intro t ht
        refine ⟨⟨min ((t + 1) / 3) ((n + 2) / 3 - 1), by omega⟩, ?_⟩
        simp only
        set a := min (3 * min ((t + 1) / 3) ((n + 2) / 3 - 1)) (n - 2) with ha
        have h1 : a ≤ t + 1 := by omega
        have h2 : t ≤ a + 1 := by omega
        have h3 : a + 1 < n := by omega
        by_cases hc : a ≤ t
        · exact ⟨⟨t, by omega⟩, Or.inl rfl, by simp only; omega⟩
        · exact ⟨⟨t + 1, ht⟩, Or.inr rfl, by simp only; omega⟩
      have hcov : ∀ t : ℕ, t + 1 < n → ∃ z : Fin n, (z.val = t ∨ z.val = t + 1) ∧
          ∃ i : Fin ((n + 2) / 3), f ⟨min (3 * i.val) (n - 2), by omega⟩ = f z ∨
            f ⟨min (3 * i.val) (n - 2) + 1, by omega⟩ = f z := by
        intro t ht
        obtain ⟨j, z, hz, hj⟩ := key t ht
        exact ⟨z, hz, j, hj.imp (fun e => congrArg f (Fin.ext e)) (fun e => congrArg f (Fin.ext e))⟩
      by_cases hwrap : (x.val = 0 ∧ y.val + 1 = n) ∨ (y.val = 0 ∧ x.val + 1 = n)
      · have h0 : ∃ i : Fin ((n + 2) / 3), f ⟨min (3 * i.val) (n - 2), by omega⟩ =
            f ⟨0, by omega⟩ ∨ f ⟨min (3 * i.val) (n - 2) + 1, by omega⟩ = f ⟨0, by omega⟩ :=
          ⟨⟨0, by omega⟩, Or.inl (congrArg f (Fin.ext (by simp)))⟩
        rcases hwrap with ⟨hx, -⟩ | ⟨hy, -⟩
        · have : x = ⟨0, by omega⟩ := Fin.ext hx
          exact Or.inl (this ▸ h0)
        · have : y = ⟨0, by omega⟩ := Fin.ext hy
          exact Or.inr (this ▸ h0)
      · obtain ⟨z, hz, hc⟩ := hcov (min x.val y.val) (by omega)
        have hz' : z = x ∨ z = y := by
          rcases hz with hz | hz
          · rcases Nat.le_total x.val y.val with hl | hl
            · exact Or.inl (Fin.ext (by omega))
            · exact Or.inr (Fin.ext (by omega))
          · rcases Nat.le_total x.val y.val with hl | hl
            · exact Or.inr (Fin.ext (by omega))
            · exact Or.inl (Fin.ext (by omega))
        rcases hz' with rfl | rfl
        · exact Or.inl hc
        · exact Or.inr hc
  rw [Fintype.card_fin] at hup
  omega

/-- A connected graph of maximum degree at most two is a path or a cycle. -/
theorem exists_path_or_cycle_enum (hc : G.Connected) (hdeg : ∀ v, G.degree v ≤ 2) :
    ∃ (n : ℕ) (f : Fin n ≃ V), IsPathEnum G f ∨ (3 ≤ n ∧ IsCycleEnum G f) := by
  classical
  obtain ⟨v₀⟩ := hc.nonempty
  set S : Set ℕ := {k | ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length = k} with hS
  have hne : S.Nonempty := ⟨0, v₀, v₀, .nil, Walk.IsPath.nil, rfl⟩
  have hbdd : BddAbove S := ⟨Fintype.card V, by
    rintro k ⟨u, v, p, hp, rfl⟩
    exact hp.length_lt.le⟩
  obtain ⟨u, v, p, hp, hlen⟩ := Nat.sSup_mem hne hbdd
  have hmax : ∀ (a b : V) (q : G.Walk a b), q.IsPath → q.length ≤ p.length := by
    intro a b q hq
    rw [hlen]
    exact le_csSup hbdd ⟨a, b, q, hq, rfl⟩
  -- three distinct neighbours are impossible
  have three : ∀ w a b c : V, G.Adj w a → G.Adj w b → G.Adj w c → a ≠ b → a ≠ c → b ≠ c →
      False := by
    intro w a b c ha hb hc' hab hac hbc
    have hsub : ({a, b, c} : Finset V) ⊆ G.neighborFinset w := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> simpa
    have := card_le_card hsub
    rw [card_insert_of_notMem (by simp [hab, hac]), card_pair hbc,
      card_neighborFinset_eq_degree] at this
    have := hdeg w
    omega
  have hinj : ∀ i j, i ≤ p.length → j ≤ p.length → p.getVert i = p.getVert j → i = j :=
    fun i j hi hj h => hp.getVert_injOn hi hj h
  have closed : ∀ i ≤ p.length, ∀ z, G.Adj (p.getVert i) z → z ∈ p.support := by
    intro i hi z hz
    by_contra hzs
    rcases Nat.eq_zero_or_pos i with rfl | hi0
    · rw [Walk.getVert_zero] at hz
      have := hmax _ _ (Walk.cons hz.symm p) ((Walk.cons_isPath_iff _ _).2 ⟨hp, hzs⟩)
      simp at this
    rcases eq_or_lt_of_le hi with rfl | hil
    · rw [Walk.getVert_length] at hz
      have := hmax _ _ (p.concat hz) (hp.concat hzs hz)
      simp at this
    have h1 : G.Adj (p.getVert i) (p.getVert (i - 1)) := by
      have := p.adj_getVert_succ (i := i - 1) (by omega)
      rw [Nat.sub_add_cancel hi0] at this
      exact this.symm
    have h2 := p.adj_getVert_succ hil
    have hz' : ∀ j, z ≠ p.getVert j := fun j h => hzs (h ▸ p.getVert_mem_support j)
    exact three _ _ _ _ h1 h2 hz (fun h => by
      have := hinj (i - 1) (i + 1) (by omega) (by omega) h
      omega) (hz' _).symm (hz' _).symm
  have all : ∀ w, w ∈ p.support := by
    have step : ∀ (a b : V) (q : G.Walk a b), a ∈ p.support → b ∈ p.support := by
      intro a b q
      induction q with
      | nil => exact id
      | cons h q ih =>
        intro ha
        obtain ⟨i, hi, hil⟩ := Walk.mem_support_iff_exists_getVert.1 ha
        exact ih (closed i hil _ (hi ▸ h))
    intro w
    obtain ⟨q⟩ := hc.preconnected u w
    exact step _ _ q p.start_mem_support
  let g : Fin (p.length + 1) → V := fun i => p.getVert i.val
  have hg : Function.Bijective g := by
    constructor
    · intro i j h
      exact Fin.ext (hinj _ _ (by omega) (by omega) h)
    · intro w
      obtain ⟨i, hi, hil⟩ := Walk.mem_support_iff_exists_getVert.1 (all w)
      exact ⟨⟨i, by omega⟩, hi⟩
  set f := Equiv.ofBijective g hg with hf
  have hfa : ∀ i, f i = p.getVert i.val := fun _ => rfl
  have hsucc : ∀ i j : Fin (p.length + 1), i.val + 1 = j.val → G.Adj (f i) (f j) := by
    intro i j h
    rw [hfa, hfa, ← h]
    exact p.adj_getVert_succ (by omega)
  have chord : ∀ i j : Fin (p.length + 1), i.val + 1 < j.val → G.Adj (f i) (f j) →
      i.val = 0 ∧ j.val + 1 = p.length + 1 := by
    intro i j hij hadj
    have := j.isLt
    have ne : ∀ x y : Fin (p.length + 1), x.val ≠ y.val → f x ≠ f y :=
      fun x y h e => h (congrArg Fin.val (f.injective e))
    constructor
    · by_contra hi0
      refine three (f i) (f ⟨i.val - 1, by omega⟩) (f ⟨i.val + 1, by omega⟩) (f j)
        (hsucc ⟨i.val - 1, by omega⟩ i (by simp only; omega)).symm
        (hsucc i ⟨i.val + 1, by omega⟩ rfl) hadj (ne _ _ ?_) (ne _ _ ?_) (ne _ _ ?_) <;>
        simp only <;> omega
    · by_contra hj
      refine three (f j) (f ⟨j.val - 1, by omega⟩) (f ⟨j.val + 1, by omega⟩) (f i)
        (hsucc ⟨j.val - 1, by omega⟩ j (by simp only; omega)).symm
        (hsucc j ⟨j.val + 1, by omega⟩ rfl) hadj.symm (ne _ _ ?_) (ne _ _ ?_) (ne _ _ ?_) <;>
        simp only <;> omega
  have hcases : ∀ i j : Fin (p.length + 1), G.Adj (f i) (f j) →
      i.val + 1 = j.val ∨ j.val + 1 = i.val ∨
      (i.val + 1 < j.val ∧ i.val = 0 ∧ j.val + 1 = p.length + 1) ∨
      (j.val + 1 < i.val ∧ j.val = 0 ∧ i.val + 1 = p.length + 1) := by
    intro i j hadj
    have hij : i.val ≠ j.val := fun h => by
      rw [Fin.ext h] at hadj
      exact G.irrefl hadj
    rcases Nat.lt_or_ge (i.val + 1) j.val with h | h
    · exact Or.inr (Or.inr (Or.inl ⟨h, chord i j h hadj⟩))
    rcases Nat.lt_or_ge (j.val + 1) i.val with h' | h'
    · exact Or.inr (Or.inr (Or.inr ⟨h', chord j i h' hadj.symm⟩))
    omega
  refine ⟨p.length + 1, f, ?_⟩
  by_cases hch : ∃ i j : Fin (p.length + 1), i.val + 1 < j.val ∧ G.Adj (f i) (f j)
  · obtain ⟨a, b, hab, hadj⟩ := hch
    obtain ⟨ha, hb⟩ := chord a b hab hadj
    have := b.isLt
    refine Or.inr ⟨by omega, fun i j => ⟨fun h => ?_, fun h => ?_⟩⟩
    · rcases hcases i j h with h | h | ⟨-, h⟩ | ⟨-, h⟩
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
    · rcases h with h | h | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact hsucc i j h
      · exact (hsucc j i h).symm
      · have e1 : i = a := Fin.ext (by omega)
        have e2 : j = b := Fin.ext (by omega)
        rw [e1, e2]
        exact hadj
      · have e1 : j = a := Fin.ext (by omega)
        have e2 : i = b := Fin.ext (by omega)
        rw [e1, e2]
        exact hadj.symm
  · refine Or.inl fun i j => ⟨fun h => ?_, fun h => ?_⟩
    · rcases hcases i j h with h' | h' | ⟨h', -⟩ | ⟨h', -⟩
      · exact Or.inl h'
      · exact Or.inr h'
      · exact absurd ⟨i, j, h', h⟩ hch
      · exact absurd ⟨j, i, h', h.symm⟩ hch
    · rcases h with h | h
      · exact hsucc i j h
      · exact (hsucc j i h).symm

end Paths

/-- The values for Mathlib's path graph. -/
theorem pathGraph_values (n : ℕ) (hn : 2 ≤ n) :
    indDomNum (pathGraph n) = (n + 2) / 3 ∧ satNum (pathGraph n) = (n - 1 + 2) / 3 := by
  classical
  have h : IsPathEnum (pathGraph n) (Equiv.refl (Fin n)) := fun i j => by
    simp [pathGraph_adj]
  exact ⟨indDomNum_of_path h (by omega), satNum_of_path h hn⟩

/-- The values for Mathlib's cycle graph. -/
theorem cycleGraph_values (n : ℕ) (hn : 3 ≤ n) :
    indDomNum (cycleGraph n) = (n + 2) / 3 ∧ satNum (cycleGraph n) = (n + 2) / 3 := by
  classical
  have h : IsCycleEnum (cycleGraph n) (Equiv.refl (Fin n)) := fun i j => by
    have sub : ∀ x y : Fin n, (x - y).val = if y.val ≤ x.val then x.val - y.val
        else n + x.val - y.val := fun x y => by
      have := x.isLt
      have := y.isLt
      rw [Fin.val_sub]
      split_ifs
      · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      · rw [Nat.mod_eq_of_lt (by omega)]
        omega
    simp only [Equiv.refl_apply]
    rw [cycleGraph_adj', sub, sub]
    have := i.isLt
    have := j.isLt
    split_ifs <;> omega
  exact ⟨indDomNum_of_cycle h hn, satNum_of_cycle h hn⟩

/-! ## The conjectured inequality -/

/-- The conjectured inequality `s(G) ≤ ⌈Δ(G) i(G) / 2⌉`. -/
def AchourBound {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  satNum G ≤ ⌈((G.maxDegree * indDomNum G : ℕ) : ℚ) / 2⌉₊

theorem ceil_half (m : ℕ) : ⌈(m : ℚ) / 2⌉₊ = (m + 1) / 2 := by
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' m
  · rw [show ((2 * k : ℕ) : ℚ) / 2 = (k : ℚ) by push_cast; ring, Nat.ceil_natCast]
    omega
  · rw [show (2 * k + 1 + 1) / 2 = k + 1 by omega, Nat.ceil_eq_iff (by omega)]
    push_cast
    constructor <;> linarith

/-- **Theorem 3.** The inequality holds for connected graphs of maximum degree `1` or `2`. -/
theorem theorem_three {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (h1 : 1 ≤ G.maxDegree) (h2 : G.maxDegree ≤ 2) : AchourBound G := by
  classical
  unfold AchourBound
  rw [ceil_half]
  obtain ⟨n, f, h | ⟨hn, h⟩⟩ :=
    exists_path_or_cycle_enum hc fun v => (G.degree_le_maxDegree v).trans h2
  · have : Nonempty V := hc.nonempty
    have hn2 : 2 ≤ n := by
      by_contra hn
      have h0 : G.maxDegree ≤ 0 := by
        refine G.maxDegree_le_of_forall_degree_le 0 fun v => ?_
        rw [Nat.le_zero, degree_eq_zero]
        intro w hvw
        have := (h (f.symm v) (f.symm w)).1 (by simpa using hvw)
        have := (f.symm v).isLt
        have := (f.symm w).isLt
        omega
      omega
    rw [satNum_of_path h hn2, indDomNum_of_path h (by omega)]
    rcases Nat.eq_or_lt_of_le h1 with h1' | h1'
    · have hn3 : n = 2 := by
        by_contra hn3
        have hsub : ({f ⟨0, by omega⟩, f ⟨2, by omega⟩} : Finset V) ⊆
            G.neighborFinset (f ⟨1, by omega⟩) := by
          intro x hx
          rw [mem_insert, mem_singleton] at hx
          rw [mem_neighborFinset]
          rcases hx with rfl | rfl
          · exact (h _ _).2 (Or.inr rfl)
          · exact (h _ _).2 (Or.inl rfl)
        have := card_le_card hsub
        rw [card_pair (f.injective.ne (by simp)), card_neighborFinset_eq_degree] at this
        have := G.degree_le_maxDegree (f ⟨1, by omega⟩)
        omega
      subst hn3
      rw [← h1']
    · have e : G.maxDegree = 2 := by omega
      rw [e]
      omega
  · rw [satNum_of_cycle h hn, indDomNum_of_cycle h hn]
    have e : G.maxDegree = 2 := by
      refine le_antisymm h2 ?_
      have hsub : ({f ⟨1, by omega⟩, f ⟨n - 1, by omega⟩} : Finset V) ⊆
          G.neighborFinset (f ⟨0, by omega⟩) := by
        intro x hx
        rw [mem_insert, mem_singleton] at hx
        rw [mem_neighborFinset]
        rcases hx with rfl | rfl
        · exact (h _ _).2 (Or.inl rfl)
        · exact (h _ _).2 (Or.inr (Or.inr (Or.inl ⟨rfl, by simp only; omega⟩)))
      have := card_le_card hsub
      rw [card_pair (f.injective.ne (by simp only [ne_eq, Fin.mk.injEq]; omega)),
        card_neighborFinset_eq_degree] at this
      exact this.trans (G.degree_le_maxDegree _)
    rw [e]
    omega

/-- Connectedness cannot be dropped: two disjoint edges violate the inequality. -/
theorem two_disjoint_edges :
    ∃ (G : SimpleGraph (Fin 4)) (_ : DecidableRel G.Adj),
      G.maxDegree = 1 ∧ indDomNum G = 2 ∧ satNum G = 2 ∧ ¬ AchourBound G := by
  let G : SimpleGraph (Fin 4) := SimpleGraph.fromRel fun a b => a.val / 2 = b.val / 2
  have hdec : DecidableRel G.Adj := fun a b => decidable_of_iff _ (fromRel_adj _ a b).symm
  have hdeg : ∀ v, G.degree v = 1 := by
    have : ∀ v : Fin 4, (univ.filter fun w : Fin 4 =>
        v ≠ w ∧ (v.val / 2 = w.val / 2 ∨ w.val / 2 = v.val / 2)).card = 1 := by decide
    intro v
    rw [← card_neighborFinset_eq_degree, ← this v]
    congr 1
    ext w
    rw [mem_neighborFinset, mem_filter]
    simp [G]
  have hΔ : G.maxDegree = 1 :=
    le_antisymm (G.maxDegree_le_of_forall_degree_le 1 fun v => (hdeg v).le)
      ((hdeg 0) ▸ G.degree_le_maxDegree 0)
  have hi : indDomNum G = 2 := by
    have h1 := card_le_mul_indDomNum (G := G) (Δ := 1) fun v => (hdeg v).le
    rw [Fintype.card_fin] at h1
    have hD : IsIndepDominating G ({0, 2} : Set (Fin 4)) := by
      constructor
      · rintro a ha b hb hab hadj
        simp only [G, fromRel_adj] at hadj
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp at hab hadj
      · intro v hv
        fin_cases v
        · simp at hv
        · exact ⟨0, by simp, by simp [G]⟩
        · simp at hv
        · exact ⟨2, by simp, by simp [G]⟩
    have h2 := indDomNum_le hD
    rw [Set.ncard_pair (by decide)] at h2
    omega
  have hs : satNum G = 2 := by
    have h1 := card_edgeFinset_le (G := G) (Δ := 1) fun v => (hdeg v).le
    have h2 := G.sum_degrees_eq_twice_card_edges
    simp only [hdeg, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h2
    have h3 := two_mul_satNum_le_card (G := G)
    rw [Fintype.card_fin] at h3
    omega
  refine ⟨G, hdec, hΔ, hi, hs, ?_⟩
  unfold AchourBound
  rw [ceil_half, hΔ, hi, hs]
  omega

/-! ## The counterexamples -/

/-- The vertices of a lobe: the two sides `X`, `Y` of `K_{d,d}` and the three path vertices. -/
abbrev LV (d : ℕ) := (Fin d ⊕ Fin d) ⊕ Fin 3

/-- The `i`-th vertex of the side `X`; `X 0` is the vertex `a`. -/
@[match_pattern] abbrev X {d : ℕ} (i : Fin d) : LV d := .inl (.inl i)
/-- The `j`-th vertex of the side `Y`; `Y 0` is the vertex `b`. -/
@[match_pattern] abbrev Y {d : ℕ} (j : Fin d) : LV d := .inl (.inr j)
/-- The path vertex `p`. -/
@[match_pattern] abbrev P {d : ℕ} : LV d := .inr 0
/-- The path vertex `w`. -/
@[match_pattern] abbrev W {d : ℕ} : LV d := .inr 1
/-- The path vertex `q`. -/
@[match_pattern] abbrev Q {d : ℕ} : LV d := .inr 2

/-- Adjacency inside a lobe: `K_{d,d}` without `ab`, plus the path `a p w q b`. -/
def lobeAdj {d : ℕ} : LV d → LV d → Prop
  | X i, Y j => ¬ (i.val = 0 ∧ j.val = 0)
  | Y j, X i => ¬ (i.val = 0 ∧ j.val = 0)
  | X i, P => i.val = 0
  | P, X i => i.val = 0
  | P, W => True
  | W, P => True
  | W, Q => True
  | Q, W => True
  | Q, Y j => j.val = 0
  | Y j, Q => j.val = 0
  | _, _ => False

theorem lobeAdj_symm {d : ℕ} (u v : LV d) : lobeAdj u v → lobeAdj v u := by
  rcases u with (i | i) | a <;> rcases v with (j | j) | b <;>
    (try fin_cases a) <;> (try fin_cases b) <;> exact id

theorem lobeAdj_irrefl {d : ℕ} (u : LV d) : ¬ lobeAdj u u := by
  rcases u with (i | i) | a <;> (try fin_cases a) <;> exact id

/-- A vertex of the chain: `(c, none)` is the vertex `v` of copy `c`, and `(c, some (l, u))`
is the vertex `u` of lobe `l` of copy `c`. -/
abbrev CV (N d : ℕ) := Fin N × Option (Fin d × LV d)

/-- Lobe `l` of copy `c` supplies `p₂`, lobe `l'` of the next copy supplies `p₁`. -/
def Link {N d : ℕ} (c : Fin N) (l : Fin d) (c' : Fin N) (l' : Fin d) : Prop :=
  c'.val = c.val + 1 ∧ l.val = 1 ∧ l'.val = 0

/-- Adjacency in the chain. -/
def chainAdj {N d : ℕ} : CV N d → CV N d → Prop
  | (c, none), (c', some (_, u)) => c = c' ∧ u = W
  | (c, some (_, u)), (c', none) => c = c' ∧ u = W
  | (c, some (l, u)), (c', some (l', u')) =>
      (c = c' ∧ l = l' ∧ lobeAdj u u') ∨ (u = P ∧ u' = P ∧ (Link c l c' l' ∨ Link c' l' c l))
  | (_, none), (_, none) => False

/-- `chain N d` is `N` copies of `G_d` joined in a row. -/
def chain (N d : ℕ) : SimpleGraph (CV N d) where
  Adj := chainAdj
  symm := ⟨by
    rintro ⟨c, _ | ⟨l, u⟩⟩ ⟨c', _ | ⟨l', u'⟩⟩ h
    · exact h
    · exact ⟨h.1.symm, h.2⟩
    · exact ⟨h.1.symm, h.2⟩
    · rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact Or.inl ⟨h1.symm, h2.symm, lobeAdj_symm _ _ h3⟩
      · exact Or.inr ⟨h2, h1, h3.symm⟩⟩
  loopless := ⟨by
    rintro ⟨c, _ | ⟨l, u⟩⟩ h
    · exact h
    · rcases h with ⟨-, -, h⟩ | ⟨-, -, h | h⟩
      · exact lobeAdj_irrefl _ h
      · exact absurd h.1 (by omega)
      · exact absurd h.1 (by omega)⟩

/-- The graph `G_d` of Theorem 1. -/
abbrev lobeGraph (d : ℕ) : SimpleGraph (CV 1 d) := chain 1 d

variable {N d : ℕ}

theorem adj_hub_lobe (c c' : Fin N) (l : Fin d) (u : LV d) :
    (chain N d).Adj (c, none) (c', some (l, u)) ↔ c = c' ∧ u = W := Iff.rfl

theorem adj_lobe_hub (c c' : Fin N) (l : Fin d) (u : LV d) :
    (chain N d).Adj (c, some (l, u)) (c', none) ↔ c = c' ∧ u = W := Iff.rfl

theorem adj_lobe_lobe (c c' : Fin N) (l l' : Fin d) (u u' : LV d) :
    (chain N d).Adj (c, some (l, u)) (c', some (l', u')) ↔
      (c = c' ∧ l = l' ∧ lobeAdj u u') ∨
        (u = P ∧ u' = P ∧ (Link c l c' l' ∨ Link c' l' c l)) := Iff.rfl

theorem not_adj_hub_hub (c c' : Fin N) : ¬ (chain N d).Adj (c, none) (c', none) := id

theorem card_CV : Fintype.card (CV N d) = N * ((d + 1) * (2 * d + 1)) := by
  simp only [CV, LV, Fintype.card_prod, Fintype.card_option, Fintype.card_sum, Fintype.card_fin]
  ring

private theorem degree_le_image {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    [DecidableEq V] (v : V) {k m : ℕ} (g : Fin k → V) (hk : k ≤ m)
    (h : ∀ x, G.Adj v x → ∃ i, g i = x) : G.degree v ≤ m := by
  rw [← card_neighborFinset_eq_degree]
  have hsub : G.neighborFinset v ⊆ univ.image g := by
    intro x hx
    obtain ⟨i, hi⟩ := h x (by simpa using hx)
    exact mem_image.2 ⟨i, mem_univ _, hi⟩
  exact (card_le_card hsub).trans (card_image_le.trans (by simpa))

theorem degree_chain_le (hd : 3 ≤ d) [DecidableRel (chain N d).Adj] (v : CV N d) :
    (chain N d).degree v ≤ d := by
  have z : 0 < d := by omega
  obtain ⟨c, _ | ⟨l, (i | j) | a⟩⟩ := v
  · refine degree_le_image _ _ (fun l : Fin d => ((c, some (l, W)) : CV N d)) le_rfl ?_
    rintro ⟨c', _ | ⟨l', u'⟩⟩ h
    · exact absurd h (not_adj_hub_hub _ _)
    · obtain ⟨rfl, rfl⟩ := (adj_hub_lobe _ _ _ _).1 h
      exact ⟨l', rfl⟩
  · refine degree_le_image _ _ (fun j : Fin d =>
      ((c, some (l, if i.val = 0 ∧ j.val = 0 then P else Y j)) : CV N d)) le_rfl ?_
    rintro ⟨c', _ | ⟨l', u'⟩⟩ h
    · exact absurd ((adj_lobe_hub _ _ _ _).1 h).2 (by simp)
    have k := (adj_lobe_lobe _ _ _ _ _ _).1 h
    clear h
    rcases k with ⟨rfl, rfl, h⟩ | ⟨h, -⟩
    swap
    · exact absurd h (by simp)
    rcases u' with (i' | j') | a
    · exact h.elim
    · have h' : ¬ (i.val = 0 ∧ j'.val = 0) := h
      exact ⟨j', by simp only [ite_eq_right h']⟩
    · fin_cases a
      · have h' : i.val = 0 := h
        exact ⟨⟨0, z⟩, by simp [h']⟩
      · exact h.elim
      · exact h.elim
  · refine degree_le_image _ _ (fun i : Fin d =>
      ((c, some (l, if i.val = 0 ∧ j.val = 0 then Q else X i)) : CV N d)) le_rfl ?_
    rintro ⟨c', _ | ⟨l', u'⟩⟩ h
    · exact absurd ((adj_lobe_hub _ _ _ _).1 h).2 (by simp)
    have k := (adj_lobe_lobe _ _ _ _ _ _).1 h
    clear h
    rcases k with ⟨rfl, rfl, h⟩ | ⟨h, -⟩
    swap
    · exact absurd h (by simp)
    rcases u' with (i' | j') | a
    · have h' : ¬ (i'.val = 0 ∧ j.val = 0) := h
      exact ⟨i', by simp only [ite_eq_right h']⟩
    · exact h.elim
    · fin_cases a
      · exact h.elim
      · exact h.elim
      · have h' : j.val = 0 := h
        exact ⟨⟨0, z⟩, by simp [h']⟩
  fin_cases a
  · -- the vertex `p`: neighbours `a`, `w` and at most one link
    have hlink : ∃ y : CV N d, ∀ c' l', (Link c l c' l' ∨ Link c' l' c l) →
        (c', some (l', P)) = y := by
      by_cases h : ∃ c' l', Link c l c' l' ∨ Link c' l' c l
      · obtain ⟨c₀, l₀, h₀⟩ := h
        refine ⟨(c₀, some (l₀, P)), fun c' l' h => ?_⟩
        unfold Link at h h₀
        have e1 : c' = c₀ := Fin.ext (by omega)
        have e2 : l' = l₀ := Fin.ext (by omega)
        rw [e1, e2]
      · exact ⟨(c, none), fun c' l' h' => absurd ⟨c', l', h'⟩ h⟩
    obtain ⟨y, hy⟩ := hlink
    refine degree_le_image _ _ ![((c, some (l, X ⟨0, z⟩)) : CV N d), (c, some (l, W)), y] hd ?_
    rintro ⟨c', _ | ⟨l', u'⟩⟩ h
    · exact absurd ((adj_lobe_hub _ _ _ _).1 h).2 (by simp)
    have k := (adj_lobe_lobe _ _ _ _ _ _).1 h
    clear h
    rcases k with ⟨rfl, rfl, h⟩ | ⟨-, rfl, h⟩
    swap
    · exact ⟨2, (hy _ _ h).symm⟩
    rcases u' with (i' | j') | a
    · have h' : i'.val = 0 := h
      have : i' = ⟨0, z⟩ := Fin.ext h'
      exact ⟨0, by subst this; rfl⟩
    · exact h.elim
    · fin_cases a
      · exact h.elim
      · exact ⟨1, rfl⟩
      · exact h.elim
  · -- the vertex `w`: neighbours `v`, `p`, `q`
    refine degree_le_image _ _
      ![((c, none) : CV N d), (c, some (l, P)), (c, some (l, Q))] hd ?_
    rintro ⟨c', _ | ⟨l', u'⟩⟩ h
    · obtain ⟨rfl, -⟩ := (adj_lobe_hub _ _ _ _).1 h
      exact ⟨0, rfl⟩
    have k := (adj_lobe_lobe _ _ _ _ _ _).1 h
    clear h
    rcases k with ⟨rfl, rfl, h⟩ | ⟨h, -⟩
    swap
    · exact absurd h (by simp)
    rcases u' with (i' | j') | a
    · exact h.elim
    · exact h.elim
    · fin_cases a
      · exact ⟨1, rfl⟩
      · exact h.elim
      · exact ⟨2, rfl⟩
  · -- the vertex `q`: neighbours `b`, `w`
    refine degree_le_image _ _
      ![((c, some (l, Y ⟨0, z⟩)) : CV N d), (c, some (l, W))] (show 2 ≤ d by omega) ?_
    rintro ⟨c', _ | ⟨l', u'⟩⟩ h
    · exact absurd ((adj_lobe_hub _ _ _ _).1 h).2 (by simp)
    have k := (adj_lobe_lobe _ _ _ _ _ _).1 h
    clear h
    rcases k with ⟨rfl, rfl, h⟩ | ⟨h, -⟩
    swap
    · exact absurd h (by simp)
    rcases u' with (i' | j') | a
    · exact h.elim
    · have h' : j'.val = 0 := h
      have : j' = ⟨0, z⟩ := Fin.ext h'
      exact ⟨0, by subst this; rfl⟩
    · fin_cases a
      · exact h.elim
      · exact ⟨1, rfl⟩
      · exact h.elim

theorem maxDegree_chain (hd : 3 ≤ d) (hN : 1 ≤ N) [DecidableRel (chain N d).Adj] :
    (chain N d).maxDegree = d := by
  refine le_antisymm ((chain N d).maxDegree_le_of_forall_degree_le d (degree_chain_le hd)) ?_
  set c : Fin N := ⟨0, by omega⟩
  set l : Fin d := ⟨0, by omega⟩
  set i : Fin d := ⟨1, by omega⟩
  refine le_trans ?_ ((chain N d).degree_le_maxDegree (c, some (l, X i)))
  rw [← card_neighborFinset_eq_degree]
  have := card_le_card_of_injOn (s := (univ : Finset (Fin d)))
    (t := (chain N d).neighborFinset (c, some (l, X i)))
    (fun j => ((c, some (l, Y j)) : CV N d)) (fun j _ => by
      rw [mem_coe, mem_neighborFinset, adj_lobe_lobe]
      refine Or.inl ⟨rfl, rfl, ?_⟩
      change ¬ (i.val = 0 ∧ j.val = 0)
      simp [i]) (fun x _ y _ h => by simpa using h)
  simpa using this

theorem connected_chain (hd : 3 ≤ d) (hN : 1 ≤ N) : (chain N d).Connected := by
  have z : 0 < d := by omega
  have o : 1 < d := by omega
  have step : ∀ {a b : CV N d}, (chain N d).Adj a b → (chain N d).Reachable a b :=
    fun h => h.reachable
  have lobe : ∀ (c : Fin N) (l : Fin d) (u : LV d),
      (chain N d).Reachable (c, none) (c, some (l, u)) := by
    intro c l u
    have hw : (chain N d).Reachable (c, none) (c, some (l, W)) := step ⟨rfl, rfl⟩
    have inl : ∀ u u' : LV d, lobeAdj u u' → (chain N d).Reachable (c, none) (c, some (l, u)) →
        (chain N d).Reachable (c, none) (c, some (l, u')) :=
      fun u u' h r => r.trans (step (Or.inl ⟨rfl, rfl, h⟩))
    have hp := inl W P trivial hw
    have hq := inl W Q trivial hw
    have ha := inl P (X ⟨0, z⟩) rfl hp
    have hb := inl Q (Y ⟨0, z⟩) rfl hq
    have hy : ∀ j : Fin d, (chain N d).Reachable (c, none) (c, some (l, Y j)) := by
      intro j
      by_cases hj : j.val = 0
      · have : j = ⟨0, z⟩ := Fin.ext hj
        exact this ▸ hb
      · exact inl (X ⟨0, z⟩) (Y j) (fun h => hj h.2) ha
    have hx : ∀ i : Fin d, (chain N d).Reachable (c, none) (c, some (l, X i)) := by
      intro i
      by_cases hi : i.val = 0
      · have : i = ⟨0, z⟩ := Fin.ext hi
        exact this ▸ ha
      · exact inl (Y ⟨0, z⟩) (X i) (fun h => hi h.1) hb
    rcases u with (i | j) | a
    · exact hx i
    · exact hy j
    · fin_cases a
      exacts [hp, hw, hq]
  have hubs : ∀ k (hk : k < N),
      (chain N d).Reachable (⟨0, by omega⟩, none) (⟨k, hk⟩, none) := by
    intro k
    induction k with
    | zero => exact fun _ => Reachable.rfl
    | succ k ih =>
      intro hk
      have link : (chain N d).Adj (⟨k, by omega⟩, some (⟨1, o⟩, P)) (⟨k + 1, hk⟩, some (⟨0, z⟩, P)) :=
        Or.inr ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl⟩⟩
      exact (ih (by omega)).trans ((lobe _ _ P).trans ((step link).trans (lobe _ _ P).symm))
  have all : ∀ v, (chain N d).Reachable (⟨0, by omega⟩, none) v := by
    rintro ⟨c, _ | ⟨l, u⟩⟩
    · exact hubs c.val c.isLt
    · exact (hubs c.val c.isLt).trans (lobe c l u)
  have : Nonempty (CV N d) := ⟨(⟨0, by omega⟩, none)⟩
  exact ⟨fun a b => (all a).symm.trans (all b)⟩

/-- `i(G) = N(2d+1)`. -/
theorem indDomNum_chain (hd : 3 ≤ d) : indDomNum (chain N d) = N * (2 * d + 1) := by
  classical
  have z : 0 < d := by omega
  have hlow := card_le_mul_indDomNum (G := chain N d) (degree_chain_le hd)
  rw [card_CV, show N * ((d + 1) * (2 * d + 1)) = (d + 1) * (N * (2 * d + 1)) by ring] at hlow
  refine le_antisymm ?_ (Nat.le_of_mul_le_mul_left hlow (by omega))
  let g : Fin N × Option (Fin d × Bool) → CV N d := fun t =>
    (t.1, t.2.map fun s => (s.1, bif s.2 then X ⟨0, z⟩ else Y ⟨0, z⟩))
  have hD : IsIndepDominating (chain N d) (Set.range g) := by
    constructor
    · rintro _ ⟨⟨c, s⟩, rfl⟩ _ ⟨⟨c', s'⟩, rfl⟩ hne hadj
      rcases s with _ | ⟨l, b⟩ <;> rcases s' with _ | ⟨l', b'⟩
      · exact not_adj_hub_hub _ _ hadj
      · have := ((adj_hub_lobe _ _ _ _).1 hadj).2
        cases b' <;> simp at this
      · have := ((adj_lobe_hub _ _ _ _).1 hadj).2
        cases b <;> simp at this
      · rcases (adj_lobe_lobe _ _ _ _ _ _).1 hadj with ⟨-, -, h⟩ | ⟨h, -⟩
        · cases b <;> cases b'
          · exact h
          · exact h ⟨rfl, rfl⟩
          · exact h ⟨rfl, rfl⟩
          · exact h
        · cases b <;> simp at h
    · rintro ⟨c, s⟩ hv
      rcases s with _ | ⟨l, u⟩
      · exact absurd ⟨(c, none), rfl⟩ hv
      have ha : (c, some (l, X ⟨0, z⟩)) ∈ Set.range g := ⟨(c, some (l, true)), rfl⟩
      have hb : (c, some (l, Y ⟨0, z⟩)) ∈ Set.range g := ⟨(c, some (l, false)), rfl⟩
      have viaA : lobeAdj (X ⟨0, z⟩) u →
          ∃ x ∈ Set.range g, (chain N d).Adj x (c, some (l, u)) :=
        fun h => ⟨_, ha, Or.inl ⟨rfl, rfl, h⟩⟩
      have viaB : lobeAdj (Y ⟨0, z⟩) u →
          ∃ x ∈ Set.range g, (chain N d).Adj x (c, some (l, u)) :=
        fun h => ⟨_, hb, Or.inl ⟨rfl, rfl, h⟩⟩
      rcases u with (i | j) | a
      · by_cases hi : i.val = 0
        · have : i = ⟨0, z⟩ := Fin.ext hi
          exact absurd (this ▸ ha) hv
        · exact viaB fun h => hi h.1
      · by_cases hj : j.val = 0
        · have : j = ⟨0, z⟩ := Fin.ext hj
          exact absurd (this ▸ hb) hv
        · exact viaA fun h => hj h.2
      · fin_cases a
        · exact viaA rfl
        · exact ⟨(c, none), ⟨(c, none), rfl⟩, rfl, rfl⟩
        · exact viaB rfl
  refine (indDomNum_le hD).trans ?_
  rw [← Set.image_univ]
  refine (Set.ncard_image_le (Set.toFinite _)).trans (le_of_eq ?_)
  rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Fintype.card_bool]
  ring

/-! ### The lemma on lobes -/

open Classical in
/-- The unmatched vertices of lobe `l` of `G_d`. -/
noncomputable def unmatchedLobe (M : (lobeGraph d).Subgraph) (l : Fin d) : Finset (LV d) :=
  univ.filter fun u => ((0, some (l, u)) : CV 1 d) ∉ M.verts

/-- **Lemma.** In a maximal matching of `G_d`, a lobe has exactly one unmatched vertex if `vw`
is not in the matching, and at most two if it is. -/
theorem lobe_lemma (hd : 3 ≤ d) {M : (lobeGraph d).Subgraph} (hM : IsMaximalMatching M)
    (l : Fin d) :
    (¬ M.Adj (0, none) (0, some (l, W)) → (unmatchedLobe M l).card = 1) ∧
    (M.Adj (0, none) (0, some (l, W)) → (unmatchedLobe M l).card ≤ 2) := by
  classical
  have z : 0 < d := by omega
  obtain ⟨hm, hcov⟩ := (isMaximalMatching_iff M).1 hM
  set f : LV d → CV 1 d := fun u => (0, some (l, u)) with hf
  set h : CV 1 d := (0, none) with hh
  have finj : ∀ u v, f u = f v → u = v := fun u v e => by simpa [hf] using e
  have hf_ne : ∀ u, f u ≠ h := fun u => by simp [hf, hh]
  -- independence of unmatched vertices
  have indep : ∀ u v, lobeAdj u v → f u ∈ M.verts ∨ f v ∈ M.verts :=
    fun u v huv => hcov _ _ (Or.inl ⟨rfl, rfl, huv⟩)
  -- the possible partners of a lobe vertex
  have partner : ∀ u, f u ∈ M.verts →
      (∃ v, M.Adj (f u) (f v) ∧ lobeAdj u v) ∨ (u = W ∧ M.Adj h (f W)) := by
    intro u hu
    obtain ⟨t, ht, -⟩ := hm hu
    obtain ⟨c, _ | ⟨l', u'⟩⟩ := t
    · obtain rfl : c = 0 := Subsingleton.elim _ _
      obtain ⟨-, rfl⟩ := (adj_lobe_hub _ _ _ _).1 ht.adj_sub
      exact Or.inr ⟨rfl, ht.symm⟩
    · obtain rfl : c = 0 := Subsingleton.elim _ _
      rcases (adj_lobe_lobe _ _ _ _ _ _).1 ht.adj_sub with ⟨-, rfl, h'⟩ | ⟨-, -, h' | h'⟩
      · exact Or.inl ⟨u', ht, h'⟩
      · exact absurd h'.1 (by simp)
      · exact absurd h'.1 (by simp)
  have uniq : ∀ {x y y'}, M.Adj x y → M.Adj x y' → y = y' := fun h1 h2 => hm.eq_of_adj_left h1 h2
  have ne_of : ∀ {x y y'}, M.Adj x y → y ≠ y' → ¬ M.Adj x y' :=
    fun h1 hne h2 => hne (uniq h1 h2)
  -- the sides of the bipartite part
  set A : Finset (Fin d) := univ.filter fun i => ∃ j, M.Adj (f (X i)) (f (Y j)) with hA
  set B : Finset (Fin d) := univ.filter fun j => ∃ i, M.Adj (f (X i)) (f (Y j)) with hB
  set UX : Finset (Fin d) := univ.filter fun i => f (X i) ∉ M.verts with hUX
  set UY : Finset (Fin d) := univ.filter fun j => f (Y j) ∉ M.verts with hUY
  have hAB : A.card = B.card := by
    refine card_bij (fun i hi => Classical.choose (mem_filter.1 hi).2) ?_ ?_ ?_
    · intro i hi
      exact mem_filter.2 ⟨mem_univ _, i, Classical.choose_spec (mem_filter.1 hi).2⟩
    · intro i hi i' hi' e
      have h1 := Classical.choose_spec (mem_filter.1 hi).2
      have h2 := Classical.choose_spec (mem_filter.1 hi').2
      rw [e] at h1
      have := uniq h1.symm h2.symm
      simpa using finj _ _ this
    · intro j hj
      obtain ⟨i, hi⟩ := (mem_filter.1 hj).2
      have hiA : i ∈ A := mem_filter.2 ⟨mem_univ _, j, hi⟩
      refine ⟨i, hiA, ?_⟩
      have := uniq (Classical.choose_spec (mem_filter.1 hiA).2) hi
      simpa using finj _ _ this
  set a0 : Fin d := ⟨0, z⟩ with ha0
  set ap : Prop := M.Adj (f (X a0)) (f P) with hap
  set bq : Prop := M.Adj (f (Y a0)) (f Q) with hbq
  have countX : A.card + UX.card + (if ap then 1 else 0) = d := by
    set E : Finset (Fin d) := univ.filter fun i => i = a0 ∧ ap with hE
    have hEc : E.card = if ap then 1 else 0 := by
      split_ifs with h'
      · have : E = {a0} := by ext; simp [hE, h']
        rw [this, card_singleton]
      · have : E = ∅ := by ext; simp [hE, h']
        rw [this, card_empty]
    have d1 : Disjoint A UX := by
      rw [Finset.disjoint_left]
      intro i hi hu
      obtain ⟨j, hj⟩ := (mem_filter.1 hi).2
      exact (mem_filter.1 hu).2 (M.edge_vert hj)
    have d2 : Disjoint (A ∪ UX) E := by
      rw [Finset.disjoint_left]
      intro i hi he
      obtain ⟨-, rfl, h'⟩ := mem_filter.1 he
      rcases mem_union.1 hi with hi | hi
      · obtain ⟨j, hj⟩ := (mem_filter.1 hi).2
        have := finj _ _ (uniq hj h')
        simp at this
      · exact (mem_filter.1 hi).2 (M.edge_vert h')
    have cover : A ∪ UX ∪ E = univ := by
      refine eq_univ_of_forall fun i => ?_
      by_cases hi : f (X i) ∈ M.verts
      swap
      · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _, hi⟩))
      rcases partner _ hi with ⟨v, hv, hadj⟩ | ⟨h', -⟩
      swap
      · exact absurd h' (by simp)
      rcases v with (i' | j) | a
      · exact hadj.elim
      · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, j, hv⟩))
      · fin_cases a
        · have h0 : i = a0 := Fin.ext hadj
          subst h0
          exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, rfl, hv⟩)
        · exact hadj.elim
        · exact hadj.elim
    have := congrArg Finset.card cover
    rwa [card_union_of_disjoint d2, card_union_of_disjoint d1, hEc, card_univ,
      Fintype.card_fin] at this
  have countY : B.card + UY.card + (if bq then 1 else 0) = d := by
    set E : Finset (Fin d) := univ.filter fun j => j = a0 ∧ bq with hE
    have hEc : E.card = if bq then 1 else 0 := by
      split_ifs with h'
      · have : E = {a0} := by ext; simp [hE, h']
        rw [this, card_singleton]
      · have : E = ∅ := by ext; simp [hE, h']
        rw [this, card_empty]
    have d1 : Disjoint B UY := by
      rw [Finset.disjoint_left]
      intro j hj hu
      obtain ⟨i, hi⟩ := (mem_filter.1 hj).2
      exact (mem_filter.1 hu).2 (M.edge_vert hi.symm)
    have d2 : Disjoint (B ∪ UY) E := by
      rw [Finset.disjoint_left]
      intro j hj he
      obtain ⟨-, rfl, h'⟩ := mem_filter.1 he
      rcases mem_union.1 hj with hj | hj
      · obtain ⟨i, hi⟩ := (mem_filter.1 hj).2
        have := finj _ _ (uniq hi.symm h')
        simp at this
      · exact (mem_filter.1 hj).2 (M.edge_vert h')
    have cover : B ∪ UY ∪ E = univ := by
      refine eq_univ_of_forall fun j => ?_
      by_cases hj : f (Y j) ∈ M.verts
      swap
      · exact mem_union_left _ (mem_union_right _ (mem_filter.2 ⟨mem_univ _, hj⟩))
      rcases partner _ hj with ⟨v, hv, hadj⟩ | ⟨h', -⟩
      swap
      · exact absurd h' (by simp)
      rcases v with (i | j') | a
      · exact mem_union_left _ (mem_union_left _ (mem_filter.2 ⟨mem_univ _, i, hv.symm⟩))
      · exact hadj.elim
      · fin_cases a
        · exact hadj.elim
        · exact hadj.elim
        · have h0 : j = a0 := Fin.ext hadj
          subst h0
          exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, rfl, hv⟩)
    have := congrArg Finset.card cover
    rwa [card_union_of_disjoint d2, card_union_of_disjoint d1, hEc, card_univ,
      Fintype.card_fin] at this
  have balance : UX.card + (if ap then 1 else 0) = UY.card + (if bq then 1 else 0) := by omega
  -- two unmatched vertices on opposite sides are `a` and `b`
  have both : ∀ i ∈ UX, ∀ j ∈ UY, i = a0 ∧ j = a0 := by
    intro i hi j hj
    by_contra hc
    have hij : lobeAdj (X i) (Y j) := fun h' => hc ⟨Fin.ext h'.1, Fin.ext h'.2⟩
    rcases indep _ _ hij with h' | h'
    · exact (mem_filter.1 hi).2 h'
    · exact (mem_filter.1 hj).2 h'
  have card_eq : (unmatchedLobe M l).card = UX.card + UY.card +
      ((if f P ∉ M.verts then 1 else 0) + (if f W ∉ M.verts then 1 else 0) +
        (if f Q ∉ M.verts then 1 else 0)) := by
    simp only [unmatchedLobe, hUX, hUY, card_filter, Fintype.sum_sum_type, Fin.sum_univ_three]
    rfl
  -- if both sides have an unmatched vertex, then `a` and `b` are unmatched
  have UXa : ∀ i ∈ UX, ∀ j ∈ UY, f (X a0) ∉ M.verts ∧ f (Y a0) ∉ M.verts := by
    intro i hi j hj
    obtain ⟨rfl, rfl⟩ := both i hi j hj
    exact ⟨(mem_filter.1 hi).2, (mem_filter.1 hj).2⟩
  have pW : lobeAdj (P : LV d) W := trivial
  have wQ : lobeAdj (W : LV d) Q := trivial
  have empty_of : ∀ s : Finset (Fin d), (∀ i ∈ s, False) → s.card = 0 :=
    fun s hs => card_eq_zero.2 (eq_empty_of_forall_notMem hs)
  have le_one : ∀ s : Finset (Fin d), (∀ i ∈ s, i = a0) → s.card ≤ 1 :=
    fun s hs => card_le_one.2 fun x hx y hy => (hs x hx).trans (hs y hy).symm
  -- the partner of `q` is `w` or `b`, the partner of `p` is `a` or `w`
  have partQ : f Q ∈ M.verts → M.Adj (f Q) (f W) ∨ M.Adj (f Q) (f (Y a0)) := by
    intro hq
    rcases partner _ hq with ⟨v, hv, hadj⟩ | ⟨h', -⟩
    swap
    · exact absurd h' (by simp)
    rcases v with (i | j) | a
    · exact hadj.elim
    · have h0 : j = a0 := Fin.ext hadj
      exact Or.inr (h0 ▸ hv)
    · fin_cases a
      · exact hadj.elim
      · exact Or.inl hv
      · exact hadj.elim
  have partP : f P ∈ M.verts → M.Adj (f P) (f W) ∨ M.Adj (f P) (f (X a0)) := by
    intro hp
    rcases partner _ hp with ⟨v, hv, hadj⟩ | ⟨h', -⟩
    swap
    · exact absurd h' (by simp)
    rcases v with (i | j) | a
    · have h0 : i = a0 := Fin.ext hadj
      exact Or.inr (h0 ▸ hv)
    · exact hadj.elim
    · fin_cases a
      · exact hadj.elim
      · exact Or.inl hv
      · exact hadj.elim
  have partW : f W ∈ M.verts → ¬ M.Adj h (f W) → M.Adj (f W) (f P) ∨ M.Adj (f W) (f Q) := by
    intro hw hvw
    rcases partner _ hw with ⟨v, hv, hadj⟩ | ⟨-, h'⟩
    swap
    · exact absurd h' hvw
    rcases v with (i | j) | a
    · exact hadj.elim
    · exact hadj.elim
    · fin_cases a
      · exact Or.inl hv
      · exact hadj.elim
      · exact Or.inr hv
  have ne : ∀ u v : LV d, u ≠ v → f u ≠ f v := fun u v huv e => huv (finj _ _ e)
  have hW : M.Adj h (f W) → f W ∈ M.verts := fun h' => M.edge_vert h'.symm
  have W_not : M.Adj h (f W) → ∀ u, ¬ M.Adj (f u) (f W) := by
    intro h' u hu
    exact hf_ne u (uniq hu.symm h'.symm)
  change (¬ M.Adj h (f W) → _) ∧ (M.Adj h (f W) → _)
  by_cases h1 : ap <;> by_cases h2 : bq <;> simp only [h1, h2, ite_true, ite_false] at balance
  · -- both `ap` and `bq` are in `M`
    have hx0 : f (X a0) ∈ M.verts := M.edge_vert h1
    have hUX0 : UX.card = 0 := by
      by_contra hc
      obtain ⟨i, hi⟩ := card_pos.1 (Nat.pos_of_ne_zero hc)
      obtain ⟨j, hj⟩ := card_pos.1 (show 0 < UY.card by omega)
      exact (UXa i hi j hj).1 hx0
    have hUY0 : UY.card = 0 := by omega
    have hp : f P ∈ M.verts := M.edge_vert h1.symm
    have hq : f Q ∈ M.verts := M.edge_vert h2.symm
    rw [card_eq, hUX0, hUY0, ite_eq_right (not_not.2 hp), ite_eq_right (not_not.2 hq)]
    constructor
    · intro hvw
      have hw : f W ∉ M.verts := by
        intro hw
        rcases partW hw hvw with h' | h'
        · exact ne _ _ (by simp) (uniq h'.symm h1.symm)
        · exact ne _ _ (by simp) (uniq h'.symm h2.symm)
      rw [ite_eq_left hw]
    · intro hvw
      split_ifs <;> omega
  · -- only `ap` is in `M`
    have hx0 : f (X a0) ∈ M.verts := M.edge_vert h1
    have hp : f P ∈ M.verts := M.edge_vert h1.symm
    obtain ⟨j, hj⟩ := card_pos.1 (show 0 < UY.card by omega)
    have hUX0 : UX.card = 0 := empty_of _ fun i hi => (UXa i hi j hj).1 hx0
    have hUY1 : UY.card = 1 := by omega
    have noqb : ¬ M.Adj (f Q) (f (Y a0)) := fun h' => h2 h'.symm
    rw [card_eq, hUX0, hUY1, ite_eq_right (not_not.2 hp)]
    constructor
    · intro hvw
      have hq : f Q ∈ M.verts := by
        by_contra hq
        have hw : f W ∈ M.verts := (indep _ _ wQ).resolve_right hq
        rcases partW hw hvw with h' | h'
        · exact ne _ _ (by simp) (uniq h'.symm h1.symm)
        · exact hq (M.edge_vert h'.symm)
      have hqw := (partQ hq).resolve_right noqb
      rw [ite_eq_right (not_not.2 hq), ite_eq_right (not_not.2 (M.edge_vert hqw.symm))]
    · intro hvw
      have hq : f Q ∉ M.verts := fun hq => by
        rcases partQ hq with h' | h'
        · exact W_not hvw _ h'
        · exact noqb h'
      rw [ite_eq_left hq, ite_eq_right (not_not.2 (hW hvw))]
  · -- only `bq` is in `M`
    have hy0 : f (Y a0) ∈ M.verts := M.edge_vert h2
    have hq : f Q ∈ M.verts := M.edge_vert h2.symm
    obtain ⟨i, hi⟩ := card_pos.1 (show 0 < UX.card by omega)
    have hUY0 : UY.card = 0 := empty_of _ fun j hj => (UXa i hi j hj).2 hy0
    have hUX1 : UX.card = 1 := by omega
    have nopa : ¬ M.Adj (f P) (f (X a0)) := fun h' => h1 h'.symm
    rw [card_eq, hUX1, hUY0, ite_eq_right (not_not.2 hq)]
    constructor
    · intro hvw
      have hp : f P ∈ M.verts := by
        by_contra hp
        have hw : f W ∈ M.verts := (indep _ _ pW).resolve_left hp
        rcases partW hw hvw with h' | h'
        · exact hp (M.edge_vert h'.symm)
        · exact ne _ _ (by simp) (uniq h'.symm h2.symm)
      have hpw := (partP hp).resolve_right nopa
      rw [ite_eq_right (not_not.2 hp), ite_eq_right (not_not.2 (M.edge_vert hpw.symm))]
    · intro hvw
      have hp : f P ∉ M.verts := fun hp => by
        rcases partP hp with h' | h'
        · exact W_not hvw _ h'
        · exact nopa h'
      rw [ite_eq_left hp, ite_eq_right (not_not.2 (hW hvw))]
  · -- neither is in `M`
    have nopa : ¬ M.Adj (f P) (f (X a0)) := fun h' => h1 h'.symm
    have noqb : ¬ M.Adj (f Q) (f (Y a0)) := fun h' => h2 h'.symm
    have hUXY : UX.card = 0 ∧ UY.card = 0 := by
      by_contra hc
      obtain ⟨i, hi⟩ := card_pos.1 (show 0 < UX.card by omega)
      obtain ⟨j, hj⟩ := card_pos.1 (show 0 < UY.card by omega)
      obtain ⟨hx, hy⟩ := UXa i hi j hj
      have hp : f P ∈ M.verts :=
        (indep (X a0) P (show a0.val = 0 from rfl)).resolve_left hx
      have hq : f Q ∈ M.verts :=
        (indep (Y a0) Q (show a0.val = 0 from rfl)).resolve_left hy
      have hpw := (partP hp).resolve_right nopa
      have hqw := (partQ hq).resolve_right noqb
      exact ne _ _ (by simp) (uniq hpw.symm hqw.symm)
    rw [card_eq, hUXY.1, hUXY.2]
    constructor
    · intro hvw
      have hw : f W ∈ M.verts := by
        by_contra hw
        have hp : f P ∈ M.verts := (indep _ _ pW).resolve_right hw
        have hpw := (partP hp).resolve_right nopa
        exact hw (M.edge_vert hpw.symm)
      rw [ite_eq_right (not_not.2 hw)]
      rcases partW hw hvw with h' | h'
      · have hp : f P ∈ M.verts := M.edge_vert h'.symm
        have hq : f Q ∉ M.verts := fun hq => by
          have hqw := (partQ hq).resolve_right noqb
          exact ne _ _ (by simp) (uniq h' hqw.symm)
        rw [ite_eq_right (not_not.2 hp), ite_eq_left hq]
      · have hq : f Q ∈ M.verts := M.edge_vert h'.symm
        have hp : f P ∉ M.verts := fun hp => by
          have hpw := (partP hp).resolve_right nopa
          exact ne _ _ (by simp) (uniq hpw.symm h')
        rw [ite_eq_left hp, ite_eq_right (not_not.2 hq)]
    · intro hvw
      rw [ite_eq_right (not_not.2 (hW hvw))]
      split_ifs <;> omega

/-! ### The saturation number -/

/-- Every maximal matching of `G_d` leaves at most `d + 1` vertices unmatched. -/
theorem ncard_unmatched_le (hd : 3 ≤ d) {M : (lobeGraph d).Subgraph} (hM : IsMaximalMatching M) :
    (M.vertsᶜ).ncard ≤ d + 1 := by
  classical
  set U : Fin d → Finset (CV 1 d) := fun l =>
    (unmatchedLobe M l).image fun u => ((0, some (l, u)) : CV 1 d) with hU
  set H : Finset (CV 1 d) := if ((0, none) : CV 1 d) ∈ M.verts then ∅ else {(0, none)} with hH
  have hsub : (M.vertsᶜ).toFinset ⊆ H ∪ univ.biUnion U := by
    rintro ⟨c, _ | ⟨l, u⟩⟩ hv <;> obtain rfl : c = 0 := Subsingleton.elim _ _ <;>
      rw [Set.mem_toFinset, Set.mem_compl_iff] at hv
    · exact mem_union_left _ (by rw [hH, ite_eq_right hv]; exact mem_singleton_self _)
    · refine mem_union_right _ (mem_biUnion.2 ⟨l, mem_univ _, mem_image.2 ⟨u, ?_, rfl⟩⟩)
      exact mem_filter.2 ⟨mem_univ _, hv⟩
  have hsum : (M.vertsᶜ).ncard ≤ H.card + ∑ l, (unmatchedLobe M l).card := by
    rw [Set.ncard_eq_toFinset_card']
    exact (card_le_card hsub).trans ((card_union_le _ _).trans (Nat.add_le_add_left
      (card_biUnion_le.trans (sum_le_sum fun l _ => card_image_le)) _))
  refine hsum.trans ?_
  have hm := ((isMaximalMatching_iff M).1 hM).1
  by_cases hv : ((0, none) : CV 1 d) ∈ M.verts
  · obtain ⟨t, ht, -⟩ := hm hv
    have : ∃ l₀ : Fin d, t = (0, some (l₀, W)) := by
      obtain ⟨c, _ | ⟨l, u⟩⟩ := t <;> obtain rfl : c = 0 := Subsingleton.elim _ _
      · exact absurd ht.adj_sub (not_adj_hub_hub _ _)
      · obtain ⟨-, rfl⟩ := (adj_hub_lobe _ _ _ _).1 ht.adj_sub
        exact ⟨l, rfl⟩
    obtain ⟨l₀, rfl⟩ := this
    have hbound : ∀ l, (unmatchedLobe M l).card ≤ 1 + if l = l₀ then 1 else 0 := by
      intro l
      split_ifs with h
      · subst h
        exact (lobe_lemma hd hM l).2 ht
      · refine ((lobe_lemma hd hM l).1 fun h' => h ?_).le
        have := hm.eq_of_adj_left h' ht
        simpa using this
    have := sum_le_sum fun l (_ : l ∈ (univ : Finset (Fin d))) => hbound l
    simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
      sum_ite_eq', mem_univ, ite_true] at this
    rw [hH, ite_eq_left hv, card_empty]
    omega
  · have hbound : ∀ l, (unmatchedLobe M l).card = 1 := fun l =>
      (lobe_lemma hd hM l).1 fun h' => hv (M.edge_vert h')
    rw [hH, ite_eq_right hv, card_singleton]
    simp only [hbound, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
    omega

/-- `s(G_d) = d(d+1)`. -/
theorem satNum_lobeGraph (hd : 3 ≤ d) : satNum (lobeGraph d) = d * (d + 1) := by
  classical
  have z : 0 < d := by omega
  refine le_antisymm ?_ ?_
  swap
  · obtain ⟨M, hM, hcard⟩ := exists_satNum (G := lobeGraph d)
    have h1 := two_mul_ncard_edgeSet hM.1
    have h2 := ncard_unmatched_le hd hM
    have h3 := Set.ncard_add_ncard_compl M.verts
    rw [Nat.card_eq_fintype_card, card_CV] at h3
    rw [← hcard]
    nlinarith
  have : NeZero d := ⟨by omega⟩
  have rot : ∀ i : Fin d, ¬ (i.val = 0 ∧ (finRotate d i).val = 0) := by
    rintro i ⟨h1, h2⟩
    rw [finRotate_apply, Fin.val_add, h1, Fin.val_one', Nat.zero_add, Nat.mod_mod,
      Nat.mod_eq_of_lt (by omega : 1 < d)] at h2
    omega
  set a : (Fin d × Fin d) ⊕ Fin d → CV 1 d :=
    Sum.elim (fun t => (0, some (t.1, X t.2))) (fun l => (0, some (l, W))) with ha
  set b : (Fin d × Fin d) ⊕ Fin d → CV 1 d :=
    Sum.elim (fun t => (0, some (t.1, Y (finRotate d t.2))))
      (fun l => if l.val = 0 then (0, none) else (0, some (l, P))) with hb
  have hcard : Fintype.card ((Fin d × Fin d) ⊕ Fin d) = d * (d + 1) := by
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    ring
  rw [← hcard]
  refine satNum_le_of_cover a b ?_ ?_ ?_
  · rintro (⟨l, i⟩ | l)
    · exact Or.inl ⟨rfl, rfl, rot i⟩
    · simp only [ha, hb, Sum.elim_inr]
      split_ifs
      · exact ⟨rfl, rfl⟩
      · exact Or.inl ⟨rfl, rfl, trivial⟩
  · rintro ((⟨l, i⟩ | l) | (⟨l, i⟩ | l)) ((⟨l', i'⟩ | l') | (⟨l', i'⟩ | l')) h <;>
      simp only [ha, hb, Sum.elim_inl, Sum.elim_inr] at h <;>
      (try split_ifs at h) <;>
      simp [Prod.ext_iff, Fin.ext_iff] at h ⊢ <;>
      omega
  · -- every edge meets the matched vertices
    have cov : ∀ x : CV 1 d, (∃ t, a t = x ∨ b t = x) ∨
        (∃ l, x = (0, some (l, Q))) ∨ ∃ l : Fin d, l.val = 0 ∧ x = (0, some (l, P)) := by
      rintro ⟨c, _ | ⟨l, (i | j) | k⟩⟩ <;> obtain rfl : c = 0 := Subsingleton.elim _ _
      · exact Or.inl ⟨.inr ⟨0, z⟩, Or.inr (by simp [hb])⟩
      · exact Or.inl ⟨.inl (l, i), Or.inl rfl⟩
      · exact Or.inl ⟨.inl (l, (finRotate d).symm j), Or.inr (by simp [hb])⟩
      · fin_cases k
        · by_cases hl : l.val = 0
          · exact Or.inr (Or.inr ⟨l, hl, rfl⟩)
          · exact Or.inl ⟨.inr l, Or.inr (by simp only [hb, Sum.elim_inr, ite_eq_right hl]; rfl)⟩
        · exact Or.inl ⟨.inr l, Or.inl rfl⟩
        · exact Or.inr (Or.inl ⟨l, rfl⟩)
    intro u v huv
    rcases cov u with h | h
    · exact Or.inl h
    rcases cov v with h' | h'
    · exact Or.inr h'
    exfalso
    rcases h with ⟨l, rfl⟩ | ⟨l, hl, rfl⟩ <;> rcases h' with ⟨l', rfl⟩ | ⟨l', hl', rfl⟩ <;>
      rcases huv with ⟨-, -, h⟩ | ⟨h1, h2, h3⟩
    · exact h
    · exact absurd h1 (by simp)
    · exact h
    · exact absurd h1 (by simp)
    · exact h
    · exact absurd h2 (by simp)
    · exact h
    · rcases h3 with h3 | h3 <;> exact absurd h3.1 (by simp)

/-- **Theorem 2, matching bound.** `s(G) ≥ N d(d+1) - (N-1)` for the chain. -/
theorem le_satNum_chain (hd : 3 ≤ d) (hN : 1 ≤ N) :
    N * (d * (d + 1)) ≤ satNum (chain N d) + (N - 1) := by
  classical
  have z : 0 < d := by omega
  have o : 1 < d := by omega
  obtain ⟨M, hM, hcard⟩ := exists_satNum (G := chain N d)
  obtain ⟨hm, hcov⟩ := (isMaximalMatching_iff M).1 hM
  set ι : Fin N → CV 1 d → CV N d := fun c x => (c, x.2) with hι
  have ι_inj : ∀ c, Function.Injective (ι c) := by
    intro c x y h
    have h' : (c, x.2) = (c, y.2) := h
    exact Prod.ext (Subsingleton.elim _ _) (Prod.mk.inj h').2
  have ι_adj : ∀ c x y, (chain N d).Adj (ι c x) (ι c y) ↔ (lobeGraph d).Adj x y := by
    rintro c ⟨e, _ | ⟨l, u⟩⟩ ⟨e', _ | ⟨l', u'⟩⟩ <;>
      obtain rfl : e = 0 := Subsingleton.elim _ _ <;>
      obtain rfl : e' = 0 := Subsingleton.elim _ _
    · exact Iff.rfl
    · simp only [hι, adj_hub_lobe, true_and]
    · simp only [hι, adj_lobe_hub, true_and]
    · simp only [hι, adj_lobe_lobe, Link, true_and]
      simp
  -- the link endpoints
  set L : Finset (CV N d) :=
    (univ.image fun k : Fin (N - 1) => ((⟨k.val, by omega⟩, some (⟨1, o⟩, P)) : CV N d)) ∪
    (univ.image fun k : Fin (N - 1) => ((⟨k.val + 1, by omega⟩, some (⟨0, z⟩, P)) : CV N d))
    with hL
  have hLcard : L.card ≤ 2 * (N - 1) := by
    refine (card_union_le _ _).trans ?_
    have h1 := card_image_le (s := (univ : Finset (Fin (N - 1))))
      (f := fun k : Fin (N - 1) => ((⟨k.val, by omega⟩, some (⟨1, o⟩, P)) : CV N d))
    have h2 := card_image_le (s := (univ : Finset (Fin (N - 1))))
      (f := fun k : Fin (N - 1) => ((⟨k.val + 1, by omega⟩, some (⟨0, z⟩, P)) : CV N d))
    rw [card_univ, Fintype.card_fin] at h1 h2
    omega
  have key : ∀ c, 2 * (d * (d + 1)) ≤
      (univ.filter fun x => ι c x ∈ M.verts).card + (L.filter fun v => v.1 = c).card := by
    intro c
    -- the part of `M` inside copy `c`
    set R : (lobeGraph d).Subgraph :=
      { verts := {x | ∃ y, M.Adj (ι c x) (ι c y)}
        Adj := fun x y => M.Adj (ι c x) (ι c y)
        adj_sub := fun h => (ι_adj c _ _).1 h.adj_sub
        edge_vert := fun h => ⟨_, h⟩
        symm := ⟨fun _ _ h => h.symm⟩ } with hR
    have hRm : R.IsMatching := by
      rintro x ⟨y, hy⟩
      exact ⟨y, hy, fun y' hy' => ι_inj c (hm.eq_of_adj_left hy' hy)⟩
    obtain ⟨R', hle, hR'⟩ := exists_le_isMaximalMatching hRm
    have hR'm := ((isMaximalMatching_iff R').1 hR').1
    have hs : d * (d + 1) ≤ R'.edgeSet.ncard := satNum_lobeGraph hd ▸ satNum_le hR'
    have h2 := two_mul_ncard_edgeSet hR'm
    set Vc := univ.filter fun x => ι c x ∈ M.verts with hVc
    set Vr := univ.filter fun x => x ∈ R.verts with hVr
    set new := univ.filter fun x => x ∈ R'.verts ∧ x ∉ R.verts with hnew
    set E := Vc.filter fun x => x ∉ R.verts with hE
    have hsplit : R'.verts.ncard = Vr.card + new.card := by
      rw [← card_union_of_disjoint, Set.ncard_eq_toFinset_card']
      · congr 1
        ext x
        simp only [Set.mem_toFinset, mem_union, hVr, hnew, mem_filter, mem_univ, true_and]
        constructor
        · intro h
          by_cases hx : x ∈ R.verts
          · exact Or.inl hx
          · exact Or.inr ⟨h, hx⟩
        · rintro (h | h)
          · exact hle.1 h
          · exact h.1
      · rw [Finset.disjoint_left]
        intro x hx hx'
        exact (mem_filter.1 hx').2.2 (mem_filter.1 hx).2
    have hVcsplit : Vr.card + E.card = Vc.card := by
      have hsub : Vr = Vc.filter fun x => x ∈ R.verts := by
        ext x
        simp only [hVr, hVc, filter_filter, mem_filter, mem_univ, true_and]
        exact ⟨fun h => ⟨by obtain ⟨y, hy⟩ := h; exact M.edge_vert hy, h⟩, fun h => h.2⟩
      rw [hsub, hE, card_filter_add_card_filter_not]
    -- a new edge has an end matched by `M` outside the copy
    have edge_new : ∀ x ∈ new, ∃ y, R'.Adj x y ∧ y ∈ new ∧ (x ∈ E ∨ y ∈ E) := by
      intro x hx
      obtain ⟨-, hx1, hx2⟩ := mem_filter.1 hx
      obtain ⟨y, hy, -⟩ := hR'm hx1
      have hy2 : y ∉ R.verts := by
        rintro ⟨y', hy'⟩
        have h' : R'.Adj y y' := hle.2 (show R.Adj y y' from hy')
        have : y' = x := hR'm.eq_of_adj_left h' hy.symm
        subst this
        exact hx2 ⟨y, hy'.symm⟩
      refine ⟨y, hy, mem_filter.2 ⟨mem_univ _, R'.edge_vert hy.symm, hy2⟩, ?_⟩
      rcases hcov _ _ ((ι_adj c _ _).2 hy.adj_sub) with h | h
      · exact Or.inl (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h⟩, hx2⟩)
      · exact Or.inr (mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, h⟩, hy2⟩)
    have hEnew : new.card ≤ 2 * E.card := by
      have hsub : new ⊆ E.biUnion fun e => insert e (univ.filter fun y => R'.Adj e y) := by
        intro x hx
        obtain ⟨y, hy, -, h | h⟩ := edge_new x hx
        · exact mem_biUnion.2 ⟨x, h, mem_insert_self _ _⟩
        · exact mem_biUnion.2 ⟨y, h, mem_insert_of_mem (mem_filter.2 ⟨mem_univ _, hy.symm⟩)⟩
      refine (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ 2 fun e _ => ?_).trans_eq
        (mul_comm _ _))
      refine (card_insert_le _ _).trans (Nat.succ_le_succ (card_le_one.2 fun y hy y' hy' => ?_))
      exact hR'm.eq_of_adj_left (mem_filter.1 hy).2 (mem_filter.1 hy').2
    have hEL : E.card ≤ (L.filter fun v => v.1 = c).card := by
      refine card_le_card_of_injOn (ι c) (fun x hx => ?_) (ι_inj c).injOn
      obtain ⟨hxV, hxR⟩ := mem_filter.1 hx
      have hxM := (mem_filter.1 hxV).2
      refine mem_filter.2 ⟨?_, rfl⟩
      obtain ⟨t, ht, -⟩ := hm hxM
      have hadj := ht.adj_sub
      have ht_copy : t.1 ≠ c := by
        intro h
        have : t = ι c (0, t.2) := Prod.ext h rfl
        rw [this] at ht
        exact hxR ⟨_, ht⟩
      obtain ⟨e, _ | ⟨l, u⟩⟩ := x <;> obtain ⟨c', _ | ⟨l', u'⟩⟩ := t
      · exact absurd hadj (not_adj_hub_hub _ _)
      · exact absurd ((adj_hub_lobe _ _ _ _).1 hadj).1.symm ht_copy
      · exact absurd ((adj_lobe_hub _ _ _ _).1 hadj).1.symm ht_copy
      · rcases (adj_lobe_lobe _ _ _ _ _ _).1 hadj with ⟨h, -⟩ | ⟨rfl, -, h | h⟩
        · exact absurd h.symm ht_copy
        · obtain ⟨h1, h2, -⟩ := h
          have := c'.isLt
          refine mem_union_left _ (mem_image.2 ⟨⟨c.val, by omega⟩, mem_univ _, ?_⟩)
          have : l = ⟨1, o⟩ := Fin.ext h2
          rw [this]
        · obtain ⟨h1, -, h2⟩ := h
          have := c.isLt
          refine mem_union_right _ (mem_image.2 ⟨⟨c.val - 1, by omega⟩, mem_univ _, ?_⟩)
          have : l = ⟨0, z⟩ := Fin.ext h2
          rw [this]
          exact Prod.ext (Fin.ext (by simp only [hι]; omega)) rfl
    omega
  have hVsum : (∑ c, (univ.filter fun x => ι c x ∈ M.verts).card) ≤ M.verts.ncard := by
    have hd' : ((univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint
        fun c => (univ.filter fun x => ι c x ∈ M.verts).image (ι c) := by
      intro c _ c' _ hcc'
      rw [Function.onFun, Finset.disjoint_left]
      intro v hv hv'
      obtain ⟨x, -, rfl⟩ := mem_image.1 hv
      obtain ⟨x', -, h⟩ := mem_image.1 hv'
      exact hcc' (congrArg Prod.fst h).symm
    have hsub : univ.biUnion (fun c => (univ.filter fun x => ι c x ∈ M.verts).image (ι c)) ⊆
        M.verts.toFinset := by
      intro v hv
      obtain ⟨c, -, hv⟩ := mem_biUnion.1 hv
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hv
      rw [Set.mem_toFinset]
      exact (mem_filter.1 hx).2
    have := card_le_card hsub
    rw [card_biUnion hd', ← Set.ncard_eq_toFinset_card'] at this
    simpa only [card_image_of_injective _ (ι_inj _)] using this
  have hLsum : (∑ c, (L.filter fun v => v.1 = c).card) = L.card :=
    (card_eq_sum_card_fiberwise fun v _ => mem_univ v.1).symm
  have hsum := sum_le_sum fun c (_ : c ∈ (univ : Finset (Fin N))) => key c
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, sum_add_distrib, hLsum] at hsum
  have h2 := two_mul_ncard_edgeSet hm
  rw [hcard] at h2
  have e : N * (2 * (d * (d + 1))) = 2 * (N * (d * (d + 1))) := by ring
  omega

/-! ## The theorems -/

/-- **Theorem 1.** For every `Δ ≥ 3` there is a connected graph of maximum degree `Δ` on
`(Δ+1)(2Δ+1)` vertices with `i = 2Δ+1` and `s = Δ(Δ+1) = ⌈Δ i / 2⌉ + ⌊Δ/2⌋`. -/
theorem theorem_one (Δ : ℕ) (hΔ : 3 ≤ Δ) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.maxDegree = Δ ∧ Fintype.card V = (Δ + 1) * (2 * Δ + 1) ∧
      indDomNum G = 2 * Δ + 1 ∧ satNum G = Δ * (Δ + 1) ∧
      satNum G = ⌈((Δ * indDomNum G : ℕ) : ℚ) / 2⌉₊ + Δ / 2 ∧ ¬ AchourBound G := by
  classical
  have hi : indDomNum (lobeGraph Δ) = 2 * Δ + 1 := by rw [indDomNum_chain hΔ, one_mul]
  have hs := satNum_lobeGraph hΔ
  have hmd := maxDegree_chain (N := 1) hΔ le_rfl
  have heq : satNum (lobeGraph Δ) =
      ⌈((Δ * indDomNum (lobeGraph Δ) : ℕ) : ℚ) / 2⌉₊ + Δ / 2 := by
    rw [ceil_half, hi, hs]
    obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' Δ
    · have e1 : 2 * k * (2 * k + 1) = 2 * (2 * k * k + k) := by ring
      have e2 : 2 * k * (2 * (2 * k) + 1) = 2 * (4 * k * k + k) := by ring
      have e3 : 2 * (2 * k * k + k) = 4 * k * k + 2 * k := by ring
      omega
    · have e1 : (2 * k + 1) * (2 * k + 1 + 1) = 4 * (k * k) + 6 * k + 2 := by ring
      have e2 : (2 * k + 1) * (2 * (2 * k + 1) + 1) = 8 * (k * k) + 10 * k + 3 := by ring
      omega
  refine ⟨CV 1 Δ, inferInstance, lobeGraph Δ, inferInstance, connected_chain hΔ le_rfl, hmd,
    by rw [card_CV, one_mul], hi, hs, heq, ?_⟩
  unfold AchourBound
  rw [hmd, Nat.not_le]
  omega

/-- The case `Δ = 3`: a connected graph on `28` vertices with `i = 7`, `s = 12` and conjectured
bound `11`. -/
theorem example_twenty_eight :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.maxDegree = 3 ∧ Fintype.card V = 28 ∧ indDomNum G = 7 ∧ satNum G = 12 ∧
      ⌈((3 * indDomNum G : ℕ) : ℚ) / 2⌉₊ = 11 := by
  obtain ⟨V, i1, G, i2, h1, h2, h3, h4, h5, -, -⟩ := theorem_one 3 le_rfl
  refine ⟨V, i1, G, i2, h1, h2, h3, h4, h5, ?_⟩
  rw [ceil_half, h4]

/-- **Theorem 2.** For every `Δ ≥ 3` and `N ≥ 1` there is a connected graph of maximum degree `Δ`
with `i = N(2Δ+1)` and `s ≥ ⌈Δ i / 2⌉ + (N+1)/2`. -/
theorem theorem_two (Δ N : ℕ) (hΔ : 3 ≤ Δ) (hN : 1 ≤ N) :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj),
      G.Connected ∧ G.maxDegree = Δ ∧ indDomNum G = N * (2 * Δ + 1) ∧
      (⌈((Δ * indDomNum G : ℕ) : ℚ) / 2⌉₊ : ℚ) + ((N : ℚ) + 1) / 2 ≤ satNum G := by
  classical
  have hi := indDomNum_chain (N := N) hΔ
  refine ⟨CV N Δ, inferInstance, chain N Δ, inferInstance, connected_chain hΔ hN,
    maxDegree_chain hΔ hN, hi, ?_⟩
  have hs := le_satNum_chain hΔ hN
  have key : 2 * ((Δ * indDomNum (chain N Δ) + 1) / 2) + (N + 1) ≤ 2 * satNum (chain N Δ) := by
    have h0 : 2 * ((Δ * indDomNum (chain N Δ) + 1) / 2) ≤ Δ * indDomNum (chain N Δ) + 1 :=
      Nat.mul_div_le _ _
    rw [hi] at h0 ⊢
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    obtain ⟨e, rfl⟩ : ∃ e, Δ = e + 3 := ⟨Δ - 3, by omega⟩
    rw [Nat.add_sub_cancel] at hs
    nlinarith
  rw [ceil_half]
  have : (2 : ℚ) * (((Δ * indDomNum (chain N Δ) + 1) / 2 : ℕ) : ℚ) + ((N : ℚ) + 1) ≤
      2 * (satNum (chain N Δ) : ℚ) := by exact_mod_cast key
  linarith

/-- The inequality holds for every connected graph of maximum degree `Δ ≥ 1` exactly when
`Δ ≤ 2`. -/
theorem achour_dichotomy (Δ : ℕ) (hΔ : 1 ≤ Δ) :
    (∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → G.maxDegree = Δ → AchourBound G) ↔ Δ ≤ 2 := by
  constructor
  · intro h
    by_contra hc
    obtain ⟨V, _, G, _, h1, h2, -, -, -, -, h3⟩ := theorem_one Δ (by omega)
    exact h3 (h V G h1 h2)
  · intro h V _ G _ hc hm
    exact theorem_three G hc (by omega) (by omega)

/-- **Achour's conjecture is false.** -/
theorem achour_conjecture_false :
    ¬ ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → 2 ≤ Fintype.card V → AchourBound G := by
  intro h
  obtain ⟨V, _, G, _, h1, -, h2, -, -, -, h3⟩ := theorem_one 3 le_rfl
  exact h3 (h V G h1 (by omega))

/-! ## The best constant -/

open Classical in
/-- The constants `c` for which `s(G) ≤ c i(G) + O(1)` holds on all connected graphs of maximum
degree `Δ`. -/
def admissible (Δ : ℕ) : Set ℝ :=
  {c | ∃ C : ℝ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    G.Connected → G.maxDegree = Δ → (satNum G : ℝ) ≤ c * indDomNum G + C}

/-- `c_Δ`, the infimum of the admissible constants. -/
noncomputable def cDelta (Δ : ℕ) : ℝ := sInf (admissible Δ)

theorem half_succ_mem_admissible (Δ : ℕ) : ((Δ : ℝ) + 1) / 2 ∈ admissible Δ := by
  classical
  refine ⟨0, fun V _ G _ hm => ?_⟩
  have h := two_mul_satNum_le (G := G)
  rw [hm] at h
  have : (2 : ℝ) * satNum G ≤ ((Δ : ℝ) + 1) * indDomNum G := by exact_mod_cast h
  linarith

theorem le_of_mem_admissible {Δ : ℕ} (hΔ : 3 ≤ Δ) {c : ℝ} (hc : c ∈ admissible Δ) :
    ((Δ : ℝ) ^ 2 + Δ - 1) / (2 * Δ + 1) ≤ c := by
  classical
  obtain ⟨C, hC⟩ := hc
  rw [div_le_iff₀ (by positivity)]
  by_contra hlt
  push Not at hlt
  set e : ℝ := (Δ : ℝ) ^ 2 + Δ - 1 - c * (2 * Δ + 1) with he
  have epos : 0 < e := by
    rw [he]
    linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (C / e)
  set N := n + 1 with hN
  have hC' : C < N * e := by
    have h1 : C < n * e := (div_lt_iff₀ epos).1 hn
    have h2 : ((N : ℕ) : ℝ) = n + 1 := by simp [hN]
    nlinarith
  have hN1 : 1 ≤ N := by omega
  have h := hC (CV N Δ) (chain N Δ) (connected_chain hΔ hN1) (by
    convert maxDegree_chain (N := N) hΔ hN1)
  rw [indDomNum_chain hΔ] at h
  have hs := le_satNum_chain (N := N) (d := Δ) hΔ hN1
  have hs' : (N : ℝ) * ((Δ : ℝ) * (Δ + 1)) ≤ satNum (chain N Δ) + ((N : ℝ) - 1) := by
    have : ((N * (Δ * (Δ + 1)) : ℕ) : ℝ) ≤ ((satNum (chain N Δ) + (N - 1) : ℕ) : ℝ) := by
      exact_mod_cast hs
    rw [Nat.cast_add, Nat.cast_sub hN1] at this
    simpa using this
  push_cast at h
  nlinarith

/-- `Δ/2 < (Δ²+Δ-1)/(2Δ+1) ≤ c_Δ ≤ (Δ+1)/2` for `Δ ≥ 3`. -/
theorem cDelta_bounds (Δ : ℕ) (hΔ : 3 ≤ Δ) :
    (Δ : ℝ) / 2 < ((Δ : ℝ) ^ 2 + Δ - 1) / (2 * Δ + 1) ∧
    ((Δ : ℝ) ^ 2 + Δ - 1) / (2 * Δ + 1) ≤ cDelta Δ ∧ cDelta Δ ≤ ((Δ : ℝ) + 1) / 2 := by
  have h3 : (3 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  refine ⟨?_, ?_, ?_⟩
  · rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    nlinarith
  · exact le_csInf ⟨_, half_succ_mem_admissible Δ⟩ fun c hc => le_of_mem_admissible hΔ hc
  · exact csInf_le ⟨_, fun c hc => le_of_mem_admissible hΔ hc⟩ (half_succ_mem_admissible Δ)

/-! ### Further written claims -/

section Further

variable {N d : ℕ}

/-- Every dominating set of the chain (independent or not) has at least `N(2d+1)` vertices. -/
theorem le_ncard_of_dominating (hd : 3 ≤ d) (D : Set (CV N d))
    (hD : ∀ v ∉ D, ∃ u ∈ D, (chain N d).Adj u v) : N * (2 * d + 1) ≤ D.ncard := by
  classical
  have hsub : (univ : Finset (CV N d)) ⊆
      D.toFinset.biUnion fun u => insert u ((chain N d).neighborFinset u) := by
    intro v _
    rw [mem_biUnion]
    by_cases hv : v ∈ D
    · exact ⟨v, by simpa using hv, mem_insert_self _ _⟩
    · obtain ⟨u, hu, huv⟩ := hD v hv
      exact ⟨u, by simpa using hu, mem_insert_of_mem (by simpa using huv)⟩
  have := (card_le_card hsub).trans (card_biUnion_le_card_mul _ _ (d + 1) fun u _ =>
    (card_insert_le _ _).trans (by
      have := degree_chain_le hd u
      rw [← card_neighborFinset_eq_degree] at this
      omega))
  rw [card_univ, card_CV, ← Set.ncard_eq_toFinset_card'] at this
  refine Nat.le_of_mul_le_mul_right (c := d + 1) ?_ (by omega)
  calc N * (2 * d + 1) * (d + 1) = N * ((d + 1) * (2 * d + 1)) := by ring
    _ ≤ D.ncard * (d + 1) := this

/-- In `G_d` the vertex `v` and the vertices of `X ∪ Y` have degree `d`, `w` has degree `3`,
and `p`, `q` have degree `2`. -/
theorem degrees_lobeGraph (hd : 3 ≤ d) [DecidableRel (lobeGraph d).Adj] (l : Fin d) :
    (lobeGraph d).degree (0, none) = d ∧
    (∀ i : Fin d, (lobeGraph d).degree (0, some (l, X i)) = d) ∧
    (∀ j : Fin d, (lobeGraph d).degree (0, some (l, Y j)) = d) ∧
    (lobeGraph d).degree (0, some (l, W)) = 3 ∧
    (lobeGraph d).degree (0, some (l, P)) = 2 ∧
    (lobeGraph d).degree (0, some (l, Q)) = 2 := by
  have z : 0 < d := by omega
  have lb : ∀ (v : CV 1 d) (g : Fin d → CV 1 d), Function.Injective g →
      (∀ i, (lobeGraph d).Adj v (g i)) → (lobeGraph d).degree v = d := by
    intro v g hg h
    refine le_antisymm (degree_chain_le hd v) ?_
    rw [← card_neighborFinset_eq_degree]
    have := card_le_card_of_injOn (s := (univ : Finset (Fin d)))
      (t := (lobeGraph d).neighborFinset v) g (fun i _ => by simpa using h i) hg.injOn
    simpa using this
  have nbrs : ∀ (v : CV 1 d) (s : Finset (CV 1 d)), (∀ x, (lobeGraph d).Adj v x ↔ x ∈ s) →
      (lobeGraph d).degree v = s.card := by
    intro v s h
    rw [← card_neighborFinset_eq_degree]
    congr 1
    ext x
    rw [mem_neighborFinset, h]
  refine ⟨?_, fun i => ?_, fun j => ?_, ?_, ?_, ?_⟩
  · exact lb _ (fun l => (0, some (l, W))) (fun a b h => by simpa using h)
      fun _ => ⟨rfl, rfl⟩
  · refine lb _ (fun j => (0, some (l, if i.val = 0 ∧ j.val = 0 then P else Y j))) ?_ ?_
    · intro a b h
      simp only [Prod.mk.injEq, Option.some.injEq, true_and] at h
      split_ifs at h with ha hb hb
      all_goals first
        | exact Fin.ext (by omega)
        | exact Sum.inr_injective (Sum.inl_injective h)
    · intro j
      refine Or.inl ⟨rfl, rfl, ?_⟩
      split_ifs with h
      · exact h.1
      · exact h
  · refine lb _ (fun i => (0, some (l, if i.val = 0 ∧ j.val = 0 then Q else X i))) ?_ ?_
    · intro a b h
      simp only [Prod.mk.injEq, Option.some.injEq, true_and] at h
      split_ifs at h with ha hb hb
      all_goals first
        | exact Fin.ext (by omega)
        | exact Sum.inl_injective (Sum.inl_injective h)
    · intro i
      refine Or.inl ⟨rfl, rfl, ?_⟩
      split_ifs with h
      · exact h.2
      · exact h
  · rw [nbrs _ {(0, none), (0, some (l, P)), (0, some (l, Q))}]
    · rw [card_insert_of_notMem (by simp), card_pair (by simp)]
    · rintro ⟨c, _ | ⟨l', (i | j) | a⟩⟩ <;> obtain rfl : c = 0 := Subsingleton.elim _ _
      · exact iff_of_true ⟨rfl, rfl⟩ (by simp)
      · simp [adj_lobe_lobe, lobeAdj]
      · simp [adj_lobe_lobe, lobeAdj]
      · fin_cases a <;> simp [adj_lobe_lobe, lobeAdj, Link, eq_comm]
  · rw [nbrs _ {(0, some (l, X ⟨0, z⟩)), (0, some (l, W))}]
    · rw [card_pair (by simp)]
    · rintro ⟨c, _ | ⟨l', (i | j) | a⟩⟩ <;> obtain rfl : c = 0 := Subsingleton.elim _ _
      · simp [adj_lobe_hub]
      · simp [adj_lobe_lobe, lobeAdj, Fin.ext_iff, eq_comm, and_comm]
      · simp [adj_lobe_lobe, lobeAdj]
      · fin_cases a <;> simp [adj_lobe_lobe, lobeAdj, Link, eq_comm]
  · rw [nbrs _ {(0, some (l, Y ⟨0, z⟩)), (0, some (l, W))}]
    · rw [card_pair (by simp)]
    · rintro ⟨c, _ | ⟨l', (i | j) | a⟩⟩ <;> obtain rfl : c = 0 := Subsingleton.elim _ _
      · simp [adj_lobe_hub]
      · simp [adj_lobe_lobe, lobeAdj]
      · simp [adj_lobe_lobe, lobeAdj, Fin.ext_iff, eq_comm, and_comm]
      · fin_cases a <;> simp [adj_lobe_lobe, lobeAdj, Link, eq_comm]

/-- The sharper excess shown in the written proof of Theorem 2: `N(d/2 - 1) + 1/2`. -/
theorem chain_excess (hd : 3 ≤ d) (hN : 1 ≤ N) :
    (⌈((d * indDomNum (chain N d) : ℕ) : ℚ) / 2⌉₊ : ℚ) + (N : ℚ) * ((d : ℚ) / 2 - 1) + 1 / 2 ≤
      satNum (chain N d) := by
  have hs := le_satNum_chain (N := N) hd hN
  have hi := indDomNum_chain (N := N) hd
  have h0 : 2 * ((d * indDomNum (chain N d) + 1) / 2) ≤ d * indDomNum (chain N d) + 1 :=
    Nat.mul_div_le _ _
  rw [ceil_half]
  generalize (d * indDomNum (chain N d) + 1) / 2 = B at h0 ⊢
  rw [hi] at h0
  have h1 : (N : ℚ) * ((d : ℚ) * (d + 1)) ≤ satNum (chain N d) + ((N : ℚ) - 1) := by
    have : ((N * (d * (d + 1)) : ℕ) : ℚ) ≤ ((satNum (chain N d) + (N - 1) : ℕ) : ℚ) := by
      exact_mod_cast hs
    rw [Nat.cast_add, Nat.cast_sub hN] at this
    simpa using this
  have h2 : (2 : ℚ) * B ≤ (d : ℚ) * ((N : ℚ) * (2 * d + 1)) + 1 := by exact_mod_cast h0
  nlinarith

/-- A connected graph of maximum degree `1` has `s = i = 1`. -/
theorem values_of_maxDegree_one {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hc : G.Connected) (h1 : G.maxDegree = 1) : satNum G = 1 ∧ indDomNum G = 1 := by
  classical
  obtain ⟨n, f, h | ⟨hn, h⟩⟩ := exists_path_or_cycle_enum hc fun v =>
    (G.degree_le_maxDegree v).trans (by omega)
  · have : Nonempty V := hc.nonempty
    have hn2 : 2 ≤ n := by
      by_contra hn
      have h0 : G.maxDegree ≤ 0 := by
        refine G.maxDegree_le_of_forall_degree_le 0 fun v => ?_
        rw [Nat.le_zero, degree_eq_zero]
        intro w hvw
        have := (h (f.symm v) (f.symm w)).1 (by simpa using hvw)
        have := (f.symm v).isLt
        have := (f.symm w).isLt
        omega
      omega
    have hn3 : n < 3 := by
      by_contra hn3
      have hsub : ({f ⟨0, by omega⟩, f ⟨2, by omega⟩} : Finset V) ⊆
          G.neighborFinset (f ⟨1, by omega⟩) := by
        intro x hx
        rw [mem_insert, mem_singleton] at hx
        rw [mem_neighborFinset]
        rcases hx with rfl | rfl
        · exact (h _ _).2 (Or.inr rfl)
        · exact (h _ _).2 (Or.inl rfl)
      have := card_le_card hsub
      rw [card_pair (f.injective.ne (by simp)), card_neighborFinset_eq_degree] at this
      have := G.degree_le_maxDegree (f ⟨1, by omega⟩)
      omega
    rw [satNum_of_path h hn2, indDomNum_of_path h (by omega)]
    omega
  · have hsub : ({f ⟨1, by omega⟩, f ⟨n - 1, by omega⟩} : Finset V) ⊆
        G.neighborFinset (f ⟨0, by omega⟩) := by
      intro x hx
      rw [mem_insert, mem_singleton] at hx
      rw [mem_neighborFinset]
      rcases hx with rfl | rfl
      · exact (h _ _).2 (Or.inl rfl)
      · exact (h _ _).2 (Or.inr (Or.inr (Or.inl ⟨rfl, by simp only; omega⟩)))
    have := card_le_card hsub
    rw [card_pair (f.injective.ne (by simp only [ne_eq, Fin.mk.injEq]; omega)),
      card_neighborFinset_eq_degree] at this
    have := G.degree_le_maxDegree (f ⟨0, by omega⟩)
    omega

/-- `s(G) = i(L(G))`: maximal matchings are the independent dominating sets of the line graph. -/
theorem satNum_eq_indDomNum_lineGraph {V : Type*} [Finite V] (G : SimpleGraph V) :
    satNum G = indDomNum G.lineGraph := by
  classical
  have : Fintype V := Fintype.ofFinite V
  refine le_antisymm ?_ ?_
  · obtain ⟨D, hD, hcard⟩ := exists_indDomNum G.lineGraph
    have he : ∀ e : D, s((Quot.out e.1.1).1, (Quot.out e.1.1).2) = e.1.1 :=
      fun e => Quot.out_eq e.1.1
    have share : ∀ e f : D, ∀ x, x ∈ e.1.1 → x ∈ f.1.1 → e = f := by
      intro e f x h1 h2
      by_contra hne
      have hne' : e.1 ≠ f.1 := fun h => hne (Subtype.ext h)
      exact hD.1 e.2 f.2 hne' (lineGraph_adj_iff_exists.2 ⟨hne', x, h1, h2⟩)
    have m1 : ∀ e : D, (Quot.out e.1.1).1 ∈ e.1.1 := fun e => Sym2.out_fst_mem _
    have m2 : ∀ e : D, (Quot.out e.1.1).2 ∈ e.1.1 := fun e => Sym2.out_snd_mem _
    have hadj : ∀ e : D, G.Adj (Quot.out e.1.1).1 (Quot.out e.1.1).2 := fun e => by
      rw [← mem_edgeSet, he e]
      exact e.1.2
    refine (satNum_le_of_cover (ι := D) (fun e => (Quot.out e.1.1).1)
      (fun e => (Quot.out e.1.1).2) hadj ?_ ?_).trans_eq ?_
    · rintro (e | e) (f | f) h <;> simp only [Sum.elim_inl, Sum.elim_inr] at h
      · exact congrArg _ (share e f _ (m1 e) (h ▸ m1 f))
      · obtain rfl := share e f _ (m1 e) (h ▸ m2 f)
        exact absurd h (hadj e).ne
      · obtain rfl := share e f _ (m2 e) (h ▸ m1 f)
        exact absurd h.symm (hadj e).ne
      · exact congrArg _ (share e f _ (m2 e) (h ▸ m2 f))
    · intro u v huv
      have key : ∀ e : D, ∀ x, x ∈ e.1.1 →
          (Quot.out e.1.1).1 = x ∨ (Quot.out e.1.1).2 = x := by
        intro e x hx
        rw [← he e, Sym2.mem_iff] at hx
        exact hx.imp Eq.symm Eq.symm
      set f : G.edgeSet := ⟨s(u, v), huv⟩ with hf
      by_cases hfD : f ∈ D
      · exact Or.inl ⟨⟨f, hfD⟩, key _ _ (Sym2.mem_mk_left _ _)⟩
      · obtain ⟨g, hg, hgf⟩ := hD.2 f hfD
        obtain ⟨-, x, hxg, hxf⟩ := lineGraph_adj_iff_exists.1 hgf
        rcases Sym2.mem_iff.1 hxf with rfl | rfl
        · exact Or.inl ⟨⟨g, hg⟩, key _ _ hxg⟩
        · exact Or.inr ⟨⟨g, hg⟩, key _ _ hxg⟩
    · rw [← hcard, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  · obtain ⟨M, hM, hcard⟩ := exists_satNum (G := G)
    obtain ⟨hm, hcov⟩ := (isMaximalMatching_iff M).1 hM
    set D : Set G.edgeSet := Subtype.val ⁻¹' M.edgeSet with hDdef
    have hD : IsIndepDominating G.lineGraph D := by
      constructor
      · intro e he f hf hne hadj
        obtain ⟨-, x, hxe, hxf⟩ := lineGraph_adj_iff_exists.1 hadj
        obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.1 hxe
        obtain ⟨z, hz⟩ := Sym2.mem_iff_exists.1 hxf
        have h1 : M.Adj x y := by
          have : e.1 ∈ M.edgeSet := he
          rwa [hy] at this
        have h2 : M.Adj x z := by
          have : f.1 ∈ M.edgeSet := hf
          rwa [hz] at this
        have := hm.eq_of_adj_left h1 h2
        exact hne (Subtype.ext (by rw [hy, hz, this]))
      · rintro ⟨e, he⟩ heD
        induction e using Sym2.ind with
        | h u v =>
          have key : ∀ x ∈ M.verts, x ∈ s(u, v) → ∃ g ∈ D, G.lineGraph.Adj g ⟨s(u, v), he⟩ := by
            intro x hx hxe
            obtain ⟨y, hy, -⟩ := hm hx
            refine ⟨⟨s(x, y), hy.adj_sub⟩, hy, lineGraph_adj_iff_exists.2
              ⟨fun h => heD ?_, x, Sym2.mem_mk_left _ _, hxe⟩⟩
            rw [← h]
            exact hy
          rcases hcov u v he with h | h
          · exact key u h (Sym2.mem_mk_left _ _)
          · exact key v h (Sym2.mem_mk_right _ _)
    refine (indDomNum_le hD).trans_eq ?_
    rw [← hcard]
    exact Set.ncard_preimage_of_injective_subset_range Subtype.val_injective
      (by rw [Subtype.range_coe]; exact M.edgeSet_subset)

/-- The set `D` of the written proof: the vertices `v`, `a` and `b` of every copy. -/
def domSet (N d : ℕ) (hd : 0 < d) : Set (CV N d) :=
  {x | x.2 = none ∨ ∃ l, x.2 = some (l, X ⟨0, hd⟩) ∨ x.2 = some (l, Y ⟨0, hd⟩)}

/-- The closed neighbourhoods of the vertices of `D` partition the vertex set. -/
theorem closedNbhd_partition (hd : 0 < d) (x : CV N d) :
    ∃! u, u ∈ domSet N d hd ∧ (u = x ∨ (chain N d).Adj u x) := by
  let dom : LV d → Option (LV d)
    | X i => some (if i.val = 0 then X i else Y ⟨0, hd⟩)
    | Y j => some (if j.val = 0 then Y j else X ⟨0, hd⟩)
    | P => some (X ⟨0, hd⟩)
    | W => none
    | Q => some (Y ⟨0, hd⟩)
  let f : CV N d → CV N d := fun x =>
    (x.1, x.2.bind fun t => (dom t.2).map fun u => (t.1, u))
  have uniq : ∀ u, u ∈ domSet N d hd → (u = x ∨ (chain N d).Adj u x) → u = f x := by
    rintro ⟨c', s'⟩ (hu | ⟨l', hu | hu⟩) h <;> subst hu <;>
      obtain ⟨c, _ | ⟨l, (i | j) | a⟩⟩ := x <;> (try fin_cases a) <;>
      simp [f, dom, adj_hub_lobe, adj_lobe_hub, adj_lobe_lobe, not_adj_hub_hub, lobeAdj,
        Link, Fin.ext_iff] at h ⊢ <;>
      grind
  have mem : f x ∈ domSet N d hd ∧ (f x = x ∨ (chain N d).Adj (f x) x) := by
    obtain ⟨c, _ | ⟨l, (i | j) | a⟩⟩ := x
    · exact ⟨Or.inl rfl, Or.inl rfl⟩
    · by_cases hi : i.val = 0
      · have : i = ⟨0, hd⟩ := Fin.ext hi
        subst this
        exact ⟨Or.inr ⟨l, Or.inl (by simp [f, dom])⟩, Or.inl (by simp [f, dom])⟩
      · have e : f (c, some (l, X i)) = (c, some (l, Y ⟨0, hd⟩)) := by simp [f, dom, hi]
        rw [e]
        exact ⟨Or.inr ⟨l, Or.inr rfl⟩, Or.inr (Or.inl ⟨rfl, rfl, fun h => hi h.1⟩)⟩
    · by_cases hj : j.val = 0
      · have : j = ⟨0, hd⟩ := Fin.ext hj
        subst this
        exact ⟨Or.inr ⟨l, Or.inr (by simp [f, dom])⟩, Or.inl (by simp [f, dom])⟩
      · have e : f (c, some (l, Y j)) = (c, some (l, X ⟨0, hd⟩)) := by simp [f, dom, hj]
        rw [e]
        exact ⟨Or.inr ⟨l, Or.inl rfl⟩, Or.inr (Or.inl ⟨rfl, rfl, fun h => hj h.2⟩)⟩
    · fin_cases a
      · exact ⟨Or.inr ⟨l, Or.inl rfl⟩, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
      · exact ⟨Or.inl rfl, Or.inr ⟨rfl, rfl⟩⟩
      · exact ⟨Or.inr ⟨l, Or.inr rfl⟩, Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)⟩
  exact ⟨f x, mem, fun u hu => uniq u hu.1 hu.2⟩

end Further

end AchourSaturation
