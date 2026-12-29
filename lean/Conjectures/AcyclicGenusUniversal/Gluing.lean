import Conjectures.AcyclicGenusUniversal.Defs
import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Logic.Equiv.List

/-!
# Closed sets and gluing: Lemma 1 of the written proof

A `Chain k` is a finite graph with an acyclic colouring and an increasing sequence of closed sets. The
vertices of `universalGraph k` are the pairs `(x, C)` where `C` is a chain and `x` is a vertex in its last
set and in no earlier one.

* `universalGraph_colouring`: the colouring of the universal graph is acyclic.
* `exists_embedding`: every countable graph with an acyclic colouring with `k` colours that has a closed
  filtration is an induced subgraph of the universal graph.
* `lemma_one`: the gluing lemma.
-/

namespace AcyclicGenusUniversal

open SimpleGraph
open scoped Classical

/-! ## Moving walks to another graph -/

section Transfer

variable {V W α β : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {c : V → α} {d : W → β}

lemma twoColoured_iff {u v : V} (p : G.Walk u v) : TwoColoured c p ↔
    ∃ x ∈ p.support, ∃ y ∈ p.support, ∀ z ∈ p.support, c z = c x ∨ c z = c y := by
  constructor
  · rintro ⟨a, b, h⟩
    have key : ∀ a b, (∀ x ∈ p.support, c x = a ∨ c x = b) → c u = a →
        ∃ x ∈ p.support, ∃ y ∈ p.support, ∀ z ∈ p.support, c z = c x ∨ c z = c y := by
      intro a b h hu
      by_cases h1 : ∃ y ∈ p.support, c y = b
      · obtain ⟨y, hy, h1⟩ := h1
        exact ⟨u, p.start_mem_support, y, hy, fun z hz => by rw [hu, h1]; exact h z hz⟩
      · push Not at h1
        exact ⟨u, p.start_mem_support, u, p.start_mem_support, fun z hz =>
          .inl (((h z hz).resolve_right (h1 z hz)).trans hu.symm)⟩
    rcases h u p.start_mem_support with h1 | h1
    · exact key a b h h1
    · exact key b a (fun x hx => (h x hx).symm) h1
  · rintro ⟨x, -, y, -, h⟩
    exact ⟨c x, c y, h⟩

variable {s : Set V} {φ : V → W} (hinj : Set.InjOn φ s)
  (hadj : ∀ u ∈ s, ∀ v ∈ s, G.Adj u v → H.Adj (φ u) (φ v))

/-- The map from the induced subgraph. -/
def inducedHom : G.induce s →g H := ⟨fun x => φ x, fun {a b} h => hadj a a.2 b b.2 h⟩

include hinj in
lemma inducedHom_injective : Function.Injective (inducedHom hadj) := fun a b h =>
  Subtype.ext (hinj a.2 b.2 h)

/-- The image of a walk. -/
def moveWalk {u v : V} (p : G.Walk u v) (hp : ∀ x ∈ p.support, x ∈ s) : H.Walk (φ u) (φ v) :=
  (p.induce s hp).map (inducedHom hadj)

lemma support_moveWalk {u v : V} (p : G.Walk u v) (hp : ∀ x ∈ p.support, x ∈ s) :
    (moveWalk hadj p hp).support = p.support.map φ := by
  have h1 := congrArg Walk.support (Walk.map_induce p hp)
  have h2 := (Walk.support_map _ _).symm.trans h1
  refine Eq.trans ?_ (congrArg (List.map φ) h2)
  refine (Walk.support_map _ _).trans (Eq.trans ?_ List.map_map.symm)
  rfl

lemma twoColoured_moveWalk {u v : V} {p : G.Walk u v} (hp : ∀ x ∈ p.support, x ∈ s)
    (hc : ∀ u ∈ s, ∀ v ∈ s, c u = c v → d (φ u) = d (φ v)) (h : TwoColoured c p) :
    TwoColoured d (moveWalk hadj p hp) := by
  obtain ⟨x, hx, y, hy, h⟩ := (twoColoured_iff p).1 h
  refine ⟨d (φ x), d (φ y), fun z hz => ?_⟩
  rw [support_moveWalk] at hz
  obtain ⟨z, hz', rfl⟩ := List.mem_map.1 hz
  exact (h z hz').imp (hc _ (hp z hz') _ (hp x hx)) (hc _ (hp z hz') _ (hp y hy))

include hinj in
lemma isPath_moveWalk {u v : V} {p : G.Walk u v} (hp : ∀ x ∈ p.support, x ∈ s) (h : p.IsPath) :
    (moveWalk hadj p hp).IsPath := by
  refine (Walk.isPath_map_iff_of_injective (inducedHom_injective hinj hadj)).2 ?_
  refine (Walk.isPath_map_iff_of_injective (f := (Embedding.induce (G := G) s).toHom)
    Subtype.val_injective).1 ?_
  rwa [Walk.map_induce]

lemma length_moveWalk {u v : V} (p : G.Walk u v) (hp : ∀ x ∈ p.support, x ∈ s) :
    (moveWalk hadj p hp).length = p.length := by
  have h := congrArg List.length (support_moveWalk hadj p hp)
  rw [List.length_map, Walk.length_support, Walk.length_support] at h
  omega

include hinj in
lemma isCycle_moveWalk {u : V} {p : G.Walk u u} (hp : ∀ x ∈ p.support, x ∈ s) (h : p.IsCycle) :
    (moveWalk hadj p hp).IsCycle := by
  refine (Walk.isCycle_map_iff_of_injective (inducedHom_injective hinj hadj)).2 ?_
  refine (Walk.isCycle_map_iff_of_injective (f := (Embedding.induce (G := G) s).toHom)
    Subtype.val_injective).1 ?_
  rwa [Walk.map_induce]

include hinj hadj in
/-- A cycle inside `s` cannot have two colours if the image is acyclically coloured. -/
lemma not_twoColoured_cycle (hH : IsAcyclicColoring H d)
    (hc : ∀ u ∈ s, ∀ v ∈ s, c u = c v → d (φ u) = d (φ v)) {u : V} {p : G.Walk u u}
    (hp : ∀ x ∈ p.support, x ∈ s) (h : p.IsCycle) : ¬ TwoColoured c p := fun h' =>
  hH.2 _ _ (isCycle_moveWalk hinj hadj hp h) (twoColoured_moveWalk hadj hp hc h')

include hinj hadj in
/-- A path inside `s` that leaves a set whose image is closed cannot have two colours. -/
lemma not_twoColoured_path {T : Set W} (hT : IsClosedIn H d T)
    (hc : ∀ u ∈ s, ∀ v ∈ s, c u = c v → d (φ u) = d (φ v)) {u v : V} {p : G.Walk u v}
    (hp : ∀ x ∈ p.support, x ∈ s) (h : p.IsPath) (hu : φ u ∈ T) (hv : φ v ∈ T) (huv : u ≠ v)
    (hl : 2 ≤ p.length) (hin : ∀ x ∈ p.support, x ≠ u → x ≠ v → φ x ∉ T) : ¬ TwoColoured c p := by
  intro h'
  refine hT _ _ (moveWalk hadj p hp) (isPath_moveWalk hinj hadj hp h) hu hv
    (fun h => huv (hinj (hp _ p.start_mem_support) (hp _ p.end_mem_support) h))
    (by rwa [length_moveWalk]) (fun y hy h1 h2 => ?_) (twoColoured_moveWalk hadj hp hc h')
  rw [support_moveWalk] at hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  exact hin x hx (fun h => h1 (congrArg φ h)) (fun h => h2 (congrArg φ h))

/-- A vertex of a walk with an edge has a neighbour. -/
lemma exists_adj_of_mem {u v : V} {p : G.Walk u v} (hp : 0 < p.length) {x : V} (hx : x ∈ p.support) :
    ∃ y, G.Adj x y := by
  obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.1 hx
  by_cases h : i = p.length
  · have := p.adj_getVert_succ (i := i - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at this
    exact ⟨_, this.symm⟩
  · exact ⟨_, p.adj_getVert_succ (by omega)⟩

/-- An excursion of a cycle into a set `X`: if the cycle has a vertex in `X`, every neighbour of `X` on
the cycle lies in `X` or in `Y`, and the cycle starts outside both sets, then there is a path on the cycle
between two different vertices of `Y` with all inner vertices in `X`. -/
lemma exists_excursion {b : V} {p : G.Walk b b} (hp : p.IsCycle) {X Y : Set V} (hbX : b ∉ X)
    (hbY : b ∉ Y) {a : V} (ha : a ∈ p.support) (haX : a ∈ X)
    (hXY : ∀ x ∈ p.support, ∀ y ∈ p.support, x ∈ X → y ∉ X → G.Adj x y → y ∈ Y) :
    ∃ (u v : V) (q : G.Walk u v), q.IsPath ∧ u ∈ Y ∧ u ∉ X ∧ v ∈ Y ∧ v ∉ X ∧ u ≠ v ∧ 2 ≤ q.length ∧
      (∀ x ∈ q.support, x ∈ p.support) ∧ ∀ x ∈ q.support, x ≠ u → x ≠ v → x ∈ X := by
  obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.1 ha
  set f := p.getVert with hf
  have hf0 : f 0 = b := p.getVert_zero
  have hfL : f p.length = b := p.getVert_length
  have hmem : ∀ i, f i ∈ p.support := fun i => p.getVert_mem_support i
  -- the last vertex before `j` outside `X`
  obtain ⟨lo, h1, h2, h3⟩ : ∃ lo < j, f lo ∉ X ∧ ∀ i, lo < i → i ≤ j → f i ∈ X := by
    have h0 : ∃ m, m ≤ j ∧ f (j - m) ∉ X := ⟨j, le_rfl, by rw [Nat.sub_self, hf0]; exact hbX⟩
    refine ⟨j - Nat.find h0, ?_, (Nat.find_spec h0).2, fun i hi hij => ?_⟩
    · have h4 : Nat.find h0 ≠ 0 := fun h => by
        have := (Nat.find_spec h0).2
        rw [h] at this
        exact this haX
      have := (Nat.find_spec h0).1
      omega
    · by_contra h4
      have := Nat.find_min h0 (m := j - i) (by omega)
      exact this ⟨by omega, by rwa [show j - (j - i) = i by omega]⟩
  -- the next vertex after `j` outside `X`
  obtain ⟨hi, k1, k2, k3, k4⟩ : ∃ hi, j < hi ∧ hi ≤ p.length ∧ f hi ∉ X ∧
      ∀ i, j ≤ i → i < hi → f i ∈ X := by
    have h0 : ∃ m, j ≤ m ∧ m ≤ p.length ∧ f m ∉ X := ⟨p.length, hj, le_rfl, by rw [hfL]; exact hbX⟩
    obtain ⟨m1, m2, m3⟩ := Nat.find_spec h0
    refine ⟨Nat.find h0, lt_of_le_of_ne m1 fun h => m3 (h ▸ haX), m2, m3, fun i h4 h5 => ?_⟩
    by_contra h6
    exact Nat.find_min h0 h5 ⟨h4, by omega, h6⟩
  have hX : ∀ i, lo < i → i < hi → f i ∈ X := fun i h4 h5 =>
    (le_total i j).elim (h3 i h4) fun h => k4 i h h5
  have hloY : f lo ∈ Y := hXY _ (hmem (lo + 1)) _ (hmem lo) (hX _ (by omega) (by omega)) h2
    (p.adj_getVert_succ (by omega)).symm
  have hhiY : f hi ∈ Y := by
    refine hXY _ (hmem (hi - 1)) _ (hmem hi) (hX _ (by omega) (by omega)) k3 ?_
    have := p.adj_getVert_succ (i := hi - 1) (by omega)
    rwa [Nat.sub_add_cancel (by omega)] at this
  have hlo0 : lo ≠ 0 := by rintro rfl; exact hbY (hf0 ▸ hloY)
  have hhiL : hi ≠ p.length := by rintro rfl; exact hbY (hfL ▸ hhiY)
  -- the path
  let t := p.tail
  have ht : t.IsPath := hp.isPath_tail
  have htl : t.length = p.length - 1 := p.length_tail
  have htv : ∀ n, t.getVert n = f (n + 1) := fun n => p.getVert_tail
  let q := (t.drop (lo - 1)).take (hi - lo)
  have hq : q.IsPath := (ht.drop _).take _
  have hql : q.length = hi - lo := by
    rw [Walk.take_length, Walk.drop_length, htl]; omega
  have hqv : ∀ n ≤ hi - lo, q.getVert n = f (lo + n) := by
    intro n hn
    rw [Walk.take_getVert, Walk.drop_getVert, htv]
    congr 1; omega
  have e1 : t.getVert (lo - 1) = f lo := by rw [htv]; congr 1; omega
  have e2 : (t.drop (lo - 1)).getVert (hi - lo) = f hi := by
    rw [Walk.drop_getVert, htv]; congr 1; omega
  refine ⟨_, _, q, hq, ?_, ?_, ?_, ?_, fun h => ?_, by omega, fun x hx => ?_, fun x hx hx1 hx2 => ?_⟩
  · rw [e1]; exact hloY
  · rw [e1]; exact h2
  · rw [e2]; exact hhiY
  · rw [e2]; exact k3
  · have h := e1.symm.trans (h.trans e2)
    have := hp.getVert_injOn (show lo ∈ {i | 1 ≤ i ∧ i ≤ p.length} from ⟨by omega, by omega⟩)
      (show hi ∈ {i | 1 ≤ i ∧ i ≤ p.length} from ⟨by omega, by omega⟩) h
    omega
  · obtain ⟨n, rfl, hn⟩ := Walk.mem_support_iff_exists_getVert.1 hx
    rw [hqv n (by omega)]
    exact hmem _
  · obtain ⟨n, rfl, hn⟩ := Walk.mem_support_iff_exists_getVert.1 hx
    rw [hqv n (by omega)] at hx1 hx2 ⊢
    rw [e1] at hx1
    rw [e2] at hx2
    have n1 : n ≠ 0 := by rintro rfl; exact hx1 rfl
    have n2 : n ≠ hi - lo := by
      rintro rfl; exact hx2 (congrArg f (by omega))
    exact hX _ (by omega) (by omega)

end Transfer

/-! ## Chains -/

/-- A chain of level `lvl`: a finite graph on a set `dom` of natural numbers with an acyclic colouring
with the colours `0, …, k - 1` and closed sets `S₁ ⊆ … ⊆ S_lvl = dom`. The sets are given by the function
`rank`, where `rank x` is the least `i` with `x ∈ S_i`. The functions `rank` and `col` are zero and the
graph has no edges outside `dom`, so that equal chains have equal data. As in the written proof, `S_lvl`
itself need not be mentioned in the last condition. -/
@[ext] structure Chain (k : ℕ) where
  /-- The level. -/
  lvl : ℕ
  /-- The vertices. -/
  dom : Finset ℕ
  /-- The number of the first set that contains a vertex. -/
  rank : ℕ → ℕ
  /-- The colouring. -/
  col : ℕ → ℕ
  /-- The graph. -/
  graph : SimpleGraph ℕ
  rank_pos : ∀ x ∈ dom, 1 ≤ rank x
  rank_le : ∀ x ∈ dom, rank x ≤ lvl
  rank_out : ∀ x ∉ dom, rank x = 0
  col_lt : ∀ x ∈ dom, col x < k
  col_out : ∀ x ∉ dom, col x = 0
  adj_dom : ∀ x y, graph.Adj x y → x ∈ dom
  acyclic : IsAcyclicColoring graph col
  closed : ∀ i < lvl, IsClosedIn graph col {x | x ∈ dom ∧ rank x ≤ i}

namespace Chain

variable {k : ℕ}

instance : Countable (Chain k) := by
  let F : Chain k → ℕ × Finset (ℕ × ℕ × ℕ) × Finset (ℕ × ℕ) := fun C =>
    (C.lvl, C.dom.image fun x => (x, C.rank x, C.col x),
      (C.dom ×ˢ C.dom).filter fun p => C.graph.Adj p.1 p.2)
  refine Function.Injective.countable (f := F) fun C D h => ?_
  have h1 : C.lvl = D.lvl := congrArg Prod.fst h
  have h2 : (C.dom.image fun x => (x, C.rank x, C.col x)) = D.dom.image fun x =>
      (x, D.rank x, D.col x) := congrArg (fun p => p.2.1) h
  have h3 : ((C.dom ×ˢ C.dom).filter fun p => C.graph.Adj p.1 p.2) =
      (D.dom ×ˢ D.dom).filter fun p => D.graph.Adj p.1 p.2 := congrArg (fun p => p.2.2) h
  have key : ∀ C D : Chain k, (C.dom.image fun x => (x, C.rank x, C.col x)) = (D.dom.image fun x =>
      (x, D.rank x, D.col x)) → ∀ x ∈ C.dom, x ∈ D.dom ∧ C.rank x = D.rank x ∧ C.col x = D.col x := by
    intro C D h x hx
    have h4 : (x, C.rank x, C.col x) ∈ D.dom.image fun x => (x, D.rank x, D.col x) := by
      rw [← h]; exact Finset.mem_image_of_mem _ hx
    obtain ⟨y, hy, h5⟩ := Finset.mem_image.1 h4
    simp only [Prod.mk.injEq] at h5
    obtain ⟨rfl, h6, h7⟩ := h5
    exact ⟨hy, h6.symm, h7.symm⟩
  have hdom : ∀ x, x ∈ C.dom ↔ x ∈ D.dom := fun x =>
    ⟨fun hx => (key C D h2 x hx).1, fun hx => (key D C h2.symm x hx).1⟩
  refine Chain.ext h1 (Finset.ext hdom) (funext fun x => ?_) (funext fun x => ?_) ?_
  · by_cases hx : x ∈ C.dom
    · exact (key C D h2 x hx).2.1
    · rw [C.rank_out x hx, D.rank_out x fun h => hx ((hdom x).2 h)]
  · by_cases hx : x ∈ C.dom
    · exact (key C D h2 x hx).2.2
    · rw [C.col_out x hx, D.col_out x fun h => hx ((hdom x).2 h)]
  · have key2 : ∀ C : Chain k, ∀ x y, C.graph.Adj x y ↔
        (x, y) ∈ (C.dom ×ˢ C.dom).filter fun p => C.graph.Adj p.1 p.2 := fun C x y => by
      rw [Finset.mem_filter, Finset.mem_product]
      exact ⟨fun h => ⟨⟨C.adj_dom x y h, C.adj_dom y x h.symm⟩, h⟩, fun h => h.2⟩
    ext x y
    rw [key2 C, key2 D, h3]

/-- The vertices of rank at most `i`. -/
def IsIn (C : Chain k) (i x : ℕ) : Prop := x ∈ C.dom ∧ C.rank x ≤ i

/-- The ranks in the restriction. -/
noncomputable def resRank (C : Chain k) (i x : ℕ) : ℕ := if C.IsIn i x then C.rank x else 0

/-- The colours in the restriction. -/
noncomputable def resCol (C : Chain k) (i x : ℕ) : ℕ := if C.IsIn i x then C.col x else 0

/-- The graph of the restriction. -/
def resGraph (C : Chain k) (i : ℕ) : SimpleGraph ℕ where
  Adj x y := C.graph.Adj x y ∧ C.rank x ≤ i ∧ C.rank y ≤ i
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma resRank_of {C : Chain k} {i x : ℕ} (h : C.IsIn i x) : C.resRank i x = C.rank x := ite_eq_left h

lemma resCol_of {C : Chain k} {i x : ℕ} (h : C.IsIn i x) : C.resCol i x = C.col x := ite_eq_left h

lemma resGraph_isIn {C : Chain k} {i x y : ℕ} (h : (C.resGraph i).Adj x y) : C.IsIn i x :=
  ⟨C.adj_dom x y h.1, h.2.1⟩

/-- The restriction of a chain to its first `i` sets. -/
noncomputable def res (C : Chain k) (i : ℕ) : Chain k where
  lvl := min i C.lvl
  dom := C.dom.filter fun x => C.rank x ≤ i
  rank := C.resRank i
  col := C.resCol i
  graph := C.resGraph i
  rank_pos x hx := by
    have hx := Finset.mem_filter.1 hx
    rw [resRank_of hx]
    exact C.rank_pos x hx.1
  rank_le x hx := by
    have hx := Finset.mem_filter.1 hx
    rw [resRank_of hx]
    exact le_min hx.2 (C.rank_le x hx.1)
  rank_out x hx := ite_eq_right fun h => hx (Finset.mem_filter.2 h)
  col_lt x hx := by
    have hx := Finset.mem_filter.1 hx
    rw [resCol_of hx]
    exact C.col_lt x hx.1
  col_out x hx := ite_eq_right fun h => hx (Finset.mem_filter.2 h)
  adj_dom x y h := Finset.mem_filter.2 (resGraph_isIn h)
  acyclic := by
    refine ⟨fun u v h => ?_, fun v p hp => ?_⟩
    · rw [resCol_of (resGraph_isIn h), resCol_of (resGraph_isIn h.symm)]
      exact C.acyclic.1 u v h.1
    · refine not_twoColoured_cycle (H := C.graph) (s := {x | C.IsIn i x}) (φ := id)
        (Set.injOn_id _) (fun u _ v _ (h : (C.resGraph i).Adj u v) => h.1) C.acyclic
        (fun u hu v hv h => ?_) (fun x hx => ?_) hp
      · rwa [resCol_of hu, resCol_of hv] at h
      · obtain ⟨y, hy⟩ := exists_adj_of_mem (by have := hp.three_le_length; omega) hx
        exact resGraph_isIn hy
  closed j hj := by
    intro u v p hp hu hv huv hl hin
    have hmem : ∀ x, (x ∈ C.dom.filter (fun x => C.rank x ≤ i) ∧ C.resRank i x ≤ j) ↔
        C.IsIn i x ∧ C.rank x ≤ j := by
      intro x
      rw [Finset.mem_filter]
      constructor
      · rintro ⟨h1, h2⟩
        rw [resRank_of h1] at h2
        exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by rwa [resRank_of h1]⟩
    have hs : ∀ x ∈ p.support, C.IsIn i x := fun x hx => by
      obtain ⟨y, hy⟩ := exists_adj_of_mem (by omega) hx
      exact resGraph_isIn hy
    refine not_twoColoured_path (H := C.graph) (s := {x | C.IsIn i x}) (φ := id) (Set.injOn_id _)
      (fun u _ v _ (h : (C.resGraph i).Adj u v) => h.1) (C.closed j (by omega))
      (fun u hu v hv h => ?_) hs hp ?_ ?_ huv hl
      (fun x hx h1 h2 h3 => hin x hx h1 h2 ((hmem x).2 ⟨hs x hx, h3.2⟩))
    · rwa [resCol_of hu, resCol_of hv] at h
    · have := (hmem u).1 hu; exact ⟨this.1.1, this.2⟩
    · have := (hmem v).1 hv; exact ⟨this.1.1, this.2⟩

variable (C : Chain k)

lemma mem_res {i x : ℕ} : x ∈ (C.res i).dom ↔ C.IsIn i x := Finset.mem_filter

lemma res_rank {i x : ℕ} (h : C.IsIn i x) : (C.res i).rank x = C.rank x := ite_eq_left h

lemma res_col {i x : ℕ} (h : C.IsIn i x) : (C.res i).col x = C.col x := ite_eq_left h

lemma res_adj {i x y : ℕ} :
    (C.res i).graph.Adj x y ↔ C.graph.Adj x y ∧ C.rank x ≤ i ∧ C.rank y ≤ i := Iff.rfl

lemma isIn_res {i j x : ℕ} : (C.res i).IsIn j x ↔ C.IsIn (min i j) x := by
  unfold IsIn
  rw [mem_res]
  constructor
  · rintro ⟨h1, h2⟩
    rw [C.res_rank h1] at h2
    exact ⟨h1.1, le_min h1.2 h2⟩
  · rintro ⟨h1, h2⟩
    have h3 : C.IsIn i x := ⟨h1, h2.trans (min_le_left _ _)⟩
    exact ⟨h3, by rw [C.res_rank h3]; exact h2.trans (min_le_right _ _)⟩

lemma res_res (i j : ℕ) : (C.res i).res j = C.res (min i j) := by
  have h0 : ∀ {x}, C.IsIn (min i j) x → C.IsIn i x := fun h => ⟨h.1, h.2.trans (min_le_left _ _)⟩
  refine Chain.ext ?_ (Finset.ext fun x => ?_) (funext fun x => ?_) (funext fun x => ?_) ?_
  · show min j (min i C.lvl) = min (min i j) C.lvl
    omega
  · rw [mem_res, mem_res, isIn_res]
  · by_cases h : C.IsIn (min i j) x
    · rw [res_rank _ ((C.isIn_res).2 h), C.res_rank h, C.res_rank (h0 h)]
    · rw [rank_out _ _ fun h' => h ((C.isIn_res).1 ((mem_res _).1 h')),
        rank_out _ _ fun h' => h ((mem_res _).1 h')]
  · by_cases h : C.IsIn (min i j) x
    · rw [res_col _ ((C.isIn_res).2 h), C.res_col h, C.res_col (h0 h)]
    · rw [col_out _ _ fun h' => h ((C.isIn_res).1 ((mem_res _).1 h')),
        col_out _ _ fun h' => h ((mem_res _).1 h')]
  · ext x y
    rw [res_adj, res_adj, res_adj]
    constructor
    · rintro ⟨⟨h1, h2, h3⟩, h4, h5⟩
      rw [C.res_rank ⟨C.adj_dom _ _ h1, h2⟩] at h4
      rw [C.res_rank ⟨C.adj_dom _ _ h1.symm, h3⟩] at h5
      exact ⟨h1, le_min h2 h4, le_min h3 h5⟩
    · rintro ⟨h1, h2, h3⟩
      have h2' := h2.trans (min_le_left i j)
      have h3' := h3.trans (min_le_left i j)
      rw [C.res_rank ⟨C.adj_dom _ _ h1, h2'⟩, C.res_rank ⟨C.adj_dom _ _ h1.symm, h3'⟩]
      exact ⟨⟨h1, h2', h3'⟩, h2.trans (min_le_right _ _), h3.trans (min_le_right _ _)⟩

lemma res_lvl_self : C.res C.lvl = C := by
  have h0 : ∀ {x}, x ∈ C.dom → C.IsIn C.lvl x := fun h => ⟨h, C.rank_le _ h⟩
  refine Chain.ext (min_self _) (Finset.ext fun x => ?_) (funext fun x => ?_) (funext fun x => ?_) ?_
  · rw [mem_res]; exact ⟨fun h => h.1, h0⟩
  · by_cases h : x ∈ C.dom
    · exact C.res_rank (h0 h)
    · rw [C.rank_out x h, rank_out _ _ fun h' => h ((mem_res _).1 h').1]
  · by_cases h : x ∈ C.dom
    · exact C.res_col (h0 h)
    · rw [C.col_out x h, col_out _ _ fun h' => h ((mem_res _).1 h').1]
  · ext x y
    rw [res_adj]
    exact ⟨fun h => h.1, fun h => ⟨h, C.rank_le _ (C.adj_dom _ _ h), C.rank_le _ (C.adj_dom _ _ h.symm)⟩⟩

/-- `D` is a restriction of `C`. -/
def IsRes (D C : Chain k) : Prop := C.res D.lvl = D

variable {C}

lemma IsRes.refl (C : Chain k) : IsRes C C := C.res_lvl_self

lemma IsRes.lvl_le {C D : Chain k} (h : IsRes D C) : D.lvl ≤ C.lvl := by
  have : min D.lvl C.lvl = D.lvl := congrArg Chain.lvl h
  omega

lemma isRes_res (C : Chain k) (i : ℕ) : IsRes (C.res i) C := by
  show C.res (min i C.lvl) = C.res i
  rcases le_total i C.lvl with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    have := C.res_res C.lvl i
    rw [res_lvl_self, min_eq_left h] at this
    exact this.symm

/-- The restrictions of a chain are linearly ordered. -/
lemma IsRes.of_lvl_le {C D D' : Chain k} (h : IsRes D C) (h' : IsRes D' C) (hl : D.lvl ≤ D'.lvl) :
    IsRes D D' := by
  unfold IsRes at h h' ⊢
  calc D'.res D.lvl = (C.res D'.lvl).res D.lvl := by rw [h']
    _ = C.res D.lvl := by rw [res_res, min_eq_right hl]
    _ = D := h

lemma IsRes.trans {C D E : Chain k} (h : IsRes E D) (h' : IsRes D C) : IsRes E C := by
  have := h.lvl_le
  unfold IsRes at h h' ⊢
  calc C.res E.lvl = (C.res D.lvl).res E.lvl := by rw [res_res, min_eq_right this]
    _ = D.res E.lvl := by rw [h']
    _ = E := h

/-- Two chains are comparable if one is a restriction of the other. -/
def Comparable (C D : Chain k) : Prop := IsRes C D ∨ IsRes D C

/-- Incomparable chains `C` and `D`: there is a least restriction of `C` that is not a restriction of
`D`. -/
lemma exists_split {C D : Chain k} (h : ¬ Comparable C D) :
    ∃ m < C.lvl, C.res m = D.res m ∧ ¬ IsRes (C.res (m + 1)) D := by
  have h0 : ∃ n, n ≤ C.lvl ∧ ¬ IsRes (C.res n) D := ⟨C.lvl, le_rfl, by
    rw [res_lvl_self]; exact fun h' => h (.inl h')⟩
  obtain ⟨h1, h2⟩ := Nat.find_spec h0
  set n := Nat.find h0 with hn
  have hempty : ∀ C D : Chain k, C.res 0 = D.res 0 := by
    have h3 : ∀ (C : Chain k) x, ¬ C.IsIn 0 x := fun C x hx => by
      have := C.rank_pos x hx.1
      have := hx.2
      omega
    intro C D
    refine Chain.ext (by show min 0 _ = min 0 _; omega) (Finset.ext fun x => ?_) (funext fun x => ?_)
      (funext fun x => ?_) ?_
    · rw [mem_res, mem_res]; exact iff_of_false (h3 C x) (h3 D x)
    · rw [rank_out _ _ fun h => h3 C x ((mem_res _).1 h), rank_out _ _ fun h => h3 D x ((mem_res _).1 h)]
    · rw [col_out _ _ fun h => h3 C x ((mem_res _).1 h), col_out _ _ fun h => h3 D x ((mem_res _).1 h)]
    · ext x y
      rw [res_adj, res_adj]
      exact iff_of_false (fun h => h3 C x ⟨C.adj_dom _ _ h.1, h.2.1⟩)
        (fun h => h3 D x ⟨D.adj_dom _ _ h.1, h.2.1⟩)
  have hn0 : n ≠ 0 := by
    intro h3
    rw [h3, hempty C D] at h2
    exact h2 (isRes_res D 0)
  refine ⟨n - 1, by omega, ?_, by rwa [Nat.sub_add_cancel (by omega)]⟩
  have h3 : IsRes (C.res (n - 1)) D := by
    by_contra h3
    exact Nat.find_min h0 (m := n - 1) (by omega) ⟨by omega, h3⟩
  have h4 : (C.res (n - 1)).lvl = n - 1 := by show min _ _ = _; omega
  unfold IsRes at h3
  rw [h4] at h3
  exact h3.symm

end Chain

/-! ## The universal graph -/

variable {k : ℕ}

/-- The vertices of the universal graph: pairs `(x, C)` where `x` is in the last set of the chain `C` and
in no earlier one. -/
def UVertex (k : ℕ) : Type := {p : ℕ × Chain k // p.1 ∈ p.2.dom ∧ p.2.rank p.1 = p.2.lvl}

instance : Countable (UVertex k) := Subtype.countable

/-- The number `x` of the vertex `(x, C)`. -/
def UVertex.num (v : UVertex k) : ℕ := v.1.1

/-- The chain `C` of the vertex `(x, C)`. -/
def UVertex.chain (v : UVertex k) : Chain k := v.1.2

/-- The universal graph. Two vertices `(x, C)` and `(y, D)` are adjacent if one of the chains is a
restriction of the other and `x` and `y` are adjacent in the larger one. -/
def universalGraph (k : ℕ) : SimpleGraph (UVertex k) where
  Adj u v := (Chain.IsRes v.chain u.chain ∧ u.chain.graph.Adj u.num v.num) ∨
    (Chain.IsRes u.chain v.chain ∧ v.chain.graph.Adj u.num v.num)
  symm := ⟨fun _ _ h => h.elim (fun h => .inr ⟨h.1, h.2.symm⟩) fun h => .inl ⟨h.1, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.elim (fun h => h.2.ne rfl) fun h => h.2.ne rfl⟩

/-- The colour of `(x, C)` is the colour of `x` in `C`. -/
def ucol (v : UVertex k) : ℕ := v.chain.col v.num

lemma UVertex.mem (v : UVertex k) : v.num ∈ v.chain.dom := v.2.1

lemma UVertex.rank (v : UVertex k) : v.chain.rank v.num = v.chain.lvl := v.2.2

/-- The vertices whose chains are restrictions of `C`. -/
def below (C : Chain k) : Set (UVertex k) := {v | Chain.IsRes v.chain C}

section Below

variable {C : Chain k} {u v : UVertex k} (hu : u ∈ below C) (hv : v ∈ below C)
include hu

lemma below_isIn : C.IsIn u.chain.lvl u.num := by
  have h := u.mem
  rw [← (show C.res u.chain.lvl = u.chain from hu), Chain.mem_res] at h
  exact h

lemma below_rank : C.rank u.num = u.chain.lvl := by
  have h := C.res_rank (below_isIn hu)
  rw [(show C.res u.chain.lvl = u.chain from hu), u.rank] at h
  exact h.symm

lemma below_col : C.col u.num = ucol u := by
  have h := C.res_col (below_isIn hu)
  rw [(show C.res u.chain.lvl = u.chain from hu)] at h
  exact h.symm

include hv

lemma below_injective (h : u.num = v.num) : u = v := by
  have h1 : u.chain.lvl = v.chain.lvl := by rw [← below_rank hu, ← below_rank hv, h]
  have h2 : u.chain = v.chain := by
    rw [← (show C.res u.chain.lvl = u.chain from hu), ← (show C.res v.chain.lvl = v.chain from hv), h1]
  exact Subtype.ext (Prod.ext h h2)

/-- The projection is an isomorphism from the subgraph induced on `below C` to the graph of `C`. -/
lemma below_adj : (universalGraph k).Adj u v ↔ C.graph.Adj u.num v.num := by
  have key : ∀ {u v : UVertex k}, u ∈ below C → v ∈ below C → v.chain.lvl ≤ u.chain.lvl →
      (u.chain.graph.Adj u.num v.num ↔ C.graph.Adj u.num v.num) := by
    intro u v hu hv h
    have h1 := C.res_adj (i := u.chain.lvl) (x := u.num) (y := v.num)
    rw [(show C.res u.chain.lvl = u.chain from hu), below_rank hu, below_rank hv] at h1
    rw [h1]
    exact ⟨fun h => h.1, fun h' => ⟨h', le_rfl, h⟩⟩
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact (key hu hv h1.lvl_le).1 h2
    · exact ((key hv hu h1.lvl_le).1 h2.symm).symm
  · intro h
    rcases le_total v.chain.lvl u.chain.lvl with h1 | h1
    · exact .inl ⟨hv.of_lvl_le hu h1, (key hu hv h1).2 h⟩
    · exact .inr ⟨hu.of_lvl_le hv h1, ((key hv hu h1).2 h.symm).symm⟩

end Below

/-- The colouring of the universal graph is acyclic. -/
theorem universalGraph_colouring (k : ℕ) : IsAcyclicColoring (universalGraph k) ucol := by
  have hproper : ∀ u v : UVertex k, (universalGraph k).Adj u v → ucol u ≠ ucol v := by
    have key : ∀ u v : UVertex k, Chain.IsRes v.chain u.chain → (universalGraph k).Adj u v →
        ucol u ≠ ucol v := by
      intro u v h huv
      have hu : u ∈ below u.chain := Chain.IsRes.refl _
      rw [← below_col hu, ← below_col (C := u.chain) (u := v) h]
      exact u.chain.acyclic.1 _ _ ((below_adj hu h).1 huv)
    intro u v h
    rcases h with h' | h'
    · exact key u v h'.1 (.inl h')
    · exact (key v u h'.1 (.inl ⟨h'.1, h'.2.symm⟩)).symm
  refine ⟨hproper, fun w p hp htwo => ?_⟩
  -- a cycle does not lie below one chain
  have hbelow : ∀ C : Chain k, ¬ ∀ v ∈ p.support, v ∈ below C := by
    intro C h
    exact not_twoColoured_cycle (H := C.graph) (d := C.col) (φ := UVertex.num)
      (fun u hu v hv h => below_injective hu hv h) (fun u hu v hv h => (below_adj hu hv).1 h) C.acyclic
      (fun u hu v hv h => by rw [below_col hu, below_col hv]; exact h) h hp htwo
  let M := p.support.toFinset.sup fun v => v.chain.lvl
  have hM : ∀ v ∈ p.support, v.chain.lvl ≤ M := fun v hv =>
    Finset.le_sup (f := fun v : UVertex k => v.chain.lvl) (List.mem_toFinset.2 hv)
  -- the largest of pairwise comparable chains
  have hlargest : ∀ X : Set (UVertex k), (∃ v ∈ p.support, v ∈ X) → (∀ u ∈ p.support, ∀ v ∈ p.support,
      u ∈ X → v ∈ X → Chain.Comparable u.chain v.chain) → ∃ u ∈ p.support, u ∈ X ∧
      ∀ v ∈ p.support, v ∈ X → v ∈ below u.chain := by
    rintro X ⟨v, hv, hvX⟩ h
    obtain ⟨u, hu, hmax⟩ := (p.support.toFinset.filter (· ∈ X)).exists_max_image
      (fun v => v.chain.lvl) ⟨v, Finset.mem_filter.2 ⟨List.mem_toFinset.2 hv, hvX⟩⟩
    obtain ⟨hu, huX⟩ := Finset.mem_filter.1 hu
    refine ⟨u, List.mem_toFinset.1 hu, huX, fun v hv hvX => ?_⟩
    have h1 := hmax v (Finset.mem_filter.2 ⟨List.mem_toFinset.2 hv, hvX⟩)
    rcases h u (List.mem_toFinset.1 hu) v hv huX hvX with h2 | h2
    · have h3 : u.chain.lvl = v.chain.lvl := le_antisymm h2.lvl_le h1
      unfold Chain.IsRes at h2
      rw [h3, Chain.res_lvl_self] at h2
      rw [below, Set.mem_ofPred_eq, h2]
      exact Chain.IsRes.refl _
    · exact h2
  -- `P m`: a restriction of level `m + 1` that some vertices extend, while another vertex does not
  -- extend it and is not below its restriction of level `m`
  let P : ℕ → Prop := fun m => ∃ a ∈ p.support, ∃ b ∈ p.support, m < a.chain.lvl ∧
    ¬ Chain.IsRes (a.chain.res (m + 1)) b.chain ∧ b ∉ below (a.chain.res m)
  have hP : ∀ a ∈ p.support, ∀ b ∈ p.support, ¬ Chain.Comparable a.chain b.chain →
      ∃ m, a.chain.res m = b.chain.res m ∧ P m := by
    intro a ha b hb hab
    obtain ⟨m, h1, h2, h3⟩ := Chain.exists_split hab
    refine ⟨m, h2, a, ha, b, hb, h1, h3, fun h4 => hab (.inr ?_)⟩
    exact Chain.IsRes.trans h4 (Chain.isRes_res _ _)
  have hex : ∃ m, P m := by
    by_contra h
    push Not at h
    obtain ⟨u, -, -, hu⟩ := hlargest Set.univ ⟨w, p.start_mem_support, trivial⟩ (by
      intro u hu v hv _ _
      by_contra h1
      obtain ⟨m, -, hm⟩ := hP u hu v hv h1
      exact h m hm)
    exact hbelow u.chain fun v hv => hu v hv trivial
  have hPM : ∀ m, P m → m ≤ M := by
    rintro m ⟨a, ha, -, -, h, -⟩
    exact h.le.trans (hM a ha)
  obtain ⟨m₀, hm₀⟩ := hex
  let m := Nat.findGreatest P M
  have hm : P m := Nat.findGreatest_spec (hPM _ hm₀) hm₀
  have hmax : ∀ n, P n → n ≤ m := fun n hn => Nat.le_findGreatest (hPM n hn) hn
  obtain ⟨a, ha, b, hb, h1, h2, h3⟩ := hm
  set A := a.chain.res (m + 1) with hA
  have hAl : A.lvl = m + 1 := by show min _ _ = _; omega
  let X : Set (UVertex k) := {v | Chain.IsRes A v.chain}
  have hXm : ∀ {v}, v ∈ X → m + 1 ≤ v.chain.lvl := fun {v} (hv : Chain.IsRes A v.chain) =>
    hAl ▸ hv.lvl_le
  have hE : a.chain.res m = A.res m := by rw [hA, Chain.res_res, min_eq_right (Nat.le_succ m)]
  have hEl : (A.res m).lvl = m := by show min _ _ = _; omega
  -- the chains in `X` are pairwise comparable
  obtain ⟨u, hu, huX, hXu⟩ := hlargest X ⟨a, ha, Chain.isRes_res _ _⟩ (by
    intro u hu v hv huX hvX
    by_contra h4
    obtain ⟨n, h5, h6⟩ := hP u hu v hv h4
    have h7 := hmax n h6
    obtain ⟨n', h8, h9, h10⟩ := Chain.exists_split h4
    have h11 : n' ≤ m := hmax n' ⟨u, hu, v, hv, h8, h10, fun h12 =>
      h4 (.inr (Chain.IsRes.trans h12 (Chain.isRes_res _ _)))⟩
    apply h10
    have h13 : u.chain.res (n' + 1) = v.chain.res (n' + 1) := by
      have e1 : u.chain.res (m + 1) = A := by rw [← hAl]; exact huX
      have e2 : v.chain.res (m + 1) = A := by rw [← hAl]; exact hvX
      have e3 := congrArg (fun C : Chain k => C.res (n' + 1)) (e1.trans e2.symm)
      simpa only [Chain.res_res, min_eq_right (Nat.succ_le_succ h11)] using e3
    rw [h13]; exact Chain.isRes_res _ _)
  -- the vertices next to `X`
  have hnext : ∀ x ∈ p.support, ∀ y ∈ p.support, x ∈ X → y ∉ X → (universalGraph k).Adj x y →
      y ∈ below (A.res m) := by
    intro x _ y _ hx hy hxy
    have h4 : Chain.IsRes y.chain x.chain := by
      rcases hxy with h | h
      · exact h.1
      · exact absurd (Chain.IsRes.trans hx h.1) hy
    have h5 : y.chain.lvl < A.lvl := by
      by_contra h5
      exact hy (Chain.IsRes.of_lvl_le hx h4 (not_lt.1 h5))
    have h6 : Chain.IsRes y.chain A := h4.of_lvl_le hx h5.le
    refine h6.of_lvl_le (Chain.isRes_res _ _) ?_
    rw [hEl]; omega
  rw [hE] at h3
  have hrot : ∀ x, x ∈ (p.rotate b hb).support ↔ x ∈ p.support := fun x =>
    Walk.mem_support_rotate_iff p b hb
  obtain ⟨y, z, q, hq, hy, hyX, hz, hzX, hyz, hql, hqs, hqX⟩ := exists_excursion (hp.rotate hb)
    (X := X) (Y := below (A.res m)) h2 h3 ((hrot a).2 ha) (Chain.isRes_res _ _)
    (fun x hx y hy => hnext x ((hrot x).1 hx) y ((hrot y).1 hy))
  -- project the excursion to the largest chain
  have hAu : Chain.IsRes (A.res m) u.chain := Chain.IsRes.trans (Chain.isRes_res _ _) huX
  have hmem : ∀ v, v ∈ below (A.res m) → v ∈ below u.chain ∧ u.chain.rank v.num ≤ m := by
    intro v hv
    have h4 : v ∈ below u.chain := Chain.IsRes.trans hv hAu
    refine ⟨h4, ?_⟩
    rw [below_rank h4, ← hEl]
    exact Chain.IsRes.lvl_le hv
  have hqu : ∀ x ∈ q.support, x ∈ below u.chain := by
    intro x hx
    by_cases h4 : x = y
    · rw [h4]; exact (hmem y hy).1
    by_cases h5 : x = z
    · rw [h5]; exact (hmem z hz).1
    exact hXu x ((hrot x).1 (hqs x hx)) (hqX x hx h4 h5)
  refine not_twoColoured_path (H := u.chain.graph) (d := u.chain.col) (φ := UVertex.num) (c := ucol)
    (s := below u.chain) (fun u hu v hv h => below_injective hu hv h)
    (fun u hu v hv h => (below_adj hu hv).1 h) (u.chain.closed m (hXm huX))
    (fun u hu v hv h => by rw [below_col hu, below_col hv]; exact h) hqu hq
    ⟨(below_isIn (hmem y hy).1).1, (hmem y hy).2⟩ ⟨(below_isIn (hmem z hz).1).1, (hmem z hz).2⟩
    hyz hql (fun x hx h4 h5 h6 => ?_) ?_
  · have h7 := hXm (hqX x hx h4 h5)
    have h8 := h6.2
    rw [below_rank (hqu x hx)] at h8
    omega
  · obtain ⟨c₁, c₂, h⟩ := htwo
    exact ⟨c₁, c₂, fun x hx => h x ((hrot x).1 (hqs x hx))⟩

theorem universalGraph_hasAcyclicColoring (k : ℕ) : HasAcyclicColoring (universalGraph k) k := by
  have h := universalGraph_colouring k
  let c : UVertex k → Fin k := fun v => ⟨ucol v, v.chain.col_lt _ v.mem⟩
  refine ⟨c, fun u v huv h' => h.1 u v huv (congrArg Fin.val h'), fun v p hp ⟨a, b, hab⟩ =>
    h.2 v p hp ⟨a, b, fun x hx => (hab x hx).imp (congrArg Fin.val) (congrArg Fin.val)⟩⟩

/-! ## Members of the class -/

section Member

variable {V : Type*} {G : SimpleGraph V} {c : V → Fin k} (hc : IsAcyclicColoring G c)
  {S : ℕ → Finset V} (hS : Monotone S) (hclosed : ∀ n, IsClosedIn G c (S n))
  (hcover : ∀ v, ∃ n, v ∈ S n) {e : V → ℕ} (he : Function.Injective e)

/-- The number of the first set that contains `v`, where the sets are numbered from one. -/
noncomputable def first (hcover : ∀ v, ∃ n, v ∈ S n) (v : V) : ℕ := Nat.find (hcover v) + 1

include hS in
lemma first_le_iff {v : V} {j : ℕ} : first hcover v ≤ j + 1 ↔ v ∈ S j := by
  unfold first
  constructor
  · intro h
    exact hS (by omega : Nat.find (hcover v) ≤ j) (Nat.find_spec (hcover v))
  · intro h
    have := Nat.find_min' (hcover v) h
    omega

/-- A left inverse of the numbering of the vertices. -/
noncomputable def extend (e : V → ℕ) (f : V → ℕ) (x : ℕ) : ℕ :=
  if h : ∃ v, e v = x then f h.choose else 0

include he in
lemma extend_apply (f : V → ℕ) (v : V) : extend e f (e v) = f v := by
  have h : ∃ u, e u = e v := ⟨v, rfl⟩
  unfold extend
  rw [dite_eq_left h, he h.choose_spec]

/-- The ranks in `memberChain`. -/
noncomputable def memRank (hcover : ∀ v, ∃ n, v ∈ S n) (e : V → ℕ) (j x : ℕ) : ℕ :=
  if x ∈ (S j).image e then extend e (first hcover) x else 0

/-- The colours in `memberChain`. -/
noncomputable def memCol (c : V → Fin k) (S : ℕ → Finset V) (e : V → ℕ) (j x : ℕ) : ℕ :=
  if x ∈ (S j).image e then extend e (fun v => (c v).val) x else 0

include he in
lemma memRank_apply {j : ℕ} {v : V} (hv : v ∈ S j) : memRank hcover e j (e v) = first hcover v := by
  unfold memRank
  rw [ite_eq_left (Finset.mem_image_of_mem e hv), extend_apply he]

include he in
lemma memCol_apply {j : ℕ} {v : V} (hv : v ∈ S j) : memCol c S e j (e v) = (c v).val := by
  unfold memCol
  rw [ite_eq_left (Finset.mem_image_of_mem e hv), extend_apply he]

/-- The graph of `memberChain`: the copy of the subgraph induced on `S j`. -/
def memGraph (G : SimpleGraph V) (S : ℕ → Finset V) (he : Function.Injective e) (j : ℕ) :
    SimpleGraph ℕ where
  Adj x y := ∃ u ∈ S j, ∃ v ∈ S j, e u = x ∧ e v = y ∧ G.Adj u v
  symm := ⟨fun _ _ ⟨u, hu, v, hv, h1, h2, h3⟩ => ⟨v, hv, u, hu, h2, h1, h3.symm⟩⟩
  loopless := ⟨fun _ ⟨_, _, _, _, h1, h2, h3⟩ => h3.ne (he (h1.trans h2.symm))⟩

lemma memGraph_adj {j : ℕ} {u v : V} (hu : u ∈ S j) (hv : v ∈ S j) :
    (memGraph G S he j).Adj (e u) (e v) ↔ G.Adj u v :=
  ⟨fun ⟨_, _, _, _, h1, h2, h3⟩ => he h1 ▸ he h2 ▸ h3, fun h => ⟨u, hu, v, hv, rfl, rfl, h⟩⟩

lemma memGraph_mem {j x y : ℕ} (h : (memGraph G S he j).Adj x y) : ∃ u ∈ S j, e u = x := by
  obtain ⟨u, hu, -, -, h1, -⟩ := h
  exact ⟨u, hu, h1⟩

/-- The inverse of the numbering on `S j`. -/
lemma exists_inverse (G : SimpleGraph V) (c : V → Fin k) {j : ℕ} (v₀ : V) :
    ∃ φ : ℕ → V, (∀ v, φ (e v) = v) ∧ Set.InjOn φ {x | ∃ u ∈ S j, e u = x} ∧
      (∀ x ∈ {x | ∃ u ∈ S j, e u = x}, ∀ y ∈ {x | ∃ u ∈ S j, e u = x},
        (memGraph G S he j).Adj x y → G.Adj (φ x) (φ y)) ∧
      ∀ x ∈ {x | ∃ u ∈ S j, e u = x}, ∀ y ∈ {x | ∃ u ∈ S j, e u = x},
        memCol c S e j x = memCol c S e j y → c (φ x) = c (φ y) := by
  have : Nonempty V := ⟨v₀⟩
  have hφ : ∀ v, Function.invFun e (e v) = v := Function.leftInverse_invFun he
  refine ⟨Function.invFun e, hφ, ?_, ?_, ?_⟩
  · rintro _ ⟨u, -, rfl⟩ _ ⟨v, -, rfl⟩ h
    rw [hφ, hφ] at h
    rw [h]
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ h
    rw [hφ, hφ]
    exact (memGraph_adj he hu hv).1 h
  · rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ h
    rw [hφ, hφ]
    rw [memCol_apply he hu, memCol_apply he hv] at h
    exact Fin.ext h

/-- The chain of level `j + 1` that consists of the first sets of a closed filtration. -/
noncomputable def memberChain (j : ℕ) : Chain k where
  lvl := j + 1
  dom := (S j).image e
  rank := memRank hcover e j
  col := memCol c S e j
  graph := memGraph G S he j
  rank_pos x hx := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
    rw [memRank_apply hcover he hv]; exact Nat.succ_pos _
  rank_le x hx := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
    rw [memRank_apply hcover he hv]; exact (first_le_iff hS hcover).2 hv
  rank_out x hx := ite_eq_right hx
  col_lt x hx := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hx
    rw [memCol_apply he hv]; exact (c v).2
  col_out x hx := ite_eq_right hx
  adj_dom x y h := by
    obtain ⟨u, hu, rfl⟩ := memGraph_mem he h
    exact Finset.mem_image_of_mem e hu
  acyclic := by
    refine ⟨?_, fun x p hp => ?_⟩
    · rintro _ _ ⟨u, hu, v, hv, rfl, rfl, h⟩
      rw [memCol_apply he hu, memCol_apply he hv]
      exact fun h' => hc.1 u v h (Fin.ext h')
    · have hs : ∀ y ∈ p.support, ∃ u ∈ S j, e u = y := fun y hy => by
        obtain ⟨z, hz⟩ := exists_adj_of_mem (by have := hp.three_le_length; omega) hy
        exact memGraph_mem he hz
      obtain ⟨v₀, -, -⟩ := hs x p.start_mem_support
      obtain ⟨φ, -, h1, h2, h3⟩ := exists_inverse (S := S) he G c (j := j) v₀
      exact not_twoColoured_cycle h1 h2 hc h3 hs hp
  closed i hi := by
    intro x y p hp hx hy hxy hl hin
    have hs : ∀ y ∈ p.support, ∃ u ∈ S j, e u = y := fun y hy => by
      obtain ⟨z, hz⟩ := exists_adj_of_mem (by omega) hy
      exact memGraph_mem he hz
    obtain ⟨v₀, -, -⟩ := hs x p.start_mem_support
    obtain ⟨φ, h0, h1, h2, h3⟩ := exists_inverse (S := S) he G c (j := j) v₀
    obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero ?_
      rintro rfl
      obtain ⟨u, hu, rfl⟩ := hs x p.start_mem_support
      have h4 := hx.2
      rw [memRank_apply hcover he hu] at h4
      exact absurd h4 (Nat.not_succ_le_zero _)
    have hmem : ∀ x, (∃ u ∈ S j, e u = x) →
        ((x ∈ (S j).image e ∧ memRank hcover e j x ≤ i + 1) ↔ φ x ∈ S i) := by
      rintro _ ⟨u, hu, rfl⟩
      rw [memRank_apply hcover he hu, h0, first_le_iff hS hcover]
      exact ⟨fun h => h.2, fun h => ⟨Finset.mem_image_of_mem e hu, h⟩⟩
    exact not_twoColoured_path h1 h2 (hclosed i) h3 hs hp
      ((hmem x (hs x p.start_mem_support)).1 hx) ((hmem y (hs y p.end_mem_support)).1 hy) hxy hl
      fun z hz h4 h5 h6 => hin z hz h4 h5 ((hmem z (hs z hz)).2 h6)

/-- The restrictions of the chains of a closed filtration. -/
lemma memberChain_isRes {i j : ℕ} (hij : i ≤ j) :
    Chain.IsRes (memberChain hc hS hclosed hcover he i) (memberChain hc hS hclosed hcover he j) := by
  set C := memberChain hc hS hclosed hcover he j with hC
  set D := memberChain hc hS hclosed hcover he i with hD
  have hin : ∀ x, C.IsIn (i + 1) x ↔ x ∈ (S i).image e := by
    intro x
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 h1
      refine Finset.mem_image_of_mem e ((first_le_iff hS hcover).1 ?_)
      rwa [← memRank_apply hcover he hv]
    · intro h
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 h
      refine ⟨Finset.mem_image_of_mem e (hS hij hv), ?_⟩
      show memRank hcover e j (e v) ≤ _
      rw [memRank_apply hcover he (hS hij hv)]
      exact (first_le_iff hS hcover).2 hv
  refine Chain.ext ?_ (Finset.ext fun x => ?_) (funext fun x => ?_) (funext fun x => ?_) ?_
  · show min (i + 1) (j + 1) = i + 1
    omega
  · exact (Chain.mem_res C).trans (hin x)
  · by_cases h : x ∈ (S i).image e
    · refine (C.res_rank ((hin x).2 h)).trans ?_
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 h
      exact (memRank_apply hcover he (hS hij hv)).trans (memRank_apply hcover he hv).symm
    · exact (Chain.rank_out _ x fun h' => h ((hin x).1 ((Chain.mem_res C).1 h'))).trans
        (D.rank_out x h).symm
  · by_cases h : x ∈ (S i).image e
    · refine (C.res_col ((hin x).2 h)).trans ?_
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 h
      exact (memCol_apply he (hS hij hv)).trans (memCol_apply he hv).symm
    · exact (Chain.col_out _ x fun h' => h ((hin x).1 ((Chain.mem_res C).1 h'))).trans
        (D.col_out x h).symm
  · ext x y
    constructor
    · intro h
      have h1 := (hin x).1 (Chain.resGraph_isIn h)
      have h2 := (hin y).1 (Chain.resGraph_isIn h.symm)
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 h1
      obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 h2
      exact (memGraph_adj he hu hv).2 ((memGraph_adj he (hS hij hu) (hS hij hv)).1 h.1)
    · rintro ⟨u, hu, v, hv, rfl, rfl, h⟩
      exact ⟨(memGraph_adj he (hS hij hu) (hS hij hv)).2 h,
        ((hin _).2 (Finset.mem_image_of_mem e hu)).2, ((hin _).2 (Finset.mem_image_of_mem e hv)).2⟩

end Member

/-- Every countable graph with an acyclic colouring with `k` colours that has a closed filtration is
isomorphic to an induced subgraph of the universal graph. -/
theorem exists_embedding {V : Type*} [Countable V] {G : SimpleGraph V} {c : V → Fin k}
    (hc : IsAcyclicColoring G c) (h : HasClosedFiltration G c) :
    Nonempty (G ↪g universalGraph k) := by
  obtain ⟨S, hS, hclosed, hcover⟩ := h
  obtain ⟨e, he⟩ := exists_injective_nat V
  let j : V → ℕ := fun v => Nat.find (hcover v)
  have hj : ∀ v, v ∈ S (j v) := fun v => Nat.find_spec (hcover v)
  let C : ℕ → Chain k := memberChain hc hS hclosed hcover he
  let f : V → UVertex k := fun v => ⟨(e v, C (j v)), Finset.mem_image_of_mem e (hj v),
    memRank_apply hcover he (hj v)⟩
  have hf : ∀ n v, v ∈ S n → f v ∈ below (C n) := fun n v hv =>
    memberChain_isRes hc hS hclosed hcover he (Nat.find_min' (hcover v) hv)
  refine ⟨⟨⟨f, fun u v h => he (congrArg UVertex.num h)⟩, fun {u v} => ?_⟩⟩
  obtain ⟨n, hu, hv⟩ : ∃ n, u ∈ S n ∧ v ∈ S n :=
    ⟨max (j u) (j v), hS (le_max_left _ _) (hj u), hS (le_max_right _ _) (hj v)⟩
  exact (below_adj (hf n u hu) (hf n v hv)).trans (memGraph_adj he hu hv)

universe u in
/-- **Lemma 1 (gluing).** Let `𝒢` be a class of countable graphs such that every member has an acyclic
colouring with `k` colours that has a closed filtration. Then there is a countable graph with acyclic
chromatic number at most `k` that contains every member of the class as an induced subgraph. -/
theorem lemma_one (k : ℕ) (𝒢 : ∀ V : Type u, SimpleGraph V → Prop)
    (h : ∀ (V : Type u) [Countable V] (G : SimpleGraph V), 𝒢 V G →
      ∃ c : V → Fin k, IsAcyclicColoring G c ∧ HasClosedFiltration G c) :
    ∃ (U : Type) (_ : Countable U) (Γ : SimpleGraph U), acyclicChromaticNumber Γ ≤ k ∧
      ∀ (V : Type u) [Countable V] (G : SimpleGraph V), 𝒢 V G → Nonempty (G ↪g Γ) := by
  refine ⟨UVertex k, inferInstance, universalGraph k,
    acyclicChromaticNumber_le_iff.2 (universalGraph_hasAcyclicColoring k), fun V _ G hG => ?_⟩
  obtain ⟨c, h1, h2⟩ := h V G hG
  exact exists_embedding h1 h2

end AcyclicGenusUniversal
