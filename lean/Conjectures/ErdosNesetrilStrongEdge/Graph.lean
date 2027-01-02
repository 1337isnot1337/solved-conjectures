import Conjectures.ErdosNesetrilStrongEdge.Peeling
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Strong edge colourings and the conflict graph `L(G)²`

For a finite simple graph `G`, two distinct edges *conflict* if they share a vertex or an edge of
`G` joins an endpoint of one to an endpoint of the other. A *strong edge colouring* gives
conflicting edges different colours, so each colour class is an induced matching. The conflict
graph `conflictGraph G` (the square of the line graph) lives on `Sym2 V`, with adjacency only
between edges of `G`.

Only the edges of `G` receive colours: `HasStrongEdgeColoring G k` asks for a map
`Sym2 V → ℕ` whose values on edges are `< k`; values off the edge set are irrelevant.

`B d = d² + ⌊d/2⌋²` is the parity-refined Erdős–Nešetřil bound.
-/

open Finset

namespace ErdosNesetrilStrongEdge

open SimpleGraph GeneralPositionNordhausGaddum

noncomputable section

open Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [DecidableEq V]

/-- The parity-refined Erdős–Nešetřil bound `B(d) = d² + ⌊d/2⌋²`. -/
def B (d : ℕ) : ℕ := d ^ 2 + (d / 2) ^ 2

lemma B_mono {a b : ℕ} (h : a ≤ b) : B a ≤ B b := by
  unfold B
  have := Nat.div_le_div_right (c := 2) h
  exact Nat.add_le_add (Nat.pow_le_pow_left h 2) (Nat.pow_le_pow_left this 2)

/-- Two edges `e, f` conflict (or coincide): they share a vertex or an edge of `G` joins an
endpoint of `e` to an endpoint of `f`. -/
def Conflict (G : SimpleGraph V) (e f : Sym2 V) : Prop := ∃ x ∈ e, ∃ y ∈ f, x = y ∨ G.Adj x y

lemma Conflict.symm {G : SimpleGraph V} {e f : Sym2 V} (h : Conflict G e f) : Conflict G f e := by
  obtain ⟨x, hx, y, hy, h⟩ := h
  exact ⟨y, hy, x, hx, h.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩

/-- The conflict graph `H = L(G)²` on `Sym2 V`: distinct edges of `G` that conflict. -/
def conflictGraph (G : SimpleGraph V) : SimpleGraph (Sym2 V) where
  Adj e f := e ≠ f ∧ e ∈ G.edgeSet ∧ f ∈ G.edgeSet ∧ Conflict G e f
  symm := ⟨fun _ _ ⟨h1, h2, h3, h4⟩ => ⟨fun h => h1 h.symm, h3, h2, h4.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- A colouring of the edges is strong if conflicting edges get different colours. -/
def IsStrongEdgeColoring (G : SimpleGraph V) {κ : Type*} (c : Sym2 V → κ) : Prop :=
  ∀ e ∈ G.edgeSet, ∀ f ∈ G.edgeSet, e ≠ f → Conflict G e f → c e ≠ c f

/-- A set of edges is an induced matching: no two of its edges conflict. -/
def IsInducedMatching (G : SimpleGraph V) (M : Set (Sym2 V)) : Prop :=
  M ⊆ G.edgeSet ∧ ∀ e ∈ M, ∀ f ∈ M, e ≠ f → ¬ Conflict G e f

/-- A colouring is strong iff every colour class is an induced matching. -/
lemma isStrongEdgeColoring_iff {G : SimpleGraph V} {κ : Type*} (c : Sym2 V → κ) :
    IsStrongEdgeColoring G c ↔ ∀ i, IsInducedMatching G {e | e ∈ G.edgeSet ∧ c e = i} := by
  constructor
  · intro h i
    refine ⟨fun e he => he.1, fun e he f hf hef hc => h e he.1 f hf.1 hef hc (he.2.trans hf.2.symm)⟩
  · intro h e he f hf hef hc hce
    exact (h (c e)).2 e ⟨he, rfl⟩ f ⟨hf, hce.symm⟩ hef hc

/-- `G` has a strong edge colouring with at most `k` colours. -/
def HasStrongEdgeColoring (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : Sym2 V → ℕ, (∀ e ∈ G.edgeSet, c e < k) ∧ IsStrongEdgeColoring G c

variable [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Strong `k`-colourability is `χ(L(G)²) ≤ k`. -/
lemma hasStrongEdgeColoring_iff (k : ℕ) :
    HasStrongEdgeColoring G k ↔ chiOn (conflictGraph G) G.edgeFinset ≤ k := by
  rw [chiOn_le_iff]
  constructor
  · rintro ⟨c, hk, hc⟩
    refine ⟨c, fun e he f hf hadj => ?_, fun e he => hk e (mem_edgeFinset.mp he)⟩
    exact hc e (mem_edgeFinset.mp he) f (mem_edgeFinset.mp hf) hadj.1 hadj.2.2.2
  · rintro ⟨c, hc, hk⟩
    refine ⟨c, fun e he => hk e (mem_edgeFinset.mpr he), fun e he f hf hef hcf => ?_⟩
    exact hc e (mem_edgeFinset.mpr he) f (mem_edgeFinset.mpr hf) ⟨hef, he, hf, hcf⟩

/-- The (open) degree of an edge in the conflict graph. -/
def confDeg (G : SimpleGraph V) [DecidableRel G.Adj] (e : Sym2 V) : ℕ :=
  degIn (conflictGraph G) G.edgeFinset e

/-- Two distinct endpoints of an edge are adjacent. -/
lemma adj_of_mem_edge {f : Sym2 V} (hf : f ∈ G.edgeSet) {y w : V} (hy : y ∈ f) (hw : w ∈ f)
    (hne : y ≠ w) : G.Adj y w := by
  have := (Sym2.mem_and_mem_iff hne).mp ⟨hy, hw⟩
  rw [this] at hf; exact hf

/-- The closed conflict neighbourhood of `s(a, b)`: the edges meeting `N(a) ∪ N(b)`. -/
lemma closed_conflict_iff {a b : V} (hab : G.Adj a b) {f : Sym2 V} (hf : f ∈ G.edgeSet) :
    (f = s(a, b) ∨ (conflictGraph G).Adj s(a, b) f) ↔ ∃ y ∈ f, G.Adj a y ∨ G.Adj b y := by
  constructor
  · rintro (rfl | ⟨_, _, _, x, hx, y, hy, hxy⟩)
    · exact ⟨b, Sym2.mem_mk_right a b, Or.inl hab⟩
    · rcases Sym2.mem_iff.mp hx with rfl | rfl
      · rcases hxy with rfl | h
        · exact ⟨x, hy, Or.inr hab.symm⟩
        · exact ⟨y, hy, Or.inl h⟩
      · rcases hxy with rfl | h
        · exact ⟨x, hy, Or.inl hab⟩
        · exact ⟨y, hy, Or.inr h⟩
  · rintro ⟨y, hy, h⟩
    by_cases hfe : f = s(a, b)
    · exact Or.inl hfe
    · refine Or.inr ⟨fun h => hfe h.symm, hab, hf, ?_⟩
      rcases h with h | h
      · exact ⟨a, Sym2.mem_mk_left a b, y, hy, Or.inr h⟩
      · exact ⟨b, Sym2.mem_mk_right a b, y, hy, Or.inr h⟩

/-! ## Stars -/

/-- The edges at `v`. -/
def star (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset (Sym2 V) :=
  (G.neighborFinset v).image (fun w => s(v, w))

lemma mem_star {v : V} {f : Sym2 V} : f ∈ star G v ↔ f ∈ G.edgeSet ∧ v ∈ f := by
  unfold star
  rw [mem_image]
  constructor
  · rintro ⟨w, hw, rfl⟩
    exact ⟨(mem_neighborFinset G v w).mp hw, Sym2.mem_mk_left v w⟩
  · rintro ⟨hf, hv⟩
    refine ⟨Sym2.Mem.other hv, ?_, Sym2.other_spec hv⟩
    rw [mem_neighborFinset]
    have := Sym2.other_spec hv
    rw [← this] at hf
    exact hf

lemma card_star (v : V) : (star G v).card = G.degree v := by
  unfold star
  rw [card_image_of_injective _ (fun w w' h => Sym2.congr_right.mp h)]
  rfl

lemma star_subset (v : V) : star G v ⊆ G.edgeFinset := fun _ hf =>
  mem_edgeFinset.mpr (mem_star.mp hf).1

/-! ## Restriction to a vertex set -/

/-- `G[S]`, as a graph on the same vertex type: the edges of `G` with both ends in `S`. -/
def restrict (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj x y := G.Adj x y ∧ x ∈ S ∧ y ∈ S
  symm := ⟨fun _ _ ⟨h, hx, hy⟩ => ⟨h.symm, hy, hx⟩⟩
  loopless := ⟨fun _ h => G.irrefl h.1⟩

instance (S : Finset V) : DecidableRel (restrict G S).Adj := fun x y =>
  inferInstanceAs (Decidable (G.Adj x y ∧ x ∈ S ∧ y ∈ S))

/-- The edges of `G` with both ends in `S`. -/
def edgesIn (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => ∀ x ∈ e, x ∈ S)

lemma mem_edgeSet_restrict {S : Finset V} {e : Sym2 V} :
    e ∈ (restrict G S).edgeSet ↔ e ∈ G.edgeSet ∧ ∀ x ∈ e, x ∈ S := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [mem_edgeSet, restrict, Sym2.mem_iff]
    constructor
    · rintro ⟨h, ha, hb⟩; exact ⟨h, fun x hx => hx.elim (· ▸ ha) (· ▸ hb)⟩
    · rintro ⟨h, hx⟩; exact ⟨h, hx a (Or.inl rfl), hx b (Or.inr rfl)⟩

lemma edgeFinset_restrict (S : Finset V) : (restrict G S).edgeFinset = edgesIn G S := by
  ext e; rw [mem_edgeFinset, mem_edgeSet_restrict, edgesIn, mem_filter, mem_edgeFinset]

/-- Conflicts between edges inside `S` are the same in `G` and `G[S]`. -/
lemma conflict_restrict_iff {S : Finset V} {e f : Sym2 V} (he : ∀ x ∈ e, x ∈ S)
    (hf : ∀ x ∈ f, x ∈ S) : Conflict (restrict G S) e f ↔ Conflict G e f := by
  constructor
  · rintro ⟨x, hx, y, hy, h⟩; exact ⟨x, hx, y, hy, h.imp id (fun h => h.1)⟩
  · rintro ⟨x, hx, y, hy, h⟩; exact ⟨x, hx, y, hy, h.imp id (fun h => ⟨h, he x hx, hf y hy⟩)⟩

lemma conflictGraph_restrict_adj {S : Finset V} {e f : Sym2 V} (he : e ∈ edgesIn G S)
    (hf : f ∈ edgesIn G S) :
    (conflictGraph (restrict G S)).Adj e f ↔ (conflictGraph G).Adj e f := by
  have he' := (mem_filter.mp he)
  have hf' := (mem_filter.mp hf)
  have e1 : e ∈ (restrict G S).edgeSet := mem_edgeSet_restrict.mpr ⟨mem_edgeFinset.mp he'.1, he'.2⟩
  have f1 : f ∈ (restrict G S).edgeSet := mem_edgeSet_restrict.mpr ⟨mem_edgeFinset.mp hf'.1, hf'.2⟩
  have e2 := mem_edgeFinset.mp he'.1
  have f2 := mem_edgeFinset.mp hf'.1
  simp only [conflictGraph, conflict_restrict_iff he'.2 hf'.2]
  tauto

/-- The conflict graph of `G[S]` has the same chromatic number as `L(G)²` restricted to the
edges inside `S`. -/
lemma chiOn_restrict (S : Finset V) :
    chiOn (conflictGraph (restrict G S)) (restrict G S).edgeFinset =
      chiOn (conflictGraph G) (edgesIn G S) := by
  rw [edgeFinset_restrict]
  exact chiOn_congr fun x hx y hy => conflictGraph_restrict_adj hx hy

/-- A vertex set closed under adjacency. -/
def Closed (G : SimpleGraph V) (S : Finset V) : Prop := ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S

lemma degree_eq_card_filter (H : SimpleGraph V) [DecidableRel H.Adj] (x : V) :
    H.degree x = (univ.filter (H.Adj x)).card := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter]

lemma degree_restrict_of_closed {S : Finset V} (hS : Closed G S) {x : V} (hx : x ∈ S) :
    (restrict G S).degree x = G.degree x := by
  rw [degree_eq_card_filter, degree_eq_card_filter]
  congr 1
  ext y
  rw [mem_filter, mem_filter]
  change (y ∈ univ ∧ G.Adj x y ∧ x ∈ S ∧ y ∈ S) ↔ y ∈ univ ∧ G.Adj x y
  exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, hx, hS x hx y h.2⟩⟩

lemma degree_restrict_le (S : Finset V) (x : V) : (restrict G S).degree x ≤ G.degree x := by
  rw [degree_eq_card_filter, degree_eq_card_filter]
  apply card_le_card
  intro y
  rw [mem_filter, mem_filter]
  exact fun h => ⟨h.1, h.2.1⟩

lemma degree_restrict_of_not_mem {S : Finset V} {x : V} (hx : x ∉ S) :
    (restrict G S).degree x = 0 := by
  rw [degree_eq_card_filter, card_eq_zero]
  ext y
  rw [mem_filter]
  simp only [notMem_empty, iff_false]
  exact fun h => hx h.2.2.1

/-- Handshake inside a closed set: `2 |E(S)| = ∑_{x ∈ S} deg x`. -/
lemma two_mul_card_edgesIn {S : Finset V} (hS : Closed G S) :
    2 * (edgesIn G S).card = ∑ x ∈ S, G.degree x := by
  rw [← edgeFinset_restrict, ← sum_degrees_eq_twice_card_edges]
  rw [← sum_subset (subset_univ S)]
  · exact sum_congr rfl fun x hx => degree_restrict_of_closed hS hx
  · intro x _ hx; exact degree_restrict_of_not_mem hx

/-- A strong colouring of `G[S]` gives a proper colouring of `L(G)²` on the edges inside `S`. -/
lemma chiOn_edgesIn_le {S : Finset V} {k : ℕ} (h : HasStrongEdgeColoring (restrict G S) k) :
    chiOn (conflictGraph G) (edgesIn G S) ≤ k := by
  rw [← chiOn_restrict]; exact (hasStrongEdgeColoring_iff k).mp h

/-! ## Components -/

/-- The vertex set of a connected component. -/
def compSet (G : SimpleGraph V) (c : G.ConnectedComponent) : Finset V :=
  univ.filter (fun v => G.connectedComponentMk v = c)

lemma compSet_closed (c : G.ConnectedComponent) : Closed G (compSet G c) := by
  intro x hx y hxy
  simp only [compSet, mem_filter, mem_univ, true_and] at hx ⊢
  rw [← hx]; exact (ConnectedComponent.eq.mpr hxy.reachable).symm

/-- Conflicting edges lie in the same component. -/
lemma same_comp_of_conflict {e f : Sym2 V} (he : e ∈ G.edgeSet) (hf : f ∈ G.edgeSet)
    (h : Conflict G e f) {x y : V} (hx : x ∈ e) (hy : y ∈ f) :
    G.connectedComponentMk x = G.connectedComponentMk y := by
  have key : ∀ {g : Sym2 V}, g ∈ G.edgeSet → ∀ {a b : V}, a ∈ g → b ∈ g →
      G.connectedComponentMk a = G.connectedComponentMk b := by
    intro g hg a b ha hb
    by_cases hab : a = b
    · rw [hab]
    · exact ConnectedComponent.eq.mpr (adj_of_mem_edge hg ha hb hab).reachable
  obtain ⟨x', hx', y', hy', h⟩ := h
  rw [key he hx hx', key hf hy hy']
  rcases h with rfl | h
  · rfl
  · exact ConnectedComponent.eq.mpr h.reachable

/-- Strong colourings of the components combine to a strong colouring of `G`. -/
theorem hasStrongEdgeColoring_of_components {k : ℕ}
    (h : ∀ c : G.ConnectedComponent, HasStrongEdgeColoring (restrict G (compSet G c)) k) :
    HasStrongEdgeColoring G k := by
  choose col hcol hstrong using h
  let cmp : Sym2 V → G.ConnectedComponent := fun e => G.connectedComponentMk (Quot.out e).1
  have hout : ∀ e : Sym2 V, (Quot.out e).1 ∈ e := fun e => Sym2.out_fst_mem e
  have hin : ∀ e ∈ G.edgeSet, ∀ x ∈ e, x ∈ compSet G (cmp e) := by
    intro e he x hx
    simp only [compSet, mem_filter, mem_univ, true_and, cmp]
    exact same_comp_of_conflict he he ⟨x, hx, x, hx, Or.inl rfl⟩ hx (hout e)
  refine ⟨fun e => col (cmp e) e, fun e he => hcol _ e (mem_edgeSet_restrict.mpr ⟨he, hin e he⟩),
    fun e he f hf hef hc => ?_⟩
  have hcmp : cmp f = cmp e := by
    simp only [cmp]
    exact (same_comp_of_conflict he hf hc (hout e) (hout f)).symm
  simp only
  rw [hcmp]
  have hf' : ∀ x ∈ f, x ∈ compSet G (cmp e) := hcmp ▸ hin f hf
  exact hstrong (cmp e) e (mem_edgeSet_restrict.mpr ⟨he, hin e he⟩) f
    (mem_edgeSet_restrict.mpr ⟨hf, hf'⟩) hef ((conflict_restrict_iff (hin e he) hf').mpr hc)

end

end ErdosNesetrilStrongEdge
