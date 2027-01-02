import Conjectures.ErdosNesetrilStrongEdge.Graph

/-!
# Counting closed conflict neighbourhoods of edges at centres

`PROOF.md`, section "Removing centers while preserving the exact parity budget". Fix a set `U`
of centres, put `W = V \ U`, and let `X` (`crossEdges G U`) be the edges meeting `U`. For an
edge `s(u, v)` the closed conflict neighbourhood inside `X` is `closedIn G X u v`, the edges of
`X` meeting `N(u) ∪ N(v)`.

For `u ∈ U` and `v ∈ W` this set is covered by

* `P1`: the edges at the centres adjacent to `v` (step 1 of the source),
* `P2`: at each neighbour `y ≠ v` of `u` in `W`, the edges to centres other than `u` (step 2),
* `P3`: at each neighbour `y` of `v` in `W`, the edges to centres (step 3),
* `P4`: the edges at centres adjacent to `u` (empty when `U` is independent).
-/

open Finset

namespace ErdosNesetrilStrongEdge

open SimpleGraph GeneralPositionNordhausGaddum

noncomputable section

open Classical

set_option linter.unusedSectionVars false

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The edges meeting `U`. -/
def crossEdges (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) : Finset (Sym2 V) :=
  G.edgeFinset.filter (fun e => ∃ x ∈ e, x ∈ U)

/-- The closed conflict neighbourhood of `s(a, b)` inside `X`: the members of `X` meeting
`N(a) ∪ N(b)`. -/
def closedIn (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset (Sym2 V)) (a b : V) :
    Finset (Sym2 V) :=
  X.filter (fun f => ∃ y ∈ f, G.Adj a y ∨ G.Adj b y)

lemma crossEdges_subset (U : Finset V) : crossEdges G U ⊆ G.edgeFinset := filter_subset _ _

/-- The open conflict degree inside `X` is one less than the closed neighbourhood. -/
lemma degIn_add_one_le_closedIn {X : Finset (Sym2 V)} (hX : X ⊆ G.edgeFinset) {a b : V}
    (hab : G.Adj a b) (he : s(a, b) ∈ X) :
    degIn (conflictGraph G) X s(a, b) + 1 ≤ (closedIn G X a b).card := by
  unfold degIn
  have hsub : insert s(a, b) (X.filter ((conflictGraph G).Adj s(a, b))) ⊆ closedIn G X a b := by
    intro f hf
    rcases mem_insert.mp hf with rfl | hf
    · exact mem_filter.mpr ⟨he, b, Sym2.mem_mk_right a b, Or.inl hab⟩
    · obtain ⟨hfX, hadj⟩ := mem_filter.mp hf
      exact mem_filter.mpr ⟨hfX, (closed_conflict_iff hab (mem_edgeFinset.mp (hX hfX))).mp
        (Or.inr hadj)⟩
  have hnot : s(a, b) ∉ X.filter ((conflictGraph G).Adj s(a, b)) := fun h =>
    (conflictGraph G).irrefl (mem_filter.mp h).2
  have := card_le_card hsub
  rw [card_insert_of_notMem hnot] at this
  exact this

/-- A clique of `L(G)²` inside `X` containing `s(a, b)` lies in its closed neighbourhood. -/
lemma clique_subset_closedIn {X Q : Finset (Sym2 V)} (hX : X ⊆ G.edgeFinset) (hQX : Q ⊆ X)
    (hcl : (conflictGraph G).IsClique (Q : Set (Sym2 V))) {a b : V} (hab : G.Adj a b)
    (he : s(a, b) ∈ Q) : Q ⊆ closedIn G X a b := by
  intro f hf
  refine mem_filter.mpr ⟨hQX hf, (closed_conflict_iff hab (mem_edgeFinset.mp (hX (hQX hf)))).mp ?_⟩
  by_cases h : f = s(a, b)
  · exact Or.inl h
  · exact Or.inr (hcl he hf (Ne.symm h))

lemma mem_nbr {x y : V} : y ∈ G.neighborFinset x ↔ G.Adj x y := mem_neighborFinset G x y

/-- Step 1: edges at the centres adjacent to `v`. -/
def P1 (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (v : V) : Finset (Sym2 V) :=
  (G.neighborFinset v ∩ U).biUnion (star G)

/-- Step 2: at neighbours `y ≠ v` of `u` outside `U`, edges to centres other than `u`. -/
def P2 (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (u v : V) : Finset (Sym2 V) :=
  ((G.neighborFinset u \ U).erase v).biUnion
    (fun y => ((G.neighborFinset y ∩ U).erase u).image (fun z => s(y, z)))

/-- Step 3: at neighbours `y` of `v` outside `U`, edges to centres. -/
def P3 (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (v : V) : Finset (Sym2 V) :=
  (G.neighborFinset v \ U).biUnion (fun y => (G.neighborFinset y ∩ U).image (fun z => s(y, z)))

/-- Edges at centres adjacent to `u`. -/
def P4 (G : SimpleGraph V) [DecidableRel G.Adj] (U : Finset V) (u : V) : Finset (Sym2 V) :=
  (G.neighborFinset u ∩ U).biUnion (star G)

/-- An edge with an endpoint `z` in `U` and an endpoint `y` outside is `s(y, z)`. -/
lemma eq_of_mem_out_in {f : Sym2 V} (hf : f ∈ G.edgeSet) {U : Finset V} {y z : V} (hy : y ∈ f)
    (hyU : y ∉ U) (hz : z ∈ f) (hzU : z ∈ U) : f = s(y, z) ∧ G.Adj y z := by
  have hne : y ≠ z := fun h => hyU (h ▸ hzU)
  exact ⟨(Sym2.mem_and_mem_iff hne).mp ⟨hy, hz⟩, adj_of_mem_edge hf hy hz hne⟩

/-- **Covering the closed neighbourhood** of `s(u, v)`, `u ∈ U`, `v ∉ U`, inside `X`. -/
lemma closedIn_subset_cover {U : Finset V} {u v : V} (hu : u ∈ U) (hv : v ∉ U)
    (huv : G.Adj u v) :
    closedIn G (crossEdges G U) u v ⊆ P1 G U v ∪ P2 G U u v ∪ P3 G U v ∪ P4 G U u := by
  intro f hf
  obtain ⟨hfX, y, hy, hyadj⟩ := mem_filter.mp hf
  obtain ⟨hfE, z, hz, hzU⟩ := mem_filter.mp hfX
  have hfE' := mem_edgeFinset.mp hfE
  simp only [mem_union]
  by_cases hyU : y ∈ U
  · rcases hyadj with h | h
    · right
      exact mem_biUnion.mpr ⟨y, mem_inter.mpr ⟨mem_nbr.mpr h, hyU⟩, mem_star.mpr ⟨hfE', hy⟩⟩
    · left; left; left
      exact mem_biUnion.mpr ⟨y, mem_inter.mpr ⟨mem_nbr.mpr h, hyU⟩, mem_star.mpr ⟨hfE', hy⟩⟩
  · obtain ⟨rfl, hyz⟩ := eq_of_mem_out_in hfE' hy hyU hz hzU
    rcases hyadj with h | h
    · by_cases hyv : y = v
      · subst hyv
        left; left; left
        exact mem_biUnion.mpr ⟨z, mem_inter.mpr ⟨mem_nbr.mpr hyz, hzU⟩,
          mem_star.mpr ⟨hfE', Sym2.mem_mk_right _ _⟩⟩
      by_cases hzu : z = u
      · subst hzu
        left; left; left
        exact mem_biUnion.mpr ⟨z, mem_inter.mpr ⟨mem_nbr.mpr huv.symm, hu⟩,
          mem_star.mpr ⟨hfE', Sym2.mem_mk_right _ _⟩⟩
      · left; left; right
        refine mem_biUnion.mpr ⟨y, mem_erase.mpr ⟨hyv, mem_sdiff.mpr ⟨mem_nbr.mpr h, hyU⟩⟩, ?_⟩
        exact mem_image.mpr ⟨z, mem_erase.mpr ⟨hzu, mem_inter.mpr ⟨mem_nbr.mpr hyz, hzU⟩⟩, rfl⟩
    · left; right
      refine mem_biUnion.mpr ⟨y, mem_sdiff.mpr ⟨mem_nbr.mpr h, hyU⟩, ?_⟩
      exact mem_image.mpr ⟨z, mem_inter.mpr ⟨mem_nbr.mpr hyz, hzU⟩, rfl⟩

variable {d : ℕ} (hdeg : ∀ v, G.degree v ≤ d)
include hdeg

lemma card_nbr_le (x : V) : (G.neighborFinset x).card ≤ d := by
  rw [card_neighborFinset_eq_degree]; exact hdeg x

lemma card_P1 (U : Finset V) (v : V) : (P1 G U v).card ≤ (G.neighborFinset v ∩ U).card * d :=
  card_biUnion_le_card_mul _ _ _ fun z _ => by rw [card_star]; exact hdeg z

lemma card_P4 (U : Finset V) (u : V) : (P4 G U u).card ≤ (G.neighborFinset u ∩ U).card * d :=
  card_biUnion_le_card_mul _ _ _ fun z _ => by rw [card_star]; exact hdeg z

lemma card_P2 {U : Finset V} {a : ℕ} (ha : ∀ y ∉ U, (G.neighborFinset y ∩ U).card ≤ a)
    {u v : V} (hu : u ∈ U) (hv : v ∉ U) (huv : G.Adj u v) :
    (P2 G U u v).card ≤ (d - 1) * (a - 1) := by
  refine (card_biUnion_le_card_mul _ _ (a - 1) ?_).trans (Nat.mul_le_mul_right _ ?_)
  · intro y hy
    obtain ⟨_, hy⟩ := mem_erase.mp hy
    obtain ⟨hy1, hy2⟩ := mem_sdiff.mp hy
    have huy : u ∈ G.neighborFinset y ∩ U := mem_inter.mpr ⟨mem_nbr.mpr (mem_nbr.mp hy1).symm, hu⟩
    refine card_image_le.trans ?_
    rw [card_erase_of_mem huy]
    have := ha y hy2
    omega
  · have hvm : v ∈ G.neighborFinset u \ U := mem_sdiff.mpr ⟨mem_nbr.mpr huv, hv⟩
    rw [card_erase_of_mem hvm]
    have := card_le_card (sdiff_subset : G.neighborFinset u \ U ⊆ _)
    have := card_nbr_le hdeg u
    omega

lemma card_P3 {U : Finset V} {a : ℕ} (ha : ∀ y ∉ U, (G.neighborFinset y ∩ U).card ≤ a) (v : V) :
    (P3 G U v).card ≤ (d - (G.neighborFinset v ∩ U).card) * a := by
  refine (card_biUnion_le_card_mul _ _ a ?_).trans (Nat.mul_le_mul_right _ ?_)
  · intro y hy
    exact card_image_le.trans (ha y (mem_sdiff.mp hy).2)
  · have := card_sdiff_add_card_inter (G.neighborFinset v) U
    have := card_nbr_le hdeg v
    omega

omit hdeg in
/-- Every edge meeting `U` is `s(u, b)` with `u ∈ U`. -/
lemma orient_cross {U : Finset V} {e : Sym2 V} (he : e ∈ crossEdges G U) :
    ∃ u b, e = s(u, b) ∧ G.Adj u b ∧ u ∈ U := by
  obtain ⟨heE, x, hx, hxU⟩ := mem_filter.mp he
  have heE' := mem_edgeFinset.mp heE
  refine ⟨x, Sym2.Mem.other hx, (Sym2.other_spec hx).symm, ?_, hxU⟩
  have := Sym2.other_spec hx
  rw [← this] at heE'; exact heE'

omit hdeg in
/-- The degree bound on `X` from bounds on closed neighbourhoods of oriented edges. -/
lemma degIn_cross_lt {U : Finset V} {m : ℕ}
    (hcross : ∀ u ∈ U, ∀ v, v ∉ U → G.Adj u v → (closedIn G (crossEdges G U) u v).card ≤ m)
    (hin : ∀ u ∈ U, ∀ u' ∈ U, G.Adj u u' → (closedIn G (crossEdges G U) u u').card ≤ m) :
    ∀ e ∈ crossEdges G U, degIn (conflictGraph G) (crossEdges G U) e < m := by
  intro e he
  obtain ⟨u, b, rfl, hub, hu⟩ := orient_cross he
  have h := degIn_add_one_le_closedIn (crossEdges_subset U) hub he
  by_cases hb : b ∈ U
  · have := hin u hu b hb hub; omega
  · have := hcross u hu b hb hub; omega

omit hdeg in
/-- The edges of `G` are the edges inside `W = Uᶜ` together with the edges meeting `U`. -/
lemma edgeFinset_eq_union (U : Finset V) : G.edgeFinset = edgesIn G Uᶜ ∪ crossEdges G U := by
  ext e
  simp only [mem_union, edgesIn, crossEdges, mem_filter, mem_compl]
  constructor
  · intro he
    by_cases h : ∃ x ∈ e, x ∈ U
    · exact Or.inr ⟨he, h⟩
    · push Not at h; exact Or.inl ⟨he, h⟩
  · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he

omit hdeg in
/-- **Assembly.** A strong colouring of `G[W]` with `B(d - j)` colours and a proper colouring of
the conflict graph on `X` with `B(d) - B(d - j)` fresh colours give a strong colouring of `G`
with `B(d)` colours. -/
lemma extend_of_cross {U : Finset V} (j : ℕ)
    (hW : HasStrongEdgeColoring (restrict G Uᶜ) (B (d - j)))
    (hX : chiOn (conflictGraph G) (crossEdges G U) ≤ B d - B (d - j)) :
    HasStrongEdgeColoring G (B d) := by
  rw [hasStrongEdgeColoring_iff, edgeFinset_eq_union U]
  have h1 := chiOn_edgesIn_le hW
  have h2 := chiOn_union_le (J := conflictGraph G) (edgesIn G Uᶜ) (crossEdges G U)
  have h3 := B_mono (Nat.sub_le d j)
  omega

end

end ErdosNesetrilStrongEdge
