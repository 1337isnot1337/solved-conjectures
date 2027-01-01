import Conjectures.CommonDecompositions.Comparison
import Conjectures.CommonDecompositions.PairBound
import Conjectures.CommonDecompositions.Large
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Set.Card

/-!
# Exact maxima for common edge decompositions of graphs

Formalization of the written proof in `results/chung-erdos-graham-ulam-decompositions`
(OpenAI Codex and Cinna Davis). Graphs are simple graphs on `n` labelled vertices.

A common decomposition of a family `F` of graphs is a list `H₁, ..., H_r` of graphs with at
least one edge such that every member of `F` is the disjoint union of subgraphs
`P₁, ..., P_r` with `Pᵢ ≃g Hᵢ`. `U F` is the least such `r`. For all large `n`:

* `U_two`: the largest `U F` over sets of two graphs on `n` vertices with equally many edges is
  `T n = ⌊(2n - 1) / 3⌋`;
* `U_all`: the largest `U` of the family of all graphs with `n` vertices and `m` edges is
  `Q n = ⌊(3n - 1 - √(n - 1)) / 4⌋`;
* `U_of_three_le`: for each fixed `k ≥ 3` the largest `U F` over sets of `k` graphs is `Q n`.

Each of the three also shows that the maximum occurs at `m = n - 1`; `main` states the two
formulas and the equality for `k ≥ 3` together.

`T` and `Q` are defined in `CommonDecompositions.Lower`. The submodules hold the other
statements of the written proof; `CommonDecompositions.Comparison` compares the formulas with
the printed estimates.
-/

namespace CommonDecompositions

open Finset SimpleGraph

/-! ### The definitions -/

section Defs

variable {V : Type*}

/-- `H₁, ..., H_r` have at least one edge each, and every `G ∈ F` can be partitioned into edge
disjoint graphs `P₁, ..., P_r` with `Pᵢ` isomorphic to `Hᵢ`. -/
def IsCommonDecomposition (F : Set (SimpleGraph V)) (r : ℕ) : Prop :=
  ∃ H : Fin r → SimpleGraph V, (∀ i, H i ≠ ⊥) ∧ ∀ G ∈ F, ∃ P : Fin r → SimpleGraph V,
    Pairwise (Function.onFun Disjoint P) ∧ ⨆ i, P i = G ∧ ∀ i, Nonempty (P i ≃g H i)

/-- The least length of a common decomposition of `F`. -/
noncomputable def U (F : Set (SimpleGraph V)) : ℕ := sInf {r | IsCommonDecomposition F r}

/-- All graphs on `n` labelled vertices with `m` edges. -/
def graphs (n m : ℕ) : Set (SimpleGraph (Fin n)) := {G | G.edgeSet.ncard = m}

/-- The values `U F` over the sets `F` of `k` graphs with `n` vertices and equally many edges. -/
def valuesOfSize (n k : ℕ) : Set ℕ := {r | ∃ m F, F ⊆ graphs n m ∧ F.ncard = k ∧ U F = r}

/-- The values `U (graphs n m)` over the edge counts `m` for which some graph exists. -/
def valuesOfAll (n : ℕ) : Set ℕ := {r | ∃ m, (graphs n m).Nonempty ∧ U (graphs n m) = r}

end Defs

/-! ### Translation to edge sets -/

section Bridge

variable {V : Type*} [DecidableEq V] [Fintype V]

set_option linter.unusedSectionVars false

/-- The edge set of `G` as a finite set. -/
noncomputable def edges (G : SimpleGraph V) : Finset (Sym2 V) := G.edgeSet.toFinite.toFinset

lemma mem_edges {G : SimpleGraph V} {e : Sym2 V} : e ∈ edges G ↔ e ∈ G.edgeSet :=
  Set.Finite.mem_toFinset _

lemma coe_edges (G : SimpleGraph V) : (edges G : Set (Sym2 V)) = G.edgeSet :=
  Set.Finite.coe_toFinset _

lemma card_edges (G : SimpleGraph V) : (edges G).card = G.edgeSet.ncard :=
  (Set.ncard_eq_toFinset_card _ _).symm

lemma loopless_edges (G : SimpleGraph V) : Loopless (edges G) := fun _ he =>
  G.not_isDiag_of_mem_edgeSet (mem_edges.1 he)

lemma edges_fromEdgeSet {S : Finset (Sym2 V)} (hS : Loopless S) :
    edges (fromEdgeSet (S : Set (Sym2 V))) = S := by
  ext e
  rw [mem_edges, edgeSet_fromEdgeSet, Set.mem_sdiff, mem_coe, Sym2.mem_diagSet]
  exact ⟨fun h => h.1, fun h => ⟨h, hS e h⟩⟩

lemma nonempty_iso_iff (H P : SimpleGraph V) : Nonempty (H ≃g P) ↔ Iso (edges H) (edges P) := by
  constructor
  · rintro ⟨f⟩
    refine ⟨f.toEquiv, ?_⟩
    ext e
    rw [mem_image, mem_edges]
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [mem_edges] at hx
      induction x with
      | _ a b => exact f.map_adj_iff.2 hx
    · intro he
      induction e with
      | _ a b =>
        refine ⟨s(f.symm a, f.symm b), mem_edges.2 ?_, ?_⟩
        · exact f.symm.map_adj_iff.2 he
        · exact congrArg₂ (fun x y => s(x, y)) (f.apply_symm_apply a) (f.apply_symm_apply b)
  · rintro ⟨σ, hσ⟩
    refine ⟨⟨σ, fun {a b} => ?_⟩⟩
    have h1 : s(σ a, σ b) ∈ edges P ↔ s(a, b) ∈ edges H := by
      rw [← hσ, show s(σ a, σ b) = Sym2.map σ s(a, b) from rfl]
      exact (Sym2.map.injective σ.injective).mem_finset_image
    rwa [mem_edges, mem_edges] at h1

lemma ne_bot_iff_edges (H : SimpleGraph V) : H ≠ ⊥ ↔ (edges H).Nonempty := by
  rw [nonempty_iff_ne_empty, Ne, Ne, ← coe_inj, coe_edges, coe_empty, edgeSet_eq_empty]

lemma splits_iff {ι : Type*} (G : SimpleGraph V) (P : ι → SimpleGraph V) :
    (Pairwise (Function.onFun Disjoint P) ∧ ⨆ i, P i = G) ↔
      Splits (edges G) fun i => edges (P i) := by
  refine and_congr (forall_congr' fun i => forall_congr' fun j => imp_congr_right fun _ => ?_) ?_
  · rw [Function.onFun, Function.onFun, ← disjoint_edgeSet, ← disjoint_coe, coe_edges, coe_edges]
  · rw [← edgeSet_inj, edgeSet_iSup, Set.ext_iff]
    refine forall_congr' fun e => ?_
    simp only [Set.mem_iUnion, mem_edges]
    exact Iff.comm

/-- A common decomposition of graphs is the same thing as a common decomposition of their edge
sets into nonempty parts. -/
lemma isCommonDecomposition_iff {F : Set (SimpleGraph V)} (hF : F.Nonempty) {r : ℕ} :
    IsCommonDecomposition F r ↔ StrictCan (edges '' F) r := by
  constructor
  · rintro ⟨H, hH, h⟩
    refine ⟨fun i => edges (H i), fun i => (ne_bot_iff_edges _).1 (hH i), ?_⟩
    rintro S ⟨G, hG, rfl⟩
    obtain ⟨P, hd, hs, hi⟩ := h G hG
    refine ⟨fun i => edges (P i), (splits_iff G P).1 ⟨hd, hs⟩, fun i => ?_⟩
    exact ((nonempty_iso_iff _ _).1 (hi i)).symm
  · rintro ⟨H, hH, h⟩
    obtain ⟨G₀, hG₀⟩ := hF
    obtain ⟨P₀, hP₀, hi₀⟩ := h _ ⟨G₀, hG₀, rfl⟩
    have hl : ∀ i, Loopless (H i) := by
      intro i e he hd
      obtain ⟨σ, hσ⟩ := hi₀ i
      have h1 : Sym2.map σ e ∈ edges G₀ :=
        (hP₀.2 _).2 ⟨i, hσ ▸ mem_image_of_mem _ he⟩
      exact loopless_edges G₀ _ h1 hd.map
    refine ⟨fun i => fromEdgeSet (H i : Set (Sym2 V)), fun i => ?_, fun G hG => ?_⟩
    · rw [ne_bot_iff_edges, edges_fromEdgeSet (hl i)]
      exact hH i
    obtain ⟨P, hP, hi⟩ := h _ ⟨G, hG, rfl⟩
    have hPl : ∀ i, Loopless (P i) := fun i =>
      (loopless_edges G).mono fun e he => (hP.2 e).2 ⟨i, he⟩
    refine ⟨fun i => fromEdgeSet (P i : Set (Sym2 V)), ?_⟩
    have hs := (splits_iff G fun i => fromEdgeSet (P i : Set (Sym2 V))).2
      (by simpa only [fun i => edges_fromEdgeSet (hPl i)] using hP)
    refine ⟨hs.1, hs.2, fun i => (nonempty_iso_iff _ _).2 ?_⟩
    rw [edges_fromEdgeSet (hPl i), edges_fromEdgeSet (hl i)]
    exact (hi i).symm

/-- A common decomposition of the edge sets, possibly with empty parts, bounds `U`. -/
lemma U_le_of_can {F : Set (SimpleGraph V)} {r : ℕ} (h : Can (edges '' F) r) : U F ≤ r := by
  rcases F.eq_empty_or_nonempty with rfl | hF
  · refine le_trans (Nat.sInf_le ?_) (Nat.zero_le r)
    exact ⟨fun i => i.elim0, fun i => i.elim0, fun _ h => absurd h (Set.notMem_empty _)⟩
  obtain ⟨r', hr', h'⟩ := h.strict
  exact (Nat.sInf_le ((isCommonDecomposition_iff hF).2 h')).trans hr'

/-- A family of graphs with equally many edges has a common decomposition, and a bound that holds
for every common decomposition bounds `U`. -/
lemma le_U {F : Set (SimpleGraph V)} (hF : F.Nonempty) {m b : ℕ}
    (hm : ∀ G ∈ F, G.edgeSet.ncard = m)
    (h : ∀ r, StrictCan (edges '' F) r → b ≤ r) : b ≤ U F := by
  have h1 : Can (edges '' F) m := by
    refine Can.singles fun S hS => ?_
    obtain ⟨G, hG, rfl⟩ := hS
    exact ⟨loopless_edges G, (card_edges G).trans (hm G hG)⟩
  obtain ⟨r', -, h'⟩ := h1.strict
  exact le_csInf ⟨r', (isCommonDecomposition_iff hF).2 h'⟩ fun r hr =>
    h r ((isCommonDecomposition_iff hF).1 hr)

end Bridge

/-! ### A star against another graph (Section 2) -/

section Star

variable {V : Type*} [DecidableEq V] [Fintype V]

/-- The sizes of the vertex covers of `G`. -/
def coverSizes (G : SimpleGraph V) : Set ℕ :=
  {k | ∃ C : Finset V, C.card = k ∧ ∀ e ∈ G.edgeSet, ∃ w ∈ C, w ∈ e}

/-- A star and a graph of the same size split along a vertex cover of the graph. -/
lemma matched_of_cover {S F : Finset (Sym2 V)} (hS : Loopless S) (hF : Loopless F)
    (h : S.card = F.card) {v : V} (hv : ∀ e ∈ S, v ∈ e) (C : Finset V)
    (hC : ∀ e ∈ F, ∃ w ∈ C, w ∈ e) : Matched S F C.card := by
  classical
  have : Nonempty V := ⟨v⟩
  have : Nonempty (Sym2 V) := ⟨s(v, v)⟩
  have hcen : ∀ e : Sym2 V, ∃ c : V, e ∈ F → c ∈ C ∧ c ∈ e := by
    intro e
    by_cases he : e ∈ F
    · obtain ⟨c, hc, hce⟩ := hC e he
      exact ⟨c, fun _ => ⟨hc, hce⟩⟩
    · exact ⟨v, fun h => absurd h he⟩
  choose cen hcen using hcen
  obtain ⟨φ, hφ, hφi⟩ := exists_injOn_image_eq (s := F) (t := S) h.symm
  refine (Matched.of_fibers φ hφi hφ cen C (fun e he => (hcen e he).1) (fun c _ => ?_)
    le_rfl).symm
  have hsub : F.filter (cen · = c) ⊆ F := filter_subset _ _
  have himg : (F.filter (cen · = c)).image φ ⊆ S := (image_subset_image hsub).trans hφ.le
  refine star_iso (v := c) (w := v) (fun e he => ?_) (hF.mono hsub) (fun e he => hv e (himg he))
    (hS.mono himg) (card_image_of_injOn (hφi.mono (coe_subset.2 hsub))).symm
  rw [mem_filter] at he
  exact he.2 ▸ (hcen e he.1).2

/-- Section 2: a star and a graph of the same size cost exactly as many parts as the smallest
vertex cover of the graph. -/
theorem U_star_pair {S F : SimpleGraph V} {v : V} (hv : ∀ e ∈ S.edgeSet, v ∈ e)
    (h : S.edgeSet.ncard = F.edgeSet.ncard) : U {S, F} = sInf (coverSizes F) := by
  have hcard : (edges S).card = (edges F).card := by rw [card_edges, card_edges, h]
  have hne : (coverSizes F).Nonempty := by
    refine ⟨_, univ, rfl, fun e _ => ?_⟩
    induction e with
    | _ a b => exact ⟨a, mem_univ _, Sym2.mem_mk_left _ _⟩
  have himg : edges '' ({S, F} : Set (SimpleGraph V)) = {edges S, edges F} := Set.image_pair ..
  apply le_antisymm
  · obtain ⟨C, hC, hcov⟩ := Nat.sInf_mem hne
    refine U_le_of_can ?_
    rw [himg, ← hC]
    exact (matched_of_cover (loopless_edges S) (loopless_edges F) hcard
      (fun e he => hv e (mem_edges.1 he)) C fun e he => hcov e (mem_edges.1 he)).can
  · refine le_U (Set.insert_nonempty _ _) (m := F.edgeSet.ncard) ?_ fun r hr => ?_
    · rintro G (rfl | rfl)
      exacts [h, rfl]
    rw [himg] at hr
    obtain ⟨C, hC, hcov⟩ := cover_of_star hr.can (Set.mem_insert _ _)
      (Set.mem_insert_of_mem _ rfl) (v := v) fun e he => hv e (mem_edges.1 he)
    obtain ⟨C', hCC', -, hC'⟩ : ∃ C' : Finset V, C ⊆ C' ∧ C' ⊆ univ ∧ C'.card = C.card :=
      ⟨C, Subset.rfl, subset_univ _, rfl⟩
    refine le_trans (Nat.sInf_le ?_) hC
    exact ⟨C, rfl, fun e he => hcov e (mem_edges.2 he)⟩

end Star

/-! ### The graphs of the lower bounds -/

/-- The graph on `Fin n` with the edges listed in `S`. -/
def graphN (n : ℕ) (S : Finset (Sym2 ℕ)) : SimpleGraph (Fin n) :=
  fromEdgeSet (lift n S : Set (Sym2 (Fin n)))

lemma edges_graphN {n : ℕ} {S : Finset (Sym2 ℕ)} (hS : Loopless S) :
    edges (graphN n S) = lift n S :=
  edges_fromEdgeSet (loopless_lift hS)

lemma graphN_mem {n : ℕ} {S : Finset (Sym2 ℕ)} (hS : Loopless S)
    (hlt : ∀ e ∈ S, ∀ v ∈ e, v < n) (hc : S.card = n - 1) : graphN n S ∈ graphs n (n - 1) := by
  show (graphN n S).edgeSet.ncard = n - 1
  rw [← card_edges, edges_graphN hS, card_lift hlt, hc]

lemma star_mem (n : ℕ) : graphN n (starN n) ∈ graphs n (n - 1) :=
  graphN_mem (starN_spec n).2.1 (starN_spec n).2.2.1 (starN_spec n).1

lemma cycle_mem {n : ℕ} (hn : 4 ≤ n) : graphN n (cycleN n) ∈ graphs n (n - 1) :=
  graphN_mem (cycleN_spec hn).2.1 (cycleN_spec hn).2.2.1 (cycleN_spec hn).1

lemma tri_mem (n : ℕ) : graphN n (triN n) ∈ graphs n (n - 1) :=
  graphN_mem (triN_spec n).2.1 (triN_spec n).2.2 (triN_spec n).1

/-- Every vertex cover of the disjoint triangles of Section 2 has at least `T n` vertices, and
some cover has exactly that many. -/
theorem sInf_coverSizes_tri {n : ℕ} (hn : 1 ≤ n) :
    sInf (coverSizes (graphN n (triN n))) = T n := by
  have hedges : ∀ e, e ∈ (graphN n (triN n)).edgeSet ↔ e ∈ lift n (triN n) := fun e => by
    rw [← mem_edges, edges_graphN (triN_spec n).2.1]
  -- an explicit cover
  set c : ℕ → ℕ := fun i => if i + 1 = T n ∧ n % 3 = 0 then n - 2 else i + i / 2 with hc
  have hT : T n = (2 * n - 1) / 3 := rfl
  set C : Finset (Fin n) := univ.filter fun x => ∃ i < T n, c i = x.val with hC
  have hCc : C.card ≤ T n := by
    have h1 : C.image Fin.val ⊆ (range (T n)).image c := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
      obtain ⟨i, hi, hix⟩ := (mem_filter.1 hx).2
      exact mem_image.2 ⟨i, mem_range.2 hi, hix⟩
    have h2 := (card_le_card h1).trans card_image_le
    rwa [card_image_of_injective _ Fin.val_injective, card_range] at h2
  have hcov : ∀ e ∈ (graphN n (triN n)).edgeSet, ∃ w ∈ C, w ∈ e := by
    intro e he
    rw [hedges] at he
    induction e with
    | _ a b =>
      rw [mem_lift] at he
      obtain ⟨v, hv, hve⟩ := mem_image.1 he
      rw [mem_Ico] at hv
      have key : ∀ x : Fin n, x = a ∨ x = b → (∃ i < T n, c i = x.val) →
          ∃ w ∈ C, w ∈ s(a, b) := fun x hx h =>
        ⟨x, mem_filter.2 ⟨mem_univ _, h⟩, Sym2.mem_iff.2 hx⟩
      have find : ∀ y : ℕ, y = a.val ∨ y = b.val → (∃ i < T n, c i = y) →
          ∃ w ∈ C, w ∈ s(a, b) := by
        rintro y (rfl | rfl) h
        exacts [key a (Or.inl rfl) h, key b (Or.inr rfl) h]
      have ends : ∀ y z : ℕ, s(y, z) = s(a.val, b.val) → (y = a.val ∨ y = b.val) ∧
          (z = a.val ∨ z = b.val) := by
        intro y z h
        rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
        exacts [⟨Or.inl h1, Or.inr h2⟩, ⟨Or.inr h1, Or.inl h2⟩]
      split_ifs at hve with h3
      · have h := ends _ _ hve
        by_cases hlast : n % 3 = 0 ∧ v = n
        · omega
        refine find (v - 3) h.1 ⟨2 * ((v - 3) / 3), by omega, ?_⟩
        simp only [hc]
        split_ifs <;> omega
      · have h := ends _ _ hve
        rcases (show v % 3 = 1 ∨ v % 3 = 2 by omega) with h1 | h1
        · by_cases hlast : n % 3 = 0 ∧ v + 2 = n
          · refine find v h.2 ⟨T n - 1, by omega, ?_⟩
            simp only [hc]
            rw [ite_eq_left ⟨by omega, hlast.1⟩]
            omega
          refine find (v - 1) h.1 ⟨2 * ((v - 1) / 3), by omega, ?_⟩
          simp only [hc]
          split_ifs <;> omega
        · by_cases hlast : n % 3 = 0 ∧ v + 1 = n
          · refine find (v - 1) h.1 ⟨T n - 1, by omega, ?_⟩
            simp only [hc]
            rw [ite_eq_left ⟨by omega, hlast.1⟩]
            omega
          have h4 : v + 1 < n := by
            by_contra h5
            exact hlast ⟨by omega, by omega⟩
          have h6 : 3 * ((v - 1) / 3) + 4 ≤ n := by omega
          refine find (v - 1) h.1 ⟨2 * ((v - 1) / 3) + 1, by omega, ?_⟩
          simp only [hc]
          split_ifs <;> omega
  have hlow : ∀ k ∈ coverSizes (graphN n (triN n)), T n ≤ k := by
    rintro k ⟨D, rfl, hD⟩
    exact cover_triN D fun e he => hD e ((hedges e).2 he)
  have hmem : C.card ∈ coverSizes (graphN n (triN n)) := ⟨C, rfl, hcov⟩
  exact le_antisymm ((Nat.sInf_le hmem).trans hCc) (le_csInf ⟨_, hmem⟩ hlow)

/-- Two graphs: the star and the triangles cost at least `T n`. -/
lemma T_le_U {n : ℕ} {F : Set (SimpleGraph (Fin n))} (hF : F ⊆ graphs n (n - 1))
    (h1 : graphN n (starN n) ∈ F) (h2 : graphN n (triN n) ∈ F) : T n ≤ U F := by
  refine le_U ⟨_, h1⟩ (fun G hG => hF hG) fun r hr => ?_
  have hstar : edges (graphN n (starN n)) = lift n (starN n) := edges_graphN (starN_spec n).2.1
  have htri : edges (graphN n (triN n)) = lift n (triN n) := edges_graphN (triN_spec n).2.1
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    exact Nat.zero_le _
  obtain ⟨C, hC, hcov⟩ := cover_of_star hr.can (Set.mem_image_of_mem _ h1)
    (Set.mem_image_of_mem _ h2) (v := (⟨0, h0⟩ : Fin n)) fun e he => by
      rw [hstar] at he
      induction e with
      | _ a b =>
        rw [mem_lift] at he
        have := (starN_spec n).2.2.2 _ he
        rw [Sym2.mem_iff] at this ⊢
        exact this.imp (fun h => Fin.ext h) fun h => Fin.ext h
  exact (cover_triN C fun e he => hcov e (htri ▸ he)).trans hC

/-- Three graphs: the star, the cycle and the graph with many isolated edges cost at least
`Q n`. -/
lemma exists_three {n : ℕ} (hn : 10 ^ 6 ≤ n) :
    ∃ W ∈ graphs n (n - 1), ∀ F ⊆ graphs n (n - 1), graphN n (starN n) ∈ F →
      graphN n (cycleN n) ∈ F → W ∈ F → Q n ≤ U F := by
  obtain ⟨I, R, hI, hIR, hR, hRl, hIc, hc⟩ := exists_odd_graph hn
  have hl : Loopless (I ∪ R) := fun e he => (mem_union.1 he).elim (hI.1 e) (hRl e)
  set W := fromEdgeSet ((I ∪ R : Finset (Sym2 (Fin n))) : Set (Sym2 (Fin n))) with hW
  have hWe : edges W = I ∪ R := edges_fromEdgeSet hl
  have hWm : W ∈ graphs n (n - 1) := by
    show W.edgeSet.ncard = n - 1
    rw [← card_edges, hWe, hc]
  refine ⟨W, hWm, fun F hF h1 h2 h3 => le_U ⟨_, h1⟩ (fun G hG => hF hG) fun r hr => ?_⟩
  have h4 : 4 ≤ n := by omega
  have key := lower_triple hr (Set.mem_image_of_mem _ h1) (Set.mem_image_of_mem _ h2)
    (hWe ▸ Set.mem_image_of_mem _ h3) (v := (⟨0, by omega⟩ : Fin n))
    (fun e he => ?_) (fun w => ?_) hI hIR hR
  · rw [hc] at key
    omega
  · rw [edges_graphN (starN_spec n).2.1] at he
    induction e with
    | _ a b =>
      rw [mem_lift] at he
      have := (starN_spec n).2.2.2 _ he
      rw [Sym2.mem_iff] at this ⊢
      exact this.imp (fun h => Fin.ext h) fun h => Fin.ext h
  · rw [edges_graphN (cycleN_spec h4).2.1]
    refine le_trans ?_ ((cycleN_spec h4).2.2.2 w.val)
    refine card_le_card_of_injOn (Sym2.map Fin.val) (fun e he => ?_)
      (Sym2.map.injective Fin.val_injective).injOn
    rw [mem_coe, mem_filter] at he
    exact mem_filter.2 ⟨(mem_filter.1 he.1).2, Sym2.mem_map.2 ⟨w, he.2, rfl⟩⟩

/-- There are at least `n` graphs with `n - 1` edges, so a small set of them can be enlarged. -/
lemma exists_superset {n k : ℕ} (hn : 3 ≤ n) (hk : k ≤ n) {s : Set (SimpleGraph (Fin n))}
    (hs : s ⊆ graphs n (n - 1)) (hsk : s.ncard ≤ k) :
    ∃ F, s ⊆ F ∧ F ⊆ graphs n (n - 1) ∧ F.ncard = k := by
  refine Set.exists_subsuperset_card_eq hs hsk (hk.trans ?_)
  set S : Fin n → Finset (Sym2 (Fin n)) := fun v => (univ.erase v).image fun w => s(v, w) with hS
  have hSl : ∀ v, Loopless (S v) := by
    intro v e he
    obtain ⟨w, hw, rfl⟩ := mem_image.1 he
    rw [Sym2.mk_isDiag_iff]
    exact (ne_of_mem_erase hw).symm
  have hSc : ∀ v, (S v).card = n - 1 := by
    intro v
    simp only [hS, card_image_star, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
  have h1 : ∀ v, fromEdgeSet (S v : Set (Sym2 (Fin n))) ∈ graphs n (n - 1) := by
    intro v
    show (fromEdgeSet (S v : Set (Sym2 (Fin n)))).edgeSet.ncard = n - 1
    rw [← card_edges, edges_fromEdgeSet (hSl v), hSc]
  have h2 : Function.Injective fun v => fromEdgeSet (S v : Set (Sym2 (Fin n))) := by
    intro v w h
    have h3 : S v = S w := by
      rw [← edges_fromEdgeSet (hSl v), ← edges_fromEdgeSet (hSl w)]
      exact congrArg edges h
    by_contra hne
    -- two different vertices lie together on one edge only
    obtain ⟨x, -, hx⟩ := exists_mem_notMem_of_card_lt_card
      (show ({v, w} : Finset (Fin n)).card < (univ : Finset (Fin n)).card by
        rw [card_pair hne, card_univ, Fintype.card_fin]; omega)
    rw [mem_insert, mem_singleton, not_or] at hx
    have h4 : s(v, x) ∈ S w := h3 ▸ mem_image_of_mem _ (mem_erase.2 ⟨hx.1, mem_univ _⟩)
    obtain ⟨y, -, hy⟩ := mem_image.1 h4
    rcases Sym2.eq_iff.1 hy with ⟨h5, -⟩ | ⟨h5, -⟩
    exacts [hne h5.symm, hx.2 h5.symm]
  have := Set.ncard_le_ncard_of_injOn (s := Set.univ) (t := graphs n (n - 1))
    (fun v => fromEdgeSet (S v : Set (Sym2 (Fin n)))) (fun v _ => h1 v) h2.injOn
    (Set.toFinite _)
  simpa using this

/-- Section 2: a star with `n - 1` edges and the disjoint triangles cost `T n` parts. -/
theorem U_star_tri {n : ℕ} (hn : 1 ≤ n) : U {graphN n (starN n), graphN n (triN n)} = T n := by
  rw [← sInf_coverSizes_tri hn]
  refine U_star_pair (v := ⟨0, hn⟩) (fun e he => ?_) ?_
  · rw [← mem_edges, edges_graphN (starN_spec n).2.1] at he
    induction e with
    | _ a b =>
      rw [mem_lift] at he
      have := (starN_spec n).2.2.2 _ he
      rw [Sym2.mem_iff] at this ⊢
      exact this.imp (fun h => Fin.ext h) fun h => Fin.ext h
  · exact (star_mem n).trans (tri_mem n).symm

/-! ### The upper bounds -/

/-- Sections 5 to 9: for large `n` one list of `Q n` parts, some possibly empty, serves all
graphs with `m` edges, for every `m`. -/
theorem can_all : ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ,
    Can {G : Finset (Sym2 (Fin n)) | Loopless G ∧ G.card = m} (Q n) := by
  obtain ⟨η, hη, N1, h1⟩ := can_linear
  obtain ⟨N2, h2⟩ := can_large
  obtain ⟨N3, h3⟩ := exists_sqrt_small hη
  obtain ⟨N4, h4⟩ := exists_scale (6 / η)
  refine ⟨max N1 (max N2 (max N3 (max N4 (10 ^ 6)))), fun n hn m => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hn
  obtain ⟨hn1, hn2, hn3, hn4, hn6⟩ := hn
  have hQ := Q_large hn6
  rcases le_or_gt m (n - 1) with hm | hm
  · exact can_small hn6 hm
  rcases le_or_gt (m + 2) (2 * Q n) with hm' | hm'
  · exact can_mid hn6 hm.le hm'
  rcases le_or_gt m (1000 * n) with hm'' | hm''
  · obtain ⟨k, hk, hkb⟩ := h1 n hn1 m (by omega) hm''
    have hkQ : k ≤ Q n := by
      have hQs := (Q_spec (n := n) (by omega)).2
      have hs := h3 n hn3
      have h6 := h4 n hn4
      rw [div_le_iff₀ hη] at h6
      have hsq : Real.sqrt ((n : ℝ) - 1) ≤ (n.sqrt : ℝ) + 1 := by
        rw [Real.sqrt_le_left (by positivity)]
        have h7 : n < (n.sqrt + 1) * (n.sqrt + 1) := Nat.lt_succ_sqrt n
        have h8 : (n : ℝ) < ((n.sqrt : ℝ) + 1) * ((n.sqrt : ℝ) + 1) := by exact_mod_cast h7
        rw [sq]
        linarith
      have h9 : (0 : ℝ) ≤ n.sqrt := Nat.cast_nonneg _
      have : (k : ℝ) < Q n + 1 := by linarith
      exact Nat.lt_succ_iff.1 (by exact_mod_cast this)
    exact (hk.subfamily fun G hG => ⟨hG.1, hG.2, fun v => (deg_le_pred hG.1 v).trans
      (by simp)⟩).mono hkQ
  · obtain ⟨k, hk, hkb⟩ := h2 n hn2 m hm''.le
    refine hk.mono ?_
    have : (k : ℝ) ≤ Q n := by
      have h5 : (74 * n : ℝ) ≤ 100 * Q n := by exact_mod_cast hQ
      have h6 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
      linarith
    exact_mod_cast this

lemma U_le_Q : ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, ∀ F ⊆ graphs n m, U F ≤ Q n := by
  obtain ⟨N, h⟩ := can_all
  refine ⟨N, fun n hn m F hF => U_le_of_can ((h n hn m).subfamily ?_)⟩
  rintro S ⟨G, hG, rfl⟩
  exact ⟨loopless_edges G, (card_edges G).trans (hF hG)⟩

lemma U_pair_le_T : ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ, ∀ F ⊆ graphs n m, F.ncard = 2 → U F ≤ T n := by
  obtain ⟨N, h⟩ := matched_pair
  refine ⟨N, fun n hn m F hF h2 => ?_⟩
  obtain ⟨A, B, -, rfl⟩ := Set.ncard_eq_two.1 h2
  have hA : A.edgeSet.ncard = m := hF (Set.mem_insert _ _)
  have hB : B.edgeSet.ncard = m := hF (Set.mem_insert_of_mem _ rfl)
  have h3 := h (Fin n) (by simpa using hn) (edges A) (edges B) (loopless_edges A)
    (loopless_edges B) (by rw [card_edges, card_edges, hA, hB])
  rw [Fintype.card_fin] at h3
  refine U_le_of_can ?_
  rw [Set.image_pair]
  exact h3.can

/-! ### The theorem -/

/-- `U₂ n = ⌊(2n - 1) / 3⌋` for all large `n`, attained with `n - 1` edges. -/
theorem U_two : ∃ N : ℕ, ∀ n ≥ N, IsGreatest (valuesOfSize n 2) (T n) ∧
    ∃ F ⊆ graphs n (n - 1), F.ncard = 2 ∧ U F = T n := by
  obtain ⟨N, h⟩ := U_pair_le_T
  refine ⟨max N 3, fun n hn => ?_⟩
  rw [ge_iff_le, max_le_iff] at hn
  obtain ⟨F, hsub, hF, hFc⟩ := exists_superset (k := 2) hn.2 (by omega)
    (s := {graphN n (starN n), graphN n (triN n)})
    (Set.insert_subset (star_mem n) (Set.singleton_subset_iff.2 (tri_mem n)))
    ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton]))
  have hU : U F = T n := le_antisymm (h n hn.1 _ F hF hFc)
    (T_le_U hF (hsub (Set.mem_insert _ _)) (hsub (Set.mem_insert_of_mem _ rfl)))
  refine ⟨⟨⟨_, F, hF, hFc, hU⟩, ?_⟩, F, hF, hFc, hU⟩
  rintro r ⟨m, G, hG, hGc, rfl⟩
  exact h n hn.1 m G hG hGc

/-- `U n = ⌊(3n - 1 - √(n - 1)) / 4⌋` for all large `n`, attained with `n - 1` edges. -/
theorem U_all : ∃ N : ℕ, ∀ n ≥ N, IsGreatest (valuesOfAll n) (Q n) ∧
    U (graphs n (n - 1)) = Q n := by
  obtain ⟨N, h⟩ := U_le_Q
  refine ⟨max N (10 ^ 6), fun n hn => ?_⟩
  rw [ge_iff_le, max_le_iff] at hn
  obtain ⟨W, hW, hlow⟩ := exists_three hn.2
  have hU : U (graphs n (n - 1)) = Q n := le_antisymm (h n hn.1 _ _ subset_rfl)
    (hlow _ subset_rfl (star_mem n) (cycle_mem (by omega)) hW)
  refine ⟨⟨⟨n - 1, ⟨_, star_mem n⟩, hU⟩, ?_⟩, hU⟩
  rintro r ⟨m, -, rfl⟩
  exact h n hn.1 m _ subset_rfl

/-- For each fixed `k ≥ 3`, `U_k n = U n` for all large `n`, attained with `n - 1` edges. -/
theorem U_of_three_le (k : ℕ) (hk : 3 ≤ k) : ∃ N : ℕ, ∀ n ≥ N,
    IsGreatest (valuesOfSize n k) (Q n) ∧ ∃ F ⊆ graphs n (n - 1), F.ncard = k ∧ U F = Q n := by
  obtain ⟨N, h⟩ := U_le_Q
  refine ⟨max N (max (10 ^ 6) k), fun n hn => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hn
  obtain ⟨hn1, hn2, hn3⟩ := hn
  obtain ⟨W, hW, hlow⟩ := exists_three hn2
  obtain ⟨F, hsub, hF, hFc⟩ := exists_superset (k := k) (n := n) (by omega) hn3
    (s := {graphN n (starN n), graphN n (cycleN n), W})
    (Set.insert_subset (star_mem n) (Set.insert_subset (cycle_mem (by omega))
      (Set.singleton_subset_iff.2 hW)))
    (by
      have h1 := Set.ncard_insert_le (graphN n (starN n)) {graphN n (cycleN n), W}
      have h2 := Set.ncard_insert_le (graphN n (cycleN n)) {W}
      rw [Set.ncard_singleton] at h2
      omega)
  have hU : U F = Q n := le_antisymm (h n hn1 _ F hF)
    (hlow F hF (hsub (Set.mem_insert _ _))
      (hsub (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
      (hsub (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl))))
  refine ⟨⟨⟨_, F, hF, hFc, hU⟩, ?_⟩, F, hF, hFc, hU⟩
  rintro r ⟨m, G, hG, -, rfl⟩
  exact h n hn1 m G hG

/-- The theorem of Section 1. -/
theorem main :
    (∃ N : ℕ, ∀ n ≥ N, IsGreatest (valuesOfSize n 2) ((2 * n - 1) / 3) ∧
      IsGreatest (valuesOfAll n) ⌊(3 * (n : ℝ) - 1 - Real.sqrt (n - 1)) / 4⌋₊) ∧
    ∀ k ≥ 3, ∃ N : ℕ, ∀ n ≥ N,
      IsGreatest (valuesOfSize n k) ⌊(3 * (n : ℝ) - 1 - Real.sqrt (n - 1)) / 4⌋₊ := by
  obtain ⟨N1, h1⟩ := U_two
  obtain ⟨N2, h2⟩ := U_all
  refine ⟨⟨max N1 N2, fun n hn => ?_⟩, fun k hk => ?_⟩
  · rw [ge_iff_le, max_le_iff] at hn
    exact ⟨(h1 n hn.1).1, (h2 n hn.2).1⟩
  · obtain ⟨N, h⟩ := U_of_three_le k hk
    exact ⟨N, fun n hn => (h n hn).1⟩

end CommonDecompositions

namespace CommonDecompositions

open Finset SimpleGraph

/-- Graphs with equally many edges always have a common decomposition (into single edges), so
`U` is never the junk value of `sInf ∅` in the statements of the theorem. -/
theorem isCommonDecomposition_U {n m : ℕ} {F : Set (SimpleGraph (Fin n))} (hF : F ⊆ graphs n m) :
    IsCommonDecomposition F (U F) := by
  refine Nat.sInf_mem (s := {r | IsCommonDecomposition F r}) ?_
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact ⟨0, fun i => i.elim0, fun i => i.elim0, fun _ h => absurd h (Set.notMem_empty _)⟩
  have h1 : Can (edges '' F) m := by
    refine Can.singles fun S hS => ?_
    obtain ⟨G, hG, rfl⟩ := hS
    exact ⟨loopless_edges G, (card_edges G).trans (hF hG)⟩
  obtain ⟨r', -, h'⟩ := h1.strict
  exact ⟨r', (isCommonDecomposition_iff hne).2 h'⟩

/-- Sanity check of the definitions: one graph with an edge needs exactly one part. -/
theorem U_singleton {V : Type*} {G : SimpleGraph V} (hG : G ≠ ⊥) : U {G} = 1 := by
  have h1 : IsCommonDecomposition {G} 1 := by
    refine ⟨fun _ => G, fun _ => hG, fun G' hG' => ⟨fun _ => G, ?_, ?_, fun _ => ⟨SimpleGraph.Iso.refl⟩⟩⟩
    · exact fun i j hij => absurd (Subsingleton.elim i j) hij
    · rw [Set.mem_singleton_iff.1 hG', iSup_const]
  refine le_antisymm (Nat.sInf_le h1) (le_csInf ⟨1, h1⟩ fun r hr => ?_)
  obtain ⟨H, -, h⟩ := hr
  obtain ⟨P, -, hs, -⟩ := h G rfl
  rcases r with _ | r
  · exact absurd (hs.symm.trans (iSup_of_empty P)) hG
  · exact Nat.succ_pos r

/-- Adding an isomorphic copy of a member does not change the common decompositions. -/
lemma isCommonDecomposition_insert_iso {V : Type*} [DecidableEq V] [Fintype V]
    {F : Set (SimpleGraph V)} {G G' : SimpleGraph V} (hG : G ∈ F) (f : G ≃g G') {r : ℕ}
    (h : IsCommonDecomposition F r) : IsCommonDecomposition (insert G' F) r := by
  obtain ⟨H, hH, h⟩ := h
  refine ⟨H, hH, fun K hK => ?_⟩
  rcases hK with rfl | hK
  swap
  · exact h K hK
  obtain ⟨P, hd, hs, hi⟩ := h G hG
  have hle : ∀ i, P i ≤ G := fun i => hs ▸ le_iSup P i
  refine ⟨fun i => (P i).map f.toEquiv.toEmbedding, ?_, ?_, fun i => ?_⟩
  · intro i j hij
    rw [Function.onFun, SimpleGraph.disjoint_left]
    rintro a b ⟨-, x, y, hxy, rfl, rfl⟩ ⟨-, x', y', hxy', hx, hy⟩
    obtain rfl := f.toEquiv.injective hx
    obtain rfl := f.toEquiv.injective hy
    exact SimpleGraph.disjoint_left.1 (hd hij) _ _ hxy hxy'
  · ext a b
    rw [iSup_adj]
    constructor
    · rintro ⟨i, -, x, y, hxy, rfl, rfl⟩
      exact f.map_adj_iff.2 (hle i hxy)
    · intro hab
      have h1 : G.Adj (f.symm a) (f.symm b) := f.symm.map_adj_iff.2 hab
      have h2 : (⨆ i, P i).Adj (f.symm a) (f.symm b) := hs.ge h1
      obtain ⟨i, hi'⟩ := iSup_adj.1 h2
      exact ⟨i, hab.ne, f.symm a, f.symm b, hi', f.apply_symm_apply a, f.apply_symm_apply b⟩
  · obtain ⟨g⟩ := hi i
    exact ⟨(SimpleGraph.Iso.map f.toEquiv (P i)).symm.trans g⟩

/-- The remark in REVIEW.md: (2) already bounds every star comparison with at most `n - 1` edges
by `T n`, at every order. -/
theorem U_star_le_T {n : ℕ} {S F : SimpleGraph (Fin n)} {v : Fin n} (hv : ∀ e ∈ S.edgeSet, v ∈ e)
    (h : S.edgeSet.ncard = F.edgeSet.ncard) (hF : F.edgeSet.ncard ≤ n - 1) : U {S, F} ≤ T n := by
  rw [U_star_pair hv h]
  obtain ⟨C, hcov, -, hC⟩ := exists_cover (loopless_edges F)
  refine le_trans (Nat.sInf_le ⟨C, rfl, fun e he => hcov e (mem_edges.2 he)⟩) ?_
  have hn : 1 ≤ n := v.pos
  rw [Fintype.card_fin, card_edges] at hC
  have h1 : 3 * C.card < 2 * n := by
    by_contra hcon
    push Not at hcon
    have h2 : F.edgeSet.ncard + 1 ≤ n := by omega
    nlinarith
  unfold T
  omega

/-- A star with `d` edges followed by a path, `n - 1` edges in all. -/
def broomN (n d : ℕ) : Finset (Sym2 ℕ) :=
  (Ico 1 n).image fun v => if v ≤ d then s(0, v) else s(v - 1, v)

lemma broom_mem (n d : ℕ) : graphN n (broomN n d) ∈ graphs n (n - 1) := by
  refine graphN_mem ?_ ?_ ?_
  · intro e he
    obtain ⟨v, hv, rfl⟩ := mem_image.1 he
    rw [mem_Ico] at hv
    split <;> rw [Sym2.mk_isDiag_iff] <;> omega
  · intro e he x hx
    obtain ⟨v, hv, rfl⟩ := mem_image.1 he
    rw [mem_Ico] at hv
    split at hx <;> rw [Sym2.mem_iff] at hx <;> omega
  · rw [broomN, card_image_of_injOn, Nat.card_Ico]
    intro a ha b hb h
    rw [coe_Ico, Set.mem_Ico] at ha hb
    simp only at h
    split at h <;> split at h <;> rw [Sym2.eq_iff] at h <;> omega

lemma broom_adj {n d : ℕ} {a b : Fin n} : (graphN n (broomN n d)).Adj a b ↔
    a ≠ b ∧ ∃ v ∈ Ico 1 n, (if v ≤ d then s(0, v) else s(v - 1, v)) = s(a.val, b.val) := by
  rw [graphN, fromEdgeSet_adj, mem_coe, mem_lift, broomN, mem_image, and_comm]

/-- The largest degree of the broom is `d`, so brooms with different `d` are not isomorphic. -/
lemma broom_not_iso {n d e : ℕ} (hd : 2 ≤ d) (hde : d < e) (he : e < n) :
    IsEmpty (graphN n (broomN n d) ≃g graphN n (broomN n e)) := by
  refine ⟨fun f => ?_⟩
  have hn : 0 < n := by omega
  set z : Fin n := ⟨0, hn⟩
  have h1 : e ≤ ((graphN n (broomN n e)).neighborSet z).ncard := by
    have : ((Ico 1 (e + 1) : Finset ℕ) : Set ℕ) ⊆
        Fin.val '' ((graphN n (broomN n e)).neighborSet z) := by
      intro v hv
      rw [coe_Ico, Set.mem_Ico] at hv
      refine ⟨⟨v, by omega⟩, ?_, rfl⟩
      rw [mem_neighborSet, broom_adj]
      refine ⟨fun h => ?_, v, mem_Ico.2 ⟨hv.1, by omega⟩, ?_⟩
      · have := congrArg Fin.val h
        simp [z] at this
        omega
      · simp [z, show v ≤ e by omega]
    have h2 := Set.ncard_le_ncard this (Set.toFinite _)
    rw [Set.ncard_coe_finset, Nat.card_Ico, Set.ncard_image_of_injective _ Fin.val_injective] at h2
    omega
  have h3 : ∀ x : Fin n, ((graphN n (broomN n d)).neighborSet x).ncard ≤ d := by
    intro x
    have key : ∀ y ∈ (graphN n (broomN n d)).neighborSet x, x ≠ y ∧ ∃ v, 1 ≤ v ∧ v < n ∧
        ((v ≤ d ∧ (x.val = 0 ∧ y.val = v ∨ x.val = v ∧ y.val = 0)) ∨
          (d < v ∧ (x.val = v - 1 ∧ y.val = v ∨ x.val = v ∧ y.val = v - 1))) := by
      intro y hy
      rw [mem_neighborSet, broom_adj] at hy
      obtain ⟨hne, v, hv, h⟩ := hy
      rw [mem_Ico] at hv
      refine ⟨hne, v, hv.1, hv.2, ?_⟩
      split at h <;> rw [Sym2.eq_iff] at h
      · exact Or.inl ⟨by assumption, by omega⟩
      · exact Or.inr ⟨by omega, by omega⟩
    have bound : ∀ S : Finset ℕ, S.card ≤ d →
        (∀ y ∈ (graphN n (broomN n d)).neighborSet x, y.val ∈ S) →
        ((graphN n (broomN n d)).neighborSet x).ncard ≤ d := by
      intro S hS h
      refine le_trans ?_ hS
      rw [← Set.ncard_coe_finset]
      exact Set.ncard_le_ncard_of_injOn Fin.val h Fin.val_injective.injOn (Set.toFinite _)
    by_cases h0 : x.val = 0
    · refine bound (Ico 1 (d + 1)) (by simp) fun y hy => ?_
      obtain ⟨-, v, hv1, hv2, h⟩ := key y hy
      rw [mem_Ico]
      omega
    by_cases hxd : x.val < d
    · refine bound {0} (by simp; omega) fun y hy => ?_
      obtain ⟨-, v, hv1, hv2, h⟩ := key y hy
      rw [mem_singleton]
      omega
    refine bound {if x.val = d then 0 else x.val - 1, x.val + 1}
      (card_le_two.trans hd) fun y hy => ?_
    obtain ⟨-, v, hv1, hv2, h⟩ := key y hy
    rw [mem_insert, mem_singleton]
    split_ifs <;> omega
  have h4 : ((graphN n (broomN n e)).neighborSet z).ncard =
      ((graphN n (broomN n d)).neighborSet (f.symm z)).ncard :=
    Nat.card_congr (f.symm.mapNeighborSet z)
  have := h3 (f.symm z)
  omega

/-- Section 5 and the review: the `k ≥ 3` graphs attaining the maximum can be chosen pairwise
non-isomorphic, so the value does not depend on repeated isomorphism types being allowed. -/
theorem U_of_three_le_nonisomorphic (k : ℕ) (hk : 3 ≤ k) : ∃ N : ℕ, ∀ n ≥ N,
    ∃ F ⊆ graphs n (n - 1), F.ncard = k ∧
      F.Pairwise (fun G H => IsEmpty (G ≃g H)) ∧ U F = Q n := by
  obtain ⟨N, h⟩ := U_le_Q
  obtain ⟨M, h2⟩ := U_pair_le_T
  refine ⟨max N (max M (max (10 ^ 6) (k + 3))), fun n hn => ?_⟩
  simp only [ge_iff_le, max_le_iff] at hn
  obtain ⟨hn1, hn2, hn3, hn4⟩ := hn
  obtain ⟨W, hW, hlow⟩ := exists_three hn3
  set S := graphN n (starN n) with hS
  set C := graphN n (cycleN n) with hC
  have hSm : S ∈ graphs n (n - 1) := star_mem n
  have hCm : C ∈ graphs n (n - 1) := cycle_mem (by omega)
  have hTQ : T n < Q n := by
    have h5 := Q_large hn3
    have h6 : 3 * T n ≤ 2 * n := by unfold T; omega
    omega
  have hQ : ∀ F ⊆ graphs n (n - 1), S ∈ F → C ∈ F → W ∈ F → U F = Q n := fun F hF a b c =>
    le_antisymm (h n hn1 _ F hF) (hlow F hF a b c)
  -- the three witnesses are pairwise non-isomorphic
  have hSC : IsEmpty (S ≃g C) := by
    refine ⟨fun f => ?_⟩
    have hz : 0 < n := by omega
    have h1 : n - 1 ≤ (S.neighborSet ⟨0, hz⟩).ncard := by
      have : ((Ico 1 n : Finset ℕ) : Set ℕ) ⊆ Fin.val '' (S.neighborSet ⟨0, hz⟩) := by
        intro v hv
        rw [coe_Ico, Set.mem_Ico] at hv
        refine ⟨⟨v, hv.2⟩, ?_, rfl⟩
        rw [mem_neighborSet, hS, graphN, fromEdgeSet_adj, mem_coe, mem_lift]
        refine ⟨mem_image.2 ⟨v, mem_Ico.2 hv, rfl⟩, fun h => ?_⟩
        have := congrArg Fin.val h
        simp at this
        omega
      have h7 := Set.ncard_le_ncard this (Set.toFinite _)
      rwa [Set.ncard_coe_finset, Nat.card_Ico,
        Set.ncard_image_of_injective _ Fin.val_injective] at h7
    have h8 : ∀ x, (C.neighborSet x).ncard ≤ 2 := by
      intro x
      have hsub : (fun y => s(x, y)) '' C.neighborSet x ⊆
          ((edges C).filter (x ∈ ·) : Set (Sym2 (Fin n))) := by
        rintro _ ⟨y, hy, rfl⟩
        rw [coe_filter]
        exact ⟨mem_edges.2 hy, Sym2.mem_mk_left _ _⟩
      have h9 := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_image_of_injective _ (fun a b h => Sym2.congr_right.1 h),
        Set.ncard_coe_finset] at h9
      refine h9.trans ?_
      have h4 : 4 ≤ n := by omega
      rw [hC, edges_graphN (cycleN_spec h4).2.1]
      refine le_trans ?_ ((cycleN_spec h4).2.2.2 x.val)
      refine card_le_card_of_injOn (Sym2.map Fin.val) (fun e he => ?_)
        (Sym2.map.injective Fin.val_injective).injOn
      rw [mem_coe, mem_filter] at he
      obtain ⟨he1, he2⟩ := he
      refine mem_filter.2 ⟨?_, Sym2.mem_map.2 ⟨x, he2, rfl⟩⟩
      induction e with
      | _ a b => exact mem_lift.1 he1
    have h10 : (S.neighborSet ⟨0, hz⟩).ncard = (C.neighborSet (f ⟨0, hz⟩)).ncard :=
      Nat.card_congr (f.mapNeighborSet _)
    have := h8 (f ⟨0, hz⟩)
    omega
  have hne : S ≠ C := fun e => hSC.elim (e ▸ SimpleGraph.Iso.refl)
  have hpair : U {S, C} ≤ T n := h2 n hn2 (n - 1) _
    (Set.insert_subset hSm (Set.singleton_subset_iff.2 hCm)) (Set.ncard_pair hne)
  have hpd : IsCommonDecomposition {S, C} (U {S, C}) :=
    isCommonDecomposition_U (m := n - 1)
      (Set.insert_subset hSm (Set.singleton_subset_iff.2 hCm))
  have hWiso : ∀ G ∈ ({S, C} : Set (SimpleGraph (Fin n))), IsEmpty (G ≃g W) := by
    intro G hG
    refine ⟨fun f => ?_⟩
    have h3 : U (insert W {S, C}) = Q n :=
      hQ _ (Set.insert_subset hW (Set.insert_subset hSm (Set.singleton_subset_iff.2 hCm)))
        (by simp) (by simp) (Set.mem_insert _ _)
    have : U (insert W {S, C}) ≤ U {S, C} :=
      Nat.sInf_le (isCommonDecomposition_insert_iso hG f hpd)
    omega
  have hbase : ({W, S, C} : Set (SimpleGraph (Fin n))).Pairwise (fun G H => IsEmpty (G ≃g H)) := by
    have sym : ∀ G H : SimpleGraph (Fin n), IsEmpty (G ≃g H) → IsEmpty (H ≃g G) :=
      fun G H h => ⟨fun f => h.elim f.symm⟩
    rw [Set.pairwise_insert, Set.pairwise_insert]
    refine ⟨⟨Set.pairwise_singleton _ _, fun b hb _ => ?_⟩,
      fun b hb _ => ⟨sym _ _ (hWiso b hb), hWiso b hb⟩⟩
    rw [Set.mem_singleton_iff.1 hb]
    exact ⟨hSC, sym _ _ hSC⟩
  -- enlarge by brooms
  have grow : ∀ j, 3 + j ≤ k → ∃ F : Set (SimpleGraph (Fin n)), {W, S, C} ⊆ F ∧
      F ⊆ graphs n (n - 1) ∧ F.ncard = 3 + j ∧ F.Pairwise (fun G H => IsEmpty (G ≃g H)) := by
    intro j
    induction j with
    | zero =>
      intro _
      refine ⟨_, subset_rfl, Set.insert_subset hW
        (Set.insert_subset hSm (Set.singleton_subset_iff.2 hCm)), ?_, hbase⟩
      have hWS : W ∉ ({S, C} : Set (SimpleGraph (Fin n))) := fun hm =>
        (hWiso W hm).elim SimpleGraph.Iso.refl
      rw [Set.ncard_insert_of_notMem hWS (Set.toFinite _), Set.ncard_pair hne]
    | succ j ih =>
      intro hj
      obtain ⟨F, hsub, hF, hFc, hFp⟩ := ih (by omega)
      have new : ∃ d ∈ Ico 3 n, ∀ G ∈ F, IsEmpty (graphN n (broomN n d) ≃g G) := by
        by_contra hcon
        push Not at hcon
        have hc : ∀ d ∈ Ico 3 n, ∃ G ∈ F, Nonempty (graphN n (broomN n d) ≃g G) := by
          intro d hd
          obtain ⟨G, hG, h⟩ := hcon d hd
          exact ⟨G, hG, h⟩
        choose! g hg hgi using hc
        have hle : (Set.Ico 3 n).ncard ≤ F.ncard := by
          refine Set.ncard_le_ncard_of_injOn g (fun d hd => hg d (mem_Ico.2 hd)) ?_
            (Set.toFinite _)
          intro a ha b hb hab
          rw [Set.mem_Ico] at ha hb
          obtain ⟨u⟩ := hgi a (mem_Ico.2 ha)
          obtain ⟨v⟩ := hgi b (mem_Ico.2 hb)
          rw [← hab] at v
          have w := u.trans v.symm
          rcases Nat.lt_trichotomy a b with h | h | h
          · exact ((broom_not_iso (by omega) h hb.2).false w).elim
          · exact h
          · exact ((broom_not_iso (by omega) h ha.2).false w.symm).elim
        rw [← coe_Ico, Set.ncard_coe_finset, Nat.card_Ico] at hle
        omega
      obtain ⟨d, -, hd⟩ := new
      have hnot : graphN n (broomN n d) ∉ F := fun hm =>
        (hd _ hm).elim SimpleGraph.Iso.refl
      refine ⟨insert (graphN n (broomN n d)) F, hsub.trans (Set.subset_insert _ _),
        Set.insert_subset (broom_mem n d) hF, ?_, ?_⟩
      · rw [Set.ncard_insert_of_notMem hnot (Set.toFinite _), hFc]
        omega
      · rw [Set.pairwise_insert]
        exact ⟨hFp, fun G hG _ => ⟨hd G hG, ⟨fun f => (hd G hG).elim f.symm⟩⟩⟩
  obtain ⟨F, hsub, hF, hFc, hFp⟩ := grow (k - 3) (by omega)
  exact ⟨F, hF, by omega, hFp, hQ F hF (hsub (by simp)) (hsub (by simp)) (hsub (by simp))⟩

end CommonDecompositions
