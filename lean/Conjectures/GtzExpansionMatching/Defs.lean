/-
Definitions: expansions, matchings, the two parameters `m'` and `m*`; the greedy embedding.
-/
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Data.Finset.Sym
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

namespace GtzExpansionMatching

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable {β : Type*} [DecidableEq β]

/-! ### Hypergraphs -/

/-- The hyperedge of the `r`-expansion belonging to the edge `e` of `G`: the two ends of `e`
together with `r - 2` new vertices `(e, j)`. -/
def expansionEdge (r : ℕ) (e : G.edgeSet) : Finset (V ⊕ G.edgeSet × Fin (r - 2)) :=
  e.1.toFinset.map Function.Embedding.inl ∪
    univ.image fun j : Fin (r - 2) => Sum.inr (e, j)

/-- The hypergraph `H` contains a copy of the `r`-expansion `G^r`: there is an injective map of
all vertices of `G^r` (core vertices, isolated ones included, and new vertices) under which every
hyperedge of `G^r` is a hyperedge of `H`. -/
def HasExpansion (r : ℕ) (H : Finset (Finset β)) : Prop :=
  ∃ f : (V ⊕ G.edgeSet × Fin (r - 2)) ↪ β, ∀ e : G.edgeSet, (expansionEdge G r e).map f ∈ H

/-- `H` has `m` pairwise disjoint hyperedges. -/
def HasMatching (H : Finset (Finset β)) (m : ℕ) : Prop :=
  ∃ M ⊆ H, M.card = m ∧ (M : Set (Finset β)).PairwiseDisjoint id

/-- The number of vertices of `G^r`. -/
def vexp (r : ℕ) : ℕ := Fintype.card V + (r - 2) * G.edgeFinset.card

omit [Fintype V] [DecidableEq β] [DecidableRel G.Adj] in
lemma HasExpansion.map {γ : Type*} [DecidableEq γ] {r : ℕ} {H : Finset (Finset β)}
    {H' : Finset (Finset γ)} (g : β ↪ γ) (h : HasExpansion G r H)
    (hg : ∀ e ∈ H, e.map g ∈ H') : HasExpansion G r H' := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f.trans g, fun e => by rw [← map_map]; exact hg _ (hf e)⟩

omit [Fintype V] [DecidableRel G.Adj] in
/-- An expansion may be given by the images of the core and by one `(r-2)`-set per edge. -/
lemma hasExpansion_of_sets {r : ℕ} {H : Finset (Finset β)} (φ : V ↪ β)
    (T : G.edgeSet → Finset β) (hc : ∀ e, (T e).card = r - 2)
    (hd : ∀ e e', e ≠ e' → Disjoint (T e) (T e'))
    (hφ : ∀ e x, φ x ∉ T e) (hH : ∀ e : G.edgeSet, e.1.toFinset.map φ ∪ T e ∈ H) :
    HasExpansion G r H := by
  have en : ∀ e, Fin (r - 2) ≃ T e := fun e => (equivFinOfCardEq (hc e)).symm
  let g : V ⊕ G.edgeSet × Fin (r - 2) → β :=
    Sum.elim φ fun p => (en p.1 p.2 : β)
  have hg : Function.Injective g := by
    rintro (x | ⟨e, i⟩) (y | ⟨e', j⟩) h
    · rw [φ.injective h]
    · simp only [g, Sum.elim_inl, Sum.elim_inr] at h
      exact absurd (h ▸ (en e' j).2) (hφ e' x)
    · simp only [g, Sum.elim_inl, Sum.elim_inr] at h
      exact absurd (h ▸ (en e i).2) (hφ e y)
    · simp only [g, Sum.elim_inr] at h
      by_cases he : e = e'
      · subst he
        rw [(en e).injective (Subtype.ext h)]
      · exact absurd (h ▸ (en e' j).2) (disjoint_left.1 (hd e e' he) (en e i).2)
  refine ⟨⟨g, hg⟩, fun e => ?_⟩
  have : (expansionEdge G r e).map ⟨g, hg⟩ = e.1.toFinset.map φ ∪ T e := by
    rw [expansionEdge, map_union, map_map]
    congr 1
    ext z
    simp only [mem_map, mem_image, mem_univ, true_and, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact (en e j).2
    · intro hz
      refine ⟨_, ⟨(en e).symm ⟨z, hz⟩, rfl⟩, ?_⟩
      simp [g]
  rw [this]; exact hH e

/-- Greedy construction of an expansion. `P e` is a set reserved in advance for the edge `e`
(a single vertex of `A` or nothing); `provide` supplies the remaining new vertices of `e`
while avoiding any set `R` of at most `|V(G^r)|` used vertices. -/
lemma greedy_expansion {r : ℕ} (hr : 3 ≤ r) {H : Finset (Finset β)} (φ : V ↪ β) (A : Finset β)
    (P : G.edgeSet → Finset β) (hP1 : ∀ e, (P e).card ≤ 1)
    (hPd : ∀ e e', e ≠ e' → Disjoint (P e) (P e')) (hPφ : ∀ e x, φ x ∉ P e)
    (provide : ∀ (e : G.edgeSet) (R : Finset β), univ.map φ ⊆ R → (∀ e', P e' ⊆ R) →
      R.card + (r - 2 - (P e).card) ≤ vexp G r →
      (R ∩ A).card < (univ.map φ ∩ A).card + (univ.biUnion P).card + G.edgeFinset.card →
      ∃ T : Finset β, Disjoint T R ∧ T.card = r - 2 - (P e).card ∧
        (T ∩ A).card ≤ 1 - (P e).card ∧ e.1.toFinset.map φ ∪ P e ∪ T ∈ H) :
    HasExpansion G r H := by
  set R0 := univ.map φ ∪ univ.biUnion P with hR0
  have hcardE : Fintype.card G.edgeSet = G.edgeFinset.card := SimpleGraph.edgeFinset_card.symm
  have key : ∀ E : Finset G.edgeSet, ∃ T : G.edgeSet → Finset β,
      (∀ e ∈ E, Disjoint (T e) R0 ∧ (T e).card = r - 2 - (P e).card ∧
        (T e ∩ A).card ≤ 1 - (P e).card ∧ e.1.toFinset.map φ ∪ P e ∪ T e ∈ H) ∧
      (∀ e ∈ E, ∀ e' ∈ E, e ≠ e' → Disjoint (T e) (T e')) := by
    intro E
    induction E using Finset.induction with
    | empty => exact ⟨fun _ => ∅, by simp, by simp⟩
    | insert e E he ih =>
      obtain ⟨T, h1, h2⟩ := ih
      set R := R0 ∪ E.biUnion T with hR
      have hφR : univ.map φ ⊆ R := subset_union_left.trans subset_union_left
      have hPR : ∀ e', P e' ⊆ R := fun e' =>
        ((subset_biUnion_of_mem P (mem_univ e')).trans subset_union_right).trans subset_union_left
      have hsumP : (univ.biUnion P).card = ∑ e, (P e).card :=
        card_biUnion fun a _ b _ h => hPd a b h
      have hRc : R.card + (r - 2 - (P e).card) ≤ vexp G r := by
        have h3 : R.card ≤ Fintype.card V + ∑ e, (P e).card + ∑ e' ∈ E, (r - 2 - (P e').card) := by
          refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
          · exact (card_union_le _ _).trans (by rw [card_map, card_univ, hsumP])
          · exact card_biUnion_le.trans (sum_le_sum fun e' he' => (h1 e' he').2.1.le)
        have h4 : ∑ e' ∈ insert e E, (r - 2 - (P e').card) + ∑ e', (P e').card
            ≤ (r - 2) * G.edgeFinset.card := by
          have h5 : ∑ e' ∈ insert e E, (r - 2 - (P e').card)
              ≤ ∑ e', (r - 2 - (P e').card) := sum_le_sum_of_subset (subset_univ _)
          refine (Nat.add_le_add_right h5 _).trans ?_
          rw [← sum_add_distrib, sum_congr rfl (g := fun _ => r - 2) fun e' _ => by
            have := hP1 e'; omega]
          rw [sum_const, card_univ, hcardE, smul_eq_mul, mul_comm]
        rw [sum_insert he] at h4
        unfold vexp; omega
      have hRA : (R ∩ A).card
          < (univ.map φ ∩ A).card + (univ.biUnion P).card + G.edgeFinset.card := by
        have h3 : R ∩ A ⊆ (univ.map φ ∩ A) ∪ univ.biUnion P ∪ E.biUnion fun e' => T e' ∩ A := by
          intro x hx
          simp only [hR, hR0, mem_inter, mem_union, mem_biUnion] at hx ⊢
          obtain ⟨(h | h) | ⟨e', he', hxe⟩, hxA⟩ := hx
          exacts [Or.inl (Or.inl ⟨h, hxA⟩), Or.inl (Or.inr h), Or.inr ⟨e', he', hxe, hxA⟩]
        have h4 : (E.biUnion fun e' => T e' ∩ A).card ≤ E.card := by
          refine card_biUnion_le.trans ?_
          have := sum_le_card_nsmul E (fun e' => (T e' ∩ A).card) 1
            fun e' he' => (h1 e' he').2.2.1.trans (Nat.sub_le _ _)
          simpa using this
        have h5 : E.card < G.edgeFinset.card := by
          have := card_le_card (subset_univ (insert e E))
          rw [card_insert_of_notMem he, card_univ, hcardE] at this
          omega
        have := (card_le_card h3).trans ((card_union_le _ _).trans
          (Nat.add_le_add_right (card_union_le _ _) _))
        omega
      obtain ⟨Te, hTd, hTc, hTA, hTH⟩ := provide e R hφR hPR hRc hRA
      have hTR0 : Disjoint Te R0 := hTd.mono_right subset_union_left
      have hTT : ∀ e' ∈ E, Disjoint Te (T e') := fun e' he' =>
        hTd.mono_right ((subset_biUnion_of_mem T he').trans subset_union_right)
      refine ⟨Function.update T e Te, ?_, ?_⟩
      · intro e' he'
        rcases mem_insert.1 he' with rfl | he'
        · rw [Function.update_self]; exact ⟨hTR0, hTc, hTA, hTH⟩
        · rw [Function.update_of_ne (fun h : e' = e => he (h ▸ he'))]; exact h1 e' he'
      · intro a ha b hb hab
        rcases mem_insert.1 ha with rfl | ha' <;> rcases mem_insert.1 hb with rfl | hb'
        · exact absurd rfl hab
        · rw [Function.update_self, Function.update_of_ne hab.symm]; exact hTT b hb'
        · rw [Function.update_self, Function.update_of_ne hab]; exact (hTT a ha').symm
        · rw [Function.update_of_ne (fun h : a = e => he (h ▸ ha')),
            Function.update_of_ne (fun h : b = e => he (h ▸ hb'))]
          exact h2 a ha' b hb' hab
  obtain ⟨T, h1, h2⟩ := key univ
  refine hasExpansion_of_sets G φ (fun e => P e ∪ T e) (fun e => ?_) (fun e e' h => ?_)
    (fun e x => ?_) fun e => ?_
  · have h3 := (h1 e (mem_univ _)).1
    have h4 : Disjoint (P e) (T e) := h3.symm.mono_left
      ((subset_biUnion_of_mem P (mem_univ e)).trans subset_union_right)
    rw [card_union_of_disjoint h4, (h1 e (mem_univ _)).2.1]
    have := hP1 e
    omega
  · have hPR : ∀ e, P e ⊆ R0 := fun e =>
      (subset_biUnion_of_mem P (mem_univ e)).trans subset_union_right
    rw [disjoint_union_left, disjoint_union_right, disjoint_union_right]
    exact ⟨⟨hPd _ _ h, ((h1 e' (mem_univ _)).1.mono_right (hPR e)).symm⟩,
      (h1 e (mem_univ _)).1.mono_right (hPR e'), h2 _ (mem_univ _) _ (mem_univ _) h⟩
  · rw [mem_union, not_or]
    exact ⟨hPφ e x, fun h => disjoint_left.1 (h1 e (mem_univ _)).1 h
      (mem_union_left _ (mem_map_of_mem _ (mem_univ x)))⟩
  · rw [← union_assoc]; exact (h1 e (mem_univ _)).2.2.2

/-- A family with no matching of size `m` whose members have at most `j` elements is covered by
`j * m` vertices. -/
lemma exists_cover {F : Finset (Finset β)} {j m : ℕ} (hj : ∀ f ∈ F, f.card ≤ j)
    (hm : ¬HasMatching F m) :
    ∃ X : Finset β, X.card ≤ j * m ∧ ∀ f ∈ F, f.Nonempty → ¬Disjoint f X := by
  classical
  set Ms := F.powerset.filter fun M : Finset (Finset β) => (M : Set (Finset β)).PairwiseDisjoint id
    with hMs
  obtain ⟨M, hM, hmax⟩ := Ms.exists_max_image card
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset _, by simp⟩⟩
  rw [hMs, mem_filter, mem_powerset] at hM
  have hlt : M.card < m := by
    by_contra h
    obtain ⟨M', hM', hc⟩ := exists_subset_card_eq (not_lt.1 h)
    exact hm ⟨M', hM'.trans hM.1, hc, hM.2.subset (coe_subset.2 hM')⟩
  refine ⟨M.biUnion id, ?_, fun f hf hne hd => ?_⟩
  · refine (card_biUnion_le_card_mul M id j fun f hf => hj f (hM.1 hf)).trans ?_
    rw [mul_comm]; exact Nat.mul_le_mul_left _ hlt.le
  · have hfM : f ∉ M := fun h => by
      obtain ⟨x, hx⟩ := hne
      exact disjoint_left.1 hd hx (mem_biUnion.2 ⟨f, h, hx⟩)
    have : insert f M ∈ Ms := by
      rw [hMs, mem_filter, mem_powerset, coe_insert]
      refine ⟨insert_subset hf hM.1, hM.2.insert fun g hg _ => ?_⟩
      exact hd.mono_right (subset_biUnion_of_mem id hg)
    have := hmax _ this
    rw [card_insert_of_notMem hfM] at this
    omega

/-- A large matching has a member avoiding a small set. -/
lemma HasMatching.exists_disjoint {F : Finset (Finset β)} {m : ℕ} (h : HasMatching F m)
    {R : Finset β} (hR : R.card < m) : ∃ f ∈ F, Disjoint f R := by
  obtain ⟨M, hMF, hMc, hMd⟩ := h
  by_contra hcon
  push Not at hcon
  have h1 : ∀ f ∈ M, (f ∩ R).Nonempty := fun f hf => by
    have := hcon f (hMF hf)
    rwa [not_disjoint_iff_nonempty_inter] at this
  have h2 : M.card ≤ (M.biUnion fun f => f ∩ R).card := by
    rw [card_biUnion]
    · rw [card_eq_sum_ones]
      exact sum_le_sum fun f hf => (h1 f hf).card_pos
    · intro a ha b hb hab
      exact (hMd ha hb hab).mono inter_subset_left inter_subset_left
  have h3 : (M.biUnion fun f => f ∩ R) ⊆ R := biUnion_subset.2 fun _ _ => inter_subset_right
  have := card_le_card h3
  omega

/-- The number of `j`-subsets of `S` in a family which contain a given set `T`. -/
lemma card_superset_le {F : Finset (Finset β)} {S T : Finset β} {j n : ℕ}
    (hS : ∀ f ∈ F, f ⊆ S) (hj : ∀ f ∈ F, f.card = j) (hn : S.card ≤ n) :
    (F.filter fun f => T ⊆ f).card ≤ n ^ (j - T.card) := by
  have h1 : (F.filter fun f => T ⊆ f).card ≤ (S.powersetCard (j - T.card)).card := by
    refine card_le_card_of_injOn (fun f => f \ T) (fun f hf => ?_) fun f hf g hg h => ?_
    · rw [mem_coe, mem_filter] at hf
      rw [mem_coe, mem_powersetCard, card_sdiff_of_subset hf.2, hj f hf.1]
      exact ⟨sdiff_subset.trans (hS f hf.1), rfl⟩
    · rw [mem_coe, mem_filter] at hf hg
      rw [← sdiff_union_of_subset hf.2, ← sdiff_union_of_subset hg.2]
      exact congrArg (· ∪ T) h
  rw [card_powersetCard] at h1
  exact h1.trans ((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hn _))

/-! ### The two parameters -/

/-- `m'(G)`: the fewest edges whose deletion, after deleting an independent set `U`, leaves a
graph of chromatic number `k - 2`. -/
noncomputable def mPrime (k : ℕ) : ℕ :=
  sInf {c | ∃ U : Finset V, G.IsIndepSet U ∧ ∃ Z : Finset (Sym2 V), ↑Z ⊆ G.edgeSet ∧
    ((G.deleteEdges Z).induce (↑U)ᶜ).chromaticNumber = (k - 2 : ℕ) ∧ Z.card = c}

/-- The number of edges of `G - U` between the colour classes `i` and `j`. -/
def between {n : ℕ} (U : Finset V) (col : V → Fin n) (i j : Fin n) : ℕ :=
  (univ.filter fun p : V × V =>
    p.1 ∉ U ∧ p.2 ∉ U ∧ G.Adj p.1 p.2 ∧ col p.1 = i ∧ col p.2 = j).card

/-- `col` is a proper colouring of `G - U`. -/
def ProperOff {n : ℕ} (U : Finset V) (col : V → Fin n) : Prop :=
  ∀ x y, x ∉ U → y ∉ U → G.Adj x y → col x ≠ col y

/-- `m*(G)`: the fewest edges between two classes in a proper `(k-1)`-colouring of `G - U` with
`U` independent. -/
noncomputable def mStar (k : ℕ) : ℕ :=
  sInf {c | ∃ U : Finset V, G.IsIndepSet U ∧ ∃ col : V → Fin (k - 1), ProperOff G U col ∧
    ∃ i j, i ≠ j ∧ between G U col i j = c}

variable {G}

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- Deleting an independent set lowers the chromatic number by at most one. -/
lemma colorable_succ_of_indep {U : Finset V} (hU : G.IsIndepSet U) {n : ℕ}
    (h : (G.induce (↑U)ᶜ).Colorable n) : G.Colorable (n + 1) := by
  classical
  obtain ⟨C⟩ := h
  refine ⟨SimpleGraph.Coloring.mk (fun x => if h : x ∈ U then Fin.last n
    else (C ⟨x, h⟩).castSucc) fun {x y} hxy => ?_⟩
  by_cases hx : x ∈ U <;> by_cases hy : y ∈ U <;> simp only [hx, hy, dite_true, dite_false]
  · exact absurd hxy (hU hx hy hxy.ne)
  · exact (Fin.castSucc_ne_last _).symm
  · exact Fin.castSucc_ne_last _
  · have hadj : (G.induce (↑U : Set V)ᶜ).Adj ⟨x, hx⟩ ⟨y, hy⟩ := hxy
    exact fun h => C.valid hadj (Fin.castSucc_injective _ h)

omit [Fintype V] [DecidableRel G.Adj] in
/-- Deleting one edge lowers the chromatic number by at most one. -/
lemma colorable_succ_of_delete (e : Sym2 V) {S : Set V} {Z : Set (Sym2 V)} {n : ℕ}
    (h : ((G.deleteEdges (insert e Z)).induce S).Colorable n) :
    ((G.deleteEdges Z).induce S).Colorable (n + 1) := by
  classical
  obtain ⟨C⟩ := h
  induction e using Sym2.ind with
  | h a b =>
    refine ⟨SimpleGraph.Coloring.mk (fun x => if x.1 = a then Fin.last n else (C x).castSucc)
      fun {x y} hxy => ?_⟩
    have hxy' : G.Adj x.1 y.1 ∧ s(x.1, y.1) ∉ Z := by simpa using hxy
    have hne : x.1 ≠ y.1 := hxy'.1.ne
    by_cases hx : x.1 = a <;> by_cases hy : y.1 = a <;> simp only [hx, hy, ite_true, ite_false]
    · exact absurd (hx.trans hy.symm) hne
    · exact (Fin.castSucc_ne_last _).symm
    · exact Fin.castSucc_ne_last _
    · intro h
      refine C.valid (v := x) (w := y) ?_ (Fin.castSucc_injective _ h)
      refine (SimpleGraph.deleteEdges_adj).2 ⟨hxy'.1, ?_⟩
      rw [Set.mem_insert_iff, not_or]
      refine ⟨fun he => ?_, hxy'.2⟩
      rcases Sym2.eq_iff.1 he with ⟨h1, _⟩ | ⟨_, h2⟩
      exacts [hx h1, hy h2]

omit [Fintype V] [DecidableRel G.Adj] in
/-- If `G - U - Z` is `(k-2)`-colourable then `m'(G) ≤ |Z|`. -/
lemma mPrime_le {k : ℕ} (hk : 3 ≤ k) (hχ : G.chromaticNumber = k) {U : Finset V}
    (hU : G.IsIndepSet U) {Z : Finset (Sym2 V)} (hZ : ↑Z ⊆ G.edgeSet)
    (h : ((G.deleteEdges Z).induce (↑U)ᶜ).Colorable (k - 2)) : mPrime G k ≤ Z.card := by
  classical
  have hG : ¬G.Colorable (k - 1) := fun h => by
    have := h.chromaticNumber_le
    rw [hχ] at this
    have : k ≤ k - 1 := by exact_mod_cast this
    omega
  obtain ⟨Z', hZ', hmin⟩ := exists_min_image
    (Z.powerset.filter fun Z' : Finset (Sym2 V) =>
      ((G.deleteEdges Z').induce (↑U)ᶜ).Colorable (k - 2)) card
    ⟨Z, mem_filter.2 ⟨mem_powerset_self _, h⟩⟩
  rw [mem_filter, mem_powerset] at hZ'
  have h3 : ¬((G.deleteEdges Z').induce (↑U)ᶜ).Colorable (k - 3) := by
    intro h3
    rcases Z'.eq_empty_or_nonempty with rfl | ⟨e, he⟩
    · rw [coe_empty, SimpleGraph.deleteEdges_empty] at h3
      have := colorable_succ_of_indep hU h3
      exact hG (this.mono (by omega))
    · have h4 : ((G.deleteEdges (insert e ↑(Z'.erase e))).induce (↑U)ᶜ).Colorable (k - 3) := by
        rwa [← coe_insert, insert_erase he]
      have h5 := (colorable_succ_of_delete e h4).mono (show k - 3 + 1 ≤ k - 2 by omega)
      have h6 := hmin (Z'.erase e) (mem_filter.2
        ⟨mem_powerset.2 ((erase_subset _ _).trans hZ'.1), h5⟩)
      exact absurd h6 (not_le.2 (card_erase_lt_of_mem he))
  refine le_trans (Nat.sInf_le ?_) (card_le_card hZ'.1)
  refine ⟨U, hU, Z', (coe_subset.2 hZ'.1).trans hZ, ?_, rfl⟩
  have e2 : k - 3 + 1 = k - 2 := by omega
  rw [← e2, Nat.cast_add_one, SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable, e2]
  exact ⟨hZ'.2, h3⟩

/-- A colouring of `G - U` gives an upper bound for `m'(G)`. -/
lemma mPrime_le_between {k : ℕ} (hk : 3 ≤ k) (hχ : G.chromaticNumber = k) {U : Finset V}
    (hU : G.IsIndepSet U) {col : V → Fin (k - 1)} (hcol : ProperOff G U col)
    {i j : Fin (k - 1)} (hij : i ≠ j) : mPrime G k ≤ between G U col i j := by
  set S := univ.filter fun p : V × V =>
    p.1 ∉ U ∧ p.2 ∉ U ∧ G.Adj p.1 p.2 ∧ col p.1 = i ∧ col p.2 = j with hS
  set Z := S.image fun p => s(p.1, p.2) with hZ
  have hZG : ↑Z ⊆ G.edgeSet := by
    intro e he
    rw [hZ, coe_image] at he
    obtain ⟨p, hp, rfl⟩ := he
    exact (mem_filter.1 hp).2.2.2.1
  have hZc : Z.card ≤ between G U col i j := card_image_le
  have h1 : k - 2 + 1 = k - 1 := by omega
  let col' : V → Fin (k - 1) := fun x => if col x = j then i else col x
  have hcol' : ((G.deleteEdges Z).induce (↑U)ᶜ).Colorable (k - 2) := by
    have C : ((G.deleteEdges Z).induce (↑U)ᶜ).Coloring {c : Fin (k - 1) // c ≠ j} := by
      refine SimpleGraph.Coloring.mk (fun x => ⟨col' x.1, ?_⟩) fun {x y} hxy h => ?_
      · simp only [col']; split_ifs with h
        exacts [hij, h]
      · have hxy' : G.Adj x.1 y.1 ∧ s(x.1, y.1) ∉ Z := by simpa using hxy
        have hx : x.1 ∉ U := x.2
        have hy : y.1 ∉ U := y.2
        have hne := hcol _ _ hx hy hxy'.1
        have h' : col' x.1 = col' y.1 := Subtype.ext_iff.1 h
        have memZ : ∀ a b : V, a ∉ U → b ∉ U → G.Adj a b → col a = i → col b = j → s(a, b) ∈ Z :=
          fun a b ha hb hab h1 h2 => mem_image.2
            ⟨(a, b), mem_filter.2 ⟨mem_univ _, ha, hb, hab, h1, h2⟩, rfl⟩
        simp only [col'] at h'
        split_ifs at h' with h2 h3 h3
        · exact hne (h2.trans h3.symm)
        · refine hxy'.2 ?_
          rw [Sym2.eq_swap]
          exact memZ _ _ hy hx hxy'.1.symm h'.symm h2
        · exact hxy'.2 (memZ _ _ hx hy hxy'.1 h' h3)
        · exact hne h'
    have := C.colorable
    simpa [Fintype.card_subtype_compl, show k - 1 - 1 = k - 2 by omega] using this
  exact (mPrime_le hk hχ hU hZG hcol').trans hZc

omit [DecidableRel G.Adj] in
/-- A proper `k`-colouring of `G` supplies an independent `U` and a `(k-1)`-colouring. -/
lemma mStar_nonempty {k : ℕ} (hk : 3 ≤ k) (hχ : G.chromaticNumber = k) [DecidableRel G.Adj] :
    ∃ U : Finset V, G.IsIndepSet U ∧ ∃ col : V → Fin (k - 1), ProperOff G U col ∧
      ∃ i j, i ≠ j ∧ between G U col i j = mStar G k := by
  have hC : G.Colorable k := by
    rw [← SimpleGraph.chromaticNumber_le_iff_colorable, hχ]
  obtain ⟨C⟩ := hC
  have hne : {c | ∃ U : Finset V, G.IsIndepSet U ∧ ∃ col : V → Fin (k - 1), ProperOff G U col ∧
      ∃ i j, i ≠ j ∧ between G U col i j = c}.Nonempty := by
    set t : Fin k := ⟨k - 1, by omega⟩ with ht
    set U := univ.filter fun x => C x = t with hU
    let col : V → Fin (k - 1) := fun x =>
      if h : (C x).val < k - 1 then ⟨(C x).val, h⟩ else ⟨0, by omega⟩
    have hlt : ∀ x, x ∉ U → (C x).val < k - 1 := by
      intro x hx
      have h1 : C x ≠ t := fun h => hx (mem_filter.2 ⟨mem_univ _, h⟩)
      have h2 : (C x).val ≠ k - 1 := fun h => h1 (Fin.ext (by rw [ht, h]))
      have := (C x).isLt
      omega
    refine ⟨_, U, ?_, col, ?_, ⟨0, by omega⟩, ⟨1, by omega⟩, by simp [Fin.ext_iff], rfl⟩
    · intro x hx y hy _ hxy
      rw [hU, mem_coe, mem_filter] at hx hy
      exact C.valid hxy (hx.2.trans hy.2.symm)
    · intro x y hx hy hxy h
      simp only [col, dite_eq_left (hlt x hx), dite_eq_left (hlt y hy), Fin.mk.injEq] at h
      exact C.valid hxy (Fin.ext h)
  obtain ⟨U, hU, col, hcol, i, j, hij, h⟩ := Nat.sInf_mem hne
  exact ⟨U, hU, col, hcol, i, j, hij, by unfold mStar; convert h⟩

/-- `m'(G) ≤ m*(G)`. -/
theorem mPrime_le_mStar {k : ℕ} (hk : 3 ≤ k) (hχ : G.chromaticNumber = k) :
    mPrime G k ≤ mStar G k := by
  obtain ⟨U, hU, col, hcol, i, j, hij, h⟩ := mStar_nonempty (G := G) hk hχ
  exact h ▸ mPrime_le_between hk hχ hU hcol hij

omit [DecidableRel G.Adj] in
/-- `1 ≤ m'(G)`. -/
theorem one_le_mPrime {k : ℕ} (hk : 3 ≤ k) (hχ : G.chromaticNumber = k) : 1 ≤ mPrime G k := by
  classical
  have hne : {c | ∃ U : Finset V, G.IsIndepSet U ∧ ∃ Z : Finset (Sym2 V), ↑Z ⊆ G.edgeSet ∧
      ((G.deleteEdges Z).induce (↑U)ᶜ).chromaticNumber = (k - 2 : ℕ) ∧ Z.card = c}.Nonempty := by
    obtain ⟨U, hU, col, hcol, i, j, hij, -⟩ := mStar_nonempty (G := G) hk hχ
    -- delete all edges of `G - U`
    have h0 : ((G.deleteEdges (G.edgeFinset : Set (Sym2 V))).induce (↑U)ᶜ).Colorable (k - 2) := by
      refine ⟨SimpleGraph.Coloring.mk (fun _ => ⟨0, by omega⟩) fun {x y} hxy => ?_⟩
      simp at hxy
    have hG : ¬G.Colorable (k - 1) := fun h => by
      have := h.chromaticNumber_le
      rw [hχ] at this
      have : k ≤ k - 1 := by exact_mod_cast this
      omega
    obtain ⟨Z', hZ', hmin⟩ := exists_min_image
      (G.edgeFinset.powerset.filter fun Z' : Finset (Sym2 V) =>
        ((G.deleteEdges Z').induce (↑U)ᶜ).Colorable (k - 2)) card
      ⟨_, mem_filter.2 ⟨mem_powerset_self _, h0⟩⟩
    rw [mem_filter, mem_powerset] at hZ'
    have h3 : ¬((G.deleteEdges Z').induce (↑U)ᶜ).Colorable (k - 3) := by
      intro h3
      rcases Z'.eq_empty_or_nonempty with rfl | ⟨e, he⟩
      · rw [coe_empty, SimpleGraph.deleteEdges_empty] at h3
        exact hG ((colorable_succ_of_indep hU h3).mono (by omega))
      · have h4 : ((G.deleteEdges (insert e ↑(Z'.erase e))).induce (↑U)ᶜ).Colorable (k - 3) := by
          rwa [← coe_insert, insert_erase he]
        have h5 := (colorable_succ_of_delete e h4).mono (show k - 3 + 1 ≤ k - 2 by omega)
        have h6 := hmin (Z'.erase e) (mem_filter.2
          ⟨mem_powerset.2 ((erase_subset _ _).trans hZ'.1), h5⟩)
        exact absurd h6 (not_le.2 (card_erase_lt_of_mem he))
    refine ⟨_, U, hU, Z', fun e he => SimpleGraph.mem_edgeFinset.1 (hZ'.1 he), ?_, rfl⟩
    have e2 : k - 3 + 1 = k - 2 := by omega
    rw [← e2, Nat.cast_add_one, SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable, e2]
    exact ⟨hZ'.2, h3⟩
  obtain ⟨U, hU, Z, hZ, hc, h⟩ := Nat.sInf_mem hne
  unfold mPrime
  rw [← h, Nat.one_le_iff_ne_zero, Ne, card_eq_zero]
  rintro rfl
  rw [coe_empty, SimpleGraph.deleteEdges_empty] at hc
  have h1 : (G.induce (↑U)ᶜ).Colorable (k - 2) := by
    rw [← SimpleGraph.chromaticNumber_le_iff_colorable, hc]
  have := (colorable_succ_of_indep hU h1).chromaticNumber_le
  rw [hχ] at this
  have : k ≤ k - 2 + 1 := by exact_mod_cast this
  omega

end GtzExpansionMatching
