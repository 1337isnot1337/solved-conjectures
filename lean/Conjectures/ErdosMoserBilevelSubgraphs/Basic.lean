import Mathlib.Tactic
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Bilevel subgraphs: definitions and elementary tools

A bilevel subgraph of a graph is a vertex-disjoint union of complete bipartite subgraphs
(a "packing").  `HasBilevelSize G k` says that `G` has a packing with exactly `k` edges.

This file contains the definition, the filling lemma which turns a packing with a reserved
star into packings of every smaller size, the star-forest bound, the reduction to graphs
without isolated vertices, and the sampling bound (inequality (1) of the written proof).
-/

namespace ErdosMoserBilevelSubgraphs

open Finset
open scoped Classical

variable {V W : Type*}

/-- `G` contains vertex-disjoint complete bipartite subgraphs with `k` edges in total.
Empty sides are allowed. -/
def HasBilevelSize (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ (r : ℕ) (P : Fin r × Bool → Finset V),
    (∀ i j : Fin r × Bool, i ≠ j → Disjoint (P i) (P j)) ∧
    (∀ i : Fin r, ∀ u ∈ P (i, false), ∀ v ∈ P (i, true), G.Adj u v) ∧
    (∑ i : Fin r, (P (i, false)).card * (P (i, true)).card) = k

/-- The number of ordered adjacent pairs in `A × B`. -/
noncomputable def adjCount (G : SimpleGraph V) (A B : Finset V) : ℕ :=
  ∑ a ∈ A, (B.filter (G.Adj a)).card

theorem hasBilevelSize_zero (G : SimpleGraph V) : HasBilevelSize G 0 :=
  ⟨0, fun _ => ∅, fun _ _ _ => by simp, fun i => i.elim0, by simp⟩

/-- A family of complete bipartite graphs with pairwise disjoint vertex sets is a packing. -/
theorem hasBilevelSize_of_family {ι : Type*} (G : SimpleGraph V) (s : Finset ι)
    (A B : ι → Finset V)
    (hadj : ∀ i ∈ s, ∀ u ∈ A i, ∀ v ∈ B i, G.Adj u v)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (A i ∪ B i) (A j ∪ B j)) :
    HasBilevelSize G (∑ i ∈ s, (A i).card * (B i).card) := by
  classical
  let e : Fin s.card ≃ s := s.equivFin.symm
  refine ⟨s.card, fun p => if p.2 then B (e p.1).1 else A (e p.1).1, ?_, ?_, ?_⟩
  · rintro ⟨i, b⟩ ⟨j, c⟩ hne
    by_cases hij : i = j
    · subst hij
      have hAB : Disjoint (A (e i).1) (B (e i).1) := by
        rw [Finset.disjoint_left]
        intro u hu hu'
        exact G.irrefl (hadj _ (e i).2 u hu u hu')
      have hbc : b ≠ c := fun h => hne (by rw [h])
      cases b <;> cases c <;> simp at hbc ⊢
      · exact hAB
      · exact hAB.symm
    · have hne' : (e i).1 ≠ (e j).1 := fun h => hij (e.injective (Subtype.ext h))
      have h := hdisj _ (e i).2 _ (e j).2 hne'
      refine Disjoint.mono ?_ ?_ h
      · cases b <;> simp
      · cases c <;> simp
  · intro i u hu v hv
    exact hadj _ (e i).2 u (by simpa using hu) v (by simpa using hv)
  · simp only [Bool.false_eq_true, ite_false, ite_true]
    rw [Equiv.sum_comp e (fun x : s => (A x.1).card * (B x.1).card)]
    exact Finset.sum_coe_sort s (fun x => (A x).card * (B x).card)

/-- Choice of sub-bicliques with a prescribed total, using a reserve of `R` single edges. -/
private theorem exists_subfamily {ι : Type*} (A B : ι → Finset V) (R : ℕ) (s : Finset ι)
    (hsmall : ∀ i ∈ s, (A i).card * (B i).card ≤ R + 1 ∨ (A i).card ≤ 1) :
    ∀ k ≤ (∑ i ∈ s, (A i).card * (B i).card) + R,
      ∃ A' B' : ι → Finset V, (∀ i, A' i ⊆ A i) ∧ (∀ i, B' i ⊆ B i) ∧
        ∃ n ≤ R, (∑ i ∈ s, (A' i).card * (B' i).card) + n = k := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro k hk
    refine ⟨fun _ => ∅, fun _ => ∅, fun _ => empty_subset _, fun _ => empty_subset _, k, ?_, ?_⟩
    · simpa using hk
    · simp
  | insert a s ha ih =>
    intro k hk
    have ih' := ih (fun i hi => hsmall i (mem_insert_of_mem hi))
    rw [sum_insert ha] at hk
    set rest := ∑ i ∈ s, (A i).card * (B i).card with hrest
    have key : ∀ (X Y : Finset V), X ⊆ A a → Y ⊆ B a → X.card * Y.card ≤ k →
        k - X.card * Y.card ≤ rest + R →
        ∃ A' B' : ι → Finset V, (∀ i, A' i ⊆ A i) ∧ (∀ i, B' i ⊆ B i) ∧
          ∃ n ≤ R, (∑ i ∈ insert a s, (A' i).card * (B' i).card) + n = k := by
      intro X Y hX hY h1 h2
      obtain ⟨A', B', hA, hB, n, hn, hsum⟩ := ih' _ h2
      refine ⟨Function.update A' a X, Function.update B' a Y, ?_, ?_, n, hn, ?_⟩
      · intro i
        by_cases hi : i = a
        · subst hi; simpa using hX
        · simpa [hi] using hA i
      · intro i
        by_cases hi : i = a
        · subst hi; simpa using hY
        · simpa [hi] using hB i
      · rw [sum_insert ha]
        have : ∑ i ∈ s, (Function.update A' a X i).card * (Function.update B' a Y i).card
            = ∑ i ∈ s, (A' i).card * (B' i).card := by
          refine sum_congr rfl fun i hi => ?_
          have : i ≠ a := fun h => ha (h ▸ hi)
          simp [this]
        rw [this]
        simp only [Function.update_self]
        omega
    by_cases hle : k ≤ rest + R
    · exact key ∅ ∅ (empty_subset _) (empty_subset _) (by simp) (by simpa using hle)
    push Not at hle
    by_cases hsz : (A a).card * (B a).card ≤ R + 1
    · exact key (A a) (B a) Subset.rfl Subset.rfl (by omega) (by omega)
    have h1 : (A a).card ≤ 1 := (hsmall a (mem_insert_self _ _)).resolve_left hsz
    have h1' : (A a).card = 1 := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h1 with h | h
      · rw [h] at hsz; simp at hsz
      · exact h
    have hd : k - (rest + R) ≤ (B a).card := by
      rw [h1'] at hk; omega
    obtain ⟨Y, hY, hYc⟩ := exists_subset_card_eq hd
    refine key (A a) Y Subset.rfl hY ?_ ?_
    · rw [h1', hYc]; omega
    · rw [h1', hYc]; omega

/-- **Filling lemma.** A packing whose members are stars or have at most `|Y| + 1` edges,
together with a disjoint reserved star `(x0, Y)`, realizes every size up to its total. -/
theorem hasBilevelSize_of_le_family {ι : Type*} (G : SimpleGraph V) (s : Finset ι)
    (A B : ι → Finset V) (X0 Y : Finset V)
    (hadj : ∀ i ∈ s, ∀ u ∈ A i, ∀ v ∈ B i, G.Adj u v)
    (hdisj : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (A i ∪ B i) (A j ∪ B j))
    (hX : X0.card ≤ 1)
    (hXY : ∀ u ∈ X0, ∀ v ∈ Y, G.Adj u v)
    (hres : ∀ i ∈ s, Disjoint (A i ∪ B i) (X0 ∪ Y))
    (hXne : Y.Nonempty → X0.Nonempty)
    (hsmall : ∀ i ∈ s, (A i).card * (B i).card ≤ Y.card + 1 ∨ (A i).card ≤ 1)
    {k : ℕ} (hk : k ≤ (∑ i ∈ s, (A i).card * (B i).card) + Y.card) :
    HasBilevelSize G k := by
  classical
  obtain ⟨A', B', hA, hB, n, hn, hsum⟩ := exists_subfamily A B Y.card s hsmall k hk
  obtain ⟨Y', hY', hYc⟩ := exists_subset_card_eq hn
  have hXc : n = X0.card * Y'.card := by
    rcases Y.eq_empty_or_nonempty with h | h
    · subst h
      simp at hn
      subst hn
      simp at hYc
      simp [hYc]
    · have : X0.card = 1 := le_antisymm hX (card_pos.2 (hXne h))
      rw [this, one_mul, hYc]
  let A'' : Option ι → Finset V := fun o => o.elim X0 A'
  let B'' : Option ι → Finset V := fun o => o.elim Y' B'
  have hsum' : ∑ o ∈ insertNone s, (A'' o).card * (B'' o).card = k := by
    rw [sum_insertNone]
    simp only [A'', B'', Option.elim_none, Option.elim_some]
    omega
  rw [← hsum']
  have hsub : ∀ i, A' i ∪ B' i ⊆ A i ∪ B i := fun i => union_subset_union (hA i) (hB i)
  have hsub0 : X0 ∪ Y' ⊆ X0 ∪ Y := union_subset_union Subset.rfl hY'
  refine hasBilevelSize_of_family G _ A'' B'' ?_ ?_
  · rintro (_ | i) hi u hu v hv
    · exact hXY u hu v (hY' hv)
    · exact hadj i (by simpa using hi) u (hA i hu) v (hB i hv)
  · rintro (_ | i) hi (_ | j) hj hne
    · exact absurd rfl hne
    · exact (hres j (by simpa using hj)).symm.mono hsub0 (hsub j)
    · exact (hres i (by simpa using hi)).mono (hsub i) hsub0
    · exact (hdisj i (by simpa using hi) j (by simpa using hj)
        (fun h => hne (by rw [h]))).mono (hsub i) (hsub j)

/-- Packings transfer along injective graph homomorphisms. -/
theorem HasBilevelSize.map {G : SimpleGraph V} {H : SimpleGraph W} (f : G →g H)
    (hf : Function.Injective f) {k : ℕ} (h : HasBilevelSize G k) : HasBilevelSize H k := by
  classical
  obtain ⟨r, P, hd, ha, hs⟩ := h
  refine ⟨r, fun p => (P p).map ⟨f, hf⟩, ?_, ?_, ?_⟩
  · intro i j hij
    exact (disjoint_map _).2 (hd i j hij)
  · intro i u hu v hv
    simp only [mem_map, Function.Embedding.coeFn_mk] at hu hv
    obtain ⟨u', hu', rfl⟩ := hu
    obtain ⟨v', hv', rfl⟩ := hv
    exact f.map_adj (ha i u' hu' v' hv')
  · simpa using hs

/-- **Star forest.** Without isolated vertices every size up to half the number of
vertices is attained. -/
theorem hasBilevelSize_of_two_mul_le [Fintype V] (G : SimpleGraph V)
    (hiso : ∀ v, ∃ u, G.Adj v u) {k : ℕ} (hk : 2 * k ≤ Fintype.card V) :
    HasBilevelSize G k := by
  classical
  let covers : Finset (Sym2 V) → Prop := fun F => ∀ v, ∃ e ∈ F, v ∈ e
  have hex : (G.edgeFinset.powerset.filter covers).Nonempty := by
    refine ⟨G.edgeFinset, mem_filter.2 ⟨mem_powerset_self _, fun v => ?_⟩⟩
    obtain ⟨u, hu⟩ := hiso v
    exact ⟨s(v, u), by simpa using hu, Sym2.mem_mk_left _ _⟩
  obtain ⟨F, hF, hmin⟩ := exists_min_image _ card hex
  rw [mem_filter, mem_powerset] at hF
  obtain ⟨hsub, hcov⟩ := hF
  have hpriv : ∀ e, ∃ v : V, e ∈ F → v ∈ e ∧ ∀ f ∈ F, v ∈ f → f = e := by
    intro e
    by_cases he : e ∈ F
    swap
    · exact ⟨(Quot.out e).1, fun h => absurd h he⟩
    suffices ∃ v ∈ e, ∀ f ∈ F, v ∈ f → f = e by
      obtain ⟨v, hv⟩ := this
      exact ⟨v, fun _ => hv⟩
    by_contra hcon
    push Not at hcon
    have : covers (F.erase e) := by
      intro v
      obtain ⟨f, hf, hvf⟩ := hcov v
      by_cases hfe : f = e
      · obtain ⟨g, hg, hvg, hge⟩ := hcon v (hfe ▸ hvf)
        exact ⟨g, mem_erase.2 ⟨hge, hg⟩, hvg⟩
      · exact ⟨f, mem_erase.2 ⟨hfe, hf⟩, hvf⟩
    have h1 := hmin (F.erase e) (mem_filter.2
      ⟨mem_powerset.2 ((erase_subset _ _).trans hsub), this⟩)
    have h2 := card_erase_lt_of_mem he
    omega
  choose leaf hpr using hpriv
  have hleaf := fun e he => (hpr e he).1
  have hluniq := fun e he => (hpr e he).2
  have hother : ∀ e, ∃ c, e ∈ F → e = s(c, leaf e) := by
    intro e
    by_cases he : e ∈ F
    · obtain ⟨c, hc⟩ := Sym2.mem_iff_exists.1 (hleaf e he)
      exact ⟨c, fun _ => by rw [Sym2.eq_swap]; exact hc⟩
    · exact ⟨leaf e, fun h => absurd h he⟩
  choose center hcenter using hother
  have hadj : ∀ e ∈ F, G.Adj (center e) (leaf e) := by
    intro e he
    have := hsub he
    rw [hcenter e he] at this
    simpa using this
  have hcl : ∀ e ∈ F, ∀ f ∈ F, center e ≠ leaf f := by
    intro e he f hf h
    have hmem : leaf f ∈ e := by
      rw [hcenter e he, ← h]; exact Sym2.mem_mk_left _ _
    have := hluniq f hf e he hmem
    subst this
    exact (hadj e he).ne h
  have hlinj : Set.InjOn leaf F := by
    intro e he f hf h
    exact hluniq f hf e he (h ▸ hleaf e he)
  let A : V → Finset V := fun x => if ∃ e ∈ F, center e = x then {x} else ∅
  let B : V → Finset V := fun x => (F.filter fun e => center e = x).image leaf
  have hsize : ∀ x, (A x).card * (B x).card = (F.filter fun e => center e = x).card := by
    intro x
    have hc : (B x).card = (F.filter fun e => center e = x).card :=
      card_image_of_injOn (hlinj.mono (filter_subset _ _))
    by_cases h : ∃ e ∈ F, center e = x
    · simp only [A, ite_eq_left h, card_singleton, one_mul, hc]
    · have : F.filter (fun e => center e = x) = ∅ :=
        filter_eq_empty_iff.2 fun e he hc => h ⟨e, he, hc⟩
      simp [A, h, this]
  have htot : ∑ x, (A x).card * (B x).card = F.card := by
    simp_rw [hsize]
    exact (card_eq_sum_card_fiberwise (f := center) (t := univ) (fun _ _ => mem_univ _)).symm
  have hhalf : Fintype.card V ≤ 2 * F.card := by
    have h1 : (univ : Finset V) ⊆ F.biUnion fun e => {center e, leaf e} := by
      intro v _
      obtain ⟨e, he, hve⟩ := hcov v
      rw [mem_biUnion]
      refine ⟨e, he, ?_⟩
      rw [hcenter e he, Sym2.mem_iff] at hve
      simpa using hve
    have h2 := (card_le_card h1).trans (card_biUnion_le_card_mul F _ 2 fun e _ => card_le_two)
    rw [card_univ] at h2
    omega
  have hmemA : ∀ x u, u ∈ A x → u = x ∧ ∃ e ∈ F, center e = x := by
    intro x u hu
    by_cases h : ∃ e ∈ F, center e = x
    · simp only [A, ite_eq_left h, mem_singleton] at hu
      exact ⟨hu, h⟩
    · simp [A, h] at hu
  have hmemB : ∀ x u, u ∈ B x → ∃ e ∈ F, center e = x ∧ leaf e = u := by
    intro x u hu
    simp only [B, mem_image, mem_filter] at hu
    obtain ⟨e, ⟨he, hc⟩, hl⟩ := hu
    exact ⟨e, he, hc, hl⟩
  refine hasBilevelSize_of_le_family G univ A B ∅ ∅ ?_ ?_ (by simp) (by simp) (by simp)
    (by simp) ?_ (by rw [htot]; simp; omega)
  · intro x _ u hu v hv
    obtain ⟨rfl, -⟩ := hmemA x u hu
    obtain ⟨e, he, hc, rfl⟩ := hmemB _ v hv
    exact hc ▸ hadj e he
  · intro x _ y _ hxy
    rw [Finset.disjoint_left]
    intro u hu hu'
    rw [mem_union] at hu hu'
    rcases hu with hu | hu <;> rcases hu' with hu' | hu'
    · exact hxy ((hmemA x u hu).1.symm.trans (hmemA y u hu').1)
    · obtain ⟨rfl, e, he, hc⟩ := hmemA x u hu
      obtain ⟨f, hf, -, hl⟩ := hmemB y u hu'
      exact hcl e he f hf (hc.trans hl.symm)
    · obtain ⟨rfl, e, he, hc⟩ := hmemA y u hu'
      obtain ⟨f, hf, -, hl⟩ := hmemB x u hu
      exact hcl e he f hf (hc.trans hl.symm)
    · obtain ⟨e, he, hc, hl⟩ := hmemB x u hu
      obtain ⟨f, hf, hc', hl'⟩ := hmemB y u hu'
      have := hlinj he hf (hl.trans hl'.symm)
      subst this
      exact hxy (hc.symm.trans hc')
  · intro x _
    right
    dsimp only [A]
    split <;> simp

/-! ### Counting adjacent pairs -/

section Count

variable (G : SimpleGraph V)

theorem adjCount_le (A B : Finset V) : adjCount G A B ≤ A.card * B.card := by
  unfold adjCount
  have := sum_le_card_nsmul A (fun a => (B.filter (G.Adj a)).card) B.card
    (fun a _ => card_filter_le _ _)
  simpa using this

theorem adjCount_comm (A B : Finset V) : adjCount G A B = adjCount G B A := by
  unfold adjCount
  simp only [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  simp [G.adj_comm]

theorem adjCount_biUnion_left {ι : Type*} (s : Finset ι) (A : ι → Finset V) (B : Finset V)
    (h : (s : Set ι).PairwiseDisjoint A) :
    adjCount G (s.biUnion A) B = ∑ i ∈ s, adjCount G (A i) B :=
  sum_biUnion h

theorem adjCount_biUnion_right {ι : Type*} (s : Finset ι) (A : ι → Finset V) (B : Finset V)
    (h : (s : Set ι).PairwiseDisjoint A) :
    adjCount G B (s.biUnion A) = ∑ i ∈ s, adjCount G B (A i) := by
  rw [adjCount_comm, adjCount_biUnion_left G s A B h]
  exact sum_congr rfl fun i _ => adjCount_comm _ _ _

theorem adjCount_union_left {A A' : Finset V} (B : Finset V) (h : Disjoint A A') :
    adjCount G (A ∪ A') B = adjCount G A B + adjCount G A' B :=
  sum_union h

theorem adjCount_union_right {A A' : Finset V} (B : Finset V) (h : Disjoint A A') :
    adjCount G B (A ∪ A') = adjCount G B A + adjCount G B A' := by
  rw [adjCount_comm, adjCount_union_left G B h, adjCount_comm G A, adjCount_comm G A']

theorem adjCount_mono {A A' B B' : Finset V} (hA : A ⊆ A') (hB : B ⊆ B') :
    adjCount G A B ≤ adjCount G A' B' :=
  (sum_le_sum fun _ _ => card_le_card (filter_subset_filter _ hB)).trans
    (sum_le_sum_of_subset hA)

theorem adjCount_univ [Fintype V] :
    adjCount G univ univ = 2 * G.edgeFinset.card := by
  unfold adjCount
  rw [← G.sum_degrees_eq_twice_card_edges]
  refine sum_congr rfl fun a _ => ?_
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  congr 1
  ext b; simp

/-- A reserve star of `t` edges exists when `n t ≤ 2m`. -/
theorem exists_star [Fintype V] [Nonempty V] {t : ℕ}
    (h : Fintype.card V * t ≤ 2 * G.edgeFinset.card) :
    ∃ (x : V) (Y : Finset V), Y.card = t ∧ ∀ y ∈ Y, G.Adj x y := by
  have hx : ∃ x, t ≤ (univ.filter (G.Adj x)).card := by
    by_contra hcon
    push Not at hcon
    have h1 : adjCount G univ univ < ∑ _x : V, t :=
      sum_lt_sum_of_nonempty univ_nonempty fun x _ => hcon x
    rw [adjCount_univ, sum_const, smul_eq_mul, card_univ] at h1
    omega
  obtain ⟨x, hx⟩ := hx
  obtain ⟨Y, hY, hYc⟩ := exists_subset_card_eq hx
  exact ⟨x, Y, hYc, fun y hy => (mem_filter.1 (hY hy)).2⟩

/-- **Sampling bound** (inequality (1)), from the mean.  If a uniform `t`-subset of `B` has on
average at most `L` common neighbours in `A`, then the density between `A` and `B` is at most
`(L/|A|)^(1/t) + (t-1)/|B|`. -/
theorem adjCount_le_sampling_mean (A B : Finset V) (t : ℕ) (L : ℝ) (ht : 1 ≤ t)
    (htB : t ≤ B.card) (hA : A.Nonempty)
    (hub : ∑ a ∈ A, (((B.filter (G.Adj a)).card.choose t : ℕ) : ℝ) ≤ B.card.choose t * L) :
    (adjCount G A B : ℝ) ≤
      ((L / A.card) ^ ((t : ℝ)⁻¹) + ((t : ℝ) - 1) / B.card) * (A.card * B.card) := by
  classical
  set n := B.card with hn
  have hn0 : (0 : ℝ) < n := by
    have : 0 < n := by omega
    exact_mod_cast this
  have ha0 : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  let deg : V → ℕ := fun a => (B.filter (G.Adj a)).card
  replace hub : ∑ a ∈ A, ((deg a).choose t : ℝ) ≤ n.choose t * L := hub
  let y : V → ℝ := fun a => ((deg a + 1 - t : ℕ) : ℝ) / n
  have hy0 : ∀ a, 0 ≤ y a := fun a => by positivity
  have hpt : ∀ a, (n.choose t : ℝ) * (y a) ^ t ≤ ((deg a).choose t : ℝ) := by
    intro a
    have h1 : n.choose t * (deg a + 1 - t) ^ t ≤ (deg a).choose t * n ^ t := by
      have e1 := Nat.pow_sub_le_descFactorial (deg a) t
      have e2 := Nat.descFactorial_le_pow n t
      rw [Nat.descFactorial_eq_factorial_mul_choose] at e1 e2
      have h3 : t.factorial * (n.choose t * (deg a + 1 - t) ^ t)
          ≤ t.factorial * ((deg a).choose t * n ^ t) := by
        calc t.factorial * (n.choose t * (deg a + 1 - t) ^ t)
            = (t.factorial * n.choose t) * (deg a + 1 - t) ^ t := by ring
          _ ≤ n ^ t * (t.factorial * (deg a).choose t) := Nat.mul_le_mul e2 e1
          _ = t.factorial * ((deg a).choose t * n ^ t) := by ring
      exact Nat.le_of_mul_le_mul_left h3 t.factorial_pos
    simp only [y, div_pow]
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]
    exact_mod_cast h1
  have hch : (0 : ℝ) < n.choose t := by exact_mod_cast Nat.choose_pos htB
  have hpow : ∑ a ∈ A, (y a) ^ t ≤ L := by
    have h1 : (n.choose t : ℝ) * ∑ a ∈ A, (y a) ^ t ≤ n.choose t * L := by
      rw [mul_sum]
      exact (sum_le_sum fun a _ => hpt a).trans hub
    exact le_of_mul_le_mul_left h1 hch
  have hmean : (∑ a ∈ A, y a) / A.card ≤ (L / A.card) ^ ((t : ℝ)⁻¹) := by
    have h1 := Real.pow_arith_mean_le_arith_mean_pow A (fun _ => (A.card : ℝ)⁻¹) y
      (fun _ _ => by positivity)
      (by rw [sum_const, nsmul_eq_mul, mul_inv_cancel₀ ha0.ne'])
      (fun a _ => hy0 a) t
    rw [← mul_sum, ← mul_sum, inv_mul_eq_div, inv_mul_eq_div] at h1
    have h2 : ((∑ a ∈ A, y a) / A.card) ^ t ≤ L / A.card :=
      h1.trans (div_le_div_of_nonneg_right hpow ha0.le)
    have h3 : 0 ≤ (∑ a ∈ A, y a) / A.card :=
      div_nonneg (sum_nonneg fun a _ => hy0 a) ha0.le
    have h4 := Real.rpow_le_rpow (pow_nonneg h3 t) h2 (inv_nonneg.2 (Nat.cast_nonneg t))
    rwa [Real.pow_rpow_inv_natCast h3 (by omega)] at h4
  have hdeg : ∀ a ∈ A, (deg a : ℝ) ≤ n * y a + ((t : ℝ) - 1) := by
    intro a _
    have h1 : deg a + 1 ≤ (deg a + 1 - t) + t := by omega
    have h2 : (deg a : ℝ) + 1 ≤ ((deg a + 1 - t : ℕ) : ℝ) + t := by exact_mod_cast h1
    simp only [y]
    rw [mul_div_cancel₀ _ hn0.ne']
    linarith
  have hsum := sum_le_sum hdeg
  rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul] at hsum
  have hc : (adjCount G A B : ℝ) = ∑ a ∈ A, (deg a : ℝ) := by
    simp [adjCount, deg]
  rw [hc]
  rw [div_le_iff₀ ha0] at hmean
  calc ∑ a ∈ A, (deg a : ℝ) ≤ n * ∑ a ∈ A, y a + A.card * ((t : ℝ) - 1) := hsum
    _ ≤ n * ((L / A.card) ^ ((t : ℝ)⁻¹) * A.card) + A.card * ((t : ℝ) - 1) := by
        gcongr
    _ = ((L / A.card) ^ ((t : ℝ)⁻¹) + ((t : ℝ) - 1) / n) * (A.card * n) := by
        field_simp

/-- **Sampling bound** (inequality (1)). If every `t`-subset of `B` has at most `L` common
neighbours in `A`, then the density between `A` and `B` is at most
`(L/|A|)^(1/t) + (t-1)/|B|`. -/
theorem adjCount_le_sampling (A B : Finset V) (t : ℕ) (L : ℝ) (ht : 1 ≤ t) (htB : t ≤ B.card)
    (hA : A.Nonempty)
    (hcom : ∀ S ⊆ B, S.card = t → ((A.filter fun a => ∀ s ∈ S, G.Adj a s).card : ℝ) ≤ L) :
    (adjCount G A B : ℝ) ≤
      ((L / A.card) ^ ((t : ℝ)⁻¹) + ((t : ℝ) - 1) / B.card) * (A.card * B.card) := by
  classical
  refine adjCount_le_sampling_mean G A B t L ht htB hA ?_
  set n := B.card with hn
  let deg : V → ℕ := fun a => (B.filter (G.Adj a)).card
  change ∑ a ∈ A, ((deg a).choose t : ℝ) ≤ n.choose t * L
  -- double count
  have hdc : ∑ a ∈ A, (deg a).choose t
      = ∑ S ∈ B.powersetCard t, (A.filter fun a => ∀ s ∈ S, G.Adj a s).card := by
    have h1 : ∀ a, (deg a).choose t
        = ((B.powersetCard t).filter fun S => ∀ s ∈ S, G.Adj a s).card := by
      intro a
      rw [← card_powersetCard]
      congr 1
      ext S
      simp only [mem_powersetCard, mem_filter]
      constructor
      · rintro ⟨h, hc⟩
        exact ⟨⟨h.trans (filter_subset _ _), hc⟩, fun s hs => (mem_filter.1 (h hs)).2⟩
      · rintro ⟨⟨h, hc⟩, hadj⟩
        exact ⟨fun s hs => mem_filter.2 ⟨h hs, hadj s hs⟩, hc⟩
    simp_rw [h1, card_filter]
    exact sum_comm
  have : ∑ a ∈ A, ((deg a).choose t : ℝ)
      = ∑ S ∈ B.powersetCard t, ((A.filter fun a => ∀ s ∈ S, G.Adj a s).card : ℝ) := by
    exact_mod_cast hdc
  rw [this]
  refine (sum_le_card_nsmul _ _ L fun S hS => ?_).trans_eq ?_
  · rw [mem_powersetCard] at hS
    exact hcom S hS.1 hS.2
  · rw [card_powersetCard, nsmul_eq_mul]

end Count

/-- Deleting the isolated vertices keeps every edge. -/
theorem card_edgeSet_induce_nonisolated (G : SimpleGraph V) :
    Nat.card (G.induce {v | ∃ u, G.Adj v u}).edgeSet = Nat.card G.edgeSet := by
  set W : Set V := {v | ∃ u, G.Adj v u} with hW
  have h1 : G.edgeSet = (Sym2.map (Subtype.val : W → V)) '' (G.induce W).edgeSet := by
    ext e
    induction e using Sym2.ind with
    | _ a b =>
      constructor
      · intro hab
        rw [SimpleGraph.mem_edgeSet] at hab
        exact ⟨s(⟨a, b, hab⟩, ⟨b, a, hab.symm⟩), hab, rfl⟩
      · rintro ⟨e, he, heq⟩
        induction e using Sym2.ind with
        | _ x y =>
          rw [Sym2.map_mk] at heq
          rw [← heq]
          exact he
  rw [h1, Nat.card_image_of_injective (Sym2.map.injective Subtype.val_injective)]

end ErdosMoserBilevelSubgraphs
