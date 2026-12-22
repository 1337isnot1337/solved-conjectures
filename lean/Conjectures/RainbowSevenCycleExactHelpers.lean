import Conjectures.RainbowSevenCycleDefs
import Conjectures.RainbowSevenCycleCombinatorics
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Counting, edit-distance, and cycle-building helpers for the exact odd-cycle threshold

Provides:
1. Induced, missing, and crossing subgraphs (`completeOn`, `inducedOn`, `missingOn`, `crossOn`),
   their degree formulas, double-counting identities (`sum_edgeFinset_add_nat`,
   `sum_edgeFinset_add_real`), overlap bound (11), and exact edit-distance identities including
   vertex-move minimality and equation (2) (`edge_count_removal_identity`).
2. Path concatenation/reversal and dense-core path builders (`exists_simple_path_between_strong`,
   `exists_simple_path_strong_to_core`).
3. All cycle compatibility lemmas used in `EXACT.md` §§2–6:
   - `compatible_of_dense_core`
   - `compatible_family_of_core_and_strong` (§3 compatibility of `F_A, F_B`)
   - `label_implication_five` (§4 implication (5))
   - `cycle_test_endpoint`, `cycle_test_crossing`, `cycle_test_active` (§5 cycle tests)
   - `compatible_across_cut_with_crossing` (§6 crossing-edge killer).
-/

namespace RainbowSevenCycle

open Finset
open scoped Classical

/-! ## 1. Induced, missing, and crossing graph counting primitives -/

section GraphCounting

variable {V : Type*} [Fintype V]

/-- Complete graph on vertex subset `S`. -/
def completeOn (S : Finset V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ u ∈ S ∧ v ∈ S
  symm := ⟨fun _ _ ⟨hne, hu, hv⟩ => ⟨hne.symm, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

/-- Subgraph of `G` induced on `S` (retaining only edges with both ends in `S`). -/
def inducedOn (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ u ∈ S ∧ v ∈ S
  symm := ⟨fun _ _ ⟨h, hu, hv⟩ => ⟨h.symm, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h.ne rfl⟩

/-- Graph of missing pairs of `G` inside `S`. -/
def missingOn (G : SimpleGraph V) (S : Finset V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ u ∈ S ∧ v ∈ S ∧ ¬ G.Adj u v
  symm := ⟨fun _ _ ⟨hne, hu, hv, hna⟩ => ⟨hne.symm, hv, hu, fun h => hna h.symm⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

/-- Bipartite crossing subgraph of `G` between `A` and `B`. -/
def crossOn (G : SimpleGraph V) (A B : Finset V) : SimpleGraph V where
  Adj u v := G.Adj u v ∧ ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A))
  symm := ⟨fun _ _ ⟨h, hAB⟩ =>
    ⟨h.symm, hAB.elim (fun ⟨ha, hb⟩ => Or.inr ⟨hb, ha⟩) (fun ⟨hb, ha⟩ => Or.inl ⟨ha, hb⟩)⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h.ne rfl⟩

/-- Simple graph formed from any set of undirected edges (ignoring diagonal elements). -/
def graphOfEdges (E : Finset (Sym2 V)) : SimpleGraph V where
  Adj u v := u ≠ v ∧ s(u, v) ∈ E
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, by rwa [Sym2.eq_swap]⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

-- Clean membership lemmas avoiding `Fintype` instance mismatch when unfolding custom graphs
@[simp] lemma mem_completeOn_edgeFinset (S : Finset V) (u v : V) :
    s(u, v) ∈ (completeOn S).edgeFinset ↔ u ≠ v ∧ u ∈ S ∧ v ∈ S := by
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; rfl

@[simp] lemma mem_completeOn_neighborFinset (S : Finset V) (u v : V) :
    v ∈ (completeOn S).neighborFinset u ↔ u ≠ v ∧ u ∈ S ∧ v ∈ S := by
  rw [SimpleGraph.mem_neighborFinset]; rfl

@[simp] lemma mem_inducedOn_edgeFinset (G : SimpleGraph V) (S : Finset V) (u v : V) :
    s(u, v) ∈ (inducedOn G S).edgeFinset ↔ G.Adj u v ∧ u ∈ S ∧ v ∈ S := by
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; rfl

@[simp] lemma mem_inducedOn_neighborFinset (G : SimpleGraph V) (S : Finset V) (u v : V) :
    v ∈ (inducedOn G S).neighborFinset u ↔ G.Adj u v ∧ u ∈ S ∧ v ∈ S := by
  rw [SimpleGraph.mem_neighborFinset]; rfl

@[simp] lemma mem_missingOn_edgeFinset (G : SimpleGraph V) (S : Finset V) (u v : V) :
    s(u, v) ∈ (missingOn G S).edgeFinset ↔ u ≠ v ∧ u ∈ S ∧ v ∈ S ∧ ¬ G.Adj u v := by
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; rfl

@[simp] lemma mem_missingOn_neighborFinset (G : SimpleGraph V) (S : Finset V) (u v : V) :
    v ∈ (missingOn G S).neighborFinset u ↔ u ≠ v ∧ u ∈ S ∧ v ∈ S ∧ ¬ G.Adj u v := by
  rw [SimpleGraph.mem_neighborFinset]; rfl

@[simp] lemma mem_crossOn_edgeFinset (G : SimpleGraph V) (A B : Finset V) (u v : V) :
    s(u, v) ∈ (crossOn G A B).edgeFinset ↔ G.Adj u v ∧ ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) := by
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; rfl

@[simp] lemma mem_crossOn_neighborFinset (G : SimpleGraph V) (A B : Finset V) (u v : V) :
    v ∈ (crossOn G A B).neighborFinset u ↔ G.Adj u v ∧ ((u ∈ A ∧ v ∈ B) ∨ (u ∈ B ∧ v ∈ A)) := by
  rw [SimpleGraph.mem_neighborFinset]; rfl

@[simp] lemma mem_twoCliqueGraph_edgeFinset (A : Finset V) (u v : V) :
    s(u, v) ∈ (twoCliqueGraph A).edgeFinset ↔ u ≠ v ∧ ((u ∈ A ∧ v ∈ A) ∨ (u ∉ A ∧ v ∉ A)) := by
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; rfl

@[simp] lemma mem_graphOfEdges_edgeFinset (E : Finset (Sym2 V)) (u v : V) :
    s(u, v) ∈ (graphOfEdges E).edgeFinset ↔ u ≠ v ∧ s(u, v) ∈ E := by
  rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]; rfl

lemma graphOfEdges_edgeFinset {E : Finset (Sym2 V)}
    (hnd : ∀ e ∈ E, ¬ e.IsDiag) :
    (graphOfEdges E).edgeFinset = E := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
      rw [mem_graphOfEdges_edgeFinset]
      exact ⟨fun h => h.2, fun h => ⟨fun heq => hnd _ h (by subst heq; simp), h⟩⟩

omit [Fintype V] in
/-- Number of vertices in `S \ {v}` not adjacent to `v` in `G`. -/
noncomputable def missingDeg [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (v : V) : ℕ :=
  ((S.erase v).filter (fun u => ¬ G.Adj v u)).card

lemma completeOn_degree (S : Finset V) (v : V) :
    (completeOn S).degree v = if v ∈ S then S.card - 1 else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hv : v ∈ S
  · simp only [hv, ↓reduceIte]
    have hnb : (completeOn S).neighborFinset v = S.erase v := by
      ext u
      rw [mem_completeOn_neighborFinset, Finset.mem_erase]
      exact ⟨fun ⟨hne, _, hu⟩ => ⟨hne.symm, hu⟩, fun ⟨hne, hu⟩ => ⟨hne.symm, hv, hu⟩⟩
    rw [hnb, Finset.card_erase_of_mem hv]
  · simp only [hv, ↓reduceIte]
    have hnb : (completeOn S).neighborFinset v = ∅ := by
      ext u
      rw [mem_completeOn_neighborFinset]
      simp [hv]
    rw [hnb, Finset.card_empty]

lemma completeOn_card_edgeFinset (S : Finset V) :
    (completeOn S).edgeFinset.card = S.card.choose 2 := by
  have hshake := (completeOn S).sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : V, (completeOn S).degree v = S.card * (S.card - 1) := by
    simp_rw [completeOn_degree]
    rw [← Finset.sum_filter]
    have hf : Finset.univ.filter (fun v : V => v ∈ S) = S := by ext x; simp
    rw [hf, Finset.sum_const, smul_eq_mul]
  have h2ch : 2 * S.card.choose 2 = S.card * (S.card - 1) := by
    rw [Nat.choose_two_right]
    rcases Nat.even_mul_pred_self S.card with ⟨r, hr⟩
    omega
  omega

/-- Any finite graph `G` with at least `e` edges contains a spanning subgraph `H ≤ G`
with exactly `e` edges. -/
lemma exists_spanning_subgraph_of_card_le (G : SimpleGraph V)
    {e : ℕ} (he : e ≤ G.edgeFinset.card) :
    ∃ H : SimpleGraph V, H ≤ G ∧ H.edgeFinset.card = e := by
  obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq he
  refine ⟨graphOfEdges S, fun u v huv => SimpleGraph.mem_edgeFinset.mp (hSsub huv.2), ?_⟩
  have hnd : ∀ x ∈ S, ¬ x.IsDiag := fun x hx => by
    induction x using Sym2.ind with | _ u v =>
      have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp (hSsub hx)
      simp [hadj.ne]
  have hEq : (graphOfEdges S).edgeFinset = S := graphOfEdges_edgeFinset hnd
  rw [← hScard]
  exact congrArg Finset.card (by
    ext x; induction x using Sym2.ind with | _ u v =>
      rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
      change (u ≠ v ∧ s(u, v) ∈ S) ↔ s(u, v) ∈ S
      exact ⟨fun h => h.2, fun h => ⟨(SimpleGraph.mem_edgeFinset.mp (hSsub h)).ne, h⟩⟩)

lemma inducedOn_degree (G : SimpleGraph V) (S : Finset V) (v : V) :
    (inducedOn G S).degree v = if v ∈ S then (S.filter (G.Adj v)).card else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hv : v ∈ S
  · simp only [hv, ↓reduceIte]
    have hnb : (inducedOn G S).neighborFinset v = S.filter (G.Adj v) := by
      ext u
      rw [mem_inducedOn_neighborFinset, Finset.mem_filter]
      exact ⟨fun ⟨h, _, hu⟩ => ⟨hu, h⟩, fun ⟨hu, h⟩ => ⟨h, hv, hu⟩⟩
    rw [hnb]
  · simp only [hv, ↓reduceIte]
    have hnb : (inducedOn G S).neighborFinset v = ∅ := by
      ext u
      rw [mem_inducedOn_neighborFinset]
      simp [hv]
    rw [hnb, Finset.card_empty]

lemma missingOn_degree [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (v : V) :
    (missingOn G S).degree v = if v ∈ S then missingDeg G S v else 0 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  by_cases hv : v ∈ S
  · simp only [hv, ↓reduceIte]
    have hnb : (missingOn G S).neighborFinset v = (S.erase v).filter (fun u => ¬ G.Adj v u) := by
      ext u
      rw [mem_missingOn_neighborFinset, Finset.mem_filter, Finset.mem_erase]
      exact ⟨fun ⟨hne, _, hu, hna⟩ => ⟨⟨hne.symm, hu⟩, hna⟩,
        fun ⟨⟨hne, hu⟩, hna⟩ => ⟨hne.symm, hv, hu, hna⟩⟩
    rw [hnb]; rfl
  · simp only [hv, ↓reduceIte]
    have hnb : (missingOn G S).neighborFinset v = ∅ := by
      ext u
      rw [mem_missingOn_neighborFinset]
      simp [hv]
    rw [hnb, Finset.card_empty]

lemma sum_missingDeg [DecidableEq V] (G : SimpleGraph V) (S : Finset V) :
    ∑ v ∈ S, missingDeg G S v = 2 * (missingOn G S).edgeFinset.card := by
  have hshake := (missingOn G S).sum_degrees_eq_twice_card_edges
  have hsum : ∑ v : V, (missingOn G S).degree v = ∑ v ∈ S, missingDeg G S v := by
    simp_rw [missingOn_degree]
    rw [← Finset.sum_filter]
    congr 1; ext x; simp
  omega

private lemma card_filter_add_not {α : Type*} (s : Finset α) (p : α → Prop) :
    (s.filter (fun x => ¬ p x)).card + (s.filter p).card = s.card := by
  have hdisj : Disjoint (s.filter (fun x => ¬ p x)) (s.filter p) := by
    rw [Finset.disjoint_left]; intro x h1 h2
    exact (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hunion : s.filter (fun x => ¬ p x) ∪ s.filter p = s := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

omit [Fintype V] in
lemma missingDeg_add_deg_eq [DecidableEq V] (G : SimpleGraph V) (S : Finset V) {v : V} (hv : v ∈ S) :
    missingDeg G S v + (S.filter (G.Adj v)).card + 1 = S.card := by
  have hfilt : S.filter (G.Adj v) = (S.erase v).filter (G.Adj v) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨hu, hadj⟩ => ⟨⟨hadj.ne.symm, hu⟩, hadj⟩, fun ⟨⟨_, hu⟩, hadj⟩ => ⟨hu, hadj⟩⟩
  rw [missingDeg, hfilt]
  have hpart := card_filter_add_not (S.erase v) (G.Adj v)
  have herase : (S.erase v).card + 1 = S.card := by
    have hpos : 0 < S.card := Finset.card_pos.mpr ⟨v, hv⟩
    rw [Finset.card_erase_of_mem hv]; omega
  omega

omit [Fintype V] in
lemma missingDeg_mono [DecidableEq V] (G : SimpleGraph V) {S T : Finset V} (hST : S ⊆ T) (v : V) :
    missingDeg G S v ≤ missingDeg G T v := by
  apply Finset.card_le_card
  intro u hu
  simp only [Finset.mem_filter, Finset.mem_erase] at hu ⊢
  exact ⟨⟨hu.1.1, hST hu.1.2⟩, hu.2⟩

lemma missingOn_card_add_inducedOn (G : SimpleGraph V) (S : Finset V) :
    (missingOn G S).edgeFinset.card + (inducedOn G S).edgeFinset.card = S.card.choose 2 := by
  rw [← completeOn_card_edgeFinset S]
  have hdisj : Disjoint (missingOn G S).edgeFinset (inducedOn G S).edgeFinset := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    induction e using Sym2.ind with
    | _ u v =>
        rw [mem_missingOn_edgeFinset] at h1
        rw [mem_inducedOn_edgeFinset] at h2
        exact h1.2.2.2 h2.1
  have hunion : (missingOn G S).edgeFinset ∪ (inducedOn G S).edgeFinset =
      (completeOn S).edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
        rw [Finset.mem_union, mem_missingOn_edgeFinset, mem_inducedOn_edgeFinset,
          mem_completeOn_edgeFinset]
        by_cases hadj : G.Adj u v
        · exact ⟨fun h => h.elim (fun h1 => absurd hadj h1.2.2.2)
            (fun h2 => ⟨hadj.ne, h2.2.1, h2.2.2⟩), fun ⟨_, hu, hv⟩ => Or.inr ⟨hadj, hu, hv⟩⟩
        · exact ⟨fun h => h.elim (fun h1 => ⟨h1.1, h1.2.1, h1.2.2.1⟩)
            (fun h2 => absurd h2.1 hadj), fun ⟨hne, hu, hv⟩ => Or.inl ⟨hne, hu, hv, hadj⟩⟩
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

lemma crossOn_degree_left (G : SimpleGraph V) {A B : Finset V} (hAB : Disjoint A B)
    {a : V} (ha : a ∈ A) :
    (crossOn G A B).degree a = (B.filter (G.Adj a)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have haB : a ∉ B := Finset.disjoint_left.mp hAB ha
  have hnb : (crossOn G A B).neighborFinset a = B.filter (G.Adj a) := by
    ext b
    rw [mem_crossOn_neighborFinset, Finset.mem_filter]
    exact ⟨fun ⟨hadj, h⟩ => ⟨h.elim (fun h1 => h1.2) (fun h2 => absurd h2.1 haB), hadj⟩,
      fun ⟨hb, hadj⟩ => ⟨hadj, Or.inl ⟨ha, hb⟩⟩⟩
  rw [hnb]

lemma crossOn_degree_right (G : SimpleGraph V) {A B : Finset V} (hAB : Disjoint A B)
    {b : V} (hb : b ∈ B) :
    (crossOn G A B).degree b = (A.filter (G.Adj b)).card := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  have hbA : b ∉ A := Finset.disjoint_right.mp hAB hb
  have hnb : (crossOn G A B).neighborFinset b = A.filter (G.Adj b) := by
    ext a
    rw [mem_crossOn_neighborFinset, Finset.mem_filter]
    exact ⟨fun ⟨hadj, h⟩ => ⟨h.elim (fun h1 => absurd h1.1 hbA) (fun h2 => h2.2), hadj⟩,
      fun ⟨ha, hadj⟩ => ⟨hadj, Or.inr ⟨hb, ha⟩⟩⟩
  rw [hnb]

lemma sum_crossDeg_left (G : SimpleGraph V) {A B : Finset V} (hAB : Disjoint A B) :
    ∑ a ∈ A, (B.filter (G.Adj a)).card = (crossOn G A B).edgeFinset.card := by
  let P : Finset (V × V) := (A ×ˢ B).filter (fun p => G.Adj p.1 p.2)
  have hPcard : P.card = ∑ a ∈ A, (B.filter (G.Adj a)).card := by
    have hbij : P = A.biUnion (fun a => (B.filter (G.Adj a)).image (fun b => (a, b))) := by
      ext ⟨a, b⟩
      simp only [P, Finset.mem_filter, Finset.mem_product, Finset.mem_biUnion, Finset.mem_image]
      constructor
      · rintro ⟨⟨ha, hb⟩, hadj⟩; exact ⟨a, ha, b, ⟨hb, hadj⟩, rfl⟩
      · rintro ⟨a', ha', b', ⟨hb', hadj⟩, heq⟩
        cases heq; exact ⟨⟨ha', hb'⟩, hadj⟩
    rw [hbij, Finset.card_biUnion]
    · apply Finset.sum_congr rfl; intro a _
      exact Finset.card_image_of_injective _ (fun b₁ b₂ h => by simpa using h)
    · intro a₁ _ a₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]; intro p h1 h2
      rcases Finset.mem_image.mp h1 with ⟨b₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨b₂, _, heq⟩
      exact hne (congrArg Prod.fst heq).symm
  let mkE : V × V → Sym2 V := fun p => s(p.1, p.2)
  have himg : P.image mkE = (crossOn G A B).edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
        rw [mem_crossOn_edgeFinset]
        simp only [Finset.mem_image, P, Finset.mem_filter, Finset.mem_product, mkE]
        constructor
        · rintro ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hadj⟩, heq⟩
          rw [Sym2.eq_iff] at heq
          rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨hadj, Or.inl ⟨ha, hb⟩⟩
          · exact ⟨hadj.symm, Or.inr ⟨hb, ha⟩⟩
        · rintro ⟨hadj, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
          · exact ⟨(u, v), ⟨⟨hu, hv⟩, hadj⟩, rfl⟩
          · exact ⟨(v, u), ⟨⟨hv, hu⟩, hadj.symm⟩, Sym2.eq_swap⟩
  have hinj : Set.InjOn mkE (P : Set (V × V)) := by
    rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
    simp only [Finset.mem_coe, P, Finset.mem_filter, Finset.mem_product] at h1 h2
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd h2.1.2 (Finset.disjoint_left.mp hAB h1.1.1)
  rw [← hPcard, ← himg, Finset.card_image_of_injOn hinj]

lemma sum_crossDeg_right (G : SimpleGraph V) {A B : Finset V} (hAB : Disjoint A B) :
    ∑ b ∈ B, (A.filter (G.Adj b)).card = (crossOn G A B).edgeFinset.card := by
  have hsym : (crossOn G B A).edgeFinset = (crossOn G A B).edgeFinset := by
    ext e; induction e using Sym2.ind with | _ u v =>
      rw [mem_crossOn_edgeFinset, mem_crossOn_edgeFinset]; tauto
  rw [← hsym]
  exact sum_crossDeg_left G hAB.symm

/-- Double counting over edges of any simple graph (`ℕ` version):
`∑_{uv ∈ E(H)} (f u + f v) = ∑_v f v * deg_H v`. -/
lemma sum_edgeFinset_add_nat (H : SimpleGraph V) (f : V → ℕ) :
    ∑ e ∈ H.edgeFinset, Sym2.lift ⟨fun u v => f u + f v, fun _ _ => add_comm _ _⟩ e =
      ∑ v : V, f v * H.degree v := by
  let g : Sym2 V → ℕ := Sym2.lift ⟨fun u v => f u + f v, fun _ _ => add_comm _ _⟩
  let D : Finset (V × V) := Finset.univ.filter (fun p : V × V => H.Adj p.1 p.2)
  have h1 : ∑ p ∈ D, g s(p.1, p.2) = 2 * ∑ e ∈ H.edgeFinset, g e := by
    have hpart : ∑ p ∈ D, g s(p.1, p.2) =
        ∑ e ∈ H.edgeFinset, ∑ p ∈ D.filter (fun p => s(p.1, p.2) = e), g s(p.1, p.2) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : V × V => s(p.1, p.2))]
      intro p hp
      rw [Finset.mem_filter] at hp
      exact SimpleGraph.mem_edgeFinset.mpr hp.2
    rw [hpart, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
        have hadj : H.Adj u v := SimpleGraph.mem_edgeFinset.mp he
        have hfib : D.filter (fun p => s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
          ext ⟨x, y⟩
          simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff,
            Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · exact fun ⟨_, h⟩ => h
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨hadj, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨hadj.symm, Or.inr ⟨rfl, rfl⟩⟩
        rw [hfib]
        have hne : (u, v) ≠ (v, u) := fun h => hadj.ne (congrArg Prod.fst h)
        rw [Finset.sum_pair hne]
        simp only [g, Sym2.lift_mk]; omega
  have h2 : ∑ p ∈ D, g s(p.1, p.2) = 2 * ∑ v : V, f v * H.degree v := by
    have hsplit : ∑ p ∈ D, g s(p.1, p.2) =
        ∑ u : V, ∑ v ∈ H.neighborFinset u, (f u + f v) := by
      have hbi : D = Finset.univ.biUnion (fun u : V => (H.neighborFinset u).image (fun v => (u, v))) := by
        ext ⟨u, v⟩
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_image, SimpleGraph.mem_neighborFinset]
        exact ⟨fun h => ⟨u, v, h, rfl⟩, by rintro ⟨u', v', h, heq⟩; cases heq; exact h⟩
      rw [hbi, Finset.sum_biUnion]
      · apply Finset.sum_congr rfl; intro u _
        rw [Finset.sum_image (fun v₁ _ v₂ _ h => by simpa using h)]
        rfl
      · intro u₁ _ u₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro p h1 h2
        rcases Finset.mem_image.mp h1 with ⟨v₁, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨v₂, _, heq⟩
        exact hne (congrArg Prod.fst heq).symm
    rw [hsplit]
    have hsum1 : ∑ u : V, ∑ _v ∈ H.neighborFinset u, f u = ∑ u : V, f u * H.degree u := by
      apply Finset.sum_congr rfl; intro u _
      rw [Finset.sum_const, smul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree, mul_comm]
    have hsum2 : ∑ u : V, ∑ v ∈ H.neighborFinset u, f v = ∑ u : V, f u * H.degree u := by
      have hrew : ∀ u : V, ∑ v ∈ H.neighborFinset u, f v =
          ∑ v : V, if H.Adj u v then f v else 0 := by
        intro u; rw [← Finset.sum_filter]; congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]
      simp_rw [hrew]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro v _
      have hcomm : ∑ u : V, (if H.Adj u v then f v else 0) =
          ∑ u ∈ H.neighborFinset v, f v := by
        rw [← Finset.sum_filter]; congr 1; ext u
        simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
      rw [hcomm, Finset.sum_const, smul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree, mul_comm]
    simp_rw [Finset.sum_add_distrib]
    omega
  change ∑ e ∈ H.edgeFinset, g e = _
  omega

/-- Double counting over edges of any simple graph (`ℝ` version). -/
lemma sum_edgeFinset_add_real (H : SimpleGraph V) (f : V → ℝ) :
    ∑ e ∈ H.edgeFinset, Sym2.lift ⟨fun u v => f u + f v, fun _ _ => add_comm _ _⟩ e =
      ∑ v : V, f v * (H.degree v : ℝ) := by
  let g : Sym2 V → ℝ := Sym2.lift ⟨fun u v => f u + f v, fun _ _ => add_comm _ _⟩
  let D : Finset (V × V) := Finset.univ.filter (fun p : V × V => H.Adj p.1 p.2)
  have h1 : ∑ p ∈ D, g s(p.1, p.2) = 2 * ∑ e ∈ H.edgeFinset, g e := by
    have hpart : ∑ p ∈ D, g s(p.1, p.2) =
        ∑ e ∈ H.edgeFinset, ∑ p ∈ D.filter (fun p => s(p.1, p.2) = e), g s(p.1, p.2) := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := fun p : V × V => s(p.1, p.2))]
      intro p hp
      rw [Finset.mem_filter] at hp
      exact SimpleGraph.mem_edgeFinset.mpr hp.2
    rw [hpart, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
        have hadj : H.Adj u v := SimpleGraph.mem_edgeFinset.mp he
        have hfib : D.filter (fun p => s(p.1, p.2) = s(u, v)) = {(u, v), (v, u)} := by
          ext ⟨x, y⟩
          simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Sym2.eq_iff,
            Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          constructor
          · exact fun ⟨_, h⟩ => h
          · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact ⟨hadj, Or.inl ⟨rfl, rfl⟩⟩
            · exact ⟨hadj.symm, Or.inr ⟨rfl, rfl⟩⟩
        rw [hfib]
        have hne : (u, v) ≠ (v, u) := fun h => hadj.ne (congrArg Prod.fst h)
        rw [Finset.sum_pair hne]
        simp only [g, Sym2.lift_mk]; ring
  have h2 : ∑ p ∈ D, g s(p.1, p.2) = 2 * ∑ v : V, f v * (H.degree v : ℝ) := by
    have hsplit : ∑ p ∈ D, g s(p.1, p.2) =
        ∑ u : V, ∑ v ∈ H.neighborFinset u, (f u + f v) := by
      have hbi : D = Finset.univ.biUnion (fun u : V => (H.neighborFinset u).image (fun v => (u, v))) := by
        ext ⟨u, v⟩
        simp only [D, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
          Finset.mem_image, SimpleGraph.mem_neighborFinset]
        exact ⟨fun h => ⟨u, v, h, rfl⟩, by rintro ⟨u', v', h, heq⟩; cases heq; exact h⟩
      rw [hbi, Finset.sum_biUnion]
      · apply Finset.sum_congr rfl; intro u _
        rw [Finset.sum_image (fun v₁ _ v₂ _ h => by simpa using h)]
        rfl
      · intro u₁ _ u₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro p h1 h2
        rcases Finset.mem_image.mp h1 with ⟨v₁, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨v₂, _, heq⟩
        exact hne (congrArg Prod.fst heq).symm
    rw [hsplit]
    have hsum1 : ∑ u : V, ∑ _v ∈ H.neighborFinset u, f u = ∑ u : V, f u * (H.degree u : ℝ) := by
      apply Finset.sum_congr rfl; intro u _
      rw [Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree, mul_comm]
    have hsum2 : ∑ u : V, ∑ v ∈ H.neighborFinset u, f v = ∑ u : V, f u * (H.degree u : ℝ) := by
      have hrew : ∀ u : V, ∑ v ∈ H.neighborFinset u, f v =
          ∑ v : V, if H.Adj u v then f v else 0 := by
        intro u; rw [← Finset.sum_filter]; congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]
      simp_rw [hrew]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro v _
      have hcomm : ∑ u : V, (if H.Adj u v then f v else 0) =
          ∑ u ∈ H.neighborFinset v, f v := by
        rw [← Finset.sum_filter]; congr 1; ext u
        simp [SimpleGraph.mem_neighborFinset, SimpleGraph.adj_comm]
      rw [hcomm, Finset.sum_const, nsmul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree, mul_comm]
    simp_rw [Finset.sum_add_distrib]
    linarith
  linarith

/-- Overlap bound (`EXACT.md` (11)): for `Z a ⊆ B.filter (G.Adj a)`,
`∑_{aa' ∈ E(A)} |Z a ∩ Z a'| ≤ ∑_{b ∈ B} choose (|N_A(b)|) 2`. -/
lemma sum_inter_card_le_choose_two (G : SimpleGraph V) (A B : Finset V)
    (Z : V → Finset V) (hZ : ∀ a ∈ A, Z a ⊆ B.filter (G.Adj a)) :
    ∑ e ∈ (inducedOn G A).edgeFinset,
        Sym2.lift ⟨fun u v => (Z u ∩ Z v).card, fun u v => by dsimp only; rw [Finset.inter_comm]⟩ e ≤
      ∑ b ∈ B, ((A.filter (G.Adj b)).card).choose 2 := by
  have hstep : ∀ e ∈ (inducedOn G A).edgeFinset,
      Sym2.lift ⟨fun u v => (Z u ∩ Z v).card, fun u v => by dsimp only; rw [Finset.inter_comm]⟩ e =
      ∑ b ∈ B, if Sym2.lift ⟨fun u v => b ∈ Z u ∧ b ∈ Z v, fun _ _ => propext and_comm⟩ e then 1 else 0 := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
        rw [mem_inducedOn_edgeFinset] at he
        have hboole : ∀ b ∈ B,
            (if Sym2.lift ⟨fun u v => b ∈ Z u ∧ b ∈ Z v, fun _ _ => propext and_comm⟩ s(u, v) then 1 else 0) =
            if b ∈ Z u ∧ b ∈ Z v then 1 else 0 := fun b _ => by
          by_cases h : b ∈ Z u ∧ b ∈ Z v <;> simp [Sym2.lift_mk, h]
        change (Z u ∩ Z v).card =
          ∑ b ∈ B, if Sym2.lift ⟨fun u v => b ∈ Z u ∧ b ∈ Z v, fun _ _ => propext and_comm⟩ s(u, v) then 1 else 0
        rw [Finset.sum_congr rfl hboole, Finset.sum_boole, Nat.cast_id]
        congr 1; ext b
        simp only [Finset.mem_inter, Finset.mem_filter]
        exact ⟨fun ⟨h1, h2⟩ => ⟨(Finset.mem_filter.mp (hZ u he.2.1 h1)).1, h1, h2⟩,
          fun ⟨_, h1, h2⟩ => ⟨h1, h2⟩⟩
  rw [Finset.sum_congr rfl hstep, Finset.sum_comm]
  apply Finset.sum_le_sum
  intro b hb
  rw [Finset.sum_boole, Nat.cast_id]
  have hsub : (inducedOn G A).edgeFinset.filter
      (fun e => Sym2.lift ⟨fun u v => b ∈ Z u ∧ b ∈ Z v, fun _ _ => propext and_comm⟩ e) ⊆
      (completeOn (A.filter (G.Adj b))).edgeFinset := by
    intro e he
    rw [Finset.mem_filter] at he
    induction e using Sym2.ind with
    | _ u v =>
        rw [mem_inducedOn_edgeFinset] at he
        rw [mem_completeOn_edgeFinset]
        simp only [Sym2.lift_mk, Finset.mem_filter] at he ⊢
        have hub : G.Adj u b := (Finset.mem_filter.mp (hZ u he.1.2.1 he.2.1)).2
        have hvb : G.Adj v b := (Finset.mem_filter.mp (hZ v he.1.2.2 he.2.2)).2
        exact ⟨he.1.1.ne, ⟨he.1.2.1, hub.symm⟩, ⟨he.1.2.2, hvb.symm⟩⟩
  exact (Finset.card_le_card hsub).trans (le_of_eq (completeOn_card_edgeFinset _))

/-! ## 2. Edit-distance decomposition, minimality, and equation (2) -/

lemma twoCliqueGraph_edgeFinset_eq [DecidableEq V] (A : Finset V) :
    (twoCliqueGraph A).edgeFinset =
      (completeOn A).edgeFinset ∪ (completeOn Aᶜ).edgeFinset := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
      rw [mem_twoCliqueGraph_edgeFinset, Finset.mem_union,
        mem_completeOn_edgeFinset, mem_completeOn_edgeFinset]
      simp only [Finset.mem_compl]
      tauto

lemma twoCliqueGraph_card_edgeFinset [DecidableEq V] (A : Finset V) :
    (twoCliqueGraph A).edgeFinset.card = A.card.choose 2 + Aᶜ.card.choose 2 := by
  rw [twoCliqueGraph_edgeFinset_eq, Finset.card_union_of_disjoint,
    completeOn_card_edgeFinset, completeOn_card_edgeFinset]
  rw [Finset.disjoint_left]
  intro e h1 h2
  induction e using Sym2.ind with
  | _ u v =>
      rw [mem_completeOn_edgeFinset] at h1 h2
      exact (Finset.mem_compl.mp h2.2.1) h1.2.1

lemma editDistToTwoCliques_eq [DecidableEq V] (G : SimpleGraph V) (A : Finset V) :
    editDistToTwoCliques G A =
      (missingOn G A).edgeFinset.card +
      (missingOn G Aᶜ).edgeFinset.card +
      (crossOn G A Aᶜ).edgeFinset.card := by
  have hcard_eq : editDistToTwoCliques G A =
      (symmDiff G.edgeFinset (twoCliqueGraph A).edgeFinset).card := by
    unfold editDistToTwoCliques
    exact congrArg Finset.card (by ext e; simp only [Finset.mem_symmDiff])
  rw [hcard_eq]
  have h1 : G.edgeFinset \ (twoCliqueGraph A).edgeFinset = (crossOn G A Aᶜ).edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
        rw [Finset.mem_sdiff, SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          mem_twoCliqueGraph_edgeFinset, mem_crossOn_edgeFinset]
        simp only [Finset.mem_compl]
        constructor
        · rintro ⟨hadj, hnot⟩
          refine ⟨hadj, ?_⟩
          by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
          · exact absurd ⟨hadj.ne, Or.inl ⟨hu, hv⟩⟩ hnot
          · exact Or.inl ⟨hu, hv⟩
          · exact Or.inr ⟨hu, hv⟩
          · exact absurd ⟨hadj.ne, Or.inr ⟨hu, hv⟩⟩ hnot
        · rintro ⟨hadj, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩
          · exact ⟨hadj, fun ⟨_, h⟩ => h.elim (fun h1 => hv h1.2) (fun h2 => h2.1 hu)⟩
          · exact ⟨hadj, fun ⟨_, h⟩ => h.elim (fun h1 => hu h1.1) (fun h2 => h2.2 hv)⟩
  have h2 : (twoCliqueGraph A).edgeFinset \ G.edgeFinset =
      (missingOn G A).edgeFinset ∪ (missingOn G Aᶜ).edgeFinset := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
        rw [Finset.mem_sdiff, mem_twoCliqueGraph_edgeFinset, SimpleGraph.mem_edgeFinset,
          SimpleGraph.mem_edgeSet, Finset.mem_union, mem_missingOn_edgeFinset,
          mem_missingOn_edgeFinset]
        simp only [Finset.mem_compl]
        tauto
  have hdisj_m : Disjoint (missingOn G A).edgeFinset (missingOn G Aᶜ).edgeFinset := by
    rw [Finset.disjoint_left]; intro e h1 h2
    induction e using Sym2.ind with
    | _ u v =>
        rw [mem_missingOn_edgeFinset] at h1 h2
        exact (Finset.mem_compl.mp h2.2.1) h1.2.1
  rw [Finset.symmDiff_def, Finset.card_union_of_disjoint disjoint_sdiff_sdiff, h1, h2,
    Finset.card_union_of_disjoint hdisj_m]
  omega

lemma edge_card_twoClique_balance [DecidableEq V] (G : SimpleGraph V) (A : Finset V) :
    G.edgeFinset.card + (missingOn G A).edgeFinset.card + (missingOn G Aᶜ).edgeFinset.card =
      A.card.choose 2 + Aᶜ.card.choose 2 + (crossOn G A Aᶜ).edgeFinset.card := by
  have h1 : G.edgeFinset.card =
      (inducedOn G A).edgeFinset.card + (inducedOn G Aᶜ).edgeFinset.card +
      (crossOn G A Aᶜ).edgeFinset.card := by
    have hdisj1 : Disjoint (inducedOn G A).edgeFinset (inducedOn G Aᶜ).edgeFinset := by
      rw [Finset.disjoint_left]; intro e h1 h2
      induction e using Sym2.ind with
      | _ u v =>
          rw [mem_inducedOn_edgeFinset] at h1 h2
          exact (Finset.mem_compl.mp h2.2.1) h1.2.1
    have hdisj2 : Disjoint ((inducedOn G A).edgeFinset ∪ (inducedOn G Aᶜ).edgeFinset)
        (crossOn G A Aᶜ).edgeFinset := by
      rw [Finset.disjoint_left]; intro e h1 h2
      induction e using Sym2.ind with
      | _ u v =>
          rw [Finset.mem_union, mem_inducedOn_edgeFinset, mem_inducedOn_edgeFinset] at h1
          rw [mem_crossOn_edgeFinset] at h2
          simp only [Finset.mem_compl] at h1 h2
          rcases h1 with ⟨_, huA, hvA⟩ | ⟨_, huB, hvB⟩ <;> rcases h2.2 with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · exact hv hvA
          · exact hu huA
          · exact huB hu
          · exact hvB hv
    have hunion : (inducedOn G A).edgeFinset ∪ (inducedOn G Aᶜ).edgeFinset ∪
        (crossOn G A Aᶜ).edgeFinset = G.edgeFinset := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
          rw [Finset.mem_union, Finset.mem_union, mem_inducedOn_edgeFinset,
            mem_inducedOn_edgeFinset, mem_crossOn_edgeFinset, SimpleGraph.mem_edgeFinset,
            SimpleGraph.mem_edgeSet]
          simp only [Finset.mem_compl]
          tauto
    rw [← hunion, Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1]
  have hm1 := missingOn_card_add_inducedOn G A
  have hm2 := missingOn_card_add_inducedOn G Aᶜ
  omega

lemma twoCliqueEditDist_le_add_sdiff {G H : SimpleGraph V} (hHG : H ≤ G) :
    twoCliqueEditDist G ≤ twoCliqueEditDist H + (G.edgeFinset.card - H.edgeFinset.card) := by
  obtain ⟨A, hA⟩ := exists_min_twoCliqueEditDist H
  have hle : twoCliqueEditDist G ≤ editDistToTwoCliques G A := twoCliqueEditDist_le G A
  have hsub : H.edgeFinset ⊆ G.edgeFinset := SimpleGraph.edgeFinset_mono hHG
  have hsd : symmDiff G.edgeFinset (twoCliqueGraph A).edgeFinset ⊆
      symmDiff H.edgeFinset (twoCliqueGraph A).edgeFinset ∪ (G.edgeFinset \ H.edgeFinset) := by
    intro e he
    simp only [Finset.mem_symmDiff, Finset.mem_union, Finset.mem_sdiff] at he ⊢
    rcases he with ⟨heG, heK⟩ | ⟨heK, heG⟩
    · by_cases heH : e ∈ H.edgeFinset
      · exact Or.inl (Or.inl ⟨heH, heK⟩)
      · exact Or.inr ⟨heG, heH⟩
    · exact Or.inl (Or.inr ⟨heK, fun heH => heG (hsub heH)⟩)
  have hcard : editDistToTwoCliques G A ≤
      editDistToTwoCliques H A + (G.edgeFinset \ H.edgeFinset).card :=
    (Finset.card_le_card hsd).trans (Finset.card_union_le _ _)
  rw [hA, Finset.card_sdiff_of_subset hsub] at hcard
  omega

/-- Moving a single vertex `z ∈ A` to `Aᶜ` changes `editDistToTwoCliques G` by
`(d_A(z) - m_A(z)) + ((|Aᶜ| - d_{Aᶜ}(z)) - d_{Aᶜ}(z))`.
In particular, minimality of `A` implies `2 d_{Aᶜ}(z) + |A| ≤ 2 d_A(z) + |Aᶜ| + 1`. -/
lemma min_editDist_deg_bound_left [DecidableEq V] {G : SimpleGraph V} {A : Finset V}
    (hmin : editDistToTwoCliques G A = twoCliqueEditDist G) {z : V} (hz : z ∈ A) :
    2 * (Aᶜ.filter (G.Adj z)).card + A.card ≤
      2 * (A.filter (G.Adj z)).card + Aᶜ.card + 1 := by
  let A' := A.erase z
  have hle : (symmDiff G.edgeFinset (twoCliqueGraph A).edgeFinset).card ≤
      (symmDiff G.edgeFinset (twoCliqueGraph A').edgeFinset).card := by
    have h0 : editDistToTwoCliques G A ≤ editDistToTwoCliques G A' := by
      rw [hmin]; exact twoCliqueEditDist_le G A'
    have hcard_eq : ∀ B : Finset V, editDistToTwoCliques G B =
        (symmDiff G.edgeFinset (twoCliqueGraph B).edgeFinset).card := fun B => by
      unfold editDistToTwoCliques
      exact congrArg Finset.card (by ext e; simp only [Finset.mem_symmDiff])
    rwa [hcard_eq A, hcard_eq A'] at h0
  let S₁ := symmDiff G.edgeFinset (twoCliqueGraph A).edgeFinset
  let S₂ := symmDiff G.edgeFinset (twoCliqueGraph A').edgeFinset
  have hno_z : S₁.filter (fun e => z ∉ e) = S₂.filter (fun e => z ∉ e) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
        simp only [S₁, S₂, Finset.mem_filter, Finset.mem_symmDiff, Sym2.mem_iff, not_or]
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet,
          mem_twoCliqueGraph_edgeFinset, mem_twoCliqueGraph_edgeFinset]
        constructor
        · rintro ⟨h, hzu, hzv⟩
          have hu : u ∈ A' ↔ u ∈ A := by simp [A', Ne.symm hzu]
          have hv : v ∈ A' ↔ v ∈ A := by simp [A', Ne.symm hzv]
          exact ⟨by simpa only [hu, hv] using h, hzu, hzv⟩
        · rintro ⟨h, hzu, hzv⟩
          have hu : u ∈ A' ↔ u ∈ A := by simp [A', Ne.symm hzu]
          have hv : v ∈ A' ↔ v ∈ A := by simp [A', Ne.symm hzv]
          exact ⟨by simpa only [hu, hv] using h, hzu, hzv⟩
  have h1 : (S₁.filter (fun e => z ∈ e)).card ≤ (S₂.filter (fun e => z ∈ e)).card := by
    have hpart : ∀ S : Finset (Sym2 V),
        (S.filter (fun e => z ∉ e)).card + (S.filter (fun e => z ∈ e)).card = S.card := fun S => by
      have hd : Disjoint (S.filter (fun e => z ∉ e)) (S.filter (fun e => z ∈ e)) :=
        Finset.disjoint_left.mpr fun e h1 h2 => (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
      rw [← Finset.card_union_of_disjoint hd]
      congr 1; ext e; simp only [Finset.mem_union, Finset.mem_filter]; tauto
    have hp1 := hpart S₁
    have hp2 := hpart S₂
    have hle' : S₁.card ≤ S₂.card := hle
    rw [hno_z] at hp1
    omega
  let mkz : V → Sym2 V := fun u => s(z, u)
  have hmkz_inj : Function.Injective mkz := by
    intro u₁ u₂ heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  let T₁ := (A.erase z).filter (fun u => ¬ G.Adj z u) ∪ Aᶜ.filter (G.Adj z)
  let T₂ := (A.erase z).filter (G.Adj z) ∪ Aᶜ.filter (fun u => ¬ G.Adj z u)
  have hS1_eq : T₁.image mkz = S₁.filter (fun e => z ∈ e) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
        simp only [Finset.mem_image, T₁, Finset.mem_union, Finset.mem_filter, Finset.mem_erase,
          Finset.mem_compl, S₁, Finset.mem_symmDiff, Sym2.mem_iff, mkz]
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, mem_twoCliqueGraph_edgeFinset]
        constructor
        · rintro ⟨w, (⟨⟨hwz, hwA⟩, hna⟩ | ⟨hwA, hadj⟩), heq⟩
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨Or.inr ⟨⟨hwz.symm, Or.inl ⟨hz, hwA⟩⟩, hna⟩, Or.inl rfl⟩
            · exact ⟨Or.inr ⟨⟨hwz, Or.inl ⟨hwA, hz⟩⟩, fun h => hna h.symm⟩, Or.inr rfl⟩
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨Or.inl ⟨hadj, fun ⟨_, h⟩ => h.elim (fun h1 => hwA h1.2) (fun h2 => h2.1 hz)⟩,
                Or.inl rfl⟩
            · exact ⟨Or.inl ⟨hadj.symm, fun ⟨_, h⟩ => h.elim (fun h1 => hwA h1.1) (fun h2 => h2.2 hz)⟩,
                Or.inr rfl⟩
        · rintro ⟨hsym, rfl | rfl⟩
          · refine ⟨v, ?_, rfl⟩
            rcases hsym with ⟨hadj, hnot⟩ | ⟨⟨hne, hcl⟩, hna⟩
            · exact Or.inr ⟨fun hvA => hnot ⟨hadj.ne, Or.inl ⟨hz, hvA⟩⟩, hadj⟩
            · rcases hcl with ⟨_, hvA⟩ | ⟨hz', _⟩
              · exact Or.inl ⟨⟨hne.symm, hvA⟩, hna⟩
              · exact absurd hz hz'
          · refine ⟨u, ?_, Sym2.eq_swap⟩
            rcases hsym with ⟨hadj, hnot⟩ | ⟨⟨hne, hcl⟩, hna⟩
            · exact Or.inr ⟨fun huA => hnot ⟨hadj.ne, Or.inl ⟨huA, hz⟩⟩, hadj.symm⟩
            · rcases hcl with ⟨huA, _⟩ | ⟨_, hz'⟩
              · exact Or.inl ⟨⟨hne, huA⟩, fun h => hna h.symm⟩
              · exact absurd hz hz'
  have hS2_eq : T₂.image mkz = S₂.filter (fun e => z ∈ e) := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
        simp only [Finset.mem_image, T₂, Finset.mem_union, Finset.mem_filter, Finset.mem_erase,
          Finset.mem_compl, S₂, Finset.mem_symmDiff, Sym2.mem_iff, mkz]
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, mem_twoCliqueGraph_edgeFinset]
        simp only [A', Finset.mem_erase]
        constructor
        · rintro ⟨w, (⟨⟨hwz, hwA⟩, hadj⟩ | ⟨hwA, hna⟩), heq⟩
          · rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨Or.inl ⟨hadj, fun ⟨_, h⟩ => h.elim (fun h1 => h1.1.1 rfl) (fun h2 => h2.2 ⟨hwz, hwA⟩)⟩,
                Or.inl rfl⟩
            · exact ⟨Or.inl ⟨hadj.symm, fun ⟨_, h⟩ => h.elim (fun h1 => h1.2.1 rfl) (fun h2 => h2.1 ⟨hwz, hwA⟩)⟩,
                Or.inr rfl⟩
          · rw [Sym2.eq_iff] at heq
            have hwz : w ≠ z := fun h => hwA (h ▸ hz)
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨Or.inr ⟨⟨hwz.symm, Or.inr ⟨fun h => h.1 rfl, fun h => hwA h.2⟩⟩, hna⟩, Or.inl rfl⟩
            · exact ⟨Or.inr ⟨⟨hwz, Or.inr ⟨fun h => hwA h.2, fun h => h.1 rfl⟩⟩, fun h => hna h.symm⟩, Or.inr rfl⟩
        · rintro ⟨hsym, rfl | rfl⟩
          · refine ⟨v, ?_, rfl⟩
            rcases hsym with ⟨hadj, hnot⟩ | ⟨⟨hne, hcl⟩, hna⟩
            · by_cases hvA : v ∈ A
              · exact Or.inl ⟨⟨hadj.ne.symm, hvA⟩, hadj⟩
              · exact absurd ⟨hadj.ne, Or.inr ⟨fun h => h.1 rfl, fun h => hvA h.2⟩⟩ hnot
            · rcases hcl with ⟨h1, _⟩ | ⟨_, hv'⟩
              · exact absurd rfl h1.1
              · exact Or.inr ⟨fun hvA => hv' ⟨hne.symm, hvA⟩, hna⟩
          · refine ⟨u, ?_, Sym2.eq_swap⟩
            rcases hsym with ⟨hadj, hnot⟩ | ⟨⟨hne, hcl⟩, hna⟩
            · by_cases huA : u ∈ A
              · exact Or.inl ⟨⟨hadj.ne, huA⟩, hadj.symm⟩
              · exact absurd ⟨hadj.ne, Or.inr ⟨fun h => huA h.2, fun h => h.1 rfl⟩⟩ hnot
            · rcases hcl with ⟨_, h2⟩ | ⟨hu', _⟩
              · exact absurd rfl h2.1
              · exact Or.inr ⟨fun huA => hu' ⟨hne, huA⟩, fun h => hna h.symm⟩
  have hdisj1 : Disjoint ((A.erase z).filter (fun u => ¬ G.Adj z u)) (Aᶜ.filter (G.Adj z)) := by
    rw [Finset.disjoint_left]; intro u hu1 hu2
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_compl] at hu1 hu2
    exact hu2.1 hu1.1.2
  have hdisj2 : Disjoint ((A.erase z).filter (G.Adj z)) (Aᶜ.filter (fun u => ¬ G.Adj z u)) := by
    rw [Finset.disjoint_left]; intro u hu1 hu2
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_compl] at hu1 hu2
    exact hu2.1 hu1.1.2
  rw [← hS1_eq, ← hS2_eq, Finset.card_image_of_injective _ hmkz_inj,
    Finset.card_image_of_injective _ hmkz_inj,
    Finset.card_union_of_disjoint hdisj1, Finset.card_union_of_disjoint hdisj2] at h1
  have hA_part := missingDeg_add_deg_eq G A hz
  have hAc_part := card_filter_add_not Aᶜ (G.Adj z)
  have hdegA : ((A.erase z).filter (G.Adj z)).card = (A.filter (G.Adj z)).card := by
    congr 1; ext u; simp only [Finset.mem_filter, Finset.mem_erase]
    exact ⟨fun ⟨⟨_, hu⟩, h⟩ => ⟨hu, h⟩, fun ⟨hu, h⟩ => ⟨⟨h.ne.symm, hu⟩, h⟩⟩
  rw [hdegA] at h1
  unfold missingDeg at hA_part
  omega

lemma min_editDist_deg_bound_right [DecidableEq V] {G : SimpleGraph V} {A : Finset V}
    (hmin : editDistToTwoCliques G A = twoCliqueEditDist G) {z : V} (hz : z ∈ Aᶜ) :
    2 * (A.filter (G.Adj z)).card + Aᶜ.card ≤
      2 * (Aᶜ.filter (G.Adj z)).card + A.card + 1 := by
  have hsym : editDistToTwoCliques G Aᶜ = editDistToTwoCliques G A := by
    unfold editDistToTwoCliques
    congr 1; ext e
    induction e using Sym2.ind with
    | _ u v =>
        simp only [Finset.mem_symmDiff]
        rw [mem_twoCliqueGraph_edgeFinset, mem_twoCliqueGraph_edgeFinset]
        simp only [Finset.mem_compl]
        tauto
  have hmin' : editDistToTwoCliques G Aᶜ = twoCliqueEditDist G := hsym.trans hmin
  simpa only [compl_compl] using min_editDist_deg_bound_left hmin' hz

/-- Signed contribution `η_z` of a vertex `z` relative to the two-clique partition `(A₀, A₀ᶜ)`:
crossing degree minus missing internal degree (`EXACT.md` §3). -/
noncomputable def etaVal [DecidableEq V] (G : SimpleGraph V) (A₀ : Finset V) (z : V) : ℤ :=
  if z ∈ A₀ then ((A₀ᶜ.filter (G.Adj z)).card : ℤ) - (missingDeg G A₀ z : ℤ)
  else ((A₀.filter (G.Adj z)).card : ℤ) - (missingDeg G A₀ᶜ z : ℤ)

/-- `EXACT.md` (2): Exact edge-count identity relative to `(A₀, A₀ᶜ)` and removed set `R`,
up to the `≤ choose |R| 2` pairs wholly inside `R`. -/
theorem edge_count_removal_identity [DecidableEq V] (G : SimpleGraph V) (A₀ R : Finset V) :
    let A := A₀ \ R
    let B := A₀ᶜ \ R
    |(G.edgeFinset.card : ℤ) - ((A₀.card.choose 2 + A₀ᶜ.card.choose 2 : ℕ) : ℤ)
      - ((crossOn G A B).edgeFinset.card : ℤ)
      + (((missingOn G A).edgeFinset.card + (missingOn G B).edgeFinset.card : ℕ) : ℤ)
      - ∑ z ∈ R, etaVal G A₀ z| ≤ (R.card.choose 2 : ℤ) := by
  intro A B
  let C₀ := (crossOn G A₀ A₀ᶜ).edgeFinset
  let M₀ := (missingOn G A₀).edgeFinset ∪ (missingOn G A₀ᶜ).edgeFinset
  have hdisj_M₀ : Disjoint (missingOn G A₀).edgeFinset (missingOn G A₀ᶜ).edgeFinset := by
    rw [Finset.disjoint_left]; intro e h1 h2
    induction e using Sym2.ind with | _ u v =>
      rw [mem_missingOn_edgeFinset] at h1 h2
      exact (Finset.mem_compl.mp h2.2.1) h1.2.1
  have hdisj_CM : Disjoint C₀ M₀ := by
    rw [Finset.disjoint_left]; intro e h1 h2
    induction e using Sym2.ind with | _ u v =>
      rw [mem_crossOn_edgeFinset] at h1
      rw [Finset.mem_union, mem_missingOn_edgeFinset, mem_missingOn_edgeFinset] at h2
      rcases h2 with ⟨_, _, _, hna⟩ | ⟨_, _, _, hna⟩ <;> exact hna h1.1
  let w : Sym2 V → ℤ := fun e => if e ∈ C₀ then 1 else if e ∈ M₀ then -1 else 0
  let All := (completeOn (Finset.univ : Finset V)).edgeFinset
  have hC₀_All : C₀ ⊆ All := by
    intro e he; induction e using Sym2.ind with | _ u v =>
      rw [mem_crossOn_edgeFinset] at he
      rw [mem_completeOn_edgeFinset]
      exact ⟨he.1.ne, Finset.mem_univ _, Finset.mem_univ _⟩
  have hM₀_All : M₀ ⊆ All := by
    intro e he; induction e using Sym2.ind with | _ u v =>
      rw [Finset.mem_union, mem_missingOn_edgeFinset, mem_missingOn_edgeFinset] at he
      rw [mem_completeOn_edgeFinset]
      rcases he with h | h <;> exact ⟨h.1, Finset.mem_univ _, Finset.mem_univ _⟩
  have hsum_all : ∑ e ∈ All, w e =
      (G.edgeFinset.card : ℤ) - ((A₀.card.choose 2 + A₀ᶜ.card.choose 2 : ℕ) : ℤ) := by
    have hbal := edge_card_twoClique_balance G A₀
    have hw : ∑ e ∈ All, w e = (C₀.card : ℤ) - (M₀.card : ℤ) := by
      have hC : ∑ e ∈ All, (if e ∈ C₀ then (1 : ℤ) else 0) = (C₀.card : ℤ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hC₀_All]
      have hM : ∑ e ∈ All, (if e ∈ M₀ then (1 : ℤ) else 0) = (M₀.card : ℤ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
          Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hM₀_All]
      have hpw : ∀ e ∈ All, w e = (if e ∈ C₀ then (1 : ℤ) else 0) - (if e ∈ M₀ then (1 : ℤ) else 0) := by
        intro e _; dsimp only [w]
        by_cases hc : e ∈ C₀
        · have hm : e ∉ M₀ := Finset.disjoint_left.mp hdisj_CM hc
          simp [hc, hm]
        · by_cases hm : e ∈ M₀ <;> simp [hc, hm]
      rw [Finset.sum_congr rfl hpw, Finset.sum_sub_distrib, hC, hM]
    have hMcard : M₀.card = (missingOn G A₀).edgeFinset.card + (missingOn G A₀ᶜ).edgeFinset.card :=
      Finset.card_union_of_disjoint hdisj_M₀
    have hCcard : C₀.card = (crossOn G A₀ A₀ᶜ).edgeFinset.card := rfl
    rw [hw, hMcard, hCcard]
    omega
  have heta_eq : ∀ z ∈ R, etaVal G A₀ z = ∑ e ∈ All.filter (fun e => z ∈ e), w e := by
    intro z _
    have hfilt_C : (All.filter (fun e => z ∈ e)).filter (fun e => e ∈ C₀) =
        C₀.filter (fun e => z ∈ e) := by
      ext e; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hC₀_All h.1, h.2⟩, h.1⟩⟩
    have hfilt_M : (All.filter (fun e => z ∈ e)).filter (fun e => e ∈ M₀) =
        M₀.filter (fun e => z ∈ e) := by
      ext e; simp only [Finset.mem_filter]; exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨hM₀_All h.1, h.2⟩, h.1⟩⟩
    have hpw : ∀ e ∈ All.filter (fun e => z ∈ e),
        w e = (if e ∈ C₀ then (1 : ℤ) else 0) - (if e ∈ M₀ then (1 : ℤ) else 0) := by
      intro e _; dsimp only [w]
      by_cases hc : e ∈ C₀
      · have hm : e ∉ M₀ := Finset.disjoint_left.mp hdisj_CM hc
        simp [hc, hm]
      · by_cases hm : e ∈ M₀ <;> simp [hc, hm]
    rw [Finset.sum_congr rfl hpw, Finset.sum_sub_distrib,
      ← Finset.sum_filter, ← Finset.sum_filter, hfilt_C, hfilt_M]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    let mkz : V → Sym2 V := fun u => s(z, u)
    have hmkz_inj : Function.Injective mkz := fun u₁ u₂ h => by
      rw [Sym2.eq_iff] at h; rcases h with ⟨_, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
    by_cases hz : z ∈ A₀
    · simp only [etaVal, hz, ↓reduceIte]
      have hC_img : (A₀ᶜ.filter (G.Adj z)).image mkz = C₀.filter (fun e => z ∈ e) := by
        ext e; induction e using Sym2.ind with | _ u v =>
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_compl, C₀, Sym2.mem_iff, mkz]
          rw [mem_crossOn_edgeFinset]
          simp only [Finset.mem_compl]
          constructor
          · rintro ⟨w, ⟨hw, hadj⟩, heq⟩; rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨⟨hadj, Or.inl ⟨hz, hw⟩⟩, Or.inl rfl⟩
            · exact ⟨⟨hadj.symm, Or.inr ⟨hw, hz⟩⟩, Or.inr rfl⟩
          · rintro ⟨⟨hadj, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩, rfl | rfl⟩
            · exact ⟨v, ⟨hv, hadj⟩, rfl⟩
            · exact absurd hz hv
            · exact absurd hz hu
            · exact ⟨u, ⟨hu, hadj.symm⟩, Sym2.eq_swap⟩
      have hM_img : ((A₀.erase z).filter (fun u => ¬ G.Adj z u)).image mkz =
          M₀.filter (fun e => z ∈ e) := by
        ext e; induction e using Sym2.ind with | _ u v =>
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_erase, M₀, Finset.mem_union,
            Sym2.mem_iff, mkz]
          rw [mem_missingOn_edgeFinset, mem_missingOn_edgeFinset]
          simp only [Finset.mem_compl]
          constructor
          · rintro ⟨w, ⟨⟨hwz, hwA⟩, hna⟩, heq⟩; rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨Or.inl ⟨hwz.symm, hz, hwA, hna⟩, Or.inl rfl⟩
            · exact ⟨Or.inl ⟨hwz, hwA, hz, fun h => hna h.symm⟩, Or.inr rfl⟩
          · rintro ⟨(⟨hne, hu, hv, hna⟩ | ⟨hne, hu, hv, hna⟩), rfl | rfl⟩
            · exact ⟨v, ⟨⟨hne.symm, hv⟩, hna⟩, rfl⟩
            · exact ⟨u, ⟨⟨hne, hu⟩, fun h => hna h.symm⟩, Sym2.eq_swap⟩
            · exact absurd hz hu
            · exact absurd hz hv
      rw [← hC_img, ← hM_img, Finset.card_image_of_injective _ hmkz_inj,
        Finset.card_image_of_injective _ hmkz_inj]; rfl
    · simp only [etaVal, hz, ↓reduceIte]
      have hC_img : (A₀.filter (G.Adj z)).image mkz = C₀.filter (fun e => z ∈ e) := by
        ext e; induction e using Sym2.ind with | _ u v =>
          simp only [Finset.mem_image, Finset.mem_filter, C₀, Sym2.mem_iff, mkz]
          rw [mem_crossOn_edgeFinset]
          simp only [Finset.mem_compl]
          constructor
          · rintro ⟨w, ⟨hw, hadj⟩, heq⟩; rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨⟨hadj, Or.inr ⟨hz, hw⟩⟩, Or.inl rfl⟩
            · exact ⟨⟨hadj.symm, Or.inl ⟨hw, hz⟩⟩, Or.inr rfl⟩
          · rintro ⟨⟨hadj, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩, rfl | rfl⟩
            · exact absurd hu hz
            · exact ⟨u, ⟨hu, hadj.symm⟩, Sym2.eq_swap⟩
            · exact ⟨v, ⟨hv, hadj⟩, rfl⟩
            · exact absurd hv hz
      have hM_img : ((A₀ᶜ.erase z).filter (fun u => ¬ G.Adj z u)).image mkz =
          M₀.filter (fun e => z ∈ e) := by
        ext e; induction e using Sym2.ind with | _ u v =>
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_erase, M₀, Finset.mem_union,
            Finset.mem_compl, Sym2.mem_iff, mkz]
          rw [mem_missingOn_edgeFinset, mem_missingOn_edgeFinset]
          simp only [Finset.mem_compl]
          constructor
          · rintro ⟨w, ⟨⟨hwz, hwB⟩, hna⟩, heq⟩; rw [Sym2.eq_iff] at heq
            rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact ⟨Or.inr ⟨hwz.symm, hz, hwB, hna⟩, Or.inl rfl⟩
            · exact ⟨Or.inr ⟨hwz, hwB, hz, fun h => hna h.symm⟩, Or.inr rfl⟩
          · rintro ⟨(⟨hne, hu, hv, hna⟩ | ⟨hne, hu, hv, hna⟩), rfl | rfl⟩
            · exact absurd hu hz
            · exact absurd hv hz
            · exact ⟨v, ⟨⟨hne.symm, hv⟩, hna⟩, rfl⟩
            · exact ⟨u, ⟨⟨hne, hu⟩, fun h => hna h.symm⟩, Sym2.eq_swap⟩
      rw [← hC_img, ← hM_img, Finset.card_image_of_injective _ hmkz_inj,
        Finset.card_image_of_injective _ hmkz_inj]; rfl
  have hsum_R : ∑ z ∈ R, etaVal G A₀ z =
      ∑ e ∈ All, ((R.filter (fun z => z ∈ e)).card : ℤ) * w e := by
    rw [Finset.sum_congr rfl heta_eq]
    have hrew : ∀ z ∈ R, ∑ e ∈ All.filter (fun e => z ∈ e), w e =
        ∑ e ∈ All, if z ∈ e then w e else 0 := by
      intro z _; rw [← Finset.sum_filter]
    rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro e _
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcore_sum : ∑ e ∈ All.filter (fun e => (R.filter (fun z => z ∈ e)).card = 0), w e =
      ((crossOn G A B).edgeFinset.card : ℤ) -
      (((missingOn G A).edgeFinset.card + (missingOn G B).edgeFinset.card : ℕ) : ℤ) := by
    let Core := All.filter (fun e => (R.filter (fun z => z ∈ e)).card = 0)
    have hC_sub : (crossOn G A B).edgeFinset = Core.filter (fun e => e ∈ C₀) := by
      ext e; induction e using Sym2.ind with | _ u v =>
        simp only [Core, C₀, All, A, B, Finset.mem_filter]
        rw [mem_crossOn_edgeFinset, mem_completeOn_edgeFinset, mem_crossOn_edgeFinset]
        simp only [Finset.mem_univ, and_true, Finset.mem_sdiff, Finset.mem_compl,
          Finset.card_eq_zero, Finset.filter_eq_empty_iff, Sym2.mem_iff]
        constructor
        · rintro ⟨hadj, ⟨⟨huA, huR⟩, ⟨hvB, hvR⟩⟩ | ⟨⟨huB, huR⟩, ⟨hvA, hvR⟩⟩⟩
          · refine ⟨⟨hadj.ne, fun z hz h => h.elim (fun h1 => huR (h1 ▸ hz)) (fun h2 => hvR (h2 ▸ hz))⟩,
              hadj, Or.inl ⟨huA, hvB⟩⟩
          · refine ⟨⟨hadj.ne, fun z hz h => h.elim (fun h1 => huR (h1 ▸ hz)) (fun h2 => hvR (h2 ▸ hz))⟩,
              hadj, Or.inr ⟨huB, hvA⟩⟩
        · rintro ⟨⟨_, hnoR⟩, hadj, ⟨huA, hvB⟩ | ⟨huB, hvA⟩⟩
          · exact ⟨hadj, Or.inl ⟨⟨huA, fun huR => hnoR huR (Or.inl rfl)⟩,
              ⟨hvB, fun hvR => hnoR hvR (Or.inr rfl)⟩⟩⟩
          · exact ⟨hadj, Or.inr ⟨⟨huB, fun huR => hnoR huR (Or.inl rfl)⟩,
              ⟨hvA, fun hvR => hnoR hvR (Or.inr rfl)⟩⟩⟩
    have hM_sub : (missingOn G A).edgeFinset ∪ (missingOn G B).edgeFinset =
        Core.filter (fun e => e ∈ M₀) := by
      ext e; induction e using Sym2.ind with | _ u v =>
        simp only [Core, M₀, All, A, B, Finset.mem_union, Finset.mem_filter]
        rw [mem_missingOn_edgeFinset, mem_missingOn_edgeFinset, mem_completeOn_edgeFinset,
          mem_missingOn_edgeFinset, mem_missingOn_edgeFinset]
        simp only [Finset.mem_univ, and_true, Finset.mem_sdiff, Finset.mem_compl,
          Finset.card_eq_zero, Finset.filter_eq_empty_iff, Sym2.mem_iff]
        constructor
        · rintro (⟨hne, ⟨huA, huR⟩, ⟨hvA, hvR⟩, hna⟩ | ⟨hne, ⟨huB, huR⟩, ⟨hvB, hvR⟩, hna⟩)
          · exact ⟨⟨hne, fun z hz h => h.elim (fun h1 => huR (h1 ▸ hz)) (fun h2 => hvR (h2 ▸ hz))⟩,
              Or.inl ⟨hne, huA, hvA, hna⟩⟩
          · exact ⟨⟨hne, fun z hz h => h.elim (fun h1 => huR (h1 ▸ hz)) (fun h2 => hvR (h2 ▸ hz))⟩,
              Or.inr ⟨hne, huB, hvB, hna⟩⟩
        · rintro ⟨⟨hne, hnoR⟩, ⟨_, huA, hvA, hna⟩ | ⟨_, huB, hvB, hna⟩⟩
          · exact Or.inl ⟨hne, ⟨huA, fun huR => hnoR huR (Or.inl rfl)⟩,
              ⟨hvA, fun hvR => hnoR hvR (Or.inr rfl)⟩, hna⟩
          · exact Or.inr ⟨hne, ⟨huB, fun huR => hnoR huR (Or.inl rfl)⟩,
              ⟨hvB, fun hvR => hnoR hvR (Or.inr rfl)⟩, hna⟩
    have hdisj_AB : Disjoint (missingOn G A).edgeFinset (missingOn G B).edgeFinset := by
      rw [Finset.disjoint_left]; intro e h1 h2
      induction e using Sym2.ind with | _ u v =>
        rw [mem_missingOn_edgeFinset] at h1 h2
        exact (Finset.mem_compl.mp (Finset.mem_sdiff.mp h2.2.1).1) (Finset.mem_sdiff.mp h1.2.1).1
    have hpw : ∀ e ∈ Core,
        w e = (if e ∈ C₀ then (1 : ℤ) else 0) - (if e ∈ M₀ then (1 : ℤ) else 0) := by
      intro e _; dsimp only [w]
      by_cases hc : e ∈ C₀
      · have hm : e ∉ M₀ := Finset.disjoint_left.mp hdisj_CM hc
        simp [hc, hm]
      · by_cases hm : e ∈ M₀ <;> simp [hc, hm]
    rw [Finset.sum_congr rfl hpw, Finset.sum_sub_distrib,
      ← Finset.sum_filter, ← Finset.sum_filter, ← hC_sub, ← hM_sub]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_union_of_disjoint hdisj_AB]
  have hdiff : (∑ e ∈ All, w e) -
      (∑ e ∈ All.filter (fun e => (R.filter (fun z => z ∈ e)).card = 0), w e) -
      (∑ e ∈ All, ((R.filter (fun z => z ∈ e)).card : ℤ) * w e) =
      - ∑ e ∈ (completeOn R).edgeFinset, w e := by
    have hcore_ite : ∑ e ∈ All.filter (fun e => (R.filter (fun z => z ∈ e)).card = 0), w e =
        ∑ e ∈ All, if (R.filter (fun z => z ∈ e)).card = 0 then w e else 0 := by
      rw [← Finset.sum_filter]
    have hR_sub : (completeOn R).edgeFinset ⊆ All := by
      intro e he; induction e using Sym2.ind with | _ u v =>
        rw [mem_completeOn_edgeFinset] at he ⊢
        exact ⟨he.1, Finset.mem_univ _, Finset.mem_univ _⟩
    have hR_ite : ∑ e ∈ (completeOn R).edgeFinset, w e =
        ∑ e ∈ All, if e ∈ (completeOn R).edgeFinset then w e else 0 := by
      rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hR_sub]
    rw [hcore_ite, hR_ite, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
        rw [mem_completeOn_edgeFinset] at he
        have hne : u ≠ v := he.1
        have hcnt : R.filter (fun z => z ∈ s(u, v)) =
            (if u ∈ R then {u} else ∅) ∪ (if v ∈ R then {v} else ∅) := by
          ext z; simp only [Finset.mem_filter, Sym2.mem_iff, Finset.mem_union]
          by_cases hu : u ∈ R <;> by_cases hv : v ∈ R <;> simp only [hu, hv, ite_true, ite_false,
            Finset.mem_singleton, Finset.notMem_empty, or_false, false_or]
          · exact ⟨fun h => h.2, fun h => h.elim (fun h1 => ⟨h1 ▸ hu, Or.inl h1⟩) (fun h2 => ⟨h2 ▸ hv, Or.inr h2⟩)⟩
          · exact ⟨fun ⟨hz, h⟩ => h.elim id (fun hzv => absurd (hzv ▸ hz) hv), fun h1 => ⟨h1 ▸ hu, Or.inl h1⟩⟩
          · exact ⟨fun ⟨hz, h⟩ => h.elim (fun hzu => absurd (hzu ▸ hz) hu) id, fun h2 => ⟨h2 ▸ hv, Or.inr h2⟩⟩
          · exact ⟨fun ⟨hz, h⟩ => h.elim (fun hzu => hu (hzu ▸ hz)) (fun hzv => hv (hzv ▸ hz)), False.elim⟩
        have hcard_cnt : (R.filter (fun z => z ∈ s(u, v))).card =
            (if u ∈ R then 1 else 0) + (if v ∈ R then 1 else 0) := by
          rw [hcnt, Finset.card_union_of_disjoint]
          · by_cases hu : u ∈ R <;> by_cases hv : v ∈ R <;> simp [hu, hv]
          · by_cases hu : u ∈ R <;> by_cases hv : v ∈ R <;> simp [hu, hv, hne]
        rw [hcard_cnt]
        by_cases hu : u ∈ R <;> by_cases hv : v ∈ R
        · have hmem : s(u, v) ∈ (completeOn R).edgeFinset :=
            (mem_completeOn_edgeFinset R u v).mpr ⟨hne, hu, hv⟩
          simp only [hu, hv, hmem, ite_true]; norm_num; ring
        · have hmem : s(u, v) ∉ (completeOn R).edgeFinset := by
            rw [mem_completeOn_edgeFinset]; simp [hv]
          simp only [hu, hv, hmem, ite_true, ite_false]; norm_num
        · have hmem : s(u, v) ∉ (completeOn R).edgeFinset := by
            rw [mem_completeOn_edgeFinset]; simp [hu]
          simp only [hu, hv, hmem, ite_true, ite_false]; norm_num
        · have hmem : s(u, v) ∉ (completeOn R).edgeFinset := by
            rw [mem_completeOn_edgeFinset]; simp [hu]
          simp only [hu, hv, hmem, ite_true, ite_false]; norm_num
  have heq : (G.edgeFinset.card : ℤ) - ((A₀.card.choose 2 + A₀ᶜ.card.choose 2 : ℕ) : ℤ)
      - ((crossOn G A B).edgeFinset.card : ℤ)
      + (((missingOn G A).edgeFinset.card + (missingOn G B).edgeFinset.card : ℕ) : ℤ)
      - ∑ z ∈ R, etaVal G A₀ z = - ∑ e ∈ (completeOn R).edgeFinset, w e := by
    rw [← hdiff, hsum_all, hcore_sum, hsum_R]; ring
  rw [heq, abs_neg]
  have hw_abs : ∀ e ∈ (completeOn R).edgeFinset, |w e| ≤ 1 := by
    intro e _; dsimp only [w]; split_ifs <;> norm_num
  calc
    |∑ e ∈ (completeOn R).edgeFinset, w e|
        ≤ ∑ e ∈ (completeOn R).edgeFinset, |w e| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _e ∈ (completeOn R).edgeFinset, (1 : ℤ) := Finset.sum_le_sum hw_abs
    _ = ((completeOn R).edgeFinset.card : ℤ) := by simp
    _ = (R.card.choose 2 : ℤ) := by rw [completeOn_card_edgeFinset]

/-- Real identity: `choose a 2 + choose b 2 = (a + b)²/4 - (a + b)/2 + ((a - b)/2)²`. -/
lemma choose_two_add_real (a b : ℕ) :
    ((a.choose 2 + b.choose 2 : ℕ) : ℝ) =
      ((a + b : ℕ) : ℝ) ^ 2 / 4 - ((a + b : ℕ) : ℝ) / 2 + (((a : ℝ) - (b : ℝ)) / 2) ^ 2 := by
  have h2 : ∀ k : ℕ, 2 * (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
    intro k
    have hnat : 2 * k.choose 2 = k * (k - 1) := by
      rw [Nat.choose_two_right]; rcases Nat.even_mul_pred_self k with ⟨r, hr⟩; omega
    cases k with
    | zero => simp
    | succ m =>
        have : (2 * (m + 1).choose 2 : ℝ) = (((m + 1) * m : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at this ⊢; linarith
  have ha := h2 a
  have hb := h2 b
  push_cast
  linarith

end GraphCounting

/-! ## 3. Path helpers and all cycle constructions for `EXACT.md` §§2–6 -/

section CycleConstructions

variable {V : Type*}

/-- Reversing a simple path of length `k` from `u` to `v` yields a simple path from `v` to `u`. -/
lemma isSimplePath_rev {G : SimpleGraph V} {k : ℕ} {u v : V} {p : Fin (k + 1) → V}
    (hp : IsSimplePath G k u v p) :
    IsSimplePath G k v u (fun i => p i.rev) := by
  refine ⟨fun i j hij => Fin.rev_injective (hp.1 hij), ?_, ?_, ?_⟩
  · simp [Fin.rev_zero, hp.2.2.1]
  · simp [Fin.rev_last, hp.2.1]
  · intro i
    let j : Fin k := ⟨k - 1 - i.val, by omega⟩
    have h1 : i.castSucc.rev = j.succ := Fin.ext (by simp [Fin.rev, j]; omega)
    have h2 : i.succ.rev = j.castSucc := Fin.ext (by simp [Fin.rev, j]; omega)
    dsimp only
    rw [h1, h2]
    exact (hp.2.2.2 j).symm

/-- Appending a single edge `b - c` to a simple path `p` from `a` to `b` avoiding `c`. -/
lemma isSimplePath_snoc {G : SimpleGraph V} {k : ℕ} {a b c : V}
    {p : Fin (k + 1) → V} (hp : IsSimplePath G k a b p)
    (hbc : G.Adj b c) (hc_avoid : ∀ i : Fin (k + 1), p i ≠ c) :
    ∃ q : Fin (k + 2) → V,
      IsSimplePath G (k + 1) a c q ∧
      ∀ i : Fin (k + 2), q i = c ∨ ∃ j : Fin (k + 1), q i = p j := by
  let q : Fin (k + 2) → V := fun i => (Fin.cons (α := fun _ => V) c (fun j => p j.rev)) i.rev
  have hcons : IsSimplePath G (k + 1) c a (Fin.cons (α := fun _ => V) c (fun j => p j.rev)) :=
    isSimplePath_cons hbc.symm (isSimplePath_rev hp) (fun j => hc_avoid j.rev)
  refine ⟨q, isSimplePath_rev hcons, ?_⟩
  intro i
  dsimp only [q]
  refine Fin.cases (Or.inl rfl) (fun j => Or.inr ⟨j.rev, rfl⟩) i.rev

/-- Simple path of length `k ≥ 3` between two distinct terminals `u, w` each having
`≥ Δ + |Forb| + 5` neighbors in a dense core `A` (`EXACT.md` §3). -/
theorem exists_simple_path_between_strong (G : SimpleGraph V) (A Forb : Finset V) (Δ : ℕ)
    (hdense : ∀ z ∈ A, A.card ≤ (A.filter (G.Adj z)).card + Δ + 1)
    {k : ℕ} (hk : 3 ≤ k)
    (hsize : 2 * Δ + Forb.card + k + 5 < A.card)
    {u w : V} (huw : u ≠ w)
    (hu : Δ + Forb.card + 5 ≤ (A.filter (G.Adj u)).card)
    (hw : Δ + Forb.card + 5 ≤ (A.filter (G.Adj w)).card) :
    ∃ p : Fin (k + 1) → V,
      IsSimplePath G k u w p ∧
      ∀ i : Fin (k + 1), i ≠ 0 → i ≠ Fin.last k → p i ∈ A \ Forb := by
  let F0 := insert u (insert w Forb)
  have hF0 : F0.card ≤ Forb.card + 2 := by
    calc F0.card ≤ (insert w Forb).card + 1 := Finset.card_insert_le _ _
      _ ≤ Forb.card + 1 + 1 := by linarith [Finset.card_insert_le w Forb]
      _ = Forb.card + 2 := by omega
  have hne_x : ((A.filter (G.Adj u)) \ F0).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp); omega
  obtain ⟨x, hx⟩ := hne_x
  rw [Finset.mem_sdiff, Finset.mem_filter] at hx
  have hxA : x ∈ A := hx.1.1
  have hux : G.Adj u x := hx.1.2
  have hxu : x ≠ u := fun h => hx.2 (by simp [F0, h])
  have hxw : x ≠ w := fun h => hx.2 (by simp [F0, h])
  have hxF : x ∉ Forb := fun h => hx.2 (by simp [F0, h])
  by_cases hk3 : k = 3
  · subst hk3
    let F1 := insert x F0
    have hF1 : F1.card ≤ Forb.card + 3 := (Finset.card_insert_le _ _).trans (by omega)
    have hdx := hdense x hxA
    obtain ⟨y, hy, hxy, hwy⟩ := exists_common_neighbor_avoiding G A F1 x w (by omega)
    rw [Finset.mem_sdiff] at hy
    have hyA : y ∈ A := hy.1
    have hyx : y ≠ x := fun h => hy.2 (by simp [F1, h])
    have hyu : y ≠ u := fun h => hy.2 (by simp [F1, F0, h])
    have hyw : y ≠ w := fun h => hy.2 (by simp [F1, F0, h])
    have hyF : y ∉ Forb := fun h => hy.2 (by simp [F1, F0, h])
    let p : Fin 4 → V := ![u, x, y, w]
    refine ⟨p, ⟨?_, rfl, rfl, ?_⟩, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [p] at hij ⊢
      · exact absurd hij.symm hxu
      · exact absurd hij.symm hyu
      · exact absurd hij huw
      · exact absurd hij hxu
      · exact absurd hij.symm hyx
      · exact absurd hij hxw
      · exact absurd hij hyu
      · exact absurd hij hyx
      · exact absurd hij hyw
      · exact absurd hij.symm huw
      · exact absurd hij.symm hxw
      · exact absurd hij.symm hyw
    · intro i; fin_cases i
      · exact hux
      · exact hxy
      · exact hwy.symm
    · intro i hi0 hi3; fin_cases i
      · exact absurd rfl hi0
      · exact Finset.mem_sdiff.mpr ⟨hxA, hxF⟩
      · exact Finset.mem_sdiff.mpr ⟨hyA, hyF⟩
      · exact absurd rfl hi3
  · have hk4 : 4 ≤ k := by omega
    let F1 := insert x F0
    have hF1 : F1.card ≤ Forb.card + 3 := (Finset.card_insert_le _ _).trans (by omega)
    have hne_y : ((A.filter (G.Adj w)) \ F1).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp); omega
    obtain ⟨y, hy⟩ := hne_y
    rw [Finset.mem_sdiff, Finset.mem_filter] at hy
    have hyA : y ∈ A := hy.1.1
    have hwy : G.Adj w y := hy.1.2
    have hyx : y ≠ x := fun h => hy.2 (by simp [F1, h])
    obtain ⟨q, hq, hqint⟩ := exists_simple_path_in_core G A F0 Δ hdense (k := k - 2)
      (by omega) (by omega) hxA hyA hyx.symm
    have hq_mem : ∀ j : Fin (k - 2 + 1), q j ∈ A \ F0 := by
      intro j
      by_cases hj0 : j = 0
      · subst hj0; rw [hq.2.1]; exact Finset.mem_sdiff.mpr ⟨hxA, hx.2⟩
      · by_cases hjl : j = Fin.last (k - 2)
        · subst hjl; rw [hq.2.2.1]
          exact Finset.mem_sdiff.mpr ⟨hyA, fun h => hy.2 (Finset.mem_insert_of_mem h)⟩
        · exact hqint j hj0 hjl
    have hq_no_w : ∀ j : Fin (k - 2 + 1), q j ≠ w := fun j h =>
      (Finset.mem_sdiff.mp (hq_mem j)).2 (by simp [F0, h])
    obtain ⟨q1, hq1, hq1_vals⟩ := isSimplePath_snoc hq hwy.symm hq_no_w
    have hq1_no_u : ∀ j : Fin (k - 2 + 2), q1 j ≠ u := by
      intro j h
      rcases hq1_vals j with hw_eq | ⟨j', hj'⟩
      · exact huw (h.symm.trans hw_eq)
      · exact (Finset.mem_sdiff.mp (hq_mem j')).2 (by simp [F0, ← hj', h])
    let p_raw : Fin (k - 2 + 3) → V := Fin.cons u q1
    have hp_raw : IsSimplePath G (k - 2 + 2) u w p_raw :=
      isSimplePath_cons hux hq1 hq1_no_u
    let castFin : Fin (k + 1) ≃ Fin (k - 2 + 3) := finCongr (by omega)
    let p : Fin (k + 1) → V := fun i => p_raw (castFin i)
    refine ⟨p, ⟨hp_raw.1.comp castFin.injective, ?_, ?_, ?_⟩, ?_⟩
    · have : castFin 0 = 0 := Fin.ext rfl
      simp [p, this, hp_raw.2.1]
    · have : castFin (Fin.last k) = Fin.last (k - 2 + 2) := Fin.ext (by simp [castFin])
      simp [p, this, hp_raw.2.2.1]
    · intro i
      let i' : Fin (k - 2 + 2) := ⟨i.val, by omega⟩
      have h1 : castFin i.castSucc = i'.castSucc := Fin.ext rfl
      have h2 : castFin i.succ = i'.succ := Fin.ext rfl
      simp only [p, h1, h2]
      exact hp_raw.2.2.2 i'
    · intro i hi0 hil
      have hi0' : castFin i ≠ 0 := fun h => hi0 (castFin.injective (h.trans (Fin.ext rfl)))
      have hil' : castFin i ≠ Fin.last (k - 2 + 2) := fun h =>
        hil (castFin.injective (h.trans (Fin.ext (by simp [castFin]))))
      dsimp only [p, p_raw]
      generalize castFin i = j at hi0' hil' ⊢
      refine Fin.cases (fun h _ => absurd rfl h) (fun j' _ hil' => ?_) j hi0' hil'
      simp only [Fin.cons_succ]
      rcases hq1_vals j' with hw_eq | ⟨j'', hj''⟩
      · exfalso
        have hlast : j' = Fin.last (k - 2 + 1) := hq1.1 (hw_eq.trans hq1.2.2.1.symm)
        exact hil' (by subst hlast; rfl)
      · rw [hj'']
        have hm := hq_mem j''
        rw [Finset.mem_sdiff] at hm ⊢
        exact ⟨hm.1, fun h => hm.2 (by simp [F0, h])⟩

/-- Simple path of length `k ≥ 2` from a strong vertex `y ∉ A` to a core vertex `b' ∈ A`
with all internal vertices in `A \ Forb` (`EXACT.md` §4). -/
theorem exists_simple_path_strong_to_core (G : SimpleGraph V) (A Forb : Finset V) (Δ : ℕ)
    (hdense : ∀ z ∈ A, A.card ≤ (A.filter (G.Adj z)).card + Δ + 1)
    {k : ℕ} (hk : 2 ≤ k)
    (hsize : 2 * Δ + Forb.card + k + 4 < A.card)
    {y b' : V} (hyA : y ∉ A) (hb'A : b' ∈ A)
    (hy : Δ + Forb.card + 4 ≤ (A.filter (G.Adj y)).card) :
    ∃ p : Fin (k + 1) → V,
      IsSimplePath G k y b' p ∧
      ∀ i : Fin (k + 1), i ≠ 0 → i ≠ Fin.last k → p i ∈ A \ Forb := by
  let F0 := insert b' Forb
  have hF0 : F0.card ≤ Forb.card + 1 := Finset.card_insert_le _ _
  have hyb' : y ≠ b' := fun h => hyA (h ▸ hb'A)
  by_cases hk2 : k = 2
  · subst hk2
    have hdb' := hdense b' hb'A
    obtain ⟨t, ht, hyt, hb't⟩ := exists_common_neighbor_avoiding G A F0 y b' (by omega)
    rw [Finset.mem_sdiff] at ht
    have htA : t ∈ A := ht.1
    have hty : t ≠ y := fun h => hyA (h ▸ htA)
    have htb' : t ≠ b' := fun h => ht.2 (by simp [F0, h])
    have htF : t ∉ Forb := fun h => ht.2 (by simp [F0, h])
    let p : Fin 3 → V := ![y, t, b']
    refine ⟨p, ⟨?_, rfl, rfl, ?_⟩, ?_⟩
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp [p] at hij ⊢
      · exact absurd hij.symm hty
      · exact absurd hij hyb'
      · exact absurd hij hty
      · exact absurd hij htb'
      · exact absurd hij.symm hyb'
      · exact absurd hij.symm htb'
    · intro i; fin_cases i
      · exact hyt
      · exact hb't.symm
    · intro i hi0 hi2; fin_cases i
      · exact absurd rfl hi0
      · exact Finset.mem_sdiff.mpr ⟨htA, htF⟩
      · exact absurd rfl hi2
  · have hk3 : 3 ≤ k := by omega
    have hne_t : ((A.filter (G.Adj y)) \ F0).Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]; intro hemp
      have := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp); omega
    obtain ⟨t, ht⟩ := hne_t
    rw [Finset.mem_sdiff, Finset.mem_filter] at ht
    have htA : t ∈ A := ht.1.1
    have hyt : G.Adj y t := ht.1.2
    have htb' : t ≠ b' := fun h => ht.2 (by simp [F0, h])
    have htF : t ∉ Forb := fun h => ht.2 (by simp [F0, h])
    obtain ⟨q, hq, hqint⟩ := exists_simple_path_in_core G A Forb Δ hdense (k := k - 1)
      (by omega) (by omega) htA hb'A htb'
    have hq_in_A : ∀ j : Fin (k - 1 + 1), q j ∈ A := by
      intro j
      by_cases hj0 : j = 0
      · subst hj0; rw [hq.2.1]; exact htA
      · by_cases hjl : j = Fin.last (k - 1)
        · subst hjl; rw [hq.2.2.1]; exact hb'A
        · exact (Finset.mem_sdiff.mp (hqint j hj0 hjl)).1
    have hq_no_y : ∀ j : Fin (k - 1 + 1), q j ≠ y := fun j h => hyA (h ▸ hq_in_A j)
    let p_raw : Fin (k - 1 + 2) → V := Fin.cons y q
    have hp_raw : IsSimplePath G (k - 1 + 1) y b' p_raw :=
      isSimplePath_cons hyt hq hq_no_y
    let castFin : Fin (k + 1) ≃ Fin (k - 1 + 2) := finCongr (by omega)
    let p : Fin (k + 1) → V := fun i => p_raw (castFin i)
    refine ⟨p, ⟨hp_raw.1.comp castFin.injective, ?_, ?_, ?_⟩, ?_⟩
    · have : castFin 0 = 0 := Fin.ext rfl
      simp [p, this, hp_raw.2.1]
    · have : castFin (Fin.last k) = Fin.last (k - 1 + 1) := Fin.ext (by simp [castFin])
      simp [p, this, hp_raw.2.2.1]
    · intro i
      let i' : Fin (k - 1 + 1) := ⟨i.val, by omega⟩
      have h1 : castFin i.castSucc = i'.castSucc := Fin.ext rfl
      have h2 : castFin i.succ = i'.succ := Fin.ext rfl
      simp only [p, h1, h2]; exact hp_raw.2.2.2 i'
    · intro i hi0 hil
      have hi0' : castFin i ≠ 0 := fun h => hi0 (castFin.injective (h.trans (Fin.ext rfl)))
      have hil' : castFin i ≠ Fin.last (k - 1 + 1) := fun h =>
        hil (castFin.injective (h.trans (Fin.ext (by simp [castFin]))))
      dsimp only [p, p_raw]
      generalize castFin i = j at hi0' hil' ⊢
      refine Fin.cases (fun h _ => absurd rfl h) (fun j' _ hil' => ?_) j hi0' hil'
      simp only [Fin.cons_succ]
      by_cases hj'0 : j' = 0
      · subst hj'0; rw [hq.2.1]; exact Finset.mem_sdiff.mpr ⟨htA, htF⟩
      · have hj'l : j' ≠ Fin.last (k - 1) := fun h => hil' (by subst h; rfl)
        exact hqint j' hj'0 hj'l

/-- Any family of edges each having one end in a dense core `A` and the other in a set `S ⊇ A`
of vertices having `≥ Δ + 11` neighbors in `A` is `ℓ`-compatible (`EXACT.md` §3). -/
theorem compatible_family_of_core_and_strong [Fintype V] (G : SimpleGraph V)
    (A S : Finset V) (Δ ℓ : ℕ)
    (hℓ : 7 ≤ ℓ)
    (hdense : ∀ z ∈ A, A.card ≤ (A.filter (G.Adj z)).card + Δ + 1)
    (hstrong : ∀ u ∈ S, Δ + 11 ≤ (A.filter (G.Adj u)).card)
    (hsize : 2 * Δ + ℓ + 12 < A.card)
    (F : Finset (Sym2 V))
    (hFsub : F ⊆ G.edgeFinset)
    (hFend : ∀ e ∈ F, ∃ u ∈ S, ∃ a ∈ A, e = s(u, a)) :
    IsCompatibleFamily G ℓ F := by
  refine ⟨hFsub, fun e₁ h1 e₂ h2 hne => ?_⟩
  obtain ⟨u₁, hu₁S, a₁, ha₁A, rfl⟩ := hFend e₁ h1
  obtain ⟨u₂, hu₂S, a₂, ha₂A, rfl⟩ := hFend e₂ h2
  have hadj1 : G.Adj u₁ a₁ := SimpleGraph.mem_edgeFinset.mp (hFsub h1)
  have hadj2 : G.Adj u₂ a₂ := SimpleGraph.mem_edgeFinset.mp (hFsub h2)
  have haS : ∀ a ∈ A, Δ + 11 ≤ (A.filter (G.Adj a)).card := fun a ha => by
    have := hdense a ha; omega
  have hadj_case : ∀ (x v y : V), G.Adj x v → G.Adj v y → x ≠ y →
      Δ + 11 ≤ (A.filter (G.Adj x)).card → Δ + 11 ≤ (A.filter (G.Adj y)).card →
      Compatible G ℓ s(x, v) s(v, y) := by
    intro x v y hxv hvy hxy hxdeg hydeg
    let Forb : Finset V := {v}
    obtain ⟨p, hp, hpint⟩ := exists_simple_path_between_strong G A Forb Δ hdense (k := ℓ - 2)
      (by omega) (by simp [Forb]; omega) hxy.symm (by simp [Forb]; omega) (by simp [Forb]; omega)
    refine compatible_of_adjacent_edges_path (by omega) hxv hvy hxy hp ?_
    intro j
    by_cases hj0 : j = 0
    · subst hj0; rw [hp.2.1]; exact hvy.ne.symm
    · by_cases hjl : j = Fin.last (ℓ - 2)
      · subst hjl; rw [hp.2.2.1]; exact hxv.ne
      · have hmem := (Finset.mem_sdiff.mp (hpint j hj0 hjl)).2
        simpa [Forb] using hmem
  by_cases h11 : u₁ = u₂
  · subst h11
    have hne' : a₁ ≠ a₂ := fun h => hne (by rw [h])
    simpa only [Sym2.eq_swap] using
      hadj_case a₁ u₁ a₂ hadj1.symm hadj2 hne' (haS a₁ ha₁A) (haS a₂ ha₂A)
  · by_cases h12 : u₁ = a₂
    · subst h12
      have hne' : a₁ ≠ u₂ := fun h => hne (by rw [h, Sym2.eq_swap])
      simpa only [Sym2.eq_swap] using
        hadj_case a₁ u₁ u₂ hadj1.symm hadj2.symm hne' (haS a₁ ha₁A) (hstrong u₂ hu₂S)
    · by_cases h21 : a₁ = u₂
      · subst h21
        have hne' : u₁ ≠ a₂ := fun h => hne (by rw [h, Sym2.eq_swap])
        exact hadj_case u₁ a₁ a₂ hadj1 hadj2 hne' (hstrong u₁ hu₁S) (haS a₂ ha₂A)
      · by_cases h22 : a₁ = a₂
        · subst h22
          have hne' : u₁ ≠ u₂ := h11
          simpa [Sym2.eq_swap] using
            hadj_case u₁ a₁ u₂ hadj1 hadj2.symm hne' (hstrong u₁ hu₁S) (hstrong u₂ hu₂S)
        · let F₁ : Finset V := {u₁, u₂}
          have hF₁ : F₁.card ≤ 2 := Finset.card_le_two
          obtain ⟨p₁, hp₁, hp₁int⟩ := exists_simple_path_in_core G A F₁ Δ hdense (k := 2)
            le_rfl (by omega) ha₁A ha₂A h22
          let w₁ := p₁ 1
          have hw₁_mem : w₁ ∈ A \ F₁ := hp₁int 1 (by decide) (by decide)
          let F₂ : Finset V := {a₁, a₂, w₁}
          have hF₂ : F₂.card ≤ 3 :=
            (Finset.card_insert_le _ _).trans (by linarith [Finset.card_le_two (a := a₂) (b := w₁)])
          obtain ⟨p₂, hp₂, hp₂int⟩ := exists_simple_path_between_strong G A F₂ Δ hdense
            (k := ℓ - 4) (by omega) (by omega) (Ne.symm h11)
            (by have := hstrong u₂ hu₂S; omega) (by have := hstrong u₁ hu₁S; omega)
          have hcomp := compatible_of_disjoint_edges_paths (L₁ := 2) (L₂ := ℓ - 4) (ℓ := ℓ)
            (by omega) (by omega) (by omega) hadj1 hadj2.symm h12 hp₁
            (fun i => by
              fin_cases i
              · change p₁ 0 ≠ u₁; rw [hp₁.2.1]; exact hadj1.ne.symm
              · change w₁ ≠ u₁; intro h; exact (Finset.mem_sdiff.mp hw₁_mem).2 (by simp [F₁, h])
              · change p₁ (Fin.last 2) ≠ u₁; rw [hp₁.2.2.1]; exact Ne.symm h12)
            hp₂
            (fun j => by
              by_cases hj0 : j = 0
              · subst hj0; rw [hp₂.2.1]; exact hadj2.ne
              · by_cases hjl : j = Fin.last (ℓ - 4)
                · subst hjl; rw [hp₂.2.2.1]; exact h12
                · intro h; exact (Finset.mem_sdiff.mp (hp₂int j hj0 hjl)).2 (by simp [F₂, h]))
            (fun i j => by
              by_cases hj0 : j = 0
              · subst hj0; rw [hp₂.2.1]
                fin_cases i
                · change p₁ 0 ≠ u₂; rw [hp₁.2.1]; exact h21
                · change w₁ ≠ u₂; intro h; exact (Finset.mem_sdiff.mp hw₁_mem).2 (by simp [F₁, h])
                · change p₁ (Fin.last 2) ≠ u₂; rw [hp₁.2.2.1]; exact hadj2.ne.symm
              · by_cases hjl : j = Fin.last (ℓ - 4)
                · subst hjl; rw [hp₂.2.2.1]
                  fin_cases i
                  · change p₁ 0 ≠ u₁; rw [hp₁.2.1]; exact hadj1.ne.symm
                  · change w₁ ≠ u₁; intro h; exact (Finset.mem_sdiff.mp hw₁_mem).2 (by simp [F₁, h])
                  · change p₁ (Fin.last 2) ≠ u₁; rw [hp₁.2.2.1]; exact Ne.symm h12
                · have hnotF₂ := (Finset.mem_sdiff.mp (hp₂int j hj0 hjl)).2
                  fin_cases i
                  · change p₁ 0 ≠ p₂ j; rw [hp₁.2.1]; intro h; exact hnotF₂ (by simp [F₂, ← h])
                  · change w₁ ≠ p₂ j; intro h; exact hnotF₂ (by simp [F₂, w₁, ← h])
                  · change p₁ (Fin.last 2) ≠ p₂ j; rw [hp₁.2.2.1]; intro h; exact hnotF₂ (by simp [F₂, ← h]))
          simpa only [Sym2.eq_swap] using hcomp

/-- All edges inside a dense vertex set `C` form an `ℓ`-compatible family. -/
theorem compatible_of_dense_core [Fintype V] (G : SimpleGraph V) (C : Finset V) (Δ ℓ : ℕ)
    (hℓ : 7 ≤ ℓ)
    (hdense : ∀ z ∈ C, C.card ≤ (C.filter (G.Adj z)).card + Δ + 1)
    (hsize : 2 * Δ + ℓ + 12 < C.card) :
    IsCompatibleFamily G ℓ (inducedOn G C).edgeFinset := by
  apply compatible_family_of_core_and_strong G C C Δ ℓ hℓ hdense
    (fun u hu => by have := hdense u hu; omega) hsize (inducedOn G C).edgeFinset
    (fun e he => by
      induction e using Sym2.ind with
      | _ u v =>
          rw [mem_inducedOn_edgeFinset] at he
          exact SimpleGraph.mem_edgeFinset.mpr he.1)
  intro e he
  induction e using Sym2.ind with
  | _ u v =>
      rw [mem_inducedOn_edgeFinset] at he
      exact ⟨u, he.2.1, v, he.2.2, rfl⟩

/-- `EXACT.md` §4 implication (5): for incompatible internal mates `s(a, a') ∈ E(A)`,
`s(b, b') ∈ E(B)` and any set `U` disjoint from `A ∪ B` of vertices having `≥ Δ + 11` neighbors
in both `A` and `B`, `LabelCond` holds on `U.filter (G.Adj ·)`. -/
theorem label_implication_five (G : SimpleGraph V) (A B U : Finset V) (Δ ℓ : ℕ)
    (hℓ : 7 ≤ ℓ)
    (hAB : Disjoint A B) (hUA : Disjoint U A) (hUB : Disjoint U B)
    (hdenseA : ∀ z ∈ A, A.card ≤ (A.filter (G.Adj z)).card + Δ + 1)
    (hdenseB : ∀ z ∈ B, B.card ≤ (B.filter (G.Adj z)).card + Δ + 1)
    (hsizeA : 2 * Δ + ℓ + 12 < A.card)
    (hsizeB : 2 * Δ + ℓ + 12 < B.card)
    (hU_A : ∀ u ∈ U, Δ + 11 ≤ (A.filter (G.Adj u)).card)
    (hU_B : ∀ u ∈ U, Δ + 11 ≤ (B.filter (G.Adj u)).card)
    {a a' b b' : V} (ha : a ∈ A) (ha' : a' ∈ A) (hb : b ∈ B) (hb' : b' ∈ B)
    (haa' : G.Adj a a') (hbb' : G.Adj b b')
    (hinc : ¬ Compatible G ℓ s(a, a') s(b, b')) :
    LabelCond (U.filter (G.Adj a)) (U.filter (G.Adj a'))
      (U.filter (G.Adj b)) (U.filter (G.Adj b')) := by
  have hdir : ∀ (A₁ B₁ : Finset V), Disjoint A₁ B₁ → Disjoint U A₁ → Disjoint U B₁ →
      (∀ z ∈ B₁, B₁.card ≤ (B₁.filter (G.Adj z)).card + Δ + 1) →
      2 * Δ + ℓ + 12 < B₁.card →
      (∀ u ∈ U, Δ + 11 ≤ (B₁.filter (G.Adj u)).card) →
      ∀ {u₁ u₂ v₁ v₂ : V}, u₁ ∈ A₁ → u₂ ∈ A₁ → v₁ ∈ B₁ → v₂ ∈ B₁ →
        G.Adj u₁ u₂ → G.Adj v₁ v₂ → ¬ Compatible G ℓ s(u₁, u₂) s(v₁, v₂) →
        ∀ x ∈ U.filter (G.Adj u₁), x ∈ U.filter (G.Adj v₁) →
        ∀ y ∈ U.filter (G.Adj u₂), y = x := by
    intro A₁ B₁ hD1 hDUA hDUB hdenB hsB hUB₁ u₁ u₂ v₁ v₂ hu₁ hu₂ hv₁ hv₂
      hu12 hv12 hnc x hx1 hxv1 y hy2
    by_contra hyx
    rw [Finset.mem_filter] at hx1 hxv1 hy2
    have hxU : x ∈ U := hx1.1
    have hyU : y ∈ U := hy2.1
    have hyB : y ∉ B₁ := Finset.disjoint_left.mp hDUB hyU
    have hxA : x ∉ A₁ := Finset.disjoint_left.mp hDUA hxU
    have hyA : y ∉ A₁ := Finset.disjoint_left.mp hDUA hyU
    have hxB : x ∉ B₁ := Finset.disjoint_left.mp hDUB hxU
    let Forb : Finset V := {v₁}
    obtain ⟨q, hq, hqint⟩ := exists_simple_path_strong_to_core G B₁ Forb Δ hdenB
      (k := ℓ - 5) (by omega) (by simp [Forb]; omega) hyB hv₂
      (by have := hUB₁ y hyU; simp [Forb]; omega)
    have hq_no_u2 : ∀ j : Fin (ℓ - 5 + 1), q j ≠ u₂ := by
      intro j h
      by_cases hj0 : j = 0
      · subst hj0; rw [hq.2.1] at h; exact hyA (h ▸ hu₂)
      · by_cases hjl : j = Fin.last (ℓ - 5)
        · subst hjl; rw [hq.2.2.1] at h; exact Finset.disjoint_left.mp hD1 hu₂ (h ▸ hv₂)
        · exact Finset.disjoint_left.mp hD1 hu₂ (h ▸ (Finset.mem_sdiff.mp (hqint j hj0 hjl)).1)
    let p₁ : Fin (ℓ - 5 + 2) → V := Fin.cons u₂ q
    have hp₁ : IsSimplePath G (ℓ - 5 + 1) u₂ v₂ p₁ :=
      isSimplePath_cons hy2.2 hq hq_no_u2
    let p₂ : Fin 3 → V := ![v₁, x, u₁]
    have hp₂ : IsSimplePath G 2 v₁ u₁ p₂ := by
      refine ⟨?_, rfl, rfl, ?_⟩
      · intro i j hij; fin_cases i <;> fin_cases j <;> simp [p₂] at hij ⊢
        · exact absurd hij.symm (fun h => hxB (h ▸ hv₁))
        · exact absurd hij (fun h => Finset.disjoint_left.mp hD1 hu₁ (h ▸ hv₁))
        · exact absurd hij (fun h => hxB (h ▸ hv₁))
        · exact absurd hij (fun h => hxA (h ▸ hu₁))
        · exact absurd hij.symm (fun h => Finset.disjoint_left.mp hD1 hu₁ (h ▸ hv₁))
        · exact absurd hij.symm (fun h => hxA (h ▸ hu₁))
      · intro i; fin_cases i
        · exact hxv1.2
        · exact hx1.2.symm
    have hcomp := compatible_of_disjoint_edges_paths (L₁ := ℓ - 5 + 1) (L₂ := 2) (ℓ := ℓ)
      (by omega) (by omega) (by omega) hu12 hv12.symm
      (fun h => Finset.disjoint_left.mp hD1 hu₁ (h ▸ hv₂))
      hp₁
      (fun i => by
        refine Fin.cases (by simp [p₁]; exact hu12.ne.symm) (fun j => ?_) i
        simp only [p₁, Fin.cons_succ]
        by_cases hj0 : j = 0
        · subst hj0; rw [hq.2.1]; exact fun h => hyA (h ▸ hu₁)
        · by_cases hjl : j = Fin.last (ℓ - 5)
          · subst hjl; rw [hq.2.2.1]; exact fun h => Finset.disjoint_left.mp hD1 hu₁ (h ▸ hv₂)
          · exact fun h => Finset.disjoint_left.mp hD1 hu₁ (h ▸ (Finset.mem_sdiff.mp (hqint j hj0 hjl)).1))
      hp₂
      (fun j => by
        fin_cases j <;> intro h <;> simp [p₂] at h
        · exact hv12.ne h
        · exact hxB (h ▸ hv₂)
        · exact Finset.disjoint_left.mp hD1 hu₁ (h ▸ hv₂))
      (fun i j => by
        refine Fin.cases ?_ (fun i' => ?_) i
        · simp only [p₁, Fin.cons_zero]
          fin_cases j <;> intro h <;> simp [p₂] at h
          · exact Finset.disjoint_left.mp hD1 hu₂ (h ▸ hv₁)
          · exact hxA (h ▸ hu₂)
          · exact hu12.ne.symm h
        · simp only [p₁, Fin.cons_succ]
          by_cases hi'0 : i' = 0
          · subst hi'0; rw [hq.2.1]
            fin_cases j <;> intro h <;> simp [p₂] at h
            · exact hyB (h ▸ hv₁)
            · exact hyx h
            · exact hyA (h ▸ hu₁)
          · by_cases hi'l : i' = Fin.last (ℓ - 5)
            · subst hi'l; rw [hq.2.2.1]
              fin_cases j <;> intro h <;> simp [p₂] at h
              · exact hv12.ne.symm h
              · exact hxB (h.symm ▸ hv₂)
              · exact Finset.disjoint_left.mp hD1 hu₁ (h.symm ▸ hv₂)
            · have hm := hqint i' hi'0 hi'l
              rw [Finset.mem_sdiff] at hm
              fin_cases j <;> intro h <;> simp [p₂] at h
              · exact hm.2 (by simp [Forb, h])
              · exact hxB (h ▸ hm.1)
              · exact Finset.disjoint_left.mp hD1 hu₁ (h ▸ hm.1))
    rw [Sym2.eq_swap (a := v₂) (b := v₁)] at hcomp
    exact hnc hcomp
  have hAB_sym : Disjoint B A := hAB.symm
  have hnc_ab' : ¬ Compatible G ℓ s(a, a') s(b', b) := by
    rw [Sym2.eq_swap (a := b') (b := b)]; exact hinc
  have hnc_a'b : ¬ Compatible G ℓ s(a', a) s(b, b') := by
    rw [Sym2.eq_swap (a := a') (b := a)]; exact hinc
  have hnc_a'b' : ¬ Compatible G ℓ s(a', a) s(b', b) := by
    rw [Sym2.eq_swap (a := a') (b := a), Sym2.eq_swap (a := b') (b := b)]; exact hinc
  have hnc_ba : ¬ Compatible G ℓ s(b, b') s(a, a') := fun h => hinc h.symm
  have hnc_b'a : ¬ Compatible G ℓ s(b', b) s(a, a') := fun h => hnc_ab' h.symm
  have hnc_ba' : ¬ Compatible G ℓ s(b, b') s(a', a) := fun h => hnc_a'b h.symm
  have hnc_b'a' : ¬ Compatible G ℓ s(b', b) s(a', a) := fun h => hnc_a'b' h.symm
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x hxa hxb y hy
    rw [Finset.mem_union] at hy; rw [Finset.mem_singleton]
    rcases hy with hya' | hyb'
    · exact hdir A B hAB hUA hUB hdenseB hsizeB hU_B ha ha' hb hb' haa' hbb' hinc x hxa hxb y hya'
    · exact hdir B A hAB_sym hUB hUA hdenseA hsizeA hU_A hb hb' ha ha' hbb' haa' hnc_ba x hxb hxa y hyb'
  · intro x hxa hxb' y hy
    rw [Finset.mem_union] at hy; rw [Finset.mem_singleton]
    rcases hy with hya' | hyb
    · exact hdir A B hAB hUA hUB hdenseB hsizeB hU_B ha ha' hb' hb haa' hbb'.symm hnc_ab' x hxa hxb' y hya'
    · exact hdir B A hAB_sym hUB hUA hdenseA hsizeA hU_A hb' hb ha ha' hbb'.symm haa' hnc_b'a x hxb' hxa y hyb
  · intro x hxa' hxb y hy
    rw [Finset.mem_union] at hy; rw [Finset.mem_singleton]
    rcases hy with hya | hyb'
    · exact hdir A B hAB hUA hUB hdenseB hsizeB hU_B ha' ha hb hb' haa'.symm hbb' hnc_a'b x hxa' hxb y hya
    · exact hdir B A hAB_sym hUB hUA hdenseA hsizeA hU_A hb hb' ha' ha hbb' haa'.symm hnc_ba' x hxb hxa' y hyb'
  · intro x hxa' hxb' y hy
    rw [Finset.mem_union] at hy; rw [Finset.mem_singleton]
    rcases hy with hya | hyb
    · exact hdir A B hAB hUA hUB hdenseB hsizeB hU_B ha' ha hb' hb haa'.symm hbb'.symm hnc_a'b' x hxa' hxb' y hya
    · exact hdir B A hAB_sym hUB hUA hdenseA hsizeA hU_A hb' hb ha' ha hbb'.symm haa'.symm hnc_b'a' x hxb' hxa' y hyb

/-- `EXACT.md` §5 endpoint cycle test: if `s(a, a') ∈ E(A)` and `s(b, b') ∈ E(B)` are
incompatible and there exist `x ∈ A \ {a, a'}`, `y ∈ B \ {b, b'}` with `a'x, xy` present,
then `a` is NOT adjacent to `b` (nor to `b'`). -/
theorem cycle_test_endpoint (G : SimpleGraph V) (A B : Finset V) (Δ ℓ : ℕ)
    (hℓ : 7 ≤ ℓ) (hAB : Disjoint A B)
    (hdenseB : ∀ z ∈ B, B.card ≤ (B.filter (G.Adj z)).card + Δ + 1)
    (hsizeB : 2 * Δ + ℓ + 10 < B.card)
    {a a' b b' x y : V}
    (ha : a ∈ A) (ha' : a' ∈ A) (hb : b ∈ B) (hb' : b' ∈ B)
    (hxA : x ∈ A) (hxa : x ≠ a) (hxa' : x ≠ a')
    (hyB : y ∈ B) (hyb : y ≠ b) (hyb' : y ≠ b')
    (haa' : G.Adj a a') (hbb' : G.Adj b b')
    (ha'x : G.Adj a' x) (hxy : G.Adj x y)
    (hinc : ¬ Compatible G ℓ s(a, a') s(b, b')) :
    ¬ G.Adj a b := by
  intro hab
  let Forb : Finset V := {b}
  obtain ⟨q, hq, hqint⟩ := exists_simple_path_in_core G B Forb Δ hdenseB
    (k := ℓ - 5) (by omega) (by simp [Forb]; omega) hb' hyB hyb'.symm
  have hq_in_B : ∀ j : Fin (ℓ - 5 + 1), q j ∈ B := fun j => by
    by_cases hj0 : j = 0
    · subst hj0; rw [hq.2.1]; exact hb'
    · by_cases hjl : j = Fin.last (ℓ - 5)
      · subst hjl; rw [hq.2.2.1]; exact hyB
      · exact (Finset.mem_sdiff.mp (hqint j hj0 hjl)).1
  have hq_no_b : ∀ j : Fin (ℓ - 5 + 1), q j ≠ b := fun j => by
    by_cases hj0 : j = 0
    · subst hj0; rw [hq.2.1]; exact hbb'.ne.symm
    · by_cases hjl : j = Fin.last (ℓ - 5)
      · subst hjl; rw [hq.2.2.1]; exact hyb
      · intro h; exact (Finset.mem_sdiff.mp (hqint j hj0 hjl)).2 (by simp [Forb, h])
  have hq_no_x : ∀ j : Fin (ℓ - 5 + 1), q j ≠ x := fun j h =>
    Finset.disjoint_left.mp hAB hxA (h ▸ hq_in_B j)
  obtain ⟨q1, hq1, hq1_vals⟩ := isSimplePath_snoc hq hxy.symm hq_no_x
  have hq1_no_a' : ∀ j : Fin (ℓ - 5 + 2), q1 j ≠ a' := fun j h => by
    rcases hq1_vals j with hx_eq | ⟨j', hj'⟩
    · exact hxa' (hx_eq.symm.trans h)
    · exact Finset.disjoint_left.mp hAB ha' (h ▸ hj' ▸ hq_in_B j')
  obtain ⟨p₂, hp₂, hp₂_vals⟩ := isSimplePath_snoc hq1 ha'x.symm hq1_no_a'
  let p₁ : Fin 2 → V := ![a, b]
  have hp₁ : IsSimplePath G 1 a b p₁ := by
    refine ⟨?_, rfl, rfl, fun i => by fin_cases i; exact hab⟩
    intro i j hij; fin_cases i <;> fin_cases j <;> simp [p₁] at hij ⊢
    · exact absurd hij hab.ne
    · exact absurd hij.symm hab.ne
  have hp₂_mem : ∀ j : Fin (ℓ - 5 + 3),
      p₂ j = a' ∨ p₂ j = x ∨ ∃ j' : Fin (ℓ - 5 + 1), p₂ j = q j' := by
    intro j
    rcases hp₂_vals j with h | ⟨j₁, hj₁⟩
    · exact Or.inl h
    · rcases hq1_vals j₁ with h | ⟨j₂, hj₂⟩
      · exact Or.inr (Or.inl (hj₁.trans h))
      · exact Or.inr (Or.inr ⟨j₂, hj₁.trans hj₂⟩)
  have hcomp := compatible_of_disjoint_edges_paths (L₁ := 1) (L₂ := ℓ - 5 + 2) (ℓ := ℓ)
    le_rfl (by omega) (by omega) haa'.symm hbb'
    (fun h => Finset.disjoint_left.mp hAB ha' (h ▸ hb))
    hp₁
    (fun i => by
      fin_cases i
      · exact haa'.ne
      · exact fun h => Finset.disjoint_left.mp hAB ha' (h ▸ hb))
    hp₂
    (fun j h => by
      rcases hp₂_mem j with h1 | h2 | ⟨j', hj'⟩
      · exact Finset.disjoint_left.mp hAB ha' (h1 ▸ h ▸ hb)
      · exact Finset.disjoint_left.mp hAB hxA (h2 ▸ h ▸ hb)
      · exact hq_no_b j' (hj'.symm.trans h))
    (fun i j hij => by
      fin_cases i
      · simp [p₁] at hij
        rcases hp₂_mem j with h1 | h2 | ⟨j', hj'⟩
        · exact haa'.ne (hij.trans h1)
        · exact hxa (h2.symm.trans hij.symm)
        · exact Finset.disjoint_left.mp hAB ha (hij.trans hj' ▸ hq_in_B j')
      · simp [p₁] at hij
        rcases hp₂_mem j with h1 | h2 | ⟨j', hj'⟩
        · exact Finset.disjoint_left.mp hAB ha' (h1.symm.trans hij.symm ▸ hb)
        · exact Finset.disjoint_left.mp hAB hxA (h2.symm.trans hij.symm ▸ hb)
        · exact hq_no_b j' (hj'.symm.trans hij.symm))
  rw [Sym2.eq_swap (a := a') (b := a)] at hcomp
  exact hinc hcomp

/-- `EXACT.md` §5 first cycle test (non-endpoint case): if `s(a, a') ∈ E(A)` and `s(b, b') ∈ E(B)`
are incompatible, `z ∈ B \ {b, b'}` sees both `a` and `b`, and there exist `x ∈ A \ {a, a'}`,
`y ∈ B \ {b, b', z}` with `a'x, xy, b'y` present, then `False`. -/
theorem cycle_test_crossing (G : SimpleGraph V) (A B : Finset V) (Δ ℓ : ℕ)
    (hℓ : 7 ≤ ℓ) (hAB : Disjoint A B)
    (hdenseA : ∀ z ∈ A, A.card ≤ (A.filter (G.Adj z)).card + Δ + 1)
    (hsizeA : 2 * Δ + ℓ + 10 < A.card)
    {a a' b b' z x y : V}
    (ha : a ∈ A) (ha' : a' ∈ A) (hb : b ∈ B) (hb' : b' ∈ B)
    (hzB : z ∈ B) (hzb : z ≠ b) (hzb' : z ≠ b')
    (hxA : x ∈ A) (hxa : x ≠ a) (hxa' : x ≠ a')
    (hyB : y ∈ B) (hyb : y ≠ b) (hyb' : y ≠ b') (hyz : y ≠ z)
    (haa' : G.Adj a a') (hbb' : G.Adj b b')
    (haz : G.Adj a z) (hbz : G.Adj b z)
    (ha'x : G.Adj a' x) (hxy : G.Adj x y) (hb'y : G.Adj b' y)
    (hinc : ¬ Compatible G ℓ s(a, a') s(b, b')) : False := by
  let p₁ : Fin 3 → V := ![a, z, b]
  have hp₁ : IsSimplePath G 2 a b p₁ := by
    refine ⟨?_, rfl, rfl, ?_⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp [p₁] at hij ⊢
      · exact absurd hij haz.ne
      · exact absurd hij (fun h => Finset.disjoint_left.mp hAB ha (h ▸ hb))
      · exact absurd hij.symm haz.ne
      · exact absurd hij hzb
      · exact absurd hij.symm (fun h => Finset.disjoint_left.mp hAB ha (h ▸ hb))
      · exact absurd hij.symm hzb
    · intro i; fin_cases i
      · exact haz
      · exact hbz.symm
  have hp₂_ex : ∃ p₂ : Fin (ℓ - 4 + 1) → V,
      IsSimplePath G (ℓ - 4) b' a' p₂ ∧
      ∀ j : Fin (ℓ - 4 + 1), p₂ j = b' ∨ p₂ j = y ∨ (p₂ j ∈ A ∧ p₂ j ≠ a) := by
    by_cases h7 : ℓ = 7
    · subst h7
      let p₂ : Fin 4 → V := ![b', y, x, a']
      refine ⟨p₂, ⟨?_, rfl, rfl, ?_⟩, ?_⟩
      · intro i j hij; fin_cases i <;> fin_cases j <;> simp [p₂] at hij ⊢
        · exact absurd hij.symm hyb'
        · exact absurd hij (fun h => Finset.disjoint_left.mp hAB hxA (h ▸ hb'))
        · exact absurd hij (fun h => Finset.disjoint_left.mp hAB ha' (h ▸ hb'))
        · exact absurd hij hyb'
        · exact absurd hij (fun h => Finset.disjoint_left.mp hAB hxA (h ▸ hyB))
        · exact absurd hij (fun h => Finset.disjoint_left.mp hAB ha' (h ▸ hyB))
        · exact absurd hij.symm (fun h => Finset.disjoint_left.mp hAB hxA (h ▸ hb'))
        · exact absurd hij.symm (fun h => Finset.disjoint_left.mp hAB hxA (h ▸ hyB))
        · exact absurd hij hxa'
        · exact absurd hij.symm (fun h => Finset.disjoint_left.mp hAB ha' (h ▸ hb'))
        · exact absurd hij.symm (fun h => Finset.disjoint_left.mp hAB ha' (h ▸ hyB))
        · exact absurd hij.symm hxa'
      · intro i; fin_cases i
        · exact hb'y
        · exact hxy.symm
        · exact ha'x.symm
      · intro j; fin_cases j
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr ⟨hxA, hxa⟩)
        · exact Or.inr (Or.inr ⟨ha', haa'.ne.symm⟩)
    · have h8 : 8 ≤ ℓ := by omega
      let Forb : Finset V := {a}
      obtain ⟨q, hq, hqint⟩ := exists_simple_path_in_core G A Forb Δ hdenseA
        (k := ℓ - 6) (by omega) (by simp [Forb]; omega) hxA ha' hxa'
      have hq_mem : ∀ j : Fin (ℓ - 6 + 1), q j ∈ A ∧ q j ≠ a := fun j => by
        by_cases hj0 : j = 0
        · subst hj0; rw [hq.2.1]; exact ⟨hxA, hxa⟩
        · by_cases hjl : j = Fin.last (ℓ - 6)
          · subst hjl; rw [hq.2.2.1]; exact ⟨ha', haa'.ne.symm⟩
          · have hm := Finset.mem_sdiff.mp (hqint j hj0 hjl)
            exact ⟨hm.1, by simpa [Forb] using hm.2⟩
      have hq_no_y : ∀ j : Fin (ℓ - 6 + 1), q j ≠ y := fun j h =>
        Finset.disjoint_left.mp hAB (hq_mem j).1 (h ▸ hyB)
      let q1 : Fin (ℓ - 6 + 2) → V := Fin.cons y q
      have hq1 : IsSimplePath G (ℓ - 6 + 1) y a' q1 := isSimplePath_cons hxy.symm hq hq_no_y
      have hq1_no_b' : ∀ j : Fin (ℓ - 6 + 2), q1 j ≠ b' := fun j => by
        refine Fin.cases (by simp [q1]; exact hyb') (fun j' => ?_) j
        simp only [q1, Fin.cons_succ]
        exact fun h => Finset.disjoint_left.mp hAB (hq_mem j').1 (h ▸ hb')
      let p_raw : Fin (ℓ - 6 + 3) → V := Fin.cons b' q1
      have hp_raw : IsSimplePath G (ℓ - 6 + 2) b' a' p_raw := isSimplePath_cons hb'y hq1 hq1_no_b'
      let castFin : Fin (ℓ - 4 + 1) ≃ Fin (ℓ - 6 + 3) := finCongr (by omega)
      refine ⟨fun j => p_raw (castFin j),
        ⟨hp_raw.1.comp castFin.injective, ?_, ?_, ?_⟩, ?_⟩
      · have : castFin 0 = 0 := Fin.ext rfl; simp [this, hp_raw.2.1]
      · have : castFin (Fin.last (ℓ - 4)) = Fin.last (ℓ - 6 + 2) := Fin.ext (by simp [castFin])
        simp [this, hp_raw.2.2.1]
      · intro i
        let i' : Fin (ℓ - 6 + 2) := ⟨i.val, by omega⟩
        have h1 : castFin i.castSucc = i'.castSucc := Fin.ext rfl
        have h2 : castFin i.succ = i'.succ := Fin.ext rfl
        simp only [h1, h2]; exact hp_raw.2.2.2 i'
      · intro j
        dsimp only
        generalize castFin j = k
        refine Fin.cases (Or.inl rfl) (fun k1 => ?_) k
        refine Fin.cases (Or.inr (Or.inl rfl)) (fun k2 => Or.inr (Or.inr (hq_mem k2))) k1
  obtain ⟨p₂, hp₂, hp₂_mem⟩ := hp₂_ex
  have hcomp := compatible_of_disjoint_edges_paths (L₁ := 2) (L₂ := ℓ - 4) (ℓ := ℓ)
    (by omega) (by omega) (by omega) haa'.symm hbb'
    (fun h => Finset.disjoint_left.mp hAB ha' (h ▸ hb))
    hp₁
    (fun i => by
      fin_cases i
      · exact haa'.ne
      · exact fun h => Finset.disjoint_left.mp hAB ha' (h ▸ hzB)
      · exact fun h => Finset.disjoint_left.mp hAB ha' (h ▸ hb))
    hp₂
    (fun j h => by
      rcases hp₂_mem j with h1 | h2 | ⟨hA, _⟩
      · exact hbb'.ne (h.symm.trans h1)
      · exact hyb (h2.symm.trans h)
      · exact Finset.disjoint_left.mp hAB hA (h ▸ hb))
    (fun i j hij => by
      fin_cases i
      · simp [p₁] at hij
        rcases hp₂_mem j with h1 | h2 | ⟨_, hnea⟩
        · exact Finset.disjoint_left.mp hAB ha (hij.trans h1 ▸ hb')
        · exact Finset.disjoint_left.mp hAB ha (hij.trans h2 ▸ hyB)
        · exact hnea hij.symm
      · simp [p₁] at hij
        rcases hp₂_mem j with h1 | h2 | ⟨hA, _⟩
        · exact hzb' (hij.trans h1)
        · exact hyz (h2.symm.trans hij.symm)
        · exact Finset.disjoint_left.mp hAB hA (hij.symm ▸ hzB)
      · simp [p₁] at hij
        rcases hp₂_mem j with h1 | h2 | ⟨hA, _⟩
        · exact hbb'.ne (hij.trans h1)
        · exact hyb (h2.symm.trans hij.symm)
        · exact Finset.disjoint_left.mp hAB hA (hij.symm ▸ hb))
  rw [Sym2.eq_swap (a := a') (b := a)] at hcomp
  exact hinc hcomp

/-- `EXACT.md` §5 second & third cycle tests unified:
if `s(a, a') ∈ E(A)` and `s(b, w)` (`b ∈ B`, `w ∉ A`, `w ≠ b`) are incompatible,
and `w` has at least `3` neighbors in `A`, then for every `z ∈ B` with `G.Adj a z` and `z ≠ w`,
we have `z ≠ b` and `¬ G.Adj b z`. -/
theorem cycle_test_active (G : SimpleGraph V) (A B : Finset V) (Δ ℓ : ℕ)
    (hℓ : 7 ≤ ℓ) (hAB : Disjoint A B)
    (hdenseA : ∀ z ∈ A, A.card ≤ (A.filter (G.Adj z)).card + Δ + 1)
    (hsizeA : 2 * Δ + ℓ + 10 < A.card)
    {a a' b w z : V}
    (ha : a ∈ A) (ha' : a' ∈ A) (hb : b ∈ B) (hwA : w ∉ A)
    (hzB : z ∈ B) (hzw : z ≠ w)
    (haa' : G.Adj a a') (hbw : G.Adj b w) (haz : G.Adj a z)
    (hw_deg : 3 ≤ (A.filter (G.Adj w)).card)
    (hinc : ¬ Compatible G ℓ s(a, a') s(b, w)) :
    z ≠ b ∧ ¬ G.Adj b z := by
  have hne_t : ((A.filter (G.Adj w)) \ ({a, a'} : Finset V)).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]; intro hemp
    have h1 := Finset.card_le_card (Finset.sdiff_eq_empty_iff_subset.mp hemp)
    have h2 : ({a, a'} : Finset V).card ≤ 2 := Finset.card_le_two
    omega
  obtain ⟨t, ht⟩ := hne_t
  rw [Finset.mem_sdiff, Finset.mem_filter] at ht
  have htA : t ∈ A := ht.1.1
  have hwt : G.Adj w t := ht.1.2
  have hta : t ≠ a := fun h => ht.2 (by simp [h])
  have hta' : t ≠ a' := fun h => ht.2 (by simp [h])
  have build_p2 : ∀ (k : ℕ), 3 ≤ k → k ≤ ℓ →
      ∃ p₂ : Fin (k + 1) → V, IsSimplePath G k w a' p₂ ∧
        ∀ j : Fin (k + 1), p₂ j = w ∨ (p₂ j ∈ A ∧ p₂ j ≠ a) := by
    intro k hk3 hkle
    let Forb : Finset V := {a}
    obtain ⟨q, hq, hqint⟩ := exists_simple_path_in_core G A Forb Δ hdenseA
      (k := k - 1) (by omega) (by simp [Forb]; omega) htA ha' hta'
    have hq_mem : ∀ j : Fin (k - 1 + 1), q j ∈ A ∧ q j ≠ a := fun j => by
      by_cases hj0 : j = 0
      · subst hj0; rw [hq.2.1]; exact ⟨htA, hta⟩
      · by_cases hjl : j = Fin.last (k - 1)
        · subst hjl; rw [hq.2.2.1]; exact ⟨ha', haa'.ne.symm⟩
        · have hm := Finset.mem_sdiff.mp (hqint j hj0 hjl)
          exact ⟨hm.1, by simpa [Forb] using hm.2⟩
    have hq_no_w : ∀ j : Fin (k - 1 + 1), q j ≠ w := fun j h => hwA (h ▸ (hq_mem j).1)
    let p_raw : Fin (k - 1 + 2) → V := Fin.cons w q
    have hp_raw : IsSimplePath G (k - 1 + 1) w a' p_raw := isSimplePath_cons hwt hq hq_no_w
    let castFin : Fin (k + 1) ≃ Fin (k - 1 + 2) := finCongr (by omega)
    refine ⟨fun j => p_raw (castFin j), ⟨hp_raw.1.comp castFin.injective, ?_, ?_, ?_⟩, ?_⟩
    · have : castFin 0 = 0 := Fin.ext rfl; simp [this, hp_raw.2.1]
    · have : castFin (Fin.last k) = Fin.last (k - 1 + 1) := Fin.ext (by simp [castFin])
      simp [this, hp_raw.2.2.1]
    · intro i
      let i' : Fin (k - 1 + 1) := ⟨i.val, by omega⟩
      have h1 : castFin i.castSucc = i'.castSucc := Fin.ext rfl
      have h2 : castFin i.succ = i'.succ := Fin.ext rfl
      simp only [h1, h2]; exact hp_raw.2.2.2 i'
    · intro j
      dsimp only
      generalize castFin j = m
      refine Fin.cases (Or.inl rfl) (fun m' => Or.inr (hq_mem m')) m
  constructor
  · intro hzb
    subst hzb
    obtain ⟨p₂, hp₂, hp₂_mem⟩ := build_p2 (ℓ - 3) (by omega) (by omega)
    let p₁ : Fin 2 → V := ![a, z]
    have hp₁ : IsSimplePath G 1 a z p₁ := by
      refine ⟨?_, rfl, rfl, fun i => by fin_cases i; exact haz⟩
      intro i j hij; fin_cases i <;> fin_cases j <;> simp [p₁] at hij ⊢
      · exact absurd hij haz.ne
      · exact absurd hij.symm haz.ne
    have hcomp := compatible_of_disjoint_edges_paths (L₁ := 1) (L₂ := ℓ - 3) (ℓ := ℓ)
      le_rfl (by omega) (by omega) haa'.symm hbw
      (fun h => Finset.disjoint_left.mp hAB ha' (h ▸ hb))
      hp₁
      (fun i => by
        fin_cases i
        · exact haa'.ne
        · exact fun h => Finset.disjoint_left.mp hAB ha' (h ▸ hb))
      hp₂
      (fun j h => by
        rcases hp₂_mem j with h1 | ⟨hA, _⟩
        · exact hbw.ne (h.symm.trans h1)
        · exact Finset.disjoint_left.mp hAB hA (h ▸ hb))
      (fun i j hij => by
        fin_cases i
        · simp [p₁] at hij
          rcases hp₂_mem j with h1 | ⟨_, hnea⟩
          · exact hwA (hij.trans h1 ▸ ha)
          · exact hnea hij.symm
        · simp [p₁] at hij
          rcases hp₂_mem j with h1 | ⟨hA, _⟩
          · exact hbw.ne (hij.trans h1)
          · exact Finset.disjoint_left.mp hAB hA (hij.symm ▸ hb))
    rw [Sym2.eq_swap (a := a') (b := a)] at hcomp
    exact hinc hcomp
  · intro hbz
    obtain ⟨p₂, hp₂, hp₂_mem⟩ := build_p2 (ℓ - 4) (by omega) (by omega)
    let p₁ : Fin 3 → V := ![a, z, b]
    have hp₁ : IsSimplePath G 2 a b p₁ := by
      refine ⟨?_, rfl, rfl, ?_⟩
      · intro i j hij; fin_cases i <;> fin_cases j <;> simp [p₁] at hij ⊢
        · exact absurd hij haz.ne
        · exact absurd hij (fun h => Finset.disjoint_left.mp hAB ha (h ▸ hb))
        · exact absurd hij.symm haz.ne
        · exact absurd hij hbz.ne.symm
        · exact absurd hij.symm (fun h => Finset.disjoint_left.mp hAB ha (h ▸ hb))
        · exact absurd hij.symm hbz.ne.symm
      · intro i; fin_cases i
        · exact haz
        · exact hbz.symm
    have hcomp := compatible_of_disjoint_edges_paths (L₁ := 2) (L₂ := ℓ - 4) (ℓ := ℓ)
      (by omega) (by omega) (by omega) haa'.symm hbw
      (fun h => Finset.disjoint_left.mp hAB ha' (h ▸ hb))
      hp₁
      (fun i => by
        fin_cases i
        · exact haa'.ne
        · exact fun h => Finset.disjoint_left.mp hAB ha' (h ▸ hzB)
        · exact fun h => Finset.disjoint_left.mp hAB ha' (h ▸ hb))
      hp₂
      (fun j h => by
        rcases hp₂_mem j with h1 | ⟨hA, _⟩
        · exact hbw.ne (h.symm.trans h1)
        · exact Finset.disjoint_left.mp hAB hA (h ▸ hb))
      (fun i j hij => by
        fin_cases i
        · simp [p₁] at hij
          rcases hp₂_mem j with h1 | ⟨_, hnea⟩
          · exact hwA (hij.trans h1 ▸ ha)
          · exact hnea hij.symm
        · simp [p₁] at hij
          rcases hp₂_mem j with h1 | ⟨hA, _⟩
          · exact hzw (hij.trans h1)
          · exact Finset.disjoint_left.mp hAB hA (hij.symm ▸ hzB)
        · simp [p₁] at hij
          rcases hp₂_mem j with h1 | ⟨hA, _⟩
          · exact hbw.ne (hij.trans h1)
          · exact Finset.disjoint_left.mp hAB hA (hij.symm ▸ hb))
    rw [Sym2.eq_swap (a := a') (b := a)] at hcomp
    exact hinc hcomp

/-- `EXACT.md` §6 crossing-edge killer: if `c ∈ A'`, `d ∈ B'` are adjacent across the cut
with cut vertex `v`, then any `aa'` in `A' \ {c}` whose ends see `c, v` and any `bb'` in
`B' \ {d}` whose ends see `d, v` are `ℓ`-compatible (`a, a', c, d, b', b, v, a`, lengthening
`a'c` in `A'` when `ℓ ≥ 9`). -/
theorem compatible_across_cut_with_crossing (G : SimpleGraph V) (A' B' : Finset V) (v c d : V)
    (Δ ℓ : ℕ) (hℓ : 7 ≤ ℓ)
    (hAB : Disjoint A' B') (hvA : v ∉ A') (hvB : v ∉ B')
    (hcA : c ∈ A') (hdB : d ∈ B') (hcd : G.Adj c d)
    (hdenseA : ∀ z ∈ A', A'.card ≤ (A'.filter (G.Adj z)).card + Δ + 1)
    (hsizeA : 2 * Δ + ℓ + 10 < A'.card)
    {a a' b b' : V}
    (haA : a ∈ A') (ha'A : a' ∈ A') (hac : a ≠ c) (ha'c : a' ≠ c)
    (hbB : b ∈ B') (hb'B : b' ∈ B') (hbd : b ≠ d) (hb'd : b' ≠ d)
    (haa' : G.Adj a a') (ha'c_adj : G.Adj a' c) (hav : G.Adj a v)
    (hbb' : G.Adj b b') (hb'd_adj : G.Adj b' d) (hbv : G.Adj b v) :
    Compatible G ℓ s(a, a') s(b, b') := by
  have hp₁_ex : ∃ p₁ : Fin (ℓ - 5 + 1) → V,
      IsSimplePath G (ℓ - 5) a' d p₁ ∧
      ∀ i : Fin (ℓ - 5 + 1), p₁ i = d ∨ (p₁ i ∈ A' ∧ p₁ i ≠ a) := by
    by_cases h7 : ℓ = 7
    · subst h7
      let p₁ : Fin 3 → V := ![a', c, d]
      refine ⟨p₁, ⟨?_, rfl, rfl, ?_⟩, ?_⟩
      · intro i j hij; fin_cases i <;> fin_cases j <;> simp [p₁] at hij ⊢
        · exact absurd hij ha'c
        · exact absurd hij (fun h => Finset.disjoint_left.mp hAB ha'A (h ▸ hdB))
        · exact absurd hij.symm ha'c
        · exact absurd hij (fun h => Finset.disjoint_left.mp hAB hcA (h ▸ hdB))
        · exact absurd hij.symm (fun h => Finset.disjoint_left.mp hAB ha'A (h ▸ hdB))
        · exact absurd hij.symm (fun h => Finset.disjoint_left.mp hAB hcA (h ▸ hdB))
      · intro i; fin_cases i
        · exact ha'c_adj
        · exact hcd
      · intro i; fin_cases i
        · exact Or.inr ⟨ha'A, haa'.ne.symm⟩
        · exact Or.inr ⟨hcA, hac.symm⟩
        · exact Or.inl rfl
    · have h8 : 8 ≤ ℓ := by omega
      let Forb : Finset V := {a}
      obtain ⟨q, hq, hqint⟩ := exists_simple_path_in_core G A' Forb Δ hdenseA
        (k := ℓ - 6) (by omega) (by simp [Forb]; omega) ha'A hcA ha'c
      have hq_mem : ∀ j : Fin (ℓ - 6 + 1), q j ∈ A' ∧ q j ≠ a := fun j => by
        by_cases hj0 : j = 0
        · subst hj0; rw [hq.2.1]; exact ⟨ha'A, haa'.ne.symm⟩
        · by_cases hjl : j = Fin.last (ℓ - 6)
          · subst hjl; rw [hq.2.2.1]; exact ⟨hcA, hac.symm⟩
          · have hm := Finset.mem_sdiff.mp (hqint j hj0 hjl)
            exact ⟨hm.1, by simpa [Forb] using hm.2⟩
      have hq_no_d : ∀ j : Fin (ℓ - 6 + 1), q j ≠ d := fun j h =>
        Finset.disjoint_left.mp hAB (hq_mem j).1 (h ▸ hdB)
      obtain ⟨p_raw, hp_raw, hp_vals⟩ := isSimplePath_snoc hq hcd hq_no_d
      let castFin : Fin (ℓ - 5 + 1) ≃ Fin (ℓ - 6 + 2) := finCongr (by omega)
      refine ⟨fun i => p_raw (castFin i),
        ⟨hp_raw.1.comp castFin.injective, ?_, ?_, ?_⟩, ?_⟩
      · have : castFin 0 = 0 := Fin.ext rfl; simp [this, hp_raw.2.1]
      · have : castFin (Fin.last (ℓ - 5)) = Fin.last (ℓ - 6 + 1) := Fin.ext (by simp [castFin])
        simp [this, hp_raw.2.2.1]
      · intro i
        let i' : Fin (ℓ - 6 + 1) := ⟨i.val, by omega⟩
        have h1 : castFin i.castSucc = i'.castSucc := Fin.ext rfl
        have h2 : castFin i.succ = i'.succ := Fin.ext rfl
        simp only [h1, h2]; exact hp_raw.2.2.2 i'
      · intro i
        dsimp only
        rcases hp_vals (castFin i) with h | ⟨j, hj⟩
        · exact Or.inl h
        · exact Or.inr (hj ▸ hq_mem j)
  obtain ⟨p₁, hp₁, hp₁_mem⟩ := hp₁_ex
  have hp₁_no_b' : ∀ i : Fin (ℓ - 5 + 1), p₁ i ≠ b' := fun i h => by
    rcases hp₁_mem i with hd_eq | ⟨hA, _⟩
    · exact hb'd (h.symm.trans hd_eq)
    · exact Finset.disjoint_left.mp hAB hA (h ▸ hb'B)
  obtain ⟨p₁', hp₁', hp₁'_vals⟩ := isSimplePath_snoc hp₁ hb'd_adj.symm hp₁_no_b'
  let p₂ : Fin 3 → V := ![b, v, a]
  have hp₂ : IsSimplePath G 2 b a p₂ := by
    refine ⟨?_, rfl, rfl, ?_⟩
    · intro i j hij; fin_cases i <;> fin_cases j <;> simp [p₂] at hij ⊢
      · exact absurd hij hbv.ne
      · exact absurd hij (fun h => Finset.disjoint_left.mp hAB haA (h ▸ hbB))
      · exact absurd hij.symm hbv.ne
      · exact absurd hij hav.ne.symm
      · exact absurd hij.symm (fun h => Finset.disjoint_left.mp hAB haA (h ▸ hbB))
      · exact absurd hij.symm hav.ne.symm
    · intro i; fin_cases i
      · exact hbv
      · exact hav.symm
  have hp₁'_mem : ∀ i : Fin (ℓ - 5 + 2),
      p₁' i = b' ∨ p₁' i = d ∨ (p₁' i ∈ A' ∧ p₁' i ≠ a) := fun i => by
    rcases hp₁'_vals i with h | ⟨j, hj⟩
    · exact Or.inl h
    · rcases hp₁_mem j with h | h
      · exact Or.inr (Or.inl (hj.trans h))
      · exact Or.inr (Or.inr (hj ▸ h))
  have hcomp := compatible_of_disjoint_edges_paths (L₁ := ℓ - 5 + 1) (L₂ := 2) (ℓ := ℓ)
    (by omega) (by omega) (by omega) haa' hbb'.symm
    (fun h => Finset.disjoint_left.mp hAB haA (h ▸ hb'B))
    hp₁'
    (fun i h => by
      rcases hp₁'_mem i with h1 | h2 | ⟨_, hnea⟩
      · exact Finset.disjoint_left.mp hAB haA (h.symm.trans h1 ▸ hb'B)
      · exact Finset.disjoint_left.mp hAB haA (h.symm.trans h2 ▸ hdB)
      · exact hnea h)
    hp₂
    (fun j => by
      fin_cases j <;> intro h <;> simp [p₂] at h
      · exact hbb'.ne h
      · exact hvB (h ▸ hb'B)
      · exact Finset.disjoint_left.mp hAB haA (h ▸ hb'B))
    (fun i j hij => by
      fin_cases j
      · simp [p₂] at hij
        rcases hp₁'_mem i with h1 | h2 | ⟨hA, _⟩
        · exact hbb'.ne.symm (h1.symm.trans hij)
        · exact hbd (hij.symm.trans h2)
        · exact Finset.disjoint_left.mp hAB hA (hij ▸ hbB)
      · simp [p₂] at hij
        rcases hp₁'_mem i with h1 | h2 | ⟨hA, _⟩
        · exact hvB (hij.symm.trans h1 ▸ hb'B)
        · exact hvB (hij.symm.trans h2 ▸ hdB)
        · exact hvA (hij ▸ hA)
      · simp [p₂] at hij
        rcases hp₁'_mem i with h1 | h2 | ⟨_, hnea⟩
        · exact Finset.disjoint_left.mp hAB haA (hij.symm.trans h1 ▸ hb'B)
        · exact Finset.disjoint_left.mp hAB haA (hij.symm.trans h2 ▸ hdB)
        · exact hnea hij)
  simpa only [Sym2.eq_swap] using hcomp

end CycleConstructions

end RainbowSevenCycle
