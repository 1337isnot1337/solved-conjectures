/- Copyright of the original: the authors of google-deepmind/formal-papers.
   Adapted from google-deepmind/formal-papers, 1ca1e239307f2d2978b05c00ad3006539ebf7748,
   PaperLib/Combinatorics/GirthRamseyTheory/BernoulliGraph.lean and CycleGirth.lean.
   Apache-2.0, see ../LICENSE-formal-papers. Modified: selected lemmas only, moved to the namespace
   `WidthSurface`, and one expectation added at the end. -/
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Fintype.CardEmbedding
import Mathlib.Data.Nat.Choose.Cast

/-!
# Bernoulli weights and edge-sampled graphs

Finite weighted sums that stand for expectations over a random graph with independent edges.
-/

namespace WidthSurface

open Finset SimpleGraph

/-- The product Bernoulli weight `p ^ #A * (1 - p) ^ #(F \ A)` assigned to a finite set `A`
relative to an ambient finite ground set `F` with retention parameter `p : ℝ`. -/
def bernoulliWeight {α : Type*} [DecidableEq α] (p : ℝ) (F A : Finset α) : ℝ :=
  p ^ #A * (1 - p) ^ #(F \ A)

/-- Definitional expansion of `bernoulliWeight`. -/
theorem bernoulliWeight_def {α : Type*} [DecidableEq α] (p : ℝ) (F A : Finset α) :
    bernoulliWeight p F A = p ^ #A * (1 - p) ^ #(F \ A) := by
  rfl

/-- The Bernoulli subset weight of the empty subset `∅` relative to `F` is `(1 - p) ^ #F`. -/
@[simp, grind =]
theorem bernoulliWeight_empty_right {α : Type*} [DecidableEq α] (p : ℝ) (F : Finset α) :
    bernoulliWeight p F ∅ = (1 - p) ^ #F := by simp [bernoulliWeight]

/-- The Bernoulli subset weight of the full ground set `F` relative to `F` is `p ^ #F`. -/
@[simp, grind =]
theorem bernoulliWeight_self {α : Type*} [DecidableEq α] (p : ℝ) (F : Finset α) :
    bernoulliWeight p F F = p ^ #F := by simp [bernoulliWeight]

/-- For `0 ≤ p` and `p ≤ 1`, every Bernoulli subset weight `bernoulliWeight p F A` is
nonnegative. -/
theorem bernoulliWeight_nonneg {α : Type*} [DecidableEq α] {p : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (F A : Finset α) : 0 ≤ bernoulliWeight p F A := by
  rw [bernoulliWeight_def]
  exact mul_nonneg (pow_nonneg hp₀ _) (pow_nonneg (sub_nonneg.mpr hp₁) _)

theorem bernoulliWeight_union_disjoint {α : Type*} [DecidableEq α] (p : ℝ)
    {F₁ F₂ A₁ A₂ : Finset α} (hdF : Disjoint F₁ F₂) (hA₁ : A₁ ⊆ F₁) (hA₂ : A₂ ⊆ F₂) :
    bernoulliWeight p (F₁ ∪ F₂) (A₁ ∪ A₂) =
      bernoulliWeight p F₁ A₁ * bernoulliWeight p F₂ A₂ := by
  have hdA : Disjoint A₁ A₂ := Disjoint.mono hA₁ hA₂ hdF
  have hsdiff : (F₁ ∪ F₂) \ (A₁ ∪ A₂) = (F₁ \ A₁) ∪ (F₂ \ A₂) := by
    ext x
    simp only [mem_sdiff, mem_union]
    have hne : ¬ (x ∈ F₁ ∧ x ∈ F₂) := fun ⟨hx₁, hx₂⟩ => disjoint_left.mp hdF hx₁ hx₂
    grind
  have hdsdiff : Disjoint (F₁ \ A₁) (F₂ \ A₂) := Disjoint.mono sdiff_subset sdiff_subset hdF
  rw [bernoulliWeight_def, bernoulliWeight_def, bernoulliWeight_def,
    hsdiff, card_union_of_disjoint hdA, card_union_of_disjoint hdsdiff, pow_add, pow_add]
  ring

/-- **Normalization of Bernoulli subset weights**: for any `p : ℝ` and finite ground set
`F : Finset α`, the sum of `bernoulliWeight p F A` over `A ∈ F.powerset` equals `1`. -/
@[simp, grind =]
theorem sum_bernoulliWeight_powerset {α : Type*} [DecidableEq α] (p : ℝ) (F : Finset α) :
    ∑ A ∈ F.powerset, bernoulliWeight p F A = 1 := by
  induction F using Finset.induction with
  | empty => simp [bernoulliWeight]
  | insert x s hxs ih =>
    have hdisj : Disjoint ({x} : Finset α) s := disjoint_singleton_left.mpr hxs
    have hdisj_ps : Disjoint s.powerset (s.powerset.image (insert x)) := by
      rw [Finset.disjoint_left]
      intro A hA hA'
      rcases mem_image.mp hA' with ⟨C, _, rfl⟩
      exact hxs (mem_powerset.mp hA (mem_insert_self x C))
    rw [powerset_insert, sum_union hdisj_ps, sum_image]
    · have h1 : ∑ A ∈ s.powerset, bernoulliWeight p (insert x s) A =
          (1 - p) * ∑ A ∈ s.powerset, bernoulliWeight p s A := by
        rw [mul_sum]
        refine sum_congr rfl fun A hA => ?_
        simpa [bernoulliWeight_def] using
          bernoulliWeight_union_disjoint p hdisj (empty_subset _) (mem_powerset.mp hA)
      have h2 : ∑ A ∈ s.powerset, bernoulliWeight p (insert x s) (insert x A) =
          p * ∑ A ∈ s.powerset, bernoulliWeight p s A := by
        rw [mul_sum]
        refine sum_congr rfl fun A hA => ?_
        simpa [bernoulliWeight_def] using
          bernoulliWeight_union_disjoint p hdisj (Subset.refl {x}) (mem_powerset.mp hA)
      rw [h1, h2, ih]
      ring
    · intro C hC D hD hCD
      exact insert_erase_invOn.2.injOn
        (notMem_mono (mem_powerset.mp hC) hxs) (notMem_mono (mem_powerset.mp hD) hxs) hCD

/-- **Inclusion marginal for Bernoulli subset weights**: for any `p : ℝ` and subset `B ⊆ F`, the
total Bernoulli weight of all `A ∈ F.powerset` containing `B` equals `p ^ #B`. -/
theorem sum_bernoulliWeight_filter_subset {α : Type*} [DecidableEq α] (p : ℝ)
    {F B : Finset α} (hBF : B ⊆ F) :
    ∑ A ∈ F.powerset with B ⊆ A, bernoulliWeight p F A = p ^ #B := by
  have hd : Disjoint B (F \ B) := disjoint_sdiff_self_right
  have hunion : B ∪ (F \ B) = F := union_sdiff_of_subset hBF
  have hbij : ∑ A ∈ F.powerset with B ⊆ A, bernoulliWeight p F A =
      ∑ C ∈ (F \ B).powerset, bernoulliWeight p F (B ∪ C) := by
    refine sum_bij (fun A _ => A \ B) ?_ ?_ ?_ ?_
    · intro A hA
      exact mem_powerset.mpr (sdiff_subset_sdiff (mem_powerset.mp (mem_filter.mp hA).1) Subset.rfl)
    · intro A₁ hA₁ A₂ hA₂ hEq
      rw [← union_sdiff_of_subset (mem_filter.mp hA₁).2,
        ← union_sdiff_of_subset (mem_filter.mp hA₂).2, hEq]
    · intro C hC
      refine ⟨B ∪ C, mem_filter.mpr ⟨mem_powerset.mpr
        (union_subset hBF ((mem_powerset.mp hC).trans sdiff_subset)), subset_union_left⟩,
        union_sdiff_cancel_left (Disjoint.mono_right (mem_powerset.mp hC) hd)⟩
    · intro A hA; rw [union_sdiff_of_subset (mem_filter.mp hA).2]
  have hterm : ∀ C ∈ (F \ B).powerset,
      bernoulliWeight p F (B ∪ C) = p ^ #B * bernoulliWeight p (F \ B) C := by
    intro C hC
    nth_rw 1 [← hunion]
    rw [bernoulliWeight_union_disjoint p hd Subset.rfl (mem_powerset.mp hC), bernoulliWeight_self]
  rw [hbij, sum_congr rfl hterm, ← mul_sum, sum_bernoulliWeight_powerset, mul_one]

/-- **Disjointness marginal for Bernoulli subset weights**: for any `p : ℝ` and subset `B ⊆ F`, the
total Bernoulli weight of all `A ∈ F.powerset` disjoint from `B` equals `(1 - p) ^ #B`. -/
theorem sum_bernoulliWeight_filter_disjoint {α : Type*} [DecidableEq α] (p : ℝ)
    {F B : Finset α} (hBF : B ⊆ F) :
    ∑ A ∈ F.powerset with Disjoint B A, bernoulliWeight p F A = (1 - p) ^ #B := by
  have hd : Disjoint B (F \ B) := disjoint_sdiff_self_right
  have hunion : B ∪ (F \ B) = F := union_sdiff_of_subset hBF
  have hbij : ∑ A ∈ F.powerset with Disjoint B A, bernoulliWeight p F A =
      ∑ C ∈ (F \ B).powerset, bernoulliWeight p F C := by
    refine sum_bij (fun A _ => A) ?_ (fun _ _ _ _ h => h) ?_ (fun _ _ => rfl)
    · intro A hA
      exact mem_powerset.mpr (subset_sdiff.mpr
        ⟨mem_powerset.mp (mem_filter.mp hA).1, (mem_filter.mp hA).2.symm⟩)
    · intro C hC
      exact ⟨C, mem_filter.mpr ⟨mem_powerset.mpr ((mem_powerset.mp hC).trans sdiff_subset),
        Disjoint.mono_right (mem_powerset.mp hC) hd⟩, rfl⟩
  have hterm : ∀ C ∈ (F \ B).powerset,
      bernoulliWeight p F C = (1 - p) ^ #B * bernoulliWeight p (F \ B) C := by
    intro C hC
    have h := bernoulliWeight_union_disjoint p hd (empty_subset B) (mem_powerset.mp hC)
    rwa [hunion, empty_union, bernoulliWeight_empty_right] at h
  rw [hbij, sum_congr rfl hterm, ← mul_sum, sum_bernoulliWeight_powerset, mul_one]

/-- **First-moment strict realization**: if `0 ≤ p ≤ 1` and the Bernoulli-weighted expectation of
`φ : Finset α → ℝ` over `F.powerset` is strictly less than `c`, then at least one subset
`A ∈ F.powerset` satisfies `φ A < c`. -/
theorem exists_mem_powerset_lt_of_sum_bernoulliWeight_lt {α : Type*} [DecidableEq α]
    {p c : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1) (F : Finset α) {φ : Finset α → ℝ}
    (hlt : ∑ A ∈ F.powerset, bernoulliWeight p F A * φ A < c) :
    ∃ A ∈ F.powerset, φ A < c := by
  by_contra! hge
  have hle : c ≤ ∑ A ∈ F.powerset, bernoulliWeight p F A * φ A := calc
    c = ∑ A ∈ F.powerset, bernoulliWeight p F A * c := by
      rw [← sum_mul, sum_bernoulliWeight_powerset, one_mul]
    _ ≤ ∑ A ∈ F.powerset, bernoulliWeight p F A * φ A :=
      sum_le_sum fun A hA =>
        mul_le_mul_of_nonneg_left (hge A hA) (bernoulliWeight_nonneg hp₀ hp₁ F A)
  exact hlt.not_ge hle

/-- The loop-free simple graph on vertex type `V` generated by a finite set of unordered vertex
pairs `A : Finset (Sym2 V)`. -/
def edgeSampleGraph {V : Type*} (A : Finset (Sym2 V)) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet (A : Set (Sym2 V))

/-- Definitional expansion of `edgeSampleGraph` in terms of
`SimpleGraph.fromEdgeSet`. -/
theorem edgeSampleGraph_def {V : Type*} (A : Finset (Sym2 V)) :
    edgeSampleGraph A = SimpleGraph.fromEdgeSet (A : Set (Sym2 V)) := by
  rfl

/-- Two vertices `u` and `v` are adjacent in `edgeSampleGraph A` if and only if
`s(u, v) ∈ A` and `u ≠ v`. -/
@[simp, grind =]
theorem edgeSampleGraph_adj {V : Type*} {A : Finset (Sym2 V)} {u v : V} :
    (edgeSampleGraph A).Adj u v ↔ s(u, v) ∈ A ∧ u ≠ v := by
  simp [edgeSampleGraph_def]

/-- Decidable adjacency on `edgeSampleGraph A` when equality on `V` is decidable. -/
instance instDecidableRelEdgeSampleGraphAdj {V : Type*} [DecidableEq V] (A : Finset (Sym2 V)) :
    DecidableRel (edgeSampleGraph A).Adj :=
  fun _ _ => decidable_of_iff _ edgeSampleGraph_adj.symm

/-- For `3 ≤ n`, the cycle graph `cycleGraph n` has `n` edges. -/
theorem card_edgeFinset_cycleGraph {n : ℕ} (hn : 3 ≤ n) : #(cycleGraph n).edgeFinset = n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 3 := ⟨n - 3, by omega⟩
  have hsum := (cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
  simp only [cycleGraph_degree_three_le, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul] at hsum
  omega

/-- For `3 ≤ m` and any vertex embedding `f : Fin m ↪ Fin n`, mapping the edge finset of
`SimpleGraph.cycleGraph m` along `Sym2.map f` yields a finset of cardinality `m`. -/
theorem card_image_map_edgeFinset_cycleGraph {m n : ℕ} (hm : 3 ≤ m) (f : Fin m ↪ Fin n) :
    #((cycleGraph m).edgeFinset.image (Sym2.map f)) = m := by
  rw [card_image_of_injective _ (Sym2.map.injective f.injective), card_edgeFinset_cycleGraph hm]

theorem image_map_edgeFinset_subset_top {m n : ℕ} (f : Fin m ↪ Fin n) :
    (cycleGraph m).edgeFinset.image (Sym2.map f) ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset := by
  intro e he
  rcases mem_image.mp he with ⟨e₀, he₀, rfl⟩
  rw [edgeFinset_top, Set.mem_toFinset, Set.mem_compl_iff, Sym2.mem_diagSet,
    Sym2.isDiag_map f.injective]
  exact (cycleGraph m).not_isDiag_of_mem_edgeFinset he₀

/-- **Exact expected short-cycle copy count in an edge-sampled random graph**: for any `n g : ℕ`
and `p : ℝ`, with `E = (⊤ : SimpleGraph (Fin n)).edgeFinset`, the Bernoulli-weighted sum of the
number of labelled cycle embeddings of lengths `3 ≤ m < g` into `A` equals
`∑ m ∈ Finset.Ico 3 g, (n.descFactorial m : ℝ) * p ^ m`. -/
theorem sum_bernoulliWeight_shortCycleCopies_eq (n g : ℕ) (p : ℝ) :
    ∑ A ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset.powerset,
      bernoulliWeight p (⊤ : SimpleGraph (Fin n)).edgeFinset A *
        ((∑ m ∈ Finset.Ico 3 g,
          #{f : Fin m ↪ Fin n | (cycleGraph m).edgeFinset.image (Sym2.map f) ⊆ A}) : ℝ) =
    ∑ m ∈ Finset.Ico 3 g, (n.descFactorial m : ℝ) * p ^ m := by
  set E := (⊤ : SimpleGraph (Fin n)).edgeFinset
  have hcast : ∀ A : Finset (Sym2 (Fin n)),
      ((∑ m ∈ Finset.Ico 3 g,
        #{f : Fin m ↪ Fin n | (cycleGraph m).edgeFinset.image (Sym2.map f) ⊆ A}) : ℝ) =
      ∑ m ∈ Finset.Ico 3 g, ∑ f : Fin m ↪ Fin n,
        if (cycleGraph m).edgeFinset.image (Sym2.map f) ⊆ A then (1 : ℝ) else 0 := by
    intro A
    refine sum_congr rfl fun m _ => ?_
    rw [card_filter, Nat.cast_sum]
    exact sum_congr rfl fun _ _ => by split_ifs <;> simp
  simp_rw [hcast, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun m hm => ?_
  rw [sum_comm]
  have hm3 : 3 ≤ m := (mem_Ico.mp hm).1
  have hf_eq : ∀ f : Fin m ↪ Fin n,
      ∑ A ∈ E.powerset, bernoulliWeight p E A *
        (if (cycleGraph m).edgeFinset.image (Sym2.map f) ⊆ A then (1 : ℝ) else 0) = p ^ m := by
    intro f
    have hterm : ∀ A ∈ E.powerset,
        bernoulliWeight p E A *
          (if (cycleGraph m).edgeFinset.image (Sym2.map f) ⊆ A then (1 : ℝ) else 0) =
        if (cycleGraph m).edgeFinset.image (Sym2.map f) ⊆ A
        then bernoulliWeight p E A else 0 :=
      fun _ _ => by split_ifs <;> simp
    rw [sum_congr rfl hterm, ← sum_filter,
      sum_bernoulliWeight_filter_subset p (image_map_edgeFinset_subset_top f),
      card_image_map_edgeFinset_cycleGraph hm3 f]
  simp_rw [hf_eq, sum_const, card_univ, Fintype.card_embedding_eq, Fintype.card_fin, nsmul_eq_mul]

/-- **Expected short-cycle copy bound in an edge-sampled random graph**: for `0 ≤ p` and
`E = (⊤ : SimpleGraph (Fin n)).edgeFinset`, the Bernoulli-weighted sum of the total number of
labelled cycle embeddings of lengths `3 ≤ m < g` into `A` is bounded above by
`∑ m ∈ Finset.Ico 3 g, ((n : ℝ) * p) ^ m`. -/
theorem sum_bernoulliWeight_shortCycleCopies_le {n g : ℕ} {p : ℝ} (hp₀ : 0 ≤ p) :
    ∑ A ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset.powerset,
      bernoulliWeight p (⊤ : SimpleGraph (Fin n)).edgeFinset A *
        ((∑ m ∈ Finset.Ico 3 g,
          #{f : Fin m ↪ Fin n | (cycleGraph m).edgeFinset.image (Sym2.map f) ⊆ A}) : ℝ) ≤
    ∑ m ∈ Finset.Ico 3 g, ((n : ℝ) * p) ^ m := by
  rw [sum_bernoulliWeight_shortCycleCopies_eq]
  refine sum_le_sum fun m _ => ?_
  rw [mul_pow]
  refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hp₀ m)
  exact_mod_cast Nat.descFactorial_le_pow n m

theorem isIndepSet_edgeSampleGraph_iff_disjoint {V : Type*} [Fintype V] [DecidableEq V]
    {A : Finset (Sym2 V)} {S : Finset V} :
    (edgeSampleGraph A).IsIndepSet (S : Set V) ↔
      Disjoint ((⊤ : SimpleGraph V).edgeFinset ∩ S.sym2) A := by
  rw [isIndepSet_iff, Finset.disjoint_left]
  refine ⟨fun hind e heBS heA => ?_, fun hdisj u hu v hv huv hadj => ?_⟩
  · rcases e with ⟨u, v⟩
    rw [mem_inter, mem_edgeFinset, edgeSet_top, Set.mem_compl_iff, Sym2.mem_diagSet,
      Sym2.mk_isDiag_iff, mem_sym2_iff] at heBS
    exact hind (heBS.2 u (Sym2.mem_mk_left u v)) (heBS.2 v (Sym2.mem_mk_right u v))
      heBS.1 (edgeSampleGraph_adj.mpr ⟨heA, heBS.1⟩)
  · rw [edgeSampleGraph_adj] at hadj
    refine hdisj ?_ hadj.1
    rw [mem_inter, mem_edgeFinset, edgeSet_top, Set.mem_compl_iff, Sym2.mem_diagSet,
      Sym2.mk_isDiag_iff, mem_sym2_iff]
    refine ⟨huv, fun x hx => ?_⟩
    rcases Sym2.mem_iff.mp hx with rfl | rfl <;> assumption

theorem card_top_edgeFinset_inter_sym2 {V : Type*} [Fintype V] [DecidableEq V]
    (S : Finset V) :
    #((⊤ : SimpleGraph V).edgeFinset ∩ S.sym2) = (#S).choose 2 := by
  have h := card_filter_edgeFinset_toFinset_subset (G := (⊤ : SimpleGraph V)) S
  rw [filter_edgeFinset_toFinset_subset] at h
  have hiso : ((⊤ : SimpleGraph V).induce (S : Set V)) ≃g (⊤ : SimpleGraph S) :=
    ⟨Equiv.refl S, by intro x y; simp⟩
  rw [h, Iso.card_edgeFinset_eq hiso, card_edgeFinset_top_eq_card_choose_two, Fintype.card_coe]

theorem cast_choose_two_nat_sub (a : ℕ) :
    (a.choose 2 : ℝ) = (a : ℝ) * ((a - 1 : ℕ) : ℝ) / 2 := by
  rcases a with _ | b
  · simp
  · rw [Nat.cast_choose_two]
    simp

/-- **Exact expected independent-set count in an edge-sampled random graph**: for any `n a : ℕ`
and `p : ℝ`, with `E = (⊤ : SimpleGraph (Fin n)).edgeFinset`, the Bernoulli-weighted sum of the
number of `a`-element independent sets in `edgeSampleGraph A` equals
`(n.choose a : ℝ) * (1 - p) ^ (a.choose 2)`. -/
theorem sum_bernoulliWeight_indepSets_eq (n a : ℕ) (p : ℝ) :
    ∑ A ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset.powerset,
      bernoulliWeight p (⊤ : SimpleGraph (Fin n)).edgeFinset A *
        (#{S ∈ (Finset.univ : Finset (Fin n)).powersetCard a |
          (edgeSampleGraph A).IsIndepSet ((S : Finset (Fin n)) : Set (Fin n))} : ℝ) =
    (n.choose a : ℝ) * (1 - p) ^ (a.choose 2) := by
  set E := (⊤ : SimpleGraph (Fin n)).edgeFinset
  set P := (Finset.univ : Finset (Fin n)).powersetCard a
  have hcast : ∀ A : Finset (Sym2 (Fin n)),
      (#{S ∈ P | (edgeSampleGraph A).IsIndepSet ((S : Finset (Fin n)) : Set (Fin n))} : ℝ) =
      ∑ S ∈ P,
        if (edgeSampleGraph A).IsIndepSet ((S : Finset (Fin n)) : Set (Fin n))
        then (1 : ℝ) else 0 := by
    intro A
    rw [card_filter, Nat.cast_sum]
    exact sum_congr rfl fun _ _ => by split_ifs <;> simp
  simp_rw [hcast, mul_sum]
  rw [sum_comm]
  have hS_eq : ∀ S ∈ P,
      ∑ A ∈ E.powerset,
        bernoulliWeight p E A *
          (if (edgeSampleGraph A).IsIndepSet ((S : Finset (Fin n)) : Set (Fin n))
           then (1 : ℝ) else 0) =
      (1 - p) ^ (a.choose 2) := by
    intro S hS
    have hsub : ∀ A ∈ E.powerset,
        bernoulliWeight p E A *
          (if (edgeSampleGraph A).IsIndepSet ((S : Finset (Fin n)) : Set (Fin n))
           then (1 : ℝ) else 0) =
        if Disjoint (E ∩ S.sym2) A then bernoulliWeight p E A else 0 := by
      intro A _
      by_cases hI : (edgeSampleGraph A).IsIndepSet ((S : Finset (Fin n)) : Set (Fin n))
      · have hD : Disjoint (E ∩ S.sym2) A := isIndepSet_edgeSampleGraph_iff_disjoint.mp hI
        simp only [hI, hD, ↓reduceIte, mul_one]
      · have hD : ¬ Disjoint (E ∩ S.sym2) A :=
          fun hD => hI (isIndepSet_edgeSampleGraph_iff_disjoint.mpr hD)
        simp only [hI, hD, ↓reduceIte, mul_zero]
    rw [sum_congr rfl hsub, ← sum_filter,
      sum_bernoulliWeight_filter_disjoint p inter_subset_left,
      card_top_edgeFinset_inter_sym2, (mem_powersetCard.mp hS).2]
  rw [sum_congr rfl hS_eq, sum_const, card_powersetCard, card_univ, Fintype.card_fin,
    nsmul_eq_mul]

/-- The expected number of edges. -/
theorem sum_bernoulliWeight_card {α : Type*} [DecidableEq α] (p : ℝ) (F : Finset α) :
    ∑ A ∈ F.powerset, bernoulliWeight p F A * (#A : ℝ) = p * #F := by
  have h : ∀ A ∈ F.powerset, bernoulliWeight p F A * (#A : ℝ) =
      ∑ x ∈ F, if {x} ⊆ A then bernoulliWeight p F A else 0 := by
    intro A hA
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    congr 3
    ext x
    rw [mem_filter, singleton_subset_iff]
    exact ⟨fun h => ⟨mem_powerset.1 hA h, h⟩, fun h => h.2⟩
  rw [sum_congr rfl h, sum_comm]
  have h2 : ∀ x ∈ F, ∑ A ∈ F.powerset, (if {x} ⊆ A then bernoulliWeight p F A else 0) = p := by
    intro x hx
    rw [← sum_filter, sum_bernoulliWeight_filter_subset p (singleton_subset_iff.2 hx),
      card_singleton, pow_one]
  rw [sum_congr rfl h2, sum_const, nsmul_eq_mul, mul_comm]

end WidthSurface
