import Mathlib.Tactic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Hasse
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite

/-!
# Nguyen's splitting question for induced paths

Formalization of `results/nguyen-splitting/PROOF.md`.

* `obstruction` (Theorem 1) and `not_pathSplittable_of_cut`;
* `four_vertex_counterexamples` (Corollary 2);
* `nguyen_lemma` (Lemma 3.5 of Nguyen, proved here following his Appendix B);
* `rooted_classification` and `rooted_counterexamples` (Theorem 3);
* `semidense_alternative` (Theorem 4).
-/

open Finset SimpleGraph

namespace NguyenSplitting

variable {V : Type*} {W : Type*}

/-! ## Definitions -/

/-- All pairs between `A` and `B` are edges, or all are nonedges. -/
def PureBetween (G : SimpleGraph V) (A B : Finset V) : Prop :=
  (∀ u ∈ A, ∀ v ∈ B, G.Adj u v) ∨ (∀ u ∈ A, ∀ v ∈ B, ¬ G.Adj u v)

/-- A pure blockade of length `k` and width at least `w` inside the vertex set `Z`. -/
def HasPureBlockade (G : SimpleGraph V) (Z : Finset V) (k : ℕ) (w : ℝ) : Prop :=
  ∃ B : Fin k → Finset V, (∀ i, B i ⊆ Z ∧ (B i).Nonempty ∧ w ≤ #(B i)) ∧
    ∀ i j, i ≠ j → Disjoint (B i) (B j) ∧ PureBetween G (B i) (B j)

open Classical in
/-- A `(1 - x)`-semidense blockade of length `k` and width at least `w` inside `Z`: each pair of
blocks is anticomplete, or every vertex of either block misses fewer than `x` times the other. -/
def HasSemidenseBlockade (G : SimpleGraph V) (Z : Finset V) (k : ℕ) (x w : ℝ) : Prop :=
  ∃ B : Fin k → Finset V, (∀ i, B i ⊆ Z ∧ (B i).Nonempty ∧ w ≤ #(B i)) ∧
    ∀ i j, i ≠ j → Disjoint (B i) (B j) ∧
      ((∀ u ∈ B i, ∀ v ∈ B j, ¬ G.Adj u v) ∨
        ((∀ u ∈ B i, (#{v ∈ B j | ¬ G.Adj u v} : ℝ) < x * #(B j)) ∧
          ∀ v ∈ B j, (#{u ∈ B i | ¬ G.Adj v u} : ℝ) < x * #(B i)))

/-- `S` is splittable for the rooted pattern `(H, z, x)` in `G`: every cut of `S` with
`#X ≥ x #S` and `Y` nonempty admits an induced copy of `H` with `z` in `Y` and the rest in `X`. -/
def RootedSplittable [DecidableEq V] (H : SimpleGraph W) (z : W) (G : SimpleGraph V)
    (S : Finset V) (x : ℝ) : Prop :=
  ∀ X Y : Finset V, X ∪ Y = S → Disjoint X Y → x * #S ≤ #X → Y.Nonempty →
    ∃ f : H ↪g G, f z ∈ Y ∧ ∀ w, w ≠ z → f w ∈ X

/-- Nguyen's `(r, x)`-splittability: `RootedSplittable` for the `r`-vertex path rooted at its
first vertex. -/
def PathSplittable [DecidableEq V] (G : SimpleGraph V) (S : Finset V) (r : ℕ) (x : ℝ) : Prop :=
  ∀ X Y : Finset V, X ∪ Y = S → Disjoint X Y → x * #S ≤ #X → Y.Nonempty →
    ∃ f : pathGraph r ↪g G, (∀ i : Fin r, i.val = 0 → f i ∈ Y) ∧
      ∀ i : Fin r, i.val ≠ 0 → f i ∈ X

/-- `G[A]` is connected (vacuously so for `#A ≤ 1`). -/
def Conn [DecidableEq V] (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ B ⊆ A, B.Nonempty → (A \ B).Nonempty → ∃ u ∈ B, ∃ v ∈ A \ B, G.Adj u v

/-- Every connected subset of `L` has at most `τ` vertices. -/
def Small [DecidableEq V] (G : SimpleGraph V) (τ : ℝ) (L : Finset V) : Prop :=
  ∀ A ⊆ L, Conn G A → (#A : ℝ) ≤ τ

/-! ## Components and grouping -/

section Components

variable [DecidableEq V] (G : SimpleGraph V)

lemma exists_components (L : Finset V) :
    ∃ C : Finset (Finset V), (∀ c ∈ C, c ⊆ L ∧ c.Nonempty ∧ Conn G c) ∧
      (C : Set (Finset V)).Pairwise (fun c d => Disjoint c d ∧ ∀ u ∈ c, ∀ v ∈ d, ¬ G.Adj u v) ∧
      C.biUnion id = L := by
  induction L using Finset.strongInduction with
  | H L ih =>
    rcases L.eq_empty_or_nonempty with rfl | hL
    · exact ⟨∅, by simp, by simp, by simp⟩
    by_cases hc : Conn G L
    · refine ⟨{L}, ?_, ?_, by simp⟩
      · simpa using ⟨hL, hc⟩
      · simp
    unfold Conn at hc
    push Not at hc
    obtain ⟨B, hBL, hB, hB', hno⟩ := hc
    have h1 : B ⊂ L := by
      refine hBL.ssubset_of_ne ?_
      rintro rfl
      simp at hB'
    have h2 : L \ B ⊂ L := sdiff_ssubset hBL hB
    obtain ⟨C, hC, hCp, hCu⟩ := ih B h1
    obtain ⟨D, hD, hDp, hDu⟩ := ih (L \ B) h2
    have hsubC : ∀ c ∈ C, c ⊆ B := fun c hc => (hC c hc).1
    have hsubD : ∀ d ∈ D, d ⊆ L \ B := fun d hd => (hD d hd).1
    refine ⟨C ∪ D, ?_, ?_, ?_⟩
    · intro c hc
      rcases mem_union.1 hc with hc | hc
      · exact ⟨(hC c hc).1.trans hBL, (hC c hc).2⟩
      · exact ⟨(hD c hc).1.trans sdiff_subset, (hD c hc).2⟩
    · have cross : ∀ c ∈ C, ∀ d ∈ D, Disjoint c d ∧ ∀ u ∈ c, ∀ v ∈ d, ¬ G.Adj u v := by
        intro c hc d hd
        refine ⟨?_, fun u hu v hv => hno u (hsubC c hc hu) v (hsubD d hd hv)⟩
        exact disjoint_sdiff.mono (hsubC c hc) (hsubD d hd)
      intro c hc d hd hcd
      rcases mem_union.1 hc with hc | hc <;> rcases mem_union.1 hd with hd | hd
      · exact hCp hc hd hcd
      · exact cross c hc d hd
      · exact ⟨(cross d hd c hc).1.symm, fun u hu v hv h => (cross d hd c hc).2 v hv u hu h.symm⟩
      · exact hDp hc hd hcd
    · rw [union_biUnion, hCu, hDu, union_sdiff_of_subset hBL]

lemma exists_group (C : Finset (Finset V)) (s τ : ℝ) (hs : 0 < s)
    (hc : ∀ c ∈ C, (#c : ℝ) ≤ τ) (hsum : s ≤ ∑ c ∈ C, (#c : ℝ)) :
    ∃ D ⊆ C, s ≤ ∑ c ∈ D, (#c : ℝ) ∧ ∑ c ∈ D, (#c : ℝ) ≤ s + τ := by
  induction C using Finset.induction with
  | empty => simp at hsum; linarith
  | insert a C ha ih =>
    by_cases h : s ≤ ∑ c ∈ C, (#c : ℝ)
    · obtain ⟨D, hD, h'⟩ := ih (fun c hc' => hc c (mem_insert_of_mem hc')) h
      exact ⟨D, hD.trans (subset_insert _ _), h'⟩
    · refine ⟨insert a C, subset_rfl, hsum, ?_⟩
      rw [sum_insert ha]
      have := hc a (mem_insert_self _ _)
      linarith

lemma exists_groups (s τ : ℝ) (hs : 0 < s) (hτ : 0 ≤ τ) (k : ℕ) :
    ∀ C : Finset (Finset V), (∀ c ∈ C, (#c : ℝ) ≤ τ) →
      (C : Set (Finset V)).Pairwise (fun c d => Disjoint c d ∧ ∀ u ∈ c, ∀ v ∈ d, ¬ G.Adj u v) →
      (k : ℝ) * (s + τ) ≤ ∑ c ∈ C, (#c : ℝ) →
      ∃ B : Fin k → Finset V, (∀ i, B i ⊆ C.biUnion id ∧ s ≤ #(B i)) ∧
        ∀ i j, i ≠ j → Disjoint (B i) (B j) ∧ ∀ u ∈ B i, ∀ v ∈ B j, ¬ G.Adj u v := by
  induction k with
  | zero => intro C _ _ _; exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ k ih =>
    intro C hc hp hsum
    have hst : s ≤ ∑ c ∈ C, (#c : ℝ) := by
      refine le_trans ?_ hsum
      push_cast
      have : (0 : ℝ) ≤ k * (s + τ) := mul_nonneg (Nat.cast_nonneg _) (by linarith)
      nlinarith
    obtain ⟨D, hDC, hD1, hD2⟩ := exists_group C s τ hs hc hst
    have hrest : (k : ℝ) * (s + τ) ≤ ∑ c ∈ C \ D, (#c : ℝ) := by
      have := sum_sdiff (f := fun c : Finset V => (#c : ℝ)) hDC
      push_cast at hsum
      linarith
    obtain ⟨B, hB, hBp⟩ := ih (C \ D) (fun c h => hc c (mem_sdiff.1 h).1)
      (hp.mono (by exact_mod_cast sdiff_subset)) hrest
    have hcard : (#(D.biUnion id) : ℝ) = ∑ c ∈ D, (#c : ℝ) := by
      rw [card_biUnion]
      · push_cast; rfl
      · intro c hc' d hd' hcd
        exact (hp (hDC hc') (hDC hd') hcd).1
    have cross : ∀ i, Disjoint (D.biUnion id) (B i) ∧
        ∀ u ∈ D.biUnion id, ∀ v ∈ B i, ¬ G.Adj u v := by
      intro i
      have key : ∀ u ∈ D.biUnion id, ∀ v ∈ B i, u ≠ v ∧ ¬ G.Adj u v := by
        intro u hu v hv
        obtain ⟨c, hcD, huc⟩ := mem_biUnion.1 hu
        obtain ⟨d, hdC, hvd⟩ := mem_biUnion.1 ((hB i).1 hv)
        rw [mem_sdiff] at hdC
        have hcd : c ≠ d := fun h => hdC.2 (h ▸ hcD)
        have h := hp (hDC hcD) hdC.1 hcd
        refine ⟨?_, h.2 u huc v hvd⟩
        rintro rfl
        exact Finset.disjoint_left.1 h.1 huc hvd
      exact ⟨Finset.disjoint_left.2 fun u hu hv => (key u hu u hv).1 rfl,
        fun u hu v hv => (key u hu v hv).2⟩
    refine ⟨Fin.cons (D.biUnion id) B, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp only [Fin.cons_zero]
        exact ⟨biUnion_subset_biUnion_of_subset_left _ hDC, hcard ▸ hD1⟩
      · simp only [Fin.cons_succ]
        exact ⟨(hB i).1.trans (biUnion_subset_biUnion_of_subset_left _ sdiff_subset), (hB i).2⟩
    · intro i j hij
      induction i using Fin.cases with
      | zero =>
        induction j using Fin.cases with
        | zero => exact absurd rfl hij
        | succ j => simpa only [Fin.cons_zero, Fin.cons_succ] using cross j
      | succ i =>
        induction j using Fin.cases with
        | zero =>
          simp only [Fin.cons_zero, Fin.cons_succ]
          exact ⟨(cross i).1.symm, fun u hu v hv h => (cross i).2 v hv u hu h.symm⟩
        | succ j =>
          simp only [Fin.cons_succ]
          exact hBp i j (fun h => hij (by rw [h]))

/-- If all components of `G[L]` are small and `L` is large, there is an anticomplete blockade. -/
lemma anti_blockade (L : Finset V) (k : ℕ) (s τ : ℝ) (hs : 0 < s) (hτ : 0 ≤ τ)
    (hL : Small G τ L) (hk : (k : ℝ) * (s + τ) ≤ #L) :
    ∃ B : Fin k → Finset V, (∀ i, B i ⊆ L ∧ (B i).Nonempty ∧ s ≤ #(B i)) ∧
      ∀ i j, i ≠ j → Disjoint (B i) (B j) ∧ ∀ u ∈ B i, ∀ v ∈ B j, ¬ G.Adj u v := by
  obtain ⟨C, hC, hCp, hCu⟩ := exists_components G L
  have hsum : (#L : ℝ) = ∑ c ∈ C, (#c : ℝ) := by
    rw [← hCu, card_biUnion]
    · push_cast; rfl
    · intro c hc d hd hcd
      exact (hCp hc hd hcd).1
  obtain ⟨B, hB, hBp⟩ := exists_groups G s τ hs hτ k C
    (fun c hc => hL c (hC c hc).1 (hC c hc).2.2) hCp (hsum ▸ hk)
  refine ⟨B, fun i => ⟨hCu ▸ (hB i).1, ?_, (hB i).2⟩, hBp⟩
  rw [← card_pos]
  have : (0 : ℝ) < #(B i) := hs.trans_le (hB i).2
  exact_mod_cast this

end Components

lemma conn_insert [DecidableEq V] {G : SimpleGraph V} {C : Finset V} {v p : V} (hC : Conn G C)
    (hp : p ∈ C) (h : G.Adj v p) : Conn G (insert v C) := by
  intro B hB hBne hR
  by_cases h1 : (B ∩ C).Nonempty ∧ (C \ B).Nonempty
  · obtain ⟨u, hu, w, hw, huw⟩ := hC (B ∩ C) inter_subset_right h1.1
      (by rw [sdiff_inter_self_right]; exact h1.2)
    rw [sdiff_inter_self_right, mem_sdiff] at hw
    exact ⟨u, (mem_inter.1 hu).1, w, mem_sdiff.2 ⟨mem_insert_of_mem hw.1, hw.2⟩, huw⟩
  rw [not_and_or, not_nonempty_iff_eq_empty, not_nonempty_iff_eq_empty] at h1
  rcases h1 with h1 | h1
  · have hBv : ∀ b ∈ B, b = v := fun b hb => (mem_insert.1 (hB hb)).resolve_right fun hbC =>
      notMem_empty b (h1 ▸ mem_inter.2 ⟨hb, hbC⟩)
    obtain ⟨b, hb⟩ := hBne
    have hvB : v ∈ B := hBv b hb ▸ hb
    have hpB : p ∉ B := fun h' => h.ne (hBv p h').symm
    exact ⟨v, hvB, p, mem_sdiff.2 ⟨mem_insert_of_mem hp, hpB⟩, h⟩
  · have hCB : C ⊆ B := sdiff_eq_empty_iff_subset.1 h1
    obtain ⟨r, hr⟩ := hR
    rw [mem_sdiff, mem_insert] at hr
    have hrv : r = v := hr.1.resolve_right fun hrC => hr.2 (hCB hrC)
    exact ⟨p, hCB hp, r, mem_sdiff.2 ⟨mem_insert.2 hr.1, hr.2⟩, hrv ▸ h.symm⟩

/-! ## Elementary estimates -/

/-- Bounding a sum from the number of terms above each threshold `f k`. -/
lemma sum_le_of_counts {ι : Type*} (I : Finset ι) (s : ι → ℝ) (f g : ℕ → ℝ) (M : ℝ) (a q : ℕ)
    (haq : a ≤ q) (hf : ∀ k, a ≤ k → f (k + 1) ≤ f k) (hfa : f a ≤ M) (hM : ∀ i ∈ I, s i ≤ M)
    (hq : ∀ i ∈ I, f q ≤ s i)
    (hg : ∀ k, a ≤ k → k ≤ q → (#{i ∈ I | f k ≤ s i} : ℝ) ≤ g k) :
    ∑ i ∈ I, s i ≤ g a * M + (∑ k ∈ Ico a q, (g (k + 1) - g k) * f k) - (g q - #I) * f q := by
  induction q, haq using Nat.le_induction generalizing I with
  | base =>
    have h1 : ∑ i ∈ I, s i ≤ #I * M := by
      have := sum_le_card_nsmul I s M hM
      simpa using this
    have h2 := hg a le_rfl le_rfl
    rw [filter_true_of_mem hq] at h2
    have := mul_le_mul_of_nonneg_left hfa (sub_nonneg.2 h2)
    rw [Ico_self, sum_empty]
    nlinarith
  | succ q haq ih =>
    have h1 := ih (I.filter fun i => f q ≤ s i) (fun i hi => hM i (mem_filter.1 hi).1)
      (fun i hi => (mem_filter.1 hi).2) (fun k hk hk' => by
        refine le_trans ?_ (hg k hk (by lia))
        exact_mod_cast card_le_card (filter_subset_filter _ (filter_subset _ _)))
    have h2 : ∑ i ∈ I with ¬ f q ≤ s i, s i ≤ #{i ∈ I | ¬ f q ≤ s i} * f q := by
      have := sum_le_card_nsmul (I.filter fun i => ¬ f q ≤ s i) s (f q)
        (fun i hi => (not_le.1 (mem_filter.1 hi).2).le)
      simpa using this
    have h3 := sum_filter_add_sum_filter_not I (fun i => f q ≤ s i) s
    have h4 : (#{i ∈ I | f q ≤ s i} : ℝ) + #{i ∈ I | ¬ f q ≤ s i} = #I := by
      exact_mod_cast card_filter_add_card_filter_not (s := I) (fun i => f q ≤ s i)
    have h5 : (#I : ℝ) ≤ g (q + 1) := by
      have := hg (q + 1) (by lia) le_rfl
      rwa [filter_true_of_mem hq] at this
    have h6 := mul_le_mul_of_nonneg_left (hf q haq) (sub_nonneg.2 h5)
    rw [sum_Ico_succ_top haq]
    have h7 : (#{i ∈ I | ¬ f q ≤ s i} : ℝ) = #I - #{i ∈ I | f q ≤ s i} := by linarith
    rw [h7] at h2
    linear_combination h1 + h2 + h6 - h3

lemma sum_Ico_inv_pow (p a q : ℕ) (ha : 2 ≤ a) (haq : a ≤ q) :
    ∑ k ∈ Ico a q, (1 : ℝ) / (k : ℝ) ^ (p + 2) ≤ 1 / (a : ℝ) ^ p * (1 / ((a : ℝ) - 1)) := by
  have ha' : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have key : ∀ q, a ≤ q → ∑ k ∈ Ico a q, (1 : ℝ) / (k : ℝ) ^ (p + 2)
      ≤ 1 / (a : ℝ) ^ p * (1 / ((a : ℝ) - 1) - 1 / ((q : ℝ) - 1)) := by
    intro q haq
    induction q, haq using Nat.le_induction with
    | base => simp
    | succ q haq ih =>
      have hq : (a : ℝ) ≤ q := by exact_mod_cast haq
      have hq1 : (0 : ℝ) < q - 1 := by linarith
      have hq0 : (0 : ℝ) < q := by linarith
      have h1 : (1 : ℝ) / (q : ℝ) ^ (p + 2) ≤ 1 / (a : ℝ) ^ p * (1 / (q : ℝ) ^ 2) := by
        rw [pow_add, one_div_mul_one_div]
        apply one_div_le_one_div_of_le (by positivity)
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hq p) (by positivity)
      have h2 : (1 : ℝ) / (q : ℝ) ^ 2 ≤ 1 / ((q : ℝ) - 1) - 1 / q := by
        rw [div_sub_div _ _ hq1.ne' hq0.ne']
        rw [show (1 : ℝ) * q - (q - 1) * 1 = 1 by ring]
        apply one_div_le_one_div_of_le (by positivity)
        nlinarith
      have h3 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 1 / (a : ℝ) ^ p by positivity)
      rw [sum_Ico_succ_top haq]
      push_cast
      rw [add_sub_cancel_right]
      nlinarith
  refine (key q haq).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have : (a : ℝ) ≤ q := by exact_mod_cast haq
  have : (0 : ℝ) ≤ 1 / ((q : ℝ) - 1) := div_nonneg zero_le_one (by linarith)
  linarith

/-- The integer cutoffs `a = ⌈y^(-1/2)⌉` and `q = ⌊1/x⌋`. -/
lemma cutoffs (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1 / 256) :
    ∃ (t : ℝ) (a q : ℕ), 0 < t ∧ t ≤ 1 / 16 ∧ t ^ 2 = y ∧ 1 / Real.sqrt y = 1 / t ∧
      16 ≤ a ∧ 1 ≤ (a : ℝ) * t ∧ ((a : ℝ) - 1) * t ≤ 1 ∧ a ≤ q ∧
      (q : ℝ) ≤ 1 / x ∧ 1 / x - 1 ≤ (q : ℝ) ∧
      (∀ k : ℕ, 1 / t ≤ (k : ℝ) → a ≤ k) ∧ (∀ k : ℕ, (k : ℝ) ≤ 1 / x → k ≤ q) := by
  have hy0 : 0 < y := hx.trans_le hxy
  set t := Real.sqrt y with ht
  have ht0 : 0 < t := Real.sqrt_pos.2 hy0
  have ht2 : t ^ 2 = y := Real.sq_sqrt hy0.le
  have ht16 : t ≤ 1 / 16 := by nlinarith
  have hu : 16 ≤ 1 / t := by rw [le_div_iff₀ ht0]; linarith
  set a := ⌈1 / t⌉₊ with ha
  set q := ⌊1 / x⌋₊ with hq
  have ha1 : 1 / t ≤ (a : ℝ) := Nat.le_ceil _
  have ha2 : (a : ℝ) < 1 / t + 1 := Nat.ceil_lt_add_one (by positivity)
  have hq1 : (q : ℝ) ≤ 1 / x := Nat.floor_le (by positivity)
  have hq2 : 1 / x < (q : ℝ) + 1 := Nat.lt_floor_add_one _
  have ha16 : 16 ≤ a := by
    have : (16 : ℝ) ≤ a := hu.trans ha1
    exact_mod_cast this
  have hax : 1 / t + 1 ≤ 1 / x := by
    have h1 : (1 / t) ^ 2 ≤ 1 / x := by
      rw [div_pow, one_pow, ht2]
      exact one_div_le_one_div_of_le hx hxy
    nlinarith
  refine ⟨t, a, q, ht0, ht16, ht2, rfl, ha16, ?_, ?_, ?_, hq1, by linarith,
    fun k hk => Nat.ceil_le.2 hk, fun k hk => Nat.le_floor hk⟩
  · rw [div_le_iff₀ ht0] at ha1; exact ha1
  · have h : (a : ℝ) - 1 ≤ 1 / t := by linarith
    rwa [le_div_iff₀ ht0] at h
  · rw [hq]
    exact Nat.le_floor (ha2.le.trans hax)

/-! ## Nguyen's Lemma 3.5 -/

/-- `A` is a module of `G[M]`. -/
def IsModule (G : SimpleGraph V) (M A : Finset V) : Prop :=
  A ⊆ M ∧ ∀ v ∈ M, v ∉ A → (∀ a ∈ A, G.Adj v a) ∨ (∀ a ∈ A, ¬ G.Adj v a)

section Modules

variable [DecidableEq V] {G : SimpleGraph V} {M A B : Finset V}

omit [DecidableEq V] in
lemma IsModule.pure (hA : IsModule G M A) (hB : IsModule G M B) (h : Disjoint A B) :
    PureBetween G A B := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨a₀, ha₀⟩
  · exact Or.inl (by simp)
  have key : ∀ b ∈ B, (∀ a ∈ A, G.Adj b a) ∨ (∀ a ∈ A, ¬ G.Adj b a) := fun b hb =>
    hA.2 b (hB.1 hb) (Finset.disjoint_right.1 h hb)
  have same : ∀ a ∈ A, ∀ b ∈ B, G.Adj a b ↔ ∀ b' ∈ B, G.Adj a b' := by
    intro a ha b hb
    refine ⟨fun hab b' hb' => ?_, fun h => h b hb⟩
    rcases hB.2 a (hA.1 ha) (Finset.disjoint_left.1 h ha) with h' | h'
    · exact h' b' hb'
    · exact absurd hab (h' b hb)
  by_cases hex : ∃ b ∈ B, ∀ a ∈ A, G.Adj b a
  · obtain ⟨b₀, hb₀, hc⟩ := hex
    refine Or.inl fun a ha b hb => ?_
    exact (same a ha b₀ hb₀).1 (hc a ha).symm b hb
  · refine Or.inr fun a ha b hb hab => ?_
    rcases key b hb with h' | h'
    · exact hex ⟨b, hb, h'⟩
    · exact h' a ha hab.symm

omit [DecidableEq V] in
lemma IsModule.compl (hA : IsModule G M A) : IsModule Gᶜ M A := by
  refine ⟨hA.1, fun v hv hvA => ?_⟩
  have hne : ∀ a ∈ A, v ≠ a := fun a ha h => hvA (h ▸ ha)
  rcases hA.2 v hv hvA with h | h
  · exact Or.inr fun a ha h' => h'.2 (h a ha)
  · exact Or.inl fun a ha => ⟨hne a ha, h a ha⟩

lemma IsModule.union (hA : IsModule G M A) (hB : IsModule G M B) (h : (A ∩ B).Nonempty) :
    IsModule G M (A ∪ B) := by
  obtain ⟨c, hc⟩ := h
  rw [mem_inter] at hc
  refine ⟨union_subset hA.1 hB.1, fun v hv hvn => ?_⟩
  rw [mem_union, not_or] at hvn
  rcases hA.2 v hv hvn.1 with h1 | h1 <;> rcases hB.2 v hv hvn.2 with h2 | h2
  · exact Or.inl fun a ha => (mem_union.1 ha).elim (h1 a) (h2 a)
  · exact absurd (h1 c hc.1) (h2 c hc.2)
  · exact absurd (h2 c hc.2) (h1 c hc.1)
  · exact Or.inr fun a ha => (mem_union.1 ha).elim (h1 a) (h2 a)

/-- A disconnected set splits into two nonempty anticomplete modules. -/
lemma split_of_not_conn (h : ¬ Conn G M) :
    ∃ B ⊆ M, B.Nonempty ∧ (M \ B).Nonempty ∧ IsModule G M B ∧ IsModule G M (M \ B) := by
  unfold Conn at h
  push Not at h
  obtain ⟨B, hBM, hB, hB', hno⟩ := h
  refine ⟨B, hBM, hB, hB', ⟨hBM, fun v hv hvB => Or.inr fun a ha h => ?_⟩,
    ⟨sdiff_subset, fun v hv hvB => Or.inr fun a ha h => ?_⟩⟩
  · exact hno a ha v (mem_sdiff.2 ⟨hv, hvB⟩) h.symm
  · exact hno v (by simpa [hv] using hvB) a ha h

/-- If `G[M]` and its complement are connected, then two proper modules that meet do not
cover `M`. -/
lemma union_ne_of_proper (hc : Conn G M) (hc' : Conn Gᶜ M) (hA : IsModule G M A)
    (hB : IsModule G M B) (hAM : A ≠ M) (hBM : B ≠ M) (h : (A ∩ B).Nonempty) : A ∪ B ≠ M := by
  intro hU
  obtain ⟨c, hc0⟩ := h
  rw [mem_inter] at hc0
  obtain ⟨u, huM, huB⟩ : ∃ u ∈ M, u ∉ B := by
    by_contra h
    push Not at h
    exact hBM (hB.1.antisymm h)
  have huA : u ∈ A := by
    rw [← hU, mem_union] at huM
    exact huM.resolve_right huB
  have hR : (M \ A).Nonempty := by
    rw [sdiff_nonempty]
    exact fun h => hAM (hA.1.antisymm h)
  have hRB : ∀ w ∈ M \ A, w ∈ B := by
    intro w hw
    rw [mem_sdiff, ← hU, mem_union] at hw
    exact hw.1.resolve_left hw.2
  have huM' : u ∈ M := hA.1 huA
  have hsd : M \ (M \ A) = A := Finset.sdiff_sdiff_eq_self hA.1
  rcases hB.2 u huM' huB with hu | hu
  · have hcomp : ∀ w ∈ M \ A, ∀ a ∈ A, G.Adj w a := by
      intro w hw a ha
      rcases hA.2 w (mem_sdiff.1 hw).1 (mem_sdiff.1 hw).2 with h | h
      · exact h a ha
      · exact absurd (hu w (hRB w hw)).symm (h u huA)
    obtain ⟨w, hw, a, ha, hwa⟩ := hc' (M \ A) sdiff_subset hR (by rw [hsd]; exact ⟨u, huA⟩)
    rw [hsd] at ha
    exact hwa.2 (hcomp w hw a ha)
  · have hcomp : ∀ w ∈ M \ A, ∀ a ∈ A, ¬ G.Adj w a := by
      intro w hw a ha
      rcases hA.2 w (mem_sdiff.1 hw).1 (mem_sdiff.1 hw).2 with h | h
      · exact absurd (h u huA).symm (hu w (hRB w hw))
      · exact h a ha
    obtain ⟨w, hw, a, ha, hwa⟩ := hc (M \ A) sdiff_subset hR (by rw [hsd]; exact ⟨u, huA⟩)
    rw [hsd] at ha
    exact hcomp w hw a ha hwa

/-- The maximal proper modules of a connected and co-connected set partition it. -/
lemma exists_max_modules (hc : Conn G M) (hc' : Conn Gᶜ M) (hM : 1 < #M) :
    ∃ P : Finset (Finset V), (∀ c ∈ P, IsModule G M c ∧ c.Nonempty ∧ c ≠ M) ∧
      (P : Set (Finset V)).PairwiseDisjoint id ∧ P.biUnion id = M ∧
      ∀ A, IsModule G M A → A ≠ M → ∀ c ∈ P, (A ∩ c).Nonempty → A ⊆ c := by
  classical
  let P := M.powerset.filter fun c => IsModule G M c ∧ c.Nonempty ∧ c ≠ M ∧
    ∀ d, IsModule G M d → d ≠ M → c ⊆ d → d = c
  have hmem : ∀ c, c ∈ P ↔ IsModule G M c ∧ c.Nonempty ∧ c ≠ M ∧
      ∀ d, IsModule G M d → d ≠ M → c ⊆ d → d = c := by
    intro c
    simp only [P, mem_filter, mem_powerset, and_iff_right_iff_imp]
    exact fun h => h.1.1
  have hmax : ∀ A, IsModule G M A → A ≠ M → ∀ c ∈ P, (A ∩ c).Nonempty → A ⊆ c := by
    intro A hA hAM c hcP h
    obtain ⟨h1, _, h3, h4⟩ := (hmem c).1 hcP
    rw [inter_comm] at h
    have hu := h1.union hA h
    have := h4 _ hu (union_ne_of_proper hc hc' h1 hA h3 hAM h) subset_union_left
    exact union_eq_left.1 this
  refine ⟨P, fun c h => ?_, ?_, ?_, hmax⟩
  · obtain ⟨h1, h2, h3, _⟩ := (hmem c).1 h
    exact ⟨h1, h2, h3⟩
  · intro c hcP d hdP hcd
    change Disjoint c d
    by_contra h
    rw [not_disjoint_iff_nonempty_inter] at h
    have h1 := (hmem c).1 hcP
    have h2 := (hmem d).1 hdP
    have s1 := hmax c h1.1 h1.2.2.1 d hdP h
    have s2 := hmax d h2.1 h2.2.2.1 c hcP (by rwa [inter_comm])
    exact hcd (s1.antisymm s2)
  · apply Subset.antisymm
    · exact biUnion_subset.2 fun c h => ((hmem c).1 h).1.1
    intro v hv
    let Q := M.powerset.filter fun c => IsModule G M c ∧ c ≠ M ∧ v ∈ c
    have hQ : Q.Nonempty := by
      refine ⟨{v}, ?_⟩
      simp only [Q, mem_filter, mem_powerset, singleton_subset_iff, mem_singleton, and_true]
      refine ⟨hv, ⟨by simpa using hv, fun w _ _ => ?_⟩, ?_⟩
      · by_cases h : G.Adj w v
        · exact Or.inl (by simpa using h)
        · exact Or.inr (by simpa using h)
      · rintro h
        rw [← h] at hM
        simp at hM
    obtain ⟨c, hcQ, hcmax⟩ := exists_max_image Q card hQ
    simp only [Q, mem_filter, mem_powerset] at hcQ
    obtain ⟨_, h1, h2, h3⟩ := hcQ
    refine mem_biUnion.2 ⟨c, (hmem c).2 ⟨h1, ⟨v, h3⟩, h2, fun d hd hdM hcd => ?_⟩, h3⟩
    refine (eq_of_subset_of_card_le hcd (hcmax d ?_)).symm
    simp only [Q, mem_filter, mem_powerset]
    exact ⟨hd.1, hd, hdM, hcd h3⟩

/-- Keeping the parts of size below `m` whole and one vertex of each other part leaves no large
proper module. -/
lemma trimmed_modules (hc : Conn G M) (hc' : Conn Gᶜ M) (P : Finset (Finset V))
    (hP : ∀ c ∈ P, IsModule G M c ∧ c.Nonempty ∧ c ≠ M)
    (hd : (P : Set (Finset V)).PairwiseDisjoint id) (hU : P.biUnion id = M)
    (hmax : ∀ A, IsModule G M A → A ≠ M → ∀ c ∈ P, (A ∩ c).Nonempty → A ⊆ c)
    (F : Finset V) (hFM : F ⊆ M) (hmeet : ∀ c ∈ P, (F ∩ c).Nonempty)
    (A : Finset V) (hA : IsModule G F A) (hAF : A ≠ F) (hA2 : 1 < #A) :
    ∃ c ∈ P, A ⊆ F ∩ c := by
  classical
  set Q := P.filter fun c => (A ∩ c).Nonempty with hQdef
  have hcover : A ⊆ Q.biUnion id := by
    intro a ha
    have := hFM (hA.1 ha)
    rw [← hU, mem_biUnion] at this
    obtain ⟨c, hcP, hac⟩ := this
    exact mem_biUnion.2 ⟨c, mem_filter.2 ⟨hcP, a, mem_inter.2 ⟨ha, hac⟩⟩, hac⟩
  have hsame : ∀ c ∈ P, ∀ d ∈ P, c ≠ d → ∀ u ∈ c, ∀ v ∈ d, ∀ u' ∈ c, ∀ v' ∈ d,
      (G.Adj u v ↔ G.Adj u' v') := by
    intro c hcP d hdP hcd u hu v hv u' hu' v' hv'
    rcases (hP c hcP).1.pure (hP d hdP).1 (hd hcP hdP hcd) with h | h
    · exact iff_of_true (h u hu v hv) (h u' hu' v' hv')
    · exact iff_of_false (h u hu v hv) (h u' hu' v' hv')
  have hQmod : IsModule G M (Q.biUnion id) := by
    refine ⟨biUnion_subset.2 fun c h => (hP c (mem_filter.1 h).1).1.1, fun v hv hvn => ?_⟩
    rw [← hU, mem_biUnion] at hv
    obtain ⟨c, hcP, hvc⟩ := hv
    have hcQ : c ∉ Q := fun h => hvn (mem_biUnion.2 ⟨c, h, hvc⟩)
    obtain ⟨r, hr⟩ := hmeet c hcP
    rw [mem_inter] at hr
    have hrA : r ∉ A := fun h => hcQ (mem_filter.2 ⟨hcP, r, mem_inter.2 ⟨h, hr.2⟩⟩)
    have key : ∀ b ∈ Q.biUnion id, ∃ a ∈ A, (G.Adj v b ↔ G.Adj r a) := by
      intro b hb
      obtain ⟨d, hdQ, hbd⟩ := mem_biUnion.1 hb
      have hcd : c ≠ d := fun h => hcQ (h ▸ hdQ)
      obtain ⟨hdP, a, ha⟩ := mem_filter.1 hdQ
      rw [mem_inter] at ha
      exact ⟨a, ha.1, hsame c hcP d hdP hcd v hvc b hbd r hr.2 a ha.2⟩
    rcases hA.2 r hr.1 hrA with h | h
    · refine Or.inl fun b hb => ?_
      obtain ⟨a, ha, he⟩ := key b hb
      exact he.2 (h a ha)
    · refine Or.inr fun b hb hvb => ?_
      obtain ⟨a, ha, he⟩ := key b hb
      exact h a ha (he.1 hvb)
  by_cases hQM : Q.biUnion id = M
  swap
  · have hAne : A.Nonempty := card_pos.1 (by lia)
    obtain ⟨a, ha⟩ := hAne
    obtain ⟨c, hcQ, hac⟩ := mem_biUnion.1 (hcover ha)
    have hcP := (mem_filter.1 hcQ).1
    have hsub := hmax _ hQmod hQM c hcP ⟨a, mem_inter.2 ⟨hcover ha, hac⟩⟩
    exact ⟨c, hcP, fun b hb => mem_inter.2 ⟨hA.1 hb, hsub (hcover hb)⟩⟩
  -- every part meets `A`
  exfalso
  have hall : ∀ c ∈ P, (A ∩ c).Nonempty := by
    intro c hcP
    obtain ⟨r, hr⟩ := (hP c hcP).2.1
    have : r ∈ Q.biUnion id := hQM.symm ▸ (hP c hcP).1.1 hr
    obtain ⟨d, hdQ, hrd⟩ := mem_biUnion.1 this
    have : c = d := by
      by_contra h
      exact Finset.disjoint_left.1 (hd hcP (mem_filter.1 hdQ).1 h) hr hrd
    exact (mem_filter.1 (this ▸ hdQ : c ∈ Q)).2
  obtain ⟨v, hvF, hvA⟩ : ∃ v ∈ F, v ∉ A := by
    by_contra h
    push Not at h
    exact hAF (hA.1.antisymm h)
  have hvM := hFM hvF
  rw [← hU, mem_biUnion] at hvM
  obtain ⟨c, hcP, hvc⟩ := hvM
  change v ∈ c at hvc
  have hcM : (M \ c).Nonempty := by
    rw [sdiff_nonempty]
    exact fun h => (hP c hcP).2.2 ((hP c hcP).1.1.antisymm h)
  have hsd : M \ (M \ c) = c := Finset.sdiff_sdiff_eq_self (hP c hcP).1.1
  have key : ∀ w ∈ M \ c, ∀ u ∈ c, ∃ a ∈ A, (G.Adj w u ↔ G.Adj v a) := by
    intro w hw u hu
    rw [mem_sdiff, ← hU, mem_biUnion] at hw
    obtain ⟨⟨d, hdP, hwd⟩, hwc⟩ := hw
    have hcd : c ≠ d := fun h => hwc (h ▸ hwd)
    obtain ⟨a, ha⟩ := hall d hdP
    rw [mem_inter] at ha
    refine ⟨a, ha.1, ?_⟩
    rw [G.adj_comm]
    exact hsame c hcP d hdP hcd u hu w hwd v hvc a ha.2
  rcases hA.2 v hvF hvA with h | h
  · obtain ⟨w, hw, u, hu, hwu⟩ := hc' (M \ c) sdiff_subset hcM (by rw [hsd]; exact (hP c hcP).2.1)
    rw [hsd] at hu
    obtain ⟨a, ha, he⟩ := key w hw u hu
    exact hwu.2 (he.2 (h a ha))
  · obtain ⟨w, hw, u, hu, hwu⟩ := hc (M \ c) sdiff_subset hcM (by rw [hsd]; exact (hP c hcP).2.1)
    rw [hsd] at hu
    obtain ⟨a, ha, he⟩ := key w hw u hu
    exact h a ha (he.1 hwu)

end Modules

section Union

variable [DecidableEq V] {G : SimpleGraph V}

lemma small_union (τ : ℝ) (L R : Finset V) (hL : Small G τ L) (hR : (#R : ℝ) ≤ τ)
    (hLR : ∀ u ∈ L, ∀ v ∈ R, ¬ G.Adj u v) : Small G τ (L ∪ R) := by
  intro A hA hc
  by_cases h1 : A ⊆ L
  · exact hL A h1 hc
  by_cases h2 : A ∩ L = ∅
  · refine le_trans ?_ hR
    refine Nat.cast_le.2 (card_le_card fun a ha => ?_)
    refine (mem_union.1 (hA ha)).resolve_left fun h => ?_
    exact notMem_empty a (h2 ▸ mem_inter.2 ⟨ha, h⟩)
  obtain ⟨a, haA, haL⟩ := not_subset.1 h1
  obtain ⟨u, hu, v, hv, huv⟩ := hc (A ∩ L) inter_subset_left (nonempty_iff_ne_empty.2 h2)
    ⟨a, mem_sdiff.2 ⟨haA, fun h => haL (mem_inter.1 h).2⟩⟩
  rw [mem_sdiff, mem_inter] at hv
  refine absurd huv (hLR u (mem_inter.1 hu).2 v ?_)
  exact (mem_union.1 (hA hv.1)).resolve_left fun h => hv.2 ⟨hv.1, h⟩

/-- The induction over the modular decomposition. A set `M` with `w ≤ #M` contains a pairwise pure
family `Lv` of disjoint sets of size at least `w`, and two sets `L0`, `L1` whose connected subsets
in `G`, resp. `Gᶜ`, have at most `β` vertices, with
`#M ≤ #L0 + #L1 + (2 #Lv - 1) β + (2 #Lv - 2) (2 γ)`, where `γ` bounds the size of such sets. -/
lemma heavy_structure (w β γ : ℝ) (hw : 0 < w) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hchain : ∀ L : Finset V, Small G β L → (#L : ℝ) ≤ γ)
    (hchain' : ∀ L : Finset V, Small Gᶜ β L → (#L : ℝ) ≤ γ)
    (node : ∀ M : Finset V, w ≤ #M → ∃ P : Finset (Finset V),
      (∀ c ∈ P, IsModule G M c ∧ c.Nonempty ∧ c ≠ M) ∧
      (P : Set (Finset V)).PairwiseDisjoint id ∧ P.biUnion id = M ∧
      ∑ c ∈ P with ¬ w ≤ #c, (#c : ℝ) ≤ β)
    (M : Finset V) (hM : w ≤ #M) :
    ∃ (Lv : Finset (Finset V)) (L0 L1 : Finset V), Lv.Nonempty ∧
      (∀ l ∈ Lv, l ⊆ M ∧ w ≤ #l) ∧
      (Lv : Set (Finset V)).Pairwise (fun c d => Disjoint c d ∧ PureBetween G c d) ∧
      L0 ⊆ M ∧ L1 ⊆ M ∧ Small G β L0 ∧ Small Gᶜ β L1 ∧
      (#M : ℝ) ≤ #L0 + #L1 + (2 * #Lv - 1) * β + (2 * #Lv - 2) * (2 * γ) := by
  classical
  induction M using Finset.strongInduction with
  | H M ih =>
    obtain ⟨P, hP, hd, hU, hlight⟩ := node M hM
    set H := P.filter fun c => w ≤ #c with hHdef
    have hsum : (#M : ℝ) = ∑ c ∈ H, (#c : ℝ) + ∑ c ∈ P with ¬ w ≤ #c, (#c : ℝ) := by
      rw [sum_filter_add_sum_filter_not P (fun c => w ≤ #c) (fun c => (#c : ℝ))]
      conv_lhs => rw [← hU]
      rw [card_biUnion hd]
      push_cast; rfl
    have hsmall0 : Small G β ∅ := fun A hA _ => by
      rw [subset_empty.1 hA]; simpa using hβ
    have hsmall1 : Small Gᶜ β ∅ := fun A hA _ => by
      rw [subset_empty.1 hA]; simpa using hβ
    have hlt : ∀ c ∈ H, c ⊂ M := fun c hc => by
      have h := hP c (mem_filter.1 hc).1
      exact h.1.1.ssubset_of_ne h.2.2
    have hIH : ∀ c ∈ H, _ := fun c hc => ih c (hlt c hc) (mem_filter.1 hc).2
    rcases Nat.lt_trichotomy #H 1 with hH | hH | hH
    · have hHe : H = ∅ := card_eq_zero.1 (by lia)
      rw [hHe, sum_empty, zero_add] at hsum
      refine ⟨{M}, ∅, ∅, singleton_nonempty _, ?_, by simp, empty_subset _, empty_subset _,
        hsmall0, hsmall1, ?_⟩
      · simpa using hM
      · simp only [card_empty, Nat.cast_zero, card_singleton, Nat.cast_one]
        linarith
    · obtain ⟨N, hN⟩ := card_eq_one.1 hH
      have hNH : N ∈ H := hN ▸ mem_singleton_self N
      have hNmod := (hP N (mem_filter.1 hNH).1).1
      obtain ⟨Lv, L0, L1, h1, h2, h3, h4, h5, h6, h7, h8⟩ := hIH N hNH
      rw [hN, sum_singleton] at hsum
      set R := M \ N with hRdef
      have hR : (#R : ℝ) ≤ β := by
        have : (#R : ℝ) + #N = #M := by
          exact_mod_cast card_sdiff_add_card_eq_card hNmod.1
        linarith
      set R0 := R.filter fun v => ∀ a ∈ N, ¬ G.Adj v a with hR0
      set R1 := R.filter fun v => ¬ ∀ a ∈ N, ¬ G.Adj v a with hR1
      have hR01 : (#R0 : ℝ) + #R1 = #R := by
        exact_mod_cast card_filter_add_card_filter_not (s := R)
          (fun v => ∀ a ∈ N, ¬ G.Adj v a)
      have hR1c : ∀ v ∈ R1, ∀ a ∈ N, G.Adj v a := by
        intro v hv
        obtain ⟨hvR, hne⟩ := mem_filter.1 hv
        rw [mem_sdiff] at hvR
        exact (hNmod.2 v hvR.1 hvR.2).resolve_right hne
      have hsub : ∀ T ⊆ R, ∀ L ⊆ N, L ∪ T ⊆ M := fun T hT L hL =>
        union_subset (hL.trans hNmod.1) (hT.trans sdiff_subset)
      have hdisj : ∀ T ⊆ R, ∀ L ⊆ N, Disjoint L T := fun T hT L hL =>
        disjoint_sdiff.mono hL hT
      refine ⟨Lv, L0 ∪ R0, L1 ∪ R1, h1,
        fun l hl => ⟨(h2 l hl).1.trans hNmod.1, (h2 l hl).2⟩, h3,
        hsub _ (filter_subset _ _) _ h4, hsub _ (filter_subset _ _) _ h5, ?_, ?_, ?_⟩
      · refine small_union β L0 R0 h6 (le_trans ?_ hR) fun u hu v hv h => ?_
        · exact_mod_cast card_filter_le _ _
        · exact (mem_filter.1 hv).2 u (h4 hu) h.symm
      · refine small_union β L1 R1 h7 (le_trans ?_ hR) fun u hu v hv h => ?_
        · exact_mod_cast card_filter_le _ _
        · exact h.2 (hR1c v hv u (h5 hu)).symm
      · rw [card_union_of_disjoint (hdisj _ (filter_subset _ _) _ h4),
          card_union_of_disjoint (hdisj _ (filter_subset _ _) _ h5)]
        have : (#R : ℝ) + #N = #M := by
          exact_mod_cast card_sdiff_add_card_eq_card hNmod.1
        push_cast
        linarith
    · choose! Lv L0 L1 h1 h2 h3 h4 h5 h6 h7 h8 using hIH
      have hHP : ∀ c ∈ H, c ∈ P := fun c hc => (mem_filter.1 hc).1
      have hdisjLv : (H : Set (Finset V)).PairwiseDisjoint Lv := by
        intro c hc d hd' hcd
        change Disjoint (Lv c) (Lv d)
        refine Finset.disjoint_left.2 fun l hlc hld => ?_
        have hne : l.Nonempty := by
          rw [← card_pos]
          exact_mod_cast hw.trans_le (h2 c hc l hlc).2
        obtain ⟨v, hv⟩ := hne
        exact Finset.disjoint_left.1 (hd (hHP c hc) (hHP d hd') hcd)
          ((h2 c hc l hlc).1 hv) ((h2 d hd' l hld).1 hv)
      set Lv' := H.biUnion Lv with hLv'
      have hcard : (#Lv' : ℝ) = ∑ c ∈ H, (#(Lv c) : ℝ) := by
        rw [hLv', card_biUnion hdisjLv]; push_cast; rfl
      refine ⟨Lv', ∅, ∅, ?_, ?_, ?_, empty_subset _, empty_subset _, hsmall0, hsmall1, ?_⟩
      · obtain ⟨c, hc⟩ := card_pos.1 (show 0 < #H by lia)
        obtain ⟨l, hl⟩ := h1 c hc
        exact ⟨l, mem_biUnion.2 ⟨c, hc, hl⟩⟩
      · intro l hl
        obtain ⟨c, hc, hlc⟩ := mem_biUnion.1 hl
        exact ⟨(h2 c hc l hlc).1.trans (hP c (hHP c hc)).1.1, (h2 c hc l hlc).2⟩
      · intro l hl l' hl' hne
        obtain ⟨c, hc, hlc⟩ := mem_biUnion.1 hl
        obtain ⟨d, hd', hld⟩ := mem_biUnion.1 hl'
        by_cases hcd : c = d
        · subst hcd
          exact h3 c hc hlc hld hne
        have hdj : Disjoint c d := hd (hHP c hc) (hHP d hd') hcd
        have s1 := (h2 c hc l hlc).1
        have s2 := (h2 d hd' l' hld).1
        refine ⟨hdj.mono s1 s2, ?_⟩
        rcases (hP c (hHP c hc)).1.pure (hP d (hHP d hd')).1 hdj with h | h
        · exact Or.inl fun u hu v hv => h u (s1 hu) v (s2 hv)
        · exact Or.inr fun u hu v hv => h u (s1 hu) v (s2 hv)
      · have hbound : ∀ c ∈ H, (#c : ℝ) ≤ 2 * γ + (2 * #(Lv c) - 1) * β
            + (2 * #(Lv c) - 2) * (2 * γ) := by
          intro c hc
          have := h8 c hc
          have := hchain _ (h6 c hc)
          have := hchain' _ (h7 c hc)
          linarith
        have h9 := sum_le_sum hbound
        have h10 : ∑ c ∈ H, (2 * γ + (2 * (#(Lv c) : ℝ) - 1) * β + (2 * #(Lv c) - 2) * (2 * γ))
            = (2 * #Lv' - #H) * β + (2 * #Lv' - #H) * (2 * γ) := by
          rw [hcard]
          simp only [sum_add_distrib, sub_mul, sum_sub_distrib, mul_assoc, ← mul_sum,
            ← sum_mul, sum_const, nsmul_eq_mul]
          ring
        have h11 : (2 : ℝ) ≤ #H := by exact_mod_cast hH
        have h12 : (#M : ℝ) ≤ ∑ c ∈ H, (#c : ℝ) + β := by linarith
        have := mul_nonneg (show (0 : ℝ) ≤ #H - 2 by linarith) hβ
        have := mul_nonneg (show (0 : ℝ) ≤ #H - 2 by linarith) hγ
        simp only [card_empty, Nat.cast_zero]
        nlinarith

end Union

/-! ### The lemma -/

section Nguyen

variable [Fintype V] [DecidableEq V] {G : SimpleGraph V}

omit [Fintype V] [DecidableEq V] in
lemma pure_compl {A B : Finset V} (h : Disjoint A B) :
    PureBetween Gᶜ A B ↔ PureBetween G A B := by
  have key : ∀ u ∈ A, ∀ v ∈ B, (Gᶜ.Adj u v ↔ ¬ G.Adj u v) := by
    intro u hu v hv
    rw [compl_adj, and_iff_right]
    rintro rfl
    exact Finset.disjoint_left.1 h hu hv
  constructor
  · rintro (h1 | h1)
    · exact Or.inr fun u hu v hv => (key u hu v hv).1 (h1 u hu v hv)
    · exact Or.inl fun u hu v hv => by_contra fun h2 => h1 u hu v hv ((key u hu v hv).2 h2)
  · rintro (h1 | h1)
    · exact Or.inr fun u hu v hv h2 => (key u hu v hv).1 h2 (h1 u hu v hv)
    · exact Or.inl fun u hu v hv => (key u hu v hv).2 (h1 u hu v hv)

omit [Fintype V] [DecidableEq V] in
lemma hasPureBlockade_compl (Z : Finset V) (k : ℕ) (w : ℝ) :
    HasPureBlockade Gᶜ Z k w ↔ HasPureBlockade G Z k w := by
  refine exists_congr fun B => and_congr_right fun _ => ?_
  refine forall_congr' fun i => forall_congr' fun j => imp_congr_right fun _ => ?_
  exact and_congr_right fun h => pure_compl h

set_option maxHeartbeats 800000 in
-- one long case analysis over the modular decomposition
/-- **Nguyen's Lemma 3.5**: a graph with more than `x^(-4)` vertices has a pure blockade of
length `k ∈ [y^(-1/2), 1/x]` and width `n / k^8`, or an induced subgraph on at least `y^2 n`
vertices that is `(3, x)`-splittable. -/
theorem nguyen_lemma (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1 / 256)
    (hn : 1 / x ^ 4 < (Fintype.card V : ℝ)) :
    (∃ k : ℕ, 1 / Real.sqrt y ≤ (k : ℝ) ∧ (k : ℝ) ≤ 1 / x ∧
        HasPureBlockade G univ k ((Fintype.card V : ℝ) / (k : ℝ) ^ 8)) ∨
      ∃ S : Finset V, y ^ 2 * (Fintype.card V : ℝ) ≤ #S ∧ PathSplittable G S 3 x := by
  classical
  set n : ℝ := (Fintype.card V : ℝ) with hndef
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hno, hsplit⟩ := hcon
  obtain ⟨t, a, q, ht0, ht16, rfl, hsq, ha16, hat, hat', haq, hqx, hqx', _⟩ :=
    cutoffs x y hx hxy hy
  rw [hsq] at hno
  have hx256 : x ≤ 1 / 256 := hxy.trans hy
  have hn4 : 1 < x ^ 4 * n := by
    rw [div_lt_iff₀ (by positivity)] at hn
    linarith
  have hn0 : 0 < n := lt_trans (by positivity) hn
  have ha0 : (0 : ℝ) < a := by positivity
  have ha16' : (16 : ℝ) ≤ a := by exact_mod_cast ha16
  have haq' : (a : ℝ) ≤ q := by exact_mod_cast haq
  have ha_inv : 1 / t ≤ (a : ℝ) := by rwa [div_le_iff₀ ht0]
  -- no pure blockade whose length lies in `[a, q]`
  have noB : ∀ k : ℕ, a ≤ k → k ≤ q → ∀ B : Fin k → Finset V,
      (∀ i, (B i).Nonempty ∧ n / (k : ℝ) ^ 8 ≤ #(B i)) →
      (∀ i j, i ≠ j → Disjoint (B i) (B j) ∧ PureBetween G (B i) (B j)) → False := by
    intro k h1 h2 B hB hBp
    refine hno ⟨k, ha_inv.trans (by exact_mod_cast h1),
      (show (k : ℝ) ≤ q by exact_mod_cast h2).trans hqx, B, fun i => ⟨subset_univ _, hB i⟩, hBp⟩
  -- every large induced subgraph has a large proper module
  have hmodule : ∀ F : Finset V, (t ^ 2) ^ 2 * n ≤ #F →
      ∃ A, IsModule G F A ∧ A ≠ F ∧ 4 * x ^ 4 * n ≤ #A := by
    intro F hF
    have hFsplit : ¬ PathSplittable G F 3 x := fun h => hsplit ⟨F, hF, h⟩
    unfold PathSplittable at hFsplit
    push Not at hFsplit
    obtain ⟨X, Y, hXY, hdis, hX, hY, hpath⟩ := hFsplit
    set k := ⌊1 / (8 * x)⌋₊ with hk
    have hk1 : (k : ℝ) ≤ 1 / (8 * x) := Nat.floor_le (by positivity)
    have hk2 : 1 / (8 * x) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
    have hkx : 8 * x * k ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at hk1
      linarith
    have hak : a ≤ k := by
      refine Nat.le_floor ?_
      rw [le_div_iff₀ (by positivity)]
      have h1 : x * (8 * a) ≤ t ^ 2 * (8 * a) :=
        mul_le_mul_of_nonneg_right hxy (by positivity)
      have h2 : t ^ 2 * (8 * a) = 8 * t * (a * t) := by ring
      have h3 : (a : ℝ) * t ≤ 1 + t := by linarith
      nlinarith
    have hak' : (a : ℝ) ≤ k := by exact_mod_cast hak
    have hk0 : (0 : ℝ) < k := by linarith
    have hkq : k ≤ q := by
      have h1 : (k : ℝ) ≤ q := by
        have h2 : 8 ≤ 1 / x * (1 / 32) := by
          rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
          linarith
        have h3 : 1 / (8 * x) = 1 / x * (1 / 8) := by rw [div_mul_div_comm, mul_one, mul_comm]
        linarith
      exact_mod_cast h1
    have hX' : x * ((t ^ 2) ^ 2 * n) ≤ #X := le_trans (mul_le_mul_of_nonneg_left hF hx.le) hX
    have hX3 : x ^ 3 * n ≤ #X := by
      refine le_trans ?_ hX'
      have := pow_le_pow_left₀ hx.le hxy 2
      have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this hn0.le) hx.le
      linear_combination this
    have hXk : 8 * x ^ 4 * n * k ≤ #X := by
      refine le_trans ?_ hX3
      have := mul_le_mul_of_nonneg_left hkx (show 0 ≤ x ^ 3 * n by positivity)
      linear_combination this
    have hk8 : n / (k : ℝ) ^ 8 * k ≤ 4 * x ^ 4 * n * k := by
      refine mul_le_mul_of_nonneg_right ?_ hk0.le
      rw [div_le_iff₀ (by positivity)]
      have h1 : 1 ≤ 4 * x ^ 4 * (k : ℝ) ^ 8 := by
        have h2 : 1 ≤ 16 * x * k := by
          have h3 : 1 < 8 * x * ((k : ℝ) + 1) := by
            rw [div_lt_iff₀ (by positivity)] at hk2
            linarith
          have : x * 1 ≤ x * k := mul_le_mul_of_nonneg_left (by linarith) hx.le
          linarith
        have h4 : 1 ≤ (16 * x * k) ^ 4 := one_le_pow₀ h2
        have h5 : (16 : ℝ) ^ 4 ≤ (k : ℝ) ^ 4 * 4 ^ 9 := by
          have := pow_le_pow_left₀ (by norm_num) (le_trans ha16' hak') 4
          norm_num at this ⊢
          linarith
        have h6 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ (k : ℝ) ^ 4 by positivity)
        have h7 : (16 : ℝ) ^ 4 ≤ (k : ℝ) ^ 4 := by
          have := pow_le_pow_left₀ (by norm_num) (le_trans ha16' hak') 4
          linarith
        have h8 := mul_le_mul h7 h4 zero_le_one (by positivity)
        have e : (k : ℝ) ^ 4 * (16 * x * k) ^ 4 = 16 ^ 4 * (x ^ 4 * (k : ℝ) ^ 8) := by ring
        rw [e] at h8
        have h9 : 1 ≤ x ^ 4 * (k : ℝ) ^ 8 := by
          have : (0 : ℝ) < 16 ^ 4 := by positivity
          exact le_of_mul_le_mul_left (by linarith) this
        linarith
      have := mul_le_mul_of_nonneg_right h1 hn0.le
      linear_combination this
    have hbig0 : ∃ C ⊆ X, Conn G C ∧ 4 * x ^ 4 * n ≤ #C := by
      by_contra h
      push Not at h
      obtain ⟨B, hB, hBp⟩ := anti_blockade G X k (n / (k : ℝ) ^ 8) (4 * x ^ 4 * n)
        (by positivity) (by positivity) (fun C hC hc => (h C hC hc).le)
        (by linear_combination hk8 + hXk)
      exact noB k hak hkq B (fun i => (hB i).2)
        (fun i j hij => ⟨(hBp i j hij).1, Or.inr (hBp i j hij).2⟩)
    have hbig : ∃ C ⊆ X, Conn G C ∧ 4 * x ^ 4 * n ≤ #C ∧
        ∀ C' ⊆ X, Conn G C' → #C' ≤ #C := by
      obtain ⟨C0, hC0X, hC0c, hC0⟩ := hbig0
      obtain ⟨C, hC, hmax⟩ := exists_max_image (X.powerset.filter (Conn G)) card
        ⟨C0, mem_filter.2 ⟨mem_powerset.2 hC0X, hC0c⟩⟩
      rw [mem_filter, mem_powerset] at hC
      refine ⟨C, hC.1, hC.2, hC0.trans ?_, fun C' h1 h2 =>
        hmax C' (mem_filter.2 ⟨mem_powerset.2 h1, h2⟩)⟩
      exact_mod_cast hmax C0 (mem_filter.2 ⟨mem_powerset.2 hC0X, hC0c⟩)
    obtain ⟨C, hCX, hCc, hCbig, hCmax⟩ := hbig
    have hXF : X ⊆ F := hXY ▸ subset_union_left
    refine ⟨C, ⟨hCX.trans hXF, fun v hv hvC => ?_⟩, fun h => ?_, hCbig⟩
    swap
    · obtain ⟨v, hv⟩ := hY
      have : v ∈ X := hCX (h.symm ▸ (hXY ▸ mem_union_right _ hv))
      exact Finset.disjoint_left.1 hdis this hv
    by_contra hmix
    rw [not_or] at hmix
    obtain ⟨h1, h2⟩ := hmix
    push Not at h1 h2
    obtain ⟨c1, hc1, hnc1⟩ := h1
    obtain ⟨c2, hc2, hac2⟩ := h2
    set N := C.filter fun c => G.Adj v c with hN
    obtain ⟨p, hp, r, hr, hpr⟩ := hCc N (filter_subset _ _) ⟨c2, mem_filter.2 ⟨hc2, hac2⟩⟩
      ⟨c1, mem_sdiff.2 ⟨hc1, fun h => hnc1 (mem_filter.1 h).2⟩⟩
    rw [hN, mem_filter] at hp
    rw [mem_sdiff, hN, mem_filter, not_and] at hr
    have hvr : ¬ G.Adj v r := hr.2 hr.1
    have hvX : v ∉ X := by
      intro hvX
      have h1 := hCmax (insert v C) (insert_subset hvX hCX)
        (conn_insert hCc hp.1 hp.2)
      rw [card_insert_of_notMem hvC] at h1
      omega
    have hvY : v ∈ Y := (mem_union.1 (hXY.symm ▸ hv)).resolve_left hvX
    have hvr' : v ≠ r := fun h => hvC (h ▸ hr.1)
    have key : ∀ i j : Fin 3, G.Adj (![v, p, r] i) (![v, p, r] j) ↔ (pathGraph 3).Adj i j := by
      intro i j
      have h1 : G.Adj p v := hp.2.symm
      have h2 : G.Adj r p := hpr.symm
      have h3 : ¬ G.Adj r v := fun h => hvr h.symm
      rw [pathGraph_adj]
      have yes : ∀ {a b : V} {i j : ℕ}, G.Adj a b → (i + 1 = j ∨ j + 1 = i) →
          (G.Adj a b ↔ (i + 1 = j ∨ j + 1 = i)) := fun h h' => iff_of_true h h'
      have no : ∀ {a b : V} {i j : ℕ}, ¬ G.Adj a b → ¬ (i + 1 = j ∨ j + 1 = i) →
          (G.Adj a b ↔ (i + 1 = j ∨ j + 1 = i)) := fun h h' => iff_of_false h h'
      fin_cases i <;> fin_cases j
      · exact no (G.irrefl) (by decide)
      · exact yes hp.2 (by decide)
      · exact no hvr (by decide)
      · exact yes h1 (by decide)
      · exact no (G.irrefl) (by decide)
      · exact yes hpr (by decide)
      · exact no h3 (by decide)
      · exact yes h2 (by decide)
      · exact no (G.irrefl) (by decide)
    have hinj : Function.Injective ![v, p, r] := by
      rw [← List.nodup_ofFn]
      simp [hp.2.ne, hpr.ne, hvr']
    have := hpath ⟨⟨![v, p, r], hinj⟩, fun {i j} => key i j⟩ (fun i hi => by
      have : i = 0 := Fin.ext hi
      subst this; exact hvY)
    obtain ⟨j, hj, hjX⟩ := this
    apply hjX
    fin_cases j
    · exact absurd rfl hj
    · exact hCX hp.1
    · exact hCX hr.1
  -- the modular decomposition
  set w : ℝ := t ^ 4 * n with hwdef
  set β : ℝ := 5 / 2 * t ^ 3 * n with hβdef
  have hw1 : 1 < w := by
    have h1 : x ^ 4 ≤ t ^ 4 := by
      have : x ^ 2 ≤ t ^ 4 := by
        have := pow_le_pow_left₀ hx.le hxy 2
        rwa [← pow_mul] at this
        
      refine le_trans ?_ this
      exact pow_le_pow_of_le_one hx.le (by linarith) (by norm_num)
    exact hn4.trans_le (mul_le_mul_of_nonneg_right h1 hn0.le)
  have hw0 : 0 < w := by linarith
  have hβ0 : 0 ≤ β := by positivity
  have h2w : 2 * w ≤ β := by
    have : t * (t ^ 3 * n) ≤ 1 / 16 * (t ^ 3 * n) :=
      mul_le_mul_of_nonneg_right ht16 (by positivity)
    have : (0 : ℝ) ≤ t ^ 3 * n := by positivity
    simp only [hwdef, hβdef]
    linarith
  have hwidth : ∀ k : ℕ, a ≤ k → n / (k : ℝ) ^ 8 ≤ w := by
    intro k hk
    have hk' : (a : ℝ) ≤ k := by exact_mod_cast hk
    have h1 : 1 ≤ (k : ℝ) * t := hat.trans (mul_le_mul_of_nonneg_right hk' ht0.le)
    have h2 : 1 ≤ (k : ℝ) ^ 8 * t ^ 4 := by
      have h3 : 1 ≤ ((k : ℝ) * t) ^ 4 := one_le_pow₀ h1
      have h4 : (1 : ℝ) ≤ (k : ℝ) ^ 4 := one_le_pow₀ (by linarith)
      calc (1 : ℝ) = 1 * 1 := by norm_num
        _ ≤ (k : ℝ) ^ 4 * ((k : ℝ) * t) ^ 4 := mul_le_mul h4 h3 zero_le_one (by positivity)
        _ = (k : ℝ) ^ 8 * t ^ 4 := by ring
    have hk0 : (0 : ℝ) < k := by linarith
    rw [div_le_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right h2 hn0.le
    simp only [hwdef]
    linarith
  -- chain remainders are small
  have hchain : ∀ (G' : SimpleGraph V), (∀ k w', HasPureBlockade G' univ k w' →
      HasPureBlockade G univ k w') → ∀ L : Finset V, Small G' β L → (#L : ℝ) ≤ 3 * t ^ 2 * n := by
    intro G' hG' L hL
    by_contra h
    push Not at h
    have hak : (a : ℝ) * (w + β) ≤ #L := by
      refine le_trans ?_ h.le
      have h1 : (a : ℝ) * (w + β) = (a * t) * (t + 5 / 2) * (t ^ 2 * n) := by
        simp only [hwdef, hβdef]; ring
      have h2 : (a : ℝ) * t * (t + 5 / 2) ≤ 3 := by
        have : (a : ℝ) * t ≤ 17 / 16 := by linarith
        have := mul_le_mul this (show t + 5 / 2 ≤ 41 / 16 by linarith) (by positivity)
          (by norm_num)
        linarith
      have := mul_le_mul_of_nonneg_right h2 (show 0 ≤ t ^ 2 * n by positivity)
      linarith
    obtain ⟨B, hB, hBp⟩ := anti_blockade G' L a w β hw0 hβ0 hL hak
    have := hG' a w ⟨B, fun i => ⟨subset_univ _, (hB i).2⟩,
      fun i j hij => ⟨(hBp i j hij).1, Or.inr (hBp i j hij).2⟩⟩
    obtain ⟨C, hC, hCp⟩ := this
    exact noB a le_rfl haq C (fun i => ⟨(hC i).2.1, (hwidth a le_rfl).trans (hC i).2.2⟩) hCp
  -- the decomposition of a heavy set
  have node : ∀ M : Finset V, w ≤ #M → ∃ P : Finset (Finset V),
      (∀ c ∈ P, IsModule G M c ∧ c.Nonempty ∧ c ≠ M) ∧
      (P : Set (Finset V)).PairwiseDisjoint id ∧ P.biUnion id = M ∧
      ∑ c ∈ P with ¬ w ≤ #c, (#c : ℝ) ≤ β := by
    intro M hM
    have hM1 : 1 < #M := by exact_mod_cast hw1.trans_le hM
    have binary : ∀ B ⊆ M, B.Nonempty → (M \ B).Nonempty → IsModule G M B →
        IsModule G M (M \ B) → ∃ P : Finset (Finset V),
          (∀ c ∈ P, IsModule G M c ∧ c.Nonempty ∧ c ≠ M) ∧
          (P : Set (Finset V)).PairwiseDisjoint id ∧ P.biUnion id = M ∧
          ∑ c ∈ P with ¬ w ≤ #c, (#c : ℝ) ≤ β := by
      intro B hBM hB hB' m1 m2
      have hne : B ≠ M \ B := by
        intro h
        obtain ⟨b, hb⟩ := hB
        exact (mem_sdiff.1 (h ▸ hb)).2 hb
      refine ⟨{B, M \ B}, ?_, ?_, ?_, ?_⟩
      · intro c hc
        rw [mem_insert, mem_singleton] at hc
        rcases hc with rfl | rfl
        · refine ⟨m1, hB, fun h => ?_⟩
          rw [h, sdiff_self] at hB'
          exact not_nonempty_empty hB'
        · exact ⟨m2, hB', fun h => (Finset.sdiff_eq_self_iff_disjoint.1 h |> fun hd => by
            obtain ⟨b, hb⟩ := hB
            exact Finset.disjoint_left.1 hd (hBM hb) hb)⟩
      · rw [coe_pair]
        intro c hc d hd hcd
        rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
        · exact absurd rfl hcd
        · exact disjoint_sdiff
        · exact sdiff_disjoint
        · exact absurd rfl hcd
      · rw [biUnion_insert, singleton_biUnion]
        exact union_sdiff_of_subset hBM
      · rw [sum_filter, sum_pair hne]
        have h1 : ∀ c : Finset V, (if ¬ w ≤ #c then (#c : ℝ) else 0) ≤ w := by
          intro c
          by_cases h : w ≤ #c
          · rw [ite_eq_right (not_not_intro h)]; exact hw0.le
          · rw [ite_eq_left h]; exact (not_le.1 h).le
        have := h1 B
        have := h1 (M \ B)
        linarith
    by_cases hc : Conn G M
    swap
    · obtain ⟨B, hBM, hB, hB', m1, m2⟩ := split_of_not_conn hc
      exact binary B hBM hB hB' m1 m2
    by_cases hc' : Conn Gᶜ M
    swap
    · obtain ⟨B, hBM, hB, hB', m1, m2⟩ := split_of_not_conn hc'
      exact binary B hBM hB hB' (compl_compl G ▸ m1.compl) (compl_compl G ▸ m2.compl)
    obtain ⟨P, hP, hd, hU, hmax⟩ := exists_max_modules hc hc' hM1
    refine ⟨P, hP, hd, hU, ?_⟩
    set light := P.filter fun c => ¬ w ≤ #c with hlight
    set sm := light.filter fun c => (#c : ℝ) < 4 * x ^ 4 * n with hsm
    set lg := light.filter fun c => ¬ (#c : ℝ) < 4 * x ^ 4 * n with hlg
    rw [← sum_filter_add_sum_filter_not light (fun c => (#c : ℝ) < 4 * x ^ 4 * n), ← hsm, ← hlg]
    have hsmP : sm ⊆ P := (filter_subset _ _).trans (filter_subset _ _)
    have hlgP : lg ⊆ P := (filter_subset _ _).trans (filter_subset _ _)
    have hsmall : ∑ c ∈ sm, (#c : ℝ) < w := by
      by_contra hbig
      push Not at hbig
      have : Nonempty V := ⟨(card_pos.1 (show 0 < #M by omega)).choose⟩
      have hrep : ∀ c ∈ P, ∃ r, r ∈ c := fun c hc => (hP c hc).2.1
      choose! r hr using hrep
      set F := sm.biUnion id ∪ (P \ sm).image r with hF
      have hFM : F ⊆ M := by
        refine union_subset (biUnion_subset.2 fun c hc => (hP c (hsmP hc)).1.1) ?_
        intro v hv
        obtain ⟨c, hc, rfl⟩ := mem_image.1 hv
        have hcP := (mem_sdiff.1 hc).1
        exact (hP c hcP).1.1 (hr c hcP)
      have hFw : w ≤ #F := by
        refine hbig.trans ?_
        have h1 : ∑ c ∈ sm, (#c : ℝ) = #(sm.biUnion id) := by
          rw [card_biUnion (hd.subset (by exact_mod_cast hsmP))]
          push_cast; rfl
        rw [h1]
        exact_mod_cast card_le_card subset_union_left
      have hmeet : ∀ c ∈ P, (F ∩ c).Nonempty := by
        intro c hc
        refine ⟨r c, mem_inter.2 ⟨?_, hr c hc⟩⟩
        by_cases h : c ∈ sm
        · exact mem_union_left _ (mem_biUnion.2 ⟨c, h, hr c hc⟩)
        · exact mem_union_right _ (mem_image_of_mem _ (mem_sdiff.2 ⟨hc, h⟩))
      have hFt : (t ^ 2) ^ 2 * n ≤ #F := by
        rw [← pow_mul]; exact hFw
      obtain ⟨A, hA, hAF, hAbig⟩ := hmodule F hFt
      have h4 : 1 < #A := by
        have : (1 : ℝ) < #A := by
          have : 0 ≤ x ^ 4 * n := by positivity
          linarith
        exact_mod_cast this
      obtain ⟨c, hcP, hAc⟩ := trimmed_modules hc hc' P hP hd hU hmax F hFM hmeet A hA hAF h4
      have hcsm : c ∈ sm := by
        by_contra hcs
        have : #A ≤ 1 := by
          refine card_le_one.2 fun u hu v hv => ?_
          have key : ∀ z ∈ A, z = r c := by
            intro z hz
            have hz' := mem_inter.1 (hAc hz)
            rcases mem_union.1 hz'.1 with h | h
            · obtain ⟨d, hd', hzd⟩ := mem_biUnion.1 h
              have : d = c := by
                by_contra hdc
                exact Finset.disjoint_left.1 (hd (hsmP hd') hcP hdc) hzd hz'.2
              exact absurd (this ▸ hd') hcs
            · obtain ⟨d, hd', rfl⟩ := mem_image.1 h
              have hdP := (mem_sdiff.1 hd').1
              have : d = c := by
                by_contra hdc
                exact Finset.disjoint_left.1 (hd hdP hcP hdc) (hr d hdP) hz'.2
              rw [this]
          rw [key u hu, key v hv]
        omega
      have h5 : (#A : ℝ) ≤ #c := by
        exact_mod_cast card_le_card fun z hz => (mem_inter.1 (hAc hz)).2
      have := (mem_filter.1 hcsm).2
      linarith
    have hlarge : ∑ c ∈ lg, (#c : ℝ) ≤ ((a : ℝ) - 1) * w + n * (1 / (a : ℝ) ^ 2 *
        (1 / ((a : ℝ) - 1))) := by
      have hq4 : n / (q : ℝ) ^ 4 ≤ 4 * x ^ 4 * n := by
        have hqx1 : 255 / 256 ≤ (q : ℝ) * x := by
          have := mul_le_mul_of_nonneg_right hqx' hx.le
          rw [sub_mul, div_mul_cancel₀ _ hx.ne'] at this
          linarith
        have h1 : 1 ≤ 4 * ((q : ℝ) * x) ^ 4 := by
          have := pow_le_pow_left₀ (by norm_num) hqx1 4
          norm_num at this ⊢
          linarith
        rw [div_le_iff₀ (pow_pos (ha0.trans_le haq') _)]
        have := mul_le_mul_of_nonneg_right h1 hn0.le
        nlinarith
      have hcount := sum_le_of_counts lg (fun c => (#c : ℝ)) (fun k => n / (k : ℝ) ^ 4)
        (fun k => (k : ℝ) - 1) w a q haq
        (fun k hk => by
          have : (0 : ℝ) < k := by
            have : (a : ℝ) ≤ k := by exact_mod_cast hk
            linarith
          exact div_le_div_of_nonneg_left hn0.le (by positivity)
            (pow_le_pow_left₀ this.le (by push_cast; linarith) 4))
        (by
          have h1 : 1 ≤ (a : ℝ) ^ 4 * t ^ 4 := by
            rw [← mul_pow]; exact one_le_pow₀ hat
          rw [div_le_iff₀ (by positivity)]
          have := mul_le_mul_of_nonneg_right h1 hn0.le
          simp only [hwdef]
          linarith)
        (fun c hc => by
          have := (mem_filter.1 (mem_filter.1 hc).1).2
          exact (not_le.1 this).le)
        (fun c hc => hq4.trans (not_lt.1 (mem_filter.1 hc).2))
        (fun k hk hkq => by
          have hk1 : 1 ≤ k := by omega
          have hlt : #{c ∈ lg | n / (k : ℝ) ^ 4 ≤ #c} < k := by
            by_contra h
            push Not at h
            obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq h
            let e := (T.equivFinOfCardEq hTc).symm
            have hmem : ∀ i, (e i).1 ∈ P ∧ n / (k : ℝ) ^ 4 ≤ #(e i).1 := fun i => by
              have := mem_filter.1 (hT (e i).2)
              exact ⟨hlgP this.1, this.2⟩
            have hne : ∀ i j, i ≠ j → (e i).1 ≠ (e j).1 := fun i j hij h =>
              hij (e.injective (Subtype.ext h))
            refine noB k hk hkq (fun i => (e i).1) (fun i => ⟨(hP _ (hmem i).1).2.1, ?_⟩)
              (fun i j hij => ?_)
            · have hk0 : (0 : ℝ) < k := by exact_mod_cast hk1
              refine le_trans ?_ (hmem i).2
              exact div_le_div_of_nonneg_left hn0.le (by positivity)
                (pow_le_pow_right₀ (by exact_mod_cast hk1) (by norm_num))
            · have hdj : Disjoint (e i).1 (e j).1 := hd (hmem i).1 (hmem j).1 (hne i j hij)
              exact ⟨hdj, (hP _ (hmem i).1).1.pure (hP _ (hmem j).1).1 hdj⟩
          have : (#{c ∈ lg | n / (k : ℝ) ^ 4 ≤ #c} : ℝ) + 1 ≤ k := by exact_mod_cast hlt
          linarith)
      have h1 : ∑ k ∈ Ico a q, ((((k + 1 : ℕ) : ℝ) - 1) - ((k : ℝ) - 1)) * (n / (k : ℝ) ^ 4)
          = n * ∑ k ∈ Ico a q, (1 : ℝ) / (k : ℝ) ^ (2 + 2) := by
        rw [mul_sum]
        refine sum_congr rfl fun k _ => ?_
        push_cast; ring
      rw [h1] at hcount
      have h2 := mul_le_mul_of_nonneg_left (sum_Ico_inv_pow 2 a q (by omega) haq) hn0.le
      have h3 : 0 ≤ ((q : ℝ) - 1 - #lg) * (n / (q : ℝ) ^ 4) := by
        refine mul_nonneg ?_ (by positivity)
        have h4 : #lg < q := by
          by_contra h
          push Not at h
          obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq h
          let e := (T.equivFinOfCardEq hTc).symm
          have hmem : ∀ i, (e i).1 ∈ P ∧ n / (q : ℝ) ^ 4 ≤ #(e i).1 := fun i => by
            have := hT (e i).2
            exact ⟨hlgP this, hq4.trans (not_lt.1 (mem_filter.1 this).2)⟩
          have hne : ∀ i j, i ≠ j → (e i).1 ≠ (e j).1 := fun i j hij h =>
            hij (e.injective (Subtype.ext h))
          have hq1 : 1 ≤ q := by omega
          refine noB q haq le_rfl (fun i => (e i).1) (fun i => ⟨(hP _ (hmem i).1).2.1, ?_⟩)
            (fun i j hij => ?_)
          · have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
            refine le_trans ?_ (hmem i).2
            exact div_le_div_of_nonneg_left hn0.le (by positivity)
              (pow_le_pow_right₀ (by exact_mod_cast hq1) (by norm_num))
          · have hdj : Disjoint (e i).1 (e j).1 := hd (hmem i).1 (hmem j).1 (hne i j hij)
            exact ⟨hdj, (hP _ (hmem i).1).1.pure (hP _ (hmem j).1).1 hdj⟩
        have : (#lg : ℝ) + 1 ≤ q := by exact_mod_cast h4
        linarith
      linarith
    have h1 : ((a : ℝ) - 1) * w ≤ t ^ 3 * n := by
      have := mul_le_mul_of_nonneg_right hat' (show 0 ≤ t ^ 3 * n by positivity)
      simp only [hwdef]
      linarith
    have h2 : n * (1 / (a : ℝ) ^ 2 * (1 / ((a : ℝ) - 1))) ≤ 16 / 15 * (t ^ 3 * n) := by
      have h3 : 1 / (a : ℝ) ≤ t := by rwa [div_le_iff₀ ha0, mul_comm]
      have h4 : 1 / ((a : ℝ) - 1) ≤ 16 / 15 * t := by
        rw [div_le_iff₀ (by linarith)]
        have : (15 : ℝ) / 16 * a ≤ a - 1 := by linarith
        have := mul_le_mul_of_nonneg_left this ht0.le
        linarith
      have h5 : 1 / (a : ℝ) ^ 2 ≤ t ^ 2 := by
        rw [← one_div_pow]; exact pow_le_pow_left₀ (by positivity) h3 2
      have h6 := mul_le_mul h5 h4 (div_nonneg zero_le_one (by linarith)) (sq_nonneg t)
      have := mul_le_mul_of_nonneg_left h6 hn0.le
      linarith
    have : 0 ≤ t ^ 3 * n := by positivity
    have : w ≤ 1 / 16 * (t ^ 3 * n) := by
      have := mul_le_mul_of_nonneg_right ht16 this
      simp only [hwdef]
      linarith
    simp only [hβdef]
    linarith
  have huniv : w ≤ #(univ : Finset V) := by
    rw [card_univ, ← hndef]
    have : t ^ 4 ≤ 1 := pow_le_one₀ ht0.le (by linarith)
    have := mul_le_mul_of_nonneg_right this hn0.le
    simp only [hwdef]
    linarith
  obtain ⟨Lv, L0, L1, _, h2, h3, _, _, h6, h7, h8⟩ :=
    heavy_structure w β (3 * t ^ 2 * n) hw0 hβ0 (by positivity)
      (hchain G fun _ _ h => h) (hchain Gᶜ fun k w' h => (hasPureBlockade_compl _ _ _).1 h)
      node univ huniv
  rw [card_univ, ← hndef] at h8
  have hL0 := hchain G (fun _ _ h => h) L0 h6
  have hL1 := hchain Gᶜ (fun k w' h => (hasPureBlockade_compl _ _ _).1 h) L1 h7
  have hLv : #Lv < a := by
    by_contra h
    push Not at h
    obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq h
    let e := (T.equivFinOfCardEq hTc).symm
    have hne : ∀ i j, i ≠ j → (e i).1 ≠ (e j).1 := fun i j hij h =>
      hij (e.injective (Subtype.ext h))
    refine noB a le_rfl haq (fun i => (e i).1) (fun i => ?_)
      (fun i j hij => h3 (hT (e i).2) (hT (e j).2) (hne i j hij))
    have hw' := (h2 _ (hT (e i).2)).2
    refine ⟨?_, (hwidth a le_rfl).trans hw'⟩
    rw [← card_pos]
    exact_mod_cast hw0.trans_le hw'
  have hLv' : (#Lv : ℝ) + 1 ≤ a := by exact_mod_cast hLv
  have h9 : (2 * (#Lv : ℝ) - 1) * β + (2 * #Lv - 2) * (2 * (3 * t ^ 2 * n))
      ≤ (2 * a - 3) * β + (2 * a - 4) * (2 * (3 * t ^ 2 * n)) := by
    refine add_le_add (mul_le_mul_of_nonneg_right (by linarith) hβ0)
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have h10 : (2 * (a : ℝ) - 3) * (β + 6 * t ^ 2 * n) ≤ 2 / t * (β + 6 * t ^ 2 * n) := by
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    rw [le_div_iff₀ ht0]
    linarith
  have h11 : 2 / t * (β + 6 * t ^ 2 * n) = (5 * t ^ 2 + 12 * t) * n := by
    simp only [hβdef]
    field_simp
    ring
  have h12 : (5 * t ^ 2 + 12 * t) * n < 1 * n := by
    refine mul_lt_mul_of_pos_right ?_ hn0
    nlinarith
  linarith

end Nguyen

/-! ## A sparse triangle-free graph without large anticomplete pairs -/

section Random

/-- The number of maps with three prescribed values at pairwise compatible places. -/
lemma card_three_values {I : Type*} [Fintype I] [DecidableEq I] (N : ℕ) (p : Fin 3 → I)
    (q : Fin 3 → Fin N) (hpq : ∀ i j, p i = p j → q i = q j → i = j) :
    #(univ.filter fun g : I → Fin N => ∀ i, g (p i) = q i) * N ^ 3 ≤ N ^ Fintype.card I := by
  rcases (univ.filter fun g : I → Fin N => ∀ i, g (p i) = q i).eq_empty_or_nonempty with
    h | ⟨g₀, hg₀⟩
  · simp [h]
  have hp : Function.Injective p := by
    intro i j h
    have h0 := (mem_filter.1 hg₀).2
    exact hpq i j h (by rw [← h0 i, ← h0 j, h])
  let F : (I → Fin N) × (Fin 3 → Fin N) → (I → Fin N) := fun a j =>
    if h : ∃ i, p i = j then a.2 h.choose else a.1 j
  have hF : ∀ a i, F a (p i) = a.2 i := by
    intro a i
    have h : ∃ k, p k = p i := ⟨i, rfl⟩
    simp only [F, dite_eq_left h, hp h.choose_spec]
  have hinj : Set.InjOn F
      ((univ.filter fun g : I → Fin N => ∀ i, g (p i) = q i) ×ˢ (univ : Finset (Fin 3 → Fin N)) :
        Finset _) := by
    rintro ⟨g, z⟩ hg ⟨g', z'⟩ hg' h
    rw [mem_coe, mem_product, mem_filter] at hg hg'
    have hz : z = z' := funext fun i => by
      have := congrFun h (p i)
      rwa [hF, hF] at this
    refine Prod.ext (funext fun j => ?_) hz
    by_cases hj : ∃ i, p i = j
    · obtain ⟨i, rfl⟩ := hj
      exact (hg.1.2 i).trans (hg'.1.2 i).symm
    · have := congrFun h j
      simpa only [F, dite_eq_right hj] using this
  have := card_le_card_of_injOn F (t := univ) (fun _ _ => mem_univ _) hinj
  rwa [card_product, card_univ, card_univ, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin] at this

/-- The number of maps `g` with `g (i, u) ∉ R` for all `u ∈ L`. -/
lemma card_avoid (D N : ℕ) (L R : Finset (Fin N)) :
    #(Fintype.piFinset fun a : Fin D × Fin N => if a.2 ∈ L then Rᶜ else univ)
      = ((N - #R) ^ #L * N ^ (N - #L)) ^ D := by
  have h1 : ∀ u : Fin N, #(if u ∈ L then Rᶜ else (univ : Finset (Fin N)))
      = if u ∈ L then N - #R else N := by
    intro u
    split_ifs <;> simp [card_compl]
  rw [Fintype.card_piFinset, Fintype.prod_prod_type]
  simp only [h1]
  rw [prod_const, card_univ, Fintype.card_fin, prod_ite, prod_const, prod_const]
  congr 3
  · simp
  · rw [filter_notMem_eq_sdiff, ← compl_eq_univ_sdiff, card_compl, Fintype.card_fin]

/-- There are arbitrarily large triangle-free graphs of bounded degree with no anticomplete pair of
width `β n`: take `D` random maps and remove the vertices of large in-degree and on triangles. -/
lemma sparse_graph (β : ℝ) (hβ : 0 < β) :
    ∃ Δ : ℕ, ∀ M : ℕ, ∃ n, M ≤ n ∧ ∃ G : SimpleGraph (Fin n), G.CliqueFree 3 ∧
      (∀ v, ∀ T : Finset (Fin n), (∀ u ∈ T, G.Adj v u) → #T ≤ Δ) ∧
      ∀ U U' : Finset (Fin n), Disjoint U U' → β * n ≤ #U → β * n ≤ #U' →
        ∃ u ∈ U, ∃ v ∈ U', G.Adj u v := by
  classical
  obtain ⟨D, hD⟩ := exists_nat_gt (12 / β ^ 2)
  refine ⟨9 * D, fun M => ?_⟩
  have hD0 : 0 < D := by
    have : (0 : ℝ) < D := lt_trans (by positivity) hD
    exact_mod_cast this
  set N := 2 * M + 256 * D ^ 3 + 1 with hN
  have hN0 : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  set total : ℝ := (N : ℝ) ^ (D * N) with htotal
  have htot0 : 0 < total := by positivity
  have hcardI : Fintype.card (Fin D × Fin N) = D * N := by simp
  -- anticomplete pairs
  let pairs := (univ : Finset (Finset (Fin N) × Finset (Fin N))).filter fun P =>
    β * N / 2 ≤ #P.1 ∧ β * N / 2 ≤ #P.2
  let bad1 := pairs.biUnion fun P =>
    Fintype.piFinset fun a : Fin D × Fin N => if a.2 ∈ P.1 then P.2ᶜ else univ
  have hbad1 : (#bad1 : ℝ) ≤ total / 5 := by
    have one : ∀ P ∈ pairs,
        (#(Fintype.piFinset fun a : Fin D × Fin N => if a.2 ∈ P.1 then P.2ᶜ else univ) : ℝ)
          ≤ total * Real.exp (-(3 * N)) := by
      intro P hP
      obtain ⟨-, h1, h2⟩ := mem_filter.1 hP
      rw [card_avoid]
      set l := #P.1 with hl
      set r := #P.2 with hr
      have hlN : l ≤ N := (card_le_univ _).trans_eq (by simp)
      have hrN : r ≤ N := (card_le_univ _).trans_eq (by simp)
      have hsub : ((N - r : ℕ) : ℝ) ≤ N * Real.exp (-(r / N)) := by
        rw [Nat.cast_sub hrN]
        have h := Real.add_one_le_exp (-((r : ℝ) / N))
        have := mul_le_mul_of_nonneg_left h hNr.le
        have e : (N : ℝ) * (-(r / N) + 1) = N - r := by field_simp; ring
        linarith
      have hpow : ((N - r : ℕ) : ℝ) ^ l * (N : ℝ) ^ (N - l)
          ≤ (N : ℝ) ^ N * Real.exp (-(r / N) * l) := by
        have := pow_le_pow_left₀ (Nat.cast_nonneg _) hsub l
        have := mul_le_mul_of_nonneg_right this (pow_nonneg hNr.le (N - l))
        refine this.trans_eq ?_
        rw [mul_pow, ← Real.exp_nat_mul, mul_right_comm, ← pow_add, Nat.add_sub_cancel' hlN,
          mul_comm (l : ℝ)]
      push_cast
      have := pow_le_pow_left₀ (by positivity) hpow D
      refine this.trans ?_
      rw [mul_pow, ← pow_mul, mul_comm N D, ← htotal, ← Real.exp_nat_mul]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) htot0.le
      have h3 : β ^ 2 * N ^ 2 / 4 ≤ (r : ℝ) * l := by
        have := mul_le_mul h2 h1 (by positivity) (Nat.cast_nonneg _)
        linear_combination this
      have h4 : 12 < (D : ℝ) * β ^ 2 := by
        rwa [div_lt_iff₀ (by positivity)] at hD
      have h5 : 3 * (N : ℝ) ≤ D * (r / N * l) := by
        have e : (D : ℝ) * (r / N * l) = D * (r * l) / N := by ring
        rw [e, le_div_iff₀ hNr]
        have h6 := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg (α := ℝ) D)
        have h7 := mul_le_mul_of_nonneg_right h4.le (show (0 : ℝ) ≤ (N : ℝ) ^ 2 / 4 by positivity)
        linear_combination h6 + h7
      linear_combination h5
    have h1 : (#bad1 : ℝ) ≤ ∑ P ∈ pairs,
        (#(Fintype.piFinset fun a : Fin D × Fin N => if a.2 ∈ P.1 then P.2ᶜ else univ) : ℝ) := by
      exact_mod_cast card_biUnion_le
    have h2 := sum_le_card_nsmul pairs _ _ one
    rw [nsmul_eq_mul] at h2
    have h3 : (#pairs : ℝ) ≤ (4 : ℝ) ^ N := by
      have : #pairs ≤ 4 ^ N := by
        refine (card_le_univ _).trans_eq ?_
        rw [Fintype.card_prod, Fintype.card_finset, Fintype.card_fin, ← mul_pow]
        norm_num
      exact_mod_cast this
    have h4 : (4 : ℝ) ^ N * Real.exp (-(3 * N)) ≤ 1 / 5 := by
      have e : Real.exp (-(3 * N)) = (Real.exp (-3)) ^ N := by
        rw [← Real.exp_nat_mul]; ring_nf
      have h5 : 4 * Real.exp (-3) ≤ 1 / 5 := by
        have h6 : (20 : ℝ) ≤ Real.exp 3 := by
          have h7 := Real.exp_one_gt_d9
          have h8 : Real.exp 3 = Real.exp 1 ^ 3 := by
            rw [← Real.exp_nat_mul]; norm_num
          have h9 := pow_le_pow_left₀ (by norm_num) h7.le 3
          norm_num at h9
          linarith
        rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        linarith
      rw [e, ← mul_pow]
      exact (pow_le_of_le_one (by positivity) (by linarith) hN0.ne').trans h5
    calc (#bad1 : ℝ) ≤ #pairs * (total * Real.exp (-(3 * N))) := h1.trans h2
      _ ≤ (4 : ℝ) ^ N * (total * Real.exp (-(3 * N))) :=
          mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = total * ((4 : ℝ) ^ N * Real.exp (-(3 * N))) := by ring
      _ ≤ total / 5 := by
          have := mul_le_mul_of_nonneg_left h4 htot0.le
          linarith
  -- triangles
  let tri : (Fin D × Fin N → Fin N) → Finset (Fin N × Fin N × Fin N) := fun g =>
    univ.filter fun T =>
      (T.1 ≠ T.2.1 ∧ ∃ i, g (i, T.1) = T.2.1 ∨ g (i, T.2.1) = T.1) ∧
      (T.2.1 ≠ T.2.2 ∧ ∃ i, g (i, T.2.1) = T.2.2 ∨ g (i, T.2.2) = T.2.1) ∧
      (T.2.2 ≠ T.1 ∧ ∃ i, g (i, T.2.2) = T.1 ∨ g (i, T.1) = T.2.2)
  have hsumtri : (∑ g, (#(tri g) : ℝ)) ≤ 8 * D ^ 3 * total := by
    have swap : (∑ g, #(tri g))
        = ∑ T : Fin N × Fin N × Fin N, #(univ.filter fun g => T ∈ tri g) := by
      have := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := (univ : Finset (Fin D × Fin N → Fin N)))
        (t := (univ : Finset (Fin N × Fin N × Fin N))) (fun g T => T ∈ tri g)
      simpa only [bipartiteAbove, bipartiteBelow, filter_univ_mem] using this
    have one : ∀ T : Fin N × Fin N × Fin N,
        (#(univ.filter fun g => T ∈ tri g) : ℝ) * N ^ 3 ≤ 8 * D ^ 3 * total := by
      intro T
      obtain ⟨a, b, c⟩ := T
      by_cases hne : a ≠ b ∧ b ≠ c ∧ c ≠ a
      swap
      · have : (univ.filter fun g => (a, b, c) ∈ tri g) = ∅ := by
          refine filter_false_of_mem fun g _ h => hne ?_
          obtain ⟨-, h1, h2, h3⟩ := mem_filter.1 h
          exact ⟨h1.1, h2.1, h3.1⟩
        rw [this]
        simp only [card_empty, Nat.cast_zero, zero_mul]
        positivity
      obtain ⟨hab, hbc, hca⟩ := hne
      -- each edge is realised by one of the `2 D` choices of a map and a direction
      let src : Fin 3 → Bool → Fin N := fun k d =>
        if d then ![a, b, c] k else ![b, c, a] k
      let tgt : Fin 3 → Bool → Fin N := fun k d =>
        if d then ![b, c, a] k else ![a, b, c] k
      let Q : (Fin 3 → Fin D × Bool) → Finset (Fin D × Fin N → Fin N) := fun ch =>
        univ.filter fun g => ∀ k, g ((ch k).1, src k (ch k).2) = tgt k (ch k).2
      have hsub : (univ.filter fun g => (a, b, c) ∈ tri g) ⊆ univ.biUnion Q := by
        intro g hg
        obtain ⟨-, hg⟩ := mem_filter.1 hg
        obtain ⟨-, ⟨-, i, h1⟩, ⟨-, j, h2⟩, ⟨-, l, h3⟩⟩ := mem_filter.1 hg
        have pick : ∀ k : Fin 3, ∃ c' : Fin D × Bool, g (c'.1, src k c'.2) = tgt k c'.2 := by
          intro k
          fin_cases k
          · rcases h1 with h | h
            · exact ⟨(i, true), h⟩
            · exact ⟨(i, false), h⟩
          · rcases h2 with h | h
            · exact ⟨(j, true), h⟩
            · exact ⟨(j, false), h⟩
          · rcases h3 with h | h
            · exact ⟨(l, true), h⟩
            · exact ⟨(l, false), h⟩
        choose ch hch using pick
        exact mem_biUnion.2 ⟨ch, mem_univ _, mem_filter.2 ⟨mem_univ _, hch⟩⟩
      have hQ : ∀ ch, #(Q ch) * N ^ 3 ≤ N ^ (D * N) := by
        intro ch
        rw [← hcardI]
        refine card_three_values N (fun k => ((ch k).1, src k (ch k).2))
          (fun k => tgt k (ch k).2) fun k l h1 h2 => ?_
        have h3 := (Prod.ext_iff.1 h1).2
        simp only at h2 h3
        revert h2 h3
        generalize (ch k).2 = d
        generalize (ch l).2 = e
        fin_cases k <;> fin_cases l <;> cases d <;> cases e <;>
          simp [src, tgt, hab, hbc, hca, hab.symm, hbc.symm, hca.symm]
      have hcount : #(univ.filter fun g => (a, b, c) ∈ tri g) * N ^ 3
          ≤ (2 * D) ^ 3 * N ^ (D * N) := by
        have h1 := (card_le_card hsub).trans card_biUnion_le
        have h2 := Nat.mul_le_mul_right (N ^ 3) h1
        rw [sum_mul] at h2
        refine h2.trans ((sum_le_card_nsmul _ _ _ fun ch _ => hQ ch).trans_eq ?_)
        rw [card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool,
          Fintype.card_fin, smul_eq_mul, mul_comm D 2]
      have : (#(univ.filter fun g => (a, b, c) ∈ tri g) : ℝ) * N ^ 3
          ≤ (2 * D) ^ 3 * total := by
        rw [htotal]; exact_mod_cast hcount
      linear_combination this
    have h1 := sum_le_card_nsmul (univ : Finset (Fin N × Fin N × Fin N)) _ _ fun T _ => one T
    rw [← sum_mul, nsmul_eq_mul, card_univ, Fintype.card_prod, Fintype.card_prod,
      Fintype.card_fin] at h1
    have h2 : (∑ g, (#(tri g) : ℝ)) = ∑ T, (#(univ.filter fun g => T ∈ tri g) : ℝ) := by
      exact_mod_cast swap
    rw [h2]
    refine le_of_mul_le_mul_right (h1.trans_eq ?_) (pow_pos hNr 3)
    push_cast; ring
  let bad2 := (univ : Finset (Fin D × Fin N → Fin N)).filter fun g => (N : ℝ) / 8 ≤ #(tri g)
  have hbad2 : (#bad2 : ℝ) ≤ total / 4 := by
    have h1 : (#bad2 : ℝ) * (N / 8) ≤ ∑ g ∈ bad2, (#(tri g) : ℝ) := by
      have := card_nsmul_le_sum bad2 (fun g => (#(tri g) : ℝ)) (N / 8) fun g hg =>
        (mem_filter.1 hg).2
      rwa [nsmul_eq_mul] at this
    have h2 : ∑ g ∈ bad2, (#(tri g) : ℝ) ≤ ∑ g, (#(tri g) : ℝ) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => Nat.cast_nonneg _
    have h3 : 256 * (D : ℝ) ^ 3 ≤ N := by
      exact_mod_cast (show 256 * D ^ 3 ≤ N by omega)
    have h4 := mul_le_mul_of_nonneg_right h3 htot0.le
    refine le_of_mul_le_mul_right ?_ (show (0 : ℝ) < N / 8 by positivity)
    linear_combination h1 + h2 + hsumtri + h4 / 32
  -- a good choice of maps
  obtain ⟨g, hg1, hg2⟩ : ∃ g, g ∉ bad1 ∧ g ∉ bad2 := by
    by_contra h
    push Not at h
    have h1 : (univ : Finset (Fin D × Fin N → Fin N)) ⊆ bad1 ∪ bad2 := fun g _ => by
      by_cases hg : g ∈ bad1
      · exact mem_union_left _ hg
      · exact mem_union_right _ (h g hg)
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    rw [card_univ, Fintype.card_fun, hcardI, Fintype.card_fin] at h2
    have h3 : total ≤ #bad1 + #bad2 := by
      rw [htotal]; exact_mod_cast h2
    linarith
  have htri : (#(tri g) : ℝ) < N / 8 := by
    by_contra h
    exact hg2 (mem_filter.2 ⟨mem_univ _, not_lt.1 h⟩)
  let G₀ : SimpleGraph (Fin N) :=
    { Adj := fun u v => u ≠ v ∧ ∃ i, g (i, u) = v ∨ g (i, v) = u
      symm := ⟨fun u v h => ⟨h.1.symm, h.2.imp fun _ => Or.symm⟩⟩
      loopless := ⟨fun u h => h.1 rfl⟩ }
  let indeg : Fin N → ℕ := fun v => #(univ.filter fun a => g a = v)
  let heavy := univ.filter fun v => 8 * D < indeg v
  let onTri := (tri g).image Prod.fst
  let good := (heavy ∪ onTri)ᶜ
  have hheavy : #heavy * (8 * D) ≤ D * N := by
    have h1 : ∑ v, indeg v = D * N := by
      rw [← hcardI, ← card_univ]
      exact (card_eq_sum_card_fiberwise fun _ _ => mem_univ _).symm
    have h2 := card_nsmul_le_sum heavy indeg (8 * D) fun v hv => (mem_filter.1 hv).2.le
    rw [smul_eq_mul] at h2
    exact h2.trans (h1 ▸ sum_le_sum_of_subset (subset_univ _))
  have hheavy' : #heavy * 8 ≤ N := by
    refine Nat.le_of_mul_le_mul_right ?_ hD0
    calc #heavy * 8 * D = #heavy * (8 * D) := by ring
      _ ≤ D * N := hheavy
      _ = N * D := mul_comm _ _
  have honTri : #onTri * 8 ≤ N := by
    have h1 : #onTri ≤ #(tri g) := card_image_le
    have h2 : (#(tri g) : ℝ) * 8 ≤ N := by linarith
    have h3 : #(tri g) * 8 ≤ N := by exact_mod_cast h2
    omega
  have hgood : N ≤ 2 * #good := by
    have h1 := card_union_le heavy onTri
    have h2 : #good = N - #(heavy ∪ onTri) := by
      simp only [good, card_compl, Fintype.card_fin]
    omega
  set n := #good with hn
  let e : Fin n ↪ Fin N := (good.equivFin.symm.toEmbedding).trans (Function.Embedding.subtype _)
  have he : ∀ i, e i ∈ good := fun i => (good.equivFin.symm i).2
  have heimg : (univ : Finset (Fin n)).map e = good := by
    refine eq_of_subset_of_card_le (fun v hv => ?_) (by simp [hn])
    obtain ⟨i, -, rfl⟩ := mem_map.1 hv
    exact he i
  refine ⟨n, by omega, G₀.comap e, ?_, ?_, ?_⟩
  · intro T hT
    rw [is3Clique_iff] at hT
    obtain ⟨a, b, c, hab, hac, hbc, -⟩ := hT
    have h1 : (e a, e b, e c) ∈ tri g :=
      mem_filter.2 ⟨mem_univ _, hab, hbc, hac.symm⟩
    have h2 : e a ∈ onTri := mem_image_of_mem Prod.fst h1
    exact mem_compl.1 (he a) (mem_union_right _ h2)
  · intro v T hT
    have h1 : T.map e ⊆ (univ.image fun i => g (i, e v)) ∪
        (univ.filter fun a => g a = e v).image Prod.snd := by
      intro w hw
      obtain ⟨u, hu, rfl⟩ := mem_map.1 hw
      obtain ⟨-, i, h | h⟩ := hT u hu
      · exact mem_union_left _ (mem_image.2 ⟨i, mem_univ _, h⟩)
      · exact mem_union_right _ (mem_image.2 ⟨(i, e u), mem_filter.2 ⟨mem_univ _, h⟩, rfl⟩)
    have h2 := (card_le_card h1).trans (card_union_le _ _)
    rw [card_map] at h2
    have h3 : #(univ.image fun i => g (i, e v)) ≤ D := card_image_le.trans (by simp)
    have h4 : indeg (e v) ≤ 8 * D := by
      by_contra h
      exact mem_compl.1 (he v)
        (mem_union_left _ (mem_filter.2 ⟨mem_univ _, not_le.1 h⟩))
    have h5 : #((univ.filter fun a => g a = e v).image Prod.snd) ≤ 8 * D :=
      card_image_le.trans h4
    omega
  · intro U U' hUU hU hU'
    by_contra h
    push Not at h
    refine hg1 (mem_biUnion.2 ⟨(U.map e, U'.map e), ?_, ?_⟩)
    · have h1 : β * N / 2 ≤ β * n := by
        have : (N : ℝ) ≤ 2 * n := by exact_mod_cast hgood
        have := mul_le_mul_of_nonneg_left this hβ.le
        linarith
      refine mem_filter.2 ⟨mem_univ _, ?_, ?_⟩ <;> rw [card_map] <;> linarith
    · rw [Fintype.mem_piFinset]
      intro a
      split_ifs with ha
      swap
      · exact mem_univ _
      rw [mem_compl]
      intro hb
      obtain ⟨u, hu, hua⟩ := mem_map.1 ha
      obtain ⟨v, hv, hvb⟩ := mem_map.1 hb
      have hne : e u ≠ e v := fun h' =>
        Finset.disjoint_left.1 hUU hu (e.injective h' ▸ hv)
      refine h u hu v hv ⟨hne, a.1, Or.inl ?_⟩
      rw [hua, hvb]

end Random

/-! ## Theorem 1: the obstruction -/

section Obstruction

variable {n : ℕ}

/-- Join two vertices of the same child at level `j` that have a common neighbour in the other
child. The nodes of level `j` are the residue classes modulo `2 ^ j`. -/
def closeStep (j : ℕ) (G : SimpleGraph (Fin n)) : SimpleGraph (Fin n) :=
  G ⊔ SimpleGraph.fromRel fun u v => u.val % 2 ^ (j + 1) = v.val % 2 ^ (j + 1) ∧
    ∃ w : Fin n, w.val % 2 ^ j = u.val % 2 ^ j ∧ w.val % 2 ^ (j + 1) ≠ u.val % 2 ^ (j + 1) ∧
      G.Adj u w ∧ G.Adj v w

/-- The graph after the closure steps at levels `0, ..., j - 1`. -/
def closure (G : SimpleGraph (Fin n)) : ℕ → SimpleGraph (Fin n)
  | 0 => G
  | j + 1 => closeStep j (closure G j)

/-- The bound on degrees after the closure steps. -/
def degBound (Δ : ℕ) : ℕ → ℕ
  | 0 => Δ
  | j + 1 => degBound Δ j + degBound Δ j * degBound Δ j

lemma mod_eq_of_le {u v : ℕ} {i j : ℕ} (hij : i ≤ j) (h : u % 2 ^ j = v % 2 ^ j) :
    u % 2 ^ i = v % 2 ^ i := by
  have hd : 2 ^ i ∣ 2 ^ j := pow_dvd_pow 2 hij
  rw [← Nat.mod_mod_of_dvd u hd, ← Nat.mod_mod_of_dvd v hd, h]

lemma sibling {u v w j : ℕ} (h1 : v % 2 ^ j = u % 2 ^ j) (h2 : w % 2 ^ j = u % 2 ^ j)
    (h3 : v % 2 ^ (j + 1) ≠ u % 2 ^ (j + 1)) (h4 : w % 2 ^ (j + 1) ≠ u % 2 ^ (j + 1)) :
    v % 2 ^ (j + 1) = w % 2 ^ (j + 1) := by
  rw [Nat.mod_pow_succ (x := v), Nat.mod_pow_succ (x := u), h1] at h3
  rw [Nat.mod_pow_succ (x := w), Nat.mod_pow_succ (x := u), h2] at h4
  rw [Nat.mod_pow_succ (x := v), Nat.mod_pow_succ (x := w), h1, h2]
  have : v / 2 ^ j % 2 ≠ u / 2 ^ j % 2 := fun h => h3 (by rw [h])
  have : w / 2 ^ j % 2 ≠ u / 2 ^ j % 2 := fun h => h4 (by rw [h])
  have h5 : v / 2 ^ j % 2 = w / 2 ^ j % 2 := by omega
  rw [h5]

/-- Closure steps at levels `≥ j` do not change adjacency across the children of level `j`. -/
lemma closure_cross (G : SimpleGraph (Fin n)) (j m : ℕ) (hjm : j ≤ m) (u w : Fin n)
    (h : u.val % 2 ^ (j + 1) ≠ w.val % 2 ^ (j + 1)) :
    (closure G m).Adj u w ↔ (closure G j).Adj u w := by
  induction m, hjm using Nat.le_induction with
  | base => rfl
  | succ m hjm ih =>
    rw [← ih]
    refine ⟨fun h' => ?_, fun h' => Or.inl h'⟩
    rcases h' with h' | ⟨_, h' | h'⟩
    · exact h'
    · exact absurd (mod_eq_of_le (by omega) h'.1) h
    · exact absurd (mod_eq_of_le (by omega) h'.1).symm h

lemma closure_le (G : SimpleGraph (Fin n)) (i j : ℕ) (hij : i ≤ j) :
    closure G i ≤ closure G j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ m _ ih => exact ih.trans le_sup_left

open Classical in
lemma degree_closure (G : SimpleGraph (Fin n)) (Δ : ℕ)
    (hΔ : ∀ v, ∀ T : Finset (Fin n), (∀ u ∈ T, G.Adj v u) → #T ≤ Δ) (j : ℕ) (v : Fin n) :
    #(univ.filter fun u => (closure G j).Adj v u) ≤ degBound Δ j := by
  induction j generalizing v with
  | zero => exact hΔ v _ fun u hu => (mem_filter.1 hu).2
  | succ j ih =>
    set N := fun v => univ.filter fun u => (closure G j).Adj v u with hN
    have h1 : (univ.filter fun u => (closure G (j + 1)).Adj v u) ⊆ N v ∪ (N v).biUnion N := by
      intro u hu
      have h := (mem_filter.1 hu).2
      have key : ∀ a b : Fin n, (∃ w : Fin n, w.val % 2 ^ j = a.val % 2 ^ j ∧
          w.val % 2 ^ (j + 1) ≠ a.val % 2 ^ (j + 1) ∧ (closure G j).Adj a w ∧
          (closure G j).Adj b w) → ∃ w, (closure G j).Adj a w ∧ (closure G j).Adj b w :=
        fun a b ⟨w, _, _, h1, h2⟩ => ⟨w, h1, h2⟩
      have : (closure G j).Adj v u ∨ ∃ w, (closure G j).Adj v w ∧ (closure G j).Adj u w := by
        rcases h with h | ⟨_, h | h⟩
        · exact Or.inl h
        · exact Or.inr (key v u h.2)
        · obtain ⟨w, h1, h2⟩ := key u v h.2
          exact Or.inr ⟨w, h2, h1⟩
      rcases this with h | ⟨w, h1, h2⟩
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
      · exact mem_union_right _ (mem_biUnion.2 ⟨w, mem_filter.2 ⟨mem_univ _, h1⟩,
          mem_filter.2 ⟨mem_univ _, h2.symm⟩⟩)
    refine (card_le_card h1).trans ((card_union_le _ _).trans ?_)
    have h2 : #((N v).biUnion N) ≤ degBound Δ j * degBound Δ j :=
      (card_biUnion_le_card_mul _ _ _ fun w _ => ih w).trans (Nat.mul_le_mul_right _ (ih v))
    exact Nat.add_le_add (ih v) h2

lemma card_residue (n m c : ℕ) :
    #(univ.filter fun u : Fin n => u.val % m = c) ≤ n / m + 1 := by
  have h : #(univ.filter fun u : Fin n => u.val % m = c) ≤ #(range (n / m + 1)) := by
    refine card_le_card_of_injOn (fun u => u.val / m) (fun u _ => ?_) ?_
    · rw [mem_coe, mem_range]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right u.2.le)
    · intro u hu w hw h
      rw [mem_coe, mem_filter] at hu hw
      refine Fin.ext ?_
      change u.val / m = w.val / m at h
      rw [← Nat.div_add_mod u.val m, ← Nat.div_add_mod w.val m, h, hu.2, hw.2]
  simpa using h

/-- `obstruction` with the additional fact that the residue classes are cliques. -/
theorem obstruction_parts (α : ℝ) (hα : 0 < α) :
    ∃ m C : ℕ, 0 < m ∧ ∀ M : ℕ, ∃ n, M ≤ n ∧ ∃ G : SimpleGraph (Fin n),
      (∀ v : Fin n, ∀ T : Finset (Fin n), (∀ u ∈ T, u.val % m ≠ v.val % m ∧ G.Adj v u) →
        #T ≤ C) ∧
      (∀ u v : Fin n, u ≠ v → u.val % m = v.val % m → G.Adj u v) ∧
      (∀ A B : Finset (Fin n), Disjoint A B → α * n ≤ #A → α * n ≤ #B → ¬ PureBetween G A B) ∧
      ∀ S : Finset (Fin n), 2 ≤ #S → ∃ X Y : Finset (Fin n), X ∪ Y = S ∧ Disjoint X Y ∧
        #S ≤ 2 * #X ∧ Y.Nonempty ∧ ∀ v ∈ Y, ∀ a ∈ X, ∀ b ∈ X, a ≠ b → G.Adj v a → G.Adj v b →
          G.Adj a b := by
  classical
  obtain ⟨t, ht⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < α / 2 by positivity)
    (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨Δ, hΔ⟩ := sparse_graph α hα
  set d := degBound Δ t with hd
  refine ⟨2 ^ t, d, pow_pos two_pos t, fun M => ?_⟩
  obtain ⟨n, hn, G₀, _, hdeg, hanti⟩ := hΔ (M + ⌈2 * ((d : ℝ) + 1) / α⌉₊ + 1)
  have hn0 : 0 < n := by omega
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  have hbig : 2 * ((d : ℝ) + 1) < α * n := by
    have h1 := Nat.le_ceil (2 * ((d : ℝ) + 1) / α)
    have h2 : (⌈2 * ((d : ℝ) + 1) / α⌉₊ : ℝ) < n :=
      Nat.cast_lt.2 (show ⌈2 * ((d : ℝ) + 1) / α⌉₊ < n by omega)
    have h3 := h1.trans_lt h2
    rw [div_lt_iff₀ hα] at h3
    linarith
  set leaf : SimpleGraph (Fin n) :=
    SimpleGraph.fromRel fun u v => u.val % 2 ^ t = v.val % 2 ^ t with hleaf
  set G := closure G₀ t ⊔ leaf with hG
  have hcross : ∀ j < t, ∀ u w : Fin n, u.val % 2 ^ (j + 1) ≠ w.val % 2 ^ (j + 1) →
      (G.Adj u w ↔ (closure G₀ j).Adj u w) := by
    intro j hj u w h
    rw [← closure_cross G₀ j t hj.le u w h]
    refine ⟨fun h' => ?_, fun h' => Or.inl h'⟩
    rcases h' with h' | ⟨_, h' | h'⟩
    · exact h'
    · exact absurd (mod_eq_of_le (by omega) h') h
    · exact absurd (mod_eq_of_le (by omega) h').symm h
  have hdegG : ∀ v : Fin n, (#(univ.filter fun u => G.Adj v u) : ℝ) < α * n := by
    intro v
    have h1 : (univ.filter fun u => G.Adj v u) ⊆
        (univ.filter fun u => (closure G₀ t).Adj v u) ∪
          univ.filter fun u : Fin n => u.val % 2 ^ t = v.val % 2 ^ t := by
      intro u hu
      rcases (mem_filter.1 hu).2 with h | ⟨_, h | h⟩
      · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h.symm⟩)
      · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩)
    have h2 := (card_le_card h1).trans ((card_union_le _ _).trans
      (Nat.add_le_add (degree_closure G₀ Δ hdeg t v)
        (card_residue n (2 ^ t) _)))
    have h3 : (#(univ.filter fun u => G.Adj v u) : ℝ) ≤ d + (((n / 2 ^ t : ℕ) : ℝ) + 1) := by
      exact_mod_cast h2
    have h4 : ((n / 2 ^ t : ℕ) : ℝ) ≤ n * (α / 2) := by
      refine Nat.cast_div_le.trans ?_
      rw [Nat.cast_pow, Nat.cast_ofNat, div_eq_mul_one_div, ← one_div_pow]
      exact mul_le_mul_of_nonneg_left ht.le hnr.le
    linarith
  have houter : ∀ v : Fin n, ∀ T : Finset (Fin n),
      (∀ u ∈ T, u.val % 2 ^ t ≠ v.val % 2 ^ t ∧ G.Adj v u) → #T ≤ d := by
    intro v T hT
    refine (card_le_card fun u hu => ?_).trans (degree_closure G₀ Δ hdeg t v)
    refine mem_filter.2 ⟨mem_univ _, (hT u hu).2.resolve_right ?_⟩
    rintro ⟨_, h | h⟩
    · exact (hT u hu).1 h.symm
    · exact (hT u hu).1 h
  refine ⟨n, by omega, G, houter, fun u v huv h => Or.inr ⟨huv, Or.inl h⟩,
    fun A B hAB hA hB hpure => ?_, fun S hS => ?_⟩
  · have hαn : 0 < α * n := mul_pos hα hnr
    rcases hpure with h | h
    · have hA0 : A.Nonempty := by
        rw [← card_pos]; exact_mod_cast hαn.trans_le hA
      obtain ⟨a, ha⟩ := hA0
      have h1 : #B ≤ #(univ.filter fun u => G.Adj a u) :=
        card_le_card fun b hb => mem_filter.2 ⟨mem_univ _, h a ha b hb⟩
      have h2 : (#B : ℝ) ≤ #(univ.filter fun u => G.Adj a u) := by exact_mod_cast h1
      have := hdegG a
      linarith
    · obtain ⟨u, hu, v, hv, huv⟩ := hanti A B hAB hA hB
      exact h u hu v hv (Or.inl (closure_le G₀ 0 t (Nat.zero_le _) huv))
  obtain ⟨s₀, hs₀⟩ := card_pos.1 (show 0 < #S by omega)
  by_cases hsame : ∀ u ∈ S, u.val % 2 ^ t = s₀.val % 2 ^ t
  · refine ⟨S.erase s₀, {s₀}, ?_, ?_, ?_, singleton_nonempty _, ?_⟩
    · rw [union_comm, ← insert_eq, insert_erase hs₀]
    · exact disjoint_singleton_right.2 (notMem_erase _ _)
    · rw [card_erase_of_mem hs₀]; omega
    · intro v _ a ha b hb hab _ _
      refine Or.inr ⟨hab, Or.inl ?_⟩
      exact (hsame a (mem_of_mem_erase ha)).trans (hsame b (mem_of_mem_erase hb)).symm
  have hex : ∃ j, ¬ ∀ u ∈ S, u.val % 2 ^ j = s₀.val % 2 ^ j := ⟨t, hsame⟩
  obtain ⟨j, hj1, hj2⟩ : ∃ j, (∀ u ∈ S, u.val % 2 ^ j = s₀.val % 2 ^ j) ∧
      ¬ ∀ u ∈ S, u.val % 2 ^ (j + 1) = s₀.val % 2 ^ (j + 1) := by
    have h0 : Nat.find hex ≠ 0 := by
      intro h
      have := Nat.find_spec hex
      rw [h] at this
      exact this fun u _ => by simp [Nat.mod_one]
    obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero h0
    refine ⟨j, not_not.1 (Nat.find_min hex (by omega)), ?_⟩
    have := Nat.find_spec hex
    rwa [hj] at this
  have hjt : j < t := by
    by_contra h
    exact hsame fun u hu => mod_eq_of_le (by omega) (hj1 u hu)
  set P := S.filter fun u => u.val % 2 ^ (j + 1) = s₀.val % 2 ^ (j + 1) with hP
  set Q := S.filter fun u => ¬ u.val % 2 ^ (j + 1) = s₀.val % 2 ^ (j + 1) with hQ
  have hPQ : P ∪ Q = S := filter_union_filter_not_eq _ _
  have hdPQ : Disjoint P Q := disjoint_filter_filter_not _ _ _
  have hcard : #P + #Q = #S := card_filter_add_card_filter_not _
  have hP0 : P.Nonempty := ⟨s₀, mem_filter.2 ⟨hs₀, rfl⟩⟩
  have hQ0 : Q.Nonempty := by
    push Not at hj2
    obtain ⟨u, hu, h⟩ := hj2
    exact ⟨u, mem_filter.2 ⟨hu, h⟩⟩
  have hsep : ∀ u ∈ P, ∀ v ∈ Q, u.val % 2 ^ (j + 1) ≠ v.val % 2 ^ (j + 1) := by
    intro u hu v hv h
    exact (mem_filter.1 hv).2 (h.symm.trans (mem_filter.1 hu).2)
  have hsameP : ∀ a ∈ P, ∀ b ∈ P, a.val % 2 ^ (j + 1) = b.val % 2 ^ (j + 1) :=
    fun a ha b hb => (mem_filter.1 ha).2.trans (mem_filter.1 hb).2.symm
  have hsameQ : ∀ a ∈ Q, ∀ b ∈ Q, a.val % 2 ^ (j + 1) = b.val % 2 ^ (j + 1) := by
    intro a ha b hb
    rw [mem_filter] at ha hb
    exact sibling (hj1 a ha.1) (hj1 b hb.1) ha.2 hb.2
  have clique : ∀ X Y : Finset (Fin n), X ⊆ S → Y ⊆ S →
      (∀ v ∈ Y, ∀ a ∈ X, v.val % 2 ^ (j + 1) ≠ a.val % 2 ^ (j + 1)) →
      (∀ a ∈ X, ∀ b ∈ X, a.val % 2 ^ (j + 1) = b.val % 2 ^ (j + 1)) →
      ∀ v ∈ Y, ∀ a ∈ X, ∀ b ∈ X, a ≠ b → G.Adj v a → G.Adj v b → G.Adj a b := by
    intro X Y hX hY hcr hsm v hv a ha b hb hab hva hvb
    refine Or.inl (closure_le G₀ (j + 1) t hjt (Or.inr ⟨hab, Or.inl ⟨hsm a ha b hb, v, ?_, ?_,
      ?_, ?_⟩⟩))
    · exact (hj1 v (hY hv)).trans (hj1 a (hX ha)).symm
    · exact hcr v hv a ha
    · exact ((hcross j hjt v a (hcr v hv a ha)).1 hva).symm
    · exact ((hcross j hjt v b (hcr v hv b hb)).1 hvb).symm
  rcases le_total #Q #P with h | h
  · exact ⟨P, Q, hPQ, hdPQ, by omega, hQ0, clique P Q (filter_subset _ _) (filter_subset _ _)
      (fun v hv a ha => (hsep a ha v hv).symm) hsameP⟩
  · exact ⟨Q, P, by rw [union_comm, hPQ], hdPQ.symm, by omega, hP0,
      clique Q P (filter_subset _ _) (filter_subset _ _) hsep hsameQ⟩

/-- **Theorem 1**, in the complement: arbitrarily large graphs with no pure pair of width `α n`
in which every vertex set `S` of size at least two has a cut with `#X ≥ #S / 2` where each vertex
of `Y` has a clique of neighbours in `X`. The terminal parts are the residue classes modulo `m`,
and each vertex has at most `C` neighbours outside its own part; `m` and `C` depend only on `α`. -/
theorem obstruction (α : ℝ) (hα : 0 < α) :
    ∃ m C : ℕ, 0 < m ∧ ∀ M : ℕ, ∃ n, M ≤ n ∧ ∃ G : SimpleGraph (Fin n),
      (∀ v : Fin n, ∀ T : Finset (Fin n), (∀ u ∈ T, u.val % m ≠ v.val % m ∧ G.Adj v u) →
        #T ≤ C) ∧
      (∀ A B : Finset (Fin n), Disjoint A B → α * n ≤ #A → α * n ≤ #B → ¬ PureBetween G A B) ∧
      ∀ S : Finset (Fin n), 2 ≤ #S → ∃ X Y : Finset (Fin n), X ∪ Y = S ∧ Disjoint X Y ∧
        #S ≤ 2 * #X ∧ Y.Nonempty ∧ ∀ v ∈ Y, ∀ a ∈ X, ∀ b ∈ X, a ≠ b → G.Adj v a → G.Adj v b →
          G.Adj a b := by
  obtain ⟨m, C, hm, h⟩ := obstruction_parts α hα
  refine ⟨m, C, hm, fun M => ?_⟩
  obtain ⟨n, hn, G, h0, _, h1, h2⟩ := h M
  exact ⟨n, hn, G, h0, h1, h2⟩

end Obstruction

/-! ## Corollary 2 and Theorem 1 -/

section Consequences

variable {n : ℕ}

/-- **Theorem 1**: arbitrarily large graphs with no pure pair of width `α n` in which every induced
subgraph `S` of order at least two has a cut with `#X ≥ #S / 2` such that the nonneighbours in `X`
of each vertex of `Y` are stable; so no such `S` is `(r, x)`-splittable for `r ≥ 4`, `x ≤ 1/2`.
Outside its residue class modulo `m` each vertex misses at most `C` vertices, where `m` and `C`
depend only on `α`. -/
theorem theorem_one (α : ℝ) (hα : 0 < α) :
    ∃ m C : ℕ, 0 < m ∧ ∀ M : ℕ, ∃ n, M ≤ n ∧ ∃ K : SimpleGraph (Fin n),
      (∀ v : Fin n, ∀ T : Finset (Fin n), (∀ u ∈ T, u.val % m ≠ v.val % m ∧ ¬ K.Adj v u) →
        #T ≤ C) ∧
      (∀ A B : Finset (Fin n), Disjoint A B → α * n ≤ #A → α * n ≤ #B → ¬ PureBetween K A B) ∧
      (∀ S : Finset (Fin n), 2 ≤ #S → ∃ X Y : Finset (Fin n), X ∪ Y = S ∧ Disjoint X Y ∧
        #S ≤ 2 * #X ∧ Y.Nonempty ∧
          ∀ v ∈ Y, ∀ a ∈ X, ∀ b ∈ X, ¬ K.Adj v a → ¬ K.Adj v b → ¬ K.Adj a b) ∧
      ∀ S : Finset (Fin n), 2 ≤ #S → ∀ r, 4 ≤ r → ∀ x : ℝ, x ≤ 1 / 2 →
        ¬ PathSplittable K S r x := by
  obtain ⟨m, C, hm, h⟩ := obstruction α hα
  refine ⟨m, C, hm, fun M => ?_⟩
  obtain ⟨n, hn, G, h0, h1, h2⟩ := h M
  have cut : ∀ S : Finset (Fin n), 2 ≤ #S → ∃ X Y : Finset (Fin n), X ∪ Y = S ∧ Disjoint X Y ∧
      #S ≤ 2 * #X ∧ Y.Nonempty ∧
        ∀ v ∈ Y, ∀ a ∈ X, ∀ b ∈ X, ¬ Gᶜ.Adj v a → ¬ Gᶜ.Adj v b → ¬ Gᶜ.Adj a b := by
    intro S hS
    obtain ⟨X, Y, hXY, hd, hX, hY, hc⟩ := h2 S hS
    refine ⟨X, Y, hXY, hd, hX, hY, fun v hv a ha b hb hva hvb hab => ?_⟩
    have adj : ∀ c ∈ X, ¬ Gᶜ.Adj v c → G.Adj v c := by
      intro c hc' h
      rw [compl_adj, not_and_not_right] at h
      exact h fun e => Finset.disjoint_left.1 hd hc' (e ▸ hv)
    exact hab.2 (hc v hv a ha b hb hab.1 (adj a ha hva) (adj b hb hvb))
  have outer : ∀ v : Fin n, ∀ T : Finset (Fin n),
      (∀ u ∈ T, u.val % m ≠ v.val % m ∧ ¬ Gᶜ.Adj v u) → #T ≤ C := by
    intro v T hT
    refine h0 v T fun u hu => ⟨(hT u hu).1, ?_⟩
    have h := (hT u hu).2
    rw [compl_adj, not_and_not_right] at h
    exact h fun e => (hT u hu).1 (by rw [e])
  refine ⟨n, hn, Gᶜ, outer, fun A B hAB hA hB h => h1 A B hAB hA hB ((pure_compl hAB).1 h), cut,
    ?_⟩
  intro S hS r hr x hx hsplit
  obtain ⟨X, Y, hXY, hd, hX, hY, hc⟩ := cut S hS
  have hxX : x * #S ≤ #X := by
    have h3 : (#S : ℝ) ≤ 2 * #X := by exact_mod_cast hX
    have := mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α := ℝ) #S)
    linarith
  obtain ⟨f, hf0, hf1⟩ := hsplit X Y hXY hd hxX hY
  have adj : ∀ i j : Fin r, Gᶜ.Adj (f i) (f j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val :=
    fun i j => f.map_adj_iff.trans pathGraph_adj
  refine hc (f ⟨0, by omega⟩) (hf0 _ rfl) (f ⟨2, by omega⟩) (hf1 _ (by simp))
    (f ⟨3, by omega⟩) (hf1 _ (by simp)) ?_ ?_ ((adj _ _).2 (Or.inl rfl))
  · rw [adj]; simp
  · rw [adj]; simp

/-- A graph with no pure pair of width `x^8 n` has no pure blockade of the kind allowed in
Nguyen's lemma. -/
lemma no_blockade {G : SimpleGraph (Fin n)} {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (hy : y ≤ 1 / 256)
    (h : ∀ A B : Finset (Fin n), Disjoint A B → x ^ 8 * n ≤ #A → x ^ 8 * n ≤ #B →
      ¬ PureBetween G A B) :
    ¬ ∃ k : ℕ, 1 / Real.sqrt y ≤ (k : ℝ) ∧ (k : ℝ) ≤ 1 / x ∧
      ∃ k', k ≤ k' ∧ HasPureBlockade G univ k' ((n : ℝ) / (k : ℝ) ^ 8) := by
  rintro ⟨k, hk1, hk2, k', hk', B, hB, hBp⟩
  obtain ⟨t, a, q, _, _, _, hat, ha16, _, _, _, _, _, ha, _⟩ := cutoffs x y hx hxy hy
  have hk16 : 16 ≤ k := ha16.trans (ha k (hat ▸ hk1))
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hw : x ^ 8 * n ≤ (n : ℝ) / (k : ℝ) ^ 8 := by
    rw [le_div_iff₀ (by positivity)]
    have h1 : x * k ≤ 1 := by
      rw [le_div_iff₀ hx] at hk2
      linarith
    have h2 : (x * k) ^ 8 ≤ 1 := pow_le_one₀ (by positivity) h1
    have := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) n)
    rw [mul_pow] at this
    linear_combination this
  have hij : (⟨0, by omega⟩ : Fin k') ≠ ⟨1, by omega⟩ := by simp
  exact h _ _ (hBp _ _ hij).1 (hw.trans (hB _).2.2) (hw.trans (hB _).2.2) (hBp _ _ hij).2

/-- Orders large enough for the two uses of `theorem_one`. -/
lemma large_order (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) (N : ℕ) :
    ∃ M : ℕ, ∀ n, M ≤ n → N ≤ n ∧ 1 / x ^ 4 < (n : ℝ) ∧ 2 ≤ y ^ 2 * n := by
  have hy : 0 < y := hx.trans_le hxy
  refine ⟨N + ⌈1 / x ^ 4⌉₊ + ⌈2 / y ^ 2⌉₊ + 1, fun n hn => ⟨by omega, ?_, ?_⟩⟩
  · exact (Nat.le_ceil _).trans_lt (Nat.cast_lt.2 (by omega))
  · have h1 : 2 / y ^ 2 ≤ (n : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.2 (by omega))
    rw [div_le_iff₀ (by positivity)] at h1
    linarith

/-- **Corollary 2**: the four-vertex extension of Nguyen's lemma fails for arbitrarily large
graphs, for every admissible `x, y`. A blockade of any length `k' ≥ k` is excluded. -/
theorem four_vertex_counterexamples (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1 / 256)
    (N : ℕ) :
    ∃ n, N ≤ n ∧ 1 / x ^ 4 < (n : ℝ) ∧ ∃ G : SimpleGraph (Fin n),
      (¬ ∃ k : ℕ, 1 / Real.sqrt y ≤ (k : ℝ) ∧ (k : ℝ) ≤ 1 / x ∧
        ∃ k', k ≤ k' ∧ HasPureBlockade G univ k' ((n : ℝ) / (k : ℝ) ^ 8)) ∧
      ¬ ∃ S : Finset (Fin n), y ^ 2 * (n : ℝ) ≤ #S ∧ PathSplittable G S 4 x := by
  obtain ⟨M, hM⟩ := large_order x y hx hxy N
  obtain ⟨_, _, _, h⟩ := theorem_one (x ^ 8) (by positivity)
  obtain ⟨n, hn, K, _, h1, _, h3⟩ := h M
  obtain ⟨hN, hx4, hy2⟩ := hM n hn
  refine ⟨n, hN, hx4, K, no_blockade hx hxy hy h1, fun ⟨S, hS, hsplit⟩ => ?_⟩
  exact h3 S (by exact_mod_cast hy2.trans hS) 4 le_rfl x (by linarith) hsplit

end Consequences

/-! ## Theorem 3: the rooted classification -/

section Classification

/-- The root has at most one neighbour and at most one nonneighbour among the other vertices. -/
def ThinRoot (H : SimpleGraph W) (z : W) : Prop :=
  (∀ a b, H.Adj z a → H.Adj z b → a = b) ∧
    ∀ a b, a ≠ z → b ≠ z → ¬ H.Adj z a → ¬ H.Adj z b → a = b

def complEmbedding {V' : Type*} {H : SimpleGraph W} {G : SimpleGraph V'} (f : H ↪g G) :
    Hᶜ ↪g Gᶜ :=
  ⟨f.toEmbedding, fun {a b} => by simp⟩

/-- A thinly rooted pattern sits, rooted, in the three-vertex path or in its complement. -/
lemma thin_embeds (H : SimpleGraph W) (z : W) (h : ThinRoot H z) :
    (∃ e : H ↪g pathGraph 3, e z = 0) ∨ ∃ e : H ↪g (pathGraph 3)ᶜ, e z = 0 := by
  classical
  obtain ⟨h1, h2⟩ := h
  have mk : ∀ (P : SimpleGraph (Fin 3)) (i j : Fin 3), i ≠ 0 → j ≠ 0 → i ≠ j →
      P.Adj 0 i → ¬ P.Adj 0 j →
      (∀ a b, H.Adj z a → b ≠ z → ¬ H.Adj z b → (H.Adj a b ↔ P.Adj i j)) →
      ∃ e : H ↪g P, e z = 0 := by
    intro P i j hi hj hij hPi hPj hab
    let f : W → Fin 3 := fun w => if w = z then 0 else if H.Adj z w then i else j
    have hf : ∀ w, (w = z ∧ f w = 0) ∨ (H.Adj z w ∧ f w = i) ∨
        (w ≠ z ∧ ¬ H.Adj z w ∧ f w = j) := by
      intro w
      by_cases hw : w = z
      · exact Or.inl ⟨hw, ite_eq_left hw⟩
      by_cases ha : H.Adj z w
      · exact Or.inr (Or.inl ⟨ha, (ite_eq_right hw).trans (ite_eq_left ha)⟩)
      · exact Or.inr (Or.inr ⟨hw, ha, (ite_eq_right hw).trans (ite_eq_right ha)⟩)
    have hinj : Function.Injective f := by
      intro a b hfab
      rcases hf a with ⟨ha, ea⟩ | ⟨ha, ea⟩ | ⟨ha, ha', ea⟩ <;>
        rcases hf b with ⟨hb, eb⟩ | ⟨hb, eb⟩ | ⟨hb, hb', eb⟩ <;> rw [ea, eb] at hfab
      · rw [ha, hb]
      · exact absurd hfab.symm hi
      · exact absurd hfab.symm hj
      · exact absurd hfab hi
      · exact h1 a b ha hb
      · exact absurd hfab hij
      · exact absurd hfab hj
      · exact absurd hfab.symm hij
      · exact h2 a b ha hb ha' hb'
    refine ⟨⟨⟨f, hinj⟩, fun {a b} => ?_⟩, ite_eq_left rfl⟩
    change P.Adj (f a) (f b) ↔ H.Adj a b
    rcases hf a with ⟨ha, ea⟩ | ⟨ha, ea⟩ | ⟨ha, ha', ea⟩ <;>
      rcases hf b with ⟨hb, eb⟩ | ⟨hb, eb⟩ | ⟨hb, hb', eb⟩ <;> rw [ea, eb]
    · rw [ha, hb]; exact iff_of_false (P.irrefl) (H.irrefl)
    · rw [ha]; exact iff_of_true hPi hb
    · rw [ha]; exact iff_of_false hPj hb'
    · rw [hb]; exact iff_of_true hPi.symm ha.symm
    · rw [h1 a b ha hb]; exact iff_of_false (P.irrefl) (H.irrefl)
    · exact (hab a b ha hb hb').symm
    · rw [hb]; exact iff_of_false (fun h => hPj h.symm) (fun h => ha' h.symm)
    · rw [P.adj_comm, H.adj_comm]; exact (hab b a hb ha ha').symm
    · rw [h2 a b ha hb ha' hb']; exact iff_of_false (P.irrefl) (H.irrefl)
  by_cases hc : ∀ a b, H.Adj z a → b ≠ z → ¬ H.Adj z b → H.Adj a b
  · refine Or.inl (mk (pathGraph 3) 1 2 (by decide) (by decide) (by decide)
      (by rw [pathGraph_adj]; decide) (by rw [pathGraph_adj]; decide) fun a b ha hb hb' => ?_)
    exact iff_of_true (hc a b ha hb hb') (by rw [pathGraph_adj]; decide)
  · push Not at hc
    obtain ⟨a₀, b₀, ha₀, hb₀, hb₀', hn⟩ := hc
    refine Or.inr (mk (pathGraph 3)ᶜ 2 1 (by decide) (by decide) (by decide)
      (by rw [compl_adj, pathGraph_adj]; decide) (by rw [compl_adj, pathGraph_adj]; decide)
      fun a b ha hb hb' => ?_)
    rw [h1 a a₀ ha ha₀, h2 b b₀ hb hb₀ hb' hb₀']
    exact iff_of_false hn (by rw [compl_adj, pathGraph_adj]; decide)

/-- Splittability for a rooted pattern passes to every rooted induced subpattern. -/
lemma RootedSplittable.of_embedding {V' W' : Type*} [DecidableEq V'] {G : SimpleGraph V'}
    {S : Finset V'} {x : ℝ} {H : SimpleGraph W} {H' : SimpleGraph W'} {z : W} {z' : W'}
    (e : H ↪g H') (he : e z = z') (h : RootedSplittable H' z' G S x) :
    RootedSplittable H z G S x := by
  intro X Y hXY hd hX hY
  obtain ⟨f, hf, hf'⟩ := h X Y hXY hd hX hY
  refine ⟨e.trans f, ?_, fun w hw => ?_⟩
  · change f (e z) ∈ Y
    rw [he]; exact hf
  · exact hf' (e w) fun h => hw (e.injective (h.trans he.symm))

lemma rootedSplittable_compl {V' : Type*} [DecidableEq V'] {G : SimpleGraph V'} {S : Finset V'}
    {x : ℝ} {H : SimpleGraph W} {z : W} (h : RootedSplittable H z G S x) :
    RootedSplittable Hᶜ z Gᶜ S x := by
  intro X Y hXY hd hX hY
  obtain ⟨f, hf, hf'⟩ := h X Y hXY hd hX hY
  exact ⟨complEmbedding f, hf, hf'⟩

lemma PathSplittable.rooted {V' : Type*} [DecidableEq V'] {G : SimpleGraph V'} {S : Finset V'}
    {x : ℝ} (h : PathSplittable G S 3 x) : RootedSplittable (pathGraph 3) 0 G S x := by
  intro X Y hXY hd hX hY
  obtain ⟨f, hf, hf'⟩ := h X Y hXY hd hX hY
  exact ⟨f, hf 0 rfl, fun w hw => hf' w fun h => hw (Fin.ext h)⟩

/-- **Theorem 3**, positive half: Nguyen's alternative for every thinly rooted pattern. -/
theorem rooted_alternative {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph W) (z : W)
    (hH : ThinRoot H z) (G : SimpleGraph V) (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y)
    (hy : y ≤ 1 / 256) (hn : 1 / x ^ 4 < (Fintype.card V : ℝ)) :
    (∃ k : ℕ, 1 / Real.sqrt y ≤ (k : ℝ) ∧ (k : ℝ) ≤ 1 / x ∧
        HasPureBlockade G univ k ((Fintype.card V : ℝ) / (k : ℝ) ^ 8)) ∨
      ∃ S : Finset V, y ^ 2 * (Fintype.card V : ℝ) ≤ #S ∧ RootedSplittable H z G S x := by
  rcases thin_embeds H z hH with ⟨e, he⟩ | ⟨e, he⟩
  · rcases nguyen_lemma (G := G) x y hx hxy hy hn with h | ⟨S, hS, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨S, hS, h.rooted.of_embedding e he⟩
  · rcases nguyen_lemma (G := Gᶜ) x y hx hxy hy hn with ⟨k, h1, h2, h3⟩ | ⟨S, hS, h⟩
    · exact Or.inl ⟨k, h1, h2, (hasPureBlockade_compl _ _ _).1 h3⟩
    · have := rootedSplittable_compl h.rooted
      rw [compl_compl] at this
      exact Or.inr ⟨S, hS, this.of_embedding e he⟩

/-- **Theorem 3**, stronger failure: for a root with two neighbours or two nonneighbours there are
arbitrarily large graphs with no pure pair of width `α n` and no splittable induced subgraph. -/
theorem rooted_counterexamples (H : SimpleGraph W) (z : W) (hH : ¬ ThinRoot H z) (α : ℝ)
    (hα : 0 < α) (M : ℕ) :
    ∃ n, M ≤ n ∧ ∃ G : SimpleGraph (Fin n),
      (∀ A B : Finset (Fin n), Disjoint A B → α * n ≤ #A → α * n ≤ #B → ¬ PureBetween G A B) ∧
      ∀ S : Finset (Fin n), 2 ≤ #S → ∀ x : ℝ, x ≤ 1 / 2 → ¬ RootedSplittable H z G S x := by
  classical
  -- it suffices to treat two neighbours of the root
  have main : ∀ (H : SimpleGraph W) (a b : W), H.Adj z a → H.Adj z b → a ≠ b →
      ∃ n, M ≤ n ∧ ∃ G : SimpleGraph (Fin n),
        (∀ A B : Finset (Fin n), Disjoint A B → α * n ≤ #A → α * n ≤ #B → ¬ PureBetween G A B) ∧
        ∀ S : Finset (Fin n), 2 ≤ #S → ∀ x : ℝ, x ≤ 1 / 2 → ¬ RootedSplittable H z G S x := by
    intro H a b ha hb hab
    have use : ∀ (n : ℕ) (S X Y : Finset (Fin n)) (x : ℝ), x ≤ 1 / 2 → #S ≤ 2 * #X →
        x * #S ≤ #X := by
      intro n S X _ x hx hX
      have h3 : (#S : ℝ) ≤ 2 * #X := by exact_mod_cast hX
      have := mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg (α := ℝ) #S)
      linarith
    by_cases hHab : H.Adj a b
    · obtain ⟨Δ, hΔ⟩ := sparse_graph α hα
      obtain ⟨n, hn, G, hfree, hdeg, hanti⟩ := hΔ (M + ⌈((Δ : ℝ) + 1) / α⌉₊ + 1)
      have hbig : (Δ : ℝ) + 1 ≤ α * n := by
        have h1 := (Nat.le_ceil (((Δ : ℝ) + 1) / α)).trans
          (Nat.cast_le.2 (show ⌈((Δ : ℝ) + 1) / α⌉₊ ≤ n by omega))
        rw [div_le_iff₀ hα] at h1
        linarith
      refine ⟨n, by omega, G, fun A B hAB hA hB hpure => ?_, fun S hS x hx hsplit => ?_⟩
      · rcases hpure with h | h
        · have hA0 : A.Nonempty := by
            rw [← card_pos]
            have : (0 : ℝ) < #A := by
              have := Nat.cast_nonneg (α := ℝ) Δ
              linarith
            exact_mod_cast this
          obtain ⟨v, hv⟩ := hA0
          have h1 : (#B : ℝ) ≤ Δ := by exact_mod_cast hdeg v B fun u hu => h v hv u hu
          linarith
        · obtain ⟨u, hu, v, hv, huv⟩ := hanti A B hAB hA hB
          exact h u hu v hv huv
      · obtain ⟨s, hs⟩ := card_pos.1 (show 0 < #S by omega)
        have hX : #S ≤ 2 * #(S.erase s) := by
          rw [card_erase_of_mem hs]; omega
        obtain ⟨f, -, -⟩ := hsplit (S.erase s) {s}
          (by rw [union_comm, ← insert_eq, insert_erase hs])
          (disjoint_singleton_right.2 (notMem_erase _ _)) (use n S _ {s} x hx hX)
          (singleton_nonempty _)
        exact hfree {f z, f a, f b} (is3Clique_triple_iff.2
          ⟨f.map_adj_iff.2 ha, f.map_adj_iff.2 hb, f.map_adj_iff.2 hHab⟩)
    · obtain ⟨_, _, _, h⟩ := obstruction α hα
      obtain ⟨n, hn, G, _, h1, h2⟩ := h M
      refine ⟨n, hn, G, h1, fun S hS x hx hsplit => ?_⟩
      obtain ⟨X, Y, hXY, hd, hX, hY, hc⟩ := h2 S hS
      obtain ⟨f, hfz, hf⟩ := hsplit X Y hXY hd (use n S X Y x hx hX) hY
      exact hHab (f.map_adj_iff.1 (hc _ hfz _ (hf a ha.ne') _ (hf b hb.ne')
        (fun h => hab (f.injective h)) (f.map_adj_iff.2 ha) (f.map_adj_iff.2 hb)))
  rw [ThinRoot, not_and_or] at hH
  rcases hH with hH | hH
  · push Not at hH
    obtain ⟨a, b, ha, hb, hab⟩ := hH
    exact main H a b ha hb hab
  · push Not at hH
    obtain ⟨a, b, haz, hbz, ha, hb, hab⟩ := hH
    obtain ⟨n, hn, G, h1, h2⟩ :=
      main Hᶜ a b ⟨haz.symm, ha⟩ ⟨hbz.symm, hb⟩ hab
    refine ⟨n, hn, Gᶜ, fun A B hAB hA hB h => h1 A B hAB hA hB ((pure_compl hAB).1 h),
      fun S hS x hx hsplit => h2 S hS x hx ?_⟩
    have := rootedSplittable_compl hsplit
    rwa [compl_compl] at this

/-- **Theorem 3**: for fixed admissible `x, y`, Nguyen's alternative holds for `(H, z)`, with its
numerical bounds, exactly when the root is thin. -/
theorem rooted_classification (H : SimpleGraph W) (z : W) (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y)
    (hy : y ≤ 1 / 256) :
    (∀ n : ℕ, 1 / x ^ 4 < (n : ℝ) → ∀ G : SimpleGraph (Fin n),
      (∃ k : ℕ, 1 / Real.sqrt y ≤ (k : ℝ) ∧ (k : ℝ) ≤ 1 / x ∧
          HasPureBlockade G univ k ((n : ℝ) / (k : ℝ) ^ 8)) ∨
        ∃ S : Finset (Fin n), y ^ 2 * (n : ℝ) ≤ #S ∧ RootedSplittable H z G S x) ↔
      ThinRoot H z := by
  constructor
  · intro h
    by_contra hH
    obtain ⟨M, hM⟩ := large_order x y hx hxy 0
    obtain ⟨n, hn, G, h1, h2⟩ := rooted_counterexamples H z hH (x ^ 8) (by positivity) M
    obtain ⟨-, hx4, hy2⟩ := hM n hn
    rcases h n hx4 G with ⟨k, hk1, hk2, hb⟩ | ⟨S, hS, hsplit⟩
    · exact no_blockade hx hxy hy h1 ⟨k, hk1, hk2, k, le_rfl, hb⟩
    · exact h2 S (by exact_mod_cast hy2.trans hS) x (by linarith) hsplit
  · intro hH n hn G
    have := rooted_alternative H z hH G x y hx hxy hy (by simpa using hn)
    simpa using this

end Classification

/-! ## Theorem 4: the semidense alternative for all paths -/

section Semidense

/-- The exponents `d_2 = 8`, `d_r = 20 (d_(r-1) + 3)`. -/
def blockExp : ℕ → ℕ
  | 0 => 8
  | 1 => 8
  | 2 => 8
  | r + 3 => 20 * (blockExp (r + 2) + 3)

lemma blockExp_step (r : ℕ) (hr : 2 ≤ r) : blockExp (r + 1) = 20 * (blockExp r + 3) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  rfl

lemma eight_le_blockExp : ∀ r, 8 ≤ blockExp r
  | 0 => le_rfl
  | 1 => le_rfl
  | 2 => le_rfl
  | r + 3 => by
    have := eight_le_blockExp (r + 2)
    change 8 ≤ 20 * (blockExp (r + 2) + 3)
    omega

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

omit [DecidableEq V] in
/-- Put a vertex in front of an induced path, adjacent to its first vertex only. -/
lemma cons_path {r : ℕ} (hr : 0 < r) (f : pathGraph r ↪g G) (v : V) (h0 : G.Adj v (f ⟨0, hr⟩))
    (h1 : ∀ i : Fin r, i.val ≠ 0 → ¬ G.Adj v (f i)) (hv : ∀ i, f i ≠ v) :
    ∃ g : pathGraph (r + 1) ↪g G, g 0 = v ∧ ∀ i, g (Fin.succ i) = f i := by
  have hinj : Function.Injective (Fin.cons v f : Fin (r + 1) → V) :=
    Fin.cons_injective_iff.2 ⟨fun ⟨i, hi⟩ => hv i hi, f.injective⟩
  have hfirst : ∀ i : Fin r, G.Adj v (f i) ↔ i.val = 0 := by
    intro i
    refine ⟨fun h => by_contra fun h' => h1 i h' h, fun h => ?_⟩
    rwa [show i = ⟨0, hr⟩ from Fin.ext h]
  refine ⟨⟨⟨_, hinj⟩, fun {a b} => ?_⟩, rfl, fun i => rfl⟩
  change G.Adj ((Fin.cons v f : Fin (r + 1) → V) a) ((Fin.cons v f : Fin (r + 1) → V) b) ↔ _
  rw [pathGraph_adj]
  induction a using Fin.cases with
  | zero =>
    induction b using Fin.cases with
    | zero => exact iff_of_false (G.irrefl) (by simp)
    | succ b =>
      rw [Fin.cons_zero, Fin.cons_succ, hfirst, Fin.val_succ, Fin.val_zero]
      omega
  | succ a =>
    induction b using Fin.cases with
    | zero =>
      rw [Fin.cons_zero, Fin.cons_succ, G.adj_comm, hfirst, Fin.val_succ, Fin.val_zero]
      omega
    | succ b =>
      rw [Fin.cons_succ, Fin.cons_succ, f.map_adj_iff, pathGraph_adj, Fin.val_succ, Fin.val_succ]
      omega

/-- `X` is closed in `T`: no induced `r`-vertex path starts in `T \ X` and continues in `X`. -/
def Closed (G : SimpleGraph V) (r : ℕ) (X T : Finset V) : Prop :=
  ∀ f : pathGraph r ↪g G, (∀ i : Fin r, i.val = 0 → f i ∈ T ∧ f i ∉ X) →
    ¬ ∀ i : Fin r, i.val ≠ 0 → f i ∈ X

omit [DecidableEq V] in
lemma Closed.trans {r : ℕ} {U X T : Finset V} (hUX : U ⊆ X) (h1 : Closed G r U X)
    (h2 : Closed G r X T) : Closed G r U T := by
  intro f h0 h
  refine h2 f (fun i hi => ⟨(h0 i hi).1, fun hX => ?_⟩) fun i hi => hUX (h i hi)
  refine h1 f (fun j hj => ?_) h
  have : j = i := Fin.ext (hj.trans hi.symm)
  subst this
  exact ⟨hX, (h0 j hi).2⟩

omit [DecidableEq V] in
/-- Descending through closed subsets until the size first drops below `s`. -/
lemma exists_closed_small (r : ℕ) (x s : ℝ) (hx : 0 < x)
    (T : Finset V) (hT : s ≤ #T)
    (step : ∀ T' ⊆ T, s ≤ #T' → ∃ X ⊂ T', x * #T' ≤ #X ∧ Closed G r X T') :
    ∃ X ⊆ T, Closed G r X T ∧ x * s ≤ #X ∧ (#X : ℝ) < s := by
  induction T using Finset.strongInduction with
  | H T ih =>
    obtain ⟨X, hXT, hX, hc⟩ := step T subset_rfl hT
    by_cases h : (#X : ℝ) < s
    · exact ⟨X, hXT.1, hc, (mul_le_mul_of_nonneg_left hT hx.le).trans hX, h⟩
    · obtain ⟨Y, hYX, hcY, h1, h2⟩ := ih X hXT (not_lt.1 h)
        fun T' hT' => step T' (hT'.trans hXT.1)
      exact ⟨Y, hYX.trans hXT.1, hcY.trans hYX hc, h1, h2⟩

open Classical in
/-- Deleting the exceptional vertices of each dense pair gives a semidense blockade. -/
lemma trim (Z : Finset V) (k : ℕ) (x θ : ℝ) (B : Fin k → Finset V) (hx : 0 < x)
    (hθ : θ < x / 2) (hθk : 4 * k * θ ≤ x) (hθ0 : 0 ≤ θ) (w : ℝ) (hw : 0 < w)
    (hB : ∀ i, B i ⊆ Z ∧ 2 * w ≤ #(B i))
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hpair : ∀ i j, i < j → (∀ u ∈ B i, ∀ v ∈ B j, ¬ G.Adj u v) ∨
      ∀ v ∈ B j, (#{u ∈ B i | ¬ G.Adj v u} : ℝ) ≤ θ * #(B i)) :
    HasSemidenseBlockade G Z k x w := by
  classical
  let miss : Fin k → V → ℝ := fun j u => (#{v ∈ B j | ¬ G.Adj u v} : ℝ)
  let dense : Fin k → Fin k → Prop := fun i j => ∀ v ∈ B (max i j),
    (#{u ∈ B (min i j) | ¬ G.Adj v u} : ℝ) ≤ θ * #(B (min i j))
  let bad : Fin k → Fin k → Finset V := fun i j =>
    (B i).filter fun u => i ≠ j ∧ dense i j ∧ x / 2 * #(B j) ≤ miss j u
  have hbad : ∀ i j, (#(bad i j) : ℝ) * (x / 2) ≤ θ * #(B i) := by
    intro i j
    have hθB : 0 ≤ θ * #(B i) := mul_nonneg hθ0 (Nat.cast_nonneg _)
    rcases (bad i j).eq_empty_or_nonempty with h | ⟨u₀, hu₀⟩
    · rw [h]; simpa using hθB
    obtain ⟨hu₀B, hij, hd, hu₀m⟩ := mem_filter.1 hu₀
    have hBj : (0 : ℝ) < #(B j) := by linarith [(hB j).2]
    rcases lt_or_gt_of_ne hij with h | h
    · -- count the non-edges from the side of the later block
      have hmax : max i j = j := max_eq_right h.le
      have hmin : min i j = i := min_eq_left h.le
      have hd' : ∀ v ∈ B j, (#{u ∈ B i | ¬ G.Adj v u} : ℝ) ≤ θ * #(B i) := by
        intro v hv
        have := hd v (hmax.symm ▸ hv)
        rwa [hmin] at this
      have h1 : (∑ u ∈ B i, miss j u) = ∑ v ∈ B j, (#{u ∈ B i | ¬ G.Adj v u} : ℝ) := by
        simp only [miss, natCast_card_filter]
        rw [sum_comm]
        refine sum_congr rfl fun v _ => sum_congr rfl fun u _ => ?_
        simp only [G.adj_comm u v]
      have h2 : (#(bad i j) : ℝ) * (x / 2 * #(B j)) ≤ ∑ u ∈ B i, miss j u := by
        have h3 := card_nsmul_le_sum (bad i j) (miss j) (x / 2 * #(B j))
          fun u hu => (mem_filter.1 hu).2.2.2
        rw [nsmul_eq_mul] at h3
        exact h3.trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun _ _ _ => Nat.cast_nonneg _)
      have h4 := sum_le_card_nsmul _ _ _ hd'
      rw [nsmul_eq_mul] at h4
      refine le_of_mul_le_mul_right ?_ hBj
      linear_combination h2 + h4 + h1
    · have hmax : max i j = i := max_eq_left h.le
      have hmin : min i j = j := min_eq_right h.le
      have := hd u₀ (hmax.symm ▸ hu₀B)
      rw [hmin] at this
      have h1 := mul_lt_mul_of_pos_right hθ hBj
      exact absurd (hu₀m.trans this) (not_le.2 h1)
  set B' := fun i => B i \ univ.biUnion (bad i) with hB'
  have hsub : ∀ i, B' i ⊆ B i := fun i => sdiff_subset
  have hsize : ∀ i, (#(B i) : ℝ) ≤ 2 * #(B' i) := by
    intro i
    have h1 : (#(univ.biUnion (bad i)) : ℝ) ≤ ∑ j, (#(bad i j) : ℝ) := by
      exact_mod_cast card_biUnion_le
    have h2 := sum_le_sum fun j (_ : j ∈ univ) => hbad i j
    rw [← sum_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
    have h3 := mul_le_mul_of_nonneg_right hθk (Nat.cast_nonneg (α := ℝ) #(B i))
    have h4 : (#(univ.biUnion (bad i)) : ℝ) * 2 ≤ #(B i) := by
      refine le_of_mul_le_mul_right ?_ hx
      have := mul_le_mul_of_nonneg_right h1 hx.le
      linear_combination 4 * h2 + h3 + 2 * this
    have h5 : (#(B i) : ℝ) ≤ #(B' i) + #(univ.biUnion (bad i)) := by
      exact_mod_cast card_le_card_sdiff_add_card
    linarith
  have hw' : ∀ i, w ≤ #(B' i) := fun i => by
    have := (hB i).2
    have := hsize i
    linarith
  refine ⟨B', fun i => ⟨(hsub i).trans (hB i).1, ?_, hw' i⟩, fun i j hij => ⟨?_, ?_⟩⟩
  · rw [← card_pos]; exact_mod_cast hw.trans_le (hw' i)
  · exact (hdisj i j hij).mono (hsub i) (hsub j)
  -- the degree bound survives for every vertex that was kept
  have good : ∀ i j, i ≠ j → dense i j → ∀ u ∈ B' i,
      (#{v ∈ B' j | ¬ G.Adj u v} : ℝ) < x * #(B' j) := by
    intro i j hij hd u hu
    obtain ⟨huB, hu'⟩ := mem_sdiff.1 hu
    have h1 : miss j u < x / 2 * #(B j) := by
      by_contra h
      exact hu' (mem_biUnion.2 ⟨j, mem_univ _, mem_filter.2 ⟨huB, hij, hd, not_lt.1 h⟩⟩)
    have h2 : (#{v ∈ B' j | ¬ G.Adj u v} : ℝ) ≤ miss j u := by
      simp only [miss, Nat.cast_le]
      exact card_le_card (filter_subset_filter _ (hsub j))
    have h3 := mul_le_mul_of_nonneg_left (hsize j) (show 0 ≤ x / 2 by linarith)
    linarith
  have sym : ∀ i j, dense i j → dense j i := by
    intro i j h
    simp only [dense, max_comm j i, min_comm j i]
    exact h
  have key : ∀ i j, i < j → (∀ u ∈ B' i, ∀ v ∈ B' j, ¬ G.Adj u v) ∨ dense i j := by
    intro i j h
    rcases hpair i j h with h' | h'
    · exact Or.inl fun u hu v hv => h' u (hsub i hu) v (hsub j hv)
    · refine Or.inr ?_
      simp only [dense, max_eq_right h.le, min_eq_left h.le]
      exact h'
  rcases lt_or_gt_of_ne hij with h | h
  · rcases key i j h with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨good i j hij h', good j i hij.symm (sym i j h')⟩
  · rcases key j i h with h' | h'
    · exact Or.inl fun u hu v hv h => h' v hv u hu h.symm
    · exact Or.inr ⟨good i j hij (sym j i h'), good j i hij.symm h'⟩

/-- `m` indices with no arrows among them, when every out-degree is below `k` and there are at least
`m k` indices. -/
lemma exists_independent (arrow : ℕ → ℕ → Prop) [DecidableRel arrow] (k : ℕ) (hk : 0 < k)
    (m : ℕ) : ∀ T : Finset ℕ, (∀ i ∈ T, #{j ∈ T | i < j ∧ arrow i j} < k) → m * k ≤ #T →
      ∃ K ⊆ T, #K = m ∧ ∀ i ∈ K, ∀ j ∈ K, i < j → ¬ arrow i j := by
  induction m with
  | zero => intro T _ _; exact ⟨∅, empty_subset _, card_empty, by simp⟩
  | succ m ih =>
    intro T hout hT
    have hT0 : T.Nonempty := card_pos.1 (lt_of_lt_of_le (Nat.mul_pos m.succ_pos hk) hT)
    set i := T.min' hT0 with hi
    set R := insert i (T.filter fun j => i < j ∧ arrow i j) with hR
    have hiT : i ∈ T := T.min'_mem hT0
    have hRk : #R ≤ k := (card_insert_le _ _).trans (hout i hiT)
    obtain ⟨K, hK, hKc, hKi⟩ := ih (T \ R)
      (fun j hj => lt_of_le_of_lt (card_le_card (filter_subset_filter _ sdiff_subset))
        (hout j (mem_sdiff.1 hj).1))
      (by
        have h1 := le_card_sdiff R T
        rw [Nat.succ_mul] at hT
        omega)
    have hiK : i ∉ K := fun h => (mem_sdiff.1 (hK h)).2 (mem_insert_self _ _)
    refine ⟨insert i K, insert_subset hiT (hK.trans sdiff_subset),
      by rw [card_insert_of_notMem hiK, hKc], fun a ha b hb hab h => ?_⟩
    rcases mem_insert.1 ha with rfl | ha' <;> rcases mem_insert.1 hb with rfl | hb'
    · exact lt_irrefl _ hab
    · have := mem_sdiff.1 (hK hb')
      exact this.2 (mem_insert_of_mem (mem_filter.2 ⟨this.1, hab, h⟩))
    · exact absurd hab (not_lt.2 (T.min'_le _ (mem_sdiff.1 (hK ha')).1))
    · exact hKi a ha' b hb' hab h

omit [DecidableEq V] in
/-- A semidense blockade can be shortened, narrowed and seen inside a larger set and with a
weaker density. -/
lemma HasSemidenseBlockade.mono {Z Z' : Finset V} {k k' : ℕ} {x x' w w' : ℝ}
    (h : HasSemidenseBlockade G Z k x w) (hZ : Z ⊆ Z') (hk : k' ≤ k) (hx : x ≤ x')
    (hw : w' ≤ w) : HasSemidenseBlockade G Z' k' x' w' := by
  obtain ⟨B, hB, hp⟩ := h
  refine ⟨fun i => B (Fin.castLE hk i), fun i => ⟨(hB _).1.trans hZ, (hB _).2.1,
    hw.trans (hB _).2.2⟩, fun i j hij => ?_⟩
  obtain ⟨h1, h2 | h2⟩ := hp (Fin.castLE hk i) (Fin.castLE hk j)
    fun h => hij (Fin.castLE_injective hk h)
  · exact ⟨h1, Or.inl h2⟩
  have le : ∀ m : Fin k, x * #(B m) ≤ x' * #(B m) := fun m =>
    mul_le_mul_of_nonneg_right hx (Nat.cast_nonneg _)
  exact ⟨h1, Or.inr ⟨fun u hu => (h2.1 u hu).trans_le (le _),
    fun v hv => (h2.2 v hv).trans_le (le _)⟩⟩

/-- The two outcomes of Theorem 4 inside the vertex set `Z`. -/
def Alternative (G : SimpleGraph V) (Z : Finset V) (r : ℕ) (x y : ℝ) : Prop :=
  (∃ k : ℕ, 1 / Real.sqrt y ≤ (k : ℝ) ∧ (k : ℝ) ≤ 1 / x ∧
      HasSemidenseBlockade G Z k x ((#Z : ℝ) / (k : ℝ) ^ blockExp r)) ∨
    ∃ S ⊆ Z, y ^ 2 * (#Z : ℝ) ≤ #S ∧ PathSplittable G S r x

lemma pathSplittable_two {S : Finset V} {x : ℝ} (hx : 0 < x) (hS : S.Nonempty)
    (hc : Conn G S) : PathSplittable G S 2 x := by
  intro X Y hXY hd hX hY
  have hX0 : X.Nonempty := by
    rw [← card_pos]
    have : (0 : ℝ) < x * #S := mul_pos hx (by exact_mod_cast hS.card_pos)
    exact_mod_cast this.trans_le hX
  have hYS : Y ⊆ S := hXY ▸ subset_union_right
  have hSY : S \ Y = X := by rw [← hXY, union_sdiff_right]; exact sdiff_eq_self_of_disjoint hd
  obtain ⟨u, hu, v, hv, huv⟩ := hc Y hYS hY (hSY ▸ hX0)
  rw [hSY] at hv
  let f : pathGraph 1 ↪g G :=
    ⟨⟨fun _ => v, fun a b _ => Subsingleton.elim a b⟩, fun {a b} => by
      change G.Adj v v ↔ _
      rw [Subsingleton.elim a b]
      exact iff_of_false (G.irrefl) ((pathGraph 1).irrefl)⟩
  obtain ⟨g, hg0, hg⟩ := cons_path one_pos f u huv
    (fun i hi => absurd (show i.val = 0 by omega) hi) (fun _ => huv.ne')
  refine ⟨g, fun i hi => ?_, fun i hi => ?_⟩
  · rw [show i = 0 from Fin.ext hi, hg0]; exact hu
  · rw [show i = Fin.succ 0 from Fin.ext (show i.val = 1 by omega), hg]; exact hv

lemma alternative_two (Z : Finset V) (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1 / 256)
    (hZ : 1 < x ^ 8 * (#Z : ℝ)) : Alternative G Z 2 x y := by
  set N : ℝ := (#Z : ℝ) with hN
  have hN0 : 0 < N := (Nat.cast_nonneg _).lt_of_ne fun h => by
    rw [← hN] at h; rw [← h] at hZ; simp at hZ; linarith
  by_cases hs : ∃ S ⊆ Z, y ^ 2 * N ≤ #S ∧ PathSplittable G S 2 x
  · exact Or.inr hs
  refine Or.inl ?_
  obtain ⟨t, a, q, ht0, ht16, rfl, hsq, ha16, hat, hat', haq, hqx, _, _⟩ :=
    cutoffs x y hx hxy hy
  have ha16' : (16 : ℝ) ≤ a := by exact_mod_cast ha16
  have hsmall : Small G ((t ^ 2) ^ 2 * N) Z := by
    intro A hA hc
    by_contra h
    push Not at h
    have hA0 : A.Nonempty := by
      rw [← card_pos]
      have : (0 : ℝ) < #A := lt_trans (by positivity) h
      exact_mod_cast this
    exact hs ⟨A, hA, h.le, pathSplittable_two hx hA0 hc⟩
  have hsum : (a : ℝ) * (N / (2 * a) + (t ^ 2) ^ 2 * N) ≤ #Z := by
    have e : (a : ℝ) * (N / (2 * a) + (t ^ 2) ^ 2 * N) = N / 2 + (a * t) * t ^ 3 * N := by
      field_simp
    have h1 : (a : ℝ) * t * t ^ 3 ≤ 17 / 16 * (1 / 16) ^ 3 :=
      mul_le_mul (by linarith) (pow_le_pow_left₀ ht0.le ht16 3) (by positivity) (by norm_num)
    have := mul_le_mul_of_nonneg_right h1 hN0.le
    rw [e, ← hN]; linarith
  obtain ⟨B, hB, hp⟩ := anti_blockade G Z a (N / (2 * a)) ((t ^ 2) ^ 2 * N) (by positivity)
    (by positivity) hsmall hsum
  refine ⟨a, ?_, (show (a : ℝ) ≤ q by exact_mod_cast haq).trans hqx, B,
    fun i => ⟨(hB i).1, (hB i).2.1, le_trans ?_ (hB i).2.2⟩,
    fun i j hij => ⟨(hp i j hij).1, Or.inl (hp i j hij).2⟩⟩
  · rw [hsq, div_le_iff₀ ht0]; exact hat
  · refine div_le_div_of_nonneg_left hN0.le (by positivity) ?_
    have h1 : (a : ℝ) ^ 2 ≤ (a : ℝ) ^ blockExp 2 :=
      pow_le_pow_right₀ (by linarith) (by decide)
    have h2 := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ a by linarith) (Nat.cast_nonneg
      (α := ℝ) a)
    rw [← sq] at h2
    exact h2.trans h1

set_option maxHeartbeats 1600000 in
-- the whole induction step of Theorem 4
lemma alternative_step (n : ℕ) (hn : 2 ≤ n)
    (ih : ∀ (Z : Finset V) (x y : ℝ), 0 < x → x ≤ y → y ≤ 1 / 256 →
      1 < x ^ blockExp n * (#Z : ℝ) → Alternative G Z n x y)
    (Z : Finset V) (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1 / 256)
    (hZ : 1 < x ^ blockExp (n + 1) * (#Z : ℝ)) : Alternative G Z (n + 1) x y := by
  classical
  set N : ℝ := (#Z : ℝ) with hN
  have hN0 : 0 < N := (Nat.cast_nonneg _).lt_of_ne fun h => by
    rw [← hN] at h; rw [← h] at hZ; simp at hZ; linarith
  by_contra hcon
  unfold Alternative at hcon
  rw [not_or] at hcon
  obtain ⟨hnoB, hnoS⟩ := hcon
  rw [← hN] at hnoB hnoS
  set b := blockExp n with hb
  set d := blockExp (n + 1) with hd
  have hdb : d = 20 * (b + 3) := blockExp_step n hn
  have hb8 : 8 ≤ b := eight_le_blockExp n
  obtain ⟨t, a, q, ht0, ht16, rfl, hsq, ha16, hat, hat', haq, hqx, hqx', _, hqfloor⟩ :=
    cutoffs x y hx hxy hy
  rw [hsq] at hnoB
  have hx256 : x ≤ 1 / 256 := hxy.trans hy
  have hx1 : x ≤ 1 := by linarith
  have ha16' : (16 : ℝ) ≤ a := by exact_mod_cast ha16
  have haq' : (a : ℝ) ≤ q := by exact_mod_cast haq
  have ha0 : (0 : ℝ) < a := by linarith
  have hinv : 256 ≤ 1 / x := by rw [le_div_iff₀ hx]; linarith
  have hxy3 : x ^ 3 ≤ x * (t ^ 2) ^ 2 := by
    have := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hxy 2) hx.le
    linear_combination this
  have hx10 : 1 ≤ x ^ 10 * N := by
    refine hZ.le.trans (mul_le_mul_of_nonneg_right ?_ hN0.le)
    exact pow_le_pow_of_le_one hx.le hx1 (by omega)
  -- no semidense blockade of an admissible length
  have noB : ∀ k : ℕ, a ≤ k → k ≤ q → HasSemidenseBlockade G Z k x (N / (k : ℝ) ^ d) → False := by
    intro k h1 h2 h
    refine hnoB ⟨k, ?_, (show (k : ℝ) ≤ q by exact_mod_cast h2).trans hqx, h⟩
    rw [div_le_iff₀ ht0]
    exact hat.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h1) ht0.le)
  set η : ℝ := x ^ 10 with hη
  have hη0 : 0 < η := by positivity
  have h3η : 3 * η ≤ 1 := by
    have : η ≤ x := pow_le_of_le_one hx.le hx1 (by norm_num)
    linarith
  -- every large subset of `Z` has a large proper closed subset
  have step : ∀ T ⊆ Z, (t ^ 2) ^ 2 * N ≤ #T →
      ∃ X ⊂ T, x * #T ≤ #X ∧ Closed G (n + 1) X T := by
    intro T hTZ hT
    have h : ¬ PathSplittable G T (n + 1) x := fun h => hnoS ⟨T, hTZ, hT, h⟩
    unfold PathSplittable at h
    push Not at h
    obtain ⟨X, Y, hXY, hdis, hX, hY, hpath⟩ := h
    refine ⟨X, ⟨hXY ▸ subset_union_left, fun h => ?_⟩, hX, fun f h0 h1 => ?_⟩
    · obtain ⟨v, hv⟩ := hY
      exact Finset.disjoint_left.1 hdis (h (hXY ▸ mem_union_right _ hv)) hv
    obtain ⟨i, hi, hiX⟩ := hpath f fun i hi =>
      (mem_union.1 (hXY.symm ▸ (h0 i hi).1)).resolve_left (h0 i hi).2
    exact hiX (h1 i hi)
  -- one step of the selection
  let Good : Finset V → Finset V → Finset V × Finset V × Finset V → Prop := fun W U c =>
    c.1 ⊆ W ∧ Closed G (n + 1) c.1 W ∧ x * ((t ^ 2) ^ 2 * N) ≤ #c.1 ∧
      (#c.1 : ℝ) < (t ^ 2) ^ 2 * N ∧ c.2.1 ⊆ c.1 \ U ∧ PathSplittable G c.2.1 n η ∧
      ((#c.1 : ℝ) / N) ^ 3 * N / 2 ≤ #c.2.1 ∧ c.2.2 ⊆ c.2.1 ∧ 3 * η * #c.2.1 ≤ #c.2.2 ∧
      (#c.2.2 : ℝ) ≤ 3 * η * N + 1
  have choose_step : ∀ W U : Finset V, W ⊆ Z → N / 2 < #W → (#U : ℝ) < x ^ 3 * N / 2 →
      ∃ c, Good W U c := by
    intro W U hWZ hW hU
    have hW' : (t ^ 2) ^ 2 * N ≤ #W := by
      have h1 : (t ^ 2) ^ 2 ≤ 1 / 2 := by
        rw [← pow_mul]
        exact (pow_le_pow_left₀ ht0.le ht16 _).trans (by norm_num)
      have := mul_le_mul_of_nonneg_right h1 hN0.le
      linarith
    obtain ⟨X, hXW, hXc, hX1, hX2⟩ := exists_closed_small (G := G) (n + 1) x ((t ^ 2) ^ 2 * N)
      hx W hW' fun T hT => step T (hT.trans hWZ)
    set s : ℝ := (#X : ℝ) / N with hs
    have hXs : (#X : ℝ) = s * N := by rw [hs, div_mul_cancel₀ _ hN0.ne']
    have hs3 : x ^ 3 ≤ s := by
      rw [hs, le_div_iff₀ hN0]
      have := mul_le_mul_of_nonneg_right hxy3 hN0.le
      linarith
    have hs0 : 0 < s := lt_of_lt_of_le (pow_pos hx 3) hs3
    have hsy : s < (t ^ 2) ^ 2 := by rwa [hs, div_lt_iff₀ hN0]
    have hZ' : s * N / 2 ≤ #(X \ U) := by
      have h1 : (#X : ℝ) ≤ #(X \ U) + #U := by exact_mod_cast card_le_card_sdiff_add_card
      have h2 := mul_le_mul_of_nonneg_right hs3 hN0.le
      linarith
    have hηs : η ≤ s := le_trans (pow_le_pow_of_le_one hx.le hx1 (by norm_num)) hs3
    have hs256 : s ≤ 1 / 256 := by
      refine hsy.le.trans ?_
      rw [← pow_mul]
      exact (pow_le_pow_left₀ ht0.le ht16 _).trans (by norm_num)
    have hbig : 1 < η ^ b * (#(X \ U) : ℝ) := by
      have h1 : x ^ 3 * N / 2 ≤ #(X \ U) := by
        have := mul_le_mul_of_nonneg_right hs3 hN0.le
        linarith
      have h2 : x ^ d ≤ x ^ (10 * b + 3) * (1 / 2) := by
        have h3 : x ^ d ≤ x ^ (10 * b + 3 + 1) := pow_le_pow_of_le_one hx.le hx1 (by omega)
        rw [pow_succ] at h3
        exact h3.trans (mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hx.le _))
      have h4 := mul_le_mul_of_nonneg_right h2 hN0.le
      have h5 := mul_le_mul_of_nonneg_left h1 (pow_nonneg hη0.le b)
      have e : η ^ b * (x ^ 3 * N / 2) = x ^ (10 * b + 3) * (1 / 2) * N := by
        rw [hη, ← pow_mul, pow_add]; ring
      linarith
    rcases ih (X \ U) η s hη0 hηs hs256 hbig with ⟨l, hl1, hl2, hl⟩ | ⟨S, hS, hSc, hSs⟩
    · exfalso
      have hsqrt : 0 < Real.sqrt s := Real.sqrt_pos.2 hs0
      have hlt : Real.sqrt s < t ^ 2 := by
        rwa [Real.sqrt_lt' (by positivity)]
      have h1 : 1 ≤ (l : ℝ) * Real.sqrt s := by rwa [div_le_iff₀ hsqrt] at hl1
      have h2 : 1 ≤ (l : ℝ) * t ^ 2 :=
        h1.trans (mul_le_mul_of_nonneg_left hlt.le (Nat.cast_nonneg _))
      have h3 : 1 ≤ (l : ℝ) ^ 2 * s := by
        have := one_le_pow₀ (n := 2) h1
        rwa [mul_pow, Real.sq_sqrt hs0.le] at this
      have h4 : 1 ≤ (l : ℝ) * t :=
        h2.trans (mul_le_mul_of_nonneg_left (by nlinarith) (Nat.cast_nonneg _))
      have hl256 : (256 : ℝ) ≤ l := by
        have : (l : ℝ) * t ^ 2 ≤ l * (1 / 256) :=
          mul_le_mul_of_nonneg_left hy (Nat.cast_nonneg _)
        linarith
      have hl0 : (0 : ℝ) < l := by linarith
      have hwidth : N / (l : ℝ) ^ (b + 3) ≤ (#(X \ U) : ℝ) / (l : ℝ) ^ b := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have h5 : N ≤ #(X \ U) * (l : ℝ) ^ 3 := by
          have h6 : N ≤ (l : ℝ) ^ 2 * s * N := by
            have := mul_le_mul_of_nonneg_right h3 hN0.le
            rwa [one_mul] at this
          have h7 : (l : ℝ) ^ 2 * s * N * 1 ≤ (l : ℝ) ^ 2 * s * N * (l / 2) :=
            mul_le_mul_of_nonneg_left (by linarith)
              (mul_nonneg (mul_nonneg (sq_nonneg _) hs0.le) hN0.le)
          have h8 := mul_le_mul_of_nonneg_right hZ' (pow_nonneg hl0.le 3)
          have e : (l : ℝ) ^ 2 * s * N * (l / 2) = s * N / 2 * (l : ℝ) ^ 3 := by ring
          rw [mul_one, e] at h7
          exact h6.trans (h7.trans h8)
        have := mul_le_mul_of_nonneg_right h5 (pow_nonneg hl0.le b)
        rw [pow_add]
        linear_combination this
      have hηx : η ≤ x := pow_le_of_le_one hx.le hx1 (by norm_num)
      have hsub : X \ U ⊆ Z := sdiff_subset.trans (hXW.trans hWZ)
      have hal : a ≤ l := by
        have : (a : ℝ) - 1 < l := by
          have h9 : ((a : ℝ) - 1) * t ≤ l * t := hat'.trans h4
          have h10 := le_of_mul_le_mul_right h9 ht0
          have : ((a : ℝ) - 1) * t ^ 2 < 1 := by
            have := mul_le_mul_of_nonneg_right hat' ht0.le
            linarith
          have h11 : ((a : ℝ) - 1) * t ^ 2 < l * t ^ 2 := this.trans_le h2
          exact lt_of_mul_lt_mul_right h11 (sq_nonneg t)
        have : a < l + 1 := by exact_mod_cast (show (a : ℝ) < l + 1 by linarith)
        omega
      by_cases hlx : (l : ℝ) ≤ 1 / x
      · have hlq : l ≤ q := hqfloor l hlx
        refine noB l hal hlq (hl.mono hsub le_rfl hηx (le_trans ?_ hwidth))
        exact div_le_div_of_nonneg_left hN0.le (by positivity)
          (pow_le_pow_right₀ (by linarith) (by omega))
      · push Not at hlx
        have hql : q ≤ l := by exact_mod_cast (hqx.trans hlx.le)
        refine noB q haq le_rfl (hl.mono hsub hql hηx (le_trans ?_ hwidth))
        refine div_le_div_of_nonneg_left hN0.le (by positivity) ?_
        rw [hdb, pow_mul]
        refine pow_le_pow_left₀ hl0.le (hl2.trans ?_) _
        have h9 : 1 / x ≤ (q : ℝ) ^ 2 := by
          have h10 : 1 / x - 1 ≤ q := hqx'
          have h11 := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 / x - 1 by linarith) h10 2
          have h12 := mul_le_mul_of_nonneg_left hinv (show 0 ≤ 1 / x by positivity)
          nlinarith
        have h13 := pow_le_pow_left₀ (by positivity) h9 10
        rw [← pow_mul, one_div_pow] at h13
        exact h13
    · have hSsize : s ^ 3 * N / 2 ≤ #S := by
        have := mul_le_mul_of_nonneg_left hZ' (sq_nonneg s)
        linear_combination this + hSc
      have hceil : ⌈3 * η * (#S : ℝ)⌉₊ ≤ #S := by
        refine Nat.ceil_le.2 ?_
        exact mul_le_of_le_one_left (Nat.cast_nonneg _) h3η
      obtain ⟨P, hPS, hPc⟩ := exists_subset_card_eq hceil
      refine ⟨(X, S, P), hXW, hXc, hX1, hX2, hS, hSs, hSsize, hPS, ?_, ?_⟩
      · rw [hPc]; exact Nat.le_ceil _
      · rw [hPc]
        have h0 : (0 : ℝ) ≤ 3 * η := mul_nonneg (by norm_num) hη0.le
        refine (Nat.ceil_lt_add_one (mul_nonneg h0 (Nat.cast_nonneg _))).le.trans ?_
        have h1 : (#S : ℝ) ≤ N := by
          rw [hN]
          exact Nat.cast_le.2 (card_le_card (hS.trans (sdiff_subset.trans (hXW.trans hWZ))))
        have := mul_le_mul_of_nonneg_left h1 h0
        linarith
  -- the sequence of selections
  have choice : ∀ W U : Finset V, ∃ c : Finset V × Finset V × Finset V,
      W ⊆ Z → N / 2 < #W → (#U : ℝ) < x ^ 3 * N / 2 → Good W U c := by
    intro W U
    by_cases h : W ⊆ Z ∧ N / 2 < #W ∧ (#U : ℝ) < x ^ 3 * N / 2
    · obtain ⟨c, hc⟩ := choose_step W U h.1 h.2.1 h.2.2
      exact ⟨c, fun _ _ _ => hc⟩
    · exact ⟨(∅, ∅, ∅), fun h1 h2 h3 => absurd ⟨h1, h2, h3⟩ h⟩
  choose c hc using choice
  let state : ℕ → Finset V × Finset V := fun i => Nat.rec (Z, ∅)
    (fun _ p => (p.1 \ ((c p.1 p.2).1 \ (p.2 ∪ (c p.1 p.2).2.2)), p.2 ∪ (c p.1 p.2).2.2)) i
  set Wf := fun i => (state i).1 with hWf
  set U := fun i => (state i).2 with hUf
  set X := fun i => (c (Wf i) (U i)).1 with hXf
  set S := fun i => (c (Wf i) (U i)).2.1 with hSf
  set P := fun i => (c (Wf i) (U i)).2.2 with hPf
  have hW0 : Wf 0 = Z := rfl
  have hU0 : U 0 = ∅ := rfl
  have hWs : ∀ i, Wf (i + 1) = Wf i \ (X i \ U (i + 1)) := fun i => rfl
  have hUs : ∀ i, U (i + 1) = U i ∪ P i := fun i => rfl
  have hWanti : ∀ i j, i ≤ j → Wf j ⊆ Wf i := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact subset_rfl
    | succ j _ ih' => exact (hWs j ▸ sdiff_subset).trans ih'
  have hUmono : ∀ i j, i ≤ j → U i ⊆ U j := by
    intro i j hij
    induction j, hij using Nat.le_induction with
    | base => exact subset_rfl
    | succ j _ ih' => exact ih'.trans (hUs j ▸ subset_union_left)
  have hWZ : ∀ i, Wf i ⊆ Z := fun i => hW0 ▸ hWanti 0 i (Nat.zero_le _)
  set M := ⌈1 / x ^ 3⌉₊ with hM
  set μ : ℝ := 3 * η * N + 1 with hμ
  have hμ0 : 0 ≤ μ := by positivity
  have hMμ : (M : ℝ) * μ < x ^ 3 * N / 2 := by
    have h1 : (M : ℝ) ≤ 2 * (1 / x ^ 3) := by
      have h2 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 1 / x ^ 3 by positivity)
      have h3 : 1 ≤ 1 / x ^ 3 := by
        rw [le_div_iff₀ (by positivity), one_mul]
        exact pow_le_one₀ hx.le hx1
      rw [← hM] at h2
      linarith
    have h4 : μ ≤ 4 * (x ^ 10 * N) := by
      simp only [hμ, hη]; linarith
    have h5 := mul_le_mul h1 h4 hμ0 (by positivity)
    have e : 2 * (1 / x ^ 3) * (4 * (x ^ 10 * N)) = 8 * x ^ 4 * (x ^ 3 * N) := by
      field_simp
      ring
    have h6 : x ^ 4 ≤ (1 / 256) ^ 4 := pow_le_pow_left₀ hx.le hx256 4
    have h7 := mul_lt_mul_of_pos_right (show 8 * x ^ 4 < 1 / 2 by
      norm_num at h6; linarith) (show 0 < x ^ 3 * N by positivity)
    linarith
  let Inv : ℕ → Prop := fun m => (∀ i < m, Good (Wf i) (U i) (c (Wf i) (U i))) ∧
    (∀ i ≤ m, U i ⊆ Wf i) ∧ (#(U m) : ℝ) ≤ m * μ ∧ N - ∑ i ∈ range m, (#(X i) : ℝ) ≤ #(Wf m)
  have inv0 : Inv 0 := by
    refine ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun i hi => ?_, ?_, ?_⟩
    · rw [Nat.le_zero.1 hi, hU0]; exact empty_subset _
    · rw [hU0]; simp
    · rw [hW0, sum_range_zero, sub_zero]
  have hterm : ∃ m, Inv m ∧ (#(Wf m) : ℝ) ≤ N / 2 := by
    by_contra hne
    push Not at hne
    have run : ∀ m ≤ M, Inv m ∧ (#(Wf m) : ℝ) ≤ N - m * (x ^ 3 * N / 2) := by
      intro m
      induction m with
      | zero => exact fun _ => ⟨inv0, by rw [hW0, ← hN]; simp⟩
      | succ m ih' =>
        intro hm
        obtain ⟨⟨hg, hUW, hUc, hsum⟩, hWc⟩ := ih' (by omega)
        have hmM : ((m : ℝ) + 1) * μ ≤ M * μ :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hm) hμ0
        have hG : Good (Wf m) (U m) (c (Wf m) (U m)) := by
          refine hc (Wf m) (U m) (hWZ m) (hne m ⟨hg, hUW, hUc, hsum⟩) ?_
          linarith
        obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := hG
        have hP : P m ⊆ Wf m := g8.trans (g5.trans (sdiff_subset.trans g1))
        have hU' : U (m + 1) ⊆ Wf m := hUs m ▸ union_subset (hUW m le_rfl) hP
        have hU'c : (#(U (m + 1)) : ℝ) ≤ (m + 1) * μ := by
          rw [hUs m]
          have h1 : (#(U m ∪ P m) : ℝ) ≤ #(U m) + #(P m) := by exact_mod_cast card_union_le _ _
          have h2 : (#(P m) : ℝ) ≤ μ := g10
          linarith
        have hsub : X m \ U (m + 1) ⊆ Wf m := sdiff_subset.trans g1
        have hcard : (#(Wf (m + 1)) : ℝ) + #(X m \ U (m + 1)) = #(Wf m) := by
          rw [hWs m]; exact_mod_cast card_sdiff_add_card_eq_card hsub
        have hrem : x ^ 3 * N / 2 ≤ #(X m \ U (m + 1)) := by
          have h1 : (#(X m) : ℝ) ≤ #(X m \ U (m + 1)) + #(U (m + 1)) := by
            exact_mod_cast card_le_card_sdiff_add_card
          have h2 := mul_le_mul_of_nonneg_right hxy3 hN0.le
          have h3 : x * (t ^ 2) ^ 2 * N ≤ #(X m) := by rw [mul_assoc]; exact g3
          linarith
        refine ⟨⟨fun i hi => ?_, fun i hi => ?_, by push_cast; exact hU'c, ?_⟩, ?_⟩
        · rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
          · exact hg i h
          · exact ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩
        · rcases Nat.le_succ_iff.1 hi with h | rfl
          · exact hUW i h
          rw [hWs m]
          exact subset_sdiff.2 ⟨hU', disjoint_sdiff⟩
        · have h1 : (#(X m \ U (m + 1)) : ℝ) ≤ #(X m) := by
            exact_mod_cast card_le_card sdiff_subset
          rw [sum_range_succ]
          linarith
        · push_cast
          linarith
    obtain ⟨hI, hWM⟩ := run M le_rfl
    have h1 : 1 ≤ (M : ℝ) * x ^ 3 := by
      have := Nat.le_ceil (1 / x ^ 3)
      rwa [div_le_iff₀ (by positivity), ← hM] at this
    have h2 := mul_le_mul_of_nonneg_right h1 hN0.le
    have := hne M hI
    linarith
  obtain ⟨m, ⟨hg, hUW, _, hsum⟩, hWm⟩ := hterm
  -- the sizes of the selected sets
  set σ : ℕ → ℝ := fun i => (#(X i) : ℝ) / N with hσ
  have hσsum : 1 / 2 ≤ ∑ i ∈ range m, σ i := by
    rw [hσ, ← sum_div, le_div_iff₀ hN0]
    linarith
  have hσlo : ∀ i < m, x ^ 3 ≤ σ i := by
    intro i hi
    have h1 : x * ((t ^ 2) ^ 2 * N) ≤ #(X i) := (hg i hi).2.2.1
    have h2 := mul_le_mul_of_nonneg_right hxy3 hN0.le
    rw [hσ, le_div_iff₀ hN0]
    linarith
  have hσhi : ∀ i < m, σ i ≤ (t ^ 2) ^ 2 := by
    intro i hi
    have h1 : (#(X i) : ℝ) < (t ^ 2) ^ 2 * N := (hg i hi).2.2.2.1
    rw [hσ, div_le_iff₀ hN0]
    exact h1.le
  have hk : ∃ k : ℕ, a ≤ k ∧ k ≤ q ∧ k * k ≤ #{i ∈ range m | 1 / (k : ℝ) ^ 6 ≤ σ i} := by
    by_contra h
    push Not at h
    have hcount : ∀ k, a ≤ k → k ≤ q →
        (#{i ∈ range m | 1 / (k : ℝ) ^ 6 ≤ σ i} : ℝ) ≤ (k : ℝ) ^ 2 - 1 := by
      intro k h1 h2
      have : (#{i ∈ range m | 1 / (k : ℝ) ^ 6 ≤ σ i} : ℝ) + 1 ≤ (k : ℝ) * k := by
        exact_mod_cast h k h1 h2
      rw [sq]; linarith
    have hqlo : ∀ i ∈ range m, 1 / (q : ℝ) ^ 6 ≤ σ i := by
      intro i hi
      refine le_trans ?_ (hσlo i (mem_range.1 hi))
      have h1 : 1 / x ≤ (q : ℝ) ^ 2 := by
        have h11 := pow_le_pow_left₀ (show (0 : ℝ) ≤ 1 / x - 1 by linarith) hqx' 2
        have h12 := mul_le_mul_of_nonneg_left hinv (show 0 ≤ 1 / x by positivity)
        nlinarith
      have h2 := pow_le_pow_left₀ (by positivity) h1 3
      rw [← pow_mul, one_div_pow] at h2
      have h3 := one_div_le_one_div_of_le (by positivity) h2
      rwa [one_div_one_div] at h3
    have key := sum_le_of_counts (range m) σ (fun k => 1 / (k : ℝ) ^ 6) (fun k => (k : ℝ) ^ 2 - 1)
      ((t ^ 2) ^ 2) a q haq
      (fun k hk => by
        have : (0 : ℝ) < k := ha0.trans_le (by exact_mod_cast hk)
        exact one_div_le_one_div_of_le (by positivity)
          (pow_le_pow_left₀ this.le (by push_cast; linarith) 6))
      (by
        have h1 : 1 / (a : ℝ) ≤ t := by rwa [div_le_iff₀ ha0, mul_comm]
        have h2 := pow_le_pow_left₀ (by positivity) h1 6
        rw [one_div_pow] at h2
        rw [← pow_mul]
        exact h2.trans (pow_le_pow_of_le_one ht0.le (by linarith) (by norm_num)))
      (fun i hi => hσhi i (mem_range.1 hi)) hqlo hcount
    have hmq := hcount q haq le_rfl
    rw [filter_true_of_mem hqlo] at hmq
    have h1 : ∑ k ∈ Ico a q, (((((k + 1 : ℕ) : ℝ) ^ 2 - 1) - ((k : ℝ) ^ 2 - 1))
        * (1 / (k : ℝ) ^ 6)) ≤ 3 * ∑ k ∈ Ico a q, (1 : ℝ) / (k : ℝ) ^ (3 + 2) := by
      rw [mul_sum]
      refine sum_le_sum fun k hk => ?_
      have hk1 : (1 : ℝ) ≤ k := by
        exact_mod_cast (show 1 ≤ k by have := (mem_Ico.1 hk).1; omega)
      have hk0 : (0 : ℝ) < k := by linarith
      have e : 3 * ((1 : ℝ) / (k : ℝ) ^ (3 + 2)) = 3 * k * (1 / (k : ℝ) ^ 6) := by
        field_simp
      rw [e]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      push_cast
      nlinarith
    have h2 := sum_Ico_inv_pow 3 a q (by omega) haq
    have h3 : 1 / (a : ℝ) ^ 3 * (1 / ((a : ℝ) - 1)) ≤ 1 / 16 ^ 3 * (1 / 15) := by
      refine mul_le_mul ?_ ?_ (div_nonneg zero_le_one (by linarith)) (by positivity)
      · exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ (by norm_num) ha16' 3)
      · exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    have h4 : 0 ≤ (((q : ℝ) ^ 2 - 1) - #(range m)) * (1 / (q : ℝ) ^ 6) :=
      mul_nonneg (by linarith) (by positivity)
    have h5 : ((a : ℝ) ^ 2 - 1) * (t ^ 2) ^ 2 ≤ 1 / 100 := by
      have h6 : ((a : ℝ) * t) ^ 2 ≤ (17 / 16) ^ 2 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 2
      have h7 := mul_le_mul h6 (pow_le_pow_left₀ ht0.le ht16 2) (sq_nonneg t) (by positivity)
      have h8 : (0 : ℝ) ≤ (t ^ 2) ^ 2 := by positivity
      have e : ((a : ℝ) * t) ^ 2 * t ^ 2 = (a : ℝ) ^ 2 * (t ^ 2) ^ 2 := by ring
      rw [e] at h7
      norm_num at h7
      linarith
    have h6 : (1 : ℝ) / 16 ^ 3 * (1 / 15) ≤ 1 / 100 := by norm_num
    linarith
  obtain ⟨k, hak, hkq, hkc⟩ := hk
  obtain ⟨T, hT, hTc⟩ := exists_subset_card_eq hkc
  have hTm : ∀ i ∈ T, i < m ∧ 1 / (k : ℝ) ^ 6 ≤ σ i := fun i hi => by
    have := mem_filter.1 (hT hi)
    exact ⟨mem_range.1 this.1, this.2⟩
  have hk16 : (16 : ℝ) ≤ k := ha16'.trans (by exact_mod_cast hak)
  have hk0 : (0 : ℝ) < k := by linarith
  have hkN : 0 < k := by omega
  have hkx : (k : ℝ) ≤ 1 / x := (show (k : ℝ) ≤ q by exact_mod_cast hkq).trans hqx
  have hkx' : (k : ℝ) * x ≤ 1 := by rwa [le_div_iff₀ hx] at hkx
  have h4kη : 4 * (k : ℝ) * η ≤ 1 := by
    have h1 := mul_le_mul_of_nonneg_right hkx' (pow_nonneg hx.le 9)
    have h2 : x ^ 9 ≤ (1 / 256) ^ 9 := pow_le_pow_left₀ hx.le hx256 9
    have e : (k : ℝ) * η = k * x * x ^ 9 := by rw [hη]; ring
    norm_num at h2
    linarith
  have hSsize : ∀ i < m, σ i ^ 3 * N / 2 ≤ #(S i) := fun i hi => (hg i hi).2.2.2.2.2.2.1
  have hSk : ∀ i ∈ T, N / (2 * (k : ℝ) ^ 18) ≤ #(S i) := by
    intro i hi
    refine le_trans ?_ (hSsize i (hTm i hi).1)
    have h1 := pow_le_pow_left₀ (by positivity) (hTm i hi).2 3
    rw [one_div_pow, ← pow_mul] at h1
    have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ N / 2 by positivity)
    have e : N / (2 * (k : ℝ) ^ 18) = 1 / (k : ℝ) ^ (6 * 3) * (N / 2) := by
      rw [show 6 * 3 = 18 from rfl]; field_simp
    rw [e]
    linarith
  have hS0 : ∀ i ∈ T, 0 < (#(S i) : ℝ) := fun i hi =>
    lt_of_lt_of_le (by positivity) (hSk i hi)
  have hSX : ∀ i < m, S i ⊆ X i := fun i hi => (hg i hi).2.2.2.2.1.trans sdiff_subset
  have hSW : ∀ i j, i < j → j < m → ∀ v ∈ S j, v ∈ Wf i ∧ v ∉ X i := by
    intro i j hij hj v hv
    have h1 := mem_sdiff.1 ((hg j hj).2.2.2.2.1 hv)
    have h2 : v ∈ Wf j := (hg j hj).1 h1.1
    refine ⟨hWanti i j hij.le h2, fun h => ?_⟩
    have h3 := hWanti (i + 1) j hij h2
    rw [hWs, mem_sdiff, mem_sdiff, not_and_not_right] at h3
    exact h1.2 (hUmono _ _ hij (h3.2 h))
  have hSdisj : ∀ i j, i < j → j < m → Disjoint (S i) (S j) := fun i j hij hj =>
    Finset.disjoint_left.2 fun v hv hv' =>
      (hSW i j hij hj v hv').2 (hSX i (hij.trans hj) hv)
  have hPW : ∀ i j, i < j → j < m → ∀ p ∈ P i, p ∈ Wf j ∧ p ∉ S j := by
    intro i j hij hj p hp
    have h1 : p ∈ U j := hUmono (i + 1) j hij (hUs i ▸ mem_union_right _ hp)
    exact ⟨hUW j hj.le h1, fun h => (mem_sdiff.1 ((hg j hj).2.2.2.2.1 h)).2 h1⟩
  -- an active vertex misses few vertices
  have active : ∀ i < m, ∀ v ∈ Wf i, v ∉ X i → (∃ u ∈ S i, G.Adj v u) →
      (#{u ∈ S i | ¬ G.Adj v u} : ℝ) < η * #(S i) := by
    intro i hi v hv hvX ⟨u, hu, hvu⟩
    by_contra h
    push Not at h
    obtain ⟨f, hf0, hf1⟩ := (hg i hi).2.2.2.2.2.1 {u ∈ S i | ¬ G.Adj v u} {u ∈ S i | G.Adj v u}
      (by rw [union_comm]; exact filter_union_filter_not_eq _ _)
      (disjoint_filter_filter_not _ _ _).symm h ⟨u, mem_filter.2 ⟨hu, hvu⟩⟩
    have hfS : ∀ j, f j ∈ S i := by
      intro j
      by_cases hj : j.val = 0
      · exact (mem_filter.1 (hf0 j hj)).1
      · exact (mem_filter.1 (hf1 j hj)).1
    obtain ⟨g, hg0, hg1⟩ := cons_path (by omega : 0 < n) f v (mem_filter.1 (hf0 _ rfl)).2
      (fun j hj => (mem_filter.1 (hf1 j hj)).2)
      (fun j h => hvX (h ▸ hSX i hi (hfS j)))
    refine (hg i hi).2.1 g (fun j hj => ?_) fun j hj => ?_
    · rw [show j = 0 from Fin.ext hj, hg0]; exact ⟨hv, hvX⟩
    induction j using Fin.cases with
    | zero => exact absurd rfl hj
    | succ j => rw [hg1]; exact hSX i hi (hfS j)
  let act : ℕ → ℕ → Finset V := fun i j => (S j).filter fun w => ∃ u ∈ S i, G.Adj w u
  let arrow : ℕ → ℕ → Prop := fun i j =>
    (#(S j) : ℝ) ≤ 4 * k * #(act i j) ∧ (#(S j) : ℝ) ≤ 4 * k * #(S j \ act i j)
  -- after an arrow `i → j`, activity at `i` implies activity at `j`
  have claim : ∀ i ∈ T, ∀ j ∈ T, ∀ l ∈ T, i < j → j < l → arrow i j →
      ∀ v ∈ S l, (∃ u ∈ S i, G.Adj v u) → ∃ u ∈ S j, G.Adj v u := by
    intro i hi j hj l hl hij hjl har v hv hvi
    have hjm := (hTm j hj).1
    have hlm := (hTm l hl).1
    have him := (hTm i hi).1
    obtain ⟨w, hw⟩ : (act i j).Nonempty := by
      rw [← card_pos]
      refine Nat.pos_of_ne_zero fun h => ?_
      have := har.1
      rw [h, Nat.cast_zero, mul_zero] at this
      exact absurd (hS0 j hj) (not_lt.2 this)
    obtain ⟨hwS, hwi⟩ := mem_filter.1 hw
    have hvW := hSW i l (hij.trans hjl) hlm v hv
    have hwW := hSW i j hij hjm w hwS
    have av := active i him v hvW.1 hvW.2 hvi
    have aw := active i him w hwW.1 hwW.2 hwi
    obtain ⟨p, hpP, hvp, hwp⟩ : ∃ p ∈ P i, G.Adj v p ∧ G.Adj w p := by
      by_contra h
      push Not at h
      have h1 : P i ⊆ {u ∈ S i | ¬ G.Adj v u} ∪ {u ∈ S i | ¬ G.Adj w u} := by
        intro p hp
        have hpS : p ∈ S i := (hg i him).2.2.2.2.2.2.2.1 hp
        by_cases hv' : G.Adj v p
        · exact mem_union_right _ (mem_filter.2 ⟨hpS, h p hp hv'⟩)
        · exact mem_union_left _ (mem_filter.2 ⟨hpS, hv'⟩)
      have h2 : (#(P i) : ℝ) ≤ #{u ∈ S i | ¬ G.Adj v u} + #{u ∈ S i | ¬ G.Adj w u} := by
        exact_mod_cast (card_le_card h1).trans (card_union_le _ _)
      have h3 : 3 * η * #(S i) ≤ #(P i) := (hg i him).2.2.2.2.2.2.2.2.1
      have h4 := mul_pos hη0 (hS0 i hi)
      linarith
    have hpS : p ∈ S i := (hg i him).2.2.2.2.2.2.2.1 hpP
    have hpW := hPW i j hij hjm p hpP
    have hpX : p ∈ X j := by
      by_contra hpX
      have h1 := active j hjm p hpW.1 hpX ⟨w, hwS, hwp.symm⟩
      have h2 : S j \ act i j ⊆ {u ∈ S j | ¬ G.Adj p u} := by
        intro u hu
        rw [mem_sdiff] at hu
        exact mem_filter.2 ⟨hu.1, fun h => hu.2 (mem_filter.2 ⟨hu.1, p, hpS, h.symm⟩)⟩
      have h3 : (#(S j \ act i j) : ℝ) ≤ #{u ∈ S j | ¬ G.Adj p u} := by
        exact_mod_cast card_le_card h2
      have h4 := har.2
      have h5 := mul_le_mul_of_nonneg_right h4kη (Nat.cast_nonneg (α := ℝ) #(S j \ act i j))
      have h6 := mul_le_mul_of_nonneg_left h4 hη0.le
      linarith
    by_contra hvj
    push Not at hvj
    have h1 := active j hjm p hpW.1
    have hvS : v ∉ S j := Finset.disjoint_right.1 (hSdisj j l hjl hlm) hv
    have h2 : η * #(S j) ≤ #{u ∈ S j | ¬ G.Adj p u} := by
      have h3 : S j \ act i j ⊆ {u ∈ S j | ¬ G.Adj p u} := by
        intro u hu
        rw [mem_sdiff] at hu
        exact mem_filter.2 ⟨hu.1, fun h => hu.2 (mem_filter.2 ⟨hu.1, p, hpS, h.symm⟩)⟩
      have h4 : (#(S j \ act i j) : ℝ) ≤ #{u ∈ S j | ¬ G.Adj p u} := by
        exact_mod_cast card_le_card h3
      have h5 := mul_le_mul_of_nonneg_right h4kη (Nat.cast_nonneg (α := ℝ) #(S j \ act i j))
      have h6 := mul_le_mul_of_nonneg_left har.2 hη0.le
      linarith
    obtain ⟨f, hf0, hf1⟩ := (hg j hjm).2.2.2.2.2.1 {u ∈ S j | ¬ G.Adj p u} {u ∈ S j | G.Adj p u}
      (by rw [union_comm]; exact filter_union_filter_not_eq _ _)
      (disjoint_filter_filter_not _ _ _).symm h2 ⟨w, mem_filter.2 ⟨hwS, hwp.symm⟩⟩
    have hfS : ∀ z, f z ∈ S j := by
      intro z
      by_cases hz : z.val = 0
      · exact (mem_filter.1 (hf0 z hz)).1
      · exact (mem_filter.1 (hf1 z hz)).1
    obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
    have hr : 0 < r := by omega
    let e : pathGraph r ↪g pathGraph (r + 1) :=
      ⟨Fin.castSuccEmb, fun {u v} => by
        rw [pathGraph_adj, pathGraph_adj]; simp [Fin.castSuccEmb]⟩
    set f' := e.trans f with hf'
    have hf'v : ∀ z, f' z = f z.castSucc := fun z => rfl
    obtain ⟨g1, hg10, hg11⟩ := cons_path hr f' p
      (by rw [hf'v]; exact (mem_filter.1 (hf0 _ rfl)).2)
      (fun z hz => by rw [hf'v]; exact (mem_filter.1 (hf1 _ hz)).2)
      (fun z h => hpW.2 (h ▸ hfS _))
    have hg1S : ∀ z : Fin r, g1 z.succ ∈ S j := fun z => by rw [hg11, hf'v]; exact hfS _
    obtain ⟨g, hg0, hg2⟩ := cons_path (Nat.succ_pos r) g1 v
      (by rw [show (⟨0, Nat.succ_pos r⟩ : Fin (r + 1)) = 0 from rfl, hg10]; exact hvp)
      (fun z hz => by
        induction z using Fin.cases with
        | zero => exact absurd rfl hz
        | succ z => exact hvj _ (hg1S z))
      (fun z h => by
        induction z using Fin.cases with
        | zero => rw [hg10] at h; exact hvp.ne h.symm
        | succ z => exact hvS (h ▸ hg1S z))
    have hvW' := hSW j l hjl hlm v hv
    refine (hg j hjm).2.1 g (fun z hz => ?_) fun z hz => ?_
    · rw [show z = 0 from Fin.ext hz, hg0]; exact hvW'
    induction z using Fin.cases with
    | zero => exact absurd rfl hz
    | succ z =>
      rw [hg2]
      induction z using Fin.cases with
      | zero => rw [hg10]; exact hpX
      | succ z => exact hSX j hjm (hg1S z)
  -- extracting the blocks
  set θ : ℝ := 4 * k * η with hθ
  have few : ∀ i ∈ T, ∀ j ∈ T, i < j → ∀ (C : ℕ → Finset V), C i ⊆ S i →
      (#(S i) : ℝ) ≤ 4 * k * #(C i) → (∀ v ∈ C j, v ∈ S j ∧ ∃ u ∈ S i, G.Adj v u) →
      ∀ v ∈ C j, (#{u ∈ C i | ¬ G.Adj v u} : ℝ) ≤ θ * #(C i) := by
    intro i hi j hj hij C hC hCs hCj v hv
    obtain ⟨hvS, hvi⟩ := hCj v hv
    have hvW := hSW i j hij (hTm j hj).1 v hvS
    have h1 := active i (hTm i hi).1 v hvW.1 hvW.2 hvi
    have h2 : (#{u ∈ C i | ¬ G.Adj v u} : ℝ) ≤ #{u ∈ S i | ¬ G.Adj v u} := by
      exact_mod_cast card_le_card (filter_subset_filter _ hC)
    have h3 := mul_le_mul_of_nonneg_left hCs hη0.le
    simp only [hθ]
    linear_combination h2 + h1.le + h3
  obtain ⟨J, C, hJT, hJc, hC, hpair⟩ : ∃ (J : Finset ℕ) (C : ℕ → Finset V), J ⊆ T ∧ #J = k ∧
      (∀ j ∈ J, C j ⊆ S j ∧ (#(S j) : ℝ) ≤ 4 * k * #(C j)) ∧
      ∀ i ∈ J, ∀ j ∈ J, i < j → (∀ u ∈ C i, ∀ v ∈ C j, ¬ G.Adj u v) ∨
        ∀ v ∈ C j, (#{u ∈ C i | ¬ G.Adj v u} : ℝ) ≤ θ * #(C i) := by
    by_cases hA : ∃ i ∈ T, k ≤ #{j ∈ T | i < j ∧ arrow i j}
    · obtain ⟨i, hi, hik⟩ := hA
      obtain ⟨J, hJ, hJc⟩ := exists_subset_card_eq hik
      have hJm : ∀ j ∈ J, j ∈ T ∧ i < j ∧ arrow i j := fun j hj => mem_filter.1 (hJ hj)
      have hCJ : ∀ j ∈ J, act i j ⊆ S j ∧ (#(S j) : ℝ) ≤ 4 * k * #(act i j) := fun j hj =>
        ⟨filter_subset _ _, (hJm j hj).2.2.1⟩
      refine ⟨J, act i, fun j hj => (hJm j hj).1, hJc, hCJ, fun j hj l hl hjl => Or.inr ?_⟩
      refine few j (hJm j hj).1 l (hJm l hl).1 hjl (act i) (hCJ j hj).1 (hCJ j hj).2
        fun v hv => ?_
      obtain ⟨hvS, hvi⟩ := mem_filter.1 hv
      exact ⟨hvS, claim i hi j (hJm j hj).1 l (hJm l hl).1 (hJm j hj).2.1 hjl (hJm j hj).2.2
        v hvS hvi⟩
    · push Not at hA
      obtain ⟨J, hJ, hJc, hJa⟩ := exists_independent arrow k hkN k T hA hTc.ge
      let major : ℕ → ℕ → Prop := fun i j => (#(S j) : ℝ) ≤ 4 * k * #(act i j)
      let C : ℕ → Finset V := fun j => (S j).filter fun v => ∀ i ∈ J, i < j →
        (v ∈ act i j ↔ major i j)
      have hCJ : ∀ j ∈ J, C j ⊆ S j ∧ (#(S j) : ℝ) ≤ 4 * k * #(C j) := by
        intro j hj
        refine ⟨filter_subset _ _, ?_⟩
        let minor : ℕ → Finset V := fun i => if major i j then S j \ act i j else act i j
        have hminor : ∀ i ∈ J.filter (· < j), (#(minor i) : ℝ) ≤ #(S j) / (4 * k) := by
          intro i hi
          rw [mem_filter] at hi
          have hno := hJa i hi.1 j hj hi.2
          rw [le_div_iff₀ (by positivity), mul_comm]
          simp only [minor]
          split_ifs with h
          · exact (not_le.1 fun h' => hno ⟨h, h'⟩).le
          · exact (not_le.1 h).le
        have h1 : S j ⊆ C j ∪ (J.filter (· < j)).biUnion minor := by
          intro v hv
          by_cases h : ∀ i ∈ J, i < j → (v ∈ act i j ↔ major i j)
          · exact mem_union_left _ (mem_filter.2 ⟨hv, h⟩)
          push Not at h
          obtain ⟨i, hi, hij, h⟩ := h
          refine mem_union_right _ (mem_biUnion.2 ⟨i, mem_filter.2 ⟨hi, hij⟩, ?_⟩)
          simp only [minor]
          rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · rw [ite_eq_right h2]; exact h1
          · rw [ite_eq_left h2]; exact mem_sdiff.2 ⟨hv, h1⟩
        have h2 : (#(S j) : ℝ) ≤ #(C j) + ∑ i ∈ J.filter (· < j), (#(minor i) : ℝ) := by
          exact_mod_cast (card_le_card h1).trans ((card_union_le _ _).trans
            (Nat.add_le_add_left card_biUnion_le _))
        have h3 := sum_le_card_nsmul _ _ _ hminor
        rw [nsmul_eq_mul] at h3
        have h4 : (#(J.filter (· < j)) : ℝ) ≤ k := by
          exact_mod_cast (card_filter_le _ _).trans hJc.le
        have h5 := mul_le_mul_of_nonneg_right h4
          (show (0 : ℝ) ≤ #(S j) / (4 * k) by positivity)
        have h6 : (k : ℝ) * (#(S j) / (4 * k)) = #(S j) / 4 := by field_simp
        have h7 := mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ k by linarith)
          (Nat.cast_nonneg (α := ℝ) #(C j))
        have h8 := Nat.cast_nonneg (α := ℝ) #(C j)
        linarith
      refine ⟨J, C, hJ, hJc, hCJ, fun i hi j hj hij => ?_⟩
      by_cases hmaj : major i j
      · refine Or.inr (few i (hJ hi) j (hJ hj) hij C (hCJ i hi).1 (hCJ i hi).2 fun v hv => ?_)
        obtain ⟨hvS, h⟩ := mem_filter.1 hv
        exact ⟨hvS, (mem_filter.1 ((h i hi hij).2 hmaj)).2⟩
      · refine Or.inl fun u hu v hv huv => ?_
        obtain ⟨hvS, h⟩ := mem_filter.1 hv
        exact hmaj ((h i hi hij).1 (mem_filter.2 ⟨hvS, u, (hCJ i hi).1 hu, huv.symm⟩))
  let ι := J.orderEmbOfFin hJc
  have hι : ∀ i, ι i ∈ J := fun i => J.orderEmbOfFin_mem hJc i
  set w : ℝ := N / (16 * (k : ℝ) ^ 19) with hw
  have hηx9 : (k : ℝ) * η ≤ x ^ 9 := by
    have h1 := mul_le_mul_of_nonneg_right hkx' (pow_nonneg hx.le 9)
    have e : (k : ℝ) * η = k * x * x ^ 9 := by rw [hη]; ring
    linarith
  have hx9 : x ^ 9 ≤ x * (1 / 256) ^ 8 := by
    rw [pow_succ' x 8]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hx256 8) hx.le
  have hfinal : HasSemidenseBlockade G Z k x w := by
    refine trim Z k x θ (fun i => C (ι i)) hx ?_ ?_ (by positivity) w (by positivity)
      (fun i => ⟨?_, ?_⟩) (fun i j hij => ?_) (fun i j hij => ?_)
    · norm_num at hx9
      simp only [hθ]
      linarith
    · have h1 := mul_le_mul_of_nonneg_left hηx9 (show (0 : ℝ) ≤ 16 * k by positivity)
      have h2 := mul_le_mul_of_nonneg_right hkx' (pow_nonneg hx.le 8)
      have h3 : x ^ 8 ≤ x * (1 / 256) ^ 7 := by
        rw [pow_succ' x 7]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx.le hx256 7) hx.le
      have e : (k : ℝ) * x * x ^ 8 = k * x ^ 9 := by ring
      norm_num at h3
      simp only [hθ]
      linarith
    · have hj := (hTm _ (hJT (hι i))).1
      exact (hC _ (hι i)).1.trans ((hSX _ hj).trans ((hg _ hj).1.trans (hWZ _)))
    · have h1 := hSk _ (hJT (hι i))
      have h2 := (hC _ (hι i)).2
      have e : 2 * w = N / (2 * (k : ℝ) ^ 18) / (4 * k) := by
        rw [hw]; field_simp; ring
      rw [e, div_le_iff₀ (by positivity)]
      linarith
    · have hne : ι i ≠ ι j := fun h => hij (ι.injective h)
      have hdj : Disjoint (S (ι i)) (S (ι j)) := by
        rcases lt_or_gt_of_ne hne with h | h
        · exact hSdisj _ _ h (hTm _ (hJT (hι j))).1
        · exact (hSdisj _ _ h (hTm _ (hJT (hι i))).1).symm
      exact hdj.mono (hC _ (hι i)).1 (hC _ (hι j)).1
    · exact hpair _ (hι i) _ (hι j) (ι.strictMono hij)
  refine noB k hak hkq (hfinal.mono subset_rfl le_rfl le_rfl ?_)
  refine div_le_div_of_nonneg_left hN0.le (by positivity) ?_
  have h1 : (k : ℝ) ^ 20 ≤ (k : ℝ) ^ d := pow_le_pow_right₀ (by linarith) (by omega)
  have h2 := mul_le_mul_of_nonneg_right hk16 (pow_nonneg hk0.le 19)
  rw [← pow_succ'] at h2
  exact h2.trans h1

/-- **Theorem 4** inside a vertex set. -/
lemma alternative (r : ℕ) (hr : 2 ≤ r) : ∀ (Z : Finset V) (x y : ℝ), 0 < x → x ≤ y →
    y ≤ 1 / 256 → 1 < x ^ blockExp r * (#Z : ℝ) → Alternative G Z r x y := by
  induction r, hr using Nat.le_induction with
  | base => exact fun Z x y hx hxy hy hZ => alternative_two Z x y hx hxy hy hZ
  | succ n hn ih => exact alternative_step n hn ih

/-- **Theorem 4**: every graph on `n > x^(-d_r)` vertices has a `(1 - x)`-semidense blockade of
width `n / k^(d_r)` for some length `k ∈ [y^(-1/2), 1/x]`, or an induced subgraph on at least
`y^2 n` vertices that is `(r, x)`-splittable. -/
theorem semidense_alternative [Fintype V] (r : ℕ) (hr : 2 ≤ r) (x y : ℝ) (hx : 0 < x)
    (hxy : x ≤ y) (hy : y ≤ 1 / 256) (hn : 1 / x ^ blockExp r < (Fintype.card V : ℝ)) :
    (∃ k : ℕ, 1 / Real.sqrt y ≤ (k : ℝ) ∧ (k : ℝ) ≤ 1 / x ∧
        HasSemidenseBlockade G univ k x ((Fintype.card V : ℝ) / (k : ℝ) ^ blockExp r)) ∨
      ∃ S : Finset V, y ^ 2 * (Fintype.card V : ℝ) ≤ #S ∧ PathSplittable G S r x := by
  have h := alternative (G := G) r hr univ x y hx hxy hy (by
    rw [card_univ]
    rw [div_lt_iff₀ (by positivity)] at hn
    linarith)
  unfold Alternative at h
  rw [card_univ] at h
  exact h.imp_right fun ⟨S, _, hS⟩ => ⟨S, hS⟩

end Semidense

/-! ### Further claims of the written pages -/

section Further
open Finset SimpleGraph

/-- Theorem 1 with the terminal parts stable in `K`. -/
theorem theorem_one_terminal (α : ℝ) (hα : 0 < α) :
    ∃ m : ℕ, 0 < m ∧ ∀ M : ℕ, ∃ n, M ≤ n ∧ ∃ K : SimpleGraph (Fin n),
      (∀ u v : Fin n, u.val % m = v.val % m → ¬ K.Adj u v) ∧
      (∀ A B : Finset (Fin n), Disjoint A B → α * n ≤ #A → α * n ≤ #B → ¬ PureBetween K A B) := by
  obtain ⟨m, _, hm, h⟩ := obstruction_parts α hα
  refine ⟨m, hm, fun M => ?_⟩
  obtain ⟨n, hn, G, _, hpart, h1, _⟩ := h M
  refine ⟨n, hn, Gᶜ, fun u v huv h => ?_,
    fun A B hAB hA hB h => h1 A B hAB hA hB ((pure_compl hAB).1 h)⟩
  exact h.2 (hpart u v h.1 huv)

/-- Nguyen's `(r, x)`-splittability is rooted splittability for the path at its endpoint. -/
lemma pathSplittable_iff_rooted {V : Type*} [DecidableEq V] (G : SimpleGraph V) (S : Finset V)
    (r : ℕ) (hr : 0 < r) (x : ℝ) :
    PathSplittable G S r x ↔ RootedSplittable (pathGraph r) ⟨0, hr⟩ G S x := by
  constructor
  · intro h X Y h1 h2 h3 h4
    obtain ⟨f, hf, hf'⟩ := h X Y h1 h2 h3 h4
    exact ⟨f, hf _ rfl, fun w hw => hf' w fun e => hw (Fin.ext e)⟩
  · intro h X Y h1 h2 h3 h4
    obtain ⟨f, hf, hf'⟩ := h X Y h1 h2 h3 h4
    refine ⟨f, fun i hi => ?_, fun i hi => hf' i fun e => hi (by rw [e])⟩
    rw [show i = ⟨0, hr⟩ from Fin.ext hi]; exact hf

/-- The thin rooted patterns are exactly the rooted induced subpatterns of the endpoint-rooted
three-vertex path and of its complement. -/
lemma thinRoot_iff {W : Type*} (H : SimpleGraph W) (z : W) :
    ThinRoot H z ↔
      (∃ e : H ↪g pathGraph 3, e z = 0) ∨ ∃ e : H ↪g (pathGraph 3)ᶜ, e z = 0 := by
  refine ⟨thin_embeds H z, ?_⟩
  have p3 : ThinRoot (pathGraph 3) 0 := by
    unfold ThinRoot; simp only [pathGraph_adj]; decide
  have p3c : ThinRoot (pathGraph 3)ᶜ 0 := by
    unfold ThinRoot; simp only [compl_adj, pathGraph_adj]; decide
  have pull : ∀ P : SimpleGraph (Fin 3), ThinRoot P 0 → ∀ e : H ↪g P, e z = 0 →
      ThinRoot H z := by
    intro P hP e he
    have adj : ∀ a, P.Adj 0 (e a) ↔ H.Adj z a := fun a => he ▸ e.map_adj_iff
    have ne : ∀ a, a ≠ z → e a ≠ 0 := fun a ha h => ha (e.injective (h.trans he.symm))
    refine ⟨fun a b ha hb => e.injective (hP.1 _ _ ((adj a).2 ha) ((adj b).2 hb)),
      fun a b haz hbz ha hb => e.injective (hP.2 _ _ (ne a haz) (ne b hbz) ?_ ?_)⟩
    · exact fun h => ha ((adj a).1 h)
    · exact fun h => hb ((adj b).1 h)
  rintro (⟨e, he⟩ | ⟨e, he⟩)
  · exact pull _ p3 e he
  · exact pull _ p3c e he

/-- Corollary 2 with any positive width fraction. -/
theorem four_vertex_any_fraction (α : ℝ) (hα : 0 < α) (M : ℕ) :
    ∃ n, M ≤ n ∧ ∃ G : SimpleGraph (Fin n),
      (∀ A B : Finset (Fin n), Disjoint A B → α * n ≤ #A → α * n ≤ #B → ¬ PureBetween G A B) ∧
      ∀ S : Finset (Fin n), 2 ≤ #S → ∀ x : ℝ, x ≤ 1 / 2 → ¬ PathSplittable G S 4 x := by
  obtain ⟨_, _, _, h⟩ := theorem_one α hα
  obtain ⟨n, hn, K, _, h1, _, h3⟩ := h M
  exact ⟨n, hn, K, h1, fun S hS x hx => h3 S hS 4 le_rfl x hx⟩

/-- The hypotheses of Corollary 2 are satisfiable. -/
example : ∃ n : ℕ, 100 ≤ n ∧ 1 / (1 / 256 : ℝ) ^ 4 < (n : ℝ) := by
  obtain ⟨n, h1, h2, _⟩ := four_vertex_counterexamples (1 / 256) (1 / 256) (by norm_num) le_rfl
    le_rfl 100
  exact ⟨n, h1, h2⟩

end Further

end NguyenSplitting
