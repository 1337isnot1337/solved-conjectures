import Conjectures.BksSkewNormality.FirstRow

/-!
# Greene's theorem for the random shape

The first `k` rows of the random shape of a standard tableau have as many cells as `k` disjoint
sets of labels, in each of which larger labels lie in weakly higher rows, can have at most.
-/

open scoped Classical
open Finset

namespace BksSkewNormality

/-- The number of cells in the first `k` rows. -/
def topSum (ν : Diagram) (k : ℕ) : ℕ := ∑ i ∈ range k, rowSize ν i

/-- The largest number of cells in `k` rows, the sum of the `k` largest row sizes. -/
def rowTop (s : Diagram) (k : ℕ) : ℕ :=
  ((s.image Prod.fst).powerset.filter fun A => A.card ≤ k).sup fun A => ∑ i ∈ A, rowSize s i

theorem sum_rowSize (s : Diagram) (A : Finset ℕ) :
    ∑ i ∈ A, rowSize s i = (s.filter fun p => p.1 ∈ A).card := by
  have H : ∀ p ∈ s.filter (fun p => p.1 ∈ A), p.1 ∈ A := fun p hp => (mem_filter.1 hp).2
  rw [card_eq_sum_card_fiberwise (s := s.filter fun p => p.1 ∈ A) (f := Prod.fst) (t := A)
    fun p hp => mem_coe.2 (H p (mem_coe.1 hp))]
  refine sum_congr rfl fun i hi => ?_
  rw [rowSize, filter_filter]; congr 1; ext p
  simp only [mem_filter]
  constructor
  · rintro ⟨h, rfl⟩; exact ⟨h, hi, rfl⟩
  · rintro ⟨h, _, h2⟩; exact ⟨h, h2⟩

theorem le_rowTop (s : Diagram) {A : Finset ℕ} {k : ℕ} (hA : A.card ≤ k) :
    ∑ i ∈ A, rowSize s i ≤ rowTop s k := by
  have h1 : ∑ i ∈ A, rowSize s i = ∑ i ∈ A.filter (fun i => i ∈ s.image Prod.fst), rowSize s i := by
    rw [sum_filter]
    refine sum_congr rfl fun i _ => ?_
    split_ifs with h
    · rfl
    · rw [rowSize, card_eq_zero, filter_eq_empty_iff]
      rintro p hp rfl; exact h (mem_image_of_mem _ hp)
  rw [h1]
  exact le_sup (f := fun A => ∑ i ∈ A, rowSize s i) (mem_filter.2
    ⟨mem_powerset.2 fun i hi => (mem_filter.1 hi).2, (card_filter_le _ _).trans hA⟩)

theorem exists_rowTop (s : Diagram) (k : ℕ) :
    ∃ A : Finset ℕ, A.card ≤ k ∧ rowTop s k = ∑ i ∈ A, rowSize s i := by
  obtain ⟨A, hA, h⟩ := exists_mem_eq_sup ((s.image Prod.fst).powerset.filter fun A => A.card ≤ k)
    ⟨∅, by simp⟩ fun A => ∑ i ∈ A, rowSize s i
  exact ⟨A, (mem_filter.1 hA).2, h⟩

theorem topSum_shp (w : List ℕ) (k : ℕ) : topSum (shp w) k = top (insP w) k := by
  have h1 : topSum (shp w) k = ((shp w).filter fun p => p.1 < k).card := by
    rw [topSum, card_eq_sum_card_fiberwise (f := Prod.fst) (t := range k)]
    · refine sum_congr rfl fun i hi => ?_
      rw [rowSize, filter_filter]; congr 1; ext p
      simp only [mem_filter]
      have := mem_range.1 hi
      constructor
      · rintro ⟨h, rfl⟩; exact ⟨h, this, rfl⟩
      · rintro ⟨h, _, h2⟩; exact ⟨h, h2⟩
    · intro p hp; simpa using (mem_filter.1 hp).2
  have h2 : ((shp w).filter fun p => p.1 < k) =
      (range (insP w).length).biUnion fun j => (range (min k (len (insP w) j))).image fun i =>
        (i, j) := by
    ext ⟨i, j⟩
    simp only [mem_filter, mem_shp, mem_biUnion, mem_range, mem_image, Prod.mk.injEq, lt_min_iff]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨j, ?_, i, ⟨h2, h1⟩, rfl, rfl⟩
      by_contra hc
      simp [len, List.getD, List.getElem?_eq_none (show (insP w).length ≤ j by omega)] at h1
    · rintro ⟨_, _, _, ⟨h1, h2⟩, rfl, rfl⟩; exact ⟨h2, h1⟩
  rw [h1, h2, card_biUnion, top]
  · rw [sum_congr rfl fun j _ => (card_image_of_injective _ fun _ _ h => (Prod.mk.inj h).1).trans
      (card_range _), ← Fin.sum_univ_eq_sum_range (fun j => min k (len (insP w) j)),
      ← List.sum_ofFn]
    congr 1
    refine List.ext_getElem (by simp) fun j h1 h2 => ?_
    simp at h1 h2
    simp [len, List.getD]
  · intro a _ b _ hab
    simp only [Function.onFun, disjoint_left, mem_image]
    rintro x ⟨j, _, rfl⟩ ⟨j', _, e⟩
    exact hab (Prod.mk.inj e).2.symm

theorem countP_ofFn' {α : Type*} {n : ℕ} (g : Fin n → α) (p : α → Bool) :
    (List.ofFn g).countP p = (univ.filter fun t => p (g t) = true).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.ofFn_succ, List.countP_cons, ih, card_filter, card_filter, Fin.sum_univ_succ, add_comm]

variable {s : Diagram}

/-- A colouring of the labels: in each colour larger labels lie in weakly higher rows. -/
def Col (f : Filling s) (k : ℕ) (φ : Fin s.card → Option (Fin k)) : Prop :=
  ∀ t t', t < t' → ∀ c, φ t = some c → φ t' = some c → (f t').val.1 ≤ (f t).val.1

/-- The coloured word, newest letter first. -/
def colList (f : Filling s) {k : ℕ} (φ : Fin s.card → Option (Fin k)) :
    List (ℕ × Option (Fin k)) := (List.ofFn fun t => ((f t).val.1, φ t)).reverse

theorem colList_fst (f : Filling s) {k : ℕ} (φ : Fin s.card → Option (Fin k)) :
    (colList f φ).map Prod.fst = (word f).reverse := by
  simp [colList, word, rows, cells, List.map_ofFn, Function.comp_def]

theorem colList_mono {f : Filling s} {k : ℕ} {φ : Fin s.card → Option (Fin k)} (h : Col f k φ) :
    Mono (colList f φ) := by
  rw [Mono, colList, List.pairwise_reverse, List.pairwise_ofFn]
  intro i j hij c h1 h2
  exact h i j hij c h2 h1

theorem colList_size (f : Filling s) {k : ℕ} (φ : Fin s.card → Option (Fin k)) :
    size (colList f φ) = (univ.filter fun t => (φ t).isSome = true).card := by
  rw [size, colList, List.countP_reverse, countP_ofFn']

theorem Col.card_le {f : Filling s} {k : ℕ} {φ : Fin s.card → Option (Fin k)} (h : Col f k φ) :
    (univ.filter fun t => (φ t).isSome = true).card ≤ topSum (V f) k := by
  rw [topSum_shp]
  exact (greene (insRS (word f)) k).2 ⟨colList f φ, colList_fst f φ, colList_mono h, colList_size f φ⟩

theorem exists_col (f : Filling s) (k : ℕ) : ∃ φ : Fin s.card → Option (Fin k), Col f k φ ∧
    (univ.filter fun t => (φ t).isSome = true).card = topSum (V f) k := by
  obtain ⟨L, h1, h2, h3⟩ := (greene (insRS (word f)) k).1
  have hl : L.reverse.length = s.card := by
    have := congrArg List.length h1
    simpa [word, rows, cells] using this
  let φ : Fin s.card → Option (Fin k) := fun t => (L.reverse[t.val]'(by rw [hl]; exact t.2)).2
  have hL : L = colList f φ := by
    rw [colList, ← List.reverse_inj, List.reverse_reverse]
    refine List.ext_getElem (by rw [hl]; simp) fun t ht ht' => ?_
    rw [List.getElem_ofFn]
    refine Prod.ext ?_ rfl
    have h4 : L.reverse.map Prod.fst = word f := by rw [List.map_reverse, h1, List.reverse_reverse]
    have h5 : (L.reverse.map Prod.fst)[t]'(by simpa using ht) = (word f)[t]'(by rw [← h4]; simpa using ht) := by
      simp only [h4]
    rw [List.getElem_map] at h5
    rw [h5]; simp [word, rows, cells]
  refine ⟨φ, ?_, ?_⟩
  · rw [hL, Mono, colList, List.pairwise_reverse, List.pairwise_ofFn] at h2
    intro t t' h c h3 h4; exact h2 h c h4 h3
  · rw [← colList_size f φ, ← hL, h3, topSum_shp]

/-- The first `k` rows of the random shape are at least as long as any `k` rows of the diagram. -/
theorem rowTop_le (f : Filling s) (k : ℕ) : rowTop s k ≤ topSum (V f) k := by
  obtain ⟨A, hA, h⟩ := exists_rowTop s k
  obtain ⟨e, he⟩ : ∃ e : ℕ → Option (Fin k), ∀ i j, i ∈ A → (e i).isSome = true ∧
      (e i = e j → j ∈ A → i = j) := by
    let g : ↥A ↪ Fin k := (Fintype.equivFin ↥A).toEmbedding.trans
      (Fin.castLEEmb (by rw [Fintype.card_coe]; exact hA))
    refine ⟨fun i => if h : i ∈ A then some (g ⟨i, h⟩) else none, fun i j hi => ?_⟩
    simp only [hi, dite_true, Option.isSome_some, true_and]
    intro h1 hj
    simp only [hj, dite_true, Option.some.injEq, EmbeddingLike.apply_eq_iff_eq, Subtype.mk.injEq] at h1
    exact h1
  let φ : Fin s.card → Option (Fin k) := fun t => if (f t).val.1 ∈ A then e (f t).val.1 else none
  have h1 : Col f k φ := by
    intro t t' _ c h1 h2
    simp only [φ] at h1 h2
    split_ifs at h1 h2 with h3 h4
    exact ((he _ (f t').val.1 h3).2 (h1.trans h2.symm) h4).ge
  refine le_trans (le_of_eq ?_) h1.card_le
  have h2 : (univ.filter fun t => (φ t).isSome = true) = univ.filter fun t => (f t).val.1 ∈ A := by
    ext t; simp only [mem_filter, mem_univ, true_and, φ]
    split_ifs with h3
    · simp [(he _ 0 h3).1, h3]
    · simp [h3]
  rw [h2, h]
  rw [sum_rowSize]
  symm
  refine card_bij (fun t _ => (f t).val) (fun t ht => ?_) (fun a _ b _ h => ?_) fun p hp => ?_
  · exact mem_filter.2 ⟨(f t).2, (mem_filter.1 ht).2⟩
  · exact f.injective (Subtype.ext h)
  · obtain ⟨h4, h5⟩ := mem_filter.1 hp
    exact ⟨f.symm ⟨p, h4⟩, by simp [h5], by simp⟩

end BksSkewNormality
