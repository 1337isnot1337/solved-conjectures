import Conjectures.ChromaticTuranSecondLayer.Blocks

/-!
# Clique number and chromatic number of joins of path blocks
-/

set_option linter.unusedSectionVars false

namespace ChromaticTuranSecondLayer

open Finset

lemma ordCell_mem {c : ℕ} {i : Fin 4} (hi : i.val ≤ c) : ordCell c i ∈ cells c := by
  simp only [cells, mem_union]
  exact Or.inl (Or.inl (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hi⟩)))

lemma ordCell_adj {c : ℕ} {i j : Fin 4} (hi : i.val ≤ c) (hj : j.val ≤ c) (hij : i ≠ j) :
    cellAdj (ordCell c i) (ordCell c j) := by
  have key : ∀ i j : Fin 4, j.val ≤ c → i.val < j.val →
      cellAdj (ordCell c i) (ordCell c j) := fun i j hj h =>
    ⟨⟨i.val, by omega⟩, by simp, by simp [h], Or.inl (by simp [ends]; omega)⟩
  rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h) : i.val ≠ j.val) with h | h
  · exact key i j hj h
  · exact cellGraph.adj_symm (show cellGraph.Adj (ordCell c j) (ordCell c i) from key j i hi h)

lemma todo_sub : ∀ c ≤ 3, ∀ x ∈ todo c, x ∈ cells c := by
  intro c hc; interval_cases c <;> decide +kernel

/-- A proper coloring of a block uses at least `2 c + 1` colors. -/
theorem block_colors {α : Type*} [DecidableEq α] {c : ℕ} (hc : c ≤ 3) (col : Cell → α)
    (hcol : ∀ x ∈ cells c, ∀ y ∈ cells c, cellAdj x y → col x ≠ col y) :
    2 * c + 1 ≤ #((cells c).image col) := by
  set K := (cells c).image col with hK
  rcases Nat.eq_zero_or_pos c with h0 | h0
  · subst h0
    have : 0 < #K := card_pos.2 ⟨_, mem_image_of_mem col (ordCell_mem (i := 0) (by simp))⟩
    omega
  by_contra hcon
  let f : Fin #K → α := fun i => col (ordCell c (Fin.ofNat 4 i.val))
  have hval : ∀ i ≤ c, (Fin.ofNat 4 i).val = i := fun i hi => by
    simp only [Fin.val_ofNat]; omega
  have hinj : ∀ i ≤ c, ∀ j ≤ c, col (ordCell c (Fin.ofNat 4 i)) = col (ordCell c (Fin.ofNat 4 j)) →
      i = j := by
    intro i hi j hj h
    by_contra hne
    refine hcol _ (ordCell_mem ?_) _ (ordCell_mem ?_) (ordCell_adj ?_ ?_ fun h' => hne ?_) h
    · rw [hval i hi]; exact hi
    · rw [hval j hj]; exact hj
    · rw [hval i hi]; exact hi
    · rw [hval j hj]; exact hj
    · have := congrArg Fin.val h'; rwa [hval i hi, hval j hj] at this
  obtain ⟨g, hg⟩ := Finset.exists_equiv_extend_of_card_eq (t := K) (by simp)
    (s := univ.filter fun i : Fin #K => i.val ≤ c) (f := f)
    (by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
      have hi := (mem_filter.1 hi).2
      exact mem_image_of_mem col (ordCell_mem (by rw [hval _ hi]; exact hi)))
    fun i hi j hj h => Fin.ext (hinj _ (mem_filter.1 hi).2 _ (mem_filter.1 hj).2 h)
  have hcK : c + 1 ≤ #K := by
    have h1 : ((range (c + 1)).image fun i => col (ordCell c (Fin.ofNat 4 i))) ⊆ K := by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := mem_image.1 hy
      have hi : i ≤ c := by have := mem_range.1 hi; omega
      exact mem_image_of_mem col (ordCell_mem (by rw [hval _ hi]; exact hi))
    have h2 := card_le_card h1
    rwa [card_image_of_injOn fun i hi j hj h => hinj i (by have := mem_range.1 hi; omega) j
      (by have := mem_range.1 hj; omega) h, card_range] at h2
  let ψ : Cell → ℕ := fun x => if h : col x ∈ K then (g.symm ⟨col x, h⟩).val else 0
  have hψ : ∀ x ∈ cells c, ∃ h : col x ∈ K, ψ x = (g.symm ⟨col x, h⟩).val := fun x hx => by
    have h : col x ∈ K := mem_image_of_mem col hx
    exact ⟨h, by simp [ψ, h]⟩
  have hs := search_of_coloring (m := 2 * c) ψ (todo c)
    ((List.range (c + 1)).map fun i => (ordCell c (Fin.ofNat 4 i), i)) (fun x => x ∈ cells c)
    (fun x hx => ⟨todo_sub c hc x hx, ?_⟩) (fun q hq => ?_) fun x y hx hy hxy h => ?_
  · rw [search_false c hc h0] at hs; exact Bool.false_ne_true hs
  · obtain ⟨h, h1⟩ := hψ x (todo_sub c hc x hx)
    rw [h1]; have := (g.symm ⟨col x, h⟩).isLt; omega
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hq
    have hi : i ≤ c := by have := List.mem_range.1 hi; omega
    have hm : ordCell c (Fin.ofNat 4 i) ∈ cells c := ordCell_mem (by rw [hval _ hi]; exact hi)
    obtain ⟨h, h1⟩ := hψ _ hm
    refine ⟨hm, ?_⟩
    simp only
    rw [h1]
    have h2 := hg ⟨i, by omega⟩ (mem_filter.2 ⟨mem_univ _, hi⟩)
    have h3 : g ⟨i, by omega⟩ = ⟨col (ordCell c (Fin.ofNat 4 i)), h⟩ := Subtype.ext h2
    rw [← h3, Equiv.symm_apply_apply]
  · obtain ⟨h1, h2⟩ := hψ x hx
    obtain ⟨h3, h4⟩ := hψ y hy
    rw [h2, h4] at h
    have := g.symm.injective (Fin.ext h)
    exact hcol x hx y hy hxy (congrArg Subtype.val this)

section Join

variable {ι : Type*}

/-- The cells of a join of blocks with `c b` exceptional vertices. -/
abbrev JoinCell (c : ι → ℕ) := Σ b, {x // x ∈ cells (c b)}

/-- The join of blocks: vertices in different blocks are adjacent. -/
def joinGraph (c : ι → ℕ) : SimpleGraph (JoinCell c) where
  Adj x y := x.1 ≠ y.1 ∨ cellAdj x.2.1 y.2.1
  symm := ⟨fun x y h => h.imp Ne.symm fun h => cellGraph.adj_symm (show cellGraph.Adj _ _ from h)⟩
  loopless := ⟨fun x h => by
    rcases h with h | h
    · exact h rfl
    · exact cellGraph.irrefl (show cellGraph.Adj _ _ from h)⟩

variable {c : ι → ℕ}

lemma joinCell_ext {x y : JoinCell c} (h1 : x.1 = y.1) (h2 : x.2.1 = y.2.1) : x = y := by
  obtain ⟨b, x, hx⟩ := x
  obtain ⟨b', y, hy⟩ := y
  simp only at h1 h2
  subst h1 h2
  rfl

variable [Fintype ι] [DecidableEq ι] (hc : ∀ b, c b ≤ 3)

include hc

/-- A join of blocks has no clique with more members than it has parts. -/
theorem joinGraph_cliqueFree : (joinGraph c).CliqueFree (∑ b, (c b + 1) + 1) := by
  classical
  intro Q hQ
  let full : ι → ℕ → ℕ → Prop := fun b j i =>
    ∀ e : Fin 3, j ≤ e.val → e.val < i → ∃ q ∈ Q, q.1 = b ∧ q.2.1 = Sum.inr e
  have hex : ∀ b i, ∃ j, j ≤ i ∧ full b j i := fun b i => ⟨i, le_rfl, fun e h1 h2 => by omega⟩
  let lo : ι → ℕ → ℕ := fun b i => Nat.find (hex b i)
  have hlo : ∀ b i, lo b i ≤ i ∧ full b (lo b i) i := fun b i => Nat.find_spec (hex b i)
  let φ : JoinCell c → Σ _ : ι, ℕ := fun q => ⟨q.1, Sum.elim (fun x => lo q.1 x.1.val)
    (fun e => e.val + 1) q.2.1⟩
  have hmaps : ∀ q ∈ Q, φ q ∈ univ.sigma fun b => range (c b + 1) := by
    rintro ⟨b, x | e, hx⟩ -
    · have h1 := mem_cells_inl (hc b) hx
      have h2 := (hlo b x.1.val).1
      simp only [φ, mem_sigma, mem_univ, true_and, mem_range, Sum.elim_inl]; omega
    · have h1 := mem_cells_inr.1 hx
      simp only [φ, mem_sigma, mem_univ, true_and, mem_range, Sum.elim_inr]; omega
  have hsee : ∀ q ∈ Q, ∀ q' ∈ Q, q ≠ q' → q.1 = q'.1 → cellAdj q.2.1 q'.2.1 :=
    fun q hq q' hq' hne h => (hQ.1 hq hq' hne).resolve_left (not_not.2 h)
  have hinj : Set.InjOn φ Q := by
    have mixed : ∀ (b : ι) (x : Fin 4 × Finset (Fin 3)) (hx : Sum.inl x ∈ cells (c b)) (e : Fin 3)
        (he : Sum.inr e ∈ cells (c b)), (⟨b, Sum.inr e, he⟩ : JoinCell c) ∈ Q →
        lo b x.1.val ≠ e.val + 1 := by
      intro b x hx e he heQ h
      obtain ⟨h1, h2⟩ := hlo b x.1.val
      have h3 : lo b x.1.val ≤ e.val := Nat.find_min' (hex b x.1.val) ⟨by omega, fun i h4 h5 => by
        by_cases h6 : e = i
        · exact ⟨_, heQ, rfl, congrArg Sum.inr h6⟩
        · exact h2 i (by have : e.val ≠ i.val := fun h => h6 (Fin.ext h); omega) h5⟩
      omega
    rintro ⟨b, x | e, hx⟩ hq ⟨b', y | e', hy⟩ hq' h
    · simp only [φ, Sigma.mk.injEq, Sum.elim_inl, heq_eq_eq] at h
      obtain ⟨rfl, h⟩ := h
      by_contra hne
      obtain ⟨e, h1, h2, h3⟩ := hsee _ hq _ hq' hne rfl
      have h4 := (hlo b x.1.val).1
      have h5 := (hlo b y.1.val).1
      have h6 : ∃ q ∈ Q, q.1 = b ∧ q.2.1 = Sum.inr e := by
        rcases le_or_gt x.1.val e.val with h7 | h7
        · exact (hlo b y.1.val).2 e (by omega) (by omega)
        · exact (hlo b x.1.val).2 e (by omega) h7
      obtain ⟨q, hqQ, hqb, hqe⟩ := h6
      have h7 := hsee _ hq q hqQ (fun h => by rw [← h] at hqe; simp at hqe) hqb.symm
      have h8 := hsee _ hq' q hqQ (fun h => by rw [← h] at hqe; simp at hqe) hqb.symm
      rw [hqe] at h7 h8
      rcases h3 with h3 | h3
      · exact h7 h3
      · exact h8 h3
    · simp only [φ, Sigma.mk.injEq, Sum.elim_inl, Sum.elim_inr, heq_eq_eq] at h
      obtain ⟨rfl, h⟩ := h
      exact absurd h (mixed b x hx e' hy hq')
    · simp only [φ, Sigma.mk.injEq, Sum.elim_inl, Sum.elim_inr, heq_eq_eq] at h
      obtain ⟨rfl, h⟩ := h
      exact absurd h.symm (mixed b y hy e hx hq)
    · simp only [φ, Sigma.mk.injEq, Sum.elim_inr, heq_eq_eq] at h
      obtain ⟨rfl, h⟩ := h
      have : e = e' := Fin.ext (by omega)
      subst this; rfl
  have h1 := card_le_card_of_injOn φ hmaps hinj
  rw [card_sigma] at h1
  simp only [card_range] at h1
  have := hQ.2
  omega

/-- A join of blocks needs `c b + 1` colors for the parts and `c b` more for the exceptional
vertices of every block. -/
theorem joinGraph_chromatic : ((∑ b, (2 * c b + 1) : ℕ) : ℕ∞) ≤ (joinGraph c).chromaticNumber := by
  rw [SimpleGraph.le_chromaticNumber_iff_coloring]
  intro m col
  let κ : ι → Cell → Option (Fin m) := fun b x =>
    if h : x ∈ cells (c b) then some (col ⟨b, x, h⟩) else none
  have hκ : ∀ b x (h : x ∈ cells (c b)), κ b x = some (col ⟨b, x, h⟩) := fun b x h => by
    simp only [κ, h, dite_true]
  have h1 : ∀ b, 2 * c b + 1 ≤ #((cells (c b)).image (κ b)) := fun b =>
    block_colors (hc b) (κ b) fun x hx y hy hxy h => by
      rw [hκ b x hx, hκ b y hy, Option.some.injEq] at h
      exact col.valid (show (joinGraph c).Adj ⟨b, x, hx⟩ ⟨b, y, hy⟩ from Or.inr hxy) h
  calc ∑ b, (2 * c b + 1) ≤ ∑ b, #((cells (c b)).image (κ b)) := sum_le_sum fun b _ => h1 b
    _ = #(univ.biUnion fun b => (cells (c b)).image (κ b)) := by
      rw [card_biUnion]
      intro b _ b' _ hne
      rw [Function.onFun, disjoint_left]
      intro z hz hz'
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      obtain ⟨y, hy, h⟩ := mem_image.1 hz'
      rw [hκ b x hx, hκ b' y hy, Option.some.injEq] at h
      exact col.valid (show (joinGraph c).Adj ⟨b', y, hy⟩ ⟨b, x, hx⟩ from Or.inl hne.symm) h
    _ ≤ #((univ : Finset (Fin m)).image some) := by
      refine card_le_card fun z hz => ?_
      obtain ⟨b, -, hz⟩ := mem_biUnion.1 hz
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hz
      rw [hκ b x hx]; exact mem_image_of_mem _ (mem_univ _)
    _ = m := by rw [card_image_of_injective _ (Option.some_injective _)]; simp

omit hc in
/-- The multiplicities of the cells when the ordinary type of part `i` of block `b` occurs
`n b i` times. -/
def joinWeight (c : ι → ℕ) (n : ι → Fin 4 → ℕ) (x : JoinCell c) : ℕ :=
  match x.2.1 with
  | Sum.inl y => if y.2 = ends (c x.1) y.1 then n x.1 y.1 else 1
  | Sum.inr _ => 1

/-- The join of blown-up blocks is admissible. -/
theorem join_admissible {r k : ℕ} (h1 : ∑ b, (c b + 1) = r) (h2 : ∑ b, c b = k)
    {n : ι → Fin 4 → ℕ} (hn : ∀ b i, 0 < n b i) :
    Admissible r (r + k) (blow (joinGraph c) (joinWeight c n)) := by
  refine blow_admissible ⟨h1 ▸ joinGraph_cliqueFree hc, ?_⟩ fun x => ?_
  · refine le_trans (le_of_eq ?_) (joinGraph_chromatic hc)
    rw [← h1, ← h2, ← sum_add_distrib]
    exact congrArg _ (sum_congr rfl fun b _ => by ring)
  · unfold joinWeight
    split
    · split_ifs
      · exact hn _ _
      · exact Nat.one_pos
    · exact Nat.one_pos

end Join

end ChromaticTuranSecondLayer
