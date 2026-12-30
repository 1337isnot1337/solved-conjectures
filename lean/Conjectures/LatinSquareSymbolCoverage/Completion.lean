import Conjectures.LatinSquareSymbolCoverage.RandomLemma

/-!
# Completing the partial Latin square

After the `3m` turns the unused pairs of unmarked labels form a `K₃`-divisible graph of large
minimum degree, so the theorem of Barber, Kühn, Lo, Osthus and Taylor completes the square.
-/

namespace LatinSquareSymbolCoverage

open Finset Filter

variable {n m : ℕ}

/-- A complete partial Latin square is a Latin square. -/
lemma exists_square_of_triples (S : Triples n)
    (hlatin : ∀ t ∈ S, ∀ t' ∈ S, ∀ i j : Fin 3, i ≠ j → t i = t' i → t j = t' j → t = t')
    (hfull : ∀ i j : Fin 3, i ≠ j → ∀ x y, ∃ t ∈ S, t i = x ∧ t j = y) :
    ∃ L : Square n, IsLatin L ∧ ∀ t ∈ S, L (t 0) (t 1) = t 2 := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  choose f hf h0 h1 using hfull 0 1 h01
  refine ⟨fun x y => f x y 2, ⟨fun x y y' e => ?_, fun y x x' e => ?_⟩, fun t ht => ?_⟩
  · have := hlatin _ (hf x y) _ (hf x y') 0 2 h02 (by rw [h0, h0]) e
    rw [← h1 x y, ← h1 x y', this]
  · have := hlatin _ (hf x y) _ (hf x' y) 1 2 h12 (by rw [h1, h1]) e
    rw [← h0 x y, ← h0 x' y, this]
  · have := hlatin _ (hf (t 0) (t 1)) t ht 0 1 h01 (h0 _ _) (h1 _ _)
    exact congrFun this 2

/-- Every state reached after processing the `m` marked labels of each class can be completed. -/
lemma exists_completion (hB : BarberKuhnLoOsthusTaylor) : ∃ n0 : ℕ, ∀ n m : ℕ, n0 + m ≤ n →
    300 * m ≤ n → ∀ (P : List (Turn n)) (T : Triples n), Inv P T → P.length ≤ 3 * m →
    (∀ p ∈ P, p.2.val < m) → (∀ (k : Fin 3) (v : Fin n), v.val < m → (k, v) ∈ P) →
    ∃ L : Square n, IsLatin L ∧ ∀ t ∈ T, L (t 0) (t 1) = t 2 := by
  obtain ⟨n0, h0⟩ := hB (1 / 100) (by norm_num)
  refine ⟨n0, fun n m hn hm P T h hlen hPm hall => ?_⟩
  have hmn : m ≤ n := by omega
  let emb : Fin (n - m) → Fin n := fun i => ⟨i.val + m, by omega⟩
  have hemb : Function.Injective emb := fun a b e => by
    have := congrArg Fin.val e
    simp only [emb] at this
    exact Fin.ext (by omega)
  have hembP : ∀ (k : Fin 3) i, (k, emb i) ∉ P := fun k i hP => by
    have := hPm _ hP
    simp only [emb] at this
    omega
  have hrange : ∀ y : Fin n, m ≤ y.val → ∃ i, emb i = y := fun y hy =>
    ⟨⟨y.val - m, by omega⟩, Fin.ext (by simp only [emb]; omega)⟩
  classical
  set E : Fin 3 → Finset (Fin (n - m) × Fin (n - m)) := fun k =>
    univ.filter fun e => Free T (k + 1) (k + 2) (emb e.1) (emb e.2) with hE
  -- every vertex of the leftover graph has the same degree in both directions
  have hdeg : ∀ (k j : Fin 3), j ≠ k → ∀ v : Fin (n - m),
      (univ.filter fun y => Free T k j (emb v) (emb y)).card + deg3 T k (emb v) = n := by
    intro k j hjk v
    set F := T.filter (fun t => t k = emb v) with hF
    have hinj : Set.InjOn (fun t : Fin 3 → Fin n => t j) F := by
      intro t ht t' ht' e
      obtain ⟨ht, h1⟩ := mem_filter.1 ht
      obtain ⟨ht', h2⟩ := mem_filter.1 ht'
      exact h.latin t ht t' ht' k j hjk.symm (h1.trans h2.symm) e
    -- exactly `m` of the triples through this label use a marked label of class `j`
    have hmarked : (F.filter fun t => (t j).val < m).card = m := by
      have himg : (F.filter fun t => (t j).val < m).image (fun t => t j)
          = univ.filter fun y : Fin n => y.val < m := by
        ext y
        simp only [mem_image, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨t, ⟨-, ht⟩, rfl⟩
          exact ht
        · intro hy
          obtain ⟨t, ht, e1, e2⟩ := h.full _ (hall j y hy) k hjk.symm (emb v)
          change t j = y at e1
          exact ⟨t, ⟨mem_filter.2 ⟨ht, e2⟩, e1 ▸ hy⟩, e1⟩
      have hc : (univ.filter fun y : Fin n => y.val < m).card = m := by
        have : (univ.filter fun y : Fin n => y.val < m)
            = (univ : Finset (Fin m)).map ⟨Fin.castLE hmn, Fin.castLE_injective hmn⟩ := by
          ext y
          simp only [mem_filter, mem_univ, true_and, Finset.mem_map, Function.Embedding.coeFn_mk]
          exact ⟨fun hy => ⟨⟨y.val, hy⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ => ha ▸ a.isLt⟩
        rw [this, card_map, card_univ, Fintype.card_fin]
      refine (card_image_of_injOn (hinj.mono (filter_subset _ _))).symm.trans ?_
      rw [himg]
      exact hc
    have hun : (univ.filter fun y => ¬Free T k j (emb v) (emb y)).map ⟨emb, hemb⟩
        = (F.filter fun t => ¬(t j).val < m).image fun t => t j := by
      ext y
      simp only [Finset.mem_map, mem_filter, mem_univ, true_and, mem_image, Function.Embedding.coeFn_mk,
        Free, not_forall, not_not, hF]
      constructor
      · rintro ⟨i, ⟨t, ht, e1, e2⟩, rfl⟩
        refine ⟨t, ⟨⟨ht, e1⟩, ?_⟩, e2⟩
        rw [e2]; simp only [emb]; omega
      · rintro ⟨t, ⟨⟨ht, e1⟩, hym⟩, rfl⟩
        obtain ⟨i, hi⟩ := hrange (t j) (by omega)
        exact ⟨i, ⟨t, ht, e1, hi.symm⟩, hi⟩
    have h1 := congrArg card hun
    rw [card_map, card_image_of_injOn (hinj.mono (filter_subset _ _))] at h1
    have h2 := card_filter_add_card_filter_not (s := F) (fun t => (t j).val < m)
    have h3 := card_filter_add_card_filter_not (s := (univ : Finset (Fin (n - m))))
      (fun y => Free T k j (emb v) (emb y))
    rw [card_univ, Fintype.card_fin] at h3
    change _ + F.card = n
    omega
  have hdeg3 : ∀ (k : Fin 3) v, deg3 T k (emb v) ≤ 3 * m := fun k v =>
    (deg3_le h (hembP k v)).trans hlen
  have hsymm : ∀ (i j : Fin 3) x y, Free T i j x y ↔ Free T j i y x := fun i j x y =>
    ⟨fun hf t ht ⟨a, b⟩ => hf t ht ⟨b, a⟩, fun hf t ht ⟨a, b⟩ => hf t ht ⟨b, a⟩⟩
  have hfwd : ∀ (k : Fin 3) v, (univ.filter fun y => (v, y) ∈ E (k + 2))
      = univ.filter fun y => Free T k (k + 1) (emb v) (emb y) := by
    intro k v
    refine filter_congr fun y _ => ?_
    simp only [hE, mem_filter, mem_univ, true_and, (fin3_add k).2.2.1, (fin3_add k).2.2.2]
  have hbwd : ∀ (k : Fin 3) v, (univ.filter fun y => (y, v) ∈ E (k + 1))
      = univ.filter fun y => Free T k (k + 2) (emb v) (emb y) := by
    intro k v
    refine filter_congr fun y _ => ?_
    simp only [hE, mem_filter, mem_univ, true_and, (fin3_add k).1, (fin3_add k).2.1]
    exact hsymm _ _ _ _
  have hdiv : Divisible E := by
    intro k v
    rw [hfwd, hbwd]
    have h1 := hdeg k (k + 1) (fin3_ne k).1 v
    have h2 := hdeg k (k + 2) (fin3_ne k).2.1 v
    omega
  have hmin : ∀ (k j : Fin 3), j ≠ k → ∀ v : Fin (n - m),
      (24 / 25 + 1 / 100) * ((n - m : ℕ) : ℝ)
        ≤ (univ.filter fun y => Free T k j (emb v) (emb y)).card := by
    intro k j hjk v
    have h1 := hdeg k j hjk v
    have h2 := hdeg3 k v
    have h3 : ((n - 3 * m : ℕ) : ℝ)
        ≤ (univ.filter fun y => Free T k j (emb v) (emb y)).card := by
      exact_mod_cast (by omega : n - 3 * m ≤
        (univ.filter fun y => Free T k j (emb v) (emb y)).card)
    refine le_trans ?_ h3
    have hm' : (300 : ℝ) * m ≤ n := by exact_mod_cast hm
    rw [Nat.cast_sub hmn, Nat.cast_sub (by omega : 3 * m ≤ n)]
    push_cast
    linarith
  obtain ⟨D, hD1, hD2⟩ := h0 (n - m) (by omega) E hdiv fun k v => by
    rw [hfwd, hbwd]
    exact ⟨hmin k (k + 1) (fin3_ne k).1 v, hmin k (k + 2) (fin3_ne k).2.1 v⟩
  set D' : Triples n := D.image fun t i => emb (t i) with hD'
  -- a triple of `D'` uses only unused pairs of unmarked labels
  have hD'free : ∀ t ∈ D', ∀ i j : Fin 3, i ≠ j → Free T i j (t i) (t j) := by
    intro t ht i j hij
    obtain ⟨d, hd, rfl⟩ := mem_image.1 ht
    have key : ∀ k : Fin 3, Free T (k + 1) (k + 2) (emb (d (k + 1))) (emb (d (k + 2))) :=
      fun k => (mem_filter.1 (hD1 d hd k)).2
    have h3 : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, (i = k + 1 ∧ j = k + 2) ∨
        (i = k + 2 ∧ j = k + 1) := by decide
    obtain ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h3 i j hij
    · exact key k
    · exact (hsymm _ _ _ _).1 (key k)
  have hlatin : ∀ t ∈ T ∪ D', ∀ t' ∈ T ∪ D', ∀ i j : Fin 3, i ≠ j → t i = t' i →
      t j = t' j → t = t' := by
    intro t ht t' ht' i j hij hi hj
    rcases mem_union.1 ht with ht | ht <;> rcases mem_union.1 ht' with ht' | ht'
    · exact h.latin t ht t' ht' i j hij hi hj
    · exact absurd ⟨hi, hj⟩ (hD'free t' ht' i j hij t ht)
    · exact absurd ⟨hi.symm, hj.symm⟩ (hD'free t ht i j hij t' ht')
    · obtain ⟨d, hd, rfl⟩ := mem_image.1 ht
      obtain ⟨d', hd', rfl⟩ := mem_image.1 ht'
      have ei : d i = d' i := hemb hi
      have ej : d j = d' j := hemb hj
      have h3 : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, (i = k + 1 ∧ j = k + 2) ∨
          (i = k + 2 ∧ j = k + 1) := by decide
      have : d = d' := by
        obtain ⟨k, hk⟩ := h3 i j hij
        have e1 : d (k + 1) = d' (k + 1) := by
          rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [ei, ej]
        have e2 : d (k + 2) = d' (k + 2) := by
          rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [ej, ei]
        exact (hD2 k _ (hD1 d hd k)).unique ⟨hd, rfl, rfl⟩ ⟨hd', e1.symm, e2.symm⟩
      rw [this]
  have hfull : ∀ i j : Fin 3, i ≠ j → ∀ x y, ∃ t ∈ T ∪ D', t i = x ∧ t j = y := by
    intro i j hij x y
    by_cases hx : x.val < m
    · obtain ⟨t, ht, h1⟩ := h.full _ (hall i x hx) j hij.symm y
      exact ⟨t, mem_union_left _ ht, h1⟩
    by_cases hy : y.val < m
    · obtain ⟨t, ht, h1, h2⟩ := h.full _ (hall j y hy) i hij x
      exact ⟨t, mem_union_left _ ht, h2, h1⟩
    by_cases hf : Free T i j x y
    swap
    · simp only [Free, not_forall, not_not] at hf
      obtain ⟨t, ht, h1⟩ := hf
      exact ⟨t, mem_union_left _ ht, h1⟩
    obtain ⟨a, rfl⟩ := hrange x (by omega)
    obtain ⟨b, rfl⟩ := hrange y (by omega)
    have h3 : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, (i = k + 1 ∧ j = k + 2) ∨
        (i = k + 2 ∧ j = k + 1) := by decide
    obtain ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h3 i j hij
    · obtain ⟨d, ⟨hd, e1, e2⟩, -⟩ := hD2 k (a, b) (mem_filter.2 ⟨mem_univ _, hf⟩)
      exact ⟨_, mem_union_right _ (mem_image_of_mem _ hd), congrArg emb e1, congrArg emb e2⟩
    · obtain ⟨d, ⟨hd, e1, e2⟩, -⟩ := hD2 k (b, a)
        (mem_filter.2 ⟨mem_univ _, (hsymm _ _ _ _).1 hf⟩)
      exact ⟨_, mem_union_right _ (mem_image_of_mem _ hd), congrArg emb e2, congrArg emb e1⟩
  obtain ⟨L, hL, hLt⟩ := exists_square_of_triples (T ∪ D') hlatin hfull
  exact ⟨L, hL, fun t ht => hLt t (mem_union_left _ ht)⟩

end LatinSquareSymbolCoverage
