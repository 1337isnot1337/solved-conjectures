import Conjectures.EdgeCriticalTreeTriples.Covers
import Conjectures.EdgeCriticalTreeTriples.Example
import Conjectures.EdgeCriticalTreeTriples.TriangleStability

/-!
# A linear excess for triangles as well
-/

namespace EdgeCriticalTreeTriples

open Finset

/-- The pattern of the graph example.  The labels `0, 1` form the clique `W`, the labels `2, …, 7`
the clique `Z`, and `8`, `9` stand for the two parts `A`, `B` of the bipartite graph. -/
def patternAdj (i j : Fin 10) : Bool :=
  i != j && ((i.val < 2 && (j.val < 2 || 8 ≤ j.val)) || (j.val < 2 && 8 ≤ i.val) ||
    (2 ≤ i.val && i.val ≤ 8 && 2 ≤ j.val && j.val ≤ 8) || (8 ≤ i.val && 8 ≤ j.val))

/-- The label of a vertex. -/
def label {a b : ℕ} : Fin 8 ⊕ (Fin a ⊕ Fin b) → Fin 10 :=
  Sum.elim (Fin.castLE (by norm_num)) (Sum.elim (fun _ => 8) fun _ => 9)

/-- A clique `W` of size two joined to the complete bipartite graph with parts `A`, `B` of sizes
`a`, `b`, and a clique `Z` of size six joined to `A` only. -/
def graphExample (a b : ℕ) : SimpleGraph (Fin 8 ⊕ (Fin a ⊕ Fin b)) where
  Adj x y := patternAdj (label x) (label y) = true
  symm := ⟨fun x y h => by
    have : ∀ i j, patternAdj i j = true → patternAdj j i = true := by decide
    exact this _ _ h⟩
  loopless := ⟨fun x h => by
    have : ∀ i, patternAdj i i = false := by decide
    rw [this] at h; exact Bool.false_ne_true h⟩

instance (a b : ℕ) : DecidableRel (graphExample a b).Adj := fun x y =>
  inferInstanceAs (Decidable (patternAdj (label x) (label y) = true))

variable {a b : ℕ}

lemma sum_label (w : Fin 10 → ℕ) : ∑ v : Fin 8 ⊕ (Fin a ⊕ Fin b), w (label v) =
    ∑ i : Fin 8, w (i.castLE (by norm_num)) + (a * w 8 + b * w 9) := by
  simp [label]

lemma label_small {x y : Fin 8 ⊕ (Fin a ⊕ Fin b)} (h : (label x).val < 8) (h' : label x = label y) :
    x = y := by
  rcases x with x | x | x <;> rcases y with y | y | y <;> simp [label] at h h' ⊢
  · exact h'
  · rw [Fin.ext_iff] at h'; simp at h'; omega
  · rw [Fin.ext_iff] at h'; simp at h'; omega

/-- The weights that rule out six disjoint link pairs at a vertex off `W`. -/
def pairWeight (c i : Fin 10) : ℕ :=
  if i.val < 2 then 2 else if i.val < 8 ∧ i ≠ c then 1 else 0

lemma six_pairs {x : Fin 8 ⊕ (Fin a ⊕ Fin b)} {p q : Fin 6 → Fin 8 ⊕ (Fin a ⊕ Fin b)}
    (hi : Function.Injective (Sum.elim p q)) (hx : ¬ (label x).val < 2)
    (hH : ∀ i, {x, p i, q i} ∈ (graphExample a b).cliqueFinset 3) : False := by
  have key : ∀ c i j : Fin 10, ¬ c.val < 2 → patternAdj c i = true → patternAdj c j = true →
      patternAdj i j = true → (if c.val < 8 then 1 else 2) ≤
        (if c.val < 8 then (if i.val < 8 ∧ i ≠ c then 1 else 0) else pairWeight c i) +
        (if c.val < 8 then (if j.val < 8 ∧ j ≠ c then 1 else 0) else pairWeight c j) := by
    decide +kernel
  have tot : ∀ c : Fin 10, ¬ c.val < 2 → ∑ i : Fin 8, (if c.val < 8 then
      (if 2 ≤ i.val ∧ (i.castLE (by norm_num) : Fin 10) ≠ c then 1 else 0) else
        pairWeight c (i.castLE (by norm_num))) < 6 * if c.val < 8 then 1 else 2 := by
    decide +kernel
  have key2 : ∀ c i : Fin 10, ¬ c.val < 2 → c.val < 8 → patternAdj c i = true → 2 ≤ i.val := by
    decide +kernel
  let w : Fin 10 → ℕ := fun i => if (label x).val < 8 then
    (if (2 ≤ i.val ∧ i.val < 8) ∧ i ≠ label x then 1 else 0) else pairWeight (label x) i
  have h1 : ∀ i, (if (label x).val < 8 then 1 else 2) ≤ w (label (p i)) + w (label (q i)) := by
    intro i
    obtain ⟨a1, a2, a3⟩ := mem_triangles.1 (hH i)
    have h := key _ _ _ hx a1 a2 a3
    by_cases hc : (label x).val < 8
    · have b1 := key2 _ _ hx hc a1
      have b2 := key2 _ _ hx hc a2
      simpa only [w, hc, b1, b2, true_and] using h
    · simpa only [w, hc, ↓reduceIte] using h
  have h2 := sum_weight_le hi fun v => w (label v)
  rw [sum_label] at h2
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr] at h2
  have h3 := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin 6))) => h1 i
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, sum_add_distrib] at h3
  have h4 : w 8 = 0 := by
    simp only [w, pairWeight]; split_ifs <;> simp_all
  have h5 : w 9 = 0 := by
    simp only [w, pairWeight]; split_ifs <;> simp_all
  have h6 := tot _ hx
  have h7 : ∑ i : Fin 8, w (i.castLE (by norm_num)) = ∑ i : Fin 8, (if (label x).val < 8 then
      (if 2 ≤ i.val ∧ (i.castLE (by norm_num) : Fin 10) ≠ label x then 1 else 0) else
        pairWeight (label x) (i.castLE (by norm_num))) := by
    refine sum_congr rfl fun i _ => ?_
    simp only [w, Fin.val_castLE, i.isLt, and_true]
  rw [h4, h5, h7] at h2
  omega

/-- The graph contains no copy of the triangle expansion of the double broom. -/
theorem graphExample_free (a b : ℕ) : (triangleExpansion doubleBroom).Free (graphExample a b) := by
  rw [← expansionFree_triangles_iff]
  refine ⟨isTripleSystem_triangles, fun hc => ?_⟩
  obtain ⟨x, x', m, p, q, p', q', hinj, h1, h2, h3⟩ := exists_config_of_containsExpansion hc
  have ne : ∀ i j, i ≠ j → Sum.elim (Sum.elim p q) (Sum.elim (Sum.elim p' q') ![x, x', m]) i ≠
    Sum.elim (Sum.elim p q) (Sum.elim (Sum.elim p' q') ![x, x', m]) j := fun i j => hinj.ne
  have hx : (label x).val < 2 := by
    by_contra h
    exact six_pairs (hinj.comp Sum.inl_injective) h h1
  have hx' : (label x').val < 2 := by
    by_contra h
    exact six_pairs ((hinj.comp Sum.inr_injective).comp Sum.inl_injective) h h2
  -- every vertex with a label below two is one of the two centres
  have hW : ∀ v, (label v).val < 2 → v = x ∨ v = x' := by
    intro v hv
    have hxx : x ≠ x' := ne (.inr (.inr 0)) (.inr (.inr 1)) (by simp)
    have hne : (label x).val ≠ (label x').val := fun h =>
      hxx (label_small (by omega) (Fin.ext h))
    by_cases h : (label v).val = (label x).val
    · exact .inl (label_small (by omega) (Fin.ext h))
    · exact .inr (label_small (by omega) (Fin.ext (by omega)))
  have hp : ¬ (label (p 0)).val < 2 := fun h => (hW _ h).elim
    (ne (.inl (.inl 0)) (.inr (.inr 0)) (by simp)) (ne (.inl (.inl 0)) (.inr (.inr 1)) (by simp))
  have hp' : ¬ (label (p' 0)).val < 2 := fun h => (hW _ h).elim
    (ne (.inr (.inl (.inl 0))) (.inr (.inr 0)) (by simp))
    (ne (.inr (.inl (.inl 0))) (.inr (.inr 1)) (by simp))
  have hm : ¬ (label m).val < 2 := fun h => (hW _ h).elim
    (ne (.inr (.inr 2)) (.inr (.inr 0)) (by simp)) (ne (.inr (.inr 2)) (.inr (.inr 1)) (by simp))
  obtain ⟨a1, -, -⟩ := mem_triangles.1 (h1 0)
  obtain ⟨b1, -, -⟩ := mem_triangles.1 (h2 0)
  obtain ⟨c1, c2, c3⟩ := mem_triangles.1 h3
  have key : ∀ i j, i.val < 2 → ¬ j.val < 2 → patternAdj i j = true → 8 ≤ j.val := by
    decide +kernel
  have key2 : ∀ i j k : Fin 10, 8 ≤ i.val → 8 ≤ j.val → patternAdj i j = true →
      patternAdj i k = true → patternAdj j k = true → k.val < 2 := by decide +kernel
  exact hm (key2 _ _ _ (key _ _ hx hp a1) (key _ _ hx' hp' b1) c1 c2 c3)

/-- The triangles of the example, counted from below. -/
theorem card_graphExample_ge (a b : ℕ) :
    2 * (a * b) + (a + b) + 15 * a + 20 ≤ #((graphExample a b).cliqueFinset 3) := by
  set H := (graphExample a b).cliqueFinset 3
  let e : Fin 8 → Fin 10 := Fin.castLE (by norm_num)
  let S₁ := {h ∈ H | (∃ i, .inr (.inl i) ∈ h) ∧ ∃ j, .inr (.inr j) ∈ h}
  let S₂ := {h ∈ H | (∃ i, .inr (.inl i) ∈ h) ∧ ∀ j, .inr (.inr j) ∉ h}
  let S₃ := {h ∈ H | (∀ i, .inr (.inl i) ∉ h) ∧ ∃ j, .inr (.inr j) ∈ h}
  let S₄ := {h ∈ H | (∀ i, .inr (.inl i) ∉ h) ∧ ∀ j, .inr (.inr j) ∉ h}
  let P₁ : Finset (Fin 8) := {i | patternAdj (e i) 8 = true ∧ patternAdj (e i) 9 = true}
  let P₂ : Finset (Fin 8 × Fin 8) := {p | p.1 < p.2 ∧ patternAdj (e p.1) (e p.2) = true ∧
    patternAdj (e p.1) 8 = true ∧ patternAdj (e p.2) 8 = true}
  let P₃ : Finset (Fin 8 × Fin 8) := {p | p.1 < p.2 ∧ patternAdj (e p.1) (e p.2) = true ∧
    patternAdj (e p.1) 9 = true ∧ patternAdj (e p.2) 9 = true}
  let P₄ : Finset (Fin 8 × Fin 8 × Fin 8) := {p | (p.1 < p.2.1 ∧ p.2.1 < p.2.2) ∧
    patternAdj (e p.1) (e p.2.1) = true ∧ patternAdj (e p.1) (e p.2.2) = true ∧
      patternAdj (e p.2.1) (e p.2.2) = true}
  have n1 : #P₁ = 2 := by decide +kernel
  have n2 : #P₂ = 16 := by decide +kernel
  have n3 : #P₃ = 1 := by decide +kernel
  have n4 : #P₄ = 20 := by decide +kernel
  have h89 : patternAdj 8 9 = true := by decide
  have c1 : 2 * (a * b) ≤ #S₁ := by
    have h1 : 2 * (a * b) = #(P₁ ×ˢ (univ : Finset (Fin a × Fin b))) := by
      rw [card_product, n1]; simp
    rw [h1]
    refine card_le_card_of_injOn (fun q => {.inl q.1, .inr (.inl q.2.1), .inr (.inr q.2.2)}) ?_ ?_
    · rintro ⟨w, i, j⟩ hq
      have hw := (mem_filter.1 (mem_product.1 hq).1).2
      exact mem_filter.2 ⟨mem_triangles.2 ⟨hw.1, hw.2, h89⟩, ⟨i, by simp⟩, j, by simp⟩
    · rintro ⟨w, i, j⟩ - ⟨w', i', j'⟩ - h
      simp only [Finset.ext_iff, mem_insert, mem_singleton] at h
      have a1 := (h (.inl w)).1 (.inl rfl)
      have a2 := (h (.inr (.inl i))).1 (.inr (.inl rfl))
      have a3 := (h (.inr (.inr j))).1 (.inr (.inr rfl))
      simp only [reduceCtorEq, or_false, false_or, Sum.inl.injEq, Sum.inr.injEq] at a1 a2 a3
      rw [a1, a2, a3]
  have hinj : ∀ (i j i' j' : Fin 8) (y y' : Fin a ⊕ Fin b), i < j → i' < j' →
      ({.inl i, .inl j, .inr y} : Finset (Fin 8 ⊕ (Fin a ⊕ Fin b))) = {.inl i', .inl j', .inr y'} →
      i = i' ∧ j = j' ∧ y = y' := by
    intro i j i' j' y y' hij hij' h
    simp only [Finset.ext_iff, mem_insert, mem_singleton] at h
    have a1 := (h (.inl i)).1 (.inl rfl)
    have a2 := (h (.inl j)).1 (.inr (.inl rfl))
    have a3 := (h (.inr y)).1 (.inr (.inr rfl))
    simp only [reduceCtorEq, or_false, false_or, Sum.inl.injEq, Sum.inr.injEq] at a1 a2 a3
    exact ⟨by omega, by omega, a3⟩
  have c2 : 16 * a ≤ #S₂ := by
    have h1 : 16 * a = #(P₂ ×ˢ (univ : Finset (Fin a))) := by rw [card_product, n2]; simp
    rw [h1]
    refine card_le_card_of_injOn (fun q => {.inl q.1.1, .inl q.1.2, .inr (.inl q.2)}) ?_ ?_
    · rintro ⟨⟨i, j⟩, y⟩ hq
      have hw := (mem_filter.1 (mem_product.1 hq).1).2
      exact mem_filter.2 ⟨mem_triangles.2 hw.2, ⟨y, by simp⟩, by simp⟩
    · rintro ⟨⟨i, j⟩, y⟩ hq ⟨⟨i', j'⟩, y'⟩ hq' h
      obtain ⟨h1, h2, h3⟩ := hinj _ _ _ _ _ _ (mem_filter.1 (mem_product.1 hq).1).2.1
        (mem_filter.1 (mem_product.1 hq').1).2.1 h
      exact Prod.ext (Prod.ext h1 h2) (Sum.inl_injective h3)
  have c3 : b ≤ #S₃ := by
    have h1 : b = #(P₃ ×ˢ (univ : Finset (Fin b))) := by rw [card_product, n3]; simp
    refine h1.le.trans ?_
    refine card_le_card_of_injOn (fun q => {.inl q.1.1, .inl q.1.2, .inr (.inr q.2)}) ?_ ?_
    · rintro ⟨⟨i, j⟩, y⟩ hq
      have hw := (mem_filter.1 (mem_product.1 hq).1).2
      exact mem_filter.2 ⟨mem_triangles.2 hw.2, by simp, ⟨y, by simp⟩⟩
    · rintro ⟨⟨i, j⟩, y⟩ hq ⟨⟨i', j'⟩, y'⟩ hq' h
      obtain ⟨h1, h2, h3⟩ := hinj _ _ _ _ _ _ (mem_filter.1 (mem_product.1 hq).1).2.1
        (mem_filter.1 (mem_product.1 hq').1).2.1 h
      exact Prod.ext (Prod.ext h1 h2) (Sum.inr_injective h3)
  have c4 : 20 ≤ #S₄ := by
    rw [← n4]
    refine card_le_card_of_injOn (fun q => {.inl q.1, .inl q.2.1, .inl q.2.2}) ?_ ?_
    · rintro ⟨i, j, k⟩ hq
      have hw := (mem_filter.1 hq).2
      exact mem_filter.2 ⟨mem_triangles.2 hw.2, by simp, by simp⟩
    · rintro ⟨i, j, k⟩ hq ⟨i', j', k'⟩ hq' h
      have o1 := (mem_filter.1 hq).2.1
      have o2 := (mem_filter.1 hq').2.1
      simp only [Finset.ext_iff, mem_insert, mem_singleton] at h
      have a1 := (h (.inl i)).1 (.inl rfl)
      have a2 := (h (.inl j)).1 (.inr (.inl rfl))
      have a3 := (h (.inl k)).1 (.inr (.inr rfl))
      simp only [Sum.inl.injEq] at a1 a2 a3 o1 o2
      simp only [Prod.mk.injEq]
      omega
  have d1 : Disjoint S₁ S₂ := disjoint_left.2 fun h h1 h2 => by
    obtain ⟨-, -, j, hj⟩ := mem_filter.1 h1
    exact (mem_filter.1 h2).2.2 j hj
  have d2 : Disjoint S₃ S₄ := disjoint_left.2 fun h h1 h2 => by
    obtain ⟨-, -, j, hj⟩ := mem_filter.1 h1
    exact (mem_filter.1 h2).2.2 j hj
  have d3 : Disjoint (S₁ ∪ S₂) (S₃ ∪ S₄) := disjoint_left.2 fun h h1 h2 => by
    have e1 : ∃ i, Sum.inr (.inl i) ∈ h := (mem_union.1 h1).elim (fun h => (mem_filter.1 h).2.1)
      fun h => (mem_filter.1 h).2.1
    have e2 : ∀ i, Sum.inr (.inl i) ∉ h := (mem_union.1 h2).elim (fun h => (mem_filter.1 h).2.1)
      fun h => (mem_filter.1 h).2.1
    exact e1.elim e2
  have hsub : (S₁ ∪ S₂) ∪ (S₃ ∪ S₄) ⊆ H := by
    simp only [union_subset_iff]
    exact ⟨⟨filter_subset _ _, filter_subset _ _⟩, filter_subset _ _, filter_subset _ _⟩
  have := card_le_card hsub
  rw [card_union_of_disjoint d3, card_union_of_disjoint d1, card_union_of_disjoint d2] at this
  omega

lemma mul_half_sub (s : ℕ) : s / 2 * (s - s / 2) = s ^ 2 / 4 := by
  rcases Nat.even_or_odd' s with ⟨c, rfl | rfl⟩
  · rw [show 2 * c / 2 = c by omega, show 2 * c - c = c by omega,
      show (2 * c) ^ 2 = 4 * (c * c) by ring]
    omega
  · rw [show (2 * c + 1) / 2 = c by omega, show 2 * c + 1 - c = c + 1 by omega,
      show (2 * c + 1) ^ 2 = 4 * (c * (c + 1)) + 1 by ring]
    omega

/-- The traces on `W ∪ Z` of the triangles with `s` vertices in `A` and `r` vertices in `B`. -/
def traces (s r : ℕ) : Finset (Finset (Fin 8)) :=
  {e | #e + s + r = 3 ∧
    (∀ i ∈ e, ∀ j ∈ e, i ≠ j → patternAdj (i.castLE (by norm_num)) (j.castLE (by norm_num)) = true) ∧
    (s ≠ 0 → ∀ i ∈ e, patternAdj (i.castLE (by norm_num)) 8 = true) ∧
      (r ≠ 0 → ∀ i ∈ e, patternAdj (i.castLE (by norm_num)) 9 = true)}

/-- The exact number of triangles of the example. -/
theorem card_graphExample (a b : ℕ) :
    #((graphExample a b).cliqueFinset 3) = 2 * (a * b) + (a + b) + 15 * a + 20 := by
  refine le_antisymm ?_ (card_graphExample_ge a b)
  have n1 : #(traces 1 1) = 2 := by decide +kernel
  have n2 : #(traces 1 0) = 16 := by decide +kernel
  have n3 : #(traces 0 1) = 1 := by decide +kernel
  have n4 : #(traces 0 0) = 20 := by decide +kernel
  have h88 : patternAdj 8 8 = false := by decide
  have h99 : patternAdj 9 9 = false := by decide
  have h := card_triangles_le (graphExample a b)
    (fun i j h => Bool.false_ne_true (h88.symm.trans h))
    (fun i j h => Bool.false_ne_true (h99.symm.trans h)) traces (fun h hh => by
      obtain ⟨h1, h2⟩ := SimpleGraph.mem_cliqueFinset_iff.1 hh
      have h3 := card_toLeft_add_card_toRight (u := h)
      have h4 := card_toLeft_add_card_toRight (u := h.toRight)
      refine mem_filter.2 ⟨mem_univ _, by omega, fun i hi j hj hij => ?_, fun hs i hi => ?_,
        fun hr i hi => ?_⟩
      · exact h1 (mem_toLeft.1 hi) (mem_toLeft.1 hj) (by simpa using hij)
      · obtain ⟨j, hj⟩ := card_pos.1 (Nat.pos_of_ne_zero hs)
        exact h1 (mem_toLeft.1 hi) (mem_toRight.1 (mem_toLeft.1 hj)) (by simp)
      · obtain ⟨j, hj⟩ := card_pos.1 (Nat.pos_of_ne_zero hr)
        exact h1 (mem_toLeft.1 hi) (mem_toRight.1 (mem_toRight.1 hj)) (by simp))
  rw [n1, n2, n3, n4] at h
  omega

/-- The example with balanced parts has the number of triangles given in the text. -/
theorem card_graphExample_balanced (n : ℕ) :
    #((graphExample ((n - 8) / 2) (n - 8 - (n - 8) / 2)).cliqueFinset 3) =
      2 * ((n - 8) ^ 2 / 4) + (n - 8) + 15 * ((n - 8) / 2) + 20 := by
  rw [card_graphExample, mul_half_sub]
  omega

/-- **The graph lower bound for the double broom**, valid for all `n ≥ 8`. -/
theorem exTriangles_doubleBroom_lower (n : ℕ) (hn : 8 ≤ n) :
    2 * ((n - 8) ^ 2 / 4) + (n - 8) + 15 * ((n - 8) / 2) + 20 ≤ exTriangles n doubleBroom := by
  have h1 := card_le_exTriangles _ (graphExample_free ((n - 8) / 2) (n - 8 - (n - 8) / 2))
  rwa [card_graphExample_balanced, Fintype.card_sum, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_fin, Fintype.card_fin,
    show 8 + ((n - 8) / 2 + (n - 8 - (n - 8) / 2)) = n by omega] at h1

/-- The excess of the example over the cover construction is `15 ⌊(n - 8) / 2⌋ - 6 n + 44`. -/
theorem graphExample_excess (n : ℕ) (hn : 8 ≤ n) :
    2 * ((n - 8) ^ 2 / 4) + (n - 8) + 15 * ((n - 8) / 2) + 20 + 6 * n =
      coverTriangles n 2 + 15 * ((n - 8) / 2) + 44 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [coverTriangles, mul_half_sub, show m + 8 - 8 = m by omega, show m + 8 - 2 = m + 6 by omega,
    show (m + 6) ^ 2 = m ^ 2 + 4 * (3 * m + 9) by ring, Nat.add_mul_div_left _ _ (by norm_num),
    show Nat.choose 2 2 = 1 from rfl, show Nat.choose 2 3 = 0 from rfl]
  omega

/-- **Both errors can have linear order for the same tree.** For the double broom both extremal
numbers exceed the size of the usual cover construction by a linear amount. -/
theorem linear_excess_doubleBroom (n : ℕ) (hn : 21 ≤ n) :
    coverTriples n 2 + 3 * (n - 20) ≤ exTriples n doubleBroom ∧
      2 * coverTriangles n 2 + 3 * n ≤ 2 * exTriangles n doubleBroom + 47 := by
  refine ⟨exTriples_doubleBroom_lower n hn, ?_⟩
  have h1 := exTriangles_doubleBroom_lower n (by omega)
  have h2 := graphExample_excess n (by omega)
  omega

/-- **The case `t = 0`.** For a single edge, where `τ = σ = 1`, the statement of
`triangle_stability` with `t = 0` fails, already for empty graphs. -/
theorem triangle_stability_zero_false :
    (⊤ : SimpleGraph (Fin 2)).IsTree ∧ (⊤ : SimpleGraph (Fin 2)).vertexCoverNum = 1 ∧
      crosscutNum (⊤ : SimpleGraph (Fin 2)) = 1 ∧
      ∀ (δ : ℝ) (n : ℕ), 0 < δ → 0 < n →
        (triangleExpansion (⊤ : SimpleGraph (Fin 2))).Free (⊥ : SimpleGraph (Fin n)) ∧
        (0 / 4 - δ) * (n : ℝ) ^ 2 ≤ #((⊥ : SimpleGraph (Fin n)).cliqueFinset 3) ∧
        ∀ W : Finset (Fin n), (1 / 8 : ℝ) * (n : ℝ) ^ 2 <
          |(#(away (⊥ : SimpleGraph (Fin n)) W).edgeFinset : ℝ) - (n : ℝ) ^ 2 / 4| := by
  have hσ : crosscutNum (⊤ : SimpleGraph (Fin 2)) ≤ 1 := by
    refine (crosscutNum_le (I := {0}) (by simp)).trans ?_
    have h : ((⊤ : SimpleGraph (Fin 2)).induce ({0} : Set (Fin 2))ᶜ).edgeSet = ∅ := by
      ext e
      induction e with
      | _ x y =>
        obtain ⟨x, hx⟩ := x
        obtain ⟨y, hy⟩ := y
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hx hy
        simp; omega
    rw [h]; simp
  have hτ : 1 ≤ (⊤ : SimpleGraph (Fin 2)).vertexCoverNum := by
    obtain ⟨s, hs, hc⟩ := (⊤ : SimpleGraph (Fin 2)).vertexCoverNum_exists
    rw [← hs, Set.one_le_encard_iff_nonempty]
    rcases hc (show (⊤ : SimpleGraph (Fin 2)).Adj 0 1 by simp) with h | h <;> exact ⟨_, h⟩
  have hle := vertexCoverNum_le_crosscutNum (⊤ : SimpleGraph (Fin 2))
  refine ⟨?_, le_antisymm (hle.trans hσ) hτ, le_antisymm hσ (hτ.trans hle), fun δ n hδ hn =>
    ⟨?_, ?_, fun W => ?_⟩⟩
  · rw [SimpleGraph.isTree_iff_connected_and_card]
    exact ⟨SimpleGraph.connected_top, by simp only [Nat.card_eq_fintype_card]; decide⟩
  · rintro ⟨f, hf⟩
    have h : (triangleExpansion (⊤ : SimpleGraph (Fin 2))).Adj (.inl 0) (.inl 1) := by
      change (⊤ : SimpleGraph (Fin 2)).Adj 0 1; simp
    exact f.map_rel h
  · have h1 : (0 : ℝ) ≤ δ * (n : ℝ) ^ 2 := by positivity
    have h2 : (0 : ℝ) ≤ #((⊥ : SimpleGraph (Fin n)).cliqueFinset 3) := by positivity
    linarith
  · have h1 : #(away (⊥ : SimpleGraph (Fin n)) W).edgeFinset = 0 := by
      rw [card_eq_zero, SimpleGraph.edgeFinset_eq_empty]
      ext x y; simp [away]
    have h2 : (0 : ℝ) < (n : ℝ) ^ 2 := by positivity
    rw [h1, Nat.cast_zero, zero_sub, abs_neg, abs_of_pos (by positivity)]
    linarith

end EdgeCriticalTreeTriples
