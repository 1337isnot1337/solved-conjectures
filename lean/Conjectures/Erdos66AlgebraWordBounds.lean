module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/AlgebraWordBounds.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66AlgebraWordMarked

/-!
Section 4.2. Bounds for the full tree of planar pairs, including an arbitrary
fixed pair of label words, the mass of repetitions, and the number of label
pairs seen at one level.
-/

@[expose] public section

namespace Erdos66.Plane

open Remote Finset WordTree

variable {m : Fin 16 → ℕ} {F : Type*} [Field F] [DecidableEq F] [Fintype F]
    {A : Atlas m F} {f : Shifts F} {t : ℕ} {ε : ℝ}

namespace WordTree

theorem product_sizes (m : Fin 16 → ℕ) (a : ℝ) :
    ∏ i, (a * m i) = a ^ 16 * ((∏ i, m i : ℕ) : ℝ) := by
  rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, Nat.cast_prod]

theorem rows_lower (hA : ∀ i, (A i).Good ε) (i : Fin 16) (h : ℕ)
    (hh : h < m i) (s : F × F) :
    (1 - ε) * m i ≤ ((allRows A i h s).card : ℝ) := by
  unfold allRows
  linarith [(abs_le.mp ((hA i).flat h hh s)).1]

theorem rows_upper (hA : ∀ i, (A i).Good ε) (i : Fin 16) (h : ℕ)
    (hh : h < m i) (s : F × F) :
    ((allRows A i h s).card : ℝ) ≤ (1 + ε) * m i := by
  unfold allRows
  linarith [(abs_le.mp ((hA i).flat h hh s)).2]

namespace Process

variable (P : Process m F)

theorem pair_card (A : Atlas m F) :
    (wordPairs A P.f P.t P.N).card = (P.nodes (allRows A) 16).card := by
  rw [← P.image_all A, card_image_of_injective _ (pair_inj _ _ _)]

theorem lower (hA : ∀ i, (A i).Good ε) (h1 : ε ≤ 1) :
    (1 - ε) ^ 16 * ((∏ i, m i : ℕ) : ℝ) ≤ ((wordPairs A P.f P.t P.N).card : ℝ) := by
  have h := P.nodes_lower (valid_all A) (a := fun i ↦ (1 - ε) * m i)
    (fun _ ↦ mul_nonneg (sub_nonneg.mpr h1) (Nat.cast_nonneg _))
    (rows_lower hA) (le_refl 16)
  rwa [levels_full, product_sizes, ← P.pair_card] at h

theorem upper (hA : ∀ i, (A i).Good ε) (h0 : 0 ≤ ε) :
    ((wordPairs A P.f P.t P.N).card : ℝ) ≤ (1 + ε) ^ 16 * ((∏ i, m i : ℕ) : ℝ) := by
  have h := P.nodes_upper (valid_all A) (b := fun i ↦ (1 + ε) * m i)
    (fun _ ↦ by positivity) (rows_upper hA) (le_refl 16)
  rwa [levels_full, product_sizes, ← P.pair_card] at h

theorem weight (hA : ∀ i, (A i).Good ε) (b : Letters) :
    ((wordPairs A P.f P.t P.N).filter fun w ↦ codes A P.f w = b).card ≤ 2 ^ 16 := by
  have h := P.nodes_upper (valid_fixed A b) (b := fun _ ↦ 2) (fun _ ↦ by norm_num)
    (fun i j hj s ↦ by exact_mod_cast (hA i).weight j hj s (b.1 i, b.2 i)) (le_refl 16)
  rw [levels_full, prod_const, card_univ, Fintype.card_fin] at h
  rw [← P.image_fixed A, card_image_of_injective _ (pair_inj _ _ _)]
  exact_mod_cast h

theorem marked (hA : ∀ i, (A i).Good ε) (h0 : 0 ≤ ε) (i : Fin 16) :
    ((P.nodes (markedRows A i) 16).card : ℝ) ≤
      ε * ((1 + ε) ^ 16 * ((∏ j, m j : ℕ) : ℝ)) := by
  let b (j : Fin 16) := (if j = i then ε else 1) * ((1 + ε) * m j)
  have hb (j : Fin 16) : 0 ≤ b j := by
    unfold b
    split <;> positivity
  have hu (j : Fin 16) (h : ℕ) (hh : h < m j) (s : F × F) :
      ((markedRows A i j h s).card : ℝ) ≤ b j := by
    by_cases hji : j = i
    · subst j
      simp only [markedRows, b, ite_true]
      refine ((hA i).mass h hh s).trans ?_
      exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (Nat.cast_nonneg _)
        (le_add_of_nonneg_right h0)) h0
    · simp only [markedRows, b, hji, ite_false, one_mul]
      exact rows_upper hA _ _ hh _
  have h := P.nodes_upper (valid_marked A i) hb hu (le_refl 16)
  unfold b at h
  rw [levels_full, prod_mul_distrib, product_sizes] at h
  simpa only [prod_ite_eq', mem_univ, ite_true] using h

theorem mass (hA : ∀ i, (A i).Good ε) (h0 : 0 ≤ ε) :
    ((repeatedPairs A P.f P.t P.N).card : ℝ) ≤
      16 * ε * (1 + ε) ^ 16 * ((∏ i, m i : ℕ) : ℝ) := by
  have hc := (card_le_card (P.cover_repeated A)).trans card_biUnion_le
  refine le_trans (Nat.cast_le.mpr hc) ?_
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _ : Fin 16, ε * ((1 + ε) ^ 16 * ((∏ j, m j : ℕ) : ℝ)) := by
      apply sum_le_sum
      intro i _
      exact (Nat.cast_le.mpr card_image_le).trans (P.marked hA h0 i)
    _ = _ := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
      ring

theorem letters (hA : ∀ i, (A i).Good ε) (h1 : ε ≤ 1) (i : Fin 16) :
    ((wordPairs A P.f P.t P.N).image (fun w ↦ pairLetters A P.f w i)).card ≤
      ∏ j ∈ Iic i, 2 * m j := by
  have hu (j : Fin 16) (h : ℕ) (hh : h < m j) (s : F × F) :
      ((allRows A j h s).card : ℝ) ≤ 2 * m j :=
    (rows_upper hA j h hh s).trans (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _))
  have h := P.nodes_upper (valid_all A) (b := fun j ↦ 2 * m j) (fun _ ↦ by positivity) hu
    (show i.val + 1 ≤ 16 from i.isLt)
  rw [levels_le] at h
  refine (P.letters_card A i).trans ?_
  exact_mod_cast h

end Process

def run (hf : PrefixShift f) (ht : t < ∏ i, m i) (N : Planes F) : Process m F :=
  ⟨f, t, N, ht, hf, ((idxCode m).symm ⟨t, ht⟩, 0)⟩

end WordTree

theorem wordPairs_lower (hA : ∀ i, (A i).Good ε) (hf : PrefixShift f) (h1 : ε ≤ 1)
    (ht : t < ∏ i, m i) (N : Planes F) :
    (1 - ε) ^ 16 * ((∏ i, m i : ℕ) : ℝ) ≤ ((wordPairs A f t N).card : ℝ) :=
  (WordTree.run hf ht N).lower hA h1

theorem wordPairs_upper (hA : ∀ i, (A i).Good ε) (hf : PrefixShift f) (h0 : 0 ≤ ε)
    (ht : t < ∏ i, m i) (N : Planes F) :
    ((wordPairs A f t N).card : ℝ) ≤ (1 + ε) ^ 16 * ((∏ i, m i : ℕ) : ℝ) :=
  (WordTree.run hf ht N).upper hA h0

theorem wordPairs_weight (hA : ∀ i, (A i).Good ε) (hf : PrefixShift f)
    (ht : t < ∏ i, m i) (N : Planes F) (b : Letters) :
    ((wordPairs A f t N).filter fun w ↦ codes A f w = b).card ≤ 2 ^ 16 :=
  (WordTree.run hf ht N).weight hA b

theorem repeatedPairs_card (hA : ∀ i, (A i).Good ε) (hf : PrefixShift f) (h0 : 0 ≤ ε)
    (ht : t < ∏ i, m i) (N : Planes F) :
    ((repeatedPairs A f t N).card : ℝ) ≤
      16 * ε * (1 + ε) ^ 16 * ((∏ i, m i : ℕ) : ℝ) := (WordTree.run hf ht N).mass hA h0

theorem pairLetters_card (hA : ∀ i, (A i).Good ε) (hf : PrefixShift f) (h1 : ε ≤ 1)
    (ht : t < ∏ i, m i) (N : Planes F) (i : Fin 16) :
    ((wordPairs A f t N).image (fun w ↦ pairLetters A f w i)).card ≤
      ∏ j ∈ Iic i, 2 * m j := (WordTree.run hf ht N).letters hA h1 i

end Erdos66.Plane
