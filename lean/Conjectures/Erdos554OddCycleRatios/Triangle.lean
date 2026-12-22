import Conjectures.Erdos554OddCycleRatios.Defs
import Conjectures.Erdos554OddCycleRatios.Guess
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The triangle lower bound

The random choice of blocks in Section 4 is replaced by a colouring of all blocks with `2H` colours
for which few bad pairs have the same colour (`exists_split`), followed by averaging over colours.
-/

namespace Erdos554OddCycleRatios

open Finset

set_option linter.unusedSectionVars false

section Count

variable {C : Type} [DecidableEq C]

lemma card_small_subsets (X : Finset C) (K m : ℕ) (hK : 2 ≤ K) (hX : #X ≤ K) :
    #{s ∈ X.powerset | #s < m} ≤ K ^ m := by
  have h1 : ({s ∈ X.powerset | #s < m} : Finset (Finset C)) ⊆
      (range m).biUnion fun a => powersetCard a X := by
    intro s hs
    simp only [mem_filter, mem_powerset] at hs
    simp only [mem_biUnion, mem_range, mem_powersetCard]
    exact ⟨#s, hs.2, hs.1, rfl⟩
  refine (card_le_card h1).trans (card_biUnion_le.trans ?_)
  have h2 : ∀ a ∈ range m, #(powersetCard a X) ≤ K ^ a := by
    intro a _
    rw [card_powersetCard]
    exact (Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_left hX _)
  exact (Finset.sum_le_sum h2).trans (Nat.geomSum_lt hK (by simp)).le

lemma card_medium_subsets (W : Finset C) (B t : ℕ) (hB : 1 ≤ B) (hW : #W ≤ B * t) :
    #{s ∈ W.powerset | #s ≤ t} ≤ (3 * B) ^ t := by
  have hB0 : (0 : ℝ) < B := by exact_mod_cast hB
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have h1 := Finset.sum_pow_mul_eq_add_pow (1 / (B : ℝ)) 1 W
  simp only [one_pow, mul_one] at h1
  have h2 : (#{s ∈ W.powerset | #s ≤ t} : ℝ) * (1 / (B : ℝ)) ^ t ≤ (1 / (B : ℝ) + 1) ^ #W := by
    rw [← h1, ← nsmul_eq_mul, ← Finset.sum_const]
    calc _ ≤ ∑ s ∈ W.powerset with #s ≤ t, (1 / (B : ℝ)) ^ #s := by
          apply Finset.sum_le_sum
          intro s hs
          exact pow_le_pow_of_le_one (by positivity) ((div_le_one hB0).mpr hB1)
            (mem_filter.mp hs).2
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun _ _ _ => by positivity
  have h3 : (1 / (B : ℝ) + 1) ^ #W ≤ 3 ^ t := by
    calc (1 / (B : ℝ) + 1) ^ #W ≤ (Real.exp (1 / B)) ^ #W := by
          gcongr; exact Real.add_one_le_exp _
      _ ≤ (Real.exp (1 / B)) ^ (B * t) :=
          pow_le_pow_right₀ (Real.one_le_exp (by positivity)) hW
      _ = (Real.exp 1) ^ t := by
          rw [pow_mul, ← Real.exp_nat_mul]; congr 2; field_simp
      _ ≤ 3 ^ t := by
          gcongr
          have := Real.exp_one_lt_d9
          linarith
  have h4 := h2.trans h3
  rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_iff₀ (by positivity), ← mul_pow] at h4
  exact_mod_cast h4

/-- The number of blocks which are too close to `S`, or do not have enough heavy times. -/
lemma card_bad_blocks {t j B d₀ K : ℕ} (hj : 1 ≤ j) (hB : 1 ≤ B) (hK : 2 ≤ K)
    (hjK : j ≤ K) (U S : Finset C) (hU : #U ≤ K) (hS : S ⊆ U) (hSt : #S = t) (τ : C → ℕ)
    (hτ : ∀ i ∈ U \ S, τ i < j) (hcls : ∀ a < j, #(cls τ (U \ S) a) = t)
    (h1 : K ^ (2 * d₀) ≤ 2 ^ t) (h2 : K ^ (B + j * B) ≤ 2 ^ t) (ht : 1 ≤ t) :
    #{T ∈ powersetCard t U | #(T \ S) < d₀ ∨ nheavy τ (T \ S) j B < B} ≤ (12 * B) ^ t := by
  rw [filter_or]
  refine (card_union_le _ _).trans ?_
  have hc1 : #{T ∈ powersetCard t U | #(T \ S) < d₀} ≤ 2 ^ t := by
    refine le_trans ?_ h1
    have hsub : ({T ∈ powersetCard t U | #(T \ S) < d₀} : Finset (Finset C)) ⊆
        (({s ∈ U.powerset | #s < d₀} : Finset (Finset C)) ×ˢ
          ({s ∈ U.powerset | #s < d₀} : Finset (Finset C))).image
            fun p => (S \ p.1) ∪ p.2 := by
      intro T hT
      simp only [mem_filter, mem_powersetCard] at hT
      obtain ⟨⟨hTU, hTt⟩, hd⟩ := hT
      simp only [mem_image, mem_product, mem_filter, mem_powerset, Prod.exists]
      refine ⟨S \ T, T \ S, ⟨⟨sdiff_subset.trans hS, ?_⟩, sdiff_subset.trans hTU, hd⟩, ?_⟩
      · rw [card_sdiff_comm (hSt.trans hTt.symm)]; exact hd
      · ext x
        simp only [mem_union, mem_sdiff]
        tauto
    refine (card_le_card hsub).trans (card_image_le.trans ?_)
    rw [card_product, two_mul, pow_add]
    exact Nat.mul_le_mul (card_small_subsets U K d₀ hK hU) (card_small_subsets U K d₀ hK hU)
  have hc2 : #{T ∈ powersetCard t U | nheavy τ (T \ S) j B < B} ≤ 2 ^ t * (3 * B) ^ t := by
    let W : Finset ℕ → Finset C := fun E => S ∪ {i ∈ U \ S | τ i ∈ E}
    have hsub : ({T ∈ powersetCard t U | nheavy τ (T \ S) j B < B} : Finset (Finset C)) ⊆
        ({E ∈ (range j).powerset | #E < B} : Finset (Finset ℕ)).biUnion fun E =>
          (({s ∈ (W E).powerset | #s ≤ t} : Finset (Finset C)) ×ˢ
            ({s ∈ U.powerset | #s < j * B} : Finset (Finset C))).image fun p => p.1 ∪ p.2 := by
      intro T hT
      simp only [mem_filter, mem_powersetCard] at hT
      obtain ⟨⟨hTU, hTt⟩, hd⟩ := hT
      set E : Finset ℕ := {a ∈ range j | B ≤ #(cls τ (T \ S) a)} with hE
      simp only [mem_biUnion, mem_image, mem_product, mem_filter, mem_powerset, Prod.exists]
      refine ⟨E, ⟨filter_subset _ _, hd⟩, {i ∈ T | i ∈ W E}, {i ∈ T | i ∉ W E},
        ⟨⟨fun i hi => (mem_filter.mp hi).2, (card_filter_le _ _).trans hTt.le⟩,
          (filter_subset _ _).trans hTU, ?_⟩, filter_union_filter_not_eq _ _⟩
      have hs2 : ({i ∈ T | i ∉ W E} : Finset C) ⊆
          (range j \ E).biUnion fun a => cls τ (T \ S) a := by
        intro i hi
        simp only [W, mem_filter, mem_union, mem_sdiff, not_or, not_and] at hi
        obtain ⟨hiT, hiS, hiE⟩ := hi
        have hiU : i ∈ U \ S := mem_sdiff.mpr ⟨hTU hiT, hiS⟩
        simp only [mem_biUnion, mem_sdiff, cls, mem_filter]
        exact ⟨τ i, ⟨mem_range.mpr (hτ i hiU), hiE ⟨hTU hiT, hiS⟩⟩, ⟨hiT, hiS⟩, rfl⟩
      have hs3 : ∀ a ∈ range j \ E, #(cls τ (T \ S) a) ≤ B - 1 := by
        intro a ha
        rw [mem_sdiff, hE, mem_filter] at ha
        have : ¬ B ≤ #(cls τ (T \ S) a) := fun h => ha.2 ⟨ha.1, h⟩
        omega
      have hs4 := (card_le_card hs2).trans (card_biUnion_le_card_mul _ _ _ hs3)
      have hs5 : #(range j \ E) ≤ j := (card_le_card sdiff_subset).trans (card_range j).le
      calc _ ≤ #(range j \ E) * (B - 1) := hs4
        _ ≤ j * (B - 1) := Nat.mul_le_mul_right _ hs5
        _ < j * B := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    refine (card_le_card hsub).trans ((card_biUnion_le_card_mul _ _ ((3 * B) ^ t * K ^ (j * B))
      ?_).trans ?_)
    · intro E hE
      rw [mem_filter, mem_powerset] at hE
      refine card_image_le.trans ?_
      rw [card_product]
      refine Nat.mul_le_mul (card_medium_subsets _ _ _ hB ?_) (card_small_subsets U K _ hK hU)
      have e1 : ({i ∈ U \ S | τ i ∈ E} : Finset C) ⊆ E.biUnion fun a => cls τ (U \ S) a := by
        intro i hi
        rw [mem_filter] at hi
        simp only [mem_biUnion, cls, mem_filter]
        exact ⟨τ i, hi.2, hi.1, rfl⟩
      have e2 := (card_le_card e1).trans (card_biUnion_le_card_mul _ _ t
        fun a ha => (hcls a (mem_range.mp (hE.1 ha))).le)
      have e3 : #E * t ≤ (B - 1) * t := Nat.mul_le_mul_right _ (by omega)
      have e4 : (B - 1) * t + t = B * t := by
        obtain ⟨b, rfl⟩ : ∃ b, B = b + 1 := ⟨B - 1, by omega⟩
        simp; ring
      have e5 := card_union_le S ({i ∈ U \ S | τ i ∈ E} : Finset C)
      change #(S ∪ _) ≤ _
      omega
    · have e1 : #{E ∈ (range j).powerset | #E < B} ≤ K ^ B :=
        card_small_subsets (range j) K B hK (by simpa using hjK)
      calc _ ≤ K ^ B * ((3 * B) ^ t * K ^ (j * B)) := Nat.mul_le_mul_right _ e1
        _ = K ^ (B + j * B) * (3 * B) ^ t := by rw [pow_add]; ring
        _ ≤ _ := Nat.mul_le_mul_right _ h2
  have e1 : 2 ^ t * (3 * B) ^ t = (6 * B) ^ t := by rw [← mul_pow]; congr 1; ring
  have e2 : 2 ^ t ≤ (6 * B) ^ t := Nat.pow_le_pow_left (by omega) t
  have e3 : (12 * B) ^ t = 2 ^ t * (6 * B) ^ t := by rw [← mul_pow]; congr 1; ring
  have e4 : 2 ≤ 2 ^ t := by calc 2 = 2 ^ 1 := rfl
    _ ≤ _ := Nat.pow_le_pow_right (by norm_num) ht
  rw [e3]
  calc _ ≤ (6 * B) ^ t + (6 * B) ^ t := by omega
    _ = 2 * (6 * B) ^ t := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ e4

end Count

/-- Splitting with few conflicts: a weighted `q`-colouring with at most the average number of
monochromatic pairs. -/
lemma exists_split {β : Type} [Fintype β] [DecidableEq β] (q : ℕ) (hq : 1 ≤ q) (w : β → β → ℕ) :
    ∃ φ : β → Fin q, q * ∑ S, ∑ T, (if S ≠ T ∧ φ S = φ T then w S T else 0) ≤
      ∑ S, ∑ T, w S T := by
  have : NeZero q := ⟨by omega⟩
  suffices h : ∀ s : Finset β, ∃ φ : β → Fin q,
      q * ∑ S ∈ s, ∑ T ∈ s, (if S ≠ T ∧ φ S = φ T then w S T else 0) ≤
        ∑ S ∈ s, ∑ T ∈ s, w S T from h univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 0, by simp⟩
  | insert a s ha ih =>
    obtain ⟨φ, hφ⟩ := ih
    let g : Fin q → ℕ := fun c => ∑ T ∈ s, if φ T = c then w a T + w T a else 0
    obtain ⟨c, -, hc⟩ : ∃ c ∈ (univ : Finset (Fin q)), q * g c ≤ ∑ T ∈ s, (w a T + w T a) := by
      apply Finset.exists_le_of_sum_le ⟨0, mem_univ _⟩
      rw [← Finset.mul_sum, Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
      apply Nat.mul_le_mul_left
      simp only [g]
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro T _
      simp
    refine ⟨Function.update φ a c, ?_⟩
    have hne : ∀ T ∈ s, T ≠ a := fun T hT e => ha (e ▸ hT)
    have expand : ∀ f : β → β → ℕ, ∑ S ∈ insert a s, ∑ T ∈ insert a s, f S T =
        f a a + ∑ T ∈ s, (f a T + f T a) + ∑ S ∈ s, ∑ T ∈ s, f S T := by
      intro f
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have : ∑ S ∈ s, ∑ T ∈ insert a s, f S T = ∑ S ∈ s, (f S a + ∑ T ∈ s, f S T) :=
        Finset.sum_congr rfl fun S _ => Finset.sum_insert ha
      rw [this, Finset.sum_add_distrib, Finset.sum_add_distrib]
      ring
    rw [expand, expand]
    have e1 : ∑ T ∈ s, ((if a ≠ T ∧ Function.update φ a c a = Function.update φ a c T then w a T
        else 0) + (if T ≠ a ∧ Function.update φ a c T = Function.update φ a c a then w T a else 0))
        = g c := by
      apply Finset.sum_congr rfl
      intro T hT
      rw [Function.update_self, Function.update_of_ne (hne T hT)]
      by_cases h : φ T = c
      · simp [h, hne T hT, (hne T hT).symm]
      · simp [h, Ne.symm h]
    have e2 : ∑ S ∈ s, ∑ T ∈ s, (if S ≠ T ∧ Function.update φ a c S = Function.update φ a c T then
        w S T else 0) = ∑ S ∈ s, ∑ T ∈ s, (if S ≠ T ∧ φ S = φ T then w S T else 0) := by
      apply Finset.sum_congr rfl; intro S hS
      apply Finset.sum_congr rfl; intro T hT
      rw [Function.update_of_ne (hne T hT), Function.update_of_ne (hne S hS)]
    rw [e1, e2]
    simp only [ne_eq, not_true_eq_false, false_and, ite_false, zero_add] at hφ ⊢
    rw [mul_add]
    omega

section Step

variable {C : Type} [DecidableEq C] [Fintype C]

open Classical in
/-- One step of the construction. -/
lemma step {t j B d₀ : ℕ} (hj : 1 ≤ j) (hB : 1 ≤ B) (ht : 1 ≤ t) (hK : 2 ≤ Fintype.card C)
    (hjK : j ≤ Fintype.card C)
    (h1 : Fintype.card C ^ (2 * d₀) ≤ 2 ^ t) (h2 : Fintype.card C ^ (B + j * B) ≤ 2 ^ t)
    (hnum : ∀ d : ℕ, d₀ ≤ d → d ≤ Fintype.card C →
      (j : ℝ) ^ d * (((j * Fintype.card C ^ B) ^ B : ℕ) : ℝ) ^ (2 ^ B) *
        Real.exp (-(d * (2 ^ B : ℕ) / j)) < 1)
    (N : ℕ)
    (hold : ∀ U : Finset C, #U = j * t → ∃ (V : Type) (_ : Fintype V) (τ : V → C → ℕ)
      (χ : V → V → C), Good t j U V τ χ ∧ N ≤ Fintype.card V)
    (U : Finset C) (hU : #U = (j + 1) * t) :
    ∃ (V : Type) (_ : Fintype V) (τ : V → C → ℕ) (χ : V → V → C), Good t (j + 1) U V τ χ ∧
      ((j + 1) * t).choose t * N ≤ 4 * (12 * B) ^ t * Fintype.card V := by
  have hne : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  let β := {S // S ∈ powersetCard t U}
  have hβ : ∀ S : β, S.1 ⊆ U ∧ #S.1 = t := fun S => mem_powersetCard.mp S.2
  choose V FV τ χ hg hN using fun S : β => hold (U \ S.1) (by
    rw [card_sdiff_of_subset (hβ S).1, hU, (hβ S).2, add_mul, one_mul, Nat.add_sub_cancel])
  let bad : ∀ S : β, V S → β → Prop := fun S x T =>
    #(T.1 \ S.1) < d₀ ∨ nheavy (τ S x) (T.1 \ S.1) j B < B
  -- colours between two blocks
  have hpair : ∀ S T : β, ∃ f : V S → V T → C, d₀ ≤ #(S.1 \ T.1) →
      (∀ x y, B ≤ nheavy (τ S x) (T.1 \ S.1) j B → f x y ∈ T.1 \ S.1 ∨ f x y ∈ S.1 \ T.1) ∧
      (∀ x x' y, B ≤ nheavy (τ S x) (T.1 \ S.1) j B → B ≤ nheavy (τ S x') (T.1 \ S.1) j B →
        x ≠ x' → f x y = f x' y → f x y ∈ T.1 \ S.1 → χ S x x' ≠ f x y) ∧
      (∀ x y y', B ≤ nheavy (τ S x) (T.1 \ S.1) j B → y ≠ y' → f x y = f x y' →
        f x y ∈ S.1 \ T.1 → χ T y y' ≠ f x y) := by
    intro S T
    by_cases hd : d₀ ≤ #(S.1 \ T.1)
    · obtain ⟨f, hf⟩ := exists_pair hj hB (hg S) (hg T)
        (sdiff_subset_sdiff (hβ T).1 (Subset.refl _)) (sdiff_subset_sdiff (hβ S).1 (Subset.refl _))
        (by
          rw [Finset.disjoint_left]
          intro c h1 h2
          exact (mem_sdiff.mp h1).2 (mem_sdiff.mp h2).1)
        (hnum _ hd (card_le_univ _))
      exact ⟨f, fun _ => hf⟩
    · obtain ⟨c⟩ := hne
      exact ⟨fun _ _ => c, fun h => absurd h hd⟩
  choose f hf using hpair
  let e : β ≃ Fin (Fintype.card β) := Fintype.equivFin β
  let X : ∀ S : β, V S → ∀ T : β, V T → C := fun S x T y =>
    if e S < e T then f S T x y else f T S y x
  have Xsymm : ∀ S x T y, S ≠ T → X S x T y = X T y S x := by
    intro S x T y hST
    have : e S ≠ e T := fun h => hST (e.injective h)
    simp only [X]
    rcases lt_or_gt_of_ne this with h | h
    · rw [ite_eq_left h, ite_eq_right h.asymm]
    · rw [ite_eq_right h.asymm, ite_eq_left h]
  have hgd : ∀ S x T, ¬ bad S x T → d₀ ≤ #(T.1 \ S.1) ∧ d₀ ≤ #(S.1 \ T.1) ∧
      B ≤ nheavy (τ S x) (T.1 \ S.1) j B := by
    intro S x T h
    simp only [bad, not_or, not_lt] at h
    refine ⟨h.1, ?_, h.2⟩
    rw [card_sdiff_comm ((hβ S).2.trans (hβ T).2.symm)]
    exact h.1
  have Xmem : ∀ S x T y, S ≠ T → ¬ bad S x T → ¬ bad T y S →
      X S x T y ∈ T.1 \ S.1 ∨ X S x T y ∈ S.1 \ T.1 := by
    intro S x T y _ h h'
    simp only [X]
    split_ifs
    · exact (hf S T (hgd _ _ _ h).2.1).1 x y (hgd _ _ _ h).2.2
    · exact ((hf T S (hgd _ _ _ h).1).1 y x (hgd _ _ _ h').2.2).symm
  have Xsaf : ∀ S x x' T y, S ≠ T → x ≠ x' → ¬ bad S x T → ¬ bad S x' T → ¬ bad T y S →
      X S x T y = X S x' T y → X S x T y ∉ S.1 → χ S x x' ≠ X S x T y := by
    intro S x x' T y hST hxx h1 h2 h3 heq hnot
    have hm : X S x T y ∈ T.1 \ S.1 := (Xmem S x T y hST h1 h3).resolve_right
      fun h => hnot (mem_sdiff.mp h).1
    simp only [X] at heq hm ⊢
    split_ifs at heq hm ⊢
    · exact (hf S T (hgd _ _ _ h1).2.1).2.1 x x' y (hgd _ _ _ h1).2.2 (hgd _ _ _ h2).2.2 hxx heq hm
    · exact (hf T S (hgd _ _ _ h1).1).2.2 y x x' (hgd _ _ _ h3).2.2 hxx heq hm
  -- selection of blocks
  set H := (12 * B) ^ t with hH
  have hH0 : 0 < H := by positivity
  let w : β → β → ℕ := fun S T => #{x : V S | bad S x T}
  have hbadc : ∀ S x, #{T | bad S x T} ≤ H := by
    intro S x
    refine le_trans ?_ (card_bad_blocks (d₀ := d₀) hj hB hK hjK U S.1 (card_le_univ _) (hβ S).1
      (hβ S).2 (τ S x) ((hg S).lt x) ((hg S).card x) h1 h2 ht)
    apply card_le_card_of_injOn Subtype.val
    · intro T hT
      have hT' : bad S x T := by simpa using hT
      exact mem_coe.mpr (mem_filter.mpr ⟨T.2, hT'⟩)
    · exact Subtype.val_injective.injOn
  have hw : ∑ S, ∑ T, w S T ≤ H * ∑ S, Fintype.card (V S) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro S _
    have : ∑ T, w S T = ∑ x : V S, #{T | bad S x T} := by
      simp only [w, card_filter]
      exact Finset.sum_comm
    rw [this]
    refine (Finset.sum_le_sum fun x _ => hbadc S x).trans ?_
    rw [Finset.sum_const, card_univ, smul_eq_mul, mul_comm]
  obtain ⟨φ, hφ⟩ := exists_split (2 * H) (by omega) w
  let keep : (Σ S, V S) → Prop := fun p => ∀ T, T ≠ p.1 → bad p.1 p.2 T → φ T ≠ φ p.1
  have hconf : #{p | ¬ keep p} ≤ ∑ S, ∑ T, (if S ≠ T ∧ φ S = φ T then w S T else 0) := by
    have hs : ({p | ¬ keep p} : Finset (Σ S, V S)) = univ.sigma fun S => {x | ¬ keep ⟨S, x⟩} := by
      ext p; simp
    rw [hs, card_sigma]
    apply Finset.sum_le_sum
    intro S _
    have : ({x | ¬ keep ⟨S, x⟩} : Finset (V S)) ⊆
        univ.biUnion fun T => if S ≠ T ∧ φ S = φ T then univ.filter (fun x => bad S x T) else ∅ := by
      intro x hx
      simp only [keep, mem_filter, mem_univ, true_and] at hx
      push Not at hx
      obtain ⟨T, h1, h2, h3⟩ := hx
      rw [mem_biUnion]
      refine ⟨T, mem_univ _, ?_⟩
      rw [ite_eq_left ⟨h1.symm, h3.symm⟩]
      simpa using h2
    refine (card_le_card this).trans (card_biUnion_le.trans (Finset.sum_le_sum fun T _ => ?_))
    split_ifs
    · exact le_rfl
    · simp
  set total := ∑ S, Fintype.card (V S) with htot
  have hcardS : Fintype.card (Σ S, V S) = total := Fintype.card_sigma
  have hkeep : total ≤ 2 * #{p | keep p} := by
    have e1 := (Finset.card_filter_add_card_filter_not (s := univ) (fun p => keep p))
    rw [card_univ, hcardS] at e1
    have e2 : 2 * H * #{p | ¬ keep p} ≤ H * total :=
      (Nat.mul_le_mul_left _ hconf).trans (hφ.trans hw)
    have e3 : 2 * #{p | ¬ keep p} ≤ total := by
      apply Nat.le_of_mul_le_mul_left _ hH0
      calc H * (2 * #{p | ¬ keep p}) = 2 * H * #{p | ¬ keep p} := by ring
        _ ≤ _ := e2
    omega
  have : NeZero (2 * H) := ⟨by omega⟩
  obtain ⟨c, -, hc⟩ : ∃ c ∈ (univ : Finset (Fin (2 * H))),
      #{p | keep p} ≤ 2 * H * #{p | keep p ∧ φ p.1 = c} := by
    apply Finset.exists_le_of_sum_le ⟨0, mem_univ _⟩
    rw [Finset.sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← Finset.mul_sum]
    apply Nat.mul_le_mul_left
    rw [card_eq_sum_card_fiberwise (f := fun p => φ p.1) (t := univ) (fun _ _ => by simp)]
    simp_rw [filter_filter]
    exact le_rfl
  let P : (Σ S, V S) → Prop := fun p => keep p ∧ φ p.1 = c
  have hPgood : ∀ p q : (Σ S, V S), P p → P q → p.1 ≠ q.1 → ¬ bad p.1 p.2 q.1 := by
    intro p q hp hq hne hb
    exact hp.1 q.1 hne.symm hb (hq.2.trans hp.2.symm)
  let τ' : (Σ S, V S) → C → ℕ := fun p i => if i ∈ p.1.1 then 0 else τ p.1 p.2 i + 1
  let χ' : (Σ S, V S) → (Σ S, V S) → C := fun p q =>
    if h : p.1 = q.1 then χ q.1 (h ▸ p.2) q.2 else X p.1 p.2 q.1 q.2
  have chi1 : ∀ S x y, χ' ⟨S, x⟩ ⟨S, y⟩ = χ S x y := by intro S x y; simp [χ']
  have chi2 : ∀ S x T y, S ≠ T → χ' ⟨S, x⟩ ⟨T, y⟩ = X S x T y := by
    intro S x T y h; simp [χ', h]
  have chisymm : ∀ p q, χ' p q = χ' q p := by
    rintro ⟨S, x⟩ ⟨T, y⟩
    by_cases h : S = T
    · subst h; rw [chi1, chi1]; exact (hg S).symm x y
    · rw [chi2 _ _ _ _ h, chi2 _ _ _ _ (Ne.symm h)]; exact Xsymm _ _ _ _ h
  have memold : ∀ S x y, x ≠ y → χ S x y ∈ U ∧ χ S x y ∉ S.1 := fun S x y h =>
    mem_sdiff.mp ((hg S).mem x y h)
  -- a triangle with two vertices in one block
  have tri2 : ∀ S x y T z, S ≠ T → x ≠ y → P ⟨S, x⟩ → P ⟨S, y⟩ → P ⟨T, z⟩ → ∀ i, χ S x y = i →
      X S x T z = i → X S y T z = i → False := by
    intro S x y T z hST hxy px py pz i h1 h2 h3
    refine Xsaf S x y T z hST hxy (hPgood _ _ px pz hST) (hPgood _ _ py pz hST)
      (hPgood _ _ pz px hST.symm) (h2.trans h3.symm) ?_ (h1.trans h2.symm)
    rw [h2, ← h1]
    exact (memold S x y hxy).2
  refine ⟨{p // P p}, inferInstance, fun p => τ' p.1, fun p q => χ' p.1 q.1, ?_, ?_⟩
  · constructor
    · exact fun p q => chisymm _ _
    · rintro ⟨⟨S, x⟩, hp⟩ i hi
      simp only [τ']
      split_ifs with h
      · omega
      · have := (hg S).lt x i (mem_sdiff.mpr ⟨hi, h⟩); omega
    · rintro ⟨⟨S, x⟩, hp⟩ a ha
      rcases a with _ | a
      · have : cls (τ' ⟨S, x⟩) U 0 = S.1 := by
          ext i
          simp only [cls, τ', mem_filter]
          constructor
          · rintro ⟨_, h⟩; by_contra hi; simp [hi] at h
          · intro hi; exact ⟨(hβ S).1 hi, by simp [hi]⟩
        rw [this]; exact (hβ S).2
      · have : cls (τ' ⟨S, x⟩) U (a + 1) = cls (τ S x) (U \ S.1) a := by
          ext i
          simp only [cls, τ', mem_filter, mem_sdiff]
          by_cases hi : i ∈ S.1 <;> simp [hi]
        rw [this]; exact (hg S).card x a (by omega)
    · rintro ⟨⟨S, x⟩, hp⟩ ⟨⟨T, y⟩, hq⟩ hne
      change χ' ⟨S, x⟩ ⟨T, y⟩ ∈ U
      by_cases h : S = T
      · subst h
        rw [chi1]
        exact (memold S x y (fun e => hne (by subst e; rfl))).1
      · rw [chi2 _ _ _ _ h]
        rcases Xmem S x T y h (hPgood _ _ hp hq h) (hPgood _ _ hq hp (Ne.symm h)) with h' | h'
        · exact (hβ T).1 (mem_sdiff.mp h').1
        · exact (hβ S).1 (mem_sdiff.mp h').1
    · rintro ⟨⟨S, x⟩, hp⟩ ⟨⟨T, y⟩, hq⟩ hne
      change τ' ⟨S, x⟩ (χ' ⟨S, x⟩ ⟨T, y⟩) ≠ τ' ⟨T, y⟩ (χ' ⟨S, x⟩ ⟨T, y⟩)
      by_cases h : S = T
      · subst h
        have hxy : x ≠ y := fun e => hne (by subst e; rfl)
        rw [chi1]
        simp only [τ', (memold S x y hxy).2, ite_false]
        have := (hg S).ne x y hxy
        omega
      · rw [chi2 _ _ _ _ h]
        rcases Xmem S x T y h (hPgood _ _ hp hq h) (hPgood _ _ hq hp (Ne.symm h)) with h' | h'
        · simp [τ', (mem_sdiff.mp h').1, (mem_sdiff.mp h').2]
        · simp [τ', (mem_sdiff.mp h').1, (mem_sdiff.mp h').2]
    · rintro ⟨⟨S, x⟩, hp⟩ ⟨⟨T, y⟩, hq⟩ hne i hi a
      change a < τ' ⟨S, x⟩ (χ' ⟨S, x⟩ ⟨T, y⟩) → a < τ' ⟨T, y⟩ (χ' ⟨S, x⟩ ⟨T, y⟩) →
        (τ' ⟨S, x⟩ i = a ↔ τ' ⟨T, y⟩ i = a)
      by_cases h : S = T
      · subst h
        have hxy : x ≠ y := fun e => hne (by subst e; rfl)
        rw [chi1]
        simp only [τ', (memold S x y hxy).2, ite_false]
        intro h1 h2
        by_cases hiS : i ∈ S.1
        · simp [hiS]
        · simp only [hiS, ite_false]
          rcases a with _ | a
          · simp
          · have := (hg S).pre x y hxy i (mem_sdiff.mpr ⟨hi, hiS⟩) a (by omega) (by omega)
            simpa using this
      · rw [chi2 _ _ _ _ h]
        rcases Xmem S x T y h (hPgood _ _ hp hq h) (hPgood _ _ hq hp (Ne.symm h)) with h' | h'
        · simp [τ', (mem_sdiff.mp h').1]
        · simp [τ', (mem_sdiff.mp h').1]
    · rintro ⟨⟨S, x⟩, hp⟩ ⟨⟨T, y⟩, hq⟩ ⟨⟨R, z⟩, hr⟩ n1 n2 n3
      change χ' ⟨S, x⟩ ⟨T, y⟩ = χ' ⟨T, y⟩ ⟨R, z⟩ → χ' ⟨S, x⟩ ⟨R, z⟩ = χ' ⟨S, x⟩ ⟨T, y⟩ → False
      by_cases hST : S = T
      · subst hST
        have hxy : x ≠ y := fun e => n1 (by subst e; rfl)
        by_cases hSR : S = R
        · subst hSR
          have hyz : y ≠ z := fun e => n2 (by subst e; rfl)
          have hxz : x ≠ z := fun e => n3 (by subst e; rfl)
          rw [chi1, chi1, chi1]
          exact (hg S).tri x y z hxy hyz hxz
        · rw [chi1, chi2 _ _ _ _ hSR, chi2 _ _ _ _ hSR]
          intro h1 h2
          exact tri2 S x y R z hSR hxy hp hq hr _ rfl h2 h1.symm
      · by_cases hSR : S = R
        · subst hSR
          have hxz : x ≠ z := fun e => n3 (by subst e; rfl)
          rw [chi1, chi2 _ _ _ _ hST, chi2 _ _ _ _ (Ne.symm hST), Xsymm T y S z (Ne.symm hST)]
          intro h1 h2
          exact tri2 S x z T y hST hxz hp hr hq _ h2 rfl h1.symm
        · by_cases hTR : T = R
          · subst hTR
            have hyz : y ≠ z := fun e => n2 (by subst e; rfl)
            rw [chi1, chi2 _ _ _ _ hST, chi2 _ _ _ _ hST, Xsymm S x T y hST, Xsymm S x T z hST]
            intro h1 h2
            exact tri2 T y z S x (Ne.symm hST) hyz hq hr hp _ h1.symm rfl h2
          · rw [chi2 _ _ _ _ hST, chi2 _ _ _ _ hTR, chi2 _ _ _ _ hSR]
            intro h1 h2
            have m1 := Xmem S x T y hST (hPgood _ _ hp hq hST) (hPgood _ _ hq hp (Ne.symm hST))
            have m2 := Xmem T y R z hTR (hPgood _ _ hq hr hTR) (hPgood _ _ hr hq (Ne.symm hTR))
            have m3 := Xmem S x R z hSR (hPgood _ _ hp hr hSR) (hPgood _ _ hr hp (Ne.symm hSR))
            rw [← h1] at m2
            rw [h2] at m3
            simp only [mem_sdiff] at m1 m2 m3
            tauto
  · have e1 : Fintype.card {p // P p} = #{p | keep p ∧ φ p.1 = c} := Fintype.card_subtype _
    have e2 : ((j + 1) * t).choose t * N ≤ total := by
      have : Fintype.card β = ((j + 1) * t).choose t := by
        rw [Fintype.card_coe, card_powersetCard, hU]
      rw [← this, ← card_univ, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun S _ => hN S
    rw [e1]
    calc _ ≤ total := e2
      _ ≤ _ := hkeep
      _ ≤ 2 * (2 * H * #{p | keep p ∧ φ p.1 = c}) := Nat.mul_le_mul_left _ hc
      _ = _ := by ring

end Step

/-! ### Iteration and parameters -/

section Iterate

lemma pow_le_choose_mul (m t : ℕ) (hm : 1 ≤ m) : m ^ t ≤ (m * t).choose t := by
  have h1 : t.factorial * m ^ t ≤ (m * t).descFactorial t := by
    rw [Nat.descFactorial_eq_prod_range]
    have h2 : t.factorial = ∏ i ∈ range t, (t - i) := by
      rw [← Nat.descFactorial_self, Nat.descFactorial_eq_prod_range]
    have h3 : m ^ t = ∏ _i ∈ range t, m := by simp
    rw [h2, h3, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod
    intro i hi
    rw [mem_range] at hi
    rw [Nat.sub_mul, mul_comm t m]
    have : i ≤ i * m := Nat.le_mul_of_pos_right _ hm
    omega
  rw [Nat.descFactorial_eq_factorial_mul_choose] at h1
  exact Nat.le_of_mul_le_mul_left h1 (Nat.factorial_pos t)

variable {C : Type} [DecidableEq C] [Fintype C]

/-- Iterating the step up to `s` classes. -/
lemma iterate {s t B d₀ : ℕ} (hB : 1 ≤ B) (ht : 1 ≤ t) (hK : 2 ≤ Fintype.card C)
    (hsK : s ≤ Fintype.card C)
    (h1 : Fintype.card C ^ (2 * d₀) ≤ 2 ^ t) (h2 : Fintype.card C ^ (B + s * B) ≤ 2 ^ t)
    (hnum : ∀ j d : ℕ, 1 ≤ j → j ≤ s → d₀ ≤ d → d ≤ Fintype.card C →
      (j : ℝ) ^ d * (((j * Fintype.card C ^ B) ^ B : ℕ) : ℝ) ^ (2 ^ B) *
        Real.exp (-(d * (2 ^ B : ℕ) / j)) < 1) (j : ℕ) (hj : 1 ≤ j) :
    j ≤ s → ∀ U : Finset C, #U = j * t → ∃ (V : Type) (_ : Fintype V) (τ : V → C → ℕ)
      (χ : V → V → C), Good t j U V τ χ ∧
        j.factorial ^ t ≤ (4 * (12 * B) ^ t) ^ (j - 1) * Fintype.card V := by
  have hne : Nonempty C := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨c⟩ := hne
  induction j, hj using Nat.le_induction with
  | base =>
    intro _ U hU
    refine ⟨Unit, inferInstance, fun _ _ => 0, fun _ _ => c, ?_, by simp⟩
    constructor
    · intros; rfl
    · intros; omega
    · intro x a ha
      have : a = 0 := by omega
      subst this
      simpa [cls] using hU
    · exact fun x y h => absurd (Subsingleton.elim x y) h
    · exact fun x y h => absurd (Subsingleton.elim x y) h
    · exact fun x y h => absurd (Subsingleton.elim x y) h
    · exact fun x y _ h => absurd (Subsingleton.elim x y) h
  | succ j hj ih =>
    intro hjs U hU
    set a := (4 * (12 * B) ^ t) ^ (j - 1) with ha
    have ha0 : 0 < a := by positivity
    have hex : ∃ n, j.factorial ^ t ≤ a * n :=
      ⟨j.factorial ^ t, Nat.le_mul_of_pos_left _ ha0⟩
    classical
    set N := Nat.find hex with hN
    have h2' : Fintype.card C ^ (B + j * B) ≤ 2 ^ t := by
      refine (Nat.pow_le_pow_right (by omega) ?_).trans h2
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
    obtain ⟨V, FV, τ, χ, hg, hc⟩ := step hj hB ht hK (by omega) h1 h2'
      (fun d => hnum j d hj (by omega)) N (fun U' hU' => by
        obtain ⟨V, FV, τ, χ, hg, hc⟩ := ih (by omega) U' hU'
        exact ⟨V, FV, τ, χ, hg, Nat.find_min' hex hc⟩) U hU
    refine ⟨V, FV, τ, χ, hg, ?_⟩
    have e1 : (4 * (12 * B) ^ t) ^ (j + 1 - 1) = a * (4 * (12 * B) ^ t) := by
      rw [ha, ← pow_succ]; congr 1; omega
    calc (j + 1).factorial ^ t = (j + 1) ^ t * j.factorial ^ t := by
          rw [Nat.factorial_succ, mul_pow]
      _ ≤ ((j + 1) * t).choose t * (a * N) :=
          Nat.mul_le_mul (pow_le_choose_mul _ _ (by omega)) (Nat.find_spec hex)
      _ = a * (((j + 1) * t).choose t * N) := by ring
      _ ≤ a * (4 * (12 * B) ^ t * Fintype.card V) := Nat.mul_le_mul_left _ hc
      _ = _ := by rw [e1]; ring

open SimpleGraph in
/-- The construction as a lower bound for the Ramsey number, with explicit parameters. -/
lemma ramsey_ge_of_params {k s t B d₀ : ℕ} (hs : 1 ≤ s) (hB : 1 ≤ B) (ht : 1 ≤ t) (hk : 2 ≤ k)
    (hst : s * t ≤ k)
    (h1 : k ^ (2 * d₀) ≤ 2 ^ t) (h2 : k ^ (B + s * B) ≤ 2 ^ t)
    (hnum : ∀ j d : ℕ, 1 ≤ j → j ≤ s → d₀ ≤ d → d ≤ k →
      (j : ℝ) ^ d * (((j * k ^ B) ^ B : ℕ) : ℝ) ^ (2 ^ B) *
        Real.exp (-(d * (2 ^ B : ℕ) / j)) < 1) :
    s.factorial ^ t ≤ (4 * (12 * B) ^ t) ^ s * multicolorRamsey k (⊤ : SimpleGraph (Fin 3)) := by
  have hsk : s ≤ k := (Nat.le_mul_of_pos_right _ ht).trans hst
  obtain ⟨U, -, hU⟩ := exists_subset_card_eq (s := (univ : Finset (Fin k))) (n := s * t)
    (by simpa using hst)
  obtain ⟨V, FV, τ, χ, hg, hc⟩ := iterate (C := Fin k) (s := s) (t := t) (B := B) (d₀ := d₀) hB ht
    (by simpa using hk) (by simpa using hsk) (by simpa using h1) (by simpa using h2)
    (by simpa using hnum) s hs le_rfl U hU
  have hlt : Fintype.card V < multicolorRamsey k (⊤ : SimpleGraph (Fin 3)) := by
    apply card_lt_multicolorRamsey (ofFun χ hg.symm)
    rintro i ⟨f⟩
    have hadj : ∀ a b : Fin 3, a ≠ b → f a ≠ f b ∧ χ (f a) (f b) = i := by
      intro a b hab
      have h := f.toHom.map_adj (show (⊤ : SimpleGraph (Fin 3)).Adj a b from hab)
      rw [TopEdgeLabeling.labelGraph_adj] at h
      obtain ⟨h1, h2⟩ := h
      exact ⟨h1, h2⟩
    have a1 := hadj 0 1 (by decide)
    have a2 := hadj 1 2 (by decide)
    have a3 := hadj 0 2 (by decide)
    exact hg.tri _ _ _ a1.1 a2.1 a3.1 (a1.2.trans a2.2.symm) (a3.2.trans a1.2.symm)
  calc _ ≤ _ := hc
    _ ≤ _ := Nat.mul_le_mul (Nat.pow_le_pow_right (by positivity) (by omega)) hlt.le

end Iterate

section Asymptotics

open Filter

/-- The choice of parameters. Here `b` is the bit length of `k`. -/
lemma ramsey_ge_params (k b s : ℕ) (hk : 2 ≤ k) (hkb : k < 2 ^ b) (hs : 1 ≤ s)
    (hsk : s * (10 * (2 * b) ^ 2) ≤ Nat.sqrt k) :
    s.factorial ^ (k / s) ≤ (4 * (12 * (2 * b)) ^ (k / s)) ^ s *
      multicolorRamsey k (⊤ : SimpleGraph (Fin 3)) := by
  set B := 2 * b with hBdef
  have hb : 1 ≤ b := by
    by_contra h
    have : b = 0 := by omega
    subst this; simp at hkb; omega
  have hB : 2 ≤ B := by omega
  have hsq : Nat.sqrt k * Nat.sqrt k ≤ k := Nat.sqrt_le k
  have hq1 : (s * (10 * B ^ 2)) * (s * (10 * B ^ 2)) ≤ k := (Nat.mul_le_mul hsk hsk).trans hsq
  set t := k / s with ht
  have ht1 : 100 * s * B ^ 4 ≤ t := by
    rw [ht, Nat.le_div_iff_mul_le (by omega)]
    calc _ = (s * (10 * B ^ 2)) * (s * (10 * B ^ 2)) := by ring
      _ ≤ k := hq1
  have hB4 : 1 ≤ B ^ 4 := Nat.one_le_pow _ _ (by omega)
  have hsB4 : 1 ≤ s * B ^ 4 := Nat.mul_pos (by omega) hB4
  have ht0 : 1 ≤ t := by nlinarith
  have hkpow : ∀ m n : ℕ, b * m ≤ n → k ^ m ≤ 2 ^ n := by
    intro m n hmn
    calc k ^ m ≤ (2 ^ b) ^ m := Nat.pow_le_pow_left hkb.le _
      _ = 2 ^ (b * m) := by rw [pow_mul]
      _ ≤ _ := Nat.pow_le_pow_right (by norm_num) hmn
  apply ramsey_ge_of_params (d₀ := 4 * s * B ^ 3) hs (by omega) ht0 hk (Nat.mul_div_le k s)
  · apply hkpow
    calc b * (2 * (4 * s * B ^ 3)) = 4 * (s * B ^ 4) := by rw [hBdef]; ring
      _ ≤ 100 * s * B ^ 4 := by nlinarith
      _ ≤ t := ht1
  · apply hkpow
    have e1 : B ^ 2 ≤ B ^ 4 := Nat.pow_le_pow_right (by omega) (by norm_num)
    have e2 : b * (B + s * B) ≤ B * (s * B + s * B) := by
      apply Nat.mul_le_mul (by omega)
      have : B ≤ s * B := Nat.le_mul_of_pos_left _ hs
      omega
    calc b * (B + s * B) ≤ _ := e2
      _ = 2 * (s * B ^ 2) := by ring
      _ ≤ 2 * (s * B ^ 4) := by gcongr
      _ ≤ 100 * s * B ^ 4 := by nlinarith
      _ ≤ t := ht1
  · intro j d hj hjs hd hdk
    have hj0 : (0 : ℝ) < j := by exact_mod_cast hj
    have hkexp : (k : ℝ) ≤ Real.exp b := by
      have h1 : (k : ℝ) ≤ 2 ^ b := by exact_mod_cast hkb.le
      refine h1.trans ?_
      rw [show (b : ℝ) = b * 1 by ring, Real.exp_nat_mul]
      gcongr
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have hsk' : s ≤ k := by
      calc s ≤ s * (10 * B ^ 2) := Nat.le_mul_of_pos_right _ (by positivity)
        _ ≤ Nat.sqrt k := hsk
        _ ≤ k := Nat.sqrt_le_self k
    have hjk : (j : ℝ) ≤ k := by exact_mod_cast hjs.trans hsk'
    have e1 : (j : ℝ) ^ d ≤ Real.exp (d * b) := by
      rw [Real.exp_nat_mul]; gcongr; exact hjk.trans hkexp
    have e2 : (((j * k ^ B) ^ B : ℕ) : ℝ) ^ (2 ^ B) ≤
        Real.exp ((2 ^ B : ℕ) * (B * ((B + 1 : ℕ) * b))) := by
      rw [Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_nat_mul]
      push_cast
      gcongr
      calc (j : ℝ) * k ^ B ≤ k * k ^ B := by gcongr
        _ = (k : ℝ) ^ (B + 1) := by ring
        _ ≤ _ := by gcongr
    have e3 : (j : ℝ) ^ d * (((j * k ^ B) ^ B : ℕ) : ℝ) ^ (2 ^ B) *
        Real.exp (-(d * (2 ^ B : ℕ) / j)) ≤ Real.exp (d * b) *
        Real.exp ((2 ^ B : ℕ) * (B * ((B + 1 : ℕ) * b))) * Real.exp (-(d * (2 ^ B : ℕ) / j)) := by
      gcongr
    refine e3.trans_lt ?_
    rw [← Real.exp_add, ← Real.exp_add, Real.exp_lt_one_iff]
    -- the two halves of the exponent
    have n1 : 2 * j * b < 2 ^ B := by
      calc 2 * j * b = j * B := by rw [hBdef]; ring
        _ ≤ s * (10 * B ^ 2) := by
          apply Nat.mul_le_mul hjs; nlinarith
        _ ≤ k := hsk.trans (Nat.sqrt_le_self k)
        _ < 2 ^ b := hkb
        _ ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) (by omega)
    have n2 : 2 * j * (B * ((B + 1) * b)) ≤ d := by
      refine le_trans ?_ hd
      calc 2 * j * (B * ((B + 1) * b)) = j * (B ^ 2 * (B + 1)) := by rw [hBdef]; ring
        _ ≤ s * (B ^ 2 * (4 * B)) := by
          apply Nat.mul_le_mul hjs; apply Nat.mul_le_mul_left; omega
        _ = _ := by ring
    have hd0 : 0 < d := by
      refine lt_of_lt_of_le ?_ hd
      positivity
    have r1 : 2 * (j : ℝ) * b < (2 ^ B : ℕ) := by exact_mod_cast n1
    have r2 : 2 * (j : ℝ) * (B * ((B + 1 : ℕ) * b)) ≤ d := by exact_mod_cast n2
    have r3 : (d : ℝ) * b < d * (2 ^ B : ℕ) / j / 2 := by
      rw [div_div, lt_div_iff₀ (by positivity)]
      have : (0 : ℝ) < d := by exact_mod_cast hd0
      calc (d : ℝ) * b * (j * 2) = d * (2 * j * b) := by ring
        _ < _ := mul_lt_mul_of_pos_left r1 this
    have r4 : ((2 ^ B : ℕ) : ℝ) * (B * ((B + 1 : ℕ) * b)) ≤ d * (2 ^ B : ℕ) / j / 2 := by
      rw [div_div, le_div_iff₀ (by positivity)]
      calc ((2 ^ B : ℕ) : ℝ) * (B * ((B + 1 : ℕ) * b)) * (j * 2)
          = (2 ^ B : ℕ) * (2 * j * (B * ((B + 1 : ℕ) * b))) := by ring
        _ ≤ (2 ^ B : ℕ) * d := mul_le_mul_of_nonneg_left r2 (Nat.cast_nonneg _)
        _ = _ := by ring
    linarith

/-- **The triangle lower bound.** There is a constant `c > 0` such that
`R_k(K_3) ≥ (c √k / (log k)^3)^k` for all sufficiently large `k`. -/
theorem multicolorRamsey_triangle_lower : ∃ c : ℝ, 0 < c ∧ ∀ᶠ k : ℕ in atTop,
    (c * √(k : ℝ) / (Real.log k) ^ 3) ^ k ≤ multicolorRamsey k (⊤ : SimpleGraph (Fin 3)) := by
  refine ⟨1 / 1244160, by norm_num, ?_⟩
  have hlog := (Real.isLittleO_pow_log_id_atTop (n := 4)).comp_tendsto tendsto_natCast_atTop_atTop
  have hlog' := hlog.def (show (0 : ℝ) < 1 / 2073600 by norm_num)
  filter_upwards [hlog', eventually_ge_atTop 3] with k hk4 hk3
  have hk0 : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  set ell := Real.log k with hell
  have hell1 : 1 ≤ ell := by
    rw [hell, Real.le_log_iff_exp_le hk0]
    have h1 := Real.exp_one_lt_d9
    have h2 : (3 : ℝ) ≤ k := by exact_mod_cast hk3
    linarith
  simp only [Function.comp, id, Real.norm_eq_abs] at hk4
  rw [abs_of_nonneg (by positivity), abs_of_pos hk0] at hk4
  have hsqrt : 1440 * ell ^ 2 ≤ √(k : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    calc (1440 * ell ^ 2) ^ 2 = 2073600 * ell ^ 4 := by ring
      _ ≤ 2073600 * (1 / 2073600 * (k : ℝ)) := by gcongr
      _ = (k : ℝ) := by ring
  set b := Nat.log 2 k + 1 with hb
  have hkb : k < 2 ^ b := Nat.lt_pow_succ_log_self (by norm_num) k
  have hbl : (b : ℝ) ≤ 3 * ell := by
    have h1 : (2 : ℝ) ^ Nat.log 2 k ≤ k := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
    have h2 : (Nat.log 2 k : ℝ) * Real.log 2 ≤ ell := by
      rw [← Real.log_pow]; exact Real.log_le_log (by positivity) h1
    have h3 := Real.log_two_gt_d9
    have h4 : (0 : ℝ) ≤ Nat.log 2 k := Nat.cast_nonneg _
    rw [hb]; push_cast
    nlinarith
  have hb1 : (1 : ℝ) ≤ b := by rw [hb]; push_cast; linarith [(Nat.cast_nonneg (Nat.log 2 k) : (0:ℝ) ≤ _)]
  set Br : ℝ := 2 * b with hBr
  have hBr6 : Br ≤ 6 * ell := by linarith
  have hBr2 : 2 ≤ Br := by linarith
  set s := Nat.sqrt k / (10 * (2 * b) ^ 2) with hs
  have hsk : s * (10 * (2 * b) ^ 2) ≤ Nat.sqrt k := Nat.div_mul_le_self _ _
  -- the size of `s`
  have hslow : √(k : ℝ) / (20 * Br ^ 2) ≤ s := by
    have h1 : Nat.sqrt k < (s + 1) * (10 * (2 * b) ^ 2) := by
      rw [mul_comm]; exact Nat.lt_mul_div_succ _ (by positivity)
    have h2 : √(k : ℝ) < Nat.sqrt k + 1 := by
      rw [Real.sqrt_lt' (by positivity)]
      have := Nat.lt_succ_sqrt k
      have h3 : (k : ℝ) < ((Nat.sqrt k + 1) * (Nat.sqrt k + 1) : ℕ) := by exact_mod_cast this
      push_cast at h3
      linarith [h3, sq ((Nat.sqrt k : ℝ) + 1)]
    have h4 : (Nat.sqrt k : ℝ) + 1 ≤ (s + 1) * (10 * Br ^ 2) := by
      have : Nat.sqrt k + 1 ≤ (s + 1) * (10 * (2 * b) ^ 2) := h1
      rw [hBr]; exact_mod_cast this
    have h5 : 40 * Br ^ 2 ≤ √(k : ℝ) := by
      calc 40 * Br ^ 2 ≤ 40 * (6 * ell) ^ 2 := by gcongr
        _ = 1440 * ell ^ 2 := by ring
        _ ≤ _ := hsqrt
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hs1 : 1 ≤ s := by
    by_contra h
    have h0 : s = 0 := Nat.eq_zero_of_not_pos h
    rw [h0] at hslow
    have : 0 < √(k : ℝ) / (20 * Br ^ 2) := by positivity
    simp only [Nat.cast_zero] at hslow
    linarith
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs1
  have main := ramsey_ge_params k b s (by omega) hkb hs1 hsk
  set t := k / s with ht
  set R := multicolorRamsey k (⊤ : SimpleGraph (Fin 3)) with hR
  have hsk2 : s * b ≤ k := by
    calc s * b ≤ s * (10 * (2 * b) ^ 2) := by
          apply Nat.mul_le_mul_left; nlinarith [Nat.succ_le_of_lt (Nat.succ_pos (Nat.log 2 k))]
      _ ≤ _ := hsk.trans (Nat.sqrt_le_self k)
  have hsk1 : s ≤ k := (Nat.le_mul_of_pos_right _ (by omega)).trans hsk2
  have ht1 : 1 ≤ t := Nat.div_pos hsk1 hs1
  -- the bound with exponent `s t`
  have hq : ((s : ℝ) / (144 * Br)) ^ (s * t) ≤ R := by
    have h1 : ((s.factorial : ℝ)) ^ t ≤ (4 * (12 * Br) ^ t) ^ s * R := by
      rw [hBr]; exact_mod_cast main
    have h2 : (4 * (12 * Br) ^ t) ^ s ≤ ((48 * Br) ^ t) ^ s := by
      have : (4 : ℝ) ≤ 4 ^ t := le_self_pow₀ (by norm_num) (by omega)
      have h3 : 4 * (12 * Br) ^ t ≤ (48 * Br) ^ t := by
        calc 4 * (12 * Br) ^ t ≤ 4 ^ t * (12 * Br) ^ t := by gcongr
          _ = _ := by rw [← mul_pow]; ring
      gcongr
    have h4 : ((s : ℝ) / 3) ^ s ≤ s.factorial := by
      have h5 := Real.pow_div_factorial_le_exp (s : ℝ) hs0.le s
      have h6 : Real.exp (s : ℝ) ≤ 3 ^ s := by
        rw [show (s : ℝ) = s * 1 by ring, Real.exp_nat_mul]
        gcongr
        have := Real.exp_one_lt_d9
        linarith
      have h7 := h5.trans h6
      rw [div_le_iff₀ (by positivity)] at h7
      rw [div_pow, div_le_iff₀ (by positivity)]
      linarith
    have h8 : (((s : ℝ) / 3) ^ s) ^ t ≤ ((48 * Br) ^ t) ^ s * R := by
      calc _ ≤ (s.factorial : ℝ) ^ t := by gcongr
        _ ≤ _ := h1
        _ ≤ _ := by gcongr
    have h9 : ((s : ℝ) / (144 * Br)) ^ (s * t) = (((s : ℝ) / 3) ^ s) ^ t / ((48 * Br) ^ t) ^ s := by
      rw [← pow_mul, ← pow_mul, mul_comm t s, ← div_pow]
      congr 1
      field_simp; norm_num
    rw [h9, div_le_iff₀ (by positivity)]
    linarith
  set Q : ℝ := √(k : ℝ) / (622080 * ell ^ 3) with hQ
  have hQ0 : 0 < Q := by positivity
  have hQq : Q ≤ s / (144 * Br) := by
    calc Q ≤ √(k : ℝ) / (20 * Br ^ 2) / (144 * Br) := by
          rw [hQ, div_div]
          apply div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
          calc 20 * Br ^ 2 * (144 * Br) = 2880 * Br ^ 3 := by ring
            _ ≤ 2880 * (6 * ell) ^ 3 := by gcongr
            _ = _ := by ring
      _ ≤ _ := by gcongr
  have hQk : Q ≤ 2 ^ b := by
    have h1 : (1 : ℝ) ≤ ell ^ 3 := one_le_pow₀ hell1
    have h2 : √(k : ℝ) ≤ k := by
      rw [Real.sqrt_le_left hk0.le]
      have : (1 : ℝ) ≤ k := by exact_mod_cast (by omega : 1 ≤ k)
      nlinarith
    have h3 : (k : ℝ) ≤ 2 ^ b := by exact_mod_cast hkb.le
    refine le_trans ?_ (h2.trans h3)
    exact div_le_self (Real.sqrt_nonneg _) (by linarith)
  have hrem : s * t + k % s = k := Nat.div_add_mod k s
  have hmod : k % s < s := Nat.mod_lt _ hs1
  have h1 : 1 / 1244160 * √(k : ℝ) / ell ^ 3 = Q / 2 := by rw [hQ]; field_simp; norm_num
  rw [h1, div_pow, div_le_iff₀ (by positivity)]
  have h2 : Q ^ (k % s) ≤ 2 ^ k := by
    calc Q ^ (k % s) ≤ (2 ^ b) ^ (k % s) := by gcongr
      _ = 2 ^ (b * (k % s)) := by rw [pow_mul]
      _ ≤ 2 ^ k := by
        apply pow_le_pow_right₀ (by norm_num)
        calc b * (k % s) ≤ b * s := Nat.mul_le_mul_left _ hmod.le
          _ = s * b := mul_comm _ _
          _ ≤ k := hsk2
  calc Q ^ k = Q ^ (s * t) * Q ^ (k % s) := by rw [← pow_add, hrem]
    _ ≤ (s / (144 * Br)) ^ (s * t) * 2 ^ k := by gcongr
    _ ≤ R * 2 ^ k := by gcongr

end Asymptotics

end Erdos554OddCycleRatios
