import Conjectures.SudakovDegenerateRamsey.OneGroup

/-!
# Preparing groups of layers

At the start of each group we look for a fresh dense set inside the current working set. Either all
groups can be prepared, or at some point a clean family is found instead.
-/

namespace SudakovDegenerateRamsey

open Finset SimpleGraph

open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false

variable {V : Type*}

/-- The numerical conditions for a group of `g` layers, prepared with `b` samples per layer and
colour. The proportion of bad tuples is `2^(-Y)`. -/
structure GroupParams (d h t g b Y : ℕ) : Prop where
  hd : 1 ≤ d
  hdh : d + 1 ≤ 2 ^ h
  ht1 : 1 ≤ t
  hg : 1 ≤ g
  hb : 1 ≤ b
  hcost : g * (15 * h * b + 2) ≤ t
  hbY : Y + 15 * h * b + h + 6 ≤ 2 * t * b

/-- The loss exponent of a whole group. -/
def groupLoss (t h : ℕ) : ℕ := cutLoss (2 * t) h + 2 * t

/-- The state after the preparation of `k` groups of `g` layers in a host of size `N`. -/
structure Prepared (G : SimpleGraph V) (d h t g Y : ℕ) (N : ℝ) (k : ℕ) (B U : ℕ → ℕ → Finset V)
    (S : ℕ → Finset V) (F : Finset V) : Prop where
  dense : ∀ i < k, ∀ c, Dense (hue G c) ((1 / 2) ^ (10 * (2 * t))) ((1 / 2) ^ (15 * h)) (S i)
  B_sub : ∀ i < k, ∀ a < g, B i a ⊆ S i
  U_sub : ∀ i < k, ∀ a < g, U i a ⊆ S i
  disj : ∀ i < k, ∀ a < g, Disjoint (B i a) (U i a)
  B_card : ∀ i < k, ∀ a < g, (1 / 2 : ℝ) ^ (2 * t) * #(S i) ≤ #(B i a)
  few : ∀ i < k, ∀ a < g, ∀ c, Few (hue G c) (B i a) (U i a) (12 * d) ((1 / 2) ^ (2 * t))
    ((1 / 2) ^ Y) #(S i)
  F_sub : ∀ i < k, ∀ a < g, F ⊆ U i a
  nest : ∀ i < k, ∀ a a', a < a' → a' < g → B i a' ⊆ U i a
  nest' : ∀ i i', i < i' → i' < k → ∀ a < g, S i' ⊆ U i a
  S_card : ∀ i < k, N ≤ 2 ^ (groupLoss t h * i + cutLoss (2 * t) h) * #(S i)
  F_card : N ≤ 2 ^ (groupLoss t h * k) * #F
  S_S : ∀ i i', i ≤ i' → i' < k → (#(S i) : ℝ) ≤
    2 ^ (groupLoss t h * (i' - i) + cutLoss (2 * t) h) * #(S i')
  S_F : ∀ i < k, (#(S i) : ℝ) ≤ 2 ^ (groupLoss t h * (k - i)) * #F

/-- One group: inside a large dense set, `g` layers can be prepared for both colours. -/
lemma exists_group (G : SimpleGraph V) {d h t g b Y : ℕ} (hp : GroupParams d h t g b Y)
    {S : Finset V} (hS : ∀ c, Dense (hue G c) ((1 / 2) ^ (10 * (2 * t))) ((1 / 2) ^ (15 * h)) S)
    (hbig : (2 : ℝ) ^ (2 * t + 1) ≤ #S) :
    ∃ (B U : ℕ → Finset V) (F : Finset V), F ⊆ S ∧ (1 / 2 : ℝ) ^ (2 * t) * #S ≤ #F ∧
      (∀ a < g, B a ⊆ S ∧ U a ⊆ S ∧ Disjoint (B a) (U a) ∧ (1 / 2 : ℝ) ^ (2 * t) * #S ≤ #(B a) ∧
        (∀ c, Few (hue G c) (B a) (U a) (12 * d) ((1 / 2) ^ (2 * t)) ((1 / 2) ^ Y) #S) ∧
        F ⊆ U a) ∧ ∀ a a', a < a' → a' < g → B a' ⊆ U a := by
  obtain ⟨hd, hdh, ht1, hg, hb, hcost, hbY⟩ := hp
  set l : ℝ := (1 / 2) ^ (2 * (15 * h * b + 2))
  set p : ℝ := (1 / 2) ^ (15 * h)
  have hSpos : (0 : ℝ) < #S := lt_of_lt_of_le (by positivity) hbig
  have hlg : (1 / 2 : ℝ) ^ (2 * t) ≤ l ^ g := by
    simp only [l]; rw [← pow_mul]; exact half_le (by nlinarith)
  have hpb : p ^ b / 4 = (1 / 2) ^ (15 * h * b + 2) := by
    simp only [p]; rw [← pow_mul, pow_add]; norm_num; ring
  have hab : 15 * h * b + 2 ≤ t := by nlinarith
  have hnum : (((12 * d : ℕ) : ℝ) + 1) * ((1 / 2) ^ (2 * t)) ^ b < (1 / 2) ^ Y * (p ^ b / 2) := by
    have h1 : ((12 * d : ℕ) : ℝ) + 1 ≤ 2 ^ (h + 4) := by
      have : 12 * d + 1 ≤ 2 ^ (h + 4) := by rw [pow_add]; omega
      exact_mod_cast this
    have h2 : ((1 / 2 : ℝ) ^ (2 * t)) ^ b ≤ (1 / 2) ^ (h + 4 + (Y + 15 * h * b + 2)) := by
      rw [← pow_mul]; exact half_le (by omega)
    calc _ ≤ (2 : ℝ) ^ (h + 4) * (1 / 2) ^ (h + 4 + (Y + 15 * h * b + 2)) := by gcongr
      _ = ((1 / 2) ^ (h + 4) * 2 ^ (h + 4)) * ((1 / 2) ^ Y * p ^ b * (1 / 2) ^ 2) := by
          simp only [p]; rw [← pow_mul, pow_add, pow_add, pow_add]; ring
      _ < _ := by
          rw [half_mul_two]
          have h3 : 0 < (1 / 2 : ℝ) ^ Y * p ^ b := by positivity
          have h4 : 1 * ((1 / 2 : ℝ) ^ Y * p ^ b * (1 / 2) ^ 2) =
              (1 / 2 : ℝ) ^ Y * p ^ b * (1 / 4) := by norm_num
          rw [h4]; linarith
  obtain ⟨B, U, F, h1, h2, h3, h4⟩ := chain (S := S) (m₀ := (1 / 2) ^ (2 * t) * #S) (l := l)
    (P := fun B U => ∀ c, Few (hue G c) B U (12 * d) ((1 / 2) ^ (2 * t)) ((1 / 2) ^ Y) #S)
    (by positivity) (pow_le_one₀ (by norm_num) (by norm_num)) (by
      intro Y' hY' hc
      have hY2 : (2 : ℝ) ≤ #Y' := by
        refine le_trans ?_ hc
        calc (2 : ℝ) = (1 / 2) ^ (2 * t) * 2 ^ (2 * t) * 2 := by rw [half_mul_two]; ring
          _ = (1 / 2) ^ (2 * t) * 2 ^ (2 * t + 1) := by rw [pow_succ]; ring
          _ ≤ _ := by gcongr
      obtain ⟨B, U, g1, g2, g3, g4, g5, g6⟩ := step_both G (S := S) (Y := Y')
        (t := (1 / 2) ^ (2 * t)) (η := (1 / 2) ^ Y) (D := 12 * d) hb hS hY' (by exact_mod_cast hY2)
        (by positivity) (by positivity) (by positivity) (by
          rw [hpb]
          calc (1 / 2 : ℝ) ^ (10 * (2 * t)) * #S ≤ (1 / 2) ^ (15 * h * b + 2 + 2 * t) * #S := by
                have := half_le (show 15 * h * b + 2 + 2 * t ≤ 10 * (2 * t) by omega)
                gcongr
            _ = (1 / 2) ^ (15 * h * b + 2) * ((1 / 2) ^ (2 * t) * #S) := by rw [pow_add]; ring
            _ ≤ _ := by gcongr)
        (pow_le_one₀ (by norm_num) (by norm_num)) hnum
      refine ⟨B, U, g1, g2, g3, le_trans ?_ g4, le_trans (le_of_eq ?_) g5, g6⟩
      · have : l ≤ (1 / 2) ^ 2 := half_le (by omega)
        have h3 := mul_le_mul_of_nonneg_right this (show (0 : ℝ) ≤ #Y' by positivity)
        linarith
      · rw [hpb, ← pow_mul]; simp only [l]; congr 2; ring) g
    (mul_le_mul_of_nonneg_right hlg hSpos.le)
  have h5 := mul_le_mul_of_nonneg_right hlg hSpos.le
  refine ⟨B, U, F, h1, h5.trans h2, fun a ha => ?_, h4⟩
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h3 a ha
  exact ⟨a1, a2, a3, h5.trans a4, a5, a6⟩

/-- **Preparing groups.** -/
theorem exists_prepared (G : SimpleGraph V) {d h t g b Y : ℕ} (hp : GroupParams d h t g b Y)
    {X : Finset V} (hh : 1 ≤ h) (k : ℕ)
    (hX : (2 : ℝ) ^ (groupLoss t h * k + groupLoss t h + 1) ≤ #X) :
    ∃ k' ≤ k, ∃ B U S F, F ⊆ X ∧ Prepared G d h t g Y #X k' B U S F ∧
      (k' = k ∨ ∃ c, ∃ A : Fin (d + 1) → Finset V, CleanFamily G c F ((1 / 2) ^ (h + 8)) A ∧
        ∀ i, (#F : ℝ) ≤ 2 ^ (cutLoss (2 * t) h + 1) * #(A i)) := by
  induction k with
  | zero =>
    refine ⟨0, le_rfl, fun _ _ => ∅, fun _ _ => ∅, fun _ => ∅, X, Subset.rfl, ?_, .inl rfl⟩
    constructor
    all_goals first
      | (intro i hi; exact absurd hi (Nat.not_lt_zero _))
      | (intro i i' _ hi; exact absurd hi (Nat.not_lt_zero _))
      | simp
  | succ k ih =>
    obtain ⟨k', hk', B, U, S, F, hF, hP, hor⟩ := ih (le_trans (by gcongr <;> norm_num) hX)
    rcases hor with rfl | hfam
    swap
    · exact ⟨k', by omega, B, U, S, F, hF, hP, .inr hfam⟩
    have hFbig : (2 : ℝ) ^ (groupLoss t h + groupLoss t h + 1) ≤ #F := by
      have h1 := hX.trans hP.F_card
      rw [show groupLoss t h * (k' + 1) + groupLoss t h + 1 =
        groupLoss t h * k' + (groupLoss t h + groupLoss t h + 1) by ring, pow_add] at h1
      exact le_of_mul_le_mul_left h1 (by positivity)
    have hcl : cutLoss (2 * t) h ≤ groupLoss t h := Nat.le_add_right _ _
    rcases dichotomy G (T := 2 * t) (q := d + 1) hh hp.hdh F (by
      have h1 : (2 : ℝ) ^ cutLoss (2 * t) h ≤ 2 ^ (groupLoss t h + groupLoss t h + 1) := by
        gcongr <;> first | omega | norm_num
      exact_mod_cast h1.trans hFbig) with ⟨S', hS', hSc, hdense⟩ | hfam
    swap
    · exact ⟨k', by omega, B, U, S, F, hF, hP, .inr hfam⟩
    have hSbig : (2 : ℝ) ^ (2 * t + 1) ≤ #S' := by
      have h1 := hFbig.trans hSc
      have h2 : (2 : ℝ) ^ (cutLoss (2 * t) h + (2 * t + 1)) ≤
          2 ^ (groupLoss t h + groupLoss t h + 1) := by
        have : cutLoss (2 * t) h + (2 * t + 1) ≤ groupLoss t h + groupLoss t h + 1 := by
          unfold groupLoss; omega
        gcongr; norm_num
      rw [pow_add] at h2
      exact le_of_mul_le_mul_left (h2.trans h1) (by positivity)
    obtain ⟨B', U', F', g1, g2, g3, g4⟩ := exists_group G hp hdense hSbig
    have hSF' : (#S' : ℝ) ≤ 2 ^ (2 * t) * #F' := by
      calc (#S' : ℝ) = (1 / 2) ^ (2 * t) * 2 ^ (2 * t) * #S' := by rw [half_mul_two, one_mul]
        _ = 2 ^ (2 * t) * ((1 / 2) ^ (2 * t) * #S') := by ring
        _ ≤ _ := by gcongr
    have hFF' : (#F : ℝ) ≤ 2 ^ groupLoss t h * #F' := by
      calc (#F : ℝ) ≤ 2 ^ cutLoss (2 * t) h * (2 ^ (2 * t) * #F') := hSc.trans (by gcongr)
        _ = _ := by rw [groupLoss, pow_add]; ring
    refine ⟨k' + 1, le_rfl, Function.update B k' B', Function.update U k' U',
      Function.update S k' S', F', g1.trans (hS'.trans hF), ?_, .inl rfl⟩
    have hold : ∀ i < k' + 1, i ≠ k' → i < k' := fun i hi _ => by omega
    constructor
    · intro i hi
      by_cases hik : i = k'
      · subst hik; simpa using hdense
      · simpa [hik] using hP.dense i (hold i hi hik)
    · intro i hi a ha
      by_cases hik : i = k'
      · subst hik; simpa using (g3 a ha).1
      · simpa [hik] using hP.B_sub i (hold i hi hik) a ha
    · intro i hi a ha
      by_cases hik : i = k'
      · subst hik; simpa using (g3 a ha).2.1
      · simpa [hik] using hP.U_sub i (hold i hi hik) a ha
    · intro i hi a ha
      by_cases hik : i = k'
      · subst hik; simpa using (g3 a ha).2.2.1
      · simpa [hik] using hP.disj i (hold i hi hik) a ha
    · intro i hi a ha
      by_cases hik : i = k'
      · subst hik; simpa only [Function.update_self] using (g3 a ha).2.2.2.1
      · simpa only [Function.update_of_ne hik] using hP.B_card i (hold i hi hik) a ha
    · intro i hi a ha
      by_cases hik : i = k'
      · subst hik; simpa only [Function.update_self] using (g3 a ha).2.2.2.2.1
      · simpa only [Function.update_of_ne hik] using hP.few i (hold i hi hik) a ha
    · intro i hi a ha
      by_cases hik : i = k'
      · subst hik; simpa using (g3 a ha).2.2.2.2.2
      · simpa [hik] using (g1.trans hS').trans (hP.F_sub i (hold i hi hik) a ha)
    · intro i hi a a' haa ha
      by_cases hik : i = k'
      · subst hik; simpa using g4 a a' haa ha
      · simpa [hik] using hP.nest i (hold i hi hik) a a' haa ha
    · intro i i' hii hi a ha
      have hne : i ≠ k' := by omega
      by_cases hik : i' = k'
      · subst hik; simpa [hne] using hS'.trans (hP.F_sub i hii a ha)
      · simpa [hik, hne] using hP.nest' i i' hii (hold i' hi hik) a ha
    · intro i hi
      by_cases hik : i = k'
      · subst hik
        simp only [Function.update_self]
        calc (#X : ℝ) ≤ 2 ^ (groupLoss t h * i) * #F := hP.F_card
          _ ≤ 2 ^ (groupLoss t h * i) * (2 ^ cutLoss (2 * t) h * #S') := by gcongr
          _ = _ := by rw [pow_add]; ring
      · simpa only [Function.update_of_ne hik] using hP.S_card i (hold i hi hik)
    · calc (#X : ℝ) ≤ 2 ^ (groupLoss t h * k') * #F := hP.F_card
        _ ≤ 2 ^ (groupLoss t h * k') * (2 ^ groupLoss t h * #F') := by gcongr
        _ = _ := by rw [mul_add, mul_one, pow_add]; ring
    · intro i i' hii hi
      by_cases hik : i' = k'
      · subst hik
        by_cases h' : i = i'
        · subst h'
          simp only [Function.update_self]
          exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by norm_num))
        · simp only [Function.update_self, Function.update_of_ne h']
          calc (#(S i) : ℝ) ≤ 2 ^ (groupLoss t h * (i' - i)) * #F := hP.S_F i (by omega)
            _ ≤ 2 ^ (groupLoss t h * (i' - i)) * (2 ^ cutLoss (2 * t) h * #S') := by gcongr
            _ = _ := by rw [pow_add]; ring
      · have h' : i ≠ k' := by omega
        simpa only [Function.update_of_ne hik, Function.update_of_ne h'] using
          hP.S_S i i' hii (hold i' hi hik)
    · intro i hi
      by_cases hik : i = k'
      · subst hik
        simp only [Function.update_self]
        calc (#S' : ℝ) ≤ 2 ^ (2 * t) * #F' := hSF'
          _ ≤ _ := by
            have : 2 * t ≤ groupLoss t h * (i + 1 - i) := by
              rw [Nat.add_sub_cancel_left, mul_one]; unfold groupLoss; omega
            gcongr; norm_num
      · simp only [Function.update_of_ne hik]
        have hlt := hold i hi hik
        calc (#(S i) : ℝ) ≤ 2 ^ (groupLoss t h * (k' - i)) * #F := hP.S_F i hlt
          _ ≤ 2 ^ (groupLoss t h * (k' - i)) * (2 ^ groupLoss t h * #F') := by gcongr
          _ = _ := by
            rw [show k' + 1 - i = k' - i + 1 by omega, mul_add, mul_one, pow_add]; ring

end

end SudakovDegenerateRamsey
