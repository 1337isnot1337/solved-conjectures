import Conjectures.ErdosBalogDistinctCircumradii.Growth
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/-!
# Growth for the bilinear form of a noncentral pole

For `a, b ≠ 0` with `a ^ 2 ≠ b ^ 2`, the values
`a * cos u * cos t + b * sin u * sin t` over distinct `u, t` in a set of `s` parameters in
`[0, π)` fill a set of size at least a constant times `s ^ (7 / 6)`.
-/

namespace ErdosBalogDistinctCircumradii

open Finset Real

noncomputable section

/-- The bilinear form in the points of the unit circle with parameters `u` and `t`. -/
def bil (a b u t : ℝ) : ℝ := a * (cos u * cos t) + b * (sin u * sin t)

theorem bil_continuous (a b u : ℝ) : Continuous (bil a b u) := by unfold bil; fun_prop

theorem sin_sub_ne_zero {x y : ℝ} (hx : x ∈ Set.Ico 0 π) (hy : y ∈ Set.Ico 0 π) (h : x ≠ y) :
    sin (y - x) ≠ 0 := by
  rcases lt_or_gt_of_ne h with h | h
  · exact (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hx.1, hy.2])).ne'
  · have := sin_pos_of_pos_of_lt_pi (x := x - y) (by linarith) (by linarith [hy.1, hx.2])
    rw [show y - x = -(x - y) by ring, sin_neg]
    exact neg_ne_zero.mpr this.ne'

/-- A nonzero linear form takes a value at most twice on a half circle. -/
theorem linear_twoValued {A B : ℝ} (hAB : A ≠ 0 ∨ B ≠ 0) :
    TwoValued (Set.Ico 0 π) fun t => A * cos t + B * sin t := by
  rintro x hx y hy z hz hxy hxz hyz ⟨h1, h2⟩
  dsimp only at h1 h2
  have half : ∀ {u v : ℝ}, u ∈ Set.Ico 0 π → v ∈ Set.Ico 0 π → u ≠ v → sin ((v - u) / 2) ≠ 0 := by
    intro u v hu hv h
    rcases lt_or_gt_of_ne h with h | h
    · exact (sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hu.1, hv.2])).ne'
    · have := sin_pos_of_pos_of_lt_pi (x := (u - v) / 2) (by linarith) (by linarith [hv.1, hu.2])
      rw [show (v - u) / 2 = -((u - v) / 2) by ring, sin_neg]
      exact neg_ne_zero.mpr this.ne'
  have e1 : A * (cos y - cos x) + B * (sin y - sin x) = 0 := by linear_combination -h1
  have e2 : A * (cos z - cos x) + B * (sin z - sin x) = 0 := by linear_combination -h1 - h2
  have hdet : (cos y - cos x) * (sin z - sin x) - (sin y - sin x) * (cos z - cos x) =
      4 * sin ((y - x) / 2) * sin ((z - x) / 2) * sin ((z - y) / 2) := by
    rw [cos_sub_cos, cos_sub_cos, sin_sub_sin, sin_sub_sin,
      show (z - y) / 2 = (z + x) / 2 - (y + x) / 2 by ring, sin_sub]
    ring
  have hne := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0)
    (half hx hy hxy)) (half hx hz hxz)) (half hy hz hyz)
  rw [← hdet] at hne
  rcases hAB with h | h
  · refine hne ((mul_eq_zero.mp ?_).resolve_left h)
    linear_combination (sin z - sin x) * e1 - (sin y - sin x) * e2
  · refine hne ((mul_eq_zero.mp ?_).resolve_left h)
    linear_combination (cos y - cos x) * e2 - (cos z - cos x) * e1

theorem bil_twoValued {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (u : ℝ) :
    TwoValued (Set.Ico 0 π) (bil a b u) := by
  have h : TwoValued (Set.Ico 0 π) fun t => (a * cos u) * cos t + (b * sin u) * sin t := by
    apply linear_twoValued
    by_contra hc
    push Not at hc
    have h1 := (mul_eq_zero.mp hc.1).resolve_left ha
    have h2 := (mul_eq_zero.mp hc.2).resolve_left hb
    have := sin_sq_add_cos_sq u
    rw [h1, h2] at this; norm_num at this
  convert h using 2
  unfold bil; ring

/-- A binary quadratic form that vanishes at three pairwise nonproportional vectors is zero. -/
theorem quad_zero {a b c m₁ n₁ m₂ n₂ m₃ n₃ : ℝ} (h1 : a * m₁ ^ 2 + b * (m₁ * n₁) + c * n₁ ^ 2 = 0)
    (h2 : a * m₂ ^ 2 + b * (m₂ * n₂) + c * n₂ ^ 2 = 0)
    (h3 : a * m₃ ^ 2 + b * (m₃ * n₃) + c * n₃ ^ 2 = 0) (h12 : m₁ * n₂ - m₂ * n₁ ≠ 0)
    (h13 : m₁ * n₃ - m₃ * n₁ ≠ 0) (h23 : m₂ * n₃ - m₃ * n₂ ≠ 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have hD := mul_ne_zero (mul_ne_zero h12 h13) h23
  refine ⟨(mul_eq_zero.mp ?_).resolve_right hD, (mul_eq_zero.mp ?_).resolve_right hD,
    (mul_eq_zero.mp ?_).resolve_right hD⟩
  · linear_combination (m₂ * n₂ * n₃ ^ 2 - n₂ ^ 2 * (m₃ * n₃)) * h1 -
      (m₁ * n₁ * n₃ ^ 2 - n₁ ^ 2 * (m₃ * n₃)) * h2 + (m₁ * n₁ * n₂ ^ 2 - n₁ ^ 2 * (m₂ * n₂)) * h3
  · linear_combination -(m₂ ^ 2 * n₃ ^ 2 - n₂ ^ 2 * m₃ ^ 2) * h1 +
      (m₁ ^ 2 * n₃ ^ 2 - n₁ ^ 2 * m₃ ^ 2) * h2 - (m₁ ^ 2 * n₂ ^ 2 - n₁ ^ 2 * m₂ ^ 2) * h3
  · linear_combination (m₂ ^ 2 * (m₃ * n₃) - m₂ * n₂ * m₃ ^ 2) * h1 -
      (m₁ ^ 2 * (m₃ * n₃) - m₁ * n₁ * m₃ ^ 2) * h2 + (m₁ ^ 2 * (m₂ * n₂) - m₁ * n₁ * m₂ ^ 2) * h3

/-- A linear image of the unit circle that is known at three points in general position
determines the lengths of its two rows. -/
theorem row_lengths {X₁ X₂ Y₁ Y₂ X₁' X₂' Y₁' Y₂' : ℝ} (hd : X₁ * Y₂ - X₂ * Y₁ ≠ 0)
    (hd' : X₁' * Y₂' - X₂' * Y₁' ≠ 0) {c s c' s' : Fin 3 → ℝ}
    (hc : ∀ i, s i ^ 2 + c i ^ 2 = 1) (hc' : ∀ i, s' i ^ 2 + c' i ^ 2 = 1)
    (hX : ∀ i, X₁ * c i + X₂ * s i = X₁' * c' i + X₂' * s' i)
    (hY : ∀ i, Y₁ * c i + Y₂ * s i = Y₁' * c' i + Y₂' * s' i)
    (h01 : c 0 * s 1 - s 0 * c 1 ≠ 0) (h02 : c 0 * s 2 - s 0 * c 2 ≠ 0)
    (h12 : c 1 * s 2 - s 1 * c 2 ≠ 0) :
    X₁ ^ 2 + X₂ ^ 2 = X₁' ^ 2 + X₂' ^ 2 ∧ Y₁ ^ 2 + Y₂ ^ 2 = Y₁' ^ 2 + Y₂' ^ 2 := by
  set δ := X₁ * Y₂ - X₂ * Y₁ with hδ
  set δ' := X₁' * Y₂' - X₂' * Y₁' with hδ'
  have rel : ∀ i, (Y₁ ^ 2 + Y₂ ^ 2) * (X₁ * c i + X₂ * s i) ^ 2 -
      2 * (X₁ * Y₁ + X₂ * Y₂) * ((X₁ * c i + X₂ * s i) * (Y₁ * c i + Y₂ * s i)) +
      (X₁ ^ 2 + X₂ ^ 2) * (Y₁ * c i + Y₂ * s i) ^ 2 = δ ^ 2 := by
    intro i; rw [hδ]
    linear_combination (X₁ * Y₂ - X₂ * Y₁) ^ 2 * hc i
  have rel' : ∀ i, (Y₁' ^ 2 + Y₂' ^ 2) * (X₁ * c i + X₂ * s i) ^ 2 -
      2 * (X₁' * Y₁' + X₂' * Y₂') * ((X₁ * c i + X₂ * s i) * (Y₁ * c i + Y₂ * s i)) +
      (X₁' ^ 2 + X₂' ^ 2) * (Y₁ * c i + Y₂ * s i) ^ 2 = δ' ^ 2 := by
    intro i; rw [hδ', hX i, hY i]
    linear_combination (X₁' * Y₂' - X₂' * Y₁') ^ 2 * hc' i
  have form : ∀ i, ((Y₁ ^ 2 + Y₂ ^ 2) * δ' ^ 2 - (Y₁' ^ 2 + Y₂' ^ 2) * δ ^ 2) *
        (X₁ * c i + X₂ * s i) ^ 2 +
      (-2 * (X₁ * Y₁ + X₂ * Y₂) * δ' ^ 2 + 2 * (X₁' * Y₁' + X₂' * Y₂') * δ ^ 2) *
        ((X₁ * c i + X₂ * s i) * (Y₁ * c i + Y₂ * s i)) +
      ((X₁ ^ 2 + X₂ ^ 2) * δ' ^ 2 - (X₁' ^ 2 + X₂' ^ 2) * δ ^ 2) *
        (Y₁ * c i + Y₂ * s i) ^ 2 = 0 := by
    intro i; linear_combination δ' ^ 2 * rel i - δ ^ 2 * rel' i
  have nd : ∀ i j, c i * s j - s i * c j ≠ 0 → (X₁ * c i + X₂ * s i) * (Y₁ * c j + Y₂ * s j) -
      (X₁ * c j + X₂ * s j) * (Y₁ * c i + Y₂ * s i) ≠ 0 := by
    intro i j h
    have : (X₁ * c i + X₂ * s i) * (Y₁ * c j + Y₂ * s j) -
      (X₁ * c j + X₂ * s j) * (Y₁ * c i + Y₂ * s i) = δ * (c i * s j - s i * c j) := by
      rw [hδ]; ring
    rw [this]; exact mul_ne_zero hd h
  obtain ⟨q1, q2, q3⟩ := quad_zero (form 0) (form 1) (form 2) (nd 0 1 h01) (nd 0 2 h02) (nd 1 2 h12)
  have dd : δ' ^ 2 = δ ^ 2 := by
    have g : δ ^ 2 * δ' ^ 2 * (δ' ^ 2 - δ ^ 2) = 0 := by
      have l1 : δ ^ 2 = (X₁ ^ 2 + X₂ ^ 2) * (Y₁ ^ 2 + Y₂ ^ 2) - (X₁ * Y₁ + X₂ * Y₂) ^ 2 := by
        rw [hδ]; ring
      have l2 : δ' ^ 2 = (X₁' ^ 2 + X₂' ^ 2) * (Y₁' ^ 2 + Y₂' ^ 2) -
          (X₁' * Y₁' + X₂' * Y₂') ^ 2 := by rw [hδ']; ring
      have p1 : (Y₁ ^ 2 + Y₂ ^ 2) * δ' ^ 2 = (Y₁' ^ 2 + Y₂' ^ 2) * δ ^ 2 := by linarith
      have p2 : (X₁ * Y₁ + X₂ * Y₂) * δ' ^ 2 = (X₁' * Y₁' + X₂' * Y₂') * δ ^ 2 := by linarith
      have p3 : (X₁ ^ 2 + X₂ ^ 2) * δ' ^ 2 = (X₁' ^ 2 + X₂' ^ 2) * δ ^ 2 := by linarith
      have : δ ^ 2 * (δ' ^ 2) ^ 2 = δ' ^ 2 * (δ ^ 2) ^ 2 := by
        calc δ ^ 2 * (δ' ^ 2) ^ 2 = ((X₁ ^ 2 + X₂ ^ 2) * δ' ^ 2) * ((Y₁ ^ 2 + Y₂ ^ 2) * δ' ^ 2) -
              ((X₁ * Y₁ + X₂ * Y₂) * δ' ^ 2) ^ 2 := by
              linear_combination (δ' ^ 2) ^ 2 * l1
          _ = δ' ^ 2 * (δ ^ 2) ^ 2 := by
              rw [p1, p2, p3]; linear_combination -(δ ^ 2) ^ 2 * l2
      linear_combination this
    have := (mul_eq_zero.mp g).resolve_left (mul_ne_zero (pow_ne_zero 2 hd) (pow_ne_zero 2 hd'))
    linarith
  rw [dd] at q1 q3
  have hδ2 := pow_ne_zero 2 hd
  constructor
  · have : (X₁ ^ 2 + X₂ ^ 2 - (X₁' ^ 2 + X₂' ^ 2)) * δ ^ 2 = 0 := by linear_combination q3
    linarith [(mul_eq_zero.mp this).resolve_right hδ2]
  · have : (Y₁ ^ 2 + Y₂ ^ 2 - (Y₁' ^ 2 + Y₂' ^ 2)) * δ ^ 2 = 0 := by linear_combination q1
    linarith [(mul_eq_zero.mp this).resolve_right hδ2]

theorem eq_or_reflect {x y : ℝ} (hx : x ∈ Set.Ico 0 π) (hy : y ∈ Set.Ico 0 π)
    (h : cos y ^ 2 = cos x ^ 2) : y = x ∨ y = π - x := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp h with h | h
  · exact Or.inl (injOn_cos ⟨hy.1, hy.2.le⟩ ⟨hx.1, hx.2.le⟩ h)
  · rw [← cos_pi_sub] at h
    exact Or.inr (injOn_cos ⟨hy.1, hy.2.le⟩ ⟨by linarith [hx.2], by linarith [hx.1]⟩ h)

open Classical in
/-- Ordered triples of distinct elements. -/
def distinctTriples (T : Finset ℝ) : Finset (Fin 3 → ℝ) :=
  (Fintype.piFinset fun _ => T).filter fun f => f 0 ≠ f 1 ∧ f 0 ≠ f 2 ∧ f 1 ≠ f 2

theorem distinctTriples_card {T : Finset ℝ} (hT : 40 ≤ T.card) :
    T.card ^ 3 ≤ 2 * (distinctTriples T).card := by
  classical
  have key : ∀ i j k : Fin 3, (∀ l : Fin 3, l = i ∨ l = j ∨ l = k) →
      ((Fintype.piFinset fun _ : Fin 3 => T).filter fun f => f i = f j).card ≤ T.card ^ 2 := by
    intro i j k h
    rw [pow_two, ← card_product]
    refine card_le_card_of_injOn (fun f => (f i, f k)) ?_ ?_
    · intro f hf
      have := Fintype.mem_piFinset.mp (mem_filter.mp hf).1
      exact mem_product.mpr ⟨this i, this k⟩
    · intro f hf g hg hfg
      have h1 := congrArg Prod.fst hfg
      have h2 := congrArg Prod.snd hfg
      dsimp only at h1 h2
      have h3 := (mem_filter.mp hf).2
      have h4 := (mem_filter.mp hg).2
      ext l
      rcases h l with rfl | rfl | rfl
      · exact h1
      · rw [← h3, ← h4, h1]
      · exact h2
  have hcover : (Fintype.piFinset fun _ : Fin 3 => T) ⊆ distinctTriples T ∪
      (((Fintype.piFinset fun _ : Fin 3 => T).filter fun f => f 0 = f 1) ∪
      (((Fintype.piFinset fun _ : Fin 3 => T).filter fun f => f 0 = f 2) ∪
      ((Fintype.piFinset fun _ : Fin 3 => T).filter fun f => f 1 = f 2))) := by
    intro f hf
    simp only [distinctTriples, mem_union, mem_filter, hf, true_and]
    tauto
  have h0 := card_le_card hcover
  rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin] at h0
  have h1 := h0.trans ((card_union_le _ _).trans (Nat.add_le_add_left ((card_union_le _ _).trans
    (Nat.add_le_add_left (card_union_le _ _) _)) _))
  have k1 := key 0 1 2 (by decide)
  have k2 := key 0 2 1 (by decide)
  have k3 := key 1 2 0 (by decide)
  have : 40 * T.card ^ 2 ≤ T.card ^ 3 := by
    rw [pow_succ T.card 2, mul_comm]; exact Nat.mul_le_mul_left _ hT
  omega

/-- The growth estimate used for a set with many points on a circle. -/
theorem bil_growth {a b : ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hab : a ^ 2 ≠ b ^ 2) {T X : Finset ℝ} {K : ℕ}
    (hK : X.card ≤ K) (hT : ∀ t ∈ T, t ∈ Set.Ico 0 π) (hX : ∀ u ∈ T, ∀ t ∈ T, t ≠ u → bil a b u t ∈ X)
    (hs : 40 ≤ T.card) (hsK : T.card ≤ 4 * K) :
    T.card ^ 7 ≤ 36799488 * K ^ 6 := by
  classical
  have h := growth (k := 3) le_rfl hT (distinctTriples T) (consec T) subset_rfl
    (fun f j => bil a b (f j)) (fun f j => bil_continuous a b (f j))
    (fun f _ j => bil_twoValued ha hb (f j)) (fun f j => f j) (fun _ => X) K (fun _ => hK)
    (fun f hf j t ht hne => hX _ (Fintype.mem_piFinset.mp (mem_filter.mp hf).1 j) t ht hne) 4 ?_
    ((card_le_consec T).trans (by omega)) hs hsK
  · have h3 := distinctTriples_card hs
    have := Nat.mul_le_mul_right (T.card ^ 4) h3
    calc T.card ^ 7 = T.card ^ 3 * T.card ^ 4 := by ring
      _ ≤ 2 * (distinctTriples T).card * T.card ^ 4 := this
      _ = 2 * ((distinctTriples T).card * T.card ^ (3 + 1)) := by ring
      _ ≤ 2 * (2 * 4 * (132 * K ^ 2) ^ 3) := Nat.mul_le_mul_left _ h
      _ = _ := by ring
  · intro S hS hval
    rcases S.eq_empty_or_nonempty with rfl | ⟨s0, hs0⟩
    · simp
    have data : ∀ s ∈ S, (∀ j, s.1 j ∈ Set.Ico 0 π) ∧ s.1 0 ≠ s.1 1 ∧ s.1 0 ≠ s.1 2 ∧
        s.1 1 ≠ s.1 2 ∧ s.2.1 ∈ Set.Ico 0 π ∧ s.2.2 ∈ Set.Ico 0 π ∧ s.2.1 ≠ s.2.2 := by
      intro s hs
      obtain ⟨h1, h2⟩ := mem_product.mp (hS hs)
      obtain ⟨h1, h3, h4, h5⟩ := mem_filter.mp h1
      obtain ⟨m1, m2, m3, -⟩ := mem_consec.mp h2
      exact ⟨fun j => hT _ (Fintype.mem_piFinset.mp h1 j), h3, h4, h5, hT _ m1, hT _ m2, m3.ne⟩
    have hδ : ∀ s ∈ S, (a * cos s.2.1) * (b * sin s.2.2) - (b * sin s.2.1) * (a * cos s.2.2) ≠ 0 := by
      intro s hs
      obtain ⟨-, -, -, -, g1, g2, g3⟩ := data s hs
      have : (a * cos s.2.1) * (b * sin s.2.2) - (b * sin s.2.1) * (a * cos s.2.2) =
          a * b * sin (s.2.2 - s.2.1) := by rw [sin_sub]; ring
      rw [this]
      exact mul_ne_zero (mul_ne_zero ha hb) (sin_sub_ne_zero g1 g2 g3)
    have vals : ∀ s ∈ S, ∀ s' ∈ S, ∀ j,
        (a * cos s.2.1) * cos (s.1 j) + (b * sin s.2.1) * sin (s.1 j) =
          (a * cos s'.2.1) * cos (s'.1 j) + (b * sin s'.2.1) * sin (s'.1 j) ∧
        (a * cos s.2.2) * cos (s.1 j) + (b * sin s.2.2) * sin (s.1 j) =
          (a * cos s'.2.2) * cos (s'.1 j) + (b * sin s'.2.2) * sin (s'.1 j) := by
      intro s hs s' hs' j
      obtain ⟨h1, h2⟩ := hval s hs s' hs' j
      unfold bil at h1 h2
      exact ⟨by linear_combination h1, by linear_combination h2⟩
    have hsq : ∀ s ∈ S, cos s.2.1 ^ 2 = cos s0.2.1 ^ 2 ∧ cos s.2.2 ^ 2 = cos s0.2.2 ^ 2 := by
      intro s hs
      obtain ⟨g0, g1, g2, g3, -⟩ := data s hs
      have dt : ∀ i j, s.1 i ≠ s.1 j →
          cos (s.1 i) * sin (s.1 j) - sin (s.1 i) * cos (s.1 j) ≠ 0 := by
        intro i j h
        have := sin_sub_ne_zero (g0 i) (g0 j) h
        rw [sin_sub] at this
        intro h0; exact this (by linear_combination h0)
      obtain ⟨r1, r2⟩ := row_lengths (hδ s hs) (hδ s0 hs0)
        (c := fun j => cos (s.1 j)) (s := fun j => sin (s.1 j))
        (c' := fun j => cos (s0.1 j)) (s' := fun j => sin (s0.1 j))
        (fun j => sin_sq_add_cos_sq _) (fun j => sin_sq_add_cos_sq _)
        (fun j => (vals s hs s0 hs0 j).1) (fun j => (vals s hs s0 hs0 j).2)
        (dt 0 1 g1) (dt 0 2 g2) (dt 1 2 g3)
      have hne := sub_ne_zero.mpr hab
      constructor
      · have := sin_sq_add_cos_sq s.2.1; have h' := sin_sq_add_cos_sq s0.2.1
        have : (a ^ 2 - b ^ 2) * (cos s.2.1 ^ 2 - cos s0.2.1 ^ 2) = 0 := by
          linear_combination r1 - b ^ 2 * this + b ^ 2 * h'
        linarith [(mul_eq_zero.mp this).resolve_left hne]
      · have := sin_sq_add_cos_sq s.2.2; have h' := sin_sq_add_cos_sq s0.2.2
        have : (a ^ 2 - b ^ 2) * (cos s.2.2 ^ 2 - cos s0.2.2 ^ 2) = 0 := by
          linear_combination r2 - b ^ 2 * this + b ^ 2 * h'
        linarith [(mul_eq_zero.mp this).resolve_left hne]
    calc S.card ≤ (({s0.2.1, π - s0.2.1} : Finset ℝ) ×ˢ ({s0.2.2, π - s0.2.2} : Finset ℝ)).card := by
          refine card_le_card_of_injOn (fun s => s.2) ?_ ?_
          · intro s hs
            obtain ⟨-, -, -, -, g1, g2, -⟩ := data s hs
            obtain ⟨-, -, -, -, g1', g2', -⟩ := data s0 hs0
            refine mem_product.mpr ⟨?_, ?_⟩
            · simpa using eq_or_reflect g1' g1 (hsq s hs).1
            · simpa using eq_or_reflect g2' g2 (hsq s hs).2
          · intro s hs s' hs' hss
            refine Prod.ext (funext fun j => ?_) hss
            have hd := hδ s hs
            obtain ⟨v1, v2⟩ := vals s hs s' hs' j
            dsimp only at hss
            rw [← hss] at v1 v2
            have hcos : cos (s.1 j) = cos (s'.1 j) := by
              have : ((a * cos s.2.1) * (b * sin s.2.2) - (b * sin s.2.1) * (a * cos s.2.2)) *
                  (cos (s.1 j) - cos (s'.1 j)) = 0 := by
                linear_combination (b * sin s.2.2) * v1 - (b * sin s.2.1) * v2
              linarith [(mul_eq_zero.mp this).resolve_left hd]
            have m1 := (data s hs).1 j
            have m2 := (data s' hs').1 j
            exact injOn_cos ⟨m1.1, m1.2.le⟩ ⟨m2.1, m2.2.le⟩ hcos
      _ ≤ 2 * 2 := by rw [card_product]; exact Nat.mul_le_mul card_le_two card_le_two
      _ = 4 := rfl

end

end ErdosBalogDistinctCircumradii
