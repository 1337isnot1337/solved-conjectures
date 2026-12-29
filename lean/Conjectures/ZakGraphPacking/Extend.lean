import Conjectures.ZakGraphPacking.Exchange
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum

/-!
# Extending a partial packing

`extend` completes a partial packing with few pairs when the free vertices have small degree and,
apart from a few exceptions, small weight. A small set `Y` can be kept away from a set `F`.
`extend_bounded` is the special case with the constants of the written proof.
-/

open Finset

namespace ZakGraphPacking

open SimpleGraph
open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedDecidableInType false
set_option linter.unusedFintypeInType false

/-- Constants for one round. -/
lemma exists_round_num {γ : ℝ} (h0 : 0 < γ) (h1 : γ ≤ 1) :
    ∃ K : ℕ, ∃ δ : ℝ, 0 < δ ∧ γ ^ 3 / 2500000 ≤ δ ∧ δ ≤ γ / 1000 ∧ (K : ℝ) * δ ≤ γ / 1000 ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ A k m Δ : ℕ, (A : ℝ) ≤ (1 - γ) * n + γ / 50 * n → (k : ℝ) ≤ 5 * δ * n →
        (m : ℝ) ≤ 5 * δ * n → (Δ : ℝ) ≤ δ * n →
        ∃ σ D B : ℕ, (σ : ℝ) ≤ γ / 100 * n + 1 ∧ RoundNum n (6 * n) A k m K σ Δ D B := by
  obtain ⟨K, hK, hK'⟩ : ∃ K : ℕ, 24 / γ ≤ K ∧ (K : ℝ) < 24 / γ + 1 :=
    ⟨_, Nat.le_ceil _, Nat.ceil_lt_add_one (by positivity)⟩
  have hKg : 24 ≤ K * γ := by rwa [div_le_iff₀ h0] at hK
  have K1 : (1 : ℝ) ≤ K := by nlinarith
  refine ⟨K, γ ^ 2 / (100000 * K), by positivity, ?_, ?_, ?_, ⌈1000 / γ⌉₊ + 1, ?_⟩
  · have hKg' : K * γ ≤ 25 := by
      have : (K : ℝ) * γ ≤ (24 / γ + 1) * γ := by gcongr
      have e : (24 / γ + 1) * γ = 24 + γ := by field_simp
      linarith
    rw [le_div_iff₀ (by positivity)]
    calc γ ^ 3 / 2500000 * (100000 * K) = γ ^ 2 * (K * γ) / 25 := by ring
      _ ≤ γ ^ 2 * 25 / 25 := by gcongr
      _ = γ ^ 2 := by ring
  · rw [div_le_iff₀ (by positivity)]; nlinarith [mul_nonneg h0.le (sub_nonneg.mpr K1)]
  · have : (K : ℝ) * (γ ^ 2 / (100000 * K)) = γ ^ 2 / 100000 := by field_simp
    rw [this]; nlinarith
  set δ := γ ^ 2 / (100000 * K) with hδ
  have hKδ : (K : ℝ) * δ = γ ^ 2 / 100000 := by rw [hδ]; field_simp
  have dpos : 0 < δ := by positivity
  have hδK : δ ≤ γ ^ 2 / 100000 := by nlinarith
  intro n hn A k m Δ hA hk hm hΔ
  have hnr : 1000 / γ + 1 ≤ (n : ℝ) := by
    have := Nat.le_ceil (1000 / γ)
    have h2 : ((⌈1000 / γ⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h2; linarith
  have hng : 1000 ≤ γ * n := by
    have : 1000 / γ ≤ (n : ℝ) := by linarith
    rw [div_le_iff₀ h0] at this; linarith
  have npos : (0 : ℝ) < n := by nlinarith
  refine ⟨⌈γ / 100 * n⌉₊, 6 * n / (K + 1), ⌈1000 * K / γ⌉₊, ?_, ?_, ?_, ?_⟩
  · exact (Nat.ceil_lt_add_one (by positivity)).le
  · have := Nat.lt_div_mul_add (a := 6 * n) (b := K + 1) (by omega)
    calc 6 * n < 6 * n / (K + 1) * (K + 1) + (K + 1) := this
      _ = _ := by ring
  · have e1 := Nat.le_ceil (γ / 100 * n)
    have e2 := Nat.le_ceil (1000 * K / γ)
    have : ((K * (6 * n) : ℕ) : ℝ) < ((⌈γ / 100 * n⌉₊ * (⌈1000 * K / γ⌉₊ + 1) : ℕ) : ℝ) := by
      push_cast
      calc (K : ℝ) * (6 * n) < (γ / 100 * n) * (1000 * K / γ) := by
            have : (γ / 100 * n) * (1000 * K / γ) = 10 * K * n := by field_simp; ring
            rw [this]; nlinarith [mul_pos (by linarith : (0 : ℝ) < K) npos]
        _ ≤ _ := by
            refine mul_le_mul e1 (by linarith) (by positivity) (by positivity)
    exact_mod_cast this
  · have e2 : (⌈1000 * K / γ⌉₊ : ℝ) ≤ 1000 * K / γ + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have e3 : ((6 * n / (K + 1) : ℕ) : ℝ) ≤ γ / 4 * n := by
      refine (Nat.cast_div_le (α := ℝ)).trans ?_
      push_cast
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have e4 : (⌈1000 * K / γ⌉₊ : ℝ) * Δ ≤ (γ / 100 + δ) * n := by
      calc (⌈1000 * K / γ⌉₊ : ℝ) * Δ ≤ (1000 * K / γ + 1) * (δ * n) := by gcongr
        _ = (1000 / γ * (K * δ) + δ) * n := by ring
        _ = _ := by rw [hKδ]; field_simp; ring
    have e5 : (K : ℝ) * k ≤ 5 * (γ ^ 2 / 100000) * n := by
      calc (K : ℝ) * k ≤ K * (5 * δ * n) := by gcongr
        _ = 5 * (K * δ) * n := by ring
        _ = _ := by rw [hKδ]
    have e6 : δ * n ≤ γ / 100000 * n := by
      refine mul_le_mul_of_nonneg_right (hδK.trans ?_) npos.le
      nlinarith
    have e7 : γ ^ 2 / 100000 * n ≤ γ / 100000 * n :=
      mul_le_mul_of_nonneg_right (by nlinarith) npos.le
    have : ((A + K * k + m + k + 6 * n / (K + 1) + ⌈1000 * K / γ⌉₊ * Δ : ℕ) : ℝ) < (n : ℝ) := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_add, Nat.cast_mul,
        Nat.cast_mul]
      nlinarith
    exact_mod_cast this

universe u v

variable {α : Type u} {β : Type v} [Fintype α] [Fintype β]
variable {G : SimpleGraph α} {H : SimpleGraph β} {P : Finset (α × β)}

set_option maxHeartbeats 800000 in
/-- **Extension of a partial packing.** -/
theorem extend {γ : ℝ} (h0 : 0 < γ) (h1 : γ ≤ 1) :
    ∃ δ : ℝ, 0 < δ ∧ γ ^ 3 / 2500000 ≤ δ ∧ ∃ N : ℕ, ∀ (α : Type u) (β : Type v)
      [Fintype α] [Fintype β] (G : SimpleGraph α) (H : SimpleGraph β) (P : Finset (α × β)) (n : ℕ),
      N ≤ n → Fintype.card α = n → Fintype.card β = n → IsPP G H P →
      ∑ x, G.degree x ≤ 6 * n → ∑ y, H.degree y ≤ 6 * n → (P.card : ℝ) ≤ δ * n →
      (∀ x ∈ freeL P, (G.degree x : ℝ) ≤ δ * n) → (∀ y ∈ freeR P, (H.degree y : ℝ) ≤ δ * n) →
      ∀ (Y : Finset α) (F : Finset β), Y ⊆ freeL P → (Y.card : ℝ) ≤ δ * n →
      (∀ x ∈ freeL P, (wL G H P x : ℝ) ≤ (1 - γ) * n) →
      (∀ x ∈ Y, (wL G H P x + F.card : ℝ) ≤ (1 - γ) * n) →
      (∀ y ∈ freeR P, (wR G H P y : ℝ) ≤ (1 - γ) * n) →
      (((freeL P).filter fun x => n < 100 * wL G H P x).card : ℝ) ≤ δ * n →
      (((freeR P).filter fun y => n < 100 * wR G H P y).card : ℝ) ≤ δ * n →
      ∃ f : α ≃ β, (∀ p ∈ P, f p.1 = p.2) ∧ (∀ x y, G.Adj x y → ¬ H.Adj (f x) (f y)) ∧
        ∀ y ∈ Y, f y ∉ F := by
  obtain ⟨K, δ, dpos, dge, dle, Kδ, N, hN⟩ := exists_round_num h0 h1
  refine ⟨δ, dpos, dge, max N (⌈1000 / γ⌉₊ + ⌈360 / δ ^ 2⌉₊ + 1), ?_⟩
  intro α β _ _ G H P n hn cα cβ hP sG sH cP dG dH Y F hY cY hw hwY hw' hx hx'
  have hnN := (le_max_left _ _).trans hn
  have hn2 : ((⌈1000 / γ⌉₊ + ⌈360 / δ ^ 2⌉₊ + 1 : ℕ) : ℝ) ≤ n := by
    exact_mod_cast (le_max_right _ _).trans hn
  have b1 := Nat.le_ceil (1000 / γ)
  have b2 := Nat.le_ceil (360 / δ ^ 2)
  push_cast at hn2
  have pg : 0 < 1000 / γ := by positivity
  have pd : 0 < 360 / δ ^ 2 := by positivity
  have hng : 1000 ≤ γ * n := by
    have : 1000 / γ ≤ (n : ℝ) := by linarith
    rw [div_le_iff₀ h0] at this; linarith
  have hnd : 360 ≤ n * δ ^ 2 := by
    have : 360 / δ ^ 2 ≤ (n : ℝ) := by linarith
    rwa [div_le_iff₀ (by positivity)] at this
  have npos : (0 : ℝ) < n := by nlinarith
  -- the degree threshold
  set T := Nat.sqrt (n / 10) with hT
  have T1 : (T : ℝ) * T ≤ n / 10 := by
    have h2 : T * T ≤ n / 10 := Nat.sqrt_le _
    have h3 : T * T * 10 ≤ n := by omega
    have : ((T * T * 10 : ℕ) : ℝ) ≤ n := by exact_mod_cast h3
    push_cast at this; linarith
  have T2 : (n : ℝ) / 10 ≤ (T + 1) * (T + 1) := by
    have h2 : n / 10 < (T + 1) * (T + 1) := Nat.lt_succ_sqrt _
    have h3 : n ≤ 10 * ((T + 1) * (T + 1)) := by omega
    have : (n : ℝ) ≤ ((10 * ((T + 1) * (T + 1)) : ℕ) : ℝ) := by exact_mod_cast h3
    push_cast at this; linarith
  have T3 : ((6 * n / (T + 1) : ℕ) : ℝ) ≤ δ * n := by
    refine (Nat.cast_div_le (α := ℝ)).trans ?_
    push_cast
    rw [div_le_iff₀ (by positivity)]
    have : 6 ≤ δ * (T + 1) := by
      by_contra hc
      push Not at hc
      have h2 : 0 ≤ δ * ((T : ℝ) + 1) := by positivity
      have h3 : (δ * ((T : ℝ) + 1)) * (δ * (T + 1)) < 6 * 6 := by nlinarith
      have h4 : δ ^ 2 * (n / 10) ≤ δ ^ 2 * ((T + 1) * (T + 1)) := by gcongr
      nlinarith
    nlinarith
  have T4 : 6 * n < (T + 1) * (6 * n / (T + 1) + 1) := by
    have := Nat.lt_div_mul_add (a := 6 * n) (b := T + 1) (by omega)
    calc 6 * n < 6 * n / (T + 1) * (T + 1) + (T + 1) := this
      _ = _ := by ring
  have hiG := (Nat.cast_le (α := ℝ)).mpr (card_high_le sG T4)
  have hiH := (Nat.cast_le (α := ℝ)).mpr (card_high_le sH T4)
  -- first round
  set X := Y ∪ ((freeL P).filter fun x => n < 100 * wL G H P x) ∪
    ((freeL P).filter fun x => T < G.degree x) with hX
  have cX : (X.card : ℝ) ≤ 3 * δ * n := by
    have a1 := card_union_le (Y ∪ ((freeL P).filter fun x => n < 100 * wL G H P x))
      ((freeL P).filter fun x => T < G.degree x)
    have a2 := card_union_le Y ((freeL P).filter fun x => n < 100 * wL G H P x)
    have a3 : ((freeL P).filter fun x => T < G.degree x).card ≤
        (univ.filter fun x => T < G.degree x).card := card_le_card (filter_subset_filter _
          (subset_univ _))
    have a4 := (Nat.cast_le (α := ℝ)).mpr (a1.trans (Nat.add_le_add a2 a3))
    push_cast at a4
    linarith
  have XP : X ⊆ freeL P := union_subset (union_subset hY (filter_subset _ _)) (filter_subset _ _)
  have fl0 : (0 : ℝ) ≤ (1 - γ) * n := mul_nonneg (by linarith) npos.le
  have fd0 : (0 : ℝ) ≤ δ * n := by positivity
  have flΔ := Nat.floor_le fd0
  have pdn : 0 ≤ δ * n := by positivity
  obtain ⟨σ, D, B, hσ, num⟩ := hN n hnN ⌊(1 - γ) * n⌋₊ X.card P.card ⌊δ * n⌋₊
    ((Nat.floor_le fl0).trans (by linarith [mul_pos h0 npos])) (by linarith) (by linarith) flΔ
  replace num : RoundNum (Fintype.card β) (6 * n) ⌊(1 - γ) * n⌋₊ X.card P.card K σ ⌊δ * n⌋₊ D B :=
    by rw [cβ]; exact num
  obtain ⟨Q, q1, q2, q3, q4, q5, q6⟩ := round hP XP (fun x => if x ∈ Y then F else ∅) num
    sG sH
    (fun x hx => by
      rw [Nat.le_floor_iff fl0]
      split_ifs with hxY
      · push_cast; exact hwY x hxY
      · simpa using hw x (XP hx))
    (fun x hx => by rw [Nat.le_floor_iff fd0]; exact dG x (XP hx))
    (fun x hx => by rw [Nat.le_floor_iff fd0]; exact dH x hx)
  have f1 : ∀ x ∈ freeL (P ∪ Q), x ∈ freeL P ∧ x ∉ X := fun x hx =>
    ⟨mem_freeL.mpr fun p hp => mem_freeL.mp hx p (mem_union_left _ hp), fun h => by
      rw [← q3] at h
      obtain ⟨p, hp, e⟩ := mem_image.mp h
      exact mem_freeL.mp hx p (mem_union_right _ hp) e⟩
  have f2 : ∀ y ∈ freeR (P ∪ Q), y ∈ freeR P := fun y hy =>
    mem_freeR.mpr fun p hp => mem_freeR.mp hy p (mem_union_left _ hp)
  have inc : ((σ + ⌊δ * n⌋₊ : ℕ) : ℝ) ≤ γ / 100 * n + 1 + δ * n := by push_cast; linarith
  have wR1 : ∀ y ∈ freeR (P ∪ Q), (wR G H (P ∪ Q) y : ℝ) ≤
      wR G H P y + (γ / 100 * n + 1 + δ * n) := fun y hy => by
    rw [wR_union q1, Nat.cast_add]
    have := (Nat.cast_le (α := ℝ)).mpr (q6 y hy)
    linarith
  have wL1 : ∀ x, (wL G H (P ∪ Q) x : ℝ) ≤ wL G H P x + 3 * (γ / 1000) * n := fun x => by
    rw [wL_union q1, Nat.cast_add]
    have a1 := (Nat.cast_le (α := ℝ)).mpr (wL_le (G := G) (fun p hp => (q5 p hp).1) x)
    rw [q4] at a1
    push_cast at a1
    have : (K : ℝ) * X.card ≤ K * (3 * δ * n) := by gcongr
    have a2 : (K : ℝ) * (3 * δ * n) = 3 * (K * δ) * n := by ring
    have a3 : 3 * (K * δ) * n ≤ 3 * (γ / 1000) * n := by gcongr
    linarith
  have c1 : ((P ∪ Q).card : ℝ) ≤ 4 * δ * n := by
    rw [card_union_of_disjoint q1, q4]; push_cast; linarith
  -- second round
  set Z := ((freeR (P ∪ Q)).filter fun y => n < 100 * wR G H P y) ∪
    ((freeR (P ∪ Q)).filter fun y => T < H.degree y) with hZ
  have cZ : (Z.card : ℝ) ≤ 2 * δ * n := by
    have a1 := card_union_le ((freeR (P ∪ Q)).filter fun y => n < 100 * wR G H P y)
      ((freeR (P ∪ Q)).filter fun y => T < H.degree y)
    have a2 : ((freeR (P ∪ Q)).filter fun y => n < 100 * wR G H P y).card ≤
        ((freeR P).filter fun y => n < 100 * wR G H P y).card :=
      card_le_card (filter_subset_filter _ f2)
    have a3 : ((freeR (P ∪ Q)).filter fun x => T < H.degree x).card ≤
        (univ.filter fun x => T < H.degree x).card := card_le_card (filter_subset_filter _
          (subset_univ _))
    have a4 := (Nat.cast_le (α := ℝ)).mpr (a1.trans (Nat.add_le_add a2 a3))
    push_cast at a4
    linarith
  have ZP : Z ⊆ freeR (P ∪ Q) := union_subset (filter_subset _ _) (filter_subset _ _)
  have dn : δ * n ≤ γ / 1000 * n := by gcongr
  have hA2 : 0 ≤ (1 - γ) * n + (γ / 100 * n + 1 + δ * n) := by positivity
  obtain ⟨σ', D', B', hσ', num'⟩ := hN n hnN ⌊(1 - γ) * n + (γ / 100 * n + 1 + δ * n)⌋₊
    Z.card (P ∪ Q).card ⌊δ * n⌋₊
    ((Nat.floor_le hA2).trans (by linarith)) (by linarith) (by linarith) flΔ
  replace num' : RoundNum (Fintype.card α) (6 * n)
      ⌊(1 - γ) * n + (γ / 100 * n + 1 + δ * n)⌋₊ Z.card (flip (P ∪ Q)).card K σ' ⌊δ * n⌋₊ D' B' := by
    rw [cα, card_flip]; exact num'
  obtain ⟨R, r1, r2, r3, r4, r5, r6⟩ := round q2.flip (X := Z) (by rwa [freeL_flip])
    (fun _ => ∅) num'
    sH sG
    (fun y hy => by
      rw [Nat.le_floor_iff hA2, wL_flip]
      have := wR1 y (ZP hy)
      have := hw' y (f2 y (ZP hy))
      simp only [card_empty, add_zero]; linarith)
    (fun x hx => by rw [Nat.le_floor_iff fd0]; exact dH x (f2 x (ZP hx)))
    (fun x hx => by
      rw [Nat.le_floor_iff fd0]; rw [freeR_flip] at hx; exact dG x (f1 x hx).1)
  have r2' := r2.flip
  have eR : flip (flip (P ∪ Q) ∪ R) = P ∪ Q ∪ flip R := by
    ext ⟨a, b⟩; simp only [mem_flip, mem_union]
  have r1' : Disjoint (P ∪ Q) (flip R) := by
    rw [Finset.disjoint_left] at r1 ⊢
    intro p hp hp'
    exact r1 (a := (p.2, p.1)) (by simpa using hp) (by simpa using hp')
  rw [eR] at r2'
  have g1 : ∀ x ∈ freeL (P ∪ Q ∪ flip R), x ∈ freeL (P ∪ Q) := fun x hx =>
    mem_freeL.mpr fun p hp => mem_freeL.mp hx p (mem_union_left _ hp)
  have g2 : ∀ y ∈ freeR (P ∪ Q ∪ flip R), y ∈ freeR (P ∪ Q) ∧ y ∉ Z := fun y hy =>
    ⟨mem_freeR.mpr fun p hp => mem_freeR.mp hy p (mem_union_left _ hp), fun h => by
      rw [← r3] at h
      obtain ⟨p, hp, e⟩ := mem_image.mp h
      exact mem_freeR.mp hy (p.2, p.1) (mem_union_right _ (by simpa using hp)) e⟩
  have W0 : (0 : ℝ) ≤ n / 20 := by positivity
  have gn : γ * n ≤ n := by nlinarith
  obtain ⟨f, hf, hf'⟩ := complete_of_small r2' (cα.trans cβ.symm) (T := T) (W := ⌊(n : ℝ) / 20⌋₊)
    (fun x hx => by
      by_contra hc
      push Not at hc
      have := f1 x (g1 x hx)
      exact this.2 (mem_union_right _ (mem_filter.mpr ⟨this.1, hc⟩)))
    (fun y hy => by
      by_contra hc
      push Not at hc
      have := g2 y hy
      exact this.2 (mem_union_right _ (mem_filter.mpr ⟨this.1, hc⟩)))
    (fun x hx => by
      have a1 := f1 x (g1 x hx)
      have a2 : 100 * wL G H P x ≤ n := by
        by_contra hc
        push Not at hc
        exact a1.2 (mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨a1.1, hc⟩)))
      have a2' : (100 : ℝ) * wL G H P x ≤ n := by exact_mod_cast a2
      have a3 := wL1 x
      have a4 := (Nat.cast_le (α := ℝ)).mpr (r6 x (by
        rw [← freeL_flip, eR]; exact hx))
      rw [← wL_flip] at a4
      rw [Nat.le_floor_iff W0, wL_union r1']
      push_cast at a4 ⊢
      linarith only [a2', a3, a4, hσ', flΔ, dn, gn, hng])
    (fun y hy => by
      have a1 := g2 y hy
      have a2 : 100 * wR G H P y ≤ n := by
        by_contra hc
        push Not at hc
        exact a1.2 (mem_union_left _ (mem_filter.mpr ⟨a1.1, hc⟩))
      have a2' : (100 : ℝ) * wR G H P y ≤ n := by exact_mod_cast a2
      have a3 := wR1 y a1.1
      have a4 := (Nat.cast_le (α := ℝ)).mpr (wL_le (G := H) (fun p hp => (r5 p hp).1) y)
      rw [r4] at a4
      push_cast at a4
      have a5 : (K : ℝ) * Z.card ≤ K * (2 * δ * n) := by gcongr
      have a6 : (K : ℝ) * (2 * δ * n) = 2 * (K * δ) * n := by ring
      have a7 : 2 * (K * δ) * n ≤ 2 * (γ / 1000) * n := by gcongr
      rw [Nat.le_floor_iff W0, wR_union r1', wR_flip]
      push_cast
      linarith only [a2', a3, a4, a5, a6, a7, dn, gn, hng])
    (by
      have a1 := Nat.floor_le W0
      have a2 : ((P ∪ Q ∪ flip R).card : ℝ) ≤ 6 * δ * n := by
        rw [card_union_of_disjoint r1', card_flip, r4]; push_cast; linarith only [c1, cZ]
      have : ((2 * ⌊(n : ℝ) / 20⌋₊ + 2 * (T * T) + 2 + (P ∪ Q ∪ flip R).card : ℕ) : ℝ) < n := by
        push_cast; linarith only [a1, a2, T1, dn, gn, hng]
      rw [cα]
      exact_mod_cast this)
  refine ⟨f, fun p hp => hf p (mem_union_left _ (mem_union_left _ hp)), hf', fun y hy => ?_⟩
  have : y ∈ Q.image Prod.fst := by
    rw [q3]; exact mem_union_left _ (mem_union_left _ hy)
  obtain ⟨p, hp, rfl⟩ := mem_image.mp this
  rw [hf p (mem_union_left _ (mem_union_right _ hp))]
  have := (q5 p hp).2
  rwa [ite_eq_left hy] at this

/-- The auxiliary assertion of the written proof: a partial packing with a bounded number of pairs
extends when both graphs have at most `3n` edges and every free vertex has degree at most
`n / 10 ^ 7` and weight at most `n / 100`. -/
theorem extend_bounded (c : ℕ) :
    ∃ N : ℕ, ∀ (α : Type u) (β : Type v) [Fintype α] [Fintype β] (G : SimpleGraph α)
      (H : SimpleGraph β) (P : Finset (α × β)) (n : ℕ), N ≤ n → Fintype.card α = n →
      Fintype.card β = n → IsPP G H P → P.card ≤ c →
      G.edgeFinset.card ≤ 3 * n → H.edgeFinset.card ≤ 3 * n →
      (∀ x ∈ freeL P, (G.degree x : ℝ) ≤ 1 / 10 ^ 7 * n) →
      (∀ y ∈ freeR P, (H.degree y : ℝ) ≤ 1 / 10 ^ 7 * n) →
      (∀ x ∈ freeL P, (wL G H P x : ℝ) ≤ n / 100) →
      (∀ y ∈ freeR P, (wR G H P y : ℝ) ≤ n / 100) →
      ∃ f : α ≃ β, (∀ p ∈ P, f p.1 = p.2) ∧ ∀ x y, G.Adj x y → ¬ H.Adj (f x) (f y) := by
  obtain ⟨δ, d0, d1, N, hN⟩ := extend.{u, v} (γ := 99 / 100) (by norm_num) (by norm_num)
  obtain ⟨N', hN'⟩ := exists_nat_ge (c / δ)
  refine ⟨N + N', fun α β _ _ G H P n hn cα cβ hP cP eG eH dG dH wG wH => ?_⟩
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have d2 : 1 / 10 ^ 7 * (n : ℝ) ≤ δ * n :=
    mul_le_mul_of_nonneg_right (le_trans (by norm_num) d1) n0
  have hc : (P.card : ℝ) ≤ δ * n := by
    have h1 : (P.card : ℝ) ≤ c := by exact_mod_cast cP
    have h2 : (c / δ : ℝ) ≤ n := hN'.trans (by exact_mod_cast (by omega : N' ≤ n))
    rw [div_le_iff₀ d0] at h2
    linarith
  have e0 : ∀ m : ℕ, (m : ℝ) ≤ n / 100 → ¬ n < 100 * m := fun m h h' => by
    have : (n : ℝ) < 100 * m := by exact_mod_cast h'
    linarith
  have z1 : ((freeL P).filter fun x => n < 100 * wL G H P x) = ∅ :=
    filter_eq_empty_iff.mpr fun x hx => e0 _ (wG x hx)
  have z2 : ((freeR P).filter fun x => n < 100 * wR G H P x) = ∅ :=
    filter_eq_empty_iff.mpr fun x hx => e0 _ (wH x hx)
  obtain ⟨f, f1, f2, -⟩ := hN α β G H P n (by omega) cα cβ hP
    (by rw [G.sum_degrees_eq_twice_card_edges]; omega)
    (by rw [H.sum_degrees_eq_twice_card_edges]; omega) hc
    (fun x hx => (dG x hx).trans d2) (fun x hx => (dH x hx).trans d2) ∅ ∅ (by simp)
    (by simp; positivity) (fun x hx => (wG x hx).trans (by linarith)) (by simp)
    (fun x hx => (wH x hx).trans (by linarith)) (by rw [z1]; simp; positivity)
    (by rw [z2]; simp; positivity)
  exact ⟨f, f1, f2⟩

end

end ZakGraphPacking
