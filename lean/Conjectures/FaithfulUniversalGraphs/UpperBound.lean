import Conjectures.FaithfulUniversalGraphs.Classes
import Conjectures.FaithfulUniversalGraphs.KostochkaThomason
import Conjectures.FaithfulUniversalGraphs.Parameters
import Conjectures.FaithfulUniversalGraphs.Words

/-!
# The number of isomorphism classes

* `arcs_le_sqrt_log`: the theorem of Kostochka and Thomason with an explicit constant.
* `card_cliques_le_sqrt_log`: the bound for the number of cliques that follows from it.
* `lemma_seven`: `log g(n) ≤ λ n - n ^ (3 / 4)` with `λ = C₁ t (log t) ^ (3 / 2)`, for large `t` and all `n ≥ 1`.
* `numClasses_le_two_pow`: `n g(n) ≤ 2 ^ (C t (log t) ^ (3 / 2) n)` for all `t ≥ 4` and all `n`.
-/

namespace FaithfulUniversalGraphs

open Finset SimpleGraph Filter
open scoped Classical

universe u

open PathwidthFourBlowups KrillMinorClass ApexForestBlowups

variable {t n : ℕ}

/-- The number `s` in the proof of the theorem of Kostochka and Thomason. -/
lemma exists_size (ht : 2 ≤ t) : ∃ s : ℕ, 0 < s ∧ (t : ℝ) * (8 * (3 / 4) ^ s) ^ s < 1 / 2 ∧
    (s : ℝ) ≤ 20 * √(Real.logb 2 t) := by
  have htR : (2 : ℝ) ≤ t := by exact_mod_cast ht
  obtain ⟨L, hL⟩ : ∃ L, L = Real.logb 2 (t : ℝ) := ⟨_, rfl⟩
  have hL1 : 1 ≤ L := by
    rw [hL, Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]; exact htR
  have hpow : (2 : ℝ) ^ L = t := by rw [hL]; exact Real.rpow_logb (by norm_num) (by norm_num) (by linarith)
  have hsq : √L ^ 2 = L := Real.sq_sqrt (by linarith)
  have hsq1 : 1 ≤ √L := Real.one_le_sqrt.2 hL1
  let k := ⌈√L⌉₊ + 2
  have hk1 : √L + 2 ≤ k := by push_cast [k]; linarith [Nat.le_ceil √L]
  have hk2 : (k : ℝ) < √L + 3 := by push_cast [k]; linarith [Nat.ceil_lt_add_one (Real.sqrt_nonneg L)]
  clear_value k
  have hk3 : 3 ≤ k := by
    have : (3 : ℝ) ≤ k := by linarith
    exact_mod_cast this
  refine ⟨5 * k, by omega, ?_, ?_⟩
  · have h1 : 8 * (3 / 4 : ℝ) ^ (5 * k) ≤ (1 / 2) ^ k := by
      have h2 : (3 / 4 : ℝ) ^ (5 * k) ≤ (1 / 4) ^ k := by
        rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) (by norm_num) k
      have h3 : (1 / 2 : ℝ) ^ k ≤ (1 / 2) ^ 3 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk3
      have h4 : (1 / 4 : ℝ) ^ k = (1 / 2) ^ k * (1 / 2) ^ k := by rw [← mul_pow]; norm_num
      have h5 : (0 : ℝ) < (1 / 2) ^ k := by positivity
      nlinarith
    calc (t : ℝ) * (8 * (3 / 4) ^ (5 * k)) ^ (5 * k) ≤ t * ((1 / 2) ^ k) ^ (5 * k) := by gcongr
      _ = 2 ^ L * 2 ^ (-(5 * k ^ 2 : ℝ)) := by
          rw [hpow, ← pow_mul, one_div, inv_pow, Real.rpow_neg (by norm_num), ← Real.rpow_natCast]
          congr 3; push_cast; ring
      _ = 2 ^ (L + -(5 * k ^ 2)) := (Real.rpow_add (by norm_num) _ _).symm
      _ < 2 ^ (-1 : ℝ) := by
          refine Real.rpow_lt_rpow_of_exponent_lt (by norm_num) ?_
          nlinarith
      _ = 1 / 2 := by rw [Real.rpow_neg_one]; norm_num
  · rw [← hL]; push_cast; linarith

/-- **The theorem of Kostochka and Thomason**: a graph with `N` vertices and without a `K_t` minor has at most
`480 t √(log t) N` edges. -/
theorem arcs_le_sqrt_log (ht : 2 ≤ t) {V : Type u} [Fintype V] {G : SimpleGraph V} (hG : NoMinor t G) :
    (G.edgeSet.ncard : ℝ) ≤ 480 * t * √(Real.logb 2 t) * Fintype.card V := by
  obtain ⟨s, hs0, hs, hs1⟩ := exists_size ht
  have h1 := arcs_le hs0 hs hG
  rw [arcs_eq] at h1
  have h2 : (2 * G.edgeSet.ncard : ℝ) ≤ 48 * s * t * Fintype.card V := by exact_mod_cast h1
  have h3 : 48 * (s : ℝ) * t * Fintype.card V ≤ 48 * (20 * √(Real.logb 2 t)) * t * Fintype.card V := by gcongr
  linarith

/-- **The number of cliques**, with the better constant: a graph with `N` vertices and without a `K_t` minor has at
most `2 ^ (960 t √(log t) + 1) N` nonempty cliques. -/
theorem card_cliques_le_sqrt_log (ht : 2 ≤ t) {V : Type u} [Fintype V] {G : SimpleGraph V} (hG : NoMinor t G) :
    ((cliquesIn G univ).card : ℝ) ≤ 2 ^ (960 * t * √(Real.logb 2 t) + 1) * Fintype.card V := by
  obtain ⟨x, hx⟩ : ∃ x, x = 960 * t * √(Real.logb 2 t) := ⟨_, rfl⟩
  have hx0 : 0 ≤ x := hx ▸ by positivity
  have key : ∀ W : Finset V, W.Nonempty → ∃ v ∈ W, (W.filter (G.Adj v)).card < ⌊x⌋₊ + 1 := by
    intro W hW
    by_contra! hc
    have h1 := arcs_le_sqrt_log ht (noMinor_induce hG (W : Set V))
    have h2 : Fintype.card (W : Set V) * (⌊x⌋₊ + 1) ≤ arcs (G.induce (W : Set V)) := by
      rw [arcs_eq_sum, ← smul_eq_mul, ← card_univ]
      refine card_nsmul_le_sum _ _ _ fun y _ => (hc y y.2).trans ?_
      rw [← card_map (Function.Embedding.subtype (· ∈ (W : Set V)))]
      refine card_le_card fun z hz => ?_
      obtain ⟨h1, h2⟩ := mem_filter.1 hz
      exact mem_map.2 ⟨⟨z, h1⟩, mem_filter.2 ⟨mem_univ _, h2⟩, rfl⟩
    rw [arcs_eq] at h2
    have h3 : (Fintype.card (W : Set V) : ℝ) * (⌊x⌋₊ + 1) ≤ 2 * (G.induce (W : Set V)).edgeSet.ncard := by
      exact_mod_cast h2
    have h4 : (0 : ℝ) < Fintype.card (W : Set V) := by
      exact_mod_cast Fintype.card_pos_iff.2 hW.to_subtype
    have h5 := mul_lt_mul_of_pos_left (Nat.lt_floor_add_one x) h4
    have h6 : 2 * (480 * t * √(Real.logb 2 t) * Fintype.card (W : Set V)) = Fintype.card (W : Set V) * x := by
      rw [hx]; ring
    linarith
  have h1 := card_cliquesIn_le key _ univ card_univ
  rw [← hx]
  calc ((cliquesIn G univ).card : ℝ) ≤ 2 ^ (⌊x⌋₊ + 1) * Fintype.card V := by exact_mod_cast h1
    _ = 2 ^ ((⌊x⌋₊ + 1 : ℕ) : ℝ) * Fintype.card V := by rw [Real.rpow_natCast]
    _ ≤ _ := by
        refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
          (Nat.cast_nonneg _)
        push_cast
        linarith [Nat.floor_le hx0]

lemma numClasses_pos (ht : 2 ≤ t) (n : ℕ) : 0 < numClasses t n := by
  have : Nonempty (Classes t n) := ⟨Quotient.mk _ ⟨⊥, noMinor_of_no_adj ht fun _ _ h => h⟩⟩
  exact Nat.card_pos

/-- The inequality `n₁ ^ (3 / 4) + n₂ ^ (3 / 4) ≥ 1.07 n ^ (3 / 4)`, in terms of fourth roots. -/
lemma root_ineq {x w₁ w₂ : ℝ} (hx : 0 < x) (h₁ : 0 ≤ w₁) (h₂ : 0 ≤ w₂) (h : x ^ 4 ≤ w₁ ^ 4 + w₂ ^ 4)
    (h₁' : w₁ ^ 4 ≤ 3 / 4 * x ^ 4) (h₂' : w₂ ^ 4 ≤ 3 / 4 * x ^ 4) :
    107 / 100 * x ^ 3 ≤ w₁ ^ 3 + w₂ ^ 3 := by
  have key : ∀ w : ℝ, 0 ≤ w → w ^ 4 ≤ 3 / 4 * x ^ 4 → 107 / 100 * w ^ 4 ≤ x * w ^ 3 := by
    intro w hw h
    have h1 : 107 / 100 * w ≤ x := by
      refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) hx.le ?_
      rw [mul_pow]
      have : 0 < x ^ 4 := by positivity
      have : 0 ≤ w ^ 4 := by positivity
      norm_num
      linarith
    calc 107 / 100 * w ^ 4 = 107 / 100 * w * w ^ 3 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)
  refine le_of_mul_le_mul_left ?_ hx
  have h3 := key w₁ h₁ h₁'
  have h4 := key w₂ h₂ h₂'
  calc x * (107 / 100 * x ^ 3) = 107 / 100 * x ^ 4 := by ring
    _ ≤ x * (w₁ ^ 3 + w₂ ^ 3) := by rw [mul_add]; linarith

/-- The calculation in the induction step. -/
lemma step_ineq {t n σ l : ℝ} (ht : 16 ≤ t) (hn : t ^ 40 ≤ n) (hl0 : 0 ≤ l) (hl : l ≤ t ^ 2) (hσ0 : 0 ≤ σ)
    (hσ : σ ≤ (t + 1) ^ 2 * √n) : 12 * σ ≤ n ∧ ∀ n₁ n₂ : ℝ, 0 ≤ n₁ → 0 ≤ n₂ → n ≤ n₁ + n₂ → n₁ + n₂ ≤ n + σ →
      n₁ ≤ 3 / 4 * n → n₂ ≤ 3 / 4 * n →
      (2 * σ + 2) * Real.logb 2 (n + 1) + (l * n₁ - n₁ ^ (3 / 4 : ℝ)) + (l * n₂ - n₂ ^ (3 / 4 : ℝ)) ≤
        l * n - n ^ (3 / 4 : ℝ) := by
  have ht0 : 0 < t := by linarith
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  obtain ⟨z, hz⟩ : ∃ z : ℝ, z = n ^ (1 / 8 : ℝ) := ⟨_, rfl⟩
  have hz0 : 0 < z := hz ▸ Real.rpow_pos_of_pos hn0 _
  have hz8 : z ^ 8 = n := by
    rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hz4 : √n = z ^ 4 := by
    rw [← hz8, show z ^ 8 = (z ^ 4) ^ 2 by ring, Real.sqrt_sq (by positivity)]
  have hz6 : n ^ (3 / 4 : ℝ) = z ^ 6 := by
    rw [hz, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]; norm_num
  have hzt : t ^ 5 ≤ z := by
    refine le_of_pow_le_pow_left₀ (n := 8) (by norm_num) hz0.le ?_
    rw [hz8]; refine le_trans (le_of_eq ?_) hn; ring
  have ht3 : 4096 ≤ t ^ 3 := by
    calc (4096 : ℝ) = 16 ^ 3 := by norm_num
      _ ≤ _ := pow_le_pow_left₀ (by norm_num) ht 3
  have ht2 : 256 ≤ t ^ 2 := by nlinarith
  have hzt2 : 4096 * t ^ 2 ≤ z := by
    calc 4096 * t ^ 2 ≤ t ^ 3 * t ^ 2 := by gcongr
      _ = t ^ 5 := by ring
      _ ≤ z := hzt
  have hz1 : 1 ≤ z := by linarith
  have hσ' : σ ≤ 2 * t ^ 2 * z ^ 4 := by
    rw [hz4] at hσ
    refine hσ.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
    nlinarith
  have hz5 : t ^ 2 * z ^ 5 ≤ z ^ 6 / 4096 := by
    have : 0 ≤ z ^ 5 := by positivity
    have h1 := mul_le_mul_of_nonneg_right hzt2 this
    rw [show z * z ^ 5 = z ^ 6 by ring] at h1
    linarith
  have hz45 : z ^ 4 ≤ z ^ 5 := pow_le_pow_right₀ hz1 (by norm_num)
  have hz68 : z ^ 6 ≤ z ^ 8 := pow_le_pow_right₀ hz1 (by norm_num)
  have hσ5 : σ ≤ 2 * (t ^ 2 * z ^ 5) := by
    calc σ ≤ 2 * t ^ 2 * z ^ 4 := hσ'
      _ ≤ 2 * t ^ 2 * z ^ 5 := by gcongr
      _ = _ := by ring
  have hz6pos : 0 < z ^ 6 := by positivity
  refine ⟨by rw [← hz8]; linarith, fun n₁ n₂ h₁ h₂ h3 h4 h5 h6 => ?_⟩
  -- the logarithm
  have hlog : Real.logb 2 (n + 1) ≤ 17 * z := by
    have h7 : Real.logb 2 (n + 1) ≤ Real.logb 2 (2 * z ^ 8) :=
      Real.logb_le_logb_of_le (by norm_num) (by linarith) (by
        rw [hz8]
        have : 1 ≤ z ^ 8 := one_le_pow₀ hz1
        rw [hz8] at this; linarith)
    rw [Real.logb_mul (by norm_num) (by positivity), Real.logb_self_eq_one (by norm_num), Real.logb_pow] at h7
    have h8 : Real.logb 2 z ≤ 2 * z := by
      have h9 : 1 / 2 ≤ Real.log 2 := by
        have := Real.one_sub_inv_le_log_of_pos (zero_lt_two (α := ℝ)); norm_num at this ⊢; linarith
      have h10 : Real.log z ≤ z := (Real.log_le_sub_one_of_pos hz0).trans (by linarith)
      rw [Real.logb, div_le_iff₀ (by linarith)]
      calc Real.log z ≤ z := h10
        _ = 2 * z * (1 / 2) := by ring
        _ ≤ _ := by gcongr
    push_cast at h7
    linarith
  have hlog0 : 0 ≤ Real.logb 2 (n + 1) := Real.logb_nonneg (by norm_num) (by linarith)
  have h7 : (2 * σ + 2) * Real.logb 2 (n + 1) ≤ 102 * (t ^ 2 * z ^ 5) := by
    have h8 : 1 ≤ t ^ 2 * z ^ 4 := by
      have : 1 ≤ z ^ 4 := one_le_pow₀ hz1
      nlinarith
    calc (2 * σ + 2) * Real.logb 2 (n + 1) ≤ (6 * (t ^ 2 * z ^ 4)) * (17 * z) :=
          mul_le_mul (by linarith) hlog hlog0 (by positivity)
      _ = _ := by ring
  have h8 : l * σ ≤ 2 * (z ^ 6 / 4096) := by
    calc l * σ ≤ t ^ 2 * (2 * t ^ 2 * z ^ 4) := mul_le_mul hl hσ' hσ0 (by positivity)
      _ = 2 * (t ^ 2 * (t ^ 2 * z ^ 4)) := by ring
      _ ≤ 2 * (t ^ 2 * z ^ 5) := by
          have : t ^ 2 * z ^ 4 ≤ z ^ 5 := by
            rw [show z ^ 5 = z * z ^ 4 by ring]
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          gcongr
      _ ≤ _ := by linarith
  have h9 : l * (n₁ + n₂) ≤ l * n + l * σ := by
    rw [← mul_add]; exact mul_le_mul_of_nonneg_left h4 hl0
  have h10 : 107 / 100 * z ^ 6 ≤ n₁ ^ (3 / 4 : ℝ) + n₂ ^ (3 / 4 : ℝ) := by
    have e3 : ∀ m : ℝ, 0 ≤ m → m ^ (3 / 4 : ℝ) = (m ^ (1 / 4 : ℝ)) ^ 3 := fun m hm => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm]; norm_num
    have e4 : ∀ m : ℝ, 0 ≤ m → (m ^ (1 / 4 : ℝ)) ^ 4 = m := fun m hm => by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm]; norm_num
    have e5 : (z ^ 2) ^ 4 = n := by rw [← hz8]; ring
    rw [e3 _ h₁, e3 _ h₂, show z ^ 6 = (z ^ 2) ^ 3 by ring]
    refine root_ineq (by positivity) (Real.rpow_nonneg h₁ _) (Real.rpow_nonneg h₂ _) ?_ ?_ ?_ <;>
      simp only [e4 _ h₁, e4 _ h₂, e5] <;> assumption
  rw [hz6]
  linarith

/-- `(log t) ^ (3 / 2)`. -/
lemma rpow_three_halves {L : ℝ} (hL : 0 ≤ L) : L ^ (3 / 2 : ℝ) = √L * L := by
  rcases hL.eq_or_lt with rfl | hL
  · rw [Real.zero_rpow (by norm_num), mul_zero]
  · rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hL.ne']; norm_num

/-- The induction in the proof of Lemma 7. -/
lemma numClasses_le_rpow {l : ℝ} (ht : 16 ≤ t) (hl0 : 0 ≤ l) (hl : l ≤ (t : ℝ) ^ 2)
    (hbase : ∀ n : ℕ, 1 ≤ n → n ≤ t ^ 40 → (numClasses t n : ℝ) ≤ 2 ^ (l * n - (n : ℝ) ^ (3 / 4 : ℝ))) (n : ℕ)
    (hn : 1 ≤ n) : (numClasses t n : ℝ) ≤ 2 ^ (l * n - (n : ℝ) ^ (3 / 4 : ℝ)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hnt : n ≤ t ^ 40
    · exact hbase n hn hnt
    have hntR : (t : ℝ) ^ 40 ≤ n := by exact_mod_cast (not_le.1 hnt).le
    obtain ⟨σ, hσ⟩ : ∃ σ, σ = ⌊((t : ℝ) + 1) ^ 2 * √n⌋₊ := ⟨_, rfl⟩
    have hσ1 : (σ : ℝ) ≤ ((t : ℝ) + 1) ^ 2 * √n := hσ ▸ Nat.floor_le (by positivity)
    have hσ2 : ((t : ℝ) + 1) ^ 2 * √n < σ + 1 := hσ ▸ Nat.lt_floor_add_one _
    obtain ⟨h1, h2⟩ := step_ineq (by exact_mod_cast ht) hntR hl0 hl (Nat.cast_nonneg σ) hσ1
    have h1' : 12 * σ ≤ n := by exact_mod_cast h1
    obtain ⟨E, hE⟩ : ∃ E, E = l * n - (n : ℝ) ^ (3 / 4 : ℝ) := ⟨_, rfl⟩
    rw [← hE]
    have hnR : (0 : ℝ) < n + 1 := by positivity
    have h3 : ∀ p ∈ pairs n σ, ((numClasses t p.1 * (numClasses t p.2 * (p.1 * p.2 + 1) ^ σ) : ℕ) : ℝ) ≤
        2 ^ E / (n + 1) ^ 2 := by
      rintro ⟨n₁, n₂⟩ hp
      obtain ⟨h4, h5, h6, h7, h8⟩ := mem_filter.1 hp
      dsimp only at h5 h6 h7 h8 ⊢
      have b1 : 4 * n₁ ≤ 3 * n := by omega
      have b2 : 4 * n₂ ≤ 3 * n := by omega
      have i1 := ih n₁ (by omega) (by omega)
      have i2 := ih n₂ (by omega) (by omega)
      have b1R : (4 * n₁ : ℝ) ≤ 3 * n := by exact_mod_cast b1
      have b2R : (4 * n₂ : ℝ) ≤ 3 * n := by exact_mod_cast b2
      have h9 := h2 n₁ n₂ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by exact_mod_cast h5) (by exact_mod_cast h6)
        (by linarith) (by linarith)
      have h10 : ((n₁ * n₂ + 1 : ℕ) : ℝ) ≤ ((n : ℝ) + 1) ^ 2 := by
        have : n₁ * n₂ ≤ n * n := Nat.mul_le_mul (by omega) (by omega)
        have : n₁ * n₂ + 1 ≤ (n + 1) ^ 2 := by nlinarith
        exact_mod_cast this
      have h11 : ((n : ℝ) + 1) ^ (2 * σ + 2) = 2 ^ ((2 * σ + 2) * Real.logb 2 (n + 1)) := by
        rw [mul_comm (2 * (σ : ℝ) + 2), Real.rpow_mul (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hnR,
          ← Real.rpow_natCast]
        congr 1; push_cast; ring
      rw [le_div_iff₀ (by positivity)]
      calc ((numClasses t n₁ * (numClasses t n₂ * (n₁ * n₂ + 1) ^ σ) : ℕ) : ℝ) * ((n : ℝ) + 1) ^ 2
          = (numClasses t n₁ * (numClasses t n₂ * ((n₁ * n₂ + 1 : ℕ) : ℝ) ^ σ)) * ((n : ℝ) + 1) ^ 2 := by
            push_cast; ring
        _ ≤ (2 ^ (l * n₁ - (n₁ : ℝ) ^ (3 / 4 : ℝ)) * (2 ^ (l * n₂ - (n₂ : ℝ) ^ (3 / 4 : ℝ)) *
              (((n : ℝ) + 1) ^ 2) ^ σ)) * ((n : ℝ) + 1) ^ 2 := by gcongr
        _ = ((n : ℝ) + 1) ^ (2 * σ + 2) * 2 ^ (l * n₁ - (n₁ : ℝ) ^ (3 / 4 : ℝ)) *
              2 ^ (l * n₂ - (n₂ : ℝ) ^ (3 / 4 : ℝ)) := by rw [pow_add, pow_mul]; ring
        _ = 2 ^ ((2 * σ + 2) * Real.logb 2 (n + 1) + (l * n₁ - (n₁ : ℝ) ^ (3 / 4 : ℝ)) +
              (l * n₂ - (n₂ : ℝ) ^ (3 / 4 : ℝ))) := by
            rw [h11, ← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        _ ≤ 2 ^ E := Real.rpow_le_rpow_of_exponent_le (by norm_num) (hE ▸ h9)
    have h4 : (pairs n σ).card ≤ (n + 1) ^ 2 := by
      refine (card_filter_le _ _).trans (le_of_eq ?_)
      rw [card_product, card_range, sq]
    calc (numClasses t n : ℝ) ≤ ((∑ p ∈ pairs n σ, numClasses t p.1 * (numClasses t p.2 *
          (p.1 * p.2 + 1) ^ σ) : ℕ) : ℝ) := Nat.cast_le.2 (numClasses_le_sum (by omega) hσ2)
      _ ≤ ∑ _p ∈ pairs n σ, 2 ^ E / ((n : ℝ) + 1) ^ 2 := by
          rw [Nat.cast_sum]; exact sum_le_sum h3
      _ = (pairs n σ).card * (2 ^ E / ((n : ℝ) + 1) ^ 2) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ((n : ℝ) + 1) ^ 2 * (2 ^ E / ((n : ℝ) + 1) ^ 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast h4
      _ = 2 ^ E := by field_simp

/-- **Lemma 7.** -/
theorem lemma_seven : ∃ C₁ : ℝ, 0 < C₁ ∧ ∃ t₀ : ℕ, ∀ t ≥ t₀, ∀ n : ℕ, 1 ≤ n →
    Real.logb 2 (numClasses t n) ≤ C₁ * t * Real.logb 2 t ^ (3 / 2 : ℝ) * n - (n : ℝ) ^ (3 / 4 : ℝ) := by
  have hlog : Tendsto (fun t : ℕ => Real.logb 2 t) atTop atTop :=
    (Real.tendsto_logb_atTop one_lt_two).comp tendsto_natCast_atTop_atTop
  obtain ⟨t₁, ht₁⟩ := eventually_atTop.1 (hlog.eventually eventually_growth)
  refine ⟨77761, by norm_num, max t₁ 16, fun t ht n hn => ?_⟩
  obtain ⟨hL, hL3, -⟩ := ht₁ t ((le_max_left _ _).trans ht)
  have ht16 : 16 ≤ t := (le_max_right _ _).trans ht
  have htR : (16 : ℝ) ≤ t := by exact_mod_cast ht16
  rw [Real.rpow_logb (by norm_num) (by norm_num) (by linarith)] at hL3
  obtain ⟨s, hs0, hs, hs1⟩ := exists_size (by omega : 2 ≤ t)
  obtain ⟨L, hLdef⟩ : ∃ L, L = Real.logb 2 (t : ℝ) := ⟨_, rfl⟩
  rw [← hLdef] at hL hL3 hs1 ⊢
  have hL1 : 1 ≤ L := by linarith
  rw [rpow_three_halves (by linarith)]
  have hsq : √L ^ 2 = L := Real.sq_sqrt (by linarith)
  have hsq1 : 1 ≤ √L := Real.one_le_sqrt.2 hL1
  have hH1 : 1 ≤ √L * L := one_le_mul_of_one_le_of_one_le hsq1 hL1
  have hH2 : √L * L ≤ L ^ 3 := by
    have h1 : √L ≤ L := by nlinarith
    calc √L * L ≤ L * L := mul_le_mul_of_nonneg_right h1 (by linarith)
      _ = L ^ 2 := (sq L).symm
      _ ≤ L ^ 3 := pow_le_pow_right₀ hL1 (by norm_num)
  obtain ⟨H, hH⟩ : ∃ H, H = √L * L := ⟨_, rfl⟩
  rw [← hH] at hH1 hH2 ⊢
  have hl : 77761 * t * H ≤ (t : ℝ) ^ 2 := by
    calc 77761 * t * H = t * (77761 * H) := by ring
      _ ≤ t * t := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      _ = _ := (sq _).symm
  have key := numClasses_le_rpow (t := t) (l := 77761 * t * H) ht16 (by positivity) hl
    (fun m hm hmt => ?_) n hn
  · have h1 : (0 : ℝ) < numClasses t n := by exact_mod_cast numClasses_pos (by omega) n
    rwa [Real.logb_le_iff_le_rpow (by norm_num) h1]
  · -- the case `m ≤ t ^ 40`
    have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
    have h1 := numClasses_le_of_arcs (t := t) (n := m) (m := 48 * s * t * m) fun G hG => by
      simpa using arcs_le hs0 hs hG
    have h2 : ((m : ℝ) ^ 2 + 1) ≤ 2 ^ (81 * L) := by
      have h3 : (2 : ℝ) ^ (81 * L) = t ^ 81 := by
        rw [mul_comm, Real.rpow_mul (by norm_num), hLdef,
          Real.rpow_logb (by norm_num) (by norm_num) (by linarith), ← Real.rpow_natCast]
        norm_num
      have h4 : (m : ℝ) ≤ t ^ 40 := by exact_mod_cast hmt
      have h5 : (1 : ℝ) ≤ t ^ 80 := one_le_pow₀ (by linarith)
      rw [h3]
      calc (m : ℝ) ^ 2 + 1 ≤ ((t : ℝ) ^ 40) ^ 2 + 1 := by gcongr
        _ = (t : ℝ) ^ 80 + 1 := by ring
        _ ≤ 16 * (t : ℝ) ^ 80 := by linarith
        _ ≤ t * (t : ℝ) ^ 80 := by gcongr
        _ = _ := by ring
    calc (numClasses t m : ℝ) ≤ ((m : ℝ) ^ 2 + 1) ^ (48 * s * t * m) := by exact_mod_cast h1
      _ ≤ (2 ^ (81 * L)) ^ (48 * s * t * m) := by gcongr
      _ = 2 ^ (81 * L * (48 * s * t * m)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; push_cast; rfl
      _ ≤ _ := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have h3 : 81 * L * (48 * s * t * m) ≤ 81 * L * (48 * (20 * √L) * t * m) := by gcongr
          have h4 : 81 * L * (48 * (20 * √L) * t * m) = 77760 * t * H * m := by rw [hH]; ring
          have h5 : (m : ℝ) ^ (3 / 4 : ℝ) ≤ m := by
            conv_rhs => rw [← Real.rpow_one (m : ℝ)]
            exact Real.rpow_le_rpow_of_exponent_le hmR (by norm_num)
          have h6 : (m : ℝ) ≤ t * H * m := by
            have : 1 ≤ t * H := by nlinarith
            nlinarith
          linarith

/-- The bound for `n g(n)`, for all `t ≥ 4` and all `n`. -/
theorem numClasses_le_two_pow : ∃ C : ℝ, 0 < C ∧ ∀ t ≥ 4, ∀ n : ℕ,
    (numClasses t n : ℝ) * n ≤ 2 ^ (C * t * Real.logb 2 t ^ (3 / 2 : ℝ) * n) := by
  obtain ⟨C₁, hC₁, t₀, h7⟩ := lemma_seven
  let f : ℕ → ℝ := fun t => t * Real.logb 2 t ^ (3 / 2 : ℝ)
  have hf : ∀ t ≥ 4, 1 ≤ f t := fun t ht => by
    have htR : (4 : ℝ) ≤ t := by exact_mod_cast ht
    have h1 : 1 ≤ Real.logb 2 t := by
      rw [Real.le_logb_iff_rpow_le (by norm_num) (by linarith), Real.rpow_one]; linarith
    have h2 : 1 ≤ Real.logb 2 t ^ (3 / 2 : ℝ) := Real.one_le_rpow h1 (by norm_num)
    exact one_le_mul_of_one_le_of_one_le (by linarith) h2
  let T := max t₀ 4
  have hT := hf T (le_max_right _ _)
  -- the bound for large `t`
  have key : ∀ t ≥ T, ∀ n : ℕ, (numClasses t n : ℝ) * n ≤ 2 ^ ((C₁ + 1) * f t * n) := by
    intro t ht n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    have ht4 : 4 ≤ t := (le_max_right _ _).trans ht
    have h1 := h7 t ((le_max_left _ _).trans ht) n hn
    have h2 : (0 : ℝ) < numClasses t n := by exact_mod_cast numClasses_pos (by omega) n
    rw [Real.logb_le_iff_le_rpow (by norm_num) h2] at h1
    have h3 : (n : ℝ) ≤ 2 ^ (n : ℝ) := by rw [Real.rpow_natCast]; exact_mod_cast Nat.lt_two_pow_self.le
    have h4 : (0 : ℝ) ≤ (n : ℝ) ^ (3 / 4 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg _) _
    calc (numClasses t n : ℝ) * n ≤ 2 ^ (C₁ * t * Real.logb 2 t ^ (3 / 2 : ℝ) * n - (n : ℝ) ^ (3 / 4 : ℝ)) *
          2 ^ (n : ℝ) := by gcongr
      _ = 2 ^ (C₁ * t * Real.logb 2 t ^ (3 / 2 : ℝ) * n - (n : ℝ) ^ (3 / 4 : ℝ) + n) :=
          (Real.rpow_add (by norm_num) _ _).symm
      _ ≤ _ := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have h5 : (n : ℝ) ≤ f t * n := le_mul_of_one_le_left (Nat.cast_nonneg _) (hf t ht4)
          have h6 : C₁ * t * Real.logb 2 t ^ (3 / 2 : ℝ) * n = C₁ * (f t * n) := by simp only [f]; ring
          rw [h6]
          linarith
  refine ⟨(C₁ + 1) * f T, by positivity, fun t ht n => ?_⟩
  rw [show (C₁ + 1) * f T * t * Real.logb 2 t ^ (3 / 2 : ℝ) * n = (C₁ + 1) * (f T * f t) * n by
    simp only [f]; ring]
  have hft := hf t ht
  by_cases htT : T ≤ t
  · refine (key t htT n).trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_)
    have : f t ≤ f T * f t := le_mul_of_one_le_left (by linarith) hT
    gcongr
  · -- for small `t` the class is contained in the class for `T`
    have h1 : (numClasses t n : ℝ) ≤ numClasses T n := by exact_mod_cast numClasses_mono (not_le.1 htT).le
    calc (numClasses t n : ℝ) * n ≤ numClasses T n * n := by gcongr
      _ ≤ _ := key T le_rfl n
      _ ≤ _ := by
          refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
          have : f T ≤ f T * f t := le_mul_of_one_le_right (by linarith) hft
          gcongr

end FaithfulUniversalGraphs
