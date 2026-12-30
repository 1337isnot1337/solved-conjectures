import Conjectures.FaithfulUniversalGraphs.Parameters
import Conjectures.FaithfulUniversalGraphs.ShortProof
import Conjectures.FaithfulUniversalGraphs.WordCount

/-!
# The lower bound in Theorem 2

`lower_bound`: there is an absolute constant `c > 0` such that a graph without a `K_t` minor that contains all graphs
without a `K_t` minor with `n` vertices and pathwidth less than `2 t` has at least `2 ^ (c t n)` vertices, for every
`t ≥ 4` and all large `n`.
-/

namespace FaithfulUniversalGraphs

open Finset SimpleGraph TreePartitionsPathwidth
open scoped Classical

universe u

open PathwidthFourBlowups KrillMinorClass

/-- `U` contains every graph with `n` vertices that has no `K_t` minor and has pathwidth less than `2 t`. -/
def ContainsThin {V : Type u} (U : SimpleGraph V) (t n : ℕ) : Prop :=
  ∀ G : SimpleGraph (Fin n), NoMinor t G → PathwidthLE G (2 * t - 1) → G ⊑ U

/-- The bound for given parameters, with `n₀(t) = 2 ^ 20 * 2 ^ t + 4 t`. -/
lemma lower_bound_of_params {V : Type u} [Fintype V] {U : SimpleGraph V} {t κ q a β n : ℕ}
    (hp : Params t κ q a β) (hr : RandParams κ q a) (hl : Low κ q a) (htq : t ≤ 2 * q)
    (hn : 2 ^ 20 * 2 ^ t + 4 * t ≤ n) (hU : NoMinor t U) (h : ContainsThin U t n) :
    (2 : ℝ) ^ (1 / 2 ^ 20 * (t : ℝ) * n) ≤ Fintype.card V := by
  obtain ⟨ht, ha, haκ, hκ, -, -⟩ := id hp
  have hq0 : 0 < q := by omega
  have : NeZero q := ⟨hq0.ne'⟩
  obtain ⟨m, hm⟩ : ∃ m, n / q = m + 2 := ⟨n / q - 2, by
    have : 2 ≤ n / q := (Nat.le_div_iff_mul_le hq0).2 (by omega)
    omega⟩
  have hn1 : q * (m + 1 + 1) ≤ n := by rw [show m + 1 + 1 = n / q by omega]; exact Nat.mul_div_le _ _
  have hn2 : n < q * (m + 1) + 2 * q := by
    have := Nat.lt_mul_div_succ n hq0
    rw [hm] at this
    calc n < q * (m + 2 + 1) := this
      _ = _ := by ring
  have hcount := card_words_le_of_copies hp hU (by omega : 0 < m + 1) hn1 fun M hM =>
    h _ (noMinor_blockGraph (by omega) M (fun i => (hM i).noMinor) (m + 1))
      ((pathwidthLE_blockGraph M).mono (by omega))
  have hSig := lemma_three (by omega : 0 < κ) ht hr
  obtain ⟨g, hg⟩ : ∃ g, g = (univ.filter fun M : Fin q × Fin q → Bool => Good t a M).card := ⟨_, rfl⟩
  rw [← hg] at hcount hSig
  obtain ⟨e, he⟩ : ∃ e, e = 2 * (κ + a) * q + (q * q - q ^ 2 / 2 ^ 16) := ⟨_, rfl⟩
  obtain ⟨N, hN⟩ : ∃ N, N = Fintype.card V := ⟨_, rfl⟩
  rw [← he, ← hN] at hcount
  rw [← hN]
  have hgpos : 0 < g := by
    by_contra h0
    have h1 : g = 0 := by omega
    rw [h1] at hSig
    have : (0 : ℝ) < 2 ^ (q * q) := by positivity
    norm_num at hSig
    linarith
  have hNpos : 0 < N := by
    by_contra h0
    have h1 : N = 0 := by omega
    rw [h1, mul_zero, zero_pow two_ne_zero, mul_zero] at hcount
    exact absurd (pow_pos hgpos (m + 1)) (by omega)
  have hNR : (0 : ℝ) < N := by exact_mod_cast hNpos
  have hgR : (0 : ℝ) < g := by exact_mod_cast hgpos
  -- logarithms
  let lg := Real.logb 2
  have hlgpow : ∀ (x : ℝ) (k : ℕ), lg (x ^ k) = k * lg x := fun x k => Real.logb_pow 2 x k
  have hlg2 : lg 2 = 1 := Real.logb_self_eq_one one_lt_two
  have h1 : (q : ℝ) * q - 1 ≤ lg g := by
    have h2 : (2 : ℝ) ^ (q * q) / 2 ≤ g := by linarith
    have h3 := Real.logb_le_logb_of_le (one_lt_two) (by positivity) h2
    rw [Real.logb_div (by positivity) (by norm_num), Real.logb_pow, Real.logb_self_eq_one one_lt_two,
      mul_one] at h3
    push_cast at h3
    exact h3
  have h2 : ((m + 1 : ℕ) : ℝ) * lg g ≤ (m + 1 + 1 : ℕ) * (q * lg (q + 1)) + (m + 1 : ℕ) * e +
      2 * (2 ^ t + lg N) := by
    have h3 : (g : ℝ) ^ (m + 1) ≤ ((q + 1 : ℝ) ^ q) ^ (m + 1 + 1) * (2 ^ e) ^ (m + 1) *
        (2 ^ 2 ^ t * N) ^ 2 := by exact_mod_cast hcount
    have h4 := Real.logb_le_logb_of_le (b := 2) one_lt_two (by positivity) h3
    rw [Real.logb_mul (by positivity) (by positivity), Real.logb_mul (by positivity) (by positivity)] at h4
    change lg _ ≤ lg _ + lg _ + lg _ at h4
    rw [hlgpow, hlgpow, hlgpow, hlgpow, hlgpow, hlgpow, hlg2,
      show lg (2 ^ 2 ^ t * N) = 2 ^ t + lg N by
        change Real.logb 2 _ = _
        rw [Real.logb_mul (by positivity) hNR.ne', Real.logb_pow, Real.logb_self_eq_one one_lt_two]
        push_cast; ring] at h4
    push_cast at h4 ⊢
    linarith
  have h3 : (e : ℝ) ≤ 2 * (κ + a) * q + q * q - (q : ℝ) ^ 2 / 2 ^ 16 + 1 := by
    have h4 : q ^ 2 / 2 ^ 16 ≤ q * q := (Nat.div_le_self _ _).trans (sq q).le
    have h5 : ((q ^ 2 : ℕ) : ℝ) < (2 ^ 16 : ℕ) * ((q ^ 2 / 2 ^ 16 + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.lt_mul_div_succ (q ^ 2) (by norm_num : 0 < 2 ^ 16)
    rw [he, Nat.cast_add, Nat.cast_sub h4]
    generalize q ^ 2 / 2 ^ 16 = x at h5 ⊢
    push_cast at h5 ⊢
    linarith
  have hlq : 0 ≤ lg (q + 1) := Real.logb_nonneg one_lt_two (by linarith [Nat.cast_nonneg (α := ℝ) q])
  have hl' : 2 ^ 17 * (2 + 2 * q * lg (q + 1) + 2 * (κ + a) * q) ≤ (q : ℝ) ^ 2 := hl
  have h4 : ((m + 1 : ℕ) : ℝ) * ((q : ℝ) ^ 2 / 2 ^ 17) ≤ 2 * (2 ^ t + lg N) := by
    have h5 : ((m + 1 + 1 : ℕ) : ℝ) * (q * lg (q + 1)) ≤ (m + 1 : ℕ) * (2 * q * lg (q + 1)) := by
      have : (0 : ℝ) ≤ m * (q * lg (q + 1)) := by positivity
      push_cast; linarith
    have h6 : ((m + 1 : ℕ) : ℝ) * ((q : ℝ) ^ 2 / 2 ^ 17) ≤
        (m + 1 : ℕ) * (lg g - 2 * q * lg (q + 1) - e) :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith
  -- the end of the calculation
  have h5 : (n : ℝ) ≤ q * (m + 1 : ℕ) + 2 * q := by exact_mod_cast hn2.le
  have h6 : (t : ℝ) ≤ 2 * q := by exact_mod_cast htq
  have h7 : (q : ℝ) ≤ t := by exact_mod_cast (by omega : q ≤ t)
  have h8 : (2 : ℝ) ^ 20 * 2 ^ t + 4 * t ≤ n := by exact_mod_cast hn
  have h9 : (4 : ℝ) ≤ t := by exact_mod_cast (by omega : 4 ≤ t)
  have h10 : (t : ℝ) * (n - 2 * t) ≤ 2 * (q ^ 2 * (m + 1 : ℕ)) := by
    have h11 : (n : ℝ) - 2 * t ≤ q * (m + 1 : ℕ) := by linarith
    calc (t : ℝ) * (n - 2 * t) ≤ 2 * q * (n - 2 * t) :=
          mul_le_mul_of_nonneg_right h6 (by have : (0 : ℝ) < 2 ^ 20 * 2 ^ t := by positivity
                                            linarith)
      _ ≤ 2 * q * (q * (m + 1 : ℕ)) := mul_le_mul_of_nonneg_left h11 (by positivity)
      _ = _ := by ring
  have h11 : 1 / 2 ^ 20 * (t : ℝ) * n ≤ lg N := by
    have h12 : (t : ℝ) * (2 ^ 20 * 2 ^ t + 4 * t) ≤ t * n := mul_le_mul_of_nonneg_left h8 (by linarith)
    have h13 : (4 : ℝ) * (2 ^ 20 * 2 ^ t) ≤ t * (2 ^ 20 * 2 ^ t) :=
      mul_le_mul_of_nonneg_right h9 (by positivity)
    have h14 : (0 : ℝ) < 2 ^ t := by positivity
    clear_value lg
    generalize (2 : ℝ) ^ t = T at *
    generalize ((m + 1 : ℕ) : ℝ) = M at *
    linarith
  calc (2 : ℝ) ^ (1 / 2 ^ 20 * (t : ℝ) * n) ≤ 2 ^ lg N :=
        Real.rpow_le_rpow_of_exponent_le one_le_two h11
    _ = N := Real.rpow_logb two_pos (by norm_num) hNR

/-- **The lower bound in Theorem 2.** The graph only has to contain the graphs of pathwidth less than `2 t`. -/
theorem lower_bound : ∃ c : ℝ, 0 < c ∧ ∀ t : ℕ, 4 ≤ t → ∃ n₀ : ℕ, ∀ n ≥ n₀, ∀ {V : Type u} [Fintype V]
    (U : SimpleGraph V), NoMinor t U → ContainsThin U t n → (2 : ℝ) ^ (c * t * n) ≤ Fintype.card V := by
  obtain ⟨t₀, ht₀⟩ := exists_params
  refine ⟨1 / (2 ^ 20 * (t₀ + 1)), by positivity, fun t ht => ?_⟩
  by_cases htt : t₀ ≤ t
  · obtain ⟨κ, q, a, β, hp, hr, hl, htq⟩ := ht₀ t htt
    refine ⟨2 ^ 20 * 2 ^ t + 4 * t, fun n hn V _ U hU h => ?_⟩
    refine le_trans ?_ (lower_bound_of_params hp hr hl htq hn hU h)
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have : 1 / (2 ^ 20 * (t₀ + 1 : ℝ)) ≤ 1 / 2 ^ 20 :=
      one_div_le_one_div_of_le (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) t₀])
    gcongr
  · -- small `t`, by Theorem 1
    obtain ⟨C, hC, h1⟩ := theorem_one.{u} t ht
    obtain ⟨b, hb⟩ : ∃ b : ℕ, Real.logb 2 C ≤ b := exists_nat_ge _
    refine ⟨4 * b + 4 * t, fun n hn V _ U hU h => ?_⟩
    have h2 := h1 n (by omega) U hU fun G hG => h G (noMinor_of_pathwidthLE (by omega) hG) (hG.mono (by omega))
    refine le_trans ?_ h2
    have hnR : (4 * b + 4 * t : ℝ) ≤ n := by exact_mod_cast hn
    have htR : (4 : ℝ) ≤ t := by exact_mod_cast ht
    have h3 : (2 : ℝ) ^ (((n : ℝ) - t + 1) / 2) ≤ ((t : ℝ) - 2) ^ (((n : ℝ) - t + 1) / 2) :=
      Real.rpow_le_rpow (by norm_num) (by linarith) (by linarith [Nat.cast_nonneg (α := ℝ) b])
    have h4 : C⁻¹ = 2 ^ (-Real.logb 2 C) := by
      rw [Real.rpow_neg (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hC]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left h3 (inv_nonneg.2 hC.le))
    rw [h4, ← Real.rpow_add (by norm_num)]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have h5 : 1 / (2 ^ 20 * (t₀ + 1 : ℝ)) * t * n ≤ 1 / 4 * n := by
      refine mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _)
      have : (t : ℝ) ≤ t₀ := by exact_mod_cast (not_le.1 htt).le
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ (by positivity)]
      linarith
    linarith

end FaithfulUniversalGraphs
