import Conjectures.Erdos124Powers.Covering
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Elementary steps of the quadratic, product and window criteria

* `sqrt_step`, `tail_gap_bound` — `quadratic-growth.md`, "From squares to tail gaps".
* `quadratic_of_doubling` — Ruzsa's doubling condition implies the quadratic hypothesis.
* `two_sqrt_le` — `2 √Q ≤ x + Q/x`, used to admit `b = max(x, ⌈D_n⌉)`.
* `sqrt_four_add_identity`, `increment_bound` — the square-root increment of `product.md` and
  `window.md`.
* `cover_translate_step` — the covering step of `product.md`.
* `window_K_spec` — the choice of `K` in `window.md`.
* `windowLog_of_window` — the first assertion of the window theorem follows from the second.
-/

namespace Erdos124Powers

open Finset Filter

lemma Q_succ (a : ℕ → ℕ) (k : ℕ) : Q a (k + 1) = Q a k + a k ^ 2 := by
  simp [Q, sum_range_succ]

lemma S_succ (a : ℕ → ℕ) (k : ℕ) : S a (k + 1) = S a k + a k := by
  simp [S, sum_range_succ]

/-- If `a ≤ D` then `√(D² + 3a²) ≤ D + a`. -/
lemma sqrt_step {a D : ℝ} (ha : 0 ≤ a) (h : a ≤ D) : Real.sqrt (D ^ 2 + 3 * a ^ 2) ≤ D + a := by
  rw [Real.sqrt_le_iff]
  constructor
  · linarith
  · nlinarith

/-- `D_k = √(3 Q_k + C)`. -/
noncomputable def Dq (a : ℕ → ℕ) (C : ℝ) (k : ℕ) : ℝ := Real.sqrt (3 * Q a k + C)

/-- **From squares to tail gaps.** If `a_{k+1} ≤ D_k` for all `k ≥ n`, then `D_k - S_k` is
nonincreasing from `n` on, and every tail overshoot `a_{k+1} - (S_k - S_n)` is at most `D_n`. -/
theorem tail_gap_bound (a : ℕ → ℕ) (C : ℝ) (hC : 0 ≤ C) (n : ℕ)
    (h : ∀ k, n ≤ k → (a k : ℝ) ≤ Dq a C k) :
    ∀ k, n ≤ k → Dq a C k - S a k ≤ Dq a C n - S a n ∧
      (a k : ℝ) - ((S a k : ℝ) - S a n) ≤ Dq a C n := by
  have mono : ∀ k, n ≤ k → Dq a C k - S a k ≤ Dq a C n - S a n := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base => exact le_rfl
    | succ k hk ih =>
      have hstep : Dq a C (k + 1) ≤ Dq a C k + a k := by
        have h1 := sqrt_step (Nat.cast_nonneg (a k)) (h k hk)
        have h2 : Dq a C k ^ 2 = 3 * Q a k + C :=
          Real.sq_sqrt (by positivity)
        unfold Dq at h1 h2 ⊢
        rw [h2] at h1
        rw [Q_succ]; push_cast
        convert h1 using 2; ring
      rw [S_succ]; push_cast
      linarith
  intro k hk
  refine ⟨mono k hk, ?_⟩
  have := mono k hk
  have := h k hk
  linarith

/-- **Ruzsa's doubling condition gives the quadratic hypothesis.** If `a_{n+1} ≤ 2 a_n` from
`n₀` on, then `a_{n+1}^2 ≤ 3 Q_n + C` from `n₀` on, with `C = a_{n₀+1}^2`. -/
theorem quadratic_of_doubling (a : ℕ → ℕ) (n₀ : ℕ) (h : ∀ n, n₀ ≤ n → a (n + 1) ≤ 2 * a n) :
    ∃ C : ℕ, ∀ n, n₀ ≤ n → a n ^ 2 ≤ 3 * Q a n + C := by
  refine ⟨a n₀ ^ 2, fun n hn => ?_⟩
  have key : ∀ n, n₀ ≤ n → a n ^ 2 + 3 * Q a n₀ ≤ a n₀ ^ 2 + 3 * Q a n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => exact le_rfl
    | succ n hn ih =>
      have h1 := h n hn
      have h2 : a (n + 1) ^ 2 ≤ 4 * a n ^ 2 := by nlinarith
      rw [Q_succ]
      nlinarith
  have := key n hn
  omega

/-- `2 √Q ≤ x + Q / x`. -/
lemma two_sqrt_le {x Q : ℝ} (hx : 0 < x) (hQ : 0 ≤ Q) : 2 * Real.sqrt Q ≤ x + Q / x := by
  have hs := Real.sq_sqrt hQ
  have : 0 ≤ (x - Real.sqrt Q) ^ 2 := sq_nonneg _
  rw [← sub_nonneg]
  have e : x + Q / x - 2 * Real.sqrt Q = (x - Real.sqrt Q) ^ 2 / x := by
    field_simp
    nlinarith
  rw [e]
  positivity

/-- `(3 + ε)/(√(4+ε) + 1) = √(4+ε) - 1 ≤ 1 + ε/4`. -/
lemma sqrt_four_add_identity {ε : ℝ} (hε : 0 ≤ ε) :
    (3 + ε) / (Real.sqrt (4 + ε) + 1) = Real.sqrt (4 + ε) - 1 ∧
      Real.sqrt (4 + ε) - 1 ≤ 1 + ε / 4 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 4 + ε by linarith)
  have hpos : 0 < Real.sqrt (4 + ε) + 1 := by positivity
  constructor
  · rw [div_eq_iff hpos.ne']
    nlinarith
  · have : Real.sqrt (4 + ε) ≤ 2 + ε / 4 := by
      rw [Real.sqrt_le_iff]; constructor <;> nlinarith
    linarith

/-- **Square-root increment.** If `0 ≤ a ≤ D` and `0 ≤ ε`, then
`√(D² + (3+ε)a²) - D ≤ (√(4+ε) - 1) a ≤ (1 + ε/4) a`. -/
theorem increment_bound {a D ε : ℝ} (ha : 0 ≤ a) (h : a ≤ D) (hε : 0 ≤ ε) :
    Real.sqrt (D ^ 2 + (3 + ε) * a ^ 2) - D ≤ (Real.sqrt (4 + ε) - 1) * a ∧
      Real.sqrt (D ^ 2 + (3 + ε) * a ^ 2) - D ≤ (1 + ε / 4) * a := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 4 + ε by linarith)
  have hr : 2 ≤ Real.sqrt (4 + ε) := by
    rw [Real.le_sqrt] <;> linarith
  have h1 : Real.sqrt (D ^ 2 + (3 + ε) * a ^ 2) ≤ D + (Real.sqrt (4 + ε) - 1) * a := by
    rw [Real.sqrt_le_iff]
    constructor
    · nlinarith
    · nlinarith [mul_le_mul_of_nonneg_left h (mul_nonneg ha (by linarith : (0:ℝ) ≤ Real.sqrt (4 + ε) - 1))]
  refine ⟨by linarith, ?_⟩
  have := (sqrt_four_add_identity hε).2
  nlinarith

/-- **Covering step of the product criterion.** If `U` covers at least the fraction `d` of
every initial interval `[0, t)` with `t ≤ L`, then `U ∪ (U + a)` covers at least
`d t / max(1, a/L)` of every `[0, t)` with `t ≤ L + a`. -/
theorem cover_translate_step (U : Finset ℕ) (L a : ℕ) (hL : 0 < L) (d : ℝ) (hd : 0 ≤ d)
    (h : ∀ t ≤ L, d * t ≤ ((U.filter (· < t)).card : ℝ)) :
    ∀ t ≤ L + a, d * t / max 1 ((a : ℝ) / L) ≤
      (((U ∪ U.image (· + a)).filter (· < t)).card : ℝ) := by
  intro t ht
  have hmono : ∀ t₁ t₂, t₁ ≤ t₂ → (U.filter (· < t₁)).card ≤ (U.filter (· < t₂)).card :=
    fun t₁ t₂ h12 => card_le_card (fun y hy => by
      rw [mem_filter] at hy ⊢; exact ⟨hy.1, lt_of_lt_of_le hy.2 h12⟩)
  -- lower bound by the two disjoint pieces `[0, min t a)` and `[a, t)`
  have hsplit : (U.filter (· < min t a)).card + (U.filter (· < t - a)).card ≤
      ((U ∪ U.image (· + a)).filter (· < t)).card := by
    have himg : (U.filter (· < t - a)).card =
        ((U.filter (· < t - a)).image (· + a)).card :=
      (card_image_of_injective _ (add_left_injective a)).symm
    rw [himg, ← card_union_of_disjoint]
    · apply card_le_card
      intro y hy
      simp only [mem_union, mem_filter, mem_image] at hy ⊢
      rcases hy with ⟨hyU, hy⟩ | ⟨z, ⟨hzU, hz⟩, rfl⟩
      · exact ⟨Or.inl hyU, by omega⟩
      · exact ⟨Or.inr ⟨z, hzU, rfl⟩, by omega⟩
    · rw [disjoint_left]
      intro y hy hy'
      simp only [mem_filter, mem_image] at hy hy'
      obtain ⟨z, _, rfl⟩ := hy'
      omega
  have hA : d * (min (min t a) L : ℕ) ≤ ((U.filter (· < min t a)).card : ℝ) :=
    (h _ (min_le_right _ _)).trans (by exact_mod_cast hmono _ _ (min_le_left _ _))
  have hB : d * ((t - a : ℕ) : ℝ) ≤ ((U.filter (· < t - a)).card : ℝ) := h _ (by omega)
  have hsum : d * (min (min t a) L : ℕ) + d * ((t - a : ℕ) : ℝ) ≤
      (((U ∪ U.image (· + a)).filter (· < t)).card : ℝ) := by
    have : ((U.filter (· < min t a)).card : ℝ) + (U.filter (· < t - a)).card ≤
        (((U ∪ U.image (· + a)).filter (· < t)).card : ℝ) := by exact_mod_cast hsplit
    linarith
  refine le_trans ?_ hsum
  have hLr : (0 : ℝ) < L := by exact_mod_cast hL
  have hM : (1 : ℝ) ≤ max 1 ((a : ℝ) / L) := le_max_left _ _
  rw [div_le_iff₀ (by linarith)]
  rcases le_total t a with hta | hta
  · have e1 : min (min t a) L = min t L := by rw [min_eq_left hta]
    have e2 : t - a = 0 := by omega
    rw [e1, e2]
    simp only [Nat.cast_zero, mul_zero, add_zero]
    rcases le_total t L with htL | htL
    · rw [min_eq_left htL]; nlinarith [mul_nonneg hd (Nat.cast_nonneg (α := ℝ) t)]
    · rw [min_eq_right htL]
      have : (a : ℝ) / L ≤ max 1 ((a : ℝ) / L) := le_max_right _ _
      have h2 : (a : ℝ) ≤ L * max 1 ((a : ℝ) / L) := by
        rwa [div_le_iff₀ hLr, mul_comm] at this
      have htr : (t : ℝ) ≤ a := by exact_mod_cast hta
      nlinarith [mul_nonneg hd (Nat.cast_nonneg (α := ℝ) L)]
  · have e1 : min (min t a) L = min a L := by rw [min_eq_right hta]
    rw [e1, Nat.cast_sub hta]
    rcases le_total a L with haL | haL
    · rw [min_eq_left haL]
      nlinarith [mul_nonneg hd (Nat.cast_nonneg (α := ℝ) t)]
    · rw [min_eq_right haL]
      have hmax : max 1 ((a : ℝ) / L) = (a : ℝ) / L :=
        max_eq_right (by rw [le_div_iff₀ hLr]; exact_mod_cast (by omega : 1 * L ≤ a))
      rw [hmax]
      have har : (L : ℝ) ≤ a := by exact_mod_cast haL
      have htr : (a : ℝ) ≤ t := by exact_mod_cast hta
      have htL : (t : ℝ) ≤ L + a := by exact_mod_cast ht
      rw [mul_div_assoc', le_div_iff₀ hLr]
      nlinarith [mul_nonneg hd (mul_nonneg (sub_nonneg.2 har) (sub_nonneg.2 htr))]

/-- **Choice of `K` in the window theorem.** With `K = 1 + ⌊log x / (-log(1-ε))⌋`, we have
`x (1-ε)^K < 1` (strictly, also when the quotient is integral). -/
theorem window_K_spec (x : ℕ) (hx : 1 ≤ x) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    (x : ℝ) * (1 - ε) ^ (1 + ⌊Real.log x / (-Real.log (1 - ε))⌋₊) < 1 := by
  set K := 1 + ⌊Real.log x / (-Real.log (1 - ε))⌋₊
  have h1ε : 0 < 1 - ε := by linarith
  have hlog : Real.log (1 - ε) < 0 := Real.log_neg h1ε (by linarith)
  have hxpos : (0 : ℝ) < x := by exact_mod_cast hx
  have hK : Real.log x / (-Real.log (1 - ε)) < K := by
    have := Nat.lt_floor_add_one (Real.log x / (-Real.log (1 - ε)))
    simp only [K]; push_cast; linarith
  have hK' : Real.log x < K * (-Real.log (1 - ε)) := by
    rwa [div_lt_iff₀ (by linarith)] at hK
  have hprod : 0 < (x : ℝ) * (1 - ε) ^ K := by positivity
  rw [← Real.log_neg_iff hprod, Real.log_mul hxpos.ne' (by positivity), Real.log_pow]
  linarith

/-- **The first assertion of the window theorem follows from the second.** The hypothesis
`a_{n+1} = O(S_n / log S_n)` implies bounded gaps and condition (1). -/
theorem windowLog_of_window : WindowStatement → WindowLogStatement := by
  intro hW a ha hC
  obtain ⟨hpos, hmono, htend⟩ := ha
  obtain ⟨C, hC⟩ := hC
  have hSn : ∀ n : ℕ, (n : ℝ) ≤ S a n := fun n => by exact_mod_cast n_le_S hpos n
  -- eventually `log S_n ≥ max 2 C`
  have hev : ∀ᶠ n in atTop, Real.exp (max 2 C) ≤ (S a n : ℝ) := by
    filter_upwards [eventually_ge_atTop ⌈Real.exp (max 2 C)⌉₊] with n hn
    exact (Nat.le_ceil _).trans ((Nat.cast_le.2 hn).trans (hSn n))
  have hlogS : ∀ᶠ n in atTop, max 2 C ≤ Real.log (S a n) ∧ 0 < (S a n : ℝ) := by
    filter_upwards [hev] with n hn
    have hSpos : 0 < (S a n : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hn
    exact ⟨(Real.le_log_iff_exp_le hSpos).2 hn, hSpos⟩
  have hsmall : ∀ᶠ n in atTop, a n ≤ S a n := by
    filter_upwards [hC, hlogS] with n h1 ⟨h2, h3⟩
    have hl : 0 < Real.log (S a n) := by linarith [le_max_left 2 C]
    have : C * (S a n / Real.log (S a n)) ≤ S a n := by
      rw [mul_div_assoc', div_le_iff₀ hl]
      nlinarith [le_max_right 2 C]
    exact_mod_cast h1.trans this
  obtain ⟨N, hN⟩ := eventually_atTop.1 hsmall
  have hglob := overshoot_global (c := 0) (N := N) (fun n hn => by simpa using hN n hn)
  apply hW a ⟨hpos, hmono, htend⟩
  · exact ⟨0 + S a N + 1, by omega, fun n => by have := hglob n; omega⟩
  · refine ⟨C ^ 2 + 1, by positivity, ?_⟩
    filter_upwards [hC, hlogS] with n h1 ⟨h2, h3⟩
    have hl : 0 < Real.log (S a n) := by linarith [le_max_left 2 C]
    have hll : 0 < Real.log (Real.log (S a n)) :=
      Real.log_pos (by linarith [le_max_left 2 C])
    have hQ : 0 ≤ (3 + (C ^ 2 + 1) / Real.log (Real.log (S a n))) * (Q a n : ℝ) := by
      positivity
    have ha0 : (0 : ℝ) ≤ a n := Nat.cast_nonneg _
    have hsq : (a n : ℝ) ^ 2 ≤ (C * (S a n / Real.log (S a n))) ^ 2 :=
      pow_le_pow_left₀ ha0 h1 2
    have : (C * (S a n / Real.log (S a n))) ^ 2 ≤ (C ^ 2 + 1) * (S a n / Real.log (S a n)) ^ 2 := by
      rw [mul_pow]; nlinarith [sq_nonneg (S a n / Real.log (S a n))]
    linarith

end Erdos124Powers
