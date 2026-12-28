import Mathlib.Analysis.Complex.ExponentialBounds
import Conjectures.IntersectingFamilyDegree.ExceptionCounts

/-!
# A star-like family has no exceptions

Sections 5 and 6 of the written proof. Where the written proof uses the entropy of a uniform random
exception, this file uses the generating function bound `sum_pow_symmDiff_le` and Jensen's
inequality for the exponential function.
-/

open Finset Real

namespace IntersectingFamilyDegree

variable {α : Type*} [DecidableEq α]

namespace Exceptions

variable {V A : Finset α} {𝒢 ℋ : Finset (Finset α)} {k m : ℕ}

lemma pos (h : Exceptions V A 𝒢 ℋ k m) : 0 < #𝒢 := by
  have : A.Nonempty := card_pos.1 (by rw [h.card_A]; omega)
  obtain ⟨j, hj⟩ := this
  exact (Nat.zero_le _).trans_lt ((h.degree_lt j hj).trans_le (degree_le_card _ _))

/-- The total omission is at least `|𝒢|`. -/
lemma card_le_omit (h : Exceptions V A 𝒢 ℋ k m) : #𝒢 ≤ ∑ K ∈ 𝒢, #(A \ K) := by
  rw [card_eq_sum_ones]
  exact sum_le_sum fun K hK => h.one_le_omit hK

/-- Summed link inequality: display (10) before dividing. -/
lemma omit_mul_le (h : Exceptions V A 𝒢 ℋ k m) {t : ℕ} (ht : 1 ≤ t) (htk : t ≤ k + 1)
    (hg : #𝒢 ≤ (k + m - 2 + t - 1).choose (k + m - 2)) {R : ℝ}
    (hR : ((k + m - 2 + t - 1).choose (k + m - 2) : ℝ) * R ≤ (k + m - 2 + t - 1).choose (k - 2)) :
    ((∑ K ∈ 𝒢, #(A \ K) : ℕ) : ℝ) * R ≤ (∑ j ∈ A, degree 𝒢 j : ℕ) := by
  set a : ℕ := (k + m - 2 + t - 1).choose (k + m - 2) with ha
  set b : ℕ := (k + m - 2 + t - 1).choose (k - 2) with hb
  have ha0 : 0 < a := Nat.choose_pos (by omega)
  have h1 : (∑ K ∈ 𝒢, #(A \ K)) * b ≤ (∑ j ∈ A, degree 𝒢 j) * a := by
    have e : ∑ K ∈ 𝒢, #(A \ K) = ∑ j ∈ A, (#𝒢 - degree 𝒢 j) := by
      have := h.sum_omit
      have h2 : ∑ j ∈ A, (#𝒢 - degree 𝒢 j) + ∑ j ∈ A, degree 𝒢 j = (k + 1) * #𝒢 := by
        rw [← sum_add_distrib, ← h.card_A, ← smul_eq_mul, ← sum_const]
        exact sum_congr rfl fun j _ => Nat.sub_add_cancel (degree_le_card _ _)
      omega
    rw [e, sum_mul, sum_mul]
    exact sum_le_sum fun j hj => (h.link hj ht htk hg).trans
      (Nat.mul_le_mul_right _ (h.degree_lt j hj).le)
  have h1' : ((∑ K ∈ 𝒢, #(A \ K) : ℕ) : ℝ) * b ≤ (∑ j ∈ A, degree 𝒢 j : ℕ) * a := by
    exact_mod_cast h1
  have ha0' : (0 : ℝ) < a := by exact_mod_cast ha0
  refine le_of_mul_le_mul_right ?_ ha0'
  calc _ = ((∑ K ∈ 𝒢, #(A \ K) : ℕ) : ℝ) * (a * R) := by ring
    _ ≤ ((∑ K ∈ 𝒢, #(A \ K) : ℕ) : ℝ) * b := mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg _)
    _ ≤ _ := h1'

/-- The replacement for the entropy estimate: with `d` the mean number of omitted points of `A`,
`log |𝒢| ≤ 2 d s + e^{-s} |V|`. -/
lemma log_card_le (h : Exceptions V A 𝒢 ℋ k m) {s : ℝ} (hs : 0 ≤ s) :
    log #𝒢 ≤ 2 * ((∑ K ∈ 𝒢, #(A \ K) : ℕ) / #𝒢) * s + exp (-s) * #V := by
  have hg : (0 : ℝ) < #𝒢 := by exact_mod_cast h.pos
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = (∑ K ∈ 𝒢, #(A \ K) : ℕ) / #𝒢 := ⟨_, rfl⟩
  have hd' : (∑ K ∈ 𝒢, (#(A \ K) : ℝ)) = d * #𝒢 := by
    rw [hd, div_mul_cancel₀ _ hg.ne']; push_cast; rfl
  rw [← hd]
  have h1 := sum_pow_symmDiff_le h.A_sub (fun K hK => (h.mem_prop hK).1) (exp_pos (-s)).le
    (𝒮 := 𝒢)
  have h2 : ∀ K ∈ 𝒢, exp (-(2 * d * s)) * (1 + (2 * d - 2 * #(A \ K)) * s)
      ≤ exp (-s) ^ (#(A \ K) + #(K \ A)) := by
    intro K hK
    have hle : #(K \ A) ≤ #(A \ K) := by
      have e1 := card_sdiff_add_card_inter A K
      have e2 := card_sdiff_add_card_inter K A
      rw [inter_comm, (h.mem_prop hK).2] at e2
      rw [h.card_A] at e1
      omega
    rw [← exp_nat_mul]
    calc _ ≤ exp (-(2 * d * s)) * exp ((2 * d - 2 * #(A \ K)) * s) := by
          refine mul_le_mul_of_nonneg_left ?_ (exp_pos _).le
          have := add_one_le_exp ((2 * d - 2 * #(A \ K)) * s)
          linarith
      _ = exp (-(2 * #(A \ K) * s)) := by rw [← exp_add]; ring_nf
      _ ≤ _ := by
          refine exp_le_exp.2 ?_
          have : (#(K \ A) : ℝ) ≤ #(A \ K) := by exact_mod_cast hle
          push_cast
          nlinarith
  have h3 : exp (-(2 * d * s)) * #𝒢 ≤ (1 + exp (-s)) ^ #V := by
    refine le_trans (le_of_eq ?_) ((sum_le_sum h2).trans h1)
    rw [← mul_sum, sum_add_distrib, ← sum_mul, sum_sub_distrib]
    simp only [sum_const, nsmul_eq_mul, mul_one]
    rw [← mul_sum, hd']
    ring
  have h4 : (1 + exp (-s)) ^ #V ≤ exp (exp (-s) * #V) := by
    rw [mul_comm, exp_nat_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    linarith [add_one_le_exp (exp (-s))]
  have h5 := log_le_log (by positivity) (h3.trans h4)
  rw [log_mul (exp_pos _).ne' hg.ne', log_exp, log_exp] at h5
  linarith

/-- The number of members of `ℋ` with few points of `A`. -/
lemma card_few_le (h : Exceptions V A 𝒢 ℋ k m) {s e : ℝ} (hs : 0 ≤ s) :
    (#(ℋ.filter (fun L => (#(A ∩ L) : ℝ) < e)) : ℝ) ≤ exp ((2 * e + m) * s + exp (-s) * #V) := by
  set 𝒮 := ℋ.filter (fun L => (#(A ∩ L) : ℝ) < e) with h𝒮
  have h2 := h.two_le
  have h3 := h.three_le
  have h1 := sum_pow_symmDiff_le (sdiff_subset : V \ A ⊆ V)
    (fun L hL => (mem_powersetCard.1 (h.sizedH (mem_filter.1 hL).1)).1) (exp_pos (-s)).le (𝒮 := 𝒮)
  have h2' : ∀ L ∈ 𝒮, exp (-((2 * e + m) * s))
      ≤ exp (-s) ^ (#((V \ A) \ L) + #(L \ (V \ A))) := by
    intro L hL
    obtain ⟨hLH, hLe⟩ := mem_filter.1 hL
    obtain ⟨hLV, hLc⟩ := mem_powersetCard.1 (h.sizedH hLH)
    have e0 : L \ (V \ A) = A ∩ L := by
      ext a; simp only [mem_inter, mem_sdiff, not_and, not_not]
      exact ⟨fun hh => ⟨hh.2 (hLV hh.1), hh.1⟩, fun hh => ⟨hh.2, fun _ => hh.1⟩⟩
    have e1 : (V \ A) \ L = V \ (A ∪ L) := by
      ext a; simp only [mem_union, mem_sdiff, not_or]; tauto
    have e2 := card_sdiff_of_subset (union_subset h.A_sub hLV)
    have e3 := card_union_add_card_inter A L
    rw [h.card_V] at e2
    rw [h.card_A, hLc] at e3
    have e4 : #((V \ A) \ L) + #(L \ (V \ A)) ≤ 2 * #(A ∩ L) + m := by
      rw [e0, e1, e2]; omega
    rw [← exp_nat_mul]
    refine exp_le_exp.2 ?_
    have e5 : ((#((V \ A) \ L) + #(L \ (V \ A)) : ℕ) : ℝ) ≤ 2 * e + m := by
      have : ((#((V \ A) \ L) + #(L \ (V \ A)) : ℕ) : ℝ) ≤ 2 * #(A ∩ L) + m := by exact_mod_cast e4
      linarith
    nlinarith
  have h3' : exp (-((2 * e + m) * s)) * #𝒮 ≤ (1 + exp (-s)) ^ #V := by
    refine le_trans (le_of_eq ?_) ((sum_le_sum h2').trans h1)
    simp [mul_comm]
  have h4 : (1 + exp (-s)) ^ #V ≤ exp (exp (-s) * #V) := by
    rw [mul_comm (exp (-s)), exp_nat_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    linarith [add_one_le_exp (exp (-s))]
  have h5 := h3'.trans h4
  rw [exp_add]
  rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)] at h5
  exact h5

/-- The exceptions cannot be too sparse: `t` is at least a constant multiple of `k`. -/
lemma sparse (h : Exceptions V A 𝒢 ℋ k m) {c t : ℕ} (hc : 2 * k + m ≤ c * k)
    (hk : 20000 * c ≤ k) (ht : 1 ≤ t) (htk : t ≤ k - 1)
    (hg : #𝒢 ≤ (k + m - 2 + t - 1).choose (k + m - 2)) (hg' : ((t : ℝ) - 2) * log 2 ≤ log #𝒢) :
    (k : ℝ) / (10000 * c) < t := by
  by_contra hcon
  push Not at hcon
  have h2 := h.two_le
  have h3 := h.three_le
  have hc2 : 2 ≤ c := by
    by_contra hh
    have : c * k ≤ 1 * k := Nat.mul_le_mul_right _ (by omega)
    omega
  have hk4 : 40000 ≤ k := by omega
  have hcR : (2 : ℝ) ≤ c := by exact_mod_cast hc2
  have hkR : (40000 : ℝ) ≤ k := by exact_mod_cast hk4
  have hkc : 20000 * (c : ℝ) ≤ k := by exact_mod_cast hk
  have htR : (1 : ℝ) ≤ t := by exact_mod_cast ht
  have hG : (0 : ℝ) < #𝒢 := by exact_mod_cast h.pos
  have hratio := choose_ratio_sq (k + m - 2 + t - 1) (k - 2) m t h2 ht (by omega) (by omega)
  rw [show k - 2 + m = k + m - 2 by omega] at hratio
  have h1 := h.omit_mul_le ht (by omega) hg hratio
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = (∑ K ∈ 𝒢, #(A \ K) : ℕ) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (∑ j ∈ A, degree 𝒢 j : ℕ) := ⟨_, rfl⟩
  have hSD : S + D = (k + 1) * #𝒢 := by rw [hS, hD]; exact_mod_cast h.sum_omit
  have hSg : (#𝒢 : ℝ) ≤ S := by rw [hS]; exact_mod_cast h.card_le_omit
  obtain ⟨τ, hτ⟩ : ∃ τ : ℝ, τ = (t + 1) / k := ⟨_, rfl⟩
  have hk0 : (0 : ℝ) < k := by linarith
  have hτk : (t : ℝ) + 1 = τ * k := by rw [hτ]; field_simp
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hcτ : c * τ ≤ 1 / 5000 := by
    have : (1 : ℝ) ≤ k / (20000 * c) := by rw [le_div_iff₀ (by positivity)]; linarith
    have h5 : (t : ℝ) + 1 ≤ k / (5000 * c) := by
      have e1 : (k : ℝ) / (10000 * c) = 2 * (k / (20000 * c)) := by
        rw [← mul_div_assoc, div_eq_div_iff (by positivity) (by positivity)]; ring
      have e2 : (k : ℝ) / (5000 * c) = 4 * (k / (20000 * c)) := by
        rw [← mul_div_assoc, div_eq_div_iff (by positivity) (by positivity)]; ring
      rw [e1] at hcon; rw [e2]; linarith
    rw [hτk, le_div_iff₀ (by positivity)] at h5
    have : (c * τ) * k ≤ (1 / 5000) * k := by linarith
    exact le_of_mul_le_mul_right this hk0
  -- the mean omission
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = S / #𝒢 := ⟨_, rfl⟩
  have hSd : S = d * #𝒢 := by rw [hd, div_mul_cancel₀ _ hG.ne']
  have hd1 : 1 ≤ d := by rw [hd, le_div_iff₀ hG]; linarith
  have hdle : d ≤ 2 * τ ^ 2 * k := by
    rw [← hS, ← hD, show ((k - 2 : ℕ) : ℝ) = k - 2 by
      rw [Nat.cast_sub (by omega)]; norm_num] at h1
    have h4 : S * ((k - 1) / (t + 1)) ^ 2 ≤ (k + 1) * #𝒢 := by
      have : ((k : ℝ) - 2 + 1) = k - 1 := by ring
      rw [this] at h1; linarith
    rw [hSd, div_pow, mul_div_assoc', div_le_iff₀ (by positivity), hτk] at h4
    have h5 : d * (k - 1) ^ 2 ≤ (k + 1) * (τ * k) ^ 2 := by
      refine le_of_mul_le_mul_right ?_ hG
      linarith
    have h6 : ((k : ℝ) + 1) * k ≤ 2 * (k - 1) ^ 2 := by nlinarith
    have h7 : d * (k - 1) ^ 2 ≤ (2 * τ ^ 2 * k) * (k - 1) ^ 2 := by
      calc d * (k - 1) ^ 2 ≤ (k + 1) * (τ * k) ^ 2 := h5
        _ = ((k + 1) * k) * (τ ^ 2 * k) := by ring
        _ ≤ (2 * (k - 1) ^ 2) * (τ ^ 2 * k) := mul_le_mul_of_nonneg_right h6 (by positivity)
        _ = _ := by ring
    exact le_of_mul_le_mul_right h7 (by nlinarith)
  have ht100 : (100 : ℝ) ≤ t + 1 := by
    have : (1 : ℝ) * k ≤ 2 * (t + 1) ^ 2 := by
      rw [hτk]
      nlinarith
    nlinarith
  -- the logarithmic bounds
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = log (10 * c / τ) := ⟨_, rfl⟩
  have h2τ : 2 * τ ≤ c * τ := mul_le_mul_of_nonneg_right hcR hτ0.le
  have hτ1 : τ ≤ 1 := by linarith
  have hu : (1 : ℝ) ≤ 10 * c / τ := by rw [le_div_iff₀ hτ0]; linarith
  have hs0 : 0 ≤ s := by rw [hs]; exact log_nonneg hu
  have hes : exp (-s) = τ / (10 * c) := by
    rw [exp_neg, hs, exp_log (by positivity), inv_div]
  have h5 := h.log_card_le hs0
  rw [← hS, ← hd, hes, h.card_V] at h5
  have hN : ((2 * k + m - 1 : ℕ) : ℝ) ≤ c * k := by exact_mod_cast (by omega : 2 * k + m - 1 ≤ c * k)
  have h6 : τ / (10 * c) * ((2 * k + m - 1 : ℕ) : ℝ) ≤ τ * k / 10 := by
    calc _ ≤ τ / (10 * c) * (c * k) := mul_le_mul_of_nonneg_left hN (by positivity)
      _ = _ := by field_simp
  have hl2 := Real.log_two_gt_d9
  have h7 : 0.6 * (τ * k) ≤ log #𝒢 := by
    rw [← hτk]
    have := mul_le_mul_of_nonneg_left hl2.le (by linarith : (0 : ℝ) ≤ t - 2)
    linarith
  have h8 : d * s ≤ 2 * τ ^ 2 * k * s := mul_le_mul_of_nonneg_right hdle hs0
  have h9 : 1 / 8 * (τ * k) ≤ (τ * s) * (τ * k) := by linarith
  have h10 : 1 / 8 ≤ τ * s := le_of_mul_le_mul_right h9 (by positivity)
  have h11 : s ≤ 2 * √(10 * c / τ) := by rw [hs]; exact log_le_two_sqrt (by positivity)
  have h12 : (τ * √(10 * c / τ)) ^ 2 = 10 * (c * τ) := by
    rw [mul_pow, sq_sqrt (by positivity)]; field_simp
  have h13 : 1 / 16 ≤ τ * √(10 * c / τ) := by
    have := mul_le_mul_of_nonneg_left h11 hτ0.le
    linarith
  have h14 := pow_le_pow_left₀ (by norm_num) h13 2
  rw [h12] at h14
  linarith

/-- The least admissible parameter `t` of Section 5. -/
lemma exists_param (h : Exceptions V A 𝒢 ℋ k m) {t₀ : ℕ} (h0 : 1 ≤ t₀) (h1 : t₀ ≤ k - 1)
    (hg : #𝒢 ≤ (k + m - 2 + t₀ - 1).choose (k + m - 2)) :
    ∃ t, 1 ≤ t ∧ t ≤ t₀ ∧ #𝒢 ≤ (k + m - 2 + t - 1).choose (k + m - 2) ∧
      ((t : ℝ) - 2) * log 2 ≤ log #𝒢 := by
  classical
  have h2 := h.two_le
  have h3 := h.three_le
  have hex : ∃ t, 1 ≤ t ∧ #𝒢 ≤ (k + m - 2 + t - 1).choose (k + m - 2) := ⟨t₀, h0, hg⟩
  have hs := Nat.find_spec hex
  have hle : Nat.find hex ≤ t₀ := Nat.find_min' hex ⟨h0, hg⟩
  refine ⟨Nat.find hex, hs.1, hle, hs.2, ?_⟩
  have hG : (1 : ℝ) ≤ #𝒢 := by exact_mod_cast h.pos
  have hl : 0 ≤ log #𝒢 := log_nonneg hG
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  by_cases h4 : Nat.find hex ≤ 2
  · have : (Nat.find hex : ℝ) ≤ 2 := by exact_mod_cast h4
    nlinarith
  · push Not at h4
    have h5 := Nat.find_min hex (m := Nat.find hex - 1) (by omega)
    push Not at h5
    have h6 := h5 (by omega)
    have h7 := two_pow_le_choose (k + m - 2) (Nat.find hex - 2) (by omega)
    rw [show k + m - 2 + (Nat.find hex - 1) - 1 = k + m - 2 + (Nat.find hex - 2) by omega] at h6
    have h8 : ((2 : ℝ) ^ (Nat.find hex - 2)) ≤ #𝒢 := by exact_mod_cast (h7.trans h6.le)
    have h9 := log_le_log (by positivity) h8
    rw [log_pow, Nat.cast_sub h4.le] at h9
    exact_mod_cast h9

end Exceptions

/-- Smallness of `|𝒢|` in terms of the two top parameters that are used. -/
lemma small_bound {k m c r : ℕ} (hm : 2 ≤ m) (hc : 2 * k + m ≤ c * k) (hr : 2 * r + 2 ≤ k) {g : ℕ}
    (hg : (g : ℝ) ≤ 1 / (2 * c) ^ r * (2 * k + m - 1).choose k) :
    g ≤ (2 * k + m - 1 - r).choose (k + m - 1) ∧ g ≤ (2 * k + m - 1 - r).choose (k + m - 2) := by
  have h1 := choose_top_le (2 * k + m - 1) (k + m - 1) (2 * c) r (by
    have : 2 * (2 * k + m - 1 - (k + m - 1) - r + 1) = 2 * (k - r + 1) := by congr 2; omega
    have h2 : k * c ≤ 2 * (k - r + 1) * c := Nat.mul_le_mul_right _ (by omega)
    have h3 : 2 * c * (2 * k + m - 1 - (k + m - 1) - r + 1) = 2 * (k - r + 1) * c := by
      rw [← this]; ring
    rw [h3]
    rw [mul_comm c k] at hc
    omega) (by omega)
  have hc0 : 0 < c := by
    rcases Nat.eq_zero_or_pos c with rfl | h
    · omega
    · exact h
  have hs : (2 * k + m - 1).choose k = (2 * k + m - 1).choose (k + m - 1) := by
    rw [← Nat.choose_symm (by omega : k ≤ 2 * k + m - 1)]
    congr 1; omega
  rw [hs] at hg
  have h3 : g ≤ (2 * k + m - 1 - r).choose (k + m - 1) := by
    have h1' : ((2 * k + m - 1).choose (k + m - 1) : ℝ)
        ≤ (2 * c) ^ r * (2 * k + m - 1 - r).choose (k + m - 1) := by exact_mod_cast h1
    have h4 : (g : ℝ) ≤ (2 * k + m - 1 - r).choose (k + m - 1) := by
      refine hg.trans ?_
      rw [one_div, inv_mul_le_iff₀ (by positivity)]
      exact h1'
    exact_mod_cast h4
  refine ⟨h3, h3.trans ?_⟩
  have h5 := Nat.choose_succ_right_eq (2 * k + m - 1 - r) (k + m - 2)
  rw [show k + m - 2 + 1 = k + m - 1 by omega] at h5
  refine Nat.le_of_mul_le_mul_right ?_ (by omega : 0 < k + m - 1)
  rw [h5]
  exact Nat.mul_le_mul_left _ (by omega)

set_option maxHeartbeats 1000000 in
/-- **Sections 4 to 6.** If the exceptions form a small enough proportion of all `k`-sets, there
are none. -/
theorem exceptions_absurd (C : ℕ) : ∃ ε : ℝ, 0 < ε ∧ ∃ k₀ : ℕ, ∀ {α : Type} [DecidableEq α]
    {V A : Finset α} {𝒢 ℋ : Finset (Finset α)} {k m : ℕ}, k₀ ≤ k → m ≤ C * k →
    Exceptions V A 𝒢 ℋ k m → (#𝒢 : ℝ) ≤ ε * (2 * k + m - 1).choose k → False := by
  obtain ⟨c, hcdef⟩ : ∃ c : ℕ, c = C + 2 := ⟨_, rfl⟩
  have hc2 : (2 : ℝ) ≤ c := by rw [hcdef]; push_cast; linarith [(Nat.cast_nonneg C : (0:ℝ) ≤ C)]
  obtain ⟨θ, hθ⟩ : ∃ θ : ℝ, θ = 1 / (10000 * c) := ⟨_, rfl⟩
  have hθ0 : 0 < θ := by rw [hθ]; positivity
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one (by positivity)]; linarith
  obtain ⟨s, hs⟩ : ∃ s : ℝ, s = log (16 * c / θ) := ⟨_, rfl⟩
  have hs1 : 1 ≤ s := by
    rw [hs, le_log_iff_exp_le (by positivity), le_div_iff₀ hθ0]
    nlinarith [exp_one_lt_d9]
  have hes : exp (-s) = θ / (16 * c) := by
    rw [exp_neg, hs, exp_log (by positivity), inv_div]
  obtain ⟨η, hη⟩ : ∃ η : ℝ, η = θ / (32 * s) := ⟨_, rfl⟩
  have hη0 : 0 < η := by rw [hη]; positivity
  have hηs : η * s = θ / 32 := by rw [hη]; field_simp
  have hη1 : η ≤ 1 := by nlinarith
  obtain ⟨Q, hQ⟩ := exists_nat_ge (16 * c * s / (η * θ))
  obtain ⟨c₂, hc₂⟩ : ∃ c₂ : ℝ, c₂ = 1 + 1 / η := ⟨_, rfl⟩
  have hc₂0 : 0 < c₂ := by rw [hc₂]; positivity
  obtain ⟨q, hq⟩ := exists_nat_ge (12 * c₂)
  obtain ⟨k₁, hk₁⟩ := exists_nat_ge (12 / θ)
  refine ⟨1 / (2 * c) ^ (Q + q + 4), by positivity, 20000 * c + 2 * (Q + q + 4) + 2 + k₁, ?_⟩
  intro α _ V A 𝒢 ℋ k m hk hmC h hg
  have h2 := h.two_le
  have h3 := h.three_le
  have hc : 2 * k + m ≤ c * k := by rw [hcdef, add_mul]; omega
  obtain ⟨g1, g2⟩ := small_bound (r := Q + q + 4) h2 hc (by omega) hg
  have g3 : #𝒢 ≤ (k + m - 2 + (k - 1 - Q) - 1).choose (k + m - 2) :=
    g2.trans (Nat.choose_le_choose _ (by omega))
  have g4 : #𝒢 ≤ (2 * k + m - 2 - q).choose (k + m - 1) :=
    g1.trans (Nat.choose_le_choose _ (by omega))
  obtain ⟨t, ht1, htQ, htg, htl⟩ := h.exists_param (by omega) (by omega) g3
  have hsp := h.sparse hc (by omega) ht1 (by omega) htg htl
  have hkR : (0 : ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hsp' : θ * k < t := by rw [hθ]; calc _ = (k : ℝ) / (10000 * c) := by ring
                                       _ < _ := hsp
  have hG : (0 : ℝ) < #𝒢 := by exact_mod_cast h.pos
  have hkθ : 12 ≤ θ * k := by
    have : (k₁ : ℝ) ≤ k := by exact_mod_cast (by omega : k₁ ≤ k)
    have := hk₁.trans this
    rw [div_le_iff₀ hθ0] at this
    linarith
  have hl2 := Real.log_two_gt_d9
  have hlog : θ * k / 2 ≤ log #𝒢 := by nlinarith
  have hN : ((2 * k + m - 1 : ℕ) : ℝ) ≤ c * k := by exact_mod_cast (by omega : 2 * k + m - 1 ≤ c * k)
  have hNe : exp (-s) * #V ≤ θ * k / 16 := by
    rw [h.card_V, hes]
    calc _ ≤ θ / (16 * c) * (c * k) := mul_le_mul_of_nonneg_left hN (by positivity)
      _ = _ := by field_simp
  obtain ⟨S, hS⟩ : ∃ S : ℝ, S = (∑ K ∈ 𝒢, #(A \ K) : ℕ) := ⟨_, rfl⟩
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = (∑ j ∈ A, degree 𝒢 j : ℕ) := ⟨_, rfl⟩
  have hSD : S + D = (k + 1) * #𝒢 := by rw [hS, hD]; exact_mod_cast h.sum_omit
  have hSg : (#𝒢 : ℝ) ≤ S := by rw [hS]; exact_mod_cast h.card_le_omit
  have hrat := choose_ratio_bernoulli (k + m - 2 + t - 1) (k - 2) m t Q ht1 (by omega) (by omega)
  rw [show k - 2 + m = k + m - 2 by omega] at hrat
  have hom := h.omit_mul_le ht1 (by omega) htg hrat
  rw [← hS, ← hD] at hom
  by_cases hmη : η * k ≤ m
  · -- a gap proportional to `k`
    obtain ⟨d, hd⟩ : ∃ d : ℝ, d = S / #𝒢 := ⟨_, rfl⟩
    have hSd : S = d * #𝒢 := by rw [hd, div_mul_cancel₀ _ hG.ne']
    have hd0 : 0 < d := by rw [hd]; exact div_pos (by linarith) hG
    have h5 := h.log_card_le (by linarith : 0 ≤ s)
    rw [← hS, ← hd] at h5
    have hden : ((k - 2 : ℕ) : ℝ) + m + 1 ≤ c * k := by exact_mod_cast (by omega : k - 2 + m + 1 ≤ c * k)
    have h6 : η * Q / c ≤ m * (Q / ((k - 2 : ℕ) + m + 1)) := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
      calc η * Q * (((k - 2 : ℕ) : ℝ) + m + 1) ≤ η * Q * (c * k) :=
            mul_le_mul_of_nonneg_left hden (by positivity)
        _ = (η * k) * (Q * c) := by ring
        _ ≤ m * (Q * c) := mul_le_mul_of_nonneg_right hmη (by positivity)
        _ = _ := by ring
    have h7 : 16 * s / θ ≤ η * Q / c := by
      rw [div_le_iff₀ (by positivity)] at hQ
      rw [div_le_div_iff₀ hθ0 (by positivity)]
      linarith
    have h8 : d * (16 * s / θ) ≤ k + 1 := by
      refine le_of_mul_le_mul_right ?_ hG
      have : S * (16 * s / θ) ≤ S * (1 + m * (Q / ((k - 2 : ℕ) + m + 1))) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      calc d * (16 * s / θ) * #𝒢 = S * (16 * s / θ) := by rw [hSd]; ring
        _ ≤ (k + 1) * #𝒢 := by linarith
    rw [mul_div_assoc', div_le_iff₀ hθ0] at h8
    linarith
  · -- a gap that is a small proportion of `k`
    push Not at hmη
    have hmk : (m : ℝ) ≤ k := by
      have := mul_le_mul_of_nonneg_right hη1 hkR.le
      linarith
    have hmk' : m ≤ k := by exact_mod_cast hmk
    have hD2 : (k + 1) / 2 * #𝒢 ≤ D := by
      have : 0 ≤ S * (m * (Q / ((k - 2 : ℕ) + m + 1))) := by
        have : 0 ≤ S := by linarith
        positivity
      linarith
    have hDk : D ≤ k * #𝒢 := by linarith
    -- the excluded sets
    have hH : (#ℋ : ℝ) ≤ c₂ * #𝒢 := by
      have e1 : #(ℋ.filter (fun L => (#(A ∩ L) : ℝ) < η * k))
          + #(ℋ.filter (fun L => ¬ (#(A ∩ L) : ℝ) < η * k)) = #ℋ :=
        card_filter_add_card_filter_not _
      have e2 : (#(ℋ.filter (fun L => (#(A ∩ L) : ℝ) < η * k)) : ℝ) ≤ #𝒢 := by
        refine (h.card_few_le (by linarith : 0 ≤ s)).trans ?_
        rw [← le_log_iff_exp_le hG]
        refine le_trans ?_ hlog
        have : (2 * (η * k) + m) * s ≤ 3 * k * (θ / 32) := by
          rw [← hηs]; nlinarith
        linarith
      have e3 : (#(ℋ.filter (fun L => ¬ (#(A ∩ L) : ℝ) < η * k)) : ℝ) * (η * k) ≤ D := by
        have e4 : ∑ j ∈ A, degree ℋ j ≤ ∑ j ∈ A, degree 𝒢 j :=
          sum_le_sum fun j hj => (h.degree_lt j hj).le
        rw [sum_degree] at e4
        have e4' : (∑ L ∈ ℋ, (#(A ∩ L) : ℝ)) ≤ D := by rw [hD]; exact_mod_cast e4
        refine le_trans ?_ e4'
        rw [← nsmul_eq_mul, ← sum_const]
        refine (sum_le_sum fun L hL => ?_).trans
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _)
        exact not_lt.1 (mem_filter.1 hL).2
      have e5 : (#(ℋ.filter (fun L => ¬ (#(A ∩ L) : ℝ) < η * k)) : ℝ) ≤ 1 / η * #𝒢 := by
        rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hη0]
        refine le_of_mul_le_mul_right ?_ hkR
        linarith
      have e1' : (#(ℋ.filter (fun L => (#(A ∩ L) : ℝ) < η * k)) : ℝ)
          + #(ℋ.filter (fun L => ¬ (#(A ∩ L) : ℝ) < η * k)) = #ℋ := by exact_mod_cast e1
      rw [hc₂]; linarith
    -- the upper bound for the larger layer
    obtain ⟨E, hE⟩ : ∃ E : ℝ, E = (∑ j ∈ A, degree (Exceptions.larger V 𝒢 k m) j : ℕ) := ⟨_, rfl⟩
    have hm1 : (1 : ℝ) ≤ m - 1 := by
      have : (2 : ℝ) ≤ m := by exact_mod_cast h2
      linarith
    have hU : (#(Exceptions.larger V 𝒢 k m) : ℝ) ≤ 2 * (c₂ * #𝒢) := by
      have e1 : (k : ℝ) * #(Exceptions.larger V 𝒢 k m) ≤ (k + m) * #ℋ := by
        exact_mod_cast h.card_larger
      refine le_of_mul_le_mul_left ?_ hkR
      calc _ ≤ ((k : ℝ) + m) * #ℋ := e1
        _ ≤ (2 * k) * (c₂ * #𝒢) := by gcongr; linarith
        _ = _ := by ring
    have hup : E ≤ D + 3 * (m - 1) * (c₂ * #𝒢) := by
      have e1 : E ≤ #(Exceptions.larger V 𝒢 k m) + (∑ j ∈ A, degree ℋ j : ℕ) + (m - 1) * #ℋ := by
        have := h.degree_larger_le
        rw [hE, show (m : ℝ) - 1 = ((m - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega)]; norm_num]
        exact_mod_cast this
      have e2 : ((∑ j ∈ A, degree ℋ j : ℕ) : ℝ) ≤ D := by
        rw [hD]; exact_mod_cast sum_le_sum fun j hj => (h.degree_lt j hj).le
      have e3 : ((m : ℝ) - 1) * #ℋ ≤ (m - 1) * (c₂ * #𝒢) := mul_le_mul_of_nonneg_left hH (by linarith)
      have e4 : 1 * (c₂ * #𝒢) ≤ ((m : ℝ) - 1) * (c₂ * #𝒢) :=
        mul_le_mul_of_nonneg_right hm1 (by positivity)
      linarith
    -- the lower bound
    have hlow : D * (1 + (m - 1) * ((q + 1) / (2 * k))) ≤ E := by
      have e1 := choose_ratio_bernoulli (2 * k + m - 2 - q) k (m - 1) (k - q) (q + 1) (by omega)
        (by omega) (by omega)
      rw [show k + (m - 1) = k + m - 1 by omega] at e1
      obtain ⟨a, ha⟩ : ∃ a, a = (2 * k + m - 2 - q).choose (k + m - 1) := ⟨_, rfl⟩
      obtain ⟨b, hb⟩ : ∃ b, b = (2 * k + m - 2 - q).choose k := ⟨_, rfl⟩
      have ha0 : (0 : ℝ) < a := by rw [ha]; exact_mod_cast Nat.choose_pos (by omega)
      rw [← ha, ← hb] at e1
      have e2 : D * b ≤ E * a := by
        have : (∑ j ∈ A, degree 𝒢 j) * b
            ≤ (∑ j ∈ A, degree (Exceptions.larger V 𝒢 k m) j) * a := by
          rw [sum_mul, sum_mul, ha, hb]
          exact sum_le_sum fun j hj => h.link_larger hj (by omega) g4
        rw [hD, hE]; exact_mod_cast this
      have hD0 : 0 ≤ D := by rw [hD]; positivity
      refine le_of_mul_le_mul_right ?_ ha0
      refine le_trans ?_ e2
      have e3 : ((m : ℝ) - 1) * ((q + 1) / (2 * k))
          ≤ ((m - 1 : ℕ) : ℝ) * (((q + 1 : ℕ) : ℝ) / (k + (m - 1 : ℕ) + 1)) := by
        rw [Nat.cast_sub (by omega)]
        push_cast
        gcongr
        · linarith
      calc _ = D * (a * (1 + (m - 1) * ((q + 1) / (2 * k)))) := by ring
        _ ≤ D * (a * (1 + ((m - 1 : ℕ) : ℝ) * (((q + 1 : ℕ) : ℝ) / (k + (m - 1 : ℕ) + 1)))) := by
            gcongr
        _ ≤ _ := mul_le_mul_of_nonneg_left e1 hD0
    have f1 : D * ((q + 1) / (2 * k)) ≤ 3 * (c₂ * #𝒢) := by
      refine le_of_mul_le_mul_left ?_ (by linarith : (0 : ℝ) < m - 1)
      linarith
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)] at f1
    have f2 : ((k + 1) / 2 * #𝒢) * (q + 1) ≤ D * (q + 1) :=
      mul_le_mul_of_nonneg_right hD2 (by positivity)
    have f3 : (k * #𝒢) * ((q : ℝ) + 1) ≤ (k * #𝒢) * (12 * c₂) := by nlinarith
    have f4 := le_of_mul_le_mul_left f3 (by positivity)
    linarith

end IntersectingFamilyDegree
