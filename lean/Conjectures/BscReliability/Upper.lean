import Conjectures.BscReliability.Binom
import Conjectures.BscReliability.Consts
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Theorem 1, upper half

If an ML decoder has maximum conditional error at most `2^{-n(E_c+η)}`, then all pair distances
are at least linear in `n`, and the union bound with the binomial tail estimate gives
`P ≤ c₂ S(C)/√n`.
-/

namespace BscReliability

open Finset Real

variable {n : ℕ}

lemma W_eq_rho {p : ℝ} (hp1 : p < 1) (x y : Word n) :
    W p x y = (1 - p) ^ n * (p / (1 - p)) ^ hammingDist x y := by
  have h1 : 1 - p ≠ 0 := by linarith
  have hd : hammingDist x y ≤ n := by
    simpa using hammingDist_le_card_fintype (x := x) (y := y)
  have e : (1 - p) ^ n = (1 - p) ^ hammingDist x y * (1 - p) ^ (n - hammingDist x y) := by
    rw [← pow_add, Nat.add_sub_cancel' hd]
  rw [W, div_pow, e]
  field_simp

lemma rho_mem {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) : 0 < p / (1 - p) ∧ p / (1 - p) < 1 :=
  ⟨div_pos hp0 (by linarith), (div_lt_one (by linarith)).2 (by linarith)⟩

lemma dist_le_of_W_le {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) {x x' y : Word n}
    (h : W p x y ≤ W p x' y) : hammingDist x' y ≤ hammingDist x y := by
  rw [W_eq_rho (by linarith), W_eq_rho (by linarith)] at h
  have hpos : 0 < (1 - p) ^ n := pow_pos (by linarith) n
  have h' := le_of_mul_le_mul_left h hpos
  exact (pow_le_pow_iff_right_of_lt_one₀ (rho_mem hp0 hp).1 (rho_mem hp0 hp).2).1 h'

lemma W_le_of_dist_le {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) {x x' y : Word n}
    (h : hammingDist x y ≤ hammingDist x' y) : W p x' y ≤ W p x y := by
  rw [W_eq_rho (by linarith), W_eq_rho (by linarith)]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (rho_mem hp0 hp).1.le (rho_mem hp0 hp).2.le h)
    (pow_nonneg (by linarith) n)

lemma condErr_eq_sum_ite (p : ℝ) (dec : Word n → Word n) (x : Word n) :
    condErr p dec x = ∑ y, if dec y ≠ x then W p x y else 0 := by
  rw [condErr, sum_filter]

/-- For any decoder, two distinct codewords at distance `l` have conditional errors summing to at least
`p^l`. -/
theorem pow_dist_le_condErr {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) (dec : Word n → Word n)
    {x x' : Word n} (hne : x ≠ x') : p ^ hammingDist x x' ≤ condErr p dec x + condErr p dec x' := by
  have hp1 : p ≤ 1 := by linarith
  set S := univ.filter (fun y => kf x' x y = hammingDist x' x) with hS
  have hsum : ∑ y ∈ S, W p x' y = p ^ hammingDist x x' := by
    rw [hS, sum_W_kf_eq hp0.ne' x' x, Nat.choose_self, Nat.sub_self, pow_zero, mul_one,
      Nat.cast_one, one_mul, hammingDist_comm]
  rw [← hsum, condErr_eq_sum_ite, condErr_eq_sum_ite]
  have hpt : ∀ y ∈ S, W p x' y ≤
      (if dec y ≠ x then W p x y else 0) + (if dec y ≠ x' then W p x' y else 0) := by
    intro y hy
    have hk : kf x' x y = hammingDist x' x := (mem_filter.1 hy).2
    have hd := dist_sub_dist x' x y
    rw [hk] at hd
    have hle : hammingDist x y ≤ hammingDist x' y := by omega
    have hW := W_le_of_dist_le hp0 hp hle
    by_cases h1 : dec y = x
    · simp [h1, hne]
    · simp only [ne_eq, h1, not_false_eq_true, ↓reduceIte]
      have : 0 ≤ if ¬dec y = x' then W p x' y else 0 := by
        split_ifs <;> simp [W_nonneg hp0.le hp1]
      linarith
  refine (sum_le_sum hpt).trans ?_
  rw [sum_add_distrib]
  apply add_le_add
  · exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun y _ _ => by split_ifs <;> simp [W_nonneg hp0.le hp1])
  · exact sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun y _ _ => by split_ifs <;> simp [W_nonneg hp0.le hp1])

/-- Union bound for an ML decoder: the conditional error is at most the sum over competitors of
the binomial tail `Pr(Bin(l,p) ≥ l/2)`, `l = d(x,x')`. -/
theorem condErr_le_tail {p : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) {C : Finset (Word n)}
    {dec : Word n → Word n} (hML : IsML p C dec) {x : Word n} (hx : x ∈ C) :
    condErr p dec x ≤ ∑ x' ∈ C.erase x, ∑ j ∈ range (hammingDist x x' + 1),
      (if hammingDist x x' ≤ 2 * j then bterm (hammingDist x x') p j else 0) := by
  have hp1 : p ≤ 1 := by linarith
  refine (condErr_le_split p (fun y => (hML y).1) hp0.le hp1 x).trans
    (sum_le_sum fun x' _ => ?_)
  set l := hammingDist x x' with hl
  have key := sum_W_mul_kf hp0.ne' x x' (fun j => if l ≤ 2 * j then (1 : ℝ) else 0)
  calc ∑ y ∈ univ.filter (fun y => dec y = x'), W p x y
      ≤ ∑ y ∈ univ.filter (fun y => dec y = x'), W p x y *
          (if l ≤ 2 * kf x x' y then (1 : ℝ) else 0) := by
        refine sum_le_sum fun y hy => ?_
        have hy' : dec y = x' := (mem_filter.1 hy).2
        have hW := (hML y).2 x hx
        rw [hy'] at hW
        have hd := dist_le_of_W_le hp0 hp hW
        have hs := dist_sub_dist x x' y
        have : l ≤ 2 * kf x x' y := by omega
        simp [this]
    _ ≤ ∑ y, W p x y * (if l ≤ 2 * kf x x' y then (1 : ℝ) else 0) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _)
          (fun y _ _ => mul_nonneg (W_nonneg hp0.le hp1 x y) (by split_ifs <;> norm_num))
    _ = _ := by
        rw [key]
        refine sum_congr rfl fun j _ => ?_
        unfold bterm
        split_ifs <;> simp [hl]

/-- **Theorem 1, upper half.** Fix `0 < p < 1/2` and `η > 0`. There are `c₂ > 0` and `N` such
that for every `n ≥ N`, every code `C` of length `n` and every maximum-likelihood decoder whose
conditional errors are all at most `2^{-n(E_c+η)}`, the average error satisfies
`P ≤ c₂ S(C)/√n`.  (No linearity, rate or size hypothesis.) -/
theorem thm1_upper {p η : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) (hη : 0 < η) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ (C : Finset (Word n)) (dec : Word n → Word n),
      IsML p C dec → (∀ x ∈ C, condErr p dec x ≤ (2 : ℝ) ^ (-(n : ℝ) * (Ec p + η))) →
      avgErr p C dec ≤ c₂ * energy p C / Real.sqrt n := by
  have hp1 : p < 1 := by linarith
  set K := (1 - p) / (1 - 2 * p) with hK
  have hKpos : 0 < K := div_pos (by linarith) (by linarith)
  set lam := -Real.log p with hlam
  have hlampos : 0 < lam := by rw [hlam]; linarith [Real.log_neg hp0 hp1]
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set c := η * Real.log 2 / (2 * lam) with hc
  have hcpos : 0 < c := by positivity
  refine ⟨K / Real.sqrt c, div_pos hKpos (Real.sqrt_pos.2 hcpos), ⌈2 / η⌉₊ + 1, ?_⟩
  intro n hn C dec hML hPm
  have hnR : (2 / η : ℝ) + 1 ≤ n := by
    have h1 : (2 / η : ℝ) ≤ ⌈2 / η⌉₊ := Nat.le_ceil _
    have h2 : ((⌈2 / η⌉₊ + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
    push_cast at h2; linarith
  have hnη : 2 ≤ (n : ℝ) * η := by
    have : 2 / η * η = 2 := div_mul_cancel₀ 2 hη.ne'
    nlinarith
  have hnpos : (0 : ℝ) < n := by
    have : (0 : ℝ) < 2 / η := by positivity
    linarith
  have hcn : 0 < c * n := mul_pos hcpos hnpos
  have hEc := Ec_nonneg hp0 hp1
  -- Step A: all pair distances are at least `c n`
  have hdist : ∀ x ∈ C, ∀ x' ∈ C.erase x, c * n ≤ hammingDist x x' := by
    intro x hx x' hx'
    have hne : x' ≠ x := (mem_erase.1 hx').1
    have hx'C : x' ∈ C := (mem_erase.1 hx').2
    have h1 := pow_dist_le_condErr hp0 hp dec (Ne.symm hne)
    have h2 : (2 : ℝ) ^ (-(n : ℝ) * (Ec p + η)) ≤ (2 : ℝ) ^ (-(n : ℝ) * η) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by nlinarith)
    have hb : p ^ hammingDist x x' ≤ 2 * (2 : ℝ) ^ (-(n : ℝ) * η) := by
      linarith [hPm x hx, hPm x' hx'C]
    have hlog := Real.log_le_log (pow_pos hp0 _) hb
    rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity),
      Real.log_rpow (by norm_num)] at hlog
    rw [hc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have : (hammingDist x x' : ℝ) * lam ≥ (n * η - 1) * Real.log 2 := by
      rw [hlam]; nlinarith
    nlinarith
  -- Step B/C: conditional errors
  have hcond : ∀ x ∈ C, condErr p dec x ≤ K / Real.sqrt (c * n) * pairSum p C x := by
    intro x hx
    refine (condErr_le_tail hp0 hp hML hx).trans ?_
    unfold pairSum
    rw [mul_sum]
    refine sum_le_sum fun x' hx' => ?_
    have hne : x' ≠ x := (mem_erase.1 hx').1
    have hl1 : 1 ≤ hammingDist x x' := hammingDist_pos.2 (Ne.symm hne)
    refine (binom_tail_le hp0 hp hl1).trans ?_
    have hd := hdist x hx x' hx'
    have hsq : 1 / Real.sqrt (hammingDist x x') ≤ 1 / Real.sqrt (c * n) :=
      one_div_le_one_div_of_le (Real.sqrt_pos.2 hcn) (Real.sqrt_le_sqrt hd)
    have hz := pow_nonneg (z_nonneg p) (hammingDist x x')
    calc K * (z p ^ hammingDist x x' / Real.sqrt (hammingDist x x'))
        = K * z p ^ hammingDist x x' * (1 / Real.sqrt (hammingDist x x')) := by ring
      _ ≤ K * z p ^ hammingDist x x' * (1 / Real.sqrt (c * n)) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = K / Real.sqrt (c * n) * z p ^ hammingDist x x' := by ring
  unfold avgErr energy
  have hsum : ∑ x ∈ C, condErr p dec x ≤ K / Real.sqrt (c * n) * ∑ x ∈ C, pairSum p C x := by
    rw [mul_sum]; exact sum_le_sum hcond
  rw [Real.sqrt_mul hcpos.le] at hsum
  rw [show K / Real.sqrt c * ((∑ x ∈ C, pairSum p C x) / C.card) / Real.sqrt n =
    K / (Real.sqrt c * Real.sqrt n) * (∑ x ∈ C, pairSum p C x) / C.card by
      field_simp]
  exact div_le_div_of_nonneg_right hsum (Nat.cast_nonneg _)

end BscReliability
