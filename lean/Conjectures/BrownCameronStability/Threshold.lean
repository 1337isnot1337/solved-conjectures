import Conjectures.BrownCameronStability.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! The tuned graph order `n_k`: the least `n ≥ k` with `μ_k(n) ≥ λ`, and the two-sided
estimate `c k ≤ n_k ρ^{2(k-1)} ≤ C k`, where `q = ρ^4`. -/

set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
set_option linter.unusedVariables false

open Finset

namespace BrownCameronStability

lemma pow_choose_two_eq (ρ : ℝ) (k : ℕ) : (ρ ^ 4) ^ k.choose 2 = (ρ ^ (2 * (k - 1))) ^ k := by
  rw [← pow_mul, ← pow_mul]
  congr 1
  have := two_mul_choose_two k
  calc 4 * k.choose 2 = 2 * (2 * k.choose 2) := by ring
    _ = 2 * (k * (k - 1)) := by rw [this]
    _ = 2 * (k - 1) * k := by ring

lemma exists_threshold {q lam : ℝ} (hq : 0 < q) {k : ℕ} (hk : 1 ≤ k) :
    ∃ n, k ≤ n ∧ lam ≤ mu n k q := by
  obtain ⟨m0, hm0⟩ := exists_nat_ge (lam * (k.factorial : ℝ) / q ^ k.choose 2)
  set m := m0 + 1 with hm
  refine ⟨k - 1 + m, by omega, ?_⟩
  have hc := Nat.pow_le_choose (α := ℝ) k (k - 1 + m)
  have h1 : k - 1 + m + 1 - k = m := by omega
  rw [h1] at hc
  have hmk : (m : ℝ) ≤ (m : ℝ) ^ k := by
    have : (1 : ℝ) ≤ m := by rw [hm]; push_cast; linarith [(Nat.cast_nonneg m0 : (0:ℝ) ≤ m0)]
    calc (m : ℝ) = (m : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (m : ℝ) ^ k := pow_le_pow_right₀ this hk
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hqk : 0 < q ^ k.choose 2 := pow_pos hq _
  unfold mu
  have h2 : lam ≤ (m : ℝ) / k.factorial * q ^ k.choose 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hfac]
    rw [div_le_iff₀ hqk] at hm0
    have : (m0 : ℝ) ≤ m := by rw [hm]; push_cast; linarith
    nlinarith
  calc lam ≤ (m : ℝ) / k.factorial * q ^ k.choose 2 := h2
    _ ≤ ((m : ℝ) ^ k / k.factorial) * q ^ k.choose 2 := by
        apply mul_le_mul_of_nonneg_right _ hqk.le
        exact div_le_div_of_nonneg_right hmk hfac.le
    _ ≤ ((k - 1 + m).choose k : ℝ) * q ^ k.choose 2 :=
        mul_le_mul_of_nonneg_right hc hqk.le

lemma dite_pos' {α : Sort*} {c : Prop} [Decidable c] (h : c) (a : c → α) (b : ¬ c → α) :
    dite c a b = a h := by simp [h]

open Classical in
/-- The tuned order: least `n ≥ k` with `λ ≤ μ_k(n)`. -/
noncomputable def nk (q lam : ℝ) (k : ℕ) : ℕ :=
  if h : ∃ n, k ≤ n ∧ lam ≤ mu n k q then Nat.find h else k

variable {q lam : ℝ}

lemma nk_spec (hq : 0 < q) {k : ℕ} (hk : 1 ≤ k) :
    k ≤ nk q lam k ∧ lam ≤ mu (nk q lam k) k q := by
  classical
  have h := exists_threshold (lam := lam) hq hk
  unfold nk
  rw [dite_pos' h]
  exact Nat.find_spec h

lemma nk_min (hq : 0 < q) {k : ℕ} (hk : 1 ≤ k) (hlt : k < nk q lam k) :
    mu (nk q lam k - 1) k q < lam := by
  classical
  have h := exists_threshold (lam := lam) hq hk
  have hmin : ∀ m, m < nk q lam k → ¬ (k ≤ m ∧ lam ≤ mu m k q) := by
    intro m hm
    unfold nk at hm
    rw [dite_pos' h] at hm
    exact Nat.find_min h hm
  have := hmin (nk q lam k - 1) (by omega)
  push Not at this
  exact this (by omega)

variable {ρ : ℝ}

/-- Lower estimate: `min(1,λ) k ≤ e · n_k ρ^{2(k-1)}`. -/
lemma nk_lower (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hlam : 0 < lam) {k : ℕ} (hk : 1 ≤ k) :
    min 1 lam * k ≤ Real.exp 1 * nk (ρ ^ 4) lam k * ρ ^ (2 * (k - 1)) := by
  obtain ⟨hkn, hmu⟩ := nk_spec (lam := lam) (by positivity : (0:ℝ) < ρ ^ 4) hk
  set n := nk (ρ ^ 4) lam k
  set R := ρ ^ (2 * (k - 1)) with hR
  have hR0 : 0 ≤ R := by positivity
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  unfold mu at hmu
  rw [pow_choose_two_eq] at hmu
  have hc := Nat.choose_le_pow_div (α := ℝ) k n
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hexp : (k : ℝ) ^ k / k.factorial ≤ Real.exp 1 ^ k := by
    rw [Real.exp_one_pow]; exact Real.pow_div_factorial_le_exp (k : ℝ) hkpos.le k
  set x := Real.exp 1 * n * R / k with hx
  have hx0 : 0 ≤ x := by positivity
  have hlamx : lam ≤ x ^ k := by
    have e1 : x ^ k = (Real.exp 1) ^ k * ((n : ℝ) ^ k / (k : ℝ) ^ k) * R ^ k := by
      rw [hx, div_pow, mul_pow, mul_pow]; ring
    rw [e1]
    have hkk : (0 : ℝ) < (k : ℝ) ^ k := by positivity
    calc lam ≤ (n.choose k : ℝ) * R ^ k := hmu
      _ ≤ ((n : ℝ) ^ k / k.factorial) * R ^ k := mul_le_mul_of_nonneg_right hc (by positivity)
      _ = ((k : ℝ) ^ k / k.factorial) * ((n : ℝ) ^ k / (k : ℝ) ^ k) * R ^ k := by
          field_simp
      _ ≤ Real.exp 1 ^ k * ((n : ℝ) ^ k / (k : ℝ) ^ k) * R ^ k := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          exact mul_le_mul_of_nonneg_right hexp (by positivity)
  have hxge : min 1 lam ≤ x := by
    by_contra hcon
    push Not at hcon
    have hx1 : x < 1 := lt_of_lt_of_le hcon (min_le_left _ _)
    have : x ^ k ≤ x := by
      calc x ^ k ≤ x ^ 1 := pow_le_pow_of_le_one hx0 hx1.le hk
        _ = x := pow_one x
    have : x < lam := lt_of_lt_of_le hcon (min_le_right _ _)
    linarith
  rw [hx, le_div_iff₀ hkpos] at hxge
  linarith

/-- Upper estimate: `(n_k - k) ρ^{2(k-1)} ≤ max(1,λ) k` when `k < n_k`. -/
lemma nk_upper (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hlam : 0 < lam) {k : ℕ} (hk : 1 ≤ k)
    (hlt : k < nk (ρ ^ 4) lam k) :
    ((nk (ρ ^ 4) lam k : ℝ) - k) * ρ ^ (2 * (k - 1)) ≤ max 1 lam * k := by
  have hmu := nk_min (lam := lam) (by positivity : (0:ℝ) < ρ ^ 4) hk hlt
  set n := nk (ρ ^ 4) lam k
  set R := ρ ^ (2 * (k - 1)) with hR
  have hR0 : 0 ≤ R := by positivity
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  unfold mu at hmu
  rw [pow_choose_two_eq] at hmu
  have hc := Nat.pow_le_choose (α := ℝ) k (n - 1)
  have h1 : n - 1 + 1 - k = n - k := by omega
  rw [h1] at hc
  have hfac : (0 : ℝ) < k.factorial := by exact_mod_cast k.factorial_pos
  have hfk : (k.factorial : ℝ) ≤ (k : ℝ) ^ k := by exact_mod_cast Nat.factorial_le_pow k
  have hnk : ((n - k : ℕ) : ℝ) = (n : ℝ) - k := by rw [Nat.cast_sub hlt.le]
  set y := ((n : ℝ) - k) * R / k with hy
  have hy0 : 0 ≤ y := by
    have : (k : ℝ) ≤ n := by exact_mod_cast hlt.le
    rw [hy]; apply div_nonneg (mul_nonneg (by linarith) hR0) hkpos.le
  have hylam : y ^ k < lam := by
    have e1 : y ^ k = (((n : ℝ) - k) ^ k / (k : ℝ) ^ k) * R ^ k := by
      rw [hy, div_pow, mul_pow]; ring
    rw [e1]
    calc (((n : ℝ) - k) ^ k / (k : ℝ) ^ k) * R ^ k
        ≤ (((n : ℝ) - k) ^ k / k.factorial) * R ^ k := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply div_le_div_of_nonneg_left _ hfac hfk
          have : (k : ℝ) ≤ n := by exact_mod_cast hlt.le
          exact pow_nonneg (by linarith) _
      _ ≤ ((n - 1).choose k : ℝ) * R ^ k := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          rw [← hnk]; exact hc
      _ < lam := hmu
  have hylt : y < max 1 lam := by
    by_contra hcon
    push Not at hcon
    have hy1 : 1 ≤ y := le_trans (le_max_left _ _) hcon
    have : y ≤ y ^ k := by
      calc y = y ^ 1 := (pow_one y).symm
        _ ≤ y ^ k := pow_le_pow_right₀ hy1 hk
    have : lam ≤ y := le_trans (le_max_right _ _) hcon
    linarith
  rw [hy, div_lt_iff₀ hkpos] at hylt
  linarith

end BrownCameronStability
