import Conjectures.ErdosRuzsaPrimeCovers.Harmonic
import Conjectures.ErdosRuzsaPrimeCovers.Sums
import Conjectures.ErdosRuzsaPrimeCovers.Products

/-!
# The probability bound in section 3

For a prime `p` with `N^{1/3} ≤ p ≤ √N`, `Y = √(N/p)` and an omitted prime `q < p` with
`log q ≥ 14`, let the other primes below `p` be chosen independently with probabilities between
`1/(2ℓ)` and `1/ℓ`.  Then the product of the chosen primes lies in `[Y/q, Y)` with probability
`≫ log q / log N`.  This is the bound `Pr(x - s_q ≤ T^{(q)} < x) ≥ c₂ s_q` of the written proof.
As there, the small primes `ℓ ≤ N^{1/100}` contribute at most `L/20` to the logarithm with
probability at least `1/2` (Markov), and then a single chosen large prime lands in a window.
Instead of the prime number theorem in dyadic intervals we use Mertens' estimate on the whole
window, whose logarithmic length is at least `14`; this is why the written constant absorbs the
omitted primes with `log q < 14`.
-/

namespace ErdosRuzsaPrimeCovers

open Finset Real

/-- One chosen prime in a window bounds the expectation below. -/
theorem inner_ge {Lg : Finset ℕ} {pr : ℕ → ℝ} (hLg : ∀ ℓ ∈ Lg, ℓ.Prime)
    (hpr : ∀ ℓ ∈ Lg, 1 / (2 * (ℓ : ℝ)) ≤ pr ℓ ∧ pr ℓ ≤ 1 / (ℓ : ℝ)) {f : Finset ℕ → ℝ}
    (hf0 : ∀ T ∈ Lg.powerset, 0 ≤ f T) {W : Finset ℕ} (hW : W ⊆ Lg)
    (hfW : ∀ ℓ ∈ W, 1 ≤ f {ℓ}) :
    (∏ ℓ ∈ Lg, (1 - 1 / (ℓ : ℝ))) / 2 * ∑ ℓ ∈ W, 1 / (ℓ : ℝ) ≤ Ex Lg pr f := by
  have hP : IsProb Lg pr := by
    intro ℓ hℓ
    have h1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast (hLg ℓ hℓ).one_lt.le
    have h0 : 0 ≤ 1 / (2 * (ℓ : ℝ)) := by positivity
    refine ⟨le_trans h0 (hpr ℓ hℓ).1, le_trans (hpr ℓ hℓ).2 ?_⟩
    rw [div_le_one (by linarith)]; exact h1
  refine le_trans ?_ (Ex_ge_singletons hP hf0)
  have hwt : ∀ ℓ ∈ Lg, (∏ x ∈ Lg, (1 - 1 / (x : ℝ))) / 2 * (1 / (ℓ : ℝ)) ≤ wt Lg pr {ℓ} := by
    intro ℓ hℓ
    rw [wt_singleton]
    have hℓ1 : (1 : ℝ) < ℓ := by exact_mod_cast (hLg ℓ hℓ).one_lt
    have e1 : ∏ x ∈ Lg, (1 - 1 / (x : ℝ)) ≤ ∏ x ∈ Lg.erase ℓ, (1 - 1 / (x : ℝ)) :=
      prod_one_sub_anti (erase_subset ℓ Lg) hLg
    have e2 : ∏ x ∈ Lg.erase ℓ, (1 - 1 / (x : ℝ)) ≤ ∏ x ∈ Lg.erase ℓ, (1 - pr x) := by
      apply prod_le_prod₀
      · intro x hx; exact one_sub_inv_nonneg (hLg x (mem_of_mem_erase hx))
      · intro x hx; linarith [(hpr x (mem_of_mem_erase hx)).2]
    have h0 : 0 ≤ ∏ x ∈ Lg, (1 - 1 / (x : ℝ)) := (prod_one_sub_pos Lg hLg).le
    have e3 : (∏ x ∈ Lg, (1 - 1 / (x : ℝ))) / 2 * (1 / (ℓ : ℝ)) =
        1 / (2 * (ℓ : ℝ)) * ∏ x ∈ Lg, (1 - 1 / (x : ℝ)) := by
      field_simp
    rw [e3]
    apply mul_le_mul (hpr ℓ hℓ).1 (le_trans e1 e2) h0
    linarith [(hpr ℓ hℓ).1, show (0 : ℝ) ≤ 1 / (2 * (ℓ : ℝ)) by positivity]
  rw [mul_sum]
  calc ∑ ℓ ∈ W, (∏ x ∈ Lg, (1 - 1 / (x : ℝ))) / 2 * (1 / (ℓ : ℝ))
      ≤ ∑ ℓ ∈ W, wt Lg pr {ℓ} * f {ℓ} := by
        apply sum_le_sum; intro ℓ hℓ
        have hw0 : 0 ≤ wt Lg pr {ℓ} :=
          wt_nonneg hP (mem_powerset.2 (singleton_subset_iff.2 (hW hℓ)))
        calc _ ≤ wt Lg pr {ℓ} := hwt ℓ (hW hℓ)
          _ = wt Lg pr {ℓ} * 1 := (mul_one _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_left (hfW ℓ hℓ) hw0
    _ ≤ ∑ ℓ ∈ Lg, wt Lg pr {ℓ} * f {ℓ} := by
        apply sum_le_sum_of_subset_of_nonneg hW
        intro ℓ hℓ _
        exact mul_nonneg (wt_nonneg hP (mem_powerset.2 (singleton_subset_iff.2 hℓ)))
          (hf0 _ (mem_powerset.2 (singleton_subset_iff.2 hℓ)))

/-- Reciprocal sum of the primes in a window `(lo, lo e^H)`. -/
theorem window_recip {lo H B : ℝ} (hlo : 2 ≤ lo) (hH : 12 ≤ H) (hB : Real.log (lo * exp H) ≤ B) :
    (H - 8) / B ≤ ∑ ℓ ∈ (Ioc ⌈lo⌉₊ (⌈lo * exp H⌉₊ - 1)).filter Nat.Prime, 1 / (ℓ : ℝ) := by
  set hi := lo * exp H
  set a := ⌈lo⌉₊
  set b := ⌈hi⌉₊ - 1
  have heH : 13 ≤ exp H := by linarith [Real.add_one_le_exp H]
  have hhi : 26 ≤ hi := by nlinarith
  have ha1 : (a : ℝ) < lo + 1 := Nat.ceil_lt_add_one (by linarith)
  have ha2 : lo ≤ a := Nat.le_ceil lo
  have hc1 : 1 ≤ ⌈hi⌉₊ := Nat.one_le_iff_ne_zero.2 (by
    intro h; have := Nat.le_ceil hi; rw [show ⌈hi⌉₊ = 0 from h] at this; norm_num at this
    linarith)
  have hb : (b : ℝ) = ⌈hi⌉₊ - 1 := by rw [Nat.cast_sub hc1]; simp
  have hb1 : hi - 1 ≤ b := by rw [hb]; linarith [Nat.le_ceil hi]
  have hb2 : (b : ℝ) < hi := by rw [hb]; linarith [Nat.ceil_lt_add_one (by linarith : 0 ≤ hi)]
  have hapos : (0 : ℝ) < a := by linarith
  have hratio : exp H / 3 * a ≤ b := by
    have : exp H / 3 * a ≤ exp H / 3 * (lo + 1) := by
      apply mul_le_mul_of_nonneg_left ha1.le; positivity
    have : exp H / 3 * (lo + 1) ≤ hi - 1 := by
      simp only [hi]; nlinarith
    linarith
  have hab : a ≤ b := by
    have : (a : ℝ) ≤ b := by nlinarith
    exact_mod_cast this
  have ha : 1 ≤ a := by
    have : (1 : ℝ) ≤ a := by linarith
    exact_mod_cast this
  have hb2' : 2 ≤ b := by
    have : (2 : ℝ) ≤ b := by linarith
    exact_mod_cast this
  have h := recSum_Ioc_ge ha hab hb2'
  have hbpos : (0 : ℝ) < b := by linarith
  have hlb : 0 < Real.log b := Real.log_pos (by linarith)
  have hlbB : Real.log b ≤ B := le_trans (Real.log_le_log hbpos hb2.le) hB
  have hdiff : H - 2 ≤ Real.log b - Real.log a := by
    rw [← Real.log_div hbpos.ne' hapos.ne']
    have h3 : exp H / 3 ≤ (b : ℝ) / a := by rw [le_div_iff₀ hapos]; exact hratio
    have h4 : Real.log (exp H / 3) ≤ Real.log ((b : ℝ) / a) :=
      Real.log_le_log (by positivity) h3
    rw [Real.log_div (exp_pos H).ne' (by norm_num), Real.log_exp] at h4
    have : Real.log 3 ≤ 2 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 3 by norm_num); linarith
    linarith
  refine le_trans ?_ h
  have hnum : 0 ≤ Real.log b - Real.log a - 6 := by linarith
  calc (H - 8) / B ≤ (Real.log b - Real.log a - 6) / B := by
        apply div_le_div_of_nonneg_right (by linarith) (by linarith)
    _ ≤ (Real.log b - Real.log a - 6) / Real.log b :=
        div_le_div_of_nonneg_left hnum hlb hlbB

/-- Membership in the window. -/
theorem mem_window {lo H : ℝ} {ℓ : ℕ}
    (hℓ : ℓ ∈ Ioc ⌈lo⌉₊ (⌈lo * exp H⌉₊ - 1)) : lo < ℓ ∧ (ℓ : ℝ) < lo * exp H := by
  rw [mem_Ioc] at hℓ
  constructor
  · exact lt_of_le_of_lt (Nat.le_ceil lo) (by exact_mod_cast hℓ.1)
  · have h1 : ℓ < ⌈lo * exp H⌉₊ := by omega
    exact Nat.lt_ceil.1 h1

/-- Mertens' estimate for `∑_{ℓ ≤ Z} log ℓ / ℓ`. -/
theorem logSum_primesLe_le {Z : ℝ} (hZ : 1 ≤ Z) :
    ∑ ℓ ∈ primesLe Z, Real.log ℓ / ℓ ≤ Real.log Z + 2 := by
  have hn : 1 ≤ ⌊Z⌋₊ := Nat.one_le_iff_ne_zero.2 (by
    intro h; rw [Nat.floor_eq_zero] at h; linarith)
  have e : ∑ ℓ ∈ primesLe Z, Real.log ℓ / ℓ = Erdos1188CoveringSystems.Sm ⌊Z⌋₊ := by
    unfold primesLe Erdos1188CoveringSystems.Sm Erdos1188CoveringSystems.aP
    rw [Nat.primesBelow, sum_filter]
  rw [e]
  refine le_trans (Erdos1188CoveringSystems.Sm_le _ hn) ?_
  have h1 : Real.log ⌊Z⌋₊ ≤ Real.log Z :=
    Real.log_le_log (by exact_mod_cast hn) (Nat.floor_le (by linarith))
  have h2 : Real.log 4 ≤ 2 := by
    have : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [this]; linarith [Real.log_two_lt_d9]
  linarith

end ErdosRuzsaPrimeCovers
