import Conjectures.HallTenenbaumMinimum.Minimum
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Hall–Tenenbaum minimum: powers of the divisor function

`tauPow c` is `n ↦ τ(n) ^ c`. `tau_powers_theorem` is Theorem (3) of `PROOF.md` for the minimum
of `τ(n + h_i) ^ (c_i)` with `a_i = c_i log 2`, and `all_tau_theorem` is the case of equal
powers one, with `u = 2 ^ (1 / k) log 2`, `s = k` and `γ = k (2 ^ (1 / k) - 1)`.
-/

namespace HallTenenbaumMinimum

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- The arithmetic function `n ↦ τ(n) ^ c`. -/
noncomputable def tauPow (c : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else ((σ 0 n : ℕ) : ℝ) ^ c, by simp⟩

theorem tauPow_apply {c : ℝ} (hc : c ≠ 0) (n : ℕ) :
    tauPow c n = ((n.divisors.card : ℕ) : ℝ) ^ c := by
  show (if n = 0 then 0 else ((σ 0 n : ℕ) : ℝ) ^ c) = _
  split_ifs with hn
  · subst hn; simp [Real.zero_rpow hc]
  · rw [sigma_zero_apply]

theorem isMultiplicative_tauPow (c : ℝ) : (tauPow c).IsMultiplicative := by
  refine ⟨?_, fun {m n} hmn => ?_⟩
  · show (if (1 : ℕ) = 0 then 0 else ((σ 0 1 : ℕ) : ℝ) ^ c) = 1
    simp
  · show (if m * n = 0 then 0 else ((σ 0 (m * n) : ℕ) : ℝ) ^ c) =
      (if m = 0 then 0 else ((σ 0 m : ℕ) : ℝ) ^ c) * (if n = 0 then 0 else ((σ 0 n : ℕ) : ℝ) ^ c)
    by_cases hm : m = 0
    · simp [hm]
    by_cases hn : n = 0
    · simp [hn]
    simp only [mul_eq_zero, hm, hn, or_self, ite_false]
    rw [isMultiplicative_sigma.map_mul_of_coprime hmn]
    push_cast
    exact Real.mul_rpow (by positivity) (by positivity)

theorem tauPow_prime_pow {c : ℝ} {p : ℕ} (hp : p.Prime) (ν : ℕ) :
    tauPow c (p ^ ν) = ((ν : ℝ) + 1) ^ c := by
  show (if p ^ ν = 0 then 0 else ((σ 0 (p ^ ν) : ℕ) : ℝ) ^ c) = _
  rw [ite_eq_right (pow_ne_zero _ hp.ne_zero), sigma_zero_apply_prime_pow hp]
  push_cast; rfl

/-- `τ ^ c` with `c > 0` satisfies the hypotheses, with `b = 2 ^ c` and `B = 1 + ∑ c i`. -/
theorem multData_tauPow {ι : Type*} [Fintype ι] {c : ι → ℝ} (hc : ∀ i, 0 < c i) :
    MultData (fun i => tauPow (c i)) (fun i => (2 : ℝ) ^ c i) (1 + ∑ i, c i) := by
  have hB : ∀ i, c i ≤ 1 + ∑ i, c i := fun i => by
    have := single_le_sum (f := c) (fun j _ => (hc j).le) (mem_univ i)
    linarith
  have hB1 : 1 ≤ 1 + ∑ i, c i := by
    have := sum_nonneg (s := univ) (fun j _ => (hc j).le); linarith
  refine ⟨fun i => isMultiplicative_tauPow _, fun i => Real.one_lt_rpow (by norm_num) (hc i),
    fun i p hp => ?_, fun i p hp ν _ => ?_, fun i p hp ν _ => ?_⟩
  · have := tauPow_prime_pow (c := c i) hp 1
    rw [pow_one] at this
    rw [this]; norm_num
  · rw [tauPow_prime_pow hp]
    exact Real.one_le_rpow (by linarith [(Nat.cast_nonneg ν : (0 : ℝ) ≤ ν)]) (hc i).le
  · rw [tauPow_prime_pow hp]
    have h1 : (1 : ℝ) ≤ ν + 1 := by linarith [(Nat.cast_nonneg ν : (0 : ℝ) ≤ ν)]
    calc ((ν : ℝ) + 1) ^ c i ≤ ((ν : ℝ) + 1) ^ (1 + ∑ i, c i) :=
          Real.rpow_le_rpow_of_exponent_le h1 (hB i)
      _ ≤ _ := le_mul_of_one_le_left (by positivity) hB1

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- **Powers of the divisor function.** Theorem (3) of `PROOF.md` for `f_i = τ ^ (c_i)` with
`c_i > 0`, so that `a_i = c_i log 2`. -/
theorem tau_powers_theorem {c : ι → ℝ} (hc : ∀ i, 0 < c i) {h : ι → ℤ}
    (hh : Function.Injective h) {δ : ℝ} (hδ : 0 < δ) {u : ℝ} (hu : 0 < u)
    (htilt : tiltSum (fun i => c i * Real.log 2) u = 1) :
    ∃ c₀ C x₀ : ℝ, 0 < c₀ ∧ 0 < C ∧ ∀ x : ℝ, x₀ ≤ x → ∀ y : ℝ, x ^ δ ≤ y → y ≤ x →
      c₀ * y * (Real.log x ^ gammaExp (fun i => c i * Real.log 2) u *
        Real.log (Real.log x) ^
          (-(((active (fun i => c i * Real.log 2) u).card : ℝ) - 1) / 2)) ≤
        ∑ n ∈ Ioc ⌊x⌋₊ ⌊x + y⌋₊, univ.inf' univ_nonempty
          (fun i => ((((n : ℤ) + h i).toNat.divisors.card : ℕ) : ℝ) ^ c i) ∧
      ∑ n ∈ Ioc ⌊x⌋₊ ⌊x + y⌋₊, univ.inf' univ_nonempty
          (fun i => ((((n : ℤ) + h i).toNat.divisors.card : ℕ) : ℝ) ^ c i) ≤
        C * y * (Real.log x ^ gammaExp (fun i => c i * Real.log 2) u *
        Real.log (Real.log x) ^
          (-(((active (fun i => c i * Real.log 2) u).card : ℝ) - 1) / 2)) := by
  have e : (fun i => Real.log ((2 : ℝ) ^ c i)) = fun i => c i * Real.log 2 :=
    funext fun i => Real.log_rpow two_pos _
  have := minimum_theorem (multData_tauPow hc) hh hδ hu (by rw [e]; exact htilt)
  simp only [e, tauPow_apply (hc _).ne'] at this
  exact this

/-- The tilt for equal coefficients `log 2`. -/
theorem tilt_tau {k : ℕ} (hk : k = Fintype.card ι) :
    tiltSum (fun _ : ι => 1 * Real.log 2) ((2 : ℝ) ^ (1 / (k : ℝ)) * Real.log 2) = 1 ∧
    active (fun _ : ι => 1 * Real.log 2) ((2 : ℝ) ^ (1 / (k : ℝ)) * Real.log 2) = univ ∧
    gammaExp (fun _ : ι => 1 * Real.log 2) ((2 : ℝ) ^ (1 / (k : ℝ)) * Real.log 2) =
      k * ((2 : ℝ) ^ (1 / (k : ℝ)) - 1) := by
  have hk0 : (0 : ℝ) < k := by rw [hk]; exact_mod_cast Fintype.card_pos
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hdiv : (2 : ℝ) ^ (1 / (k : ℝ)) * Real.log 2 / (1 * Real.log 2) = 2 ^ (1 / (k : ℝ)) := by
    field_simp
  have h1 : 1 < (2 : ℝ) ^ (1 / (k : ℝ)) := Real.one_lt_rpow (by norm_num) (by positivity)
  have hact : active (fun _ : ι => 1 * Real.log 2) ((2 : ℝ) ^ (1 / (k : ℝ)) * Real.log 2) =
      univ := by
    unfold active
    rw [filter_eq_self]
    intro i _
    nlinarith
  refine ⟨?_, hact, ?_⟩
  · unfold tiltSum
    beta_reduce
    rw [hdiv, Real.log_rpow two_pos, max_eq_right (by positivity), sum_const, card_univ, ← hk,
      nsmul_eq_mul]
    field_simp
  · unfold gammaExp
    rw [hact]
    beta_reduce
    rw [hdiv, sum_const, card_univ, ← hk, nsmul_eq_mul]

/-- **All divisor functions.** For distinct shifts `h_1, …, h_k` and `x ^ δ ≤ y ≤ x`, the sum
of `min_i τ(n + h_i)` over `x < n ≤ x + y` has order
`y (log x) ^ (k (2 ^ (1 / k) - 1)) (log log x) ^ (-(k - 1) / 2)`. -/
theorem all_tau_theorem {h : ι → ℤ} (hh : Function.Injective h) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c C x₀ : ℝ, 0 < c ∧ 0 < C ∧ ∀ x : ℝ, x₀ ≤ x → ∀ y : ℝ, x ^ δ ≤ y → y ≤ x →
      c * y * (Real.log x ^ ((Fintype.card ι : ℝ) * ((2 : ℝ) ^ (1 / (Fintype.card ι : ℝ)) - 1)) *
        Real.log (Real.log x) ^ (-((Fintype.card ι : ℝ) - 1) / 2)) ≤
        ∑ n ∈ Ioc ⌊x⌋₊ ⌊x + y⌋₊, univ.inf' univ_nonempty
          (fun i => ((((n : ℤ) + h i).toNat.divisors.card : ℕ) : ℝ)) ∧
      ∑ n ∈ Ioc ⌊x⌋₊ ⌊x + y⌋₊, univ.inf' univ_nonempty
          (fun i => ((((n : ℤ) + h i).toNat.divisors.card : ℕ) : ℝ)) ≤
        C * y * (Real.log x ^ ((Fintype.card ι : ℝ) * ((2 : ℝ) ^ (1 / (Fintype.card ι : ℝ)) - 1)) *
        Real.log (Real.log x) ^ (-((Fintype.card ι : ℝ) - 1) / 2)) := by
  obtain ⟨h1, h2, h3⟩ := tilt_tau (ι := ι) rfl
  have := tau_powers_theorem (c := fun _ => 1) (fun _ => one_pos) hh hδ
    (by have : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
        positivity) h1
  rw [h2, h3, card_univ] at this
  simp only [Real.rpow_one] at this
  exact this

end HallTenenbaumMinimum
