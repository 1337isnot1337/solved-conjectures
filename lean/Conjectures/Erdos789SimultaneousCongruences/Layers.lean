import Conjectures.Erdos789SimultaneousCongruences.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Erdős 789: the layered construction of Section 4

`n = ⌊k²/16⌋`, `D = lcm(1, …, k)`, `U` the `k`-smooth integers in `[1, n]`,
`M_t = D^{4t} ∏_{k<p≤2kF} p^{⌊2kt/p⌋}`, `A_t = M_t U`, `A = ⋃_{t<F} A_t`.
-/

namespace Erdos789SimultaneousCongruences

open Finset

/-- `n = ⌊k²/16⌋`. -/
def nU (k : ℕ) : ℕ := k ^ 2 / 16

/-- The primes in `(k, 2kF]`. -/
def bigPrimes (k F : ℕ) : Finset ℕ := (Ioc k (2 * k * F)).filter Nat.Prime

/-- `∏_{k<p≤2kF} p^{⌊2kt/p⌋}`. -/
def bigPart (k F t : ℕ) : ℕ := ∏ p ∈ bigPrimes k F, p ^ (2 * k * t / p)

/-- The layer multiplier `M_t = D^{4t} ∏_{k<p≤2kF} p^{⌊2kt/p⌋}` with `D = lcm(1,…,k)`. -/
def mult (k F t : ℕ) : ℕ := Nat.lcmUpto k ^ (4 * t) * bigPart k F t

/-- The `k`-smooth integers in `[1, n]`. -/
def units (k : ℕ) : Finset ℕ :=
  (Icc 1 (nU k)).filter (fun u => ∀ p ∈ u.primeFactors, p ≤ k)

/-- The layer `A_t = M_t U`. -/
def layer (k F t : ℕ) : Finset ℕ := (units k).image (fun u => mult k F t * u)

/-- The layered set `A = ⋃_{t < F} A_t`. -/
def layered (k F : ℕ) : Finset ℕ := (range F).biUnion (layer k F)

theorem bigPart_ne_zero (k F t : ℕ) : bigPart k F t ≠ 0 := by
  unfold bigPart
  rw [Finset.prod_ne_zero_iff]
  intro p hp
  exact pow_ne_zero _ (Finset.mem_filter.1 hp).2.ne_zero

theorem mult_ne_zero (k F t : ℕ) : mult k F t ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (Nat.lcmUpto_ne_zero k)) (bigPart_ne_zero k F t)

theorem mult_pos (k F t : ℕ) : 0 < mult k F t := Nat.pos_of_ne_zero (mult_ne_zero k F t)

theorem mem_units {k u : ℕ} : u ∈ units k ↔ 1 ≤ u ∧ u ≤ nU k ∧ ∀ p, p.Prime → p ∣ u → p ≤ k := by
  simp only [units, Finset.mem_filter, Finset.mem_Icc, Nat.mem_primeFactors]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩; exact ⟨h1, h2, fun p hp hd => h3 p ⟨hp, hd, by omega⟩⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2⟩, fun p ⟨hp, hd, _⟩ => h3 p hp hd⟩

theorem units_ne_zero {k u : ℕ} (hu : u ∈ units k) : u ≠ 0 := by
  have := (mem_units.1 hu).1; omega

/-- `p`-adic valuation of the big part. -/
theorem factorization_bigPart (k F t p : ℕ) :
    (bigPart k F t).factorization p = if p ∈ bigPrimes k F then 2 * k * t / p else 0 := by
  unfold bigPart
  rw [Nat.factorization_prod (fun q hq => pow_ne_zero _ (Finset.mem_filter.1 hq).2.ne_zero)]
  rw [Finset.sum_apply']
  have : ∀ q ∈ bigPrimes k F, ((q ^ (2 * k * t / q)).factorization p) =
      if q = p then 2 * k * t / q else 0 := by
    intro q hq
    rw [(Finset.mem_filter.1 hq).2.factorization_pow, Finsupp.single_apply]
  rw [Finset.sum_congr rfl this, Finset.sum_ite_eq']

/-- `p`-adic valuation of `M_t u`. -/
theorem factorization_mult_mul (k F t u p : ℕ) (hu : u ≠ 0) (hp : p.Prime) :
    (mult k F t * u).factorization p =
      4 * t * Nat.log p k + (if p ∈ bigPrimes k F then 2 * k * t / p else 0) +
        u.factorization p := by
  rw [Nat.factorization_mul (mult_ne_zero k F t) hu, Finsupp.add_apply]
  unfold mult
  rw [Nat.factorization_mul (pow_ne_zero _ (Nat.lcmUpto_ne_zero k)) (bigPart_ne_zero k F t),
    Finsupp.add_apply, Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul,
    Nat.factorization_lcmUpto k hp, factorization_bigPart]

theorem units_factorization_big {k u p : ℕ} (hu : u ∈ units k) (hp : p.Prime) (hkp : k < p) :
    u.factorization p = 0 := by
  apply Nat.factorization_eq_zero_of_not_dvd
  intro h
  have := (mem_units.1 hu).2.2 p hp h
  omega

theorem units_factorization_small {k u p : ℕ} (hu : u ∈ units k) (hp : p.Prime) (hpk : p ≤ k) :
    u.factorization p < 4 * Nat.log p k := by
  have hL : 0 < Nat.log p k := Nat.log_pos hp.one_lt hpk
  have h1 : k < p ^ (Nat.log p k + 1) := Nat.lt_pow_succ_log_self hp.one_lt k
  have hun := (mem_units.1 hu).2.1
  have hn : nU k < k ^ 2 := by
    unfold nU
    have : 0 < k := by have := hp.two_le; omega
    have : 0 < k ^ 2 := by positivity
    omega
  have h2 : p ^ u.factorization p ≤ u := Nat.ordProj_le p (units_ne_zero hu)
  have h3 : k ^ 2 < (p ^ (Nat.log p k + 1)) ^ 2 := by
    exact Nat.pow_lt_pow_left h1 (by norm_num)
  rw [← pow_mul] at h3
  have h4 : p ^ u.factorization p < p ^ ((Nat.log p k + 1) * 2) := by omega
  have h5 := (Nat.pow_lt_pow_iff_right hp.one_lt).1 h4
  omega

/-- For `p ≤ k`: `4tL ≤ v_p(M_t u) < 4(t+1)L` where `L = ⌊log_p k⌋ ≥ 1`. -/
theorem val_small_bounds {k F t u p : ℕ} (hu : u ∈ units k) (hp : p.Prime) (hpk : p ≤ k) :
    4 * t * Nat.log p k ≤ (mult k F t * u).factorization p ∧
      (mult k F t * u).factorization p < 4 * (t + 1) * Nat.log p k := by
  rw [factorization_mult_mul k F t u p (units_ne_zero hu) hp]
  have hnot : p ∉ bigPrimes k F := by
    intro h; have := (Finset.mem_Ioc.1 (Finset.mem_filter.1 h).1).1; omega
  simp only [hnot, ↓reduceIte]
  have := units_factorization_small hu hp hpk
  constructor
  · omega
  · nlinarith

/-- For `p > k`: `v_p(M_t u) = ⌊2kt/p⌋` if `p ≤ 2kF`, else `0`. -/
theorem val_big {k F t u p : ℕ} (hu : u ∈ units k) (hp : p.Prime) (hkp : k < p) :
    (mult k F t * u).factorization p = if p ∈ bigPrimes k F then 2 * k * t / p else 0 := by
  rw [factorization_mult_mul k F t u p (units_ne_zero hu) hp, units_factorization_big hu hp hkp,
    Nat.log_of_lt hkp]
  simp

/-- Every earlier label divides every later label. -/
theorem mult_dvd_of_lt {k F t₁ t₂ u₁ u₂ : ℕ} (hu₁ : u₁ ∈ units k) (hu₂ : u₂ ∈ units k)
    (ht : t₁ < t₂) : mult k F t₁ * u₁ ∣ mult k F t₂ * u₂ := by
  rw [← Nat.factorization_le_iff_dvd (mul_ne_zero (mult_ne_zero _ _ _) (units_ne_zero hu₁))
    (mul_ne_zero (mult_ne_zero _ _ _) (units_ne_zero hu₂))]
  intro p
  by_cases hp : p.Prime
  · by_cases hpk : p ≤ k
    · have h1 := (val_small_bounds (F := F) (t := t₁) hu₁ hp hpk).2
      have h2 := (val_small_bounds (F := F) (t := t₂) hu₂ hp hpk).1
      have : 4 * (t₁ + 1) * Nat.log p k ≤ 4 * t₂ * Nat.log p k :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · push Not at hpk
      rw [val_big hu₁ hp hpk, val_big hu₂ hp hpk]
      split_ifs
      · exact Nat.div_le_div_right (Nat.mul_le_mul_left _ ht.le)
      · exact le_rfl
  · simp [Nat.factorization_eq_zero_of_not_prime _ hp]

/-- Layers are determined by the label (needs `2 ≤ k`). -/
theorem layer_eq_of_eq {k F t₁ t₂ u₁ u₂ : ℕ} (hk : 2 ≤ k) (hu₁ : u₁ ∈ units k)
    (hu₂ : u₂ ∈ units k) (h : mult k F t₁ * u₁ = mult k F t₂ * u₂) : t₁ = t₂ ∧ u₁ = u₂ := by
  have h1 := val_small_bounds (F := F) (t := t₁) hu₁ Nat.prime_two hk
  have h2 := val_small_bounds (F := F) (t := t₂) hu₂ Nat.prime_two hk
  rw [h] at h1
  have hL : 0 < Nat.log 2 k := Nat.log_pos (by norm_num) hk
  have ht : t₁ = t₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have : 4 * (t₁ + 1) * Nat.log 2 k ≤ 4 * t₂ * Nat.log 2 k :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · have : 4 * (t₂ + 1) * Nat.log 2 k ≤ 4 * t₁ * Nat.log 2 k :=
        Nat.mul_le_mul_right _ (by omega)
      omega
  subst ht
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (mult_pos k F t₁) h⟩

end Erdos789SimultaneousCongruences
