import Conjectures.HallTenenbaumMinimum.Poisson
import Conjectures.HallTenenbaumMinimum.Primes
import Conjectures.ErdosHananiSignedCesaro.Cells
import Mathlib.NumberTheory.ArithmeticFunction.Defs

/-!
# Hall–Tenenbaum minimum: the multiplicative functions and the test function

`MultData f b B` collects the hypotheses on the multiplicative functions `f i`, and
`TestFunction F D` those on the monotone function `F` with `F (2 v) ≤ D F v`. The file proves the
growth bounds of Section 1 of `SIEVE.md` and the pointwise comparisons of `F (f (N))` with
`F (b ^ m)`, where `m i` counts primes dividing `N i` exactly once.
-/

namespace HallTenenbaumMinimum

open Finset

variable {ι : Type*}

/-- The hypotheses on the multiplicative functions: `f i p = b i > 1` for every prime `p`, and
`1 ≤ f i (p ^ ν) ≤ B (ν + 1) ^ B` for every prime `p` and `ν ≥ 1`. -/
structure MultData (f : ι → ArithmeticFunction ℝ) (b : ι → ℝ) (B : ℝ) : Prop where
  mult : ∀ i, (f i).IsMultiplicative
  one_lt : ∀ i, 1 < b i
  prime : ∀ i, ∀ p : ℕ, p.Prime → f i p = b i
  ge_one : ∀ i, ∀ p : ℕ, p.Prime → ∀ ν : ℕ, 1 ≤ ν → 1 ≤ f i (p ^ ν)
  le : ∀ i, ∀ p : ℕ, p.Prime → ∀ ν : ℕ, 1 ≤ ν → f i (p ^ ν) ≤ B * ((ν : ℝ) + 1) ^ B

/-- The hypotheses on `F`, a function of vectors with all coordinates at least one: it is
nonnegative and nondecreasing in each argument, and `F (2 v) ≤ D F v`. -/
structure TestFunction (F : (ι → ℝ) → ℝ) (D : ℝ) : Prop where
  nonneg : ∀ v : ι → ℝ, (∀ i, 1 ≤ v i) → 0 ≤ F v
  mono : ∀ v w : ι → ℝ, (∀ i, 1 ≤ v i) → (∀ i, v i ≤ w i) → F v ≤ F w
  double : ∀ v : ι → ℝ, (∀ i, 1 ≤ v i) → F (fun i => 2 * v i) ≤ D * F v

/-- Equation (2) of `SIEVE.md`, with a natural exponent. -/
theorem TestFunction.scale {F : (ι → ℝ) → ℝ} {D : ℝ} (hF : TestFunction F D) {ℓ : ℕ}
    (hℓ : D ≤ 2 ^ ℓ) {t : ℝ} (ht : 1 ≤ t) {v : ι → ℝ} (hv : ∀ i, 1 ≤ v i) :
    F (fun i => t * v i) ≤ (2 * t) ^ ℓ * F v := by
  obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near ht (by norm_num : (1 : ℝ) < 2)
  have hit : ∀ m : ℕ, F (fun i => 2 ^ m * v i) ≤ (2 ^ ℓ) ^ m * F v := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      have hv' : ∀ i, 1 ≤ 2 ^ m * v i := fun i =>
        one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (hv i)
      have h1 := hF.double _ hv'
      have h2 := hF.nonneg _ hv'
      calc F (fun i => 2 ^ (m + 1) * v i) = F (fun i => 2 * (2 ^ m * v i)) := by
            congr 1; funext i; ring
        _ ≤ D * F (fun i => 2 ^ m * v i) := h1
        _ ≤ 2 ^ ℓ * F (fun i => 2 ^ m * v i) := by gcongr
        _ ≤ 2 ^ ℓ * ((2 ^ ℓ) ^ m * F v) := by gcongr
        _ = _ := by ring
  have h0 := hF.nonneg v hv
  calc F (fun i => t * v i) ≤ F (fun i => 2 ^ (n + 1) * v i) := by
        apply hF.mono
        · exact fun i => one_le_mul_of_one_le_of_one_le ht (hv i)
        · intro i; have := hv i; gcongr
    _ ≤ (2 ^ ℓ) ^ (n + 1) * F v := hit _
    _ = (2 ^ (n + 1)) ^ ℓ * F v := by rw [← pow_mul, ← pow_mul, mul_comm ℓ]
    _ ≤ _ := by
        gcongr
        rw [pow_succ]; linarith

/-- The function `m ↦ F (b ^ m)`. -/
def powFn (F : (ι → ℝ) → ℝ) (b : ι → ℝ) (m : ι → ℕ) : ℝ := F (fun i => b i ^ m i)

variable [Fintype ι]

/-- `F (b ^ m)` grows at most exponentially in `∑ m i`. -/
theorem growth_powFn {b : ι → ℝ} (hb : ∀ i, 1 < b i) (ℓ : ℕ) : ∃ C : ℝ,
    ∀ (F : (ι → ℝ) → ℝ) (D : ℝ), TestFunction F D → D ≤ 2 ^ ℓ →
      Growth (powFn F b) (2 ^ ℓ) C := by
  set β := ∑ i, Real.log (b i)
  have hlog : ∀ i, 0 ≤ Real.log (b i) := fun i => Real.log_nonneg (hb i).le
  have hb1 : ∀ (m : ι → ℕ) i, 1 ≤ b i ^ m i := fun m i => one_le_pow₀ (hb i).le
  refine ⟨ℓ * β, fun F D hF hD => ?_⟩
  have h0 : powFn F b 0 = F (fun _ => 1) := by simp [powFn]
  refine ⟨?_, fun m => ?_, fun m => ?_⟩
  · rw [h0]; exact hF.nonneg _ (fun _ => le_rfl)
  · rw [h0]; exact hF.mono _ _ (fun _ => le_rfl) (hb1 m)
  · set t := Real.exp (β * ∑ i, (m i : ℝ))
    have ht : 1 ≤ t := Real.one_le_exp (mul_nonneg (sum_nonneg fun i _ => hlog i) (by positivity))
    have h1 : ∀ i, b i ^ m i ≤ t * 1 := by
      intro i
      rw [mul_one]
      calc b i ^ m i = Real.exp (m i * Real.log (b i)) := by
            rw [Real.exp_nat_mul, Real.exp_log (by linarith [hb i])]
        _ ≤ t := by
            apply Real.exp_le_exp.2
            have h2 : Real.log (b i) ≤ β :=
              single_le_sum (f := fun i => Real.log (b i)) (fun j _ => hlog j) (mem_univ i)
            have h3 : (m i : ℝ) ≤ ∑ i, (m i : ℝ) :=
              single_le_sum (f := fun i => (m i : ℝ)) (fun j _ => by positivity) (mem_univ i)
            have h4 := hlog i
            rw [mul_comm]
            exact mul_le_mul h2 h3 (by positivity) (h4.trans h2)
    calc powFn F b m ≤ F (fun _ => t * 1) := hF.mono _ _ (hb1 m) h1
      _ ≤ (2 * t) ^ ℓ * F (fun _ => 1) := hF.scale hD ht (fun _ => le_rfl)
      _ = _ := by
          rw [h0, mul_pow, ← Real.exp_nat_mul]
          have : (ℓ : ℝ) * (β * ∑ i, (m i : ℝ)) = ℓ * β * ∑ i, (m i : ℝ) := by ring
          rw [this]; ring

omit [Fintype ι] in
/-- A natural exponent for the bound on prime powers. -/
theorem MultData.exists_pow {f : ι → ArithmeticFunction ℝ} {b : ι → ℝ} {B : ℝ}
    (h : MultData f b B) : ∃ K : ℕ, ∀ i, ∀ p : ℕ, p.Prime → ∀ ν : ℕ,
      1 ≤ f i (p ^ ν) ∧ f i (p ^ ν) ≤ ((ν : ℝ) + 1) ^ K := by
  obtain ⟨K₁, hK₁⟩ := pow_unbounded_of_one_lt B (by norm_num : (1 : ℝ) < 2)
  refine ⟨K₁ + ⌈B⌉₊, fun i p hp ν => ?_⟩
  rcases Nat.eq_zero_or_pos ν with rfl | hν
  · rw [pow_zero, (h.mult i).map_one]; norm_num
  refine ⟨h.ge_one i p hp ν hν, (h.le i p hp ν hν).trans ?_⟩
  have h2 : (2 : ℝ) ≤ (ν : ℝ) + 1 := by
    have : (1 : ℝ) ≤ ν := by exact_mod_cast hν
    linarith
  rw [pow_add]
  have h3 : ((ν : ℝ) + 1) ^ B ≤ ((ν : ℝ) + 1) ^ ⌈B⌉₊ := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil B)
  have h4 : B ≤ ((ν : ℝ) + 1) ^ K₁ := hK₁.le.trans (by gcongr)
  exact mul_le_mul h4 h3 (by positivity) (by positivity)

omit [Fintype ι] in
theorem MultData.eq_prod {f : ι → ArithmeticFunction ℝ} {b : ι → ℝ} {B : ℝ}
    (h : MultData f b B) (i : ι) {N : ℕ} (hN : N ≠ 0) :
    f i N = ∏ p ∈ N.primeFactors, f i (p ^ N.factorization p) :=
  ArithmeticFunction.IsMultiplicative.multiplicative_factorization (f i) (h.mult i) hN

omit [Fintype ι] in
/-- Primes dividing `N` exactly once give a lower bound for `f i N`. -/
theorem MultData.pow_card_le {f : ι → ArithmeticFunction ℝ} {b : ι → ℝ} {B : ℝ}
    (h : MultData f b B) (i : ι) {N : ℕ} (hN : N ≠ 0) (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ N.factorization p = 1) : b i ^ S.card ≤ f i N := by
  obtain ⟨K, hK⟩ := h.exists_pow
  rw [h.eq_prod i hN]
  have hsub : S ⊆ N.primeFactors := by
    intro p hp
    obtain ⟨h1, h2⟩ := hS p hp
    rw [Nat.mem_primeFactors]
    exact ⟨h1, Nat.dvd_of_factorization_pos (by omega), hN⟩
  calc b i ^ S.card = ∏ p ∈ S, f i (p ^ N.factorization p) := by
        rw [← prod_const]
        apply prod_congr rfl
        intro p hp
        obtain ⟨h1, h2⟩ := hS p hp
        rw [h2, pow_one, h.prime i p h1]
    _ ≤ _ := by
        apply prod_le_prod_of_subset_of_one_le₀ hsub
        · intro p hp; linarith [(hK i p (hS p hp).1 (N.factorization p)).1]
        · intro p hp _; exact (hK i p (Nat.prime_of_mem_primeFactors hp) _).1

omit [Fintype ι] in
theorem MultData.one_le {f : ι → ArithmeticFunction ℝ} {b : ι → ℝ} {B : ℝ}
    (h : MultData f b B) (i : ι) {N : ℕ} (hN : N ≠ 0) : 1 ≤ f i N := by
  simpa using h.pow_card_le i hN ∅ (by simp)

/-- The number of prime factors above `Y`, with multiplicity. -/
theorem sum_factorization_large {N : ℕ} (hN : N ≠ 0) {Y V : ℝ} (hY : 1 < Y)
    (hNV : Real.log N ≤ V * Real.log Y) :
    ∑ p ∈ N.primeFactors.filter (fun p : ℕ => Y < p), (N.factorization p : ℝ) ≤ V := by
  have hlY : 0 < Real.log Y := Real.log_pos hY
  have h1 : (∑ p ∈ N.primeFactors.filter (fun p : ℕ => Y < p), (N.factorization p : ℝ)) *
      Real.log Y ≤ Real.log N := by
    have h2 : Real.log N = ∑ p ∈ N.primeFactors, (N.factorization p : ℝ) * Real.log p := by
      conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hN]
      push_cast
      rw [Real.log_prod]
      · exact sum_congr rfl fun p _ => Real.log_pow _ _
      · intro p hp
        have := (Nat.prime_of_mem_primeFactors hp).pos
        positivity
    rw [h2, sum_mul]
    calc _ ≤ ∑ p ∈ N.primeFactors.filter (fun p : ℕ => Y < p),
          (N.factorization p : ℝ) * Real.log p := by
          apply sum_le_sum
          intro p hp
          have := Real.log_le_log (by linarith) (mem_filter.1 hp).2.le
          gcongr
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun p _ _ => mul_nonneg (by positivity) (Real.log_natCast_nonneg p))
  exact le_of_mul_le_mul_right (h1.trans hNV) hlY

omit [Fintype ι] in
/-- Upper bound for one multiplicative function, with the exact exponents one between `P` and `Y`
separated and a cost `ω p ^ K` for the other primes up to `Y`. -/
theorem MultData.upper {f : ι → ArithmeticFunction ℝ} {b : ι → ℝ} {B : ℝ}
    (h : MultData f b B) {K : ℕ} (hK : ∀ i, ∀ p : ℕ, p.Prime → ∀ ν : ℕ,
      1 ≤ f i (p ^ ν) ∧ f i (p ^ ν) ≤ ((ν : ℝ) + 1) ^ K) (i : ι) {N P : ℕ} (hN : N ≠ 0)
    {Y V : ℝ} (hY : 1 < Y) (hNV : Real.log N ≤ V * Real.log Y) (ω : ℕ → ℝ) (hω1 : ∀ p, 1 ≤ ω p)
    (hω : ∀ p, p.Prime → (p ≤ P ∨ 2 ≤ N.factorization p) → (N.factorization p : ℝ) + 1 ≤ ω p) :
    f i N ≤ (Real.exp (K * V) * ∏ p ∈ Nat.primesLE ⌊Y⌋₊, ω p ^ K) *
      b i ^ ((pool P Y).filter (fun p => N.factorization p = 1)).card := by
  have hY0 : 0 ≤ Y := by linarith
  have hbi := h.one_lt i
  rw [h.eq_prod i hN, ← prod_filter_mul_prod_filter_not N.primeFactors (fun p : ℕ => Y < p)]
  have h1 : ∏ p ∈ N.primeFactors.filter (fun p : ℕ => Y < p), f i (p ^ N.factorization p) ≤
      Real.exp (K * V) := by
    calc _ ≤ ∏ p ∈ N.primeFactors.filter (fun p : ℕ => Y < p),
          Real.exp (K * (N.factorization p : ℝ)) := by
          apply prod_le_prod₀
          · intro p hp
            have := (hK i p (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1)
              (N.factorization p)).1
            linarith
          · intro p hp
            refine (hK i p (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1) _).2.trans ?_
            rw [Real.exp_nat_mul]
            gcongr
            exact Real.add_one_le_exp _
      _ = Real.exp (K * ∑ p ∈ N.primeFactors.filter (fun p : ℕ => Y < p),
          (N.factorization p : ℝ)) := by rw [mul_sum, Real.exp_sum]
      _ ≤ _ := by
          apply Real.exp_le_exp.2
          have := sum_factorization_large hN hY hNV
          gcongr
  have h2 : ∏ p ∈ N.primeFactors.filter (fun p : ℕ => ¬ Y < p), f i (p ^ N.factorization p) ≤
      (∏ p ∈ Nat.primesLE ⌊Y⌋₊, ω p ^ K) *
      b i ^ ((pool P Y).filter (fun p => N.factorization p = 1)).card := by
    have e : b i ^ ((pool P Y).filter (fun p => N.factorization p = 1)).card =
        ∏ p ∈ Nat.primesLE ⌊Y⌋₊, if (P < p ∧ N.factorization p = 1) then b i else 1 := by
      rw [pool, filter_filter, ← prod_const, prod_filter]
    rw [e, ← prod_mul_distrib]
    calc _ ≤ ∏ p ∈ Nat.primesLE ⌊Y⌋₊, f i (p ^ N.factorization p) := by
          apply prod_le_prod_of_subset_of_one_le₀
          · intro p hp
            rw [mem_filter] at hp
            rw [Nat.mem_primesLE, Nat.le_floor_iff hY0]
            exact ⟨not_lt.1 hp.2, Nat.prime_of_mem_primeFactors hp.1⟩
          · intro p hp
            linarith [(hK i p (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1)
              (N.factorization p)).1]
          · intro p hp _; exact (hK i p (Nat.prime_of_mem_primesLE hp) _).1
      _ ≤ _ := by
          apply prod_le_prod₀
          · intro p hp
            linarith [(hK i p (Nat.prime_of_mem_primesLE hp) (N.factorization p)).1]
          · intro p hp
            have hpp := Nat.prime_of_mem_primesLE hp
            have hωK : 1 ≤ ω p ^ K := one_le_pow₀ (hω1 p)
            by_cases hc : P < p ∧ N.factorization p = 1
            · rw [ite_eq_left hc, hc.2, pow_one, h.prime i p hpp]
              exact le_mul_of_one_le_left (by linarith) hωK
            · rw [ite_eq_right hc, mul_one]
              by_cases h0 : N.factorization p = 0
              · rw [h0, pow_zero, (h.mult i).map_one]; exact hωK
              · refine (hK i p hpp _).2.trans ?_
                have := hω p hpp (by omega)
                gcongr
  have h3 : 0 ≤ ∏ p ∈ N.primeFactors.filter (fun p : ℕ => ¬ Y < p),
      f i (p ^ N.factorization p) := by
    apply prod_nonneg
    intro p hp
    linarith [(hK i p (Nat.prime_of_mem_primeFactors (mem_filter.1 hp).1) (N.factorization p)).1]
  calc _ ≤ Real.exp (K * V) * _ := mul_le_mul h1 h2 h3 (Real.exp_pos _).le
    _ = _ := by ring

theorem root_bound {a A x ε : ℝ} (ha : 0 ≤ a) (hA : 0 ≤ A) (hx : 1 ≤ x) {m J : ℕ}
    (hJ : (0 : ℝ) < J) (h : a ^ J ≤ A * x ^ m) (hε : (m : ℝ) ≤ J * ε) :
    a ≤ A ^ (1 / (J : ℝ)) * x ^ ε := by
  have hx0 : 0 < x := by linarith
  have h1 : a = (a ^ J) ^ (1 / (J : ℝ)) := by
    rw [← Real.rpow_natCast a J, ← Real.rpow_mul ha, mul_one_div_cancel hJ.ne', Real.rpow_one]
  rw [h1]
  calc _ ≤ (A * x ^ m) ^ (1 / (J : ℝ)) := Real.rpow_le_rpow (by positivity) h (by positivity)
    _ = A ^ (1 / (J : ℝ)) * (x ^ m) ^ (1 / (J : ℝ)) := Real.mul_rpow hA (by positivity)
    _ ≤ _ := by
        have h2 : (x ^ m) ^ (1 / (J : ℝ)) ≤ x ^ ε := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hx0.le]
          apply Real.rpow_le_rpow_of_exponent_le hx
          rw [mul_one_div, div_le_iff₀ hJ]
          linarith
        have h3 : 0 ≤ A ^ (1 / (J : ℝ)) := Real.rpow_nonneg hA _
        exact mul_le_mul_of_nonneg_left h2 h3

/-- Products of a fixed power of divisor numbers are `O_ε(x ^ ε)`. -/
theorem prod_divisors_bound (ι : Type*) [Fintype ι] (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → ∀ N : ι → ℕ, (∀ i, N i ≠ 0) → (∀ i, (N i : ℝ) ≤ x ^ 2) →
      ∏ i, ((N i).divisors.card : ℝ) ^ K ≤ C * x ^ ε := by
  obtain ⟨J, hJ⟩ := exists_nat_gt (((2 * Fintype.card ι : ℕ) : ℝ) / ε)
  have hJ0 : (0 : ℝ) < J := lt_of_le_of_lt (by positivity) hJ
  obtain ⟨P, hP, hdiv⟩ := ErdosHananiSignedCesaro.card_divisors_pow_le (K * J)
  have hP0 : (0 : ℝ) < (P : ℝ) ^ Fintype.card ι := by
    have : (0 : ℝ) < P := by exact_mod_cast hP
    positivity
  refine ⟨((P : ℝ) ^ Fintype.card ι) ^ (1 / (J : ℝ)), Real.rpow_pos_of_pos hP0 _,
    fun x hx N hN hNx => ?_⟩
  refine root_bound (m := 2 * Fintype.card ι) (prod_nonneg fun i _ => by positivity) hP0.le hx hJ0
    ?_ ((div_lt_iff₀ hε).1 hJ).le
  calc _ = ∏ i, ((N i).divisors.card : ℝ) ^ (K * J) := by
        rw [← prod_pow]; exact prod_congr rfl fun i _ => by rw [← pow_mul]
    _ ≤ ∏ _i : ι, (P : ℝ) * x ^ 2 := by
        apply prod_le_prod₀ (fun i _ => by positivity)
        intro i _
        have h1 : ((N i).divisors.card : ℝ) ^ (K * J) ≤ (P : ℝ) * N i := by
          exact_mod_cast hdiv (N i) (hN i)
        exact h1.trans (mul_le_mul_of_nonneg_left (hNx i) (by positivity))
    _ = _ := by rw [prod_const, card_univ, mul_pow, ← pow_mul]

/-- The summand is `O_ε(x ^ ε) F(1, …, 1)`. -/
theorem crude_bound {f : ι → ArithmeticFunction ℝ} {b : ι → ℝ} {B : ℝ} (h : MultData f b B)
    (ℓ : ℕ) {ε : ℝ} (hε : 0 < ε) : ∃ C : ℝ, 0 < C ∧
    ∀ (F : (ι → ℝ) → ℝ) (D : ℝ), TestFunction F D → D ≤ 2 ^ ℓ → ∀ x : ℝ, 1 ≤ x →
    ∀ N : ι → ℕ, (∀ i, N i ≠ 0) → (∀ i, (N i : ℝ) ≤ x ^ 2) →
      F (fun i => f i (N i)) ≤ C * x ^ ε * F (fun _ => 1) := by
  obtain ⟨K, hK⟩ := h.exists_pow
  obtain ⟨C, hC, hbd⟩ := prod_divisors_bound ι (K * ℓ) hε
  refine ⟨2 ^ ℓ * C, by positivity, fun F D hF hD x hx N hN hNx => ?_⟩
  have hd1 : ∀ i, (1 : ℝ) ≤ ((N i).divisors.card : ℝ) := by
    intro i
    exact_mod_cast card_pos.2 ⟨1, Nat.one_mem_divisors.2 (hN i)⟩
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ∏ i, ((N i).divisors.card : ℝ) ^ K := ⟨_, rfl⟩
  have hfd : ∀ i, f i (N i) ≤ ((N i).divisors.card : ℝ) ^ K := by
    intro i
    rw [h.eq_prod i (hN i), Nat.card_divisors (hN i)]
    push_cast
    rw [← prod_pow]
    apply prod_le_prod₀
    · intro p hp; linarith [(hK i p (Nat.prime_of_mem_primeFactors hp) ((N i).factorization p)).1]
    · intro p hp; exact (hK i p (Nat.prime_of_mem_primeFactors hp) _).2
  have hT1 : 1 ≤ T := hT ▸ one_le_prod₀ (fun i _ => one_le_pow₀ (hd1 i))
  have hle : ∀ i, f i (N i) ≤ T * 1 := by
    intro i
    rw [mul_one, hT]
    refine (hfd i).trans ?_
    have h1 := prod_le_prod_of_subset_of_one_le₀ (f := fun i => ((N i).divisors.card : ℝ) ^ K)
      (subset_univ {i}) (fun j _ => by positivity) (fun j _ _ => one_le_pow₀ (hd1 j))
    rwa [prod_singleton] at h1
  have hTl : T ^ ℓ ≤ C * x ^ ε := by
    have := hbd x hx N hN hNx
    simp_rw [pow_mul] at this
    rwa [prod_pow, ← hT] at this
  have hF1 := hF.nonneg (fun _ => 1) (fun _ => le_rfl)
  calc _ ≤ F (fun _ => T * 1) := hF.mono _ _ (fun i => h.one_le i (hN i)) hle
    _ ≤ (2 * T) ^ ℓ * F (fun _ => 1) := hF.scale hD hT1 (fun _ => le_rfl)
    _ = 2 ^ ℓ * T ^ ℓ * F (fun _ => 1) := by rw [mul_pow]
    _ ≤ 2 ^ ℓ * (C * x ^ ε) * F (fun _ => 1) := by gcongr
    _ = _ := by ring

end HallTenenbaumMinimum
