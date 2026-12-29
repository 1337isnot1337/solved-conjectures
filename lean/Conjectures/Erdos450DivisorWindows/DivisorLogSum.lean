import Conjectures.Erdos450DivisorWindows.SmoothPart
import Conjectures.Erdos450DivisorWindows.LogMeasure
import Conjectures.ErdosReciprocalGrowthDivisorBound
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

/-!
# The divisor-log sum over all smooth integers

* `smooth_sum_le_sf`: the extension of (3) from squarefree to all integers.  Writing
  `a = q² c` with `c` squarefree, inequality (4) gives `L(a)/a ≤ (τ(q²)/q²) L(c)/c`, and
  `∑ τ(q²)/q² ≤ e⁵` over `z`-smooth `q` by an Euler product (`sum_tau_sq_le`).
* `smooth_sum_le`: with Ford's estimate (`FordDivisorLogSum`), every finite sum of `L(a)/a`
  over `z`-smooth `a` is `≤ K₁ (log z)^{2-δ} (log log z)^{-3/2}` for `z ≥ z₀`.
* `sum_mul_log_le`: inequality (5), `∑ L(b) log b / b ≤ 12 (log z) S` whenever `S` bounds every
  finite sum of `L(t)/t` over `z`-smooth `t`.
-/

namespace Erdos450DivisorWindows

open Finset ArithmeticFunction

/-! ## Ford's set `P(x)` -/

theorem dvd_primorial_of {c N : ℕ} (hc : Squarefree c) (hp : ∀ p ∈ c.primeFactors, p ≤ N) :
    c ∣ primorial N := by
  rw [← Nat.prod_primeFactors_of_squarefree hc]
  unfold primorial
  apply Finset.prod_dvd_prod_of_subset
  intro p hpc
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨by have := hp p hpc; omega, Nat.prime_of_mem_primeFactors hpc⟩

theorem primorial_pos' (N : ℕ) : 0 < primorial N :=
  Finset.prod_pos (fun _ hp => (Finset.mem_filter.1 hp).2.pos)

/-- `fordP x` is exactly Ford's `P(x)`. -/
theorem mem_fordP {x : ℝ} {a : ℕ} : a ∈ fordP x ↔
    0 < a ∧ Squarefree a ∧ ∀ p ∈ a.primeFactors, (p : ℝ) ≤ x := by
  classical
  unfold fordP
  rw [Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨⟨h1, _⟩, h2, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩
    refine ⟨⟨h1, Nat.le_of_dvd (primorial_pos' _) (dvd_primorial_of h2 (fun p hp => ?_))⟩, h2, h3⟩
    exact Nat.le_floor (h3 p hp)

theorem fordP_mono {x x' : ℝ} (h : x ≤ x') : fordP x ⊆ fordP x' := by
  intro a ha
  rw [mem_fordP] at ha ⊢
  exact ⟨ha.1, ha.2.1, fun p hp => (ha.2.2 p hp).trans h⟩

/-! ## The Euler product for `τ(q²)/q²` -/

/-- `f(q) = τ(q²)/q²`. -/
noncomputable def tauSq (q : ℕ) : ℝ := ((q ^ 2).divisors.card : ℝ) / (q : ℝ) ^ 2

theorem tauSq_nonneg (q : ℕ) : 0 ≤ tauSq q := by unfold tauSq; positivity

theorem tauSq_prime_pow {p : ℕ} (hp : p.Prime) (n : ℕ) :
    tauSq (p ^ n) = (2 * n + 1) * ((1 : ℝ) / p ^ 2) ^ n := by
  unfold tauSq
  rw [← pow_mul, Nat.divisors_prime_pow hp, Finset.card_map, Finset.card_range]
  push_cast
  rw [div_pow, one_pow, ← pow_mul, ← pow_mul, mul_comm n 2]
  ring

theorem tsum_tauSq_prime_le {p : ℕ} (hp : p.Prime) :
    Summable (fun n : ℕ => ‖tauSq (p ^ n)‖) ∧
      ∑' n : ℕ, tauSq (p ^ n) ≤ 1 + 5 * ((1 : ℝ) / p ^ 2) := by
  set r : ℝ := (1 : ℝ) / p ^ 2 with hr
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hr0 : 0 ≤ r := by positivity
  have hr4 : r ≤ 1 / 4 := by
    rw [hr]; apply one_div_le_one_div_of_le (by norm_num); nlinarith
  have hr1 : ‖r‖ < 1 := by rw [Real.norm_of_nonneg hr0]; linarith
  have hs1 : Summable (fun n : ℕ => (n : ℝ) * r ^ n) := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hr1
  have hs2 : Summable (fun n : ℕ => r ^ n) := summable_geometric_of_lt_one hr0 (by linarith)
  have hs : Summable (fun n : ℕ => (2 * n + 1) * r ^ n) := by
    have := (hs1.mul_left 2).add hs2
    refine this.congr (fun n => ?_); ring
  have heq : (fun n : ℕ => tauSq (p ^ n)) = fun n : ℕ => (2 * n + 1) * r ^ n := by
    funext n; rw [tauSq_prime_pow hp]
  refine ⟨?_, ?_⟩
  · refine hs.congr (fun n => ?_)
    rw [tauSq_prime_pow hp, Real.norm_of_nonneg (by positivity)]
  · rw [heq]
    have e : ∑' n : ℕ, (2 * (n : ℝ) + 1) * r ^ n = 2 * (r / (1 - r) ^ 2) + (1 - r)⁻¹ := by
      rw [← tsum_coe_mul_geometric_of_norm_lt_one hr1, ← tsum_geometric_of_lt_one hr0 (by linarith),
        ← tsum_mul_left, ← Summable.tsum_add (hs1.mul_left 2) hs2]
      congr 1; funext n; ring
    rw [e]
    have h1 : 1 - r ≥ 3 / 4 := by linarith
    have h2 : (1 - r)⁻¹ ≤ 1 + 4 / 3 * r := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
    have h3 : r / (1 - r) ^ 2 ≤ 16 / 9 * r := by
      have h9 : (1 - r) ^ 2 ≥ 9 / 16 := by nlinarith
      rw [div_le_iff₀ (by positivity)]; nlinarith [mul_le_mul_of_nonneg_left h9 hr0]
    nlinarith

theorem tsum_tauSq_prime_le_exp {p : ℕ} (hp : p.Prime) :
    ∑' n : ℕ, tauSq (p ^ n) ≤ Real.exp (5 * ((1 : ℝ) / p ^ 2)) :=
  (tsum_tauSq_prime_le hp).2.trans (by linarith [Real.add_one_le_exp (5 * ((1 : ℝ) / p ^ 2))])

/-- `∑_{q ∈ Q} τ(q²)/q² ≤ e⁵` for every finite set `Q` of positive `z`-smooth integers. -/
theorem sum_tauSq_le (z : ℕ) (Q : Finset ℕ) (hQ : ∀ q ∈ Q, 1 ≤ q ∧ IsSmooth z q) :
    ∑ q ∈ Q, tauSq q ≤ Real.exp 5 := by
  classical
  set s := Finset.range (z + 1)
  have hf1 : tauSq 1 = 1 := by simp [tauSq]
  have hmul : ∀ {m n : ℕ}, Nat.Coprime m n → tauSq (m * n) = tauSq m * tauSq n := by
    intro m n hmn
    unfold tauSq
    rw [mul_pow, Nat.Coprime.card_divisors_mul (Nat.Coprime.pow 2 2 hmn)]
    push_cast
    rw [mul_pow, mul_div_mul_comm]
  have hsum : ∀ {p : ℕ}, p.Prime → Summable (fun n : ℕ => ‖tauSq (p ^ n)‖) :=
    fun hp => (tsum_tauSq_prime_le hp).1
  have hH := (EulerProduct.summable_and_hasSum_factoredNumbers_prod_filter_prime_tsum
    hf1 hmul hsum s).2
  have hmem : ∀ q ∈ Q, q ∈ Nat.factoredNumbers s := by
    intro q hq
    rw [Nat.mem_factoredNumbers]
    refine ⟨by have := (hQ q hq).1; omega, fun p hp => ?_⟩
    rw [Finset.mem_range]
    have := (hQ q hq).2 p (Nat.prime_of_mem_primeFactorsList hp) (Nat.dvd_of_mem_primeFactorsList hp)
    omega
  have h1 : ∑ q ∈ Q, tauSq q = ∑ x ∈ Q.subtype (· ∈ Nat.factoredNumbers s), tauSq x := by
    rw [Finset.sum_subtype_eq_sum_filter, Finset.filter_true_of_mem hmem]
  have h2 := sum_le_hasSum (Q.subtype (· ∈ Nat.factoredNumbers s))
    (fun i _ => tauSq_nonneg i) hH
  have h3 : ∏ p ∈ s with p.Prime, ∑' n : ℕ, tauSq (p ^ n) ≤
      ∏ p ∈ s with p.Prime, Real.exp (5 * ((1 : ℝ) / p ^ 2)) :=
    Finset.prod_le_prod₀ (fun p _ => tsum_nonneg (fun n => tauSq_nonneg _))
      (fun p hp => tsum_tauSq_prime_le_exp (Finset.mem_filter.1 hp).2)
  have h4 : ∏ p ∈ s with p.Prime, Real.exp (5 * ((1 : ℝ) / p ^ 2)) ≤ Real.exp 5 := by
    rw [← Real.exp_sum, ← Finset.mul_sum]
    apply Real.exp_le_exp.2
    have := ErdosReciprocalGrowthDivisorBound.sum_inv_sq_primesLE_le z
    rw [Nat.primesLE_eq_filter_range] at this
    linarith
  rw [h1]
  exact h2.trans (h3.trans h4)

/-! ## The extension of (3) to all smooth integers -/

/-- Every finite sum of `L(a)/a` over positive `z`-smooth `a` is at most `e⁵` times Ford's
squarefree sum over `P(z)`. -/
theorem smooth_sum_le_sf (z : ℕ) (A : Finset ℕ) (hA : ∀ a ∈ A, 1 ≤ a ∧ IsSmooth z a) :
    ∑ a ∈ A, divisorLogLength a / a ≤
      Real.exp 5 * ∑ c ∈ fordP z, divisorLogLength c / c := by
  classical
  have hdec : ∀ a ∈ A, ∃ q c : ℕ, 0 < c ∧ 0 < q ∧ q ^ 2 * c = a ∧ Squarefree c := by
    intro a ha
    obtain ⟨c, q, hc, hq, he, hs⟩ := Nat.sq_mul_squarefree_of_pos (show 0 < a by linarith [(hA a ha).1])
    exact ⟨q, c, hc, hq, he, hs⟩
  choose! qf cf hc hq he hs using hdec
  set g : ℕ → ℝ := fun c => divisorLogLength c / c with hg
  have hg0 : ∀ c, 0 ≤ g c := fun c => div_nonneg (divisorLogLength_nonneg c) (Nat.cast_nonneg c)
  set π : ℕ → ℕ × ℕ := fun a => (qf a, cf a) with hπ
  have hterm : ∀ a ∈ A, divisorLogLength a / a ≤ tauSq (π a).1 * g (π a).2 := by
    intro a ha
    simp only [hπ, hg, tauSq]
    have hqR : (0 : ℝ) < qf a := by exact_mod_cast hq a ha
    have hcR : (0 : ℝ) < cf a := by exact_mod_cast hc a ha
    have hL := divisorLogLength_mul_le (qf a ^ 2) (cf a)
    rw [he a ha] at hL
    have ha' : (a : ℝ) = (qf a : ℝ) ^ 2 * cf a := by exact_mod_cast (he a ha).symm
    rw [ha', div_mul_div_comm]
    exact div_le_div_of_nonneg_right hL (by positivity)
  have hinj : Set.InjOn π A := by
    intro a1 h1 a2 h2 heq
    simp only [hπ, Prod.mk.injEq] at heq
    calc a1 = qf a1 ^ 2 * cf a1 := (he a1 h1).symm
      _ = qf a2 ^ 2 * cf a2 := by rw [heq.1, heq.2]
      _ = a2 := he a2 h2
  set Qs := A.image qf with hQs
  have hsub : A.image π ⊆ Qs ×ˢ fordP z := by
    intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨a, ha, rfl⟩ := hp
    rw [Finset.mem_product]
    refine ⟨Finset.mem_image_of_mem _ ha, ?_⟩
    rw [mem_fordP]
    refine ⟨hc a ha, hs a ha, fun p hp => ?_⟩
    have hpc := Nat.dvd_of_mem_primeFactors hp
    have hca : cf a ∣ a := ⟨qf a ^ 2, by rw [mul_comm]; exact (he a ha).symm⟩
    exact_mod_cast (hA a ha).2 p (Nat.prime_of_mem_primeFactors hp) (hpc.trans hca)
  have hQ : ∀ q ∈ Qs, 1 ≤ q ∧ IsSmooth z q := by
    intro q hq'
    rw [hQs, Finset.mem_image] at hq'
    obtain ⟨a, ha, rfl⟩ := hq'
    refine ⟨hq a ha, (hA a ha).2.of_dvd ?_⟩
    exact ⟨qf a * cf a, by rw [← mul_assoc, ← pow_two]; exact (he a ha).symm⟩
  calc ∑ a ∈ A, divisorLogLength a / a ≤ ∑ a ∈ A, tauSq (π a).1 * g (π a).2 :=
        Finset.sum_le_sum hterm
    _ = ∑ p ∈ A.image π, tauSq p.1 * g p.2 :=
        (Finset.sum_image (f := fun p : ℕ × ℕ => tauSq p.1 * g p.2) hinj).symm
    _ ≤ ∑ p ∈ Qs ×ˢ fordP z, tauSq p.1 * g p.2 :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun p _ _ => mul_nonneg (tauSq_nonneg _) (hg0 _))
    _ = (∑ q ∈ Qs, tauSq q) * ∑ c ∈ fordP z, g c := by
        rw [Finset.sum_product, Finset.sum_mul_sum]
    _ ≤ Real.exp 5 * ∑ c ∈ fordP z, g c := by
        gcongr
        · exact Finset.sum_nonneg (fun c _ => hg0 c)
        · exact sum_tauSq_le z Qs hQ

/-- `Φ(z) = (log z)^{2-δ} (log log z)^{-3/2}`. -/
noncomputable def fordPhi (z : ℝ) : ℝ :=
  Real.log z ^ (2 - fordDelta) / Real.log (Real.log z) ^ ((3 : ℝ) / 2)

theorem fordPhi_nonneg {z : ℝ} (hz : Real.exp 1 ≤ z) : 0 ≤ fordPhi z := by
  have h1 : 1 ≤ Real.log z := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hz
  have h0 : 0 ≤ Real.log (Real.log z) := Real.log_nonneg h1
  unfold fordPhi
  exact div_nonneg (Real.rpow_nonneg (by linarith) _) (Real.rpow_nonneg h0 _)

theorem exp_one_le_sixteen : Real.exp 1 ≤ 16 := by
  have := Real.exp_one_lt_d9; linarith

/-- The divisor-log sum over all smooth integers, assuming Ford's squarefree estimate. -/
theorem smooth_sum_le (hF : FordDivisorLogSum) : ∃ K₁ : ℝ, 0 < K₁ ∧ ∃ z₀ : ℕ, 16 ≤ z₀ ∧
    ∀ z : ℕ, z₀ ≤ z → ∀ A : Finset ℕ, (∀ a ∈ A, 1 ≤ a ∧ IsSmooth z a) →
      ∑ a ∈ A, divisorLogLength a / a ≤ K₁ * fordPhi z := by
  obtain ⟨C, y₀, hC⟩ := hF
  refine ⟨Real.exp 5 * max C 1, mul_pos (Real.exp_pos 5) (lt_of_lt_of_le one_pos (le_max_right _ _)), max ⌈y₀⌉₊ 16, le_max_right _ _,
    fun z hz A hA => ?_⟩
  have hzy : y₀ ≤ z := (Nat.le_ceil y₀).trans (by exact_mod_cast le_of_max_le_left hz)
  have hz16 : (16 : ℝ) ≤ z := by exact_mod_cast le_of_max_le_right hz
  have h1 := smooth_sum_le_sf z A hA
  have h2 : ∑ c ∈ fordP z, divisorLogLength c / c ≤ ∑ c ∈ fordP (2 * z), divisorLogLength c / c :=
    Finset.sum_le_sum_of_subset_of_nonneg (fordP_mono (by linarith))
      (fun c _ _ => div_nonneg (divisorLogLength_nonneg c) (Nat.cast_nonneg c))
  have h3 := hC z hzy
  have hΦ := fordPhi_nonneg (exp_one_le_sixteen.trans hz16)
  have h4 : C * Real.log z ^ (2 - fordDelta) / Real.log (Real.log z) ^ ((3 : ℝ) / 2) ≤
      max C 1 * fordPhi z := by
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hΦ
  calc ∑ a ∈ A, divisorLogLength a / a ≤ Real.exp 5 * ∑ c ∈ fordP z, divisorLogLength c / c := h1
    _ ≤ Real.exp 5 * (max C 1 * fordPhi z) := by gcongr; exact h2.trans (h3.trans h4)
    _ = _ := by ring

/-! ## Inequality (5) -/

theorem sum_two_pow (M : ℕ) :
    ∑ j ∈ Finset.Icc 1 M, 2 * ((j : ℝ) + 1) / 2 ^ j = 6 - 2 * ((M : ℝ) + 3) / 2 ^ M := by
  induction M with
  | zero => norm_num
  | succ M ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    push_cast
    field_simp
    ring

theorem sum_pow_le {q : ℕ} (hq : 2 ≤ q) (M : ℕ) :
    ∑ j ∈ Finset.Icc 1 M, ((j : ℝ) + 1) / (q : ℝ) ^ j ≤ 6 / q := by
  have hq' : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hterm : ∀ j ∈ Finset.Icc 1 M, ((j : ℝ) + 1) / (q : ℝ) ^ j ≤
      (1 / (q : ℝ)) * (2 * ((j : ℝ) + 1) / 2 ^ j) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
    have hpow : (2 : ℝ) ^ i ≤ (q : ℝ) ^ i := pow_le_pow_left₀ (by norm_num) hq' i
    rw [pow_succ, pow_succ]
    rw [div_le_iff₀ (by positivity)]
    field_simp
    have : (0 : ℝ) ≤ (i : ℝ) + 1 + 1 := by positivity
    nlinarith [mul_le_mul_of_nonneg_left hpow this]
  calc ∑ j ∈ Finset.Icc 1 M, ((j : ℝ) + 1) / (q : ℝ) ^ j
      ≤ ∑ j ∈ Finset.Icc 1 M, (1 / (q : ℝ)) * (2 * ((j : ℝ) + 1) / 2 ^ j) :=
        Finset.sum_le_sum hterm
    _ = (1 / (q : ℝ)) * (6 - 2 * ((M : ℝ) + 3) / 2 ^ M) := by rw [← Finset.mul_sum, sum_two_pow]
    _ ≤ (1 / (q : ℝ)) * 6 := by
        gcongr; have : 0 ≤ 2 * ((M : ℝ) + 3) / 2 ^ M := by positivity
        linarith
    _ = 6 / q := by ring

/-- **Inequality (5).** -/
theorem sum_mul_log_le {z : ℕ} (hz : 2 ≤ z) (B : Finset ℕ) (hB : ∀ b ∈ B, 1 ≤ b ∧ IsSmooth z b)
    {S : ℝ} (hS : ∀ T : Finset ℕ, (∀ t ∈ T, 1 ≤ t ∧ IsSmooth z t) →
      ∑ t ∈ T, divisorLogLength t / t ≤ S) :
    ∑ b ∈ B, divisorLogLength b * Real.log b / b ≤ 12 * Real.log z * S := by
  classical
  set h : ℕ → ℝ := fun d => Λ d * (d.divisors.card : ℝ) / d with hh
  set g : ℕ → ℝ := fun t => divisorLogLength t / t with hg
  have hh0 : ∀ d, 0 ≤ h d := fun d => by
    simp only [hh]; exact div_nonneg (mul_nonneg vonMangoldt_nonneg (Nat.cast_nonneg _))
      (Nat.cast_nonneg _)
  have hg0 : ∀ t, 0 ≤ g t := fun t => div_nonneg (divisorLogLength_nonneg t) (Nat.cast_nonneg t)
  set P := B.sigma (fun b => b.divisors) with hP
  -- step 1: expand `log b`
  have step1 : ∑ b ∈ B, divisorLogLength b * Real.log b / b ≤
      ∑ x ∈ P, h x.2 * g (x.1 / x.2) := by
    rw [hP, Finset.sum_sigma]
    apply Finset.sum_le_sum
    intro b hb
    have hb1 := (hB b hb).1
    rw [← vonMangoldt_sum, Finset.mul_sum, Finset.sum_div]
    apply Finset.sum_le_sum
    intro d hd
    have hdb := (Nat.mem_divisors.1 hd).1
    obtain ⟨t, rfl⟩ := hdb
    have hd0 : 0 < d := Nat.pos_of_ne_zero (fun h0 => by rw [h0, zero_mul] at hb1; omega)
    have ht0 : 0 < t := Nat.pos_of_ne_zero (fun h0 => by rw [h0, mul_zero] at hb1; omega)
    have hdiv : d * t / d = t := Nat.mul_div_cancel_left t hd0
    simp only [hh, hg, hdiv]
    have hL := divisorLogLength_mul_le d t
    have hdR : (0 : ℝ) < d := by exact_mod_cast hd0
    have htR : (0 : ℝ) < t := by exact_mod_cast ht0
    push_cast
    have hΛ : 0 ≤ Λ d := vonMangoldt_nonneg
    calc divisorLogLength (d * t) * Λ d / (d * t) ≤ (d.divisors.card * divisorLogLength t) * Λ d /
          (d * t) := by gcongr
      _ = Λ d * (d.divisors.card : ℝ) / d * (divisorLogLength t / t) := by
          field_simp
  -- step 2: reindex by `(d, b/d)`
  set ψ : (Σ _ : ℕ, ℕ) → ℕ × ℕ := fun x => (x.2, x.1 / x.2) with hψ
  have hinj : Set.InjOn ψ P := by
    intro x hx y hy hxy
    simp only [hψ, Prod.mk.injEq] at hxy
    rw [Finset.mem_coe, hP, Finset.mem_sigma] at hx hy
    have hx2 := (Nat.mem_divisors.1 hx.2).1
    have hy2 := (Nat.mem_divisors.1 hy.2).1
    have e1 : x.1 = x.2 * (x.1 / x.2) := (Nat.mul_div_cancel' hx2).symm
    have e2 : y.1 = y.2 * (y.1 / y.2) := (Nat.mul_div_cancel' hy2).symm
    have h1 : x.1 = y.1 := by
      calc x.1 = x.2 * (x.1 / x.2) := e1
        _ = y.2 * (y.1 / y.2) := by rw [hxy.2, hxy.1]
        _ = y.1 := e2.symm
    exact Sigma.ext h1 (heq_of_eq hxy.1)
  set Dset := B.biUnion (fun b => b.divisors) with hDset
  set Tset := P.image (fun x => x.1 / x.2) with hTset
  have hsub : P.image ψ ⊆ Dset ×ˢ Tset := by
    intro p hp
    rw [Finset.mem_image] at hp
    obtain ⟨x, hx, rfl⟩ := hp
    rw [Finset.mem_product]
    have hx' := hx
    rw [hP, Finset.mem_sigma] at hx'
    exact ⟨Finset.mem_biUnion.2 ⟨x.1, hx'.1, hx'.2⟩, Finset.mem_image_of_mem _ hx⟩
  have step2 : ∑ x ∈ P, h x.2 * g (x.1 / x.2) ≤ (∑ d ∈ Dset, h d) * ∑ t ∈ Tset, g t := by
    calc ∑ x ∈ P, h x.2 * g (x.1 / x.2) = ∑ p ∈ P.image ψ, h p.1 * g p.2 :=
          (Finset.sum_image (f := fun p : ℕ × ℕ => h p.1 * g p.2) hinj).symm
      _ ≤ ∑ p ∈ Dset ×ˢ Tset, h p.1 * g p.2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => mul_nonneg (hh0 _) (hg0 _))
      _ = _ := by rw [Finset.sum_product, Finset.sum_mul_sum]
  -- step 3: the set of cofactors
  have hT : ∀ t ∈ Tset, 1 ≤ t ∧ IsSmooth z t := by
    intro t ht
    rw [hTset, Finset.mem_image] at ht
    obtain ⟨x, hx, rfl⟩ := ht
    rw [hP, Finset.mem_sigma] at hx
    have hb1 := (hB x.1 hx.1).1
    have hx2 := (Nat.mem_divisors.1 hx.2).1
    have hdvd : x.1 / x.2 ∣ x.1 := Nat.div_dvd_of_dvd hx2
    refine ⟨Nat.one_le_iff_ne_zero.2 (fun h0 => ?_), (hB x.1 hx.1).2.of_dvd hdvd⟩
    rw [h0] at hdvd
    have := Nat.eq_zero_of_zero_dvd hdvd
    omega
  have step3 := hS Tset hT
  -- step 4: the prime-power sum
  set Mx := B.sup id with hMx
  have step4 : ∑ d ∈ Dset, h d ≤ 12 * Real.log z := by
    have hDsub : Dset.filter IsPrimePow ⊆
        (Nat.primesLE z ×ˢ Finset.Icc 1 Mx).image (fun p => p.1 ^ p.2) := by
      intro d hd
      rw [Finset.mem_filter, hDset, Finset.mem_biUnion] at hd
      obtain ⟨⟨b, hb, hdb⟩, hpp⟩ := hd
      rw [isPrimePow_nat_iff] at hpp
      obtain ⟨q, k, hq, hk, rfl⟩ := hpp
      rw [Finset.mem_image]
      refine ⟨(q, k), ?_, rfl⟩
      have hb1 := (hB b hb).1
      have hqb : q ^ k ∣ b := (Nat.mem_divisors.1 hdb).1
      rw [Finset.mem_product, Nat.mem_primesLE, Finset.mem_Icc]
      refine ⟨⟨(hB b hb).2 q hq ((dvd_pow_self q hk.ne').trans hqb), hq⟩, hk, ?_⟩
      have h1 : k < q ^ k := Nat.lt_pow_self hq.one_lt
      have h2 : q ^ k ≤ b := Nat.le_of_dvd (by omega) hqb
      have h3 : b ≤ Mx := Finset.le_sup (f := id) hb
      omega
    calc ∑ d ∈ Dset, h d = ∑ d ∈ Dset.filter IsPrimePow, h d := by
          rw [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro d _
          split_ifs with hd
          · rfl
          · simp only [hh, vonMangoldt_eq_zero_iff.2 hd, zero_mul, zero_div]
      _ ≤ ∑ d ∈ (Nat.primesLE z ×ˢ Finset.Icc 1 Mx).image (fun p => p.1 ^ p.2), h d :=
          Finset.sum_le_sum_of_subset_of_nonneg hDsub (fun d _ _ => hh0 d)
      _ ≤ ∑ p ∈ Nat.primesLE z ×ˢ Finset.Icc 1 Mx, h (p.1 ^ p.2) :=
          Finset.sum_image_le_of_nonneg (fun d _ => hh0 d)
      _ = ∑ q ∈ Nat.primesLE z, Real.log q * ∑ j ∈ Finset.Icc 1 Mx, ((j : ℝ) + 1) / (q : ℝ) ^ j := by
          rw [Finset.sum_product]
          apply Finset.sum_congr rfl
          intro q hq
          have hqp := Nat.prime_of_mem_primesLE hq
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro j hj
          have hj1 : j ≠ 0 := by rw [Finset.mem_Icc] at hj; omega
          simp only [hh]
          rw [vonMangoldt_apply_pow hj1, vonMangoldt_apply_prime hqp, Nat.divisors_prime_pow hqp,
            Finset.card_map, Finset.card_range]
          push_cast
          ring
      _ ≤ ∑ q ∈ Nat.primesLE z, Real.log q * (6 / q) := by
          apply Finset.sum_le_sum
          intro q hq
          have hqp := Nat.prime_of_mem_primesLE hq
          exact mul_le_mul_of_nonneg_left (sum_pow_le hqp.two_le Mx)
            (Real.log_nonneg (by exact_mod_cast hqp.one_lt.le))
      _ = 6 * ∑ q ∈ Nat.primesLE z, Real.log q / q := by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro q _; ring
      _ ≤ 6 * (2 * Real.log z) := by gcongr; exact Erdos301Density.sum_log_div_le z
      _ = 12 * Real.log z := by ring
  have hT0 : 0 ≤ ∑ t ∈ Tset, g t := Finset.sum_nonneg (fun t _ => hg0 t)
  have hlz : 0 ≤ Real.log z := Real.log_nonneg (by exact_mod_cast (show 1 ≤ z by omega))
  calc ∑ b ∈ B, divisorLogLength b * Real.log b / b ≤ ∑ x ∈ P, h x.2 * g (x.1 / x.2) := step1
    _ ≤ (∑ d ∈ Dset, h d) * ∑ t ∈ Tset, g t := step2
    _ ≤ (12 * Real.log z) * S := by
        apply mul_le_mul step4 step3 hT0 (by positivity)

end Erdos450DivisorWindows
