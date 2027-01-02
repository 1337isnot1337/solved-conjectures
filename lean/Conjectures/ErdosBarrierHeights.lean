import Conjectures.ErdosBarrierHeights.Lower
import Conjectures.ErdosBarrierHeights.Numerics
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# The typical size of Erdős's barrier height for the divisor function

Erdős's height is `H_f(n) = max_{1 ≤ h < n} (f (n - h) - h)` (`barrierHeight`). Let `b > 1`, and
let `f` be nonnegative and multiplicative with `f 1 = 1`, `f p = b` at every prime and
`b ≤ f (p ^ j) ≤ C (j + 1) ^ C` (`DivisorLike`). Let `α > b` be the root of
`α log α - α + 1 = α log b`, and put `r = log α / log b`, `κ = α log b`, `β = 1 / (2 (r - 1))`.

With `T = (log X) ^ κ (log log X) ^ (-β)`, the height of a uniform integer in `[2, X]` lies between
two constant multiples of `T` with probability above `1 - ε`, for all large `X`
(`divisor_height_order`). The consequences proved here are the divisor function
(`divisorLike_divisors`), the functions with `f (p ^ j) = s + j` (`divisorLike_shifted`), the
divergence of `H_f` in natural density (`divisor_height_density`) and the bounded fluctuation of
`log H_f(n)` about `κ log log n - β log log log n` (`divisor_log_height_tight`).

The supporting inequalities are (3) `divisor_tail`, (4) `divisor_upper_rate`, (5) `sieve_sharp` and
(6) `success_moments`. The numerical values of `κ` and `β` at `b = 2` are `kappa_two_approx` and
`betaExp_two_approx`.

The results for the number of prime factors are in `Conjectures.ErdosBarrierHeights.PrimeFactors`.
-/

namespace ErdosBarrierHeights

open Filter Finset
open scoped Topology Classical

variable {b C : ℝ} {f : ℕ → ℝ}

/-- Equation (1): the root exists and is unique, and the exponents satisfy `r > 1` and
`α - 1 = (r - 1) κ`. -/
theorem exponents_spec (hb : 1 < b) :
    (∃! α : ℝ, b < α ∧ α * Real.log α - α + 1 = α * Real.log b) ∧
      (b < alphaRoot b ∧
        alphaRoot b * Real.log (alphaRoot b) - alphaRoot b + 1 = alphaRoot b * Real.log b) ∧
      1 < tailExp b ∧ alphaRoot b - 1 = (tailExp b - 1) * kappa b :=
  ⟨existsUnique_alpha hb, alphaRoot_spec hb, one_lt_tailExp hb, alpha_sub_one hb⟩

/-- The scale as a product of powers of `log X` and `log log X`. -/
theorem divisorScale_eq {X : ℕ} (hX : 2 ≤ X) :
    divisorScale b (Real.log (Real.log X)) =
      Real.log X ^ kappa b * Real.log (Real.log X) ^ (-betaExp b) := by
  have h : 0 < Real.log X := Real.log_pos (by exact_mod_cast hX)
  unfold divisorScale
  rw [Real.rpow_def_of_pos h, mul_comm (kappa b)]

/-- The exceptional integers of the order theorem. -/
theorem divisor_exceptional (hb : 1 < b) (hf : DivisorLike b C f) {ε : ℝ} (hε : 0 < ε) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ < c₂ ∧ ∀ᶠ X : ℕ in atTop, (((Icc 2 X).filter fun n =>
      ¬ (c₁ * divisorScale b (Real.log (Real.log X)) ≤ barrierHeight f n ∧
        barrierHeight f n ≤ c₂ * divisorScale b (Real.log (Real.log X)))).card : ℝ) ≤
          ε * ((X : ℝ) - 1) := by
  obtain ⟨c₁, hc₁, h1⟩ := divisor_lower hb hf (half_pos hε)
  obtain ⟨c₂, hc₂, h2⟩ := divisor_upper hb hf (half_pos hε)
  refine ⟨c₁, c₁ + c₂, hc₁, by linarith, ?_⟩
  filter_upwards [h1, h2, (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
    tendsto_natCast_atTop_atTop)).eventually_gt_atTop 0] with X h3 h4 hL
  have hT := divisorScale_pos (b := b) hL
  simp only [Function.comp] at hT
  set T := divisorScale b (Real.log (Real.log X))
  have hsub : (Icc 2 X).filter (fun n => ¬ (c₁ * T ≤ barrierHeight f n ∧
      barrierHeight f n ≤ (c₁ + c₂) * T)) ⊆
      (Icc 2 X).filter (fun n => barrierHeight f n < c₁ * T) ∪
        (Icc 2 X).filter (fun n => c₂ * T < barrierHeight f n) := by
    intro n hn
    rw [mem_filter, not_and_or, not_le, not_le] at hn
    rw [mem_union, mem_filter, mem_filter]
    refine hn.2.imp (fun h => ⟨hn.1, h⟩) fun h => ⟨hn.1, lt_of_le_of_lt ?_ h⟩
    gcongr; linarith
  have h5 : (((Icc 2 X).filter (fun n => ¬ (c₁ * T ≤ barrierHeight f n ∧
      barrierHeight f n ≤ (c₁ + c₂) * T))).card : ℝ) ≤
      ((Icc 2 X).filter (fun n => barrierHeight f n < c₁ * T)).card +
        ((Icc 2 X).filter (fun n => c₂ * T < barrierHeight f n)).card := by
    exact_mod_cast (card_le_card hsub).trans (card_union_le _ _)
  linarith

/-- A bound for the exceptional set gives a probability above `1 - ε`. -/
theorem proportion_gt {S : Finset ℕ} {P : ℕ → Prop} {i : DecidablePred P}
    {j : DecidablePred fun n => ¬ P n} {ε : ℝ} (hS : 0 < (S.card : ℝ))
    (h : ((@Finset.filter ℕ (fun n => ¬ P n) j S).card : ℝ) < ε * S.card) :
    1 - ε < ((@Finset.filter ℕ P i S).card : ℝ) / S.card := by
  have h1 : ((@Finset.filter ℕ P i S).card : ℝ) + (@Finset.filter ℕ (fun n => ¬ P n) j S).card =
      S.card := by
    exact_mod_cast card_filter_add_card_filter_not P
  rw [lt_div_iff₀ hS]
  linarith

theorem card_Icc_two {X : ℕ} (hX : 2 ≤ X) : ((Icc 2 X).card : ℝ) = X - 1 := by
  rw [Nat.card_Icc, show X + 1 - 2 = X - 1 by omega, Nat.cast_sub (by omega), Nat.cast_one]

/-- **The divisor theorem, equation (2).** For `n` uniform on the integers in `[2, X]` and any
`ε > 0` there are constants `0 < c₁ < c₂` such that, for every sufficiently large `X`,
`Pr (c₁ T ≤ H_f(n) ≤ c₂ T) > 1 - ε`, where `T = (log X) ^ κ (log log X) ^ (-β)`. -/
theorem divisor_height_order (hb : 1 < b) (hf : DivisorLike b C f) {ε : ℝ} (hε : 0 < ε) :
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ c₁ < c₂ ∧ ∀ᶠ X : ℕ in atTop,
      1 - ε < (((Icc 2 X).filter fun n =>
        c₁ * (Real.log X ^ kappa b * Real.log (Real.log X) ^ (-betaExp b)) ≤ barrierHeight f n ∧
        barrierHeight f n ≤ c₂ * (Real.log X ^ kappa b * Real.log (Real.log X) ^ (-betaExp b))).card :
          ℝ) / (Icc 2 X).card := by
  obtain ⟨c₁, c₂, hc₁, hc, h⟩ := divisor_exceptional hb hf (half_pos hε)
  refine ⟨c₁, c₂, hc₁, hc, ?_⟩
  filter_upwards [h, eventually_ge_atTop 2] with X h1 hX
  have hX' : (2 : ℝ) ≤ X := by exact_mod_cast hX
  have hcard := card_Icc_two hX
  rw [← divisorScale_eq hX]
  refine proportion_gt (by rw [hcard]; linarith) (h1.trans_lt ?_)
  rw [hcard]
  have : 0 < ε * ((X : ℝ) - 1) := mul_pos hε (by linarith)
  linarith

/-- The height tends to infinity in natural density. -/
theorem divisor_height_density (hb : 1 < b) (hf : DivisorLike b C f) :
    TendstoAtTopInDensity (barrierHeight f) := by
  intro K
  rw [DensityOne, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨c₁, hc₁, h⟩ := divisor_lower hb hf (half_pos hε)
  have hT : Tendsto (fun X : ℕ => c₁ * divisorScale b (Real.log (Real.log X))) atTop atTop :=
    ((divisorScale_tendsto hb).comp (Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp
      tendsto_natCast_atTop_atTop))).const_mul_atTop hc₁
  filter_upwards [h, hT.eventually_ge_atTop K, eventually_ge_atTop 2,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (2 / ε)] with X h1 h2 hX hXε
  have hX0 : (0 : ℝ) < X := by positivity
  rw [dist_zero_right, Real.norm_of_nonneg (by positivity), div_lt_iff₀ hX0]
  have hsub : (Icc 1 X).filter (fun n => ¬ K ≤ barrierHeight f n) ⊆ insert 1 ((Icc 2 X).filter
      fun n => barrierHeight f n < c₁ * divisorScale b (Real.log (Real.log X))) := by
    intro n hn
    rw [mem_filter, mem_Icc, not_le] at hn
    rw [mem_insert, mem_filter, mem_Icc]
    by_cases h3 : n = 1
    · exact Or.inl h3
    · exact Or.inr ⟨⟨by omega, hn.1.2⟩, hn.2.trans_le h2⟩
  have h3 : (((Icc 1 X).filter fun n => ¬ K ≤ barrierHeight f n).card : ℝ) ≤
      ((Icc 2 X).filter fun n => barrierHeight f n <
        c₁ * divisorScale b (Real.log (Real.log X))).card + 1 := by
    exact_mod_cast (card_le_card hsub).trans (card_insert_le _ _)
  rw [div_lt_iff₀ hε] at hXε
  nlinarith

/-- On `[√X, X]` the centering at `n` and the logarithm of the scale at `X` differ by a bounded
amount. -/
theorem centering_dist {X n : ℝ} (hL : 2 ≤ Real.log (Real.log X)) (hX : 1 < X) (h1 : √X ≤ n)
    (h2 : n ≤ X) (hb : 1 < b) :
    |Real.log (divisorScale b (Real.log (Real.log X))) -
      (kappa b * Real.log (Real.log n) - betaExp b * Real.log (Real.log (Real.log n)))| ≤
        kappa b + betaExp b := by
  have hlX : 0 < Real.log X := Real.log_pos hX
  have hs : 0 < √X := Real.sqrt_pos.2 (by linarith)
  have hn : 0 < n := hs.trans_le h1
  have h4 : Real.log X / 2 ≤ Real.log n := by
    rw [← Real.log_sqrt (by linarith)]; exact Real.log_le_log hs h1
  have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hup : Real.log (Real.log n) ≤ Real.log (Real.log X) :=
    Real.log_le_log (by linarith) (Real.log_le_log hn h2)
  have hlo : Real.log (Real.log X) - 1 ≤ Real.log (Real.log n) := by
    have h5 := Real.log_le_log (by positivity) h4
    rw [Real.log_div hlX.ne' (by norm_num)] at h5
    linarith
  rw [log_divisorScale (by linarith)]
  set L := Real.log (Real.log X)
  set l := Real.log (Real.log n)
  have hl : 0 < l := by linarith
  have hlup : Real.log l ≤ Real.log L := Real.log_le_log hl hup
  have hllo : Real.log L - 1 ≤ Real.log l := by
    have h5 := Real.log_le_log (show 0 < L / 2 by linarith) (show L / 2 ≤ l by linarith)
    rw [Real.log_div (by linarith) (by norm_num)] at h5
    linarith
  have hκ := kappa_pos hb
  have hβ := betaExp_pos hb
  have h6 : 0 ≤ kappa b * (L - l) := mul_nonneg hκ.le (by linarith)
  have h7 : kappa b * (L - l) ≤ kappa b * 1 := by gcongr; linarith
  have h8 : 0 ≤ betaExp b * (Real.log L - Real.log l) := mul_nonneg hβ.le (by linarith)
  have h9 : betaExp b * (Real.log L - Real.log l) ≤ betaExp b * 1 := by gcongr; linarith
  rw [abs_le]
  constructor <;> linarith

/-- **The logarithmic form.** For `n` uniform on the integers in `[3, X]`, with probability above
`1 - ε` the height is positive and `log H_f(n)` differs from
`κ log log n - β log log log n` by at most a constant depending only on `ε`, `f` and `b`. -/
theorem divisor_log_height_tight (hb : 1 < b) (hf : DivisorLike b C f) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ, ∀ᶠ X : ℕ in atTop, 1 - ε < (((Icc 3 X).filter fun n => 0 < barrierHeight f n ∧
      |Real.log (barrierHeight f n) - (kappa b * Real.log (Real.log n) -
        betaExp b * Real.log (Real.log (Real.log n)))| ≤ K).card : ℝ) / (Icc 3 X).card := by
  obtain ⟨c₁, c₂, hc₁, hc, h⟩ := divisor_exceptional hb hf (show 0 < ε / 4 by positivity)
  have hc₂ : 0 < c₂ := hc₁.trans hc
  have hXt : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨|Real.log c₁| + |Real.log c₂| + (kappa b + betaExp b), ?_⟩
  filter_upwards [h, eventually_ge_atTop 4, (Real.tendsto_log_atTop.comp
    (Real.tendsto_log_atTop.comp hXt)).eventually_ge_atTop 2,
    hXt.eventually_ge_atTop ((16 / ε) ^ 2)] with X h1 hX hL hXε
  simp only [Function.comp] at hL
  have hX' : (4 : ℝ) ≤ X := by exact_mod_cast hX
  have hT := divisorScale_pos (b := b) (show 0 < Real.log (Real.log X) by linarith)
  have hcard : ((Icc 3 X).card : ℝ) = X - 2 := by
    rw [Nat.card_Icc, show X + 1 - 3 = X - 2 by omega, Nat.cast_sub (by omega), Nat.cast_ofNat]
  have hsq : √(X : ℝ) * √X = X := Real.mul_self_sqrt (by linarith)
  have hsqε : 16 / ε ≤ √(X : ℝ) := Real.le_sqrt_of_sq_le hXε
  have hs : √(X : ℝ) ≤ ε / 16 * X := by
    rw [div_le_iff₀ hε] at hsqε
    nlinarith [Real.sqrt_nonneg (X : ℝ)]
  have hsub : (Icc 3 X).filter (fun n => ¬ (0 < barrierHeight f n ∧
      |Real.log (barrierHeight f n) - (kappa b * Real.log (Real.log n) -
        betaExp b * Real.log (Real.log (Real.log n)))| ≤
          |Real.log c₁| + |Real.log c₂| + (kappa b + betaExp b))) ⊆
      (Icc 2 X).filter (fun n => ¬ (c₁ * divisorScale b (Real.log (Real.log X)) ≤
        barrierHeight f n ∧ barrierHeight f n ≤ c₂ * divisorScale b (Real.log (Real.log X)))) ∪
        Icc 1 ⌊√(X : ℝ)⌋₊ := by
    intro n hn
    rw [mem_filter, mem_Icc] at hn
    rw [mem_union, mem_filter, mem_Icc, mem_Icc]
    by_contra hnot
    push Not at hnot
    obtain ⟨⟨h3, h4⟩, h5⟩ : (c₁ * divisorScale b (Real.log (Real.log X)) ≤ barrierHeight f n ∧
        barrierHeight f n ≤ c₂ * divisorScale b (Real.log (Real.log X))) ∧
        ⌊√(X : ℝ)⌋₊ < n := ⟨⟨(hnot.1 ⟨by omega, hn.1.2⟩).1, (hnot.1 ⟨by omega, hn.1.2⟩).2⟩,
          hnot.2 (by omega)⟩
    have h6 : √(X : ℝ) ≤ n := (Nat.lt_of_floor_lt h5).le
    have hpos : 0 < barrierHeight f n := lt_of_lt_of_le (by positivity) h3
    refine hn.2 ⟨hpos, ?_⟩
    have h7 := centering_dist hL (by linarith) h6 (by exact_mod_cast hn.1.2) hb
    have h8 := Real.log_le_log (by positivity) h3
    have h9 := Real.log_le_log hpos h4
    rw [Real.log_mul hc₁.ne' hT.ne'] at h8
    rw [Real.log_mul hc₂.ne' hT.ne'] at h9
    obtain ⟨h10, h11⟩ := abs_le.1 h7
    have h12 := neg_abs_le (Real.log c₁)
    have h13 := le_abs_self (Real.log c₂)
    have h14 := abs_nonneg (Real.log c₁)
    have h15 := abs_nonneg (Real.log c₂)
    rw [abs_le]
    constructor <;> linarith
  have h2 := (Nat.cast_le (α := ℝ)).2 ((card_le_card hsub).trans (card_union_le _ _))
  rw [Nat.cast_add, Nat.card_Icc, Nat.add_sub_cancel] at h2
  have h3 := Nat.floor_le (Real.sqrt_nonneg (X : ℝ))
  refine proportion_gt (by rw [hcard]; linarith) (h2.trans_lt ?_)
  rw [hcard]
  nlinarith

/-- The divisor function satisfies the hypotheses with `b = 2`. -/
theorem divisorLike_divisors : DivisorLike 2 1 (fun n => (n.divisors.card : ℝ)) where
  nonneg _ := Nat.cast_nonneg _
  one := by simp
  mul h := by exact_mod_cast h.card_divisors_mul
  prime p hp := by rw [hp.divisors, card_pair hp.one_lt.ne]; norm_num
  pow p hp j hj := by
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    rw [Nat.divisors_prime_pow hp, card_map, card_range, Real.rpow_one]
    push_cast
    constructor <;> linarith

/-- The multiplicative function with value `s + j` at every prime power `p ^ j`, `j ≥ 1`. -/
noncomputable def shiftedDivisor (s : ℝ) (n : ℕ) : ℝ := n.factorization.prod fun _ j => s + j

theorem shiftedDivisor_prime_pow (s : ℝ) {p j : ℕ} (hp : p.Prime) (hj : 1 ≤ j) :
    shiftedDivisor s (p ^ j) = s + j := by
  unfold shiftedDivisor
  rw [hp.factorization_pow, Finsupp.prod, Finsupp.support_single _ (by omega), prod_singleton,
    Finsupp.single_eq_same]

/-- For `s > 0` the function with values `s + j` satisfies the hypotheses with `b = s + 1`. -/
theorem divisorLike_shifted {s : ℝ} (hs : 0 < s) :
    DivisorLike (s + 1) (s + 1) (shiftedDivisor s) where
  nonneg n := by
    unfold shiftedDivisor Finsupp.prod
    exact prod_nonneg fun _ _ => by positivity
  one := by simp [shiftedDivisor]
  mul h := by
    unfold shiftedDivisor
    rw [Nat.factorization_mul_of_coprime h]
    exact Finsupp.prod_add_index_of_disjoint (by simpa using h.disjoint_primeFactors) _
  prime p hp := by
    have h := shiftedDivisor_prime_pow s hp le_rfl
    rwa [pow_one, Nat.cast_one] at h
  pow p hp j hj := by
    have hj' : (1 : ℝ) ≤ j := by exact_mod_cast hj
    rw [shiftedDivisor_prime_pow s hp hj]
    refine ⟨by linarith, ?_⟩
    have h1 : (j : ℝ) + 1 ≤ ((j : ℝ) + 1) ^ (s + 1) := by
      calc (j : ℝ) + 1 = ((j : ℝ) + 1) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    calc s + j ≤ (s + 1) * ((j : ℝ) + 1) := by nlinarith
      _ ≤ _ := by gcongr

/-- **Erdős's function `H_d`.** The height of the divisor function tends to infinity in natural
density, and hence along a set of integers of natural density one. -/
theorem divisor_function_height_density :
    TendstoAtTopInDensity (barrierHeight fun n => (n.divisors.card : ℝ)) ∧
      ∃ S : Set ℕ, DensityOne (· ∈ S) ∧
        Tendsto (barrierHeight fun n => (n.divisors.card : ℝ)) (atTop ⊓ 𝓟 S) atTop := by
  have h := divisor_height_density one_lt_two divisorLike_divisors
  exact ⟨h, h.exists_set⟩

end ErdosBarrierHeights
