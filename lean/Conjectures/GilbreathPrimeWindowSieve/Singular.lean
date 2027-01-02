import Conjectures.GilbreathPrimeWindowSieve.Defs
import Conjectures.Erdos301Density.Mertens
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Bound for the singular series of a prime tuple

For distinct offsets `0 ≤ b_j ≤ H` (`H ≥ 2`) and `z ≥ Δ + K`, the partial singular series
satisfies `0 ≤ 𝔖_z(b) ≤ C_K (1 + log log (3H))^K`. The Mertens product estimate is the
proved bound `Erdos301Density.prod_inv_le`.
-/

namespace GilbreathPrimeWindowSieve

open Finset Real

variable {K : ℕ}

theorem numResidues_le (b : Fin K → ℕ) {q : ℕ} (hq : q.Prime) : numResidues b q ≤ q := by
  have : Fact q.Prime := ⟨hq⟩
  unfold numResidues
  calc _ ≤ (univ : Finset (ZMod q)).card := card_le_card (subset_univ _)
    _ = q := by rw [card_univ, ZMod.card]

theorem pairDiscriminant_ne_zero {b : Fin K → ℕ} (hb : Function.Injective b) :
    pairDiscriminant b ≠ 0 := by
  unfold pairDiscriminant
  rw [prod_ne_zero_iff]
  intro ij hij
  have hlt : ij.1 < ij.2 := (mem_filter.1 hij).2
  have hne : b ij.2 ≠ b ij.1 := fun h => (ne_of_lt hlt) (hb h).symm
  intro h
  rw [Int.natAbs_eq_zero, sub_eq_zero] at h
  exact hne (by exact_mod_cast h)

theorem dvd_pairDiscriminant (b : Fin K → ℕ) {i j : Fin K} (hij : i < j) :
    Int.natAbs ((b j : ℤ) - b i) ∣ pairDiscriminant b :=
  dvd_prod_of_mem (fun ij : Fin K × Fin K => Int.natAbs ((b ij.2 : ℤ) - b ij.1))
    (mem_filter.2 ⟨mem_univ (i, j), hij⟩)

theorem numResidues_eq_of_not_dvd (b : Fin K → ℕ) {q : ℕ} (hq : ¬ q ∣ pairDiscriminant b) :
    numResidues b q = K := by
  unfold numResidues
  rw [card_image_of_injective _ ?_, card_univ, Fintype.card_fin]
  intro i j hij
  by_contra hne
  have key : ∀ i j : Fin K, i < j → (b i : ZMod q) = b j → False := by
    intro i j hlt h
    apply hq
    refine dvd_trans ?_ (dvd_pairDiscriminant b hlt)
    have : ((b j : ℤ) : ZMod q) = ((b i : ℤ) : ZMod q) := by push_cast; exact h.symm
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at this
    have h2 : (q : ℤ) ∣ (b j : ℤ) - b i := by
      have := dvd_neg.2 this; rwa [neg_sub] at this
    exact Int.natCast_dvd.1 h2
  rcases lt_or_gt_of_ne hne with h | h
  · exact key i j h hij
  · exact key j i h hij.symm

theorem localFactor_nonneg (b : Fin K → ℕ) {q : ℕ} (hq : q.Prime) : 0 ≤ localFactor b q := by
  unfold localFactor
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hν : (numResidues b q : ℝ) ≤ q := by exact_mod_cast numResidues_le b hq
  apply div_nonneg
  · rw [sub_nonneg, div_le_one (by linarith)]; exact hν
  · apply pow_nonneg
    rw [sub_nonneg, div_le_one (by linarith)]; linarith

theorem localFactor_le_one (b : Fin K → ℕ) {q : ℕ} (hq : q.Prime)
    (hnd : ¬ q ∣ pairDiscriminant b) : localFactor b q ≤ 1 := by
  unfold localFactor
  rw [numResidues_eq_of_not_dvd b hnd]
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hpos : 0 < (1 - 1 / (q : ℝ)) ^ K := by
    apply pow_pos; rw [sub_pos, div_lt_one (by linarith)]; linarith
  rw [div_le_one hpos]
  have h := one_add_mul_le_pow (a := -(1 / (q : ℝ))) (by
    have : 1 / (q : ℝ) ≤ 1 := by rw [div_le_one (by linarith)]; linarith
    linarith) K
  have e : (K : ℝ) / q = K * (1 / q) := by ring
  rw [e]
  rw [← sub_eq_add_neg] at h
  linarith

theorem localFactor_le (b : Fin K → ℕ) {q : ℕ} (hq : q.Prime) :
    localFactor b q ≤ ((1 - 1 / (q : ℝ))⁻¹) ^ K := by
  unfold localFactor
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hpos : 0 < (1 - 1 / (q : ℝ)) ^ K := by
    apply pow_pos; rw [sub_pos, div_lt_one (by linarith)]; linarith
  rw [inv_pow, div_eq_mul_inv]
  apply mul_le_of_le_one_left (inv_nonneg.2 hpos.le)
  have : 0 ≤ (numResidues b q : ℝ) / q := by positivity
  linarith

/-- The partial singular series is bounded by `∏_{q ∣ Δ} (1 - 1/q)^{-K}`. -/
theorem partialSingularSeries_le {b : Fin K → ℕ} (hb : Function.Injective b) {z : ℕ}
    (hz : pairDiscriminant b ≤ z) :
    0 ≤ partialSingularSeries b z ∧
      partialSingularSeries b z ≤
        (∏ q ∈ (pairDiscriminant b).primeFactors, (1 - 1 / (q : ℝ))⁻¹) ^ K := by
  have hΔ := pairDiscriminant_ne_zero hb
  unfold partialSingularSeries
  refine ⟨prod_nonneg fun q hq => localFactor_nonneg b (Nat.prime_of_mem_primesLE hq), ?_⟩
  rw [← prod_filter_mul_prod_filter_not (Nat.primesLE z) (fun q => q ∣ pairDiscriminant b)]
  have hfil : (Nat.primesLE z).filter (fun q => q ∣ pairDiscriminant b) =
      (pairDiscriminant b).primeFactors := by
    ext q
    simp only [mem_filter, Nat.mem_primesLE, Nat.mem_primeFactors]
    constructor
    · rintro ⟨⟨_, hp⟩, hd⟩; exact ⟨hp, hd, hΔ⟩
    · rintro ⟨hp, hd, _⟩
      exact ⟨⟨le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hΔ) hd) hz, hp⟩, hd⟩
  rw [hfil, ← prod_pow]
  have h1 : ∏ q ∈ (Nat.primesLE z).filter (fun q => ¬ q ∣ pairDiscriminant b),
      localFactor b q ≤ 1 := by
    apply prod_le_one₀
    · intro q hq
      exact localFactor_nonneg b (Nat.prime_of_mem_primesLE (mem_filter.1 hq).1)
    · intro q hq
      exact localFactor_le_one b (Nat.prime_of_mem_primesLE (mem_filter.1 hq).1)
        (mem_filter.1 hq).2
  have h2 : ∏ q ∈ (pairDiscriminant b).primeFactors, localFactor b q ≤
      ∏ q ∈ (pairDiscriminant b).primeFactors, ((1 - 1 / (q : ℝ))⁻¹) ^ K := by
    apply prod_le_prod₀
    · intro q hq; exact localFactor_nonneg b (Nat.prime_of_mem_primeFactors hq)
    · intro q hq; exact localFactor_le b (Nat.prime_of_mem_primeFactors hq)
  have h3 : 0 ≤ ∏ q ∈ (pairDiscriminant b).primeFactors, localFactor b q :=
    prod_nonneg fun q hq => localFactor_nonneg b (Nat.prime_of_mem_primeFactors hq)
  have h0 : 0 ≤ ∏ q ∈ (Nat.primesLE z).filter (fun q => ¬ q ∣ pairDiscriminant b),
      localFactor b q :=
    prod_nonneg fun q hq => localFactor_nonneg b (Nat.prime_of_mem_primesLE (mem_filter.1 hq).1)
  calc _ ≤ (∏ q ∈ (pairDiscriminant b).primeFactors, localFactor b q) * 1 :=
        mul_le_mul_of_nonneg_left h1 h3
    _ ≤ _ := by rw [mul_one]; exact h2

theorem inv_one_sub_ge_one {q : ℕ} (hq : 2 ≤ q) : 1 ≤ (1 - 1 / (q : ℝ))⁻¹ := by
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have h0 : 0 < 1 - 1 / (q : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
  rw [one_le_inv₀ h0]
  have : 0 ≤ 1 / (q : ℝ) := by positivity
  linarith

/-- `n / φ(n) ≪ log log n` in the form `∏_{q ∣ n} (1 - 1/q)^{-1} ≤ 3 e^4 (1 + log L)` with
`L = log₂ n + 2`. -/
theorem prod_primeFactors_inv_le {n : ℕ} (hn : n ≠ 0) :
    ∏ q ∈ n.primeFactors, (1 - 1 / (q : ℝ))⁻¹ ≤
      3 * exp 4 * (1 + Real.log (Nat.log 2 n + 2 : ℕ)) := by
  set L := Nat.log 2 n + 2 with hL
  rw [← prod_filter_mul_prod_filter_not n.primeFactors (fun q => q ≤ L)]
  have hge : ∀ q ∈ n.primeFactors, 1 ≤ (1 - 1 / (q : ℝ))⁻¹ :=
    fun q hq => inv_one_sub_ge_one (Nat.prime_of_mem_primeFactors hq).two_le
  -- small primes
  have hsmall : ∏ q ∈ n.primeFactors.filter (fun q => q ≤ L), (1 - 1 / (q : ℝ))⁻¹ ≤
      exp 4 * (1 + Real.log L) := by
    calc _ ≤ ∏ q ∈ Nat.primesLE L, (1 - 1 / (q : ℝ))⁻¹ := by
          apply prod_le_prod_of_subset_of_one_le₀
          · intro q hq
            rw [mem_filter, Nat.mem_primeFactors] at hq
            exact Nat.mem_primesLE.2 ⟨hq.2, hq.1.1⟩
          · intro q hq
            exact le_trans zero_le_one (hge q (mem_filter.1 hq).1)
          · intro q hq _
            exact inv_one_sub_ge_one (Nat.prime_of_mem_primesLE hq).two_le
      _ ≤ _ := Erdos301Density.prod_inv_le L (by omega)
  -- large primes
  set F := n.primeFactors.filter (fun q => ¬ q ≤ L)
  have hLr : (2 : ℝ) ≤ L := by exact_mod_cast (show 2 ≤ L by omega)
  have hfac : ∀ q ∈ F, (1 - 1 / (q : ℝ))⁻¹ ≤ 1 + 1 / (L : ℝ) := by
    intro q hq
    rw [mem_filter] at hq
    have hqL : (L : ℝ) + 1 ≤ q := by exact_mod_cast (show L + 1 ≤ q by omega)
    have h0 : 0 < 1 - 1 / (q : ℝ) := by rw [sub_pos, div_lt_one (by linarith)]; linarith
    rw [inv_le_iff_one_le_mul₀ h0]
    have hq0 : (0 : ℝ) < q := by linarith
    have hL0 : (0 : ℝ) < L := by linarith
    field_simp
    nlinarith
  have hcard : F.card ≤ L := by
    have hprod : ∏ q ∈ F, q ∣ n :=
      dvd_trans (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)) (Nat.prod_primeFactors_dvd n)
    have hpow : 2 ^ F.card ≤ n := by
      calc 2 ^ F.card = ∏ _q ∈ F, 2 := by rw [prod_const]
        _ ≤ ∏ q ∈ F, q := prod_le_prod fun q hq =>
            (Nat.prime_of_mem_primeFactors (mem_filter.1 hq).1).two_le
        _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hprod
    have := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) n
    have h2 : 2 ^ F.card < 2 ^ (Nat.log 2 n).succ := lt_of_le_of_lt hpow this
    have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 h2
    omega
  have hlarge : ∏ q ∈ F, (1 - 1 / (q : ℝ))⁻¹ ≤ 3 := by
    calc _ ≤ ∏ _q ∈ F, (1 + 1 / (L : ℝ)) := by
          apply prod_le_prod₀
          · intro q hq; exact le_trans zero_le_one (hge q (mem_filter.1 hq).1)
          · exact hfac
      _ = (1 + 1 / (L : ℝ)) ^ F.card := prod_const _
      _ ≤ (1 + 1 / (L : ℝ)) ^ L := pow_le_pow_right₀ (by
          have : 0 ≤ 1 / (L : ℝ) := by positivity
          linarith) hcard
      _ ≤ (exp (1 / (L : ℝ))) ^ L := by
          apply pow_le_pow_left₀ (by positivity)
          have := add_one_le_exp (1 / (L : ℝ)); linarith
      _ = exp 1 := by
          rw [← exp_nat_mul]; congr 1; field_simp
      _ ≤ 3 := le_of_lt exp_one_lt_three
  have hs0 : 0 ≤ ∏ q ∈ n.primeFactors.filter (fun q => q ≤ L), (1 - 1 / (q : ℝ))⁻¹ :=
    prod_nonneg fun q hq => le_trans zero_le_one (hge q (mem_filter.1 hq).1)
  calc _ ≤ (exp 4 * (1 + Real.log L)) * 3 := mul_le_mul hsmall hlarge (prod_nonneg fun q hq =>
          le_trans zero_le_one (hge q (mem_filter.1 hq).1)) (by
          have := Real.log_nonneg (show (1 : ℝ) ≤ L by linarith); positivity)
    _ = _ := by ring

/-- `Δ ≤ H^{K^2}` for offsets in `[0, H]`. -/
theorem pairDiscriminant_le {b : Fin K → ℕ} {H : ℝ} (hH : 1 ≤ H)
    (hbH : ∀ j, (b j : ℝ) ≤ H) : (pairDiscriminant b : ℝ) ≤ H ^ (K * K) := by
  unfold pairDiscriminant
  push_cast
  set s := (univ : Finset (Fin K × Fin K)).filter (fun ij => ij.1 < ij.2)
  have hs : s.card ≤ K * K := by
    calc s.card ≤ (univ : Finset (Fin K × Fin K)).card := card_filter_le _ _
      _ = K * K := by simp
  calc ∏ ij ∈ s, ((Int.natAbs ((b ij.2 : ℤ) - b ij.1) : ℕ) : ℝ) ≤ ∏ _ij ∈ s, H := by
        apply prod_le_prod₀
        · intro _ _; positivity
        · intro ij _
          have e : ((Int.natAbs ((b ij.2 : ℤ) - b ij.1) : ℕ) : ℝ) = |(b ij.2 : ℝ) - b ij.1| := by
            rw [Nat.cast_natAbs]; push_cast; rfl
          rw [e, abs_le]
          have h1 := hbH ij.1; have h2 := hbH ij.2
          have h3 : (0 : ℝ) ≤ b ij.1 := by positivity
          have h4 : (0 : ℝ) ≤ b ij.2 := by positivity
          constructor <;> linarith
    _ = H ^ s.card := prod_const _
    _ ≤ H ^ (K * K) := pow_le_pow_right₀ hH hs

theorem one_le_log_three_mul {H : ℝ} (hH : 2 ≤ H) : 1 ≤ Real.log (3 * H) := by
  rw [← Real.log_exp 1]
  apply Real.log_le_log (exp_pos 1)
  have := exp_one_lt_three
  linarith

/-- **Singular series bound.** For `K ≥ 1` there is `C` such that for `H ≥ 2`, distinct offsets
`b_j ≤ H` and `z ≥ Δ`, `0 ≤ 𝔖_z(b) ≤ C (1 + log log (3H))^K`. -/
theorem singular_series_bound (K : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ H : ℝ, 2 ≤ H →
    ∀ b : Fin K → ℕ, Function.Injective b → (∀ j, (b j : ℝ) ≤ H) →
    ∀ z : ℕ, pairDiscriminant b ≤ z →
      0 ≤ partialSingularSeries b z ∧
        partialSingularSeries b z ≤ C * (1 + Real.log (Real.log (3 * H))) ^ K := by
  set c0 : ℝ := 3 * exp 4 * (1 + Real.log (2 * K * K + 2))
  have hc0 : 0 ≤ c0 := by
    have : 0 ≤ Real.log (2 * K * K + 2) := Real.log_nonneg (by nlinarith)
    positivity
  refine ⟨c0 ^ K, pow_nonneg hc0 K, ?_⟩
  intro H hH b hb hbH z hz
  obtain ⟨h0, h1⟩ := partialSingularSeries_le hb hz
  refine ⟨h0, le_trans h1 ?_⟩
  rw [← mul_pow]
  apply pow_le_pow_left₀ (prod_nonneg fun q hq =>
    le_trans zero_le_one (inv_one_sub_ge_one (Nat.prime_of_mem_primeFactors hq).two_le))
  have hΔ := pairDiscriminant_ne_zero hb
  refine le_trans (prod_primeFactors_inv_le hΔ) ?_
  set Δ := pairDiscriminant b
  set ℓ := Real.log (3 * H)
  have hℓ : 1 ≤ ℓ := one_le_log_three_mul hH
  have hlogH : Real.log H ≤ ℓ := Real.log_le_log (by linarith) (by linarith)
  have hlogH0 : 0 ≤ Real.log H := Real.log_nonneg (by linarith)
  -- `log₂ Δ ≤ 2 K^2 log H`
  have hlog2 : (Nat.log 2 Δ : ℝ) * Real.log 2 ≤ (K * K : ℝ) * Real.log H := by
    have hpow : ((2 ^ Nat.log 2 Δ : ℕ) : ℝ) ≤ H ^ (K * K) :=
      le_trans (by exact_mod_cast Nat.pow_log_le_self 2 hΔ) (pairDiscriminant_le (by linarith) hbH)
    have := Real.log_le_log (by positivity) hpow
    rw [Nat.cast_pow, Real.log_pow, Real.log_pow] at this
    push_cast at this
    linarith
  have hl2 : (1 / 2 : ℝ) < Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  have hLle : ((Nat.log 2 Δ + 2 : ℕ) : ℝ) ≤ (2 * K * K + 2) * ℓ := by
    push_cast
    have hK0 : (0 : ℝ) ≤ K * K := by positivity
    have : (Nat.log 2 Δ : ℝ) ≤ 2 * (K * K) * Real.log H := by
      have hn0 : (0 : ℝ) ≤ Nat.log 2 Δ := by positivity
      nlinarith
    nlinarith
  have hLpos : (0 : ℝ) < ((Nat.log 2 Δ + 2 : ℕ) : ℝ) := by positivity
  have hlogL : Real.log ((Nat.log 2 Δ + 2 : ℕ) : ℝ) ≤
      Real.log (2 * K * K + 2) + Real.log ℓ := by
    rw [← Real.log_mul (by positivity) (by linarith)]
    exact Real.log_le_log hLpos hLle
  have hll : 0 ≤ Real.log ℓ := Real.log_nonneg hℓ
  have hlk : 0 ≤ Real.log (2 * K * K + 2) := Real.log_nonneg (by nlinarith)
  have he : (0 : ℝ) ≤ 3 * exp 4 := by positivity
  calc 3 * exp 4 * (1 + Real.log ((Nat.log 2 Δ + 2 : ℕ) : ℝ))
      ≤ 3 * exp 4 * ((1 + Real.log (2 * K * K + 2)) * (1 + Real.log ℓ)) := by
        apply mul_le_mul_of_nonneg_left _ he
        nlinarith
    _ = c0 * (1 + Real.log ℓ) := by ring

end GilbreathPrimeWindowSieve
