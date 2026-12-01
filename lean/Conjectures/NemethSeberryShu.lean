import Conjectures.NemethSeberryShuNearFullCountingPrefactor
import Conjectures.NemethSeberryShuPairingGeometricSeries
import Conjectures.NemethSeberryShuRookComparison
import Conjectures.NemethSeberryShuRookUniformEstimate

/-! The Németh–Seberry–Shu disproof and quadratic lower bound from near-full rows. -/

open Filter Finset

namespace NemethSeberryShu

/-- The finite rook expansion gives the uniform inverse-prime approximation
on the near-full row interval. -/
theorem nearFull_permanentDeterminant_rate : NearFullPermanentDeterminantRate := by
  obtain ⟨C, hC, happrox⟩ := normalized_permanent_sub_pairing_tsum_le
  refine ⟨C + 1, by positivity, 3, fun q hq S hS => ?_⟩
  let B := centeredCirculant S
  have hqpos : (0 : ℝ) < q.val := by exact_mod_cast q.property.pos
  have hcard : 0 < Fintype.card (ZMod q.val) := by rw [ZMod.card]; exact q.property.pos
  have hSnonempty : S.Nonempty := by
    apply card_pos.mp
    by_contra! hc
    have hz : S.card = 0 := by omega
    have hρ := (nearFullRowDensity q.property.pos hS).1
    norm_num [hz] at hρ
  have hentry (i j : ZMod q.val) : |B i j| ≤ (Fintype.card (ZMod q.val) : ℝ)⁻¹ := by
    simpa only [ZMod.card, B] using nearFull_circulant_entry_bound S hS i j
  obtain ⟨hrow, hcol⟩ := nearFull_circulant_absolute_sums S hS
  obtain ⟨hr0, hc0⟩ := centeredCirculant_sum_eq_zero S hSnonempty
  have : Fact q.val.Prime := ⟨q.property⟩
  have hsum := hasSum_pairingRookCoefficient hq hSnonempty
    (fun l => (nearFull_centeredFourier_bound S hS l).trans_lt (by norm_num))
  have htsum : (∑' m, pairingRookCoefficient B m) =
      Real.exp (logDeterminantCorrection S) := hsum.tsum_eq
  have he := happrox B hcard hrow
    (fun m hm => abs_rookCoefficient_sub_pairing_le B m hcard hm hentry hrow hcol hr0 hc0)
    (fun m => abs_pairingRookCoefficient_le B m hcard hentry hrow hcol)
  rw [htsum] at he
  have he' : |((q.val : ℝ) ^ q.val * (normalizedCirculant S).permanent) /
      (q.val.factorial : ℝ) - Real.exp (logDeterminantCorrection S)| ≤ C / q.val := by
    simpa only [B, ZMod.card, centeredCirculant, sub_add_cancel] using he
  exact he'.trans (div_le_div_of_nonneg_right (by linarith) hqpos.le)

/-- Every near-full row sum has a family with linearly many distinct permanents. -/
theorem nearFull_permanent_families :
    ∃ W : ℕ, 0 < W ∧ ∃ N : ℕ, ∀ q : Nat.Primes, N ≤ q.val →
      ∀ k : nearFullRowSums q.val, ∃ U : Fin (q.val / W) → Finset (ZMod q.val),
        (∀ j, (U j).card = k.val) ∧
          Function.Injective (fun j => (binaryCirculant (U j)).permanent) :=
  nearFull_permanent_families_of_rate
    (nearFullLogPermanentDeterminantRate_of_prefactor nearFull_permanentDeterminant_rate)

/-- There are at least a constant times the number of near-full row sums
times the prime order many distinct binary circulant permanent values. -/
theorem nearFull_permanent_count :
    ∃ W : ℕ, 0 < W ∧ ∃ N : ℕ, ∀ q : Nat.Primes, N ≤ q.val →
      (q.val / W) * (nearFullRowSums q.val).card ≤ primePermanentCount q :=
  nearFull_permanent_count_of_rate
    (nearFullLogPermanentDeterminantRate_of_prefactor nearFull_permanentDeterminant_rate)

/-- The quadratic refinement for the number of distinct permanent values. -/
theorem quadratic_lower_bound :
    ∃ c > (0 : ℝ), ∃ N : ℕ, ∀ q : Nat.Primes, N ≤ q.val →
      c * (q.val : ℝ) ^ 2 ≤ (primePermanentCount q : ℝ) :=
  quadratic_lower_bound_of_nearFull_rate
    (nearFullLogPermanentDeterminantRate_of_prefactor nearFull_permanentDeterminant_rate)

/-- The permanent count eventually dominates every fixed multiple of the prime order. -/
theorem eventually_superlinear :
    ∀ B : ℕ, ∃ N : ℕ, ∀ q : Nat.Primes, N ≤ q.val →
      B * q.val < primePermanentCount q :=
  eventually_superlinear_of_nearFull_rate
    (nearFullLogPermanentDeterminantRate_of_prefactor nearFull_permanentDeterminant_rate)

/-- The ratio of the permanent count to the prime order tends to infinity along the primes. -/
theorem tendsto_permanentCount_div_prime :
    Tendsto (fun q : Nat.Primes => (primePermanentCount q : ℝ) / q.val)
      (comap (fun q : Nat.Primes => q.val) atTop) atTop := by
  apply tendsto_atTop.mpr
  intro b
  obtain ⟨B, hB⟩ := exists_nat_ge b
  obtain ⟨N, hN⟩ := eventually_superlinear B
  have hafter : ∀ᶠ q : Nat.Primes in comap (fun q : Nat.Primes => q.val) atTop, N ≤ q.val :=
    (eventually_ge_atTop N).comap (fun q : Nat.Primes => q.val)
  filter_upwards [hafter] with q hq
  have hqpos : (0 : ℝ) < q.val := by exact_mod_cast q.property.pos
  have hl : ((B : ℝ) * q.val) ≤ (primePermanentCount q : ℝ) := by
    exact_mod_cast (hN q hq).le
  exact hB.trans ((le_div_iff₀ hqpos).mpr hl)

/-- The 1979 conjecture of an eventual linear bound is false. -/
theorem no_eventual_linear_bound :
    ¬ ∃ B N : ℕ, ∀ q : Nat.Primes, N ≤ q.val → primePermanentCount q ≤ B * q.val :=
  no_eventual_linear_bound_of_nearFull_rate
    (nearFullLogPermanentDeterminantRate_of_prefactor nearFull_permanentDeterminant_rate)

end NemethSeberryShu
