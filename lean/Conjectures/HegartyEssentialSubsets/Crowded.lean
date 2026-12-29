import Conjectures.HegartyEssentialSubsets.Count
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Data.Nat.Choose.Bounds

/-!
# The power bound for crowded essential sets

`proof.md`, end of "How many sets can overlap?": from `b! ≤ binom(n + m, m)` and
`m ≤ (k - 1/2) b` one gets `b ≪_k (n + 1)^((2k-1)/(2k+1))` (`crowded_power_bound`).
-/

namespace HegartyEssentialSubsets

open Real

/-- Real form of `b! ≥ (b / e)^b`. -/
theorem pow_le_exp_mul_factorial (b : ℕ) : (b : ℝ) ^ b ≤ exp b * b.factorial := by
  have h := Real.pow_div_factorial_le_exp (x := (b : ℝ)) (Nat.cast_nonneg b) b
  have hf : (0 : ℝ) < b.factorial := by exact_mod_cast Nat.factorial_pos b
  rw [div_le_iff₀ hf] at h
  linarith

/-- `b ≤ e^{1+a} (1 + n/b)^a` from the factorial and binomial inequality. -/
theorem crowded_step {k b m n : ℕ} (hk : 2 ≤ k) (hb : 1 ≤ b) (hm : 2 * m + b ≤ 2 * k * b)
    (hfac : b.factorial ≤ (n + m).choose m) :
    (b : ℝ) ≤ exp (1 + ((2 * k - 1 : ℝ) / 2)) * (1 + (n : ℝ) / b) ^ ((2 * k - 1 : ℝ) / 2) := by
  set a : ℝ := (2 * k - 1 : ℝ) / 2 with ha
  set M := (2 * k - 1) * b / 2 with hM
  have hmM : m ≤ M := by
    rw [hM, Nat.le_div_iff_mul_le (by norm_num)]
    have : (2 * k - 1) * b = 2 * k * b - b := by
      rw [Nat.sub_mul, one_mul]
    omega
  have hMb : b ≤ M := by
    rw [hM, Nat.le_div_iff_mul_le (by norm_num)]
    have : 3 * b ≤ (2 * k - 1) * b := Nat.mul_le_mul_right _ (by omega)
    omega
  have hMa : (M : ℝ) ≤ a * b := by
    have h1 : 2 * M ≤ (2 * k - 1) * b := by
      rw [hM]; exact Nat.mul_div_le _ _
    have h2 : ((2 * M : ℕ) : ℝ) ≤ (((2 * k - 1) * b : ℕ) : ℝ) := by exact_mod_cast h1
    push_cast [Nat.cast_sub (by omega : 1 ≤ 2 * k)] at h2
    rw [ha]; linarith
  -- monotonicity of the binomial coefficient in `m`
  have hchoose : (n + m).choose m ≤ (n + M).choose M := by
    have e1 : (n + m).choose m = (n + m).choose n := Nat.choose_symm_add.symm
    have e2 : (n + M).choose M = (n + M).choose n := Nat.choose_symm_add.symm
    rw [e1, e2]
    exact Nat.choose_le_choose n (by omega)
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hMR : (b : ℝ) ≤ M := by exact_mod_cast hMb
  have hM0 : (0 : ℝ) < M := by linarith
  -- upper bound for the binomial coefficient
  have hC : ((n + M).choose M : ℝ) ≤ exp M * (1 + (n : ℝ) / b) ^ M := by
    have h1 := Nat.choose_le_pow_div (α := ℝ) M (n + M)
    have h2 := pow_le_exp_mul_factorial M
    have hf : (0 : ℝ) < M.factorial := by exact_mod_cast Nat.factorial_pos M
    have h3 : ((n + M : ℕ) : ℝ) ^ M / M.factorial ≤ exp M * ((n + M : ℝ) / M) ^ M := by
      rw [div_le_iff₀ hf, div_pow]
      have hMp : (0 : ℝ) < (M : ℝ) ^ M := by positivity
      have key : ((n + M : ℕ) : ℝ) ^ M = (n + M : ℝ) ^ M / (M : ℝ) ^ M * (M : ℝ) ^ M := by
        push_cast; field_simp
      rw [key]
      calc _ ≤ (n + M : ℝ) ^ M / (M : ℝ) ^ M * (exp M * M.factorial) := by gcongr
        _ = _ := by ring
    have h4 : ((n + M : ℝ) / M) ≤ 1 + (n : ℝ) / b := by
      rw [add_div, div_self hM0.ne']
      have : (n : ℝ) / M ≤ n / b := div_le_div_of_nonneg_left (by positivity) (by linarith) hMR
      linarith
    have h5 : ((n + M : ℝ) / M) ^ M ≤ (1 + (n : ℝ) / b) ^ M :=
      pow_le_pow_left₀ (by positivity) h4 M
    calc ((n + M).choose M : ℝ) ≤ ((n + M : ℕ) : ℝ) ^ M / M.factorial := h1
      _ ≤ exp M * ((n + M : ℝ) / M) ^ M := h3
      _ ≤ exp M * (1 + (n : ℝ) / b) ^ M := by gcongr
  have hz : (1 : ℝ) ≤ 1 + (n : ℝ) / b := by
    have : (0 : ℝ) ≤ n / b := by positivity
    linarith
  -- combine
  have hmain : (b : ℝ) ^ b ≤ (exp (1 + a) * (1 + (n : ℝ) / b) ^ a) ^ b := by
    have h1 := pow_le_exp_mul_factorial b
    have h2 : (b.factorial : ℝ) ≤ ((n + M).choose M : ℝ) := by exact_mod_cast hfac.trans hchoose
    have h3 : exp M * (1 + (n : ℝ) / b) ^ M ≤ exp (a * b) * (1 + (n : ℝ) / b) ^ (a * b) := by
      rw [← Real.rpow_natCast (1 + (n : ℝ) / b) M]
      gcongr
    have h4 : (exp (1 + a) * (1 + (n : ℝ) / b) ^ a) ^ b =
        exp b * (exp (a * b) * (1 + (n : ℝ) / b) ^ (a * b)) := by
      rw [mul_pow, ← Real.exp_nat_mul, ← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      rw [← mul_assoc, ← Real.exp_add]
      congr 2
      ring
    rw [h4]
    calc (b : ℝ) ^ b ≤ exp b * b.factorial := h1
      _ ≤ exp b * ((n + M).choose M : ℝ) := by gcongr
      _ ≤ exp b * (exp M * (1 + (n : ℝ) / b) ^ M) := by gcongr
      _ ≤ _ := by gcongr
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by omega)).1 hmain

/-- **Crowded sets** (`proof.md`).  For fixed `k ≥ 2` there is `K` such that whenever
`2 m + b ≤ 2 k b` and `b! ≤ binom(n + m, m)`, one has `b ≤ K (n + 1)^((2k-1)/(2k+1))`. -/
theorem crowded_power_bound {k : ℕ} (hk : 2 ≤ k) : ∃ K : ℝ, 0 < K ∧
    ∀ b m n : ℕ, 2 * m + b ≤ 2 * k * b → b.factorial ≤ (n + m).choose m →
      (b : ℝ) ≤ K * ((n : ℝ) + 1) ^ ((2 * k - 1 : ℝ) / (2 * k + 1)) := by
  set a : ℝ := (2 * k - 1 : ℝ) / 2 with ha
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have ha0 : 0 < a := by rw [ha]; linarith
  set c := exp (1 + a)
  have hc : 0 < c := exp_pos _
  set K₁ := c * (2 : ℝ) ^ a
  have hK₁ : 0 < K₁ := by positivity
  set K₂ := K₁ ^ (1 + a)⁻¹
  have hK₂ : 0 < K₂ := by positivity
  have hθ : (2 * k - 1 : ℝ) / (2 * k + 1) = a * (1 + a)⁻¹ := by
    have h1a : 1 + a = (2 * k + 1 : ℝ) / 2 := by rw [ha]; ring
    have hpos : (0 : ℝ) < 2 * k + 1 := by linarith
    rw [h1a, ha, inv_div]
    field_simp
  refine ⟨K₁ + K₂, by positivity, fun b m n hm hfac => ?_⟩
  rw [hθ]
  have hpow1 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ (a * (1 + a)⁻¹) :=
    Real.one_le_rpow (by linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]) (by positivity)
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · simp only [Nat.cast_zero]; positivity
  have hstep := crowded_step hk hb hm hfac
  rw [← ha] at hstep
  have hbR : (1 : ℝ) ≤ b := by exact_mod_cast hb
  have hb0 : (0 : ℝ) < b := by linarith
  by_cases hnb : (n : ℝ) < b
  · -- few targets: `b` is bounded
    have hz : 1 + (n : ℝ) / b ≤ 2 := by
      have := (div_lt_one hb0).2 hnb
      linarith
    have h1 : (b : ℝ) ≤ K₁ := by
      calc (b : ℝ) ≤ c * (1 + (n : ℝ) / b) ^ a := hstep
        _ ≤ c * (2 : ℝ) ^ a := by gcongr
    nlinarith [hK₂]
  · push Not at hnb
    have hn0 : (0 : ℝ) < n := by linarith
    have hz : 1 + (n : ℝ) / b ≤ 2 * n / b := by
      rw [show (2 : ℝ) * n / b = n / b + n / b by ring]
      have : (1 : ℝ) ≤ n / b := (one_le_div hb0).2 hnb
      linarith
    have h1 : (b : ℝ) ≤ c * ((2 * n : ℝ) ^ a / (b : ℝ) ^ a) := by
      calc (b : ℝ) ≤ c * (1 + (n : ℝ) / b) ^ a := hstep
        _ ≤ c * (2 * n / b) ^ a := by gcongr
        _ = _ := by rw [Real.div_rpow (by positivity) hb0.le]
    have hba : (0 : ℝ) < (b : ℝ) ^ a := by positivity
    have h2 : (b : ℝ) ^ (1 + a) ≤ K₁ * (n : ℝ) ^ a := by
      rw [Real.rpow_add hb0, Real.rpow_one]
      have h1' : (b : ℝ) * (b : ℝ) ^ a ≤ c * (2 * n : ℝ) ^ a := by
        rw [mul_div_assoc'] at h1
        exact (le_div_iff₀ hba).1 h1
      calc (b : ℝ) * (b : ℝ) ^ a ≤ c * (2 * n : ℝ) ^ a := h1'
        _ = K₁ * (n : ℝ) ^ a := by rw [Real.mul_rpow (by norm_num) hn0.le]; ring
    have h3 : (b : ℝ) ≤ K₂ * (n : ℝ) ^ (a * (1 + a)⁻¹) := by
      have h1a : (0 : ℝ) < 1 + a := by linarith
      have := Real.rpow_le_rpow (by positivity) h2 (inv_nonneg.2 h1a.le)
      rw [Real.rpow_rpow_inv hb0.le h1a.ne', Real.mul_rpow hK₁.le (by positivity),
        ← Real.rpow_mul hn0.le] at this
      exact this
    have h4 : (n : ℝ) ^ (a * (1 + a)⁻¹) ≤ ((n : ℝ) + 1) ^ (a * (1 + a)⁻¹) :=
      Real.rpow_le_rpow hn0.le (by linarith) (by positivity)
    nlinarith [hK₁]

theorem one_le_of_orderAtMost {A : Set ℕ} {h : ℕ} (hA : OrderAtMost A h) : 1 ≤ h := by
  obtain ⟨N, hN⟩ := hA
  obtain ⟨s, hs, -, hsum⟩ := hN (N + 1) (by omega)
  rcases Nat.eq_zero_or_pos h with rfl | hpos
  · rw [Multiset.card_eq_zero] at hs
    subst hs
    simp at hsum
  · exact hpos

/-- **Upper estimate, finite form with the crowded power bound** (`proof.md`).  For fixed
`k ≥ 2` there is `K` such that for every `A` with `h A` cofinite and every finite family `F`
of essential sets of size at most `k`, all but `k + K h^((2k-1)/(2k+1))` members of `F`
form a pairwise disjoint subfamily `R` with distinct witness primes `q Y > k` and
`∑_{Y ∈ R} D_k(q Y) ≤ h - 1`. -/
theorem essential_family_bound_power {k : ℕ} (hk : 2 ≤ k) : ∃ K : ℝ, 0 < K ∧
    ∀ (A : Set ℕ) (h : ℕ), OrderAtMost A h → ∀ F : Finset (Finset ℕ),
      (∀ Y ∈ F, IsEssential A Y ∧ Y.card ≤ k) →
      ∃ (R : Finset (Finset ℕ)) (q : Finset ℕ → ℕ),
        (F.card : ℝ) ≤ k + K * (h : ℝ) ^ ((2 * k - 1 : ℝ) / (2 * k + 1)) + R.card ∧
        R ⊆ F ∧ (↑R : Set (Finset ℕ)).PairwiseDisjoint id ∧
        (∀ Y ∈ R, (q Y).Prime ∧ k < q Y) ∧ Set.InjOn q R ∧
        ∑ Y ∈ R, minDiam k (q Y) ≤ h - 1 := by
  obtain ⟨K, hK, hKb⟩ := crowded_power_bound hk
  refine ⟨K, hK, fun A h hA F hF => ?_⟩
  obtain ⟨C, R, q, hcard, -, hRF, hov, hfac, hdisj, hprime, hinj, hsum⟩ :=
    essential_family_bound hA F hF
  refine ⟨R, q, ?_, hRF, hdisj, hprime, hinj, hsum⟩
  have h1 := one_le_of_orderAtMost hA
  have hb := hKb C.card (C.biUnion id).card (h - 1) hov hfac
  have hcast : ((h - 1 : ℕ) : ℝ) + 1 = h := by
    rw [Nat.cast_sub h1]; push_cast; ring
  rw [hcast] at hb
  have : (F.card : ℝ) ≤ C.card + R.card + k := by exact_mod_cast hcard
  linarith

end HegartyEssentialSubsets
