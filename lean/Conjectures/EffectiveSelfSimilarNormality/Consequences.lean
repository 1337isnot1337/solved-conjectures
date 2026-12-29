import Conjectures.EffectiveSelfSimilarNormality.Joint

/-!
# The double logarithmic rate and the power saving
-/

open MeasureTheory Filter Topology Finset
open PisotRajchmanNormality

namespace EffectiveSelfSimilarNormality

variable {m : ℕ} {μ : Measure ℝ} {p r t : Fin m → ℝ}

/-- The joint discrepancy is `O((log log N) ^ (-σ/8))` for almost every `x`. -/
theorem joint_discrepancy_loglog (h : IsSelfSimilar μ p r t) [NullSingletonClass μ] {σ : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hμ : IntervalMass μ σ) {ι : Type*} [Fintype ι] [Nonempty ι]
    {b : ι → ℕ} (hbi : Function.Injective b) (hb : ∀ i, 2 ≤ b i) (hr : ∀ i, Incommensurable r (b i))
    {f : ι → ℝ → ℝ} {α : ι → ℝ} (hα : ∀ i, 0 < α i) (hf : ∀ i, HolderC1 (α i) (f i) μ.support)
    (hf' : ∀ i, ∀ᵐ x ∂μ, deriv (f i) x ≠ 0) :
    ∀ᵐ x ∂μ, ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      disc (fun n i => (b i : ℝ) ^ n * f i x) N ≤ C * Real.log (Real.log N) ^ (-(σ / 8)) := by
  choose B v hB2 hB hv hbB using fun i => exists_notPower (hb i)
  obtain ⟨c₀, hc₀, H⟩ := joint_discrepancy h hσ0 hσ1 hμ hbi hB2 hB hv hbB hr hα hf hf'
  filter_upwards [H c₀ hc₀ le_rfl] with x ⟨C, hC⟩
  refine ⟨max C 0 * (c₀ / 2) ^ (-(σ / 8)), ?_⟩
  filter_upwards [hC, eventually_all.2 fun i => eventually_loglog_le_rate hc₀ σ (B i) (lens (B i) r),
    eventually_le_loglog 1] with N h1 h2 h3
  refine h1.trans ?_
  rw [mul_assoc, ← Real.mul_rpow (by positivity) (by linarith)]
  have h4 : 0 < c₀ / 2 * Real.log (Real.log N) := by positivity
  obtain ⟨i, hi⟩ := ciInf_mem fun j => rate c₀ σ (B j) (lens (B j) r) N
  have h5 : c₀ / 2 * Real.log (Real.log N) ≤ ((⨅ j, rate c₀ σ (B j) (lens (B j) r) N : ℕ) : ℝ) := by
    rw [← hi]; exact h2 i
  refine mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_nonpos h4 h5 (by linarith))
    (by positivity) (le_max_right _ _)

/-- Condition (3): for some `D > 0` and all large `q` some `q a i` has distance at least
`exp (-q ^ D)` to the nearest integer. Here `a i = -log_B |r i|`. -/
def PowerCondition (r : Fin m → ℝ) (B : ℕ) : Prop :=
  ∃ D : ℝ, 0 < D ∧ ∀ᶠ q : ℕ in atTop, ∃ i, Real.exp (-(q : ℝ) ^ D) ≤ nrm (q * lens B r i)

/-- Under condition (3) the rate function exceeds a power of `N`. -/
theorem exists_rpow_le_rate {σ : ℝ} (hσ0 : 0 < σ) {B : ℕ} (hB2 : 2 ≤ B)
    (hirr : ∃ i, Irrational (lens B r i)) (hP : PowerCondition r B) :
    ∃ γ : ℝ, 0 < γ ∧ ∀ c₀ : ℝ, ∀ᶠ N : ℕ in atTop, (N : ℝ) ^ γ ≤ 2 * rate c₀ σ B (lens B r) N := by
  obtain ⟨D, hD, hq⟩ := hP
  obtain ⟨q₀, hq₀⟩ := eventually_atTop.1 hq
  obtain ⟨i₁, hi₁⟩ := hirr
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (by omega : 0 < B)
  have hlB : 0 < Real.log B := Real.log_pos (by exact_mod_cast (by omega : 1 < B))
  set γ := min (σ / 1000) (1 / (8 * D)) with hγ
  have hγ0 : 0 < γ := lt_min (by positivity) (by positivity)
  have hγD : γ * D ≤ 1 / 8 := by
    calc γ * D ≤ 1 / (8 * D) * D := by gcongr; exact min_le_right _ _
      _ = 1 / 8 := by field_simp
  refine ⟨γ, hγ0, fun c₀ => ?_⟩
  have hsmall : ∀ᶠ N : ℕ in atTop, ∀ q ∈ range q₀, q ∉ closeSet B (lens B r) N := by
    rw [Filter.eventually_all_finset]
    intro q _
    rcases Nat.eq_zero_or_pos q with rfl | hq
    · exact Eventually.of_forall fun N h => absurd h.1 (by norm_num)
    have h0 : 0 < nrm (q * lens B r i₁) := by
      refine (nrm_nonneg _).lt_of_ne fun h => ?_
      have h1 : (q : ℝ) * lens B r i₁ = round ((q : ℝ) * lens B r i₁) := by
        have := abs_eq_zero.1 h.symm; linarith
      exact (hi₁.natCast_mul hq.ne').ne_int _ h1
    have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
    filter_upwards [eventually_pow_mul_exp_le 0 (c := Real.log B) (s := 1 / 4) hlB (by norm_num)
      (div_pos h0 hq0)] with N hN hc
    have h2 := hc.2 i₁
    rw [Real.rpow_zero, one_mul, le_div_iff₀ hq0] at hN
    rw [Real.rpow_def_of_pos hB0] at h2
    have e : Real.log B * -(N : ℝ) ^ (1 / 4 : ℝ) = -Real.log B * (N : ℝ) ^ (1 / 4 : ℝ) := by ring
    rw [e] at h2; linarith
  filter_upwards [hsmall, eventually_le_rpow hγ0 1, eventually_ge_atTop 1,
    eventually_pow_mul_exp_le γ (c := Real.log B / 2) (s := 1 / 4) (by positivity) (by norm_num) one_pos,
    eventually_le_rpow (by norm_num : (0 : ℝ) < 1 / 8) (2 / Real.log B)] with N h1 h2 hN h3 h4
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  -- no small denominator is close
  have hfar : ∀ q : ℕ, (q : ℝ) ≤ (N : ℝ) ^ γ → q ∉ closeSet B (lens B r) N := by
    intro q hqN hc
    rcases lt_or_ge q q₀ with hqq | hqq
    · exact h1 q (mem_range.2 hqq) hc
    obtain ⟨i, hi⟩ := hq₀ q hqq
    have h5 := hc.2 i
    have h6 : (q : ℝ) ^ D ≤ (N : ℝ) ^ (1 / 8 : ℝ) := by
      calc (q : ℝ) ^ D ≤ ((N : ℝ) ^ γ) ^ D := by gcongr
        _ = (N : ℝ) ^ (γ * D) := (Real.rpow_mul hN0.le _ _).symm
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hN1 hγD
    have h7 : (N : ℝ) ^ (1 / 8 : ℝ) ≤ Real.log B / 2 * (N : ℝ) ^ (1 / 4 : ℝ) := by
      have e : (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) ^ (1 / 8 : ℝ) * (N : ℝ) ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_add hN0]; norm_num
      have h8 : 0 < (N : ℝ) ^ (1 / 8 : ℝ) := by positivity
      rw [div_le_iff₀ hlB] at h4
      rw [e]; nlinarith
    have h8 : (q : ℝ) * (B : ℝ) ^ (-(N : ℝ) ^ (1 / 4 : ℝ)) ≤ Real.exp (-(q : ℝ) ^ D) := by
      calc _ ≤ (N : ℝ) ^ γ * (B : ℝ) ^ (-(N : ℝ) ^ (1 / 4 : ℝ)) := by gcongr
        _ = (N : ℝ) ^ γ * Real.exp (-(Real.log B / 2) * (N : ℝ) ^ (1 / 4 : ℝ))
            * Real.exp (-(Real.log B / 2) * (N : ℝ) ^ (1 / 4 : ℝ)) := by
            rw [mul_assoc, ← Real.exp_add, Real.rpow_def_of_pos hB0]; congr 2; ring
        _ ≤ 1 * Real.exp (-(Real.log B / 2) * (N : ℝ) ^ (1 / 4 : ℝ)) := by gcongr
        _ ≤ _ := by rw [one_mul, Real.exp_le_exp]; linarith
    linarith
  set q₁ := ⌊(N : ℝ) ^ γ⌋₊ with hq₁
  have h5 : q₁ < qStar B (lens B r) N := by
    by_contra hcon
    push Not at hcon
    refine hfar _ (le_trans ?_ (Nat.floor_le (by positivity))) (qStar_mem hB2 (lens B r) N)
    exact_mod_cast hcon
  have h6 : q₁ ≤ ⌊(N : ℝ) ^ (σ / 1000)⌋₊ := Nat.floor_le_floor
    (Real.rpow_le_rpow_of_exponent_le hN1 (min_le_left _ _))
  have h7 : q₁ ≤ rate c₀ σ B (lens B r) N :=
    (le_min h6 (by omega)).trans (le_max_right _ _)
  have h8 : (1 : ℝ) ≤ q₁ := by exact_mod_cast (Nat.one_le_floor_iff _).2 h2
  have h9 : (N : ℝ) ^ γ < q₁ + 1 := Nat.lt_floor_add_one _
  have h10 : (q₁ : ℝ) ≤ rate c₀ σ B (lens B r) N := by exact_mod_cast h7
  linarith

/-- **Power saving.** If condition (3) holds for the primitive root `B i` of every base, then the
joint discrepancy is `O(N ^ (-δ))` for some `δ > 0` and almost every `x`. The exponent does not
depend on `x`. -/
theorem joint_discrepancy_power (h : IsSelfSimilar μ p r t) [NullSingletonClass μ]
    {ι : Type*} [Fintype ι] [Nonempty ι]
    {b B v : ι → ℕ} (hbi : Function.Injective b) (hB2 : ∀ i, 2 ≤ B i) (hB : ∀ i, NotPower (B i))
    (hv : ∀ i, 1 ≤ v i) (hb : ∀ i, b i = B i ^ v i) (hr : ∀ i, Incommensurable r (b i))
    (hP : ∀ i, PowerCondition r (B i))
    {f : ι → ℝ → ℝ} {α : ι → ℝ} (hα : ∀ i, 0 < α i) (hf : ∀ i, HolderC1 (α i) (f i) μ.support)
    (hf' : ∀ i, ∀ᵐ x ∂μ, deriv (f i) x ≠ 0) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᵐ x ∂μ, ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      disc (fun n i => (b i : ℝ) ^ n * f i x) N ≤ C * (N : ℝ) ^ (-δ) := by
  obtain ⟨σ, hσ0, hσ1, hμ⟩ := exists_intervalMass h
  choose γ hγ0 hγ using fun i => exists_rpow_le_rate hσ0 (hB2 i)
    ((hb i ▸ hr i : Incommensurable r (B i ^ v i)).lens (hv i)) (hP i)
  obtain ⟨j, hj⟩ := Finite.exists_min γ
  obtain ⟨c₀, hc₀, H⟩ := joint_discrepancy h hσ0 hσ1 hμ hbi hB2 hB hv hb hr hα hf hf'
  refine ⟨γ j * (σ / 8), mul_pos (hγ0 j) (by positivity), ?_⟩
  filter_upwards [H c₀ hc₀ le_rfl] with x ⟨C, hC⟩
  refine ⟨max C 0 * (1 / 2) ^ (-(σ / 8)), ?_⟩
  filter_upwards [hC, eventually_all.2 fun i => hγ i c₀, eventually_ge_atTop 1] with N h1 h2 hN
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN0 : (0 : ℝ) < N := by linarith
  refine h1.trans ?_
  obtain ⟨i, hi⟩ := ciInf_mem fun j => rate c₀ σ (B j) (lens (B j) r) N
  have h5 : 1 / 2 * (N : ℝ) ^ γ j ≤ ((⨅ j, rate c₀ σ (B j) (lens (B j) r) N : ℕ) : ℝ) := by
    rw [← hi]
    have h6 : (N : ℝ) ^ γ j ≤ (N : ℝ) ^ γ i := Real.rpow_le_rpow_of_exponent_le hN1 (hj i)
    linarith [h2 i]
  rw [mul_assoc, ← mul_neg, Real.rpow_mul hN0.le, ← Real.mul_rpow (by norm_num) (by positivity)]
  refine mul_le_mul (le_max_left _ _) (Real.rpow_le_rpow_of_nonpos (by positivity) h5 (by linarith))
    (by positivity) (le_max_right _ _)

end EffectiveSelfSimilarNormality
