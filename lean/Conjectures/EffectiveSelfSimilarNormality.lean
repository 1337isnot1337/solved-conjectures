import Conjectures.EffectiveSelfSimilarNormality.Example
import Conjectures.EffectiveSelfSimilarNormality.NoRate
import Conjectures.EffectiveSelfSimilarNormality.Observables

/-!
# A discrepancy rate for all incommensurable self-similar systems

`μ` is a self-similar probability on the line without atoms: `μ = ∑ p j • (x ↦ r j x + t j)_* μ` with
`p j > 0`, `∑ p j = 1` and `0 < |r j| < 1`. The base `b ≥ 2` is an integer for which some
`log |r j| / log b` is irrational. The number `0 < σ ≤ 1` is any exponent with
`μ [x, y] ≤ C (y - x) ^ σ` for all intervals; such an exponent always exists (`exists_intervalMass`).

* `discrepancy_rate`: for almost every `x` the discrepancy of `(b ^ n x)` is
  `O((log log N) ^ (-σ/8))`. No separation condition is assumed.
* `discrepancy_rate_Q`: the sharper form with the rate function `Q_b(N)`.
* `discrepancy_power`: a power of `N` under the condition `PowerCondition` on the logarithms.
* `joint_discrepancy`, `joint_discrepancy_loglog`, `joint_discrepancy_power` (imported): the same for
  finitely many distinct bases with changes of coordinates of class `C^{1,α}`.
* `continuous_rate`, `continuous_rate_loglog`, `bounded_variation_rate`: the resulting bounds for
  test functions.
* `no_uniform_rate`: no rate for continuous functions is independent of the function.
* `example_power_rate` (imported): the example `x ↦ 2x/3`, `x ↦ 1 - x/2`.
-/

open MeasureTheory Filter Topology Finset
open PisotRajchmanNormality

namespace EffectiveSelfSimilarNormality

variable {m : ℕ} {μ : Measure ℝ} {p r t : Fin m → ℝ}

/-- The walk with a step of length zero, as in the written proof, satisfies the hypothesis `Table` of
`walk_lemma_one` and `walk_lemma_two`. -/
lemma table_still (a : Fin m → ℝ) :
    Table (Fin.cons 0 a : Fin (m + 1) → ℝ) a
      (Fin.cons 0 fun k j => if k = j then 1 else 0 : Fin (m + 1) → Fin m → ℕ) where
  sum_le := fun k => by refine Fin.cases ?_ (fun k => ?_) k <;> simp
  eq := fun k => by refine Fin.cases ?_ (fun k => ?_) k <;> simp
  pair := fun j => ⟨0, j.succ, fun i => by simp [eq_comm]⟩

/-- The identity is of class `C^{1,1}`. -/
lemma holderC1_id (S : Set ℝ) : HolderC1 1 (fun x => x) S :=
  ⟨Set.univ, isOpen_univ, Set.subset_univ S, fun _ _ => differentiableAt_id, 0, fun x _ y _ => by
    simp⟩

/-- **The discrepancy bound with the rate function.** Here `b = B ^ v`, where `B` is not a perfect
power, and `Q_b(N) = rate c₀ σ B (lens B r) N` for any sufficiently small `c₀ > 0`. -/
theorem discrepancy_rate_Q (h : IsSelfSimilar μ p r t) [NullSingletonClass μ] {σ : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hμ : IntervalMass μ σ) {b B v : ℕ} (hB2 : 2 ≤ B) (hB : NotPower B)
    (hv : 1 ≤ v) (hb : b = B ^ v) (hr : Incommensurable r b) :
    ∃ c₁ > 0, ∀ c₀, 0 < c₀ → c₀ ≤ c₁ → ∀ᵐ x ∂μ, ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      disc₁ (fun n => (b : ℝ) ^ n * x) N ≤ C * (rate c₀ σ B (lens B r) N : ℝ) ^ (-(σ / 8)) := by
  obtain ⟨c₁, hc₁, H⟩ := joint_discrepancy h hσ0 hσ1 hμ (ι := Unit) (b := fun _ => b) (B := fun _ => B)
    (v := fun _ => v) (Function.injective_of_subsingleton _) (fun _ => hB2) (fun _ => hB) (fun _ => hv)
    (fun _ => hb) (fun _ => hr) (f := fun _ x => x) (α := fun _ => 1) (fun _ => one_pos)
    (fun _ => holderC1_id _) (fun _ => ae_of_all _ fun x => by simp)
  refine ⟨c₁, hc₁, fun c₀ h1 h2 => ?_⟩
  filter_upwards [H c₀ h1 h2] with x ⟨C, hC⟩
  refine ⟨C, ?_⟩
  filter_upwards [hC] with N hN
  rw [disc₁_eq]
  rwa [ciInf_const] at hN

/-- **The rate of equidistribution (Problem 4.1).** If some `log |r j| / log b` is irrational, then
for almost every `x` the discrepancy of the points `b ^ n x` modulo one is
`O((log log N) ^ (-σ/8))`. -/
theorem discrepancy_rate (h : IsSelfSimilar μ p r t) [NullSingletonClass μ] {σ : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hμ : IntervalMass μ σ) {b : ℕ} (hb : 2 ≤ b)
    (hr : Incommensurable r b) :
    ∀ᵐ x ∂μ, ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      disc₁ (fun n => (b : ℝ) ^ n * x) N ≤ C * Real.log (Real.log N) ^ (-(σ / 8)) := by
  have H := joint_discrepancy_loglog h hσ0 hσ1 hμ (ι := Unit) (b := fun _ => b)
    (Function.injective_of_subsingleton _) (fun _ => hb) (fun _ => hr) (f := fun _ x => x)
    (α := fun _ => 1) (fun _ => one_pos) (fun _ => holderC1_id _)
    (fun _ => ae_of_all _ fun x => by simp)
  filter_upwards [H] with x ⟨C, hC⟩
  refine ⟨C, ?_⟩
  filter_upwards [hC] with N hN
  rwa [disc₁_eq]

/-- Every self-similar probability without atoms has a rate `(log log N) ^ (-κ)` with some `κ > 0`
that serves all bases satisfying the hypothesis. -/
theorem exists_discrepancy_rate (h : IsSelfSimilar μ p r t) [NullSingletonClass μ] :
    ∃ κ : ℝ, 0 < κ ∧ ∀ b : ℕ, 2 ≤ b → Incommensurable r b → ∀ᵐ x ∂μ, ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      disc₁ (fun n => (b : ℝ) ^ n * x) N ≤ C * Real.log (Real.log N) ^ (-κ) := by
  obtain ⟨σ, hσ0, hσ1, hμ⟩ := exists_intervalMass h
  exact ⟨σ / 8, by positivity, fun b hb hr => discrepancy_rate h hσ0 hσ1 hμ hb hr⟩

/-- **Power saving for one base**, under condition (3) for the primitive root `B` of the base. -/
theorem discrepancy_power (h : IsSelfSimilar μ p r t) [NullSingletonClass μ] {b B v : ℕ}
    (hB2 : 2 ≤ B) (hB : NotPower B) (hv : 1 ≤ v) (hb : b = B ^ v) (hr : Incommensurable r b)
    (hP : PowerCondition r B) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᵐ x ∂μ, ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      disc₁ (fun n => (b : ℝ) ^ n * x) N ≤ C * (N : ℝ) ^ (-δ) := by
  obtain ⟨δ, hδ, H⟩ := joint_discrepancy_power h (ι := Unit) (b := fun _ => b) (B := fun _ => B)
    (v := fun _ => v) (Function.injective_of_subsingleton _) (fun _ => hB2) (fun _ => hB) (fun _ => hv)
    (fun _ => hb) (fun _ => hr) (fun _ => hP) (f := fun _ x => x) (α := fun _ => 1)
    (fun _ => one_pos) (fun _ => holderC1_id _) (fun _ => ae_of_all _ fun x => by simp)
  refine ⟨δ, hδ, ?_⟩
  filter_upwards [H] with x ⟨C, hC⟩
  refine ⟨C, ?_⟩
  filter_upwards [hC] with N hN
  rwa [disc₁_eq]

/-- **Continuous test functions.** With `Q = Q_b(N)` and `k = max 1 ⌊Q ^ (σ/16)⌋` the error is at most
`2 ω_f(1/k) + C ‖f‖ Q ^ (-σ/16)`. The null set, the constant `C` and the range of `N` do not depend
on `f`. -/
theorem continuous_rate {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (h : IsSelfSimilar μ p r t) [NullSingletonClass μ] {σ : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hμ : IntervalMass μ σ) {b B v : ℕ} (hB2 : 2 ≤ B) (hB : NotPower B)
    (hv : 1 ≤ v) (hb : b = B ^ v) (hr : Incommensurable r b) :
    ∃ c₁ > 0, ∀ c₀, 0 < c₀ → c₀ ≤ c₁ → ∀ᵐ x ∂μ, ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      ∀ f : C(UnitAddCircle, E),
        ‖(N : ℝ)⁻¹ • ∑ n ∈ range N, f (((b : ℝ) ^ n * x : ℝ) : UnitAddCircle) - ∫ z, f z‖
          ≤ 2 * modulus f (1 / (max 1 ⌊(rate c₀ σ B (lens B r) N : ℝ) ^ (σ / 16)⌋₊ : ℕ))
            + C * ‖f‖ * (rate c₀ σ B (lens B r) N : ℝ) ^ (-(σ / 16)) := by
  obtain ⟨c₁, hc₁, H⟩ := discrepancy_rate_Q h hσ0 hσ1 hμ hB2 hB hv hb hr
  refine ⟨c₁, hc₁, fun c₀ h1 h2 => ?_⟩
  filter_upwards [H c₀ h1 h2] with x ⟨C, hC⟩
  refine ⟨max C 0 + 2, ?_⟩
  filter_upwards [hC, eventually_rate_le c₀ hσ0 B (lens B r),
    (tendsto_rate h1 σ B (lens B r)).eventually_ge_atTop 1, eventually_ge_atTop 1] with N hN hQN hQ hN1 f
  have hQ1 : (1 : ℝ) ≤ (rate c₀ σ B (lens B r) N : ℝ) := by exact_mod_cast hQ
  set Q : ℝ := (rate c₀ σ B (lens B r) N : ℝ)
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  have hN0 : (0 : ℝ) < N := by linarith
  set k := max 1 ⌊Q ^ (σ / 16)⌋₊
  have hk : (k : ℝ) ≤ Q ^ (σ / 16) := by
    simp only [k]; rw [Nat.cast_max]
    exact max_le (by rw [Nat.cast_one]; exact Real.one_le_rpow hQ1 (by positivity))
      (Nat.floor_le (by positivity))
  refine (continuous_error_le f (fun n => (b : ℝ) ^ n * x) hN1
    (le_max_left 1 ⌊Q ^ (σ / 16)⌋₊)).trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  have h3 : k * ‖f‖ * disc₁ (fun n => (b : ℝ) ^ n * x) N ≤ max C 0 * ‖f‖ * Q ^ (-(σ / 16)) := by
    calc _ ≤ Q ^ (σ / 16) * ‖f‖ * (max C 0 * Q ^ (-(σ / 8))) := by
          gcongr
          · exact disc₁_nonneg _ _
          · exact hN.trans (by gcongr; exact le_max_left _ _)
      _ = max C 0 * ‖f‖ * (Q ^ (σ / 16) * Q ^ (-(σ / 8))) := by ring
      _ = _ := by rw [← Real.rpow_add hQ0]; congr 2; ring
  have h4 : 2 * ‖f‖ / N ≤ 2 * ‖f‖ * Q ^ (-(σ / 16)) := by
    rw [div_eq_mul_inv]
    gcongr
    rw [Real.rpow_neg hQ0.le]
    refine inv_anti₀ (by positivity) ?_
    calc Q ^ (σ / 16) ≤ Q := Real.rpow_le_self_of_one_le hQ1 (by linarith)
      _ ≤ (N : ℝ) ^ (σ / 1000) := hQN
      _ ≤ N := Real.rpow_le_self_of_one_le hN1' (by linarith)
  calc _ ≤ _ := add_le_add h3 h4
    _ = _ := by ring

/-- **Test functions of bounded variation.** The error is at most the variation on `[0, 1]` times a
constant multiple of `Q_b(N) ^ (-σ/8)`. The null set, the constant and the range of `N` do not depend
on `f`. -/
theorem bounded_variation_rate (h : IsSelfSimilar μ p r t) [NullSingletonClass μ] {σ : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hμ : IntervalMass μ σ) {b B v : ℕ} (hB2 : 2 ≤ B) (hB : NotPower B)
    (hv : 1 ≤ v) (hb : b = B ^ v) (hr : Incommensurable r b) :
    ∃ c₁ > 0, ∀ c₀, 0 < c₀ → c₀ ≤ c₁ → ∀ᵐ x ∂μ, ∃ C : ℝ, ∀ᶠ N : ℕ in atTop,
      ∀ f : ℝ → ℝ, BoundedVariationOn f (Set.Icc 0 1) →
        |(N : ℝ)⁻¹ * ∑ n ∈ range N, f (Int.fract ((b : ℝ) ^ n * x)) - ∫ u in (0 : ℝ)..1, f u|
          ≤ (eVariationOn f (Set.Icc 0 1)).toReal
            * (C * (rate c₀ σ B (lens B r) N : ℝ) ^ (-(σ / 8))) := by
  obtain ⟨c₁, hc₁, H⟩ := discrepancy_rate_Q h hσ0 hσ1 hμ hB2 hB hv hb hr
  refine ⟨c₁, hc₁, fun c₀ h1 h2 => ?_⟩
  filter_upwards [H c₀ h1 h2] with x ⟨C, hC⟩
  refine ⟨C + 1, ?_⟩
  filter_upwards [hC, eventually_rate_le c₀ hσ0 B (lens B r),
    (tendsto_rate h1 σ B (lens B r)).eventually_ge_atTop 1, eventually_ge_atTop 1] with N hN hQN hQ hN1 f hf
  have hQ1 : (1 : ℝ) ≤ (rate c₀ σ B (lens B r) N : ℝ) := by exact_mod_cast hQ
  set Q : ℝ := (rate c₀ σ B (lens B r) N : ℝ)
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hN1' : (1 : ℝ) ≤ N := by exact_mod_cast hN1
  refine (koksma_range hf (fun n => (b : ℝ) ^ n * x) hN1).trans ?_
  refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
  have h4 : (N : ℝ)⁻¹ ≤ Q ^ (-(σ / 8)) := by
    rw [Real.rpow_neg hQ0.le]
    refine inv_anti₀ (by positivity) ?_
    calc Q ^ (σ / 8) ≤ Q := Real.rpow_le_self_of_one_le hQ1 (by linarith)
      _ ≤ (N : ℝ) ^ (σ / 1000) := hQN
      _ ≤ N := Real.rpow_le_self_of_one_le hN1' (by linarith)
  linarith

/-- **Dependence on the regularity is unavoidable.** For every orbit `(b ^ n x)` and every positive
sequence `ρ` tending to zero there is a continuous function on the circle for which the error is not
`O(ρ N)`. -/
theorem no_uniform_rate (b : ℕ) (x : ℝ) {ρ : ℕ → ℝ} (hρ : ∀ N, 0 < ρ N)
    (hρ0 : Tendsto ρ atTop (𝓝 0)) :
    ∃ f : C(UnitAddCircle, ℝ),
      ¬ (fun N : ℕ => (N : ℝ)⁻¹ * ∑ n ∈ range N, f (((b : ℝ) ^ n * x : ℝ) : UnitAddCircle)
        - ∫ z, f z) =O[atTop] ρ :=
  exists_not_isBigO (fun n => (((b : ℝ) ^ n * x : ℝ) : UnitAddCircle)) hρ hρ0

open MeasureTheory Filter Topology Finset
open PisotRajchmanNormality

/-- **Problem 4.1 for continuous functions, with an explicit rate.** Put `L = log log N` and
`k = max 1 ⌊L ^ (σ/16)⌋`. For almost every `x` the error of every continuous function `f` along the
orbit is at most `2 ω_f(1/k) + C ‖f‖ L ^ (-σ/16)`, where neither `C` nor the range of `N` depends
on `f`. -/
theorem continuous_rate_loglog {m : ℕ} {μ : Measure ℝ} {p r t : Fin m → ℝ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (h : IsSelfSimilar μ p r t) [NullSingletonClass μ] {σ : ℝ}
    (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (hμ : IntervalMass μ σ) {b : ℕ} (hb : 2 ≤ b)
    (hr : Incommensurable r b) :
    ∀ᵐ x ∂μ, ∃ C : ℝ, ∀ᶠ N : ℕ in atTop, ∀ f : C(UnitAddCircle, E),
      ‖(N : ℝ)⁻¹ • ∑ n ∈ range N, f (((b : ℝ) ^ n * x : ℝ) : UnitAddCircle) - ∫ z, f z‖
        ≤ 2 * modulus f (1 / (max 1 ⌊Real.log (Real.log N) ^ (σ / 16)⌋₊ : ℕ))
          + C * ‖f‖ * Real.log (Real.log N) ^ (-(σ / 16)) := by
  filter_upwards [discrepancy_rate h hσ0 hσ1 hμ hb hr] with x ⟨C, hC⟩
  refine ⟨max C 0 + 2, ?_⟩
  have hL : Tendsto (fun N : ℕ => Real.log (Real.log N)) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  filter_upwards [hC, hL.eventually_ge_atTop 1, eventually_ge_atTop 1] with N hN hQ1 hN1 f
  have hN0 : (0 : ℝ) < N := by exact_mod_cast hN1
  have hlog : (0 : ℝ) < Real.log N := by
    rcases (Real.log_natCast_nonneg N).eq_or_lt with h0 | h0
    · rw [← h0, Real.log_zero] at hQ1; linarith
    · exact h0
  have hQN : Real.log (Real.log N) ≤ N :=
    (Real.log_le_self hlog.le).trans (Real.log_le_self hN0.le)
  set Q : ℝ := Real.log (Real.log N)
  have hQ0 : (0 : ℝ) < Q := by linarith
  set k := max 1 ⌊Q ^ (σ / 16)⌋₊
  have hk : (k : ℝ) ≤ Q ^ (σ / 16) := by
    simp only [k]; rw [Nat.cast_max]
    exact max_le (by rw [Nat.cast_one]; exact Real.one_le_rpow hQ1 (by positivity))
      (Nat.floor_le (by positivity))
  refine (continuous_error_le f (fun n => (b : ℝ) ^ n * x) hN1
    (le_max_left 1 ⌊Q ^ (σ / 16)⌋₊)).trans ?_
  rw [add_assoc]
  refine add_le_add le_rfl ?_
  have h3 : k * ‖f‖ * disc₁ (fun n => (b : ℝ) ^ n * x) N ≤ max C 0 * ‖f‖ * Q ^ (-(σ / 16)) := by
    calc _ ≤ Q ^ (σ / 16) * ‖f‖ * (max C 0 * Q ^ (-(σ / 8))) := by
          gcongr
          · exact disc₁_nonneg _ _
          · exact hN.trans (by gcongr; exact le_max_left _ _)
      _ = max C 0 * ‖f‖ * (Q ^ (σ / 16) * Q ^ (-(σ / 8))) := by ring
      _ = _ := by rw [← Real.rpow_add hQ0]; congr 2; ring
  have h4 : 2 * ‖f‖ / N ≤ 2 * ‖f‖ * Q ^ (-(σ / 16)) := by
    rw [div_eq_mul_inv]
    gcongr
    rw [Real.rpow_neg hQ0.le]
    refine inv_anti₀ (by positivity) ?_
    exact (Real.rpow_le_self_of_one_le hQ1 (by linarith)).trans hQN
  calc _ ≤ _ := add_le_add h3 h4
    _ = _ := by ring

/-- The lattice lemma under the written hypothesis that the maps have no common fixed point. -/
theorem lattice_decay_of_no_common_fixedPoint {m : ℕ} {μ : Measure ℝ} {p r t : Fin m → ℝ}
    (h : IsSelfSimilar μ p r t) (hfix : ¬ ∃ z, ∀ i, r i * z + t i = z)
    {B : ℕ} (hB2 : 2 ≤ B) (hB : NotPower B) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ H₀ : ℝ, ∀ H ≥ H₀, ∀ q : ℕ, 1 ≤ q → ∀ P : Fin m → ℤ,
      (∀ k, |lens B r k - P k / q| ≤ (B : ℝ) ^ (-(4 * H))) → (∃ k, ¬ (q : ℤ) ∣ P k) →
      ∀ ξ : ℝ, (B : ℝ) ^ H ≤ |ξ| → |ξ| ≤ (B : ℝ) ^ (2 * H) →
        ‖ft μ ξ‖ ≤ C * Real.exp (-(c * Real.exp (-(C * q)) * Real.log H)) := by
  have hr : ∀ i, 1 - r i ≠ 0 := fun i => by
    have := (abs_lt.1 (h.ratio_lt i)).2
    linarith [this] |> fun h' : 0 < 1 - r i => h'.ne'
  have key : ∃ i j, (1 - r j) * t i ≠ (1 - r i) * t j := by
    by_contra hc
    push Not at hc
    rcases isEmpty_or_nonempty (Fin m) with he | ⟨⟨j⟩⟩
    · exact hfix ⟨0, fun i => he.elim i⟩
    · refine hfix ⟨t j / (1 - r j), fun i => ?_⟩
      have := hc i j
      have hj := hr j
      field_simp
      linarith
  obtain ⟨i, j, hij⟩ := key
  exact lattice_decay h hij hB2 hB

end EffectiveSelfSimilarNormality
