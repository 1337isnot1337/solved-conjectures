import Conjectures.MauldinMatrixSubrings.Array
import Conjectures.MauldinMatrixSubrings.Classification
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The gap theorem for coordinatewise rings

Given the decay theorem for multiplicative convolutions, an analytic subring of `ℝ^m` of positive
Hausdorff dimension has dimension at least one.
-/

namespace MauldinMatrixSubrings

open Set MeasureTheory Filter Topology Metric
open scoped ENNReal NNReal

noncomputable section

/-! ### Constants -/

theorem DecayAt.mono {t : ℝ} {k : ℕ} {η τ δ₀ η' τ' δ₁ : ℝ} (h : DecayAt t k η τ δ₀) (hη : η' ≤ η)
    (hτ : τ' ≤ τ) (hδ : δ₁ ≤ δ₀) (hδ1 : δ₁ ≤ 1) : DecayAt t k η' τ' δ₁ := by
  intro δ hδ0 hδle ν hν hs hb c hc
  have h1 := hδle.trans hδ1
  refine (h δ hδ0 (hδle.trans hδ) ν hν hs (fun j x r hr => (hb j x r hr).trans
    (ENNReal.ofReal_le_ofReal ?_)) c hc).trans (Real.rpow_le_rpow_of_exponent_ge hδ0 h1 hτ)
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_ge hδ0 h1 (by linarith))
    (Real.rpow_nonneg (hδ0.le.trans hr) _)

/-- The constants can be chosen uniformly for a bounded number of factors. -/
theorem uniform_decay {t : ℝ} {k₀ : ℕ} (h : ∀ k ≥ k₀, ∃ η τ δ₀ : ℝ, 0 < η ∧ 0 < τ ∧ 0 < δ₀ ∧
    DecayAt t k η τ δ₀) (K : ℕ) : ∃ η τ δ₀ : ℝ, 0 < η ∧ 0 < τ ∧ 0 < δ₀ ∧ δ₀ ≤ 1 ∧
      ∀ k, k₀ ≤ k → k < K → DecayAt t k η τ δ₀ := by
  induction K with
  | zero => exact ⟨1, 1, 1, one_pos, one_pos, one_pos, le_rfl, fun k _ hk => absurd hk (by omega)⟩
  | succ K ih =>
    obtain ⟨η, τ, δ₀, h1, h2, h3, h4, h5⟩ := ih
    by_cases hK : k₀ ≤ K
    · obtain ⟨η', τ', δ₁, g1, g2, g3, g4⟩ := h K hK
      have hmin : min δ₀ δ₁ ≤ 1 := (min_le_left _ _).trans h4
      refine ⟨min η η', min τ τ', min δ₀ δ₁, lt_min h1 g1, lt_min h2 g2, lt_min h3 g3, hmin,
        fun k hk hkK => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hkK with hlt | rfl
      · exact (h5 k hk hlt).mono (min_le_left _ _) (min_le_left _ _) (min_le_left _ _) hmin
      · exact g4.mono (min_le_right _ _) (min_le_right _ _) (min_le_right _ _) hmin
    · exact ⟨η, τ, δ₀, h1, h2, h3, h4, fun k hk hkK => absurd hk (by omega)⟩

theorem theta_le {K H Q J n : ℕ} {τ : ℝ} (hJ : 0 < J) (hQJ : Q ≤ J) (hQ : (Q : ℝ) ≤ J * (H * τ)) :
    K * ((2 : ℝ) ^ n)⁻¹ + (((2 : ℝ) ^ (H * n))⁻¹) ^ τ ≤ (K + 1) * 2 ^ (-((Q : ℝ) / J * n)) := by
  have hJ' : (0 : ℝ) < J := by exact_mod_cast hJ
  have h1 : ((2 : ℝ) ^ n)⁻¹ ≤ 2 ^ (-((Q : ℝ) / J * n)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg two_pos.le]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two (neg_le_neg ?_)
    have : (Q : ℝ) / J ≤ 1 := by rw [div_le_one hJ']; exact_mod_cast hQJ
    exact mul_le_of_le_one_left n.cast_nonneg this
  have h2 : (((2 : ℝ) ^ (H * n))⁻¹) ^ τ ≤ 2 ^ (-((Q : ℝ) / J * n)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg two_pos.le, ← Real.rpow_mul two_pos.le]
    refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
    have : (Q : ℝ) / J ≤ H * τ := by rw [div_le_iff₀ hJ']; linarith
    have := mul_le_mul_of_nonneg_right this (n.cast_nonneg (α := ℝ))
    push_cast; linarith
  calc _ ≤ (K : ℝ) * 2 ^ (-((Q : ℝ) / J * n)) + 2 ^ (-((Q : ℝ) / J * n)) := by gcongr
    _ = _ := by ring

theorem numeric_le {K H Q J n T₁ : ℕ} {τ ρ : ℝ} (hJ0 : 0 < J) (hJQ : Q ≤ J)
    (hJσ : (Q : ℝ) ≤ J * (H * τ)) (hT₁Q : (T₁ : ℝ) ≤ ρ * Q) :
    8 * (2 * Real.pi * 2 ^ (T₁ * n)) / 2 ^ (Q * n) +
      4 * (K * ((2 : ℝ) ^ n)⁻¹ + (((2 : ℝ) ^ (H * n))⁻¹) ^ τ) ^ J ≤
      (16 * Real.pi + 4 * (K + 1) ^ J) * 2 ^ (-((1 - ρ) * (Q * n))) := by
  have hπ := Real.pi_pos
  have hQn : ((2 : ℝ) ^ (Q * n)) = 2 ^ ((Q : ℝ) * n) := by
    rw [← Real.rpow_natCast]; push_cast; rfl
  have hT₁n : ((2 : ℝ) ^ (T₁ * n)) = 2 ^ ((T₁ : ℝ) * n) := by
    rw [← Real.rpow_natCast]; push_cast; rfl
  have hn0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have e1 : 8 * (2 * Real.pi * 2 ^ (T₁ * n)) / 2 ^ (Q * n) ≤
      16 * Real.pi * 2 ^ (-((1 - ρ) * (Q * n)) : ℝ) := by
    rw [hQn, hT₁n, div_eq_mul_inv, ← Real.rpow_neg two_pos.le]
    calc _ = 16 * Real.pi * (2 ^ ((T₁ : ℝ) * n) * 2 ^ (-((Q : ℝ) * n))) := by ring
      _ ≤ _ := by
          rw [← Real.rpow_add two_pos]
          gcongr
          · exact one_le_two
          · nlinarith [mul_le_mul_of_nonneg_right hT₁Q hn0]
  have e2 : (K * ((2 : ℝ) ^ n)⁻¹ + (((2 : ℝ) ^ (H * n))⁻¹) ^ τ) ^ J ≤
      (K + 1) ^ J * 2 ^ (-((1 - ρ) * (Q * n)) : ℝ) := by
    calc (K * ((2 : ℝ) ^ n)⁻¹ + (((2 : ℝ) ^ (H * n))⁻¹) ^ τ) ^ J ≤
        ((K + 1) * 2 ^ (-((Q : ℝ) / J * n))) ^ J :=
          pow_le_pow_left₀ (by positivity) (theta_le hJ0 hJQ hJσ) J
      _ = (K + 1) ^ J * 2 ^ (-((Q : ℝ) * n)) := by
          rw [mul_pow, ← Real.rpow_natCast (2 ^ (-((Q : ℝ) / J * n))), ← Real.rpow_mul two_pos.le]
          congr 2; field_simp
      _ ≤ _ := by
          have : (0 : ℝ) ≤ Q * n := by positivity
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
            (by positivity)
          nlinarith
  calc _ ≤ 16 * Real.pi * 2 ^ (-((1 - ρ) * (Q * n)) : ℝ) +
        4 * ((K + 1) ^ J * 2 ^ (-((1 - ρ) * (Q * n)) : ℝ)) := by gcongr
    _ = _ := by ring

theorem tendsto_theta {Q J : ℕ} (hJ : 0 < J) (hQ : 0 < Q) (A : ℝ) :
    Tendsto (fun n : ℕ => A * (2 : ℝ) ^ (-((Q : ℝ) / J * n))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n : ℕ => (2 : ℝ) ^ (-((Q : ℝ) / J * n))) atTop (𝓝 0) :=
    (tendsto_rpow_atBot_of_base_gt_one _ one_lt_two).comp (tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by positivity)))
  simpa using h1.const_mul A

/-! ### The main construction -/

variable {m : ℕ}

/-- Labels: a coordinate and two levels. -/
abbrev Lab (m G : ℕ) := Fin m × Fin (G + 1) × Fin (G + 1)

/-- The class of samples with a given label at resolution `n`. -/
def classSet (μ : FiniteMeasure (Fin m → ℝ)) (S h G n : ℕ) (f : Lab m G) : Set (Fin m → ℝ) :=
  {x | (12 * S * h ≤ (f.2.1 : ℕ) ∧ (f.2.1 : ℕ) + h ≤ f.2.2 ∧ (f.2.2 : ℕ) ≤ f.2.1 + 4 * S * h) ∧
    x f.1 ∈ goodSet (marg μ f.1) S h n f.2.1 ∩ goodSet (marg μ f.1) S h n f.2.2}

theorem measurableSet_classSet (μ : FiniteMeasure (Fin m → ℝ)) (S h G n : ℕ) (f : Lab m G) :
    MeasurableSet (classSet μ S h G n f) := by
  refine MeasurableSet.inter (MeasurableSet.const _) ?_
  exact measurable_pi_apply f.1 ((measurableSet_goodSet _ _ _ _ _).inter
    (measurableSet_goodSet _ _ _ _ _))

/-- Decay for one class at one resolution. -/
theorem class_label {S h G k₀ K T₁ T₂ n : ℕ} (hS : 3 ≤ S) (hh : 0 < h) (hn : 0 < n)
    (hG : G = 48 * S ^ 2 * h) (hT₁ : T₁ = (48 * S ^ 2 + k₀ + 1) * G + 4 * S * h) (hK : 0 < K)
    (hT₂ : T₂ ≤ K * (12 * S * h)) {η τ δ₀ : ℝ} (hη : 0 ≤ η) (hτ : 0 < τ)
    (hD : ∀ k, k₀ ≤ k → k ≤ K → DecayAt (2 / S) k η τ δ₀)
    (hn1 : ((2 : ℝ) ^ (4 * S * h * n))⁻¹ ≤ δ₀)
    (hn2 : 6 * ((2 : ℝ) ^ n * 2 ^ n) ≤ (2 ^ (4 * S * h * n)) ^ η)
    {μ μ' : FiniteMeasure (Fin m → ℝ)} (hμ : μ.mass = 1)
    (hle : (μ' : Measure (Fin m → ℝ)) ≤ μ) {U : ℝ} (hU : U ≤ 2 ^ (4 * S * h * n)) (f : Lab m G) {c : ℝ}
    (hc1 : 2 * Real.pi * 2 ^ (T₁ * n) ≤ |c|) (hc2 : |c| ≤ 2 * Real.pi * 2 ^ (T₂ * n)) :
    ∃ k ≤ K, ∀ u ∈ Icc 1 U,
      ‖charP (List.replicate k (marg (μ'.restrict (classSet μ S h G n f)) f.1)) (c * u)‖ ≤
        K * (2 ^ n)⁻¹ + ((2 ^ (4 * S * h * n))⁻¹ : ℝ) ^ (τ / 2 ^ K) := by
  have hrhs : (0 : ℝ) ≤ K * (2 ^ n)⁻¹ + ((2 ^ (4 * S * h * n))⁻¹ : ℝ) ^ (τ / 2 ^ K) := by positivity
  by_cases hv : 12 * S * h ≤ (f.2.1 : ℕ) ∧ (f.2.1 : ℕ) + h ≤ f.2.2 ∧
      (f.2.2 : ℕ) ≤ f.2.1 + 4 * S * h
  swap
  · refine ⟨1, hK, fun u _ => (norm_charP_le _ _).trans ?_⟩
    have hempty : classSet μ S h G n f = ∅ := eq_empty_of_forall_notMem fun x hx => hv hx.1
    have h0 : (marg (μ'.restrict (classSet μ S h G n f)) f.1).mass = 0 := by
      rw [mass_marg, hempty, FiniteMeasure.restrict_mass]; simp
    simp only [List.replicate_one, massP_cons, massP_nil, h0]
    simpa using hrhs
  obtain ⟨h1, h2, h3⟩ := hv
  have hA := measurableSet_classSet μ S h G n f
  refine class_uniform hS hh hn hG hT₁ hT₂ h1 h2 h3 (Nat.lt_succ_iff.1 f.2.2.2) hη hτ hD hn1 hn2
    (κ := marg μ f.1) (μ := marg (μ'.restrict (classSet μ S h G n f)) f.1)
    ((mass_marg _ _).trans hμ) (Measure.map_mono
      (Measure.restrict_le_self.trans hle) (measurable_pi_apply f.1))
    (E := goodSet (marg μ f.1) S h n f.2.1 ∩ goodSet (marg μ f.1) S h n f.2.2) ?_ ?_ hU hc1 hc2
  · have hm := (measurableSet_goodSet (marg μ f.1) S h n f.2.1).inter
      (measurableSet_goodSet (marg μ f.1) S h n f.2.2)
    rw [marg_apply _ _ hm.compl, FiniteMeasure.restrict_measure_eq,
      Measure.restrict_apply (show MeasurableSet {x : Fin m → ℝ | x f.1 ∈ _} from
        measurable_pi_apply f.1 hm.compl)]
    refine measure_mono_null (t := ∅) (fun x hx => hx.1 hx.2.2) measure_empty
  · rintro x ⟨hx1, hx2⟩ g hg p hp
    rcases hg with rfl | rfl
    · exact hx1 p hp
    · exact hx2 p hp

theorem poly_mem (B : NonUnitalSubring (Fin m → ℝ)) (h1 : (1 : Fin m → ℝ) ∈ B) {R N : ℕ}
    {x : Fin R → Fin N → Fin m → ℝ} (hx : ∀ a b, x a b ∈ B) : poly x ∈ B := by
  refine sum_mem fun a _ => ?_
  exact Finset.prod_induction _ (· ∈ B) (fun _ _ => mul_mem) h1 fun b _ => hx a b

/-- The ball estimate at resolution `n`. -/
theorem step_ball {S h G H k₀ K T₁ Q n R N J : ℕ} [Nonempty (Lab m G)] (hS3 : 3 ≤ S) (hh0 : 0 < h)
    (g1 : 2 ≤ n) (hG : G = 48 * S ^ 2 * h) (hH : H = 4 * S * h)
    (hT₁ : T₁ = (48 * S ^ 2 + k₀ + 1) * G + 4 * S * h) (hK : 0 < K)
    (hT₂ : Q + 1 ≤ K * (12 * S * h)) {η τ δ₀ : ℝ} (hη : 0 < η) (hh : 1 ≤ h * η) (hτ : 0 < τ)
    (hδ₀ : 0 < δ₀) (hD : ∀ k, k₀ ≤ k → k ≤ K → DecayAt (2 / S) k η τ δ₀)
    {μ μ' : FiniteMeasure (Fin m → ℝ)} (hμ : μ.mass = 1)
    (hle : (μ' : Measure (Fin m → ℝ)) ≤ μ) (hμ'1 : μ'.mass ≤ 1) {L : ℝ} (hLr : 1 ≤ L)
    (hsupp' : ∀ i, (marg μ' i : Measure ℝ) (Icc 1 L)ᶜ = 0) (g3 : δ₀⁻¹ ≤ 2 ^ n) (g4 : L ^ N ≤ 2 ^ n)
    (g5 : K * ((2 : ℝ) ^ n)⁻¹ + (((2 : ℝ) ^ (H * n))⁻¹) ^ (τ / 2 ^ K) ≤ 1)
    (hN : Fintype.card (Lab m G) * K ≤ N) (hR : Fintype.card (Lab m G) * J ≤ R)
    (hcov : ∀ᵐ x ∂(μ' : Measure (Fin m → ℝ)), ∃ f, x ∈ classSet μ S h G n f) (z : Fin m → ℝ) :
    (Measure.pi fun _ : Fin R => Measure.pi fun _ : Fin N => (μ' : Measure (Fin m → ℝ)))
      {x | poly x ∈ closedBall z ((2 : ℝ) ^ (Q * n))⁻¹} ≤
      Fintype.card (Fin R → Fin N → Lab m G) *
        ENNReal.ofReal (8 * (2 * Real.pi * 2 ^ (T₁ * n)) / 2 ^ (Q * n) +
          4 * (K * ((2 : ℝ) ^ n)⁻¹ + (((2 : ℝ) ^ (H * n))⁻¹) ^ (τ / 2 ^ K)) ^ J) := by
  have hnpos : 0 < n := by omega
  have hH0 : 0 < H := by
    rw [hH, mul_assoc]; exact Nat.mul_pos four_pos (Nat.mul_pos (by omega) hh0)
  have hSr : (3 : ℝ) ≤ S := by exact_mod_cast hS3
  have h2n : (2 : ℝ) ^ n ≤ 2 ^ (H * n) :=
    pow_le_pow_right₀ one_le_two (Nat.le_mul_of_pos_left n hH0)
  exact poly_ball (R := R) (N := N) (K := K) (J := J) (L := L) (U := 2 ^ (H * n))
    (θ := K * ((2 : ℝ) ^ n)⁻¹ + (((2 : ℝ) ^ (H * n))⁻¹) ^ (τ / 2 ^ K)) (T := 2 ^ (Q * n))
    (c₀ := 2 * Real.pi * 2 ^ (T₁ * n)) hLr (by positivity) g5 (g4.trans h2n)
    (by positivity) (by positivity) hN hR hμ'1 hsupp' hcov (fun f => f.1)
    (fun f c hc1 hc2 => by
      subst hH
      refine class_label (T₂ := Q + 1) hS3 hh0 hnpos hG hT₁ hK hT₂ hη.le hτ
        hD ?_ ?_ hμ hle le_rfl f hc1 (hc2.trans ?_)
      · rw [inv_le_comm₀ (by positivity) hδ₀]; exact g3.trans h2n
      · have e1 : ((2 : ℝ) ^ (4 * S * h * n)) ^ η = 2 ^ ((4 * S * h * n : ℝ) * η) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul two_pos.le]; push_cast; rfl
        have e2 : (4 : ℝ) * n ≤ (4 * S * h * n : ℝ) * η := by
          have e3 : (4 : ℝ) ≤ 4 * S * h * η := by
            nlinarith
          calc (4 : ℝ) * n ≤ (4 * S * h * η) * n := by gcongr
            _ = _ := by ring
        have e4 : (6 : ℝ) ≤ 2 ^ n * 2 ^ n := by
          have : (2 : ℝ) ^ 2 ≤ 2 ^ n := pow_le_pow_right₀ one_le_two g1
          nlinarith
        rw [e1]
        calc 6 * ((2 : ℝ) ^ n * 2 ^ n) ≤ (2 ^ n * 2 ^ n) * (2 ^ n * 2 ^ n) := by gcongr
          _ = 2 ^ ((4 : ℝ) * n) := by
              rw [← pow_add, ← pow_add, ← Real.rpow_natCast]; congr 1; push_cast; ring
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_le one_le_two e2
      · have e1 : (2 : ℝ) ^ (Q * n) ≤ 2 ^ ((Q + 1) * n) :=
          pow_le_pow_right₀ one_le_two (by nlinarith)
        have e2 : (0 : ℝ) < 2 ^ ((Q + 1) * n) := by positivity
        nlinarith [Real.pi_gt_three]) z

/-- Sets with summable complements have a common point. -/
theorem retained_ne_zero {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsProbabilityMeasure μ]
    {good : ℕ → Set α} (hm : ∀ n, MeasurableSet (good n)) {c : ℝ} (hc : 0 ≤ c) {n₁ : ℕ}
    (hbad : ∀ n ≥ n₁, μ (good n)ᶜ ≤ ENNReal.ofReal (c * (1 / 2) ^ n)) (h1 : 2 * c < 2 ^ n₁) :
    μ (⋂ n, good (n₁ + n)) ≠ 0 := by
  intro h0
  have h2 : μ (⋂ n, good (n₁ + n))ᶜ < 1 := by
    rw [compl_iInter]
    have hsum : HasSum (fun n : ℕ => c * (1 / 2) ^ n₁ * (1 / 2 : ℝ) ^ n) (c * (1 / 2) ^ n₁ * 2) :=
      hasSum_geometric_two.mul_left _
    calc _ ≤ ∑' n, μ (good (n₁ + n))ᶜ := measure_iUnion_le _
      _ ≤ ∑' n : ℕ, ENNReal.ofReal (c * (1 / 2) ^ n₁ * (1 / 2 : ℝ) ^ n) := by
          refine ENNReal.tsum_le_tsum fun n => (hbad _ (by omega)).trans (le_of_eq ?_)
          rw [pow_add, mul_assoc]
      _ = ENNReal.ofReal (c * (1 / 2) ^ n₁ * 2) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum.summable, hsum.tsum_eq]
      _ < 1 := by
          rw [← ENNReal.ofReal_one, ENNReal.ofReal_lt_ofReal_iff one_pos, one_div, inv_pow]
          have h3 : (0 : ℝ) < 2 ^ n₁ := by positivity
          rw [mul_right_comm, ← div_eq_mul_inv, div_lt_one h3]; linarith
  have h3 := measure_add_measure_compl (μ := μ) (MeasurableSet.iInter fun n => hm (n₁ + n))
  rw [h0, zero_add, measure_univ] at h3
  exact h2.ne h3

/-- Interpolation between the radii `2^(-Qn)`. -/
theorem ballBound_of_steps {Θ : Measure (Fin m → ℝ)} (hΘ1 : Θ univ ≤ 1) {Q n₁ : ℕ} (hQ0 : 0 < Q)
    {ρ c₃ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hc₃ : 0 ≤ c₃) {M : ℝ≥0∞} (hM : M ≠ ∞)
    (hstep : ∀ n ≥ n₁, ∀ z, Θ (closedBall z ((2 : ℝ) ^ (Q * n))⁻¹) ≤
      M * ENNReal.ofReal (c₃ * 2 ^ (-((1 - ρ) * (Q * n))))) : BallBound Θ (1 - ρ) := by
  set q : ℝ := ((2 : ℝ) ^ Q)⁻¹ with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q < 1 := inv_lt_one_of_one_lt₀ (one_lt_pow₀ one_lt_two hQ0.ne')
  have hs0 : 0 < 1 - ρ := by linarith
  refine ⟨M * ENNReal.ofReal (c₃ * 2 ^ Q) + ENNReal.ofReal (2 ^ (Q * n₁)), by finiteness,
    fun z r hr => ?_⟩
  rw [add_mul]
  have hqn : ∀ n, q ^ n = ((2 : ℝ) ^ (Q * n))⁻¹ := fun n => by rw [hq, inv_pow, pow_mul]
  rcases le_or_gt (q ^ n₁) r with hr1 | hr1
  · refine ((measure_mono (subset_univ _)).trans hΘ1).trans (le_trans ?_ le_add_self)
    rw [← ENNReal.ofReal_mul (by positivity), ENNReal.one_le_ofReal]
    have e1 : q ^ n₁ ≤ r ^ (1 - ρ) := by
      rcases le_total r 1 with h1 | h1
      · calc q ^ n₁ ≤ r := hr1
          _ = r ^ (1 : ℝ) := (Real.rpow_one r).symm
          _ ≤ _ := Real.rpow_le_rpow_of_exponent_ge hr h1 (by linarith)
      · exact (pow_le_one₀ hq0.le hq1.le).trans (Real.one_le_rpow h1 hs0.le)
    calc (1 : ℝ) = 2 ^ (Q * n₁) * q ^ n₁ := by rw [hqn]; field_simp
      _ ≤ _ := by gcongr
  · have hr2 : r ≤ 1 := hr1.le.trans (pow_le_one₀ hq0.le hq1.le)
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near_of_lt_one hr hr2 hq0 hq1
    have hn : n₁ ≤ n := by
      by_contra hcon
      push Not at hcon
      have : q ^ n₁ ≤ q ^ (n + 1) := pow_le_pow_of_le_one hq0.le hq1.le hcon
      linarith
    refine le_trans ?_ le_self_add
    refine (measure_mono (closedBall_subset_closedBall (by rw [← hqn]; exact hn2))).trans
      ((hstep n hn z).trans ?_)
    rw [mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
    have e1 : (2 : ℝ) ^ (-((1 - ρ) * (Q * n))) = (q ^ n) ^ (1 - ρ) := by
      rw [hqn, ← Real.rpow_natCast, ← Real.rpow_neg two_pos.le, ← Real.rpow_mul two_pos.le]
      congr 1; push_cast; ring
    have e2 : q ^ n ≤ 2 ^ Q * r := by
      have : q ^ n = 2 ^ Q * q ^ (n + 1) := by rw [pow_succ, hq]; field_simp
      rw [this]; gcongr
    have e3 : ((2 : ℝ) ^ Q) ^ (1 - ρ) ≤ 2 ^ Q := by
      calc ((2 : ℝ) ^ Q) ^ (1 - ρ) ≤ (2 ^ Q) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (one_le_pow₀ one_le_two) (by linarith)
        _ = _ := Real.rpow_one _
    rw [e1, mul_assoc]
    gcongr
    calc (q ^ n) ^ (1 - ρ) ≤ (2 ^ Q * r) ^ (1 - ρ) := by gcongr
      _ = (2 ^ Q) ^ (1 - ρ) * r ^ (1 - ρ) := Real.mul_rpow (by positivity) hr.le
      _ ≤ _ := by gcongr

/-- The lower bound `1 - ρ`. -/
theorem gap_core (hdecay : MultDecay) (hm : 0 < m) (B : NonUnitalSubring (Fin m → ℝ))
    (h1B : (1 : Fin m → ℝ) ∈ B) {K₀ : Set (Fin m → ℝ)} (hKB : K₀ ⊆ B) (hK₀ : IsCompact K₀)
    {μ : FiniteMeasure (Fin m → ℝ)} (hμ : μ.mass = 1)
    (hμK : (μ : Measure (Fin m → ℝ)) K₀ᶜ = 0) {L : ℕ} (hL : 1 ≤ L)
    (hbox : ∀ x ∈ K₀, ∀ i, x i ∈ Icc 1 (L : ℝ)) {d : ℝ} (hd : 0 < d)
    (hball : BallBound (μ : Measure (Fin m → ℝ)) d) {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ENNReal.ofReal (1 - ρ) ≤ dimH (B : Set (Fin m → ℝ)) := by
  classical
  have hμp : IsProbabilityMeasure (μ : Measure (Fin m → ℝ)) :=
    ⟨by rw [← FiniteMeasure.ennreal_mass, hμ]; rfl⟩
  have hπ := Real.pi_pos
  -- constants
  obtain ⟨S, hS3, hSd⟩ : ∃ S : ℕ, 3 ≤ S ∧ 4 * m ≤ d * S := by
    obtain ⟨S, hS⟩ := exists_nat_gt (4 * m / d)
    refine ⟨S + 3, by omega, ?_⟩
    rw [div_lt_iff₀ hd] at hS
    push_cast; linarith
  have hSr : (3 : ℝ) ≤ S := by exact_mod_cast hS3
  obtain ⟨k₀, hk₀⟩ := hdecay (2 / S) (by positivity) (by rw [div_lt_one (by linarith)]; linarith)
  obtain ⟨R₀, hR₀⟩ := exists_nat_gt (((48 * S ^ 2 + k₀ + 2 : ℕ) : ℝ) / ρ)
  rw [div_lt_iff₀ hρ0] at hR₀
  set K : ℕ := 4 * S * R₀ + 1 with hK
  obtain ⟨η, τ, δ₀, hη, hτ, hδ₀, -, hD⟩ := uniform_decay hk₀ (K + 1)
  obtain ⟨h, hh⟩ := exists_nat_gt (1 / η)
  have hh0 : 0 < h := by
    rcases h.eq_zero_or_pos with rfl | h0
    · have : 0 < 1 / η := by positivity
      simp at hh; linarith
    · exact h0
  rw [div_lt_iff₀ hη] at hh
  set G : ℕ := 48 * S ^ 2 * h with hG
  set H : ℕ := 4 * S * h with hH
  have hH0 : 0 < H := by positivity
  have hHG : H ≤ G := by
    rw [hH, hG]
    have : 4 * S ≤ 48 * S ^ 2 := by nlinarith
    exact Nat.mul_le_mul_right h this
  set T₁ : ℕ := (48 * S ^ 2 + k₀ + 1) * G + H with hT₁
  set Q : ℕ := R₀ * G with hQ
  have hG0 : 0 < G := by positivity
  have hT₁Q : (T₁ : ℝ) ≤ ρ * Q := by
    have h2 : T₁ ≤ (48 * S ^ 2 + k₀ + 2) * G := by rw [hT₁]; nlinarith
    calc (T₁ : ℝ) ≤ ((48 * S ^ 2 + k₀ + 2 : ℕ) : ℝ) * G := by exact_mod_cast h2
      _ ≤ (R₀ * ρ) * G := by gcongr
      _ = ρ * Q := by rw [hQ]; push_cast; ring
  have hR₀0 : 0 < R₀ := by
    rcases R₀.eq_zero_or_pos with h0 | h0
    · rw [h0] at hR₀
      have : (0 : ℝ) ≤ ((48 * S ^ 2 + k₀ + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
      simp only [Nat.cast_zero, zero_mul] at hR₀; linarith
    · exact h0
  have hQ0 : 0 < Q := Nat.mul_pos hR₀0 hG0
  have hT₂ : Q + 1 ≤ K * (12 * S * h) := by
    have : 1 ≤ 12 * S * h := by have := Nat.mul_pos (by omega : 0 < S) hh0; nlinarith
    calc Q + 1 ≤ Q + 12 * S * h := by omega
      _ = _ := by rw [hQ, hK, hG]; ring
  set σ : ℝ := τ / 2 ^ K with hσ
  have hσ0 : 0 < σ := by positivity
  obtain ⟨J, hJQ, hJσ⟩ : ∃ J : ℕ, Q ≤ J ∧ (Q : ℝ) ≤ J * (H * σ) := by
    obtain ⟨J, hJ⟩ := exists_nat_gt ((Q : ℝ) / (H * σ))
    have hHσ : 0 < (H : ℝ) * σ := by positivity
    rw [div_lt_iff₀ hHσ] at hJ
    refine ⟨J + Q, by omega, ?_⟩
    push_cast
    have : 0 ≤ (Q : ℝ) * (H * σ) := by positivity
    linarith
  have hJ0 : 0 < J := lt_of_lt_of_le hQ0 hJQ
  have hFne : Nonempty (Lab m G) := ⟨⟨⟨0, hm⟩, 0, 0⟩⟩
  obtain ⟨N, hN⟩ : ∃ N, N = Fintype.card (Lab m G) * K := ⟨_, rfl⟩
  obtain ⟨R, hR⟩ : ∃ R, R = Fintype.card (Lab m G) * J := ⟨_, rfl⟩
  obtain ⟨C, hC, hCb⟩ := hball
  -- all large resolutions
  set θ : ℕ → ℝ := fun n => K * ((2 : ℝ) ^ n)⁻¹ + (((2 : ℝ) ^ (H * n))⁻¹) ^ σ with hθ
  have hθ0 : ∀ n, 0 ≤ θ n := fun n => by rw [hθ]; positivity
  set c₂ : ℝ := m * (L + 1) + m * G + 1 with hc₂
  have hpow : Tendsto (fun n : ℕ => (2 : ℝ) ^ n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  have hev : ∀ᶠ n : ℕ in atTop, 2 ≤ n ∧ C.toReal ≤ 2 ^ n ∧ δ₀⁻¹ ≤ 2 ^ n ∧ (L : ℝ) ^ N ≤ 2 ^ n ∧
      θ n ≤ 1 ∧ 2 * c₂ < 2 ^ n := by
    have hth : ∀ᶠ n : ℕ in atTop, θ n ≤ 1 := by
      filter_upwards [(tendsto_theta hJ0 hQ0 ((K : ℝ) + 1)).eventually (ge_mem_nhds one_pos)]
        with n hn
      exact (theta_le hJ0 hJQ hJσ).trans hn
    filter_upwards [eventually_ge_atTop 2, hpow.eventually_ge_atTop C.toReal,
      hpow.eventually_ge_atTop δ₀⁻¹, hpow.eventually_ge_atTop ((L : ℝ) ^ N), hth,
      hpow.eventually_gt_atTop (2 * c₂)] with n a b c d e f
    exact ⟨a, b, c, d, e, f⟩
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 hev
  have hsupp : ∀ i, (marg μ i : Measure ℝ) (Icc 1 (L : ℝ))ᶜ = 0 := fun i => by
    rw [marg_apply _ _ measurableSet_Icc.compl]
    exact measure_mono_null (fun x hx hxK => hx (hbox x hxK i)) hμK
  -- the retained samples
  set good : ℕ → Set (Fin m → ℝ) := fun n => ⋃ f : Lab m G, classSet μ S h G n f with hgood
  have hgoodm : ∀ n, MeasurableSet (good n) := fun n =>
    MeasurableSet.iUnion fun f => measurableSet_classSet μ S h G n f
  have hbad : ∀ n ≥ n₁, (μ : Measure (Fin m → ℝ)) (good n)ᶜ ≤ ENNReal.ofReal (c₂ * (1 / 2) ^ n) := by
    intro n hn
    obtain ⟨g1, g2, -, -, -, -⟩ := hn₁ n hn
    refine (measure_mono fun x hx => ?_).trans ((retention (d := d) (L := L) hm (by omega : 2 ≤ S)
      hh0 (by omega : 0 < n) hG hSd hμ hsupp fun q => ?_).trans (le_of_eq ?_))
    · rintro ⟨i, a, b, k1, k2, k3, k4, k5, k6⟩
      have hb : b < G + 1 := by omega
      exact hx (mem_iUnion.2 ⟨(i, ⟨a, by omega⟩, ⟨b, hb⟩), ⟨k1, k2, k3⟩, k5, k6⟩)
    · obtain ⟨x, hx⟩ := cset_nonempty q
      have hsub : cset q ⊆ closedBall x ((2 ^ q.1)⁻¹) := fun y hy =>
        (dist_pi_le_iff (by positivity)).2 fun i => by
          rw [Real.dist_eq]
          exact abs_sub_le_of_idx (hy.trans hx.symm) i
      refine (measure_mono hsub).trans ((hCb x _ (by positivity)).trans ?_)
      rw [wt, two_rpow_neg_mul]
      gcongr
      rw [← ENNReal.ofReal_toReal hC]; exact ENNReal.ofReal_le_ofReal g2
    · rw [hc₂, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) one_pos.le,
        ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by positivity),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) one_pos.le,
        one_div, inv_pow]
      simp
  set Gd : Set (Fin m → ℝ) := ⋂ n, good (n₁ + n) with hGd
  have hGdm : MeasurableSet Gd := MeasurableSet.iInter fun n => hgoodm _
  have hGdpos : (μ : Measure (Fin m → ℝ)) Gd ≠ 0 :=
    retained_ne_zero _ hgoodm (by positivity) hbad (hn₁ n₁ le_rfl).2.2.2.2.2
  set μ' : FiniteMeasure (Fin m → ℝ) := μ.restrict Gd with hμ'
  have hle : (μ' : Measure (Fin m → ℝ)) ≤ μ := Measure.restrict_le_self
  have hμ'1 : μ'.mass ≤ 1 := by
    rw [← hμ, ← ENNReal.coe_le_coe, FiniteMeasure.ennreal_mass, FiniteMeasure.ennreal_mass]
    exact hle univ
  have hsupp' : ∀ i, (marg μ' i : Measure ℝ) (Icc 1 (L : ℝ))ᶜ = 0 := fun i => by
    refine le_antisymm ?_ zero_le
    rw [← hsupp i, marg_apply _ _ measurableSet_Icc.compl, marg_apply _ _ measurableSet_Icc.compl]
    exact hle _
  set Pr := Measure.pi fun _ : Fin R => Measure.pi fun _ : Fin N =>
    (μ' : Measure (Fin m → ℝ)) with hPr
  set c₃ : ℝ := 16 * Real.pi + 4 * (K + 1) ^ J with hc₃
  have hLr : (1 : ℝ) ≤ L := by exact_mod_cast hL
  -- the ball estimate at each resolution
  have hstep : ∀ n ≥ n₁, ∀ z, Pr {x | poly x ∈ closedBall z ((2 : ℝ) ^ (Q * n))⁻¹} ≤
      Fintype.card (Fin R → Fin N → Lab m G) *
        ENNReal.ofReal (c₃ * 2 ^ (-((1 - ρ) * (Q * n)))) := by
    intro n hn z
    obtain ⟨g1, -, g3, g4, g5, -⟩ := hn₁ n hn
    have hcov : ∀ᵐ x ∂(μ' : Measure (Fin m → ℝ)), ∃ f, x ∈ classSet μ S h G n f := by
      have : ∀ᵐ x ∂(μ' : Measure (Fin m → ℝ)), x ∈ Gd := ae_restrict_mem hGdm
      filter_upwards [this] with x hx
      have := mem_iInter.1 hx (n - n₁)
      rw [Nat.add_sub_cancel' hn] at this
      exact mem_iUnion.1 this
    exact (step_ball hS3 hh0 g1 hG rfl hT₁ (by omega) hT₂ hη hh.le hτ hδ₀
      (fun k hk hkK => hD k hk (by omega)) hμ hle hμ'1 hLr hsupp' g3 g4 g5 hN.ge hR.ge hcov
      z).trans (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal
        (numeric_le hJ0 hJQ hJσ hT₁Q)))
  -- the law of the polynomial
  set Θ := Pr.map poly with hΘ
  have hpm : Measurable (poly : (Fin R → Fin N → Fin m → ℝ) → Fin m → ℝ) :=
    continuous_poly.measurable
  have hPr1 : Pr univ ≤ 1 := by
    rw [hPr, Measure.pi_univ]
    refine Finset.prod_le_one fun a _ => ?_
    rw [Measure.pi_univ]
    refine Finset.prod_le_one fun b _ => ?_
    rw [← FiniteMeasure.ennreal_mass]; exact_mod_cast hμ'1
  have hΘball : BallBound Θ (1 - ρ) :=
    ballBound_of_steps (by rwa [hΘ, Measure.map_apply hpm MeasurableSet.univ, preimage_univ]) hQ0
      hρ0 hρ1 (c₃ := c₃) (by positivity) (ENNReal.natCast_ne_top _) fun n hn z => by
        rw [hΘ, Measure.map_apply hpm measurableSet_closedBall]; exact hstep n hn z
  -- a compact subset of the ring has positive mass
  set box : Set (Fin R → Fin N → Fin m → ℝ) := univ.pi fun _ => univ.pi fun _ => K₀ with hboxd
  have hboxc : IsCompact box := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => hK₀
  have himg : IsCompact (poly '' box) := hboxc.image continuous_poly
  have hpos : Θ (poly '' box) ≠ 0 := by
    rw [hΘ, Measure.map_apply hpm himg.measurableSet]
    refine ne_of_gt (lt_of_lt_of_le ?_ (measure_mono (subset_preimage_image _ _)))
    have hK' : (μ' : Measure (Fin m → ℝ)) K₀ = (μ : Measure (Fin m → ℝ)) Gd := by
      rw [hμ', FiniteMeasure.restrict_measure_eq, Measure.restrict_apply hK₀.measurableSet]
      refine measure_congr ?_
      have : ∀ᵐ x ∂(μ : Measure (Fin m → ℝ)), x ∈ K₀ := by rw [ae_iff]; exact hμK
      filter_upwards [this] with x hx
      exact propext ⟨fun h => h.2, fun h => ⟨hx, h⟩⟩
    rw [hPr, hboxd, Measure.pi_pi]
    simp only [Measure.pi_pi, hK']
    refine pos_iff_ne_zero.2 (Finset.prod_ne_zero_iff.2 fun _ _ =>
      Finset.prod_ne_zero_iff.2 fun _ _ => hGdpos)
  refine (le_dimH_of_ballBound (by linarith) hΘball hpos).trans (dimH_mono ?_)
  rintro _ ⟨x, hx, rfl⟩
  exact poly_mem B h1B fun a b => hKB (hx a (mem_univ _) b (mem_univ _))

/-- **The gap theorem.** An analytic coordinatewise subring of `ℝ^m` of positive dimension has
dimension at least one. -/
theorem gap_of_multDecay (hdecay : MultDecay) (m : ℕ) : Gap m := by
  intro B hB hpos
  rcases m.eq_zero_or_pos with rfl | hm
  · rw [dimH_subsingleton (fun x _ y _ => Subsingleton.elim x y)] at hpos
    exact absurd hpos (lt_irrefl _)
  rw [← dimH_adj] at hpos ⊢
  obtain ⟨d, hd0, hd⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hpos
  have hd0' : (0 : ℝ) < d := by exact_mod_cast hd0
  obtain ⟨K, hKB, hK, μ, hμ, hμK, C, hC, hb⟩ := exists_frostman_ball (analyticSet_adj hB) hd0'
    (by rwa [ENNReal.ofReal_coe_nnreal])
  -- translate into the positive orthant
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  obtain ⟨n, hn⟩ := exists_nat_ge (|r| + 1)
  set v : Fin m → ℝ := (n : Fin m → ℝ) with hv
  have hvi : ∀ i, v i = n := fun i => by simp [hv]
  set f : (Fin m → ℝ) → Fin m → ℝ := fun x => x + v with hf
  have hfc : Continuous f := by fun_prop
  have hKi : ∀ x ∈ K, ∀ i, |x i| ≤ |r| := fun x hx i => by
    have h1 := hr hx
    rw [mem_closedBall, dist_zero_right] at h1
    exact ((norm_le_pi_norm x i).trans h1).trans (le_abs_self r)
  have hprob : IsProbabilityMeasure (μ.map f) :=
    (Measure.isProbabilityMeasure_map_iff hfc.measurable.aemeasurable).2 hμ
  have key : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ENNReal.ofReal (1 - ρ) ≤ dimH (adj B : Set (Fin m → ℝ)) := by
    intro ρ hρ0 hρ1
    refine gap_core hdecay hm (adj B) (one_mem_adj B) (K₀ := f '' K) ?_ (hK.image hfc)
      (μ := ⟨μ.map f, inferInstance⟩) ?_ ?_ (L := 2 * n) ?_ ?_ hd0' ⟨C, hC, fun x s hs => ?_⟩ hρ0 hρ1
    · rintro _ ⟨x, hx, rfl⟩
      have hn1 : (n : Fin m → ℝ) ∈ adj B := by
        have := nsmul_mem (one_mem_adj B) n
        rwa [nsmul_one] at this
      exact add_mem (hKB hx) hn1
    · rw [← ENNReal.coe_inj]
      exact (FiniteMeasure.ennreal_mass (μ := ⟨μ.map f, inferInstance⟩)).trans hprob.measure_univ
    · change μ.map f (f '' K)ᶜ = 0
      rw [Measure.map_apply hfc.measurable (hK.image hfc).measurableSet.compl]
      exact measure_mono_null (fun x hx hxK => hx (mem_image_of_mem f hxK)) hμK
    · have : (1 : ℝ) ≤ n := by linarith [abs_nonneg r]
      have : 1 ≤ n := by exact_mod_cast this
      omega
    · rintro _ ⟨x, hx, rfl⟩ i
      have h1 := abs_le.1 (hKi x hx i)
      change x i + v i ∈ _
      rw [hvi]; push_cast
      constructor <;> linarith [h1.1, h1.2]
    · change μ.map f (closedBall x s) ≤ _
      rw [Measure.map_apply hfc.measurable measurableSet_closedBall]
      have : f ⁻¹' closedBall x s = closedBall (x - v) s := by
        ext y
        simp only [hf, mem_preimage, mem_closedBall, dist_eq_norm]
        rw [show y + v - x = y - (x - v) by abel]
      rw [this]; exact hb _ s hs
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  rcases le_or_gt 1 ε with h1 | h1
  · exact (show (1 : ℝ≥0∞) ≤ ε by exact_mod_cast h1).trans le_add_self
  · have h2 := key ε hε (by exact_mod_cast h1)
    calc (1 : ℝ≥0∞) = ENNReal.ofReal (1 - ε) + ε := by
          rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add (by
            have : (ε : ℝ) < 1 := by exact_mod_cast h1
            linarith) ε.coe_nonneg]
          simp
      _ ≤ _ := by gcongr

end

end MauldinMatrixSubrings
