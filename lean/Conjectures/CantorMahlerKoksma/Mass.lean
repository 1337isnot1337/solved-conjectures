import Conjectures.CantorMahlerKoksma.Scheme
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.UniformOn
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Algebra.AlgebraicCard

/-!
# Uniform random free digits

The free digits are chosen independently and uniformly from `A`. The mass of an interval is bounded
by the number of free positions among the corresponding digits.
-/

namespace CantorMahlerKoksma

open Finset Filter Topology MeasureTheory
open scoped ENNReal

noncomputable section

/-- The dimension `log |A| / log b` of the digit set. -/
def sdim (b : ℕ) (A : Finset ℕ) : ℝ := Real.logb b A.card

theorem two_le_card {b c : ℕ} {A : Finset ℕ} (h : DigitCondition b A c) : 2 ≤ A.card := by
  obtain ⟨a, ha, a', ha', e⟩ := h.one_mem
  have := h.pos
  exact Finset.one_lt_card.2 ⟨a, ha, a', ha', by omega⟩

theorem sdim_pos {b c : ℕ} {A : Finset ℕ} (h : DigitCondition b A c) : 0 < sdim b A :=
  Real.logb_pos (by exact_mod_cast h.two_le) (by exact_mod_cast two_le_card h)

theorem sdim_le_one {b c : ℕ} {A : Finset ℕ} (h : DigitCondition b A c) : sdim b A ≤ 1 := by
  have hb : (1 : ℝ) < b := by exact_mod_cast h.two_le
  have h2 := two_le_card h
  have : A.card ≤ b := by
    simpa using card_le_card (fun a ha => mem_range.2 (h.subset a ha) : A ⊆ range b)
  rw [sdim, Real.logb_le_iff_le_rpow hb (by exact_mod_cast (by omega : 0 < A.card)), Real.rpow_one]
  exact_mod_cast this

theorem rpow_sdim {b c : ℕ} {A : Finset ℕ} (h : DigitCondition b A c) (n : ℕ) :
    (b : ℝ) ^ (-(sdim b A * n)) = ((A.card : ℝ)⁻¹) ^ n := by
  have hb : (1 : ℝ) < b := by exact_mod_cast h.two_le
  have h2 := two_le_card h
  rw [Real.rpow_neg (by linarith), Real.rpow_mul (by linarith), sdim,
    Real.rpow_logb (by linarith) hb.ne' (by exact_mod_cast (by omega : 0 < A.card)),
    Real.rpow_natCast, inv_pow]

/-- The uniform product measure on sequences of digits. -/
def mu (A : Finset ℕ) : Measure (ℕ → A) :=
  Measure.infinitePi fun _ => ProbabilityTheory.uniformOn (Set.univ : Set A)

theorem uniform_prob {b c : ℕ} {A : Finset ℕ} (h : DigitCondition b A c) :
    IsProbabilityMeasure (ProbabilityTheory.uniformOn (Set.univ : Set A)) := by
  have : 0 < A.card := by have := two_le_card h; omega
  obtain ⟨a, ha⟩ := card_pos.1 this
  exact ProbabilityTheory.isProbabilityMeasure_uniformOn Set.finite_univ ⟨⟨a, ha⟩, trivial⟩

theorem mu_prob {b c : ℕ} {A : Finset ℕ} (h : DigitCondition b A c) :
    IsProbabilityMeasure (mu A) := by
  have := uniform_prob h
  unfold mu; infer_instance

theorem mu_box {b c : ℕ} {A : Finset ℕ} (h : DigitCondition b A c) (F : Finset ℕ) (w : ℕ → A) :
    mu A {ω | ∀ i ∈ F, ω i = w i} = ENNReal.ofReal ((b : ℝ) ^ (-(sdim b A * F.card))) := by
  have := uniform_prob h
  have e : {ω : ℕ → A | ∀ i ∈ F, ω i = w i} = Set.pi (F : Set ℕ) fun i => {w i} := by
    ext ω; simp [Set.mem_pi]
  have hA : (0 : ℝ) < A.card := by have := two_le_card h; exact_mod_cast (by omega : 0 < A.card)
  rw [e, mu, Measure.infinitePi_pi _ fun i _ => measurableSet_singleton _, rpow_sdim h,
    ENNReal.ofReal_pow (by positivity)]
  refine prod_eq_pow_card fun i _ => ?_
  rw [ProbabilityTheory.uniformOn_univ, Measure.count_singleton, ENNReal.ofReal_inv_of_pos hA]
  simp

namespace Scheme

variable {b c : ℕ} {A : Finset ℕ} {U Λ s R : ℕ → ℝ}
  {G : ∀ k : ℕ+, Gadget b A c k (U k) (Λ k) (s k) (R k)} (P : Scheme b A c U Λ s R G)

open Classical in
/-- The free positions among the first `n`. -/
def freeSet (n : ℕ) : Finset ℕ := (Icc 1 n).filter P.Free

variable (h : DigitCondition b A c)
include h

theorem mass_prefix (n m : ℕ) : mu A {ω | pre b (P.digits ω) n = m} ≤
    ENNReal.ofReal ((b : ℝ) ^ (-(sdim b A * (P.freeSet n).card))) := by
  classical
  rcases Set.eq_empty_or_nonempty {ω : ℕ → A | pre b (P.digits ω) n = m} with h0 | ⟨ω0, h0⟩
  · rw [h0, measure_empty]; exact zero_le
  · rw [← mu_box h (P.freeSet n) ω0]
    refine measure_mono fun ω hω i hi => ?_
    obtain ⟨hi1, hi2⟩ := mem_filter.1 hi
    have := pre_inj (P.digits_lt h ω) (P.digits_lt h ω0) n (hω.trans h0.symm) i
      (mem_Icc.1 hi1).1 (mem_Icc.1 hi1).2
    rw [P.digits_free hi2, P.digits_free hi2] at this
    exact Subtype.ext this

theorem pre_bounds (ω : ℕ → A) (n : ℕ) : (pre b (P.digits ω) n : ℝ) ≤ P.point ω * (b : ℝ) ^ n ∧
    P.point ω * (b : ℝ) ^ n ≤ pre b (P.digits ω) n + 1 := by
  have hb := h.two_le
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  have h1 := val_eq_pre hb (P.digits_lt h ω) n
  have h2 := val_mem hb (D := fun i => P.digits ω (i + n)) fun i => P.digits_lt h ω _
  rw [eq_div_iff (by positivity)] at h1
  rw [point, h1]
  constructor <;> linarith [h2.1, h2.2]

/-- **Mass of an interval.** -/
theorem mass_interval (n : ℕ) (p : ℝ) :
    mu A {ω | p ≤ P.point ω ∧ P.point ω ≤ p + ((b : ℝ) ^ n)⁻¹} ≤
      ENNReal.ofReal (3 * (b : ℝ) ^ (-(sdim b A * (P.freeSet n).card))) := by
  have hb := h.two_le
  have hb0 : (0 : ℝ) < b := by exact_mod_cast (by omega : 0 < b)
  set q := p * (b : ℝ) ^ n with hq
  set m0 := ⌈q - 1⌉₊ with hm0
  have hsub : {ω : ℕ → A | p ≤ P.point ω ∧ P.point ω ≤ p + ((b : ℝ) ^ n)⁻¹} ⊆
      ⋃ m ∈ Icc m0 (m0 + 2), {ω | pre b (P.digits ω) n = m} := by
    rintro ω ⟨h1, h2⟩
    obtain ⟨h3, h4⟩ := P.pre_bounds h ω n
    have h5 : q ≤ P.point ω * (b : ℝ) ^ n := by rw [hq]; gcongr
    have h6 : P.point ω * (b : ℝ) ^ n ≤ q + 1 := by
      calc _ ≤ (p + ((b : ℝ) ^ n)⁻¹) * (b : ℝ) ^ n := by gcongr
        _ = _ := by rw [hq]; field_simp
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop, exists_eq_right', mem_Icc]
    constructor
    · exact Nat.ceil_le.2 (by linarith)
    · have h7 := Nat.le_ceil (q - 1)
      rw [← hm0] at h7
      have : (pre b (P.digits ω) n : ℝ) ≤ (m0 + 2 : ℕ) := by push_cast; linarith
      exact_mod_cast this
  calc _ ≤ ∑ m ∈ Icc m0 (m0 + 2), mu A {ω | pre b (P.digits ω) n = m} :=
        (measure_mono hsub).trans (measure_biUnion_finset_le _ _)
    _ ≤ ∑ m ∈ Icc m0 (m0 + 2), ENNReal.ofReal ((b : ℝ) ^ (-(sdim b A * (P.freeSet n).card))) :=
        sum_le_sum fun m _ => P.mass_prefix h n m
    _ = _ := by
        rw [sum_const, ENNReal.ofReal_mul (by norm_num)]
        have : (Icc m0 (m0 + 2)).card = 3 := by rw [Nat.card_Icc]; omega
        rw [this, nsmul_eq_mul]; norm_num

/-- The measure has no atoms once there are infinitely many free positions. -/
theorem no_atom (hN : Tendsto (fun n => (P.freeSet n).card) atTop atTop) (p : ℝ) :
    mu A {ω | P.point ω = p} = 0 := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast h.two_le
  have hs := sdim_pos h
  have h1 : Tendsto (fun n => ENNReal.ofReal (3 * (b : ℝ) ^ (-(sdim b A * (P.freeSet n).card))))
      atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal ?_
    have h2 : Tendsto (fun n => sdim b A * ((P.freeSet n).card : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.comp hN).const_mul_atTop hs
    have h3 := ((tendsto_rpow_atBot_of_base_gt_one _ hb1).comp (tendsto_neg_atTop_atBot.comp h2)).const_mul 3
    simpa using h3
  refine le_antisymm (ge_of_tendsto' h1 fun n => ?_) zero_le
  refine (measure_mono fun ω hω => ?_).trans (P.mass_interval h n p)
  rw [Set.mem_ofPred_eq] at hω ⊢
  rw [hω]; exact ⟨le_rfl, by simp⟩

/-- Almost every point is transcendental. -/
theorem ae_transcendental (hN : Tendsto (fun n => (P.freeSet n).card) atTop atTop) :
    mu A {ω | ¬ Transcendental ℚ (P.point ω)} = 0 := by
  have h1 : {ω : ℕ → A | ¬ Transcendental ℚ (P.point ω)} =
      ⋃ p ∈ {p : ℝ | IsAlgebraic ℚ p}, {ω | P.point ω = p} := by
    ext ω; simp [Transcendental]
  rw [h1, measure_biUnion_null_iff (Algebraic.countable ℚ ℝ)]
  exact fun p _ => P.no_atom h hN p

/-- **Lower bound for the Hausdorff dimension.** -/
theorem le_dimH {θ C : ℝ} (hθ : 0 < θ) (hN : ∀ n : ℕ, θ * n - C ≤ (P.freeSet n).card) {E : Set ℝ}
    (hE : mu A {ω | P.point ω ∈ E} ≠ 0) : ENNReal.ofReal (sdim b A * θ) ≤ dimH E := by
  have hb1 : (1 : ℝ) < b := by exact_mod_cast h.two_le
  have hb0 : (0 : ℝ) < b := by linarith
  have hs := sdim_pos h
  set d := sdim b A * θ with hd
  have hd0 : 0 < d := by positivity
  set m : OuterMeasure ℝ := OuterMeasure.map P.point (mu A).toOuterMeasure with hm
  have hmS : ∀ S, m S = mu A {ω | P.point ω ∈ S} := fun S => rfl
  set K : ℝ := 3 * (b : ℝ) ^ (sdim b A * C) * (b : ℝ) ^ d with hK
  have hK0 : 0 < K := by positivity
  have hmass : ∀ (n : ℕ) (S : Set ℝ), Metric.ediam S ≤ ENNReal.ofReal ((b : ℝ) ^ n)⁻¹ →
      m S ≤ ENNReal.ofReal (3 * (b : ℝ) ^ (sdim b A * C) * (b : ℝ) ^ (-(d * n))) := by
    intro n S hS
    rcases S.eq_empty_or_nonempty with rfl | ⟨y0, hy0⟩
    · simp
    have hbdd : BddBelow S := by
      refine ⟨y0 - ((b : ℝ) ^ n)⁻¹, fun y hy => ?_⟩
      have h1 := (Metric.edist_le_ediam_of_mem hy0 hy).trans hS
      rw [edist_dist, ENNReal.ofReal_le_ofReal_iff (by positivity), Real.dist_eq] at h1
      linarith [le_abs_self (y0 - y)]
    rw [hmS]
    calc _ ≤ mu A {ω | sInf S ≤ P.point ω ∧ P.point ω ≤ sInf S + ((b : ℝ) ^ n)⁻¹} := by
          refine measure_mono fun ω hω => ⟨csInf_le hbdd hω, ?_⟩
          rw [← sub_le_iff_le_add]
          refine le_csInf ⟨y0, hy0⟩ fun y hy => ?_
          have h1 := (Metric.edist_le_ediam_of_mem (show P.point ω ∈ S from hω) hy).trans hS
          rw [edist_dist, ENNReal.ofReal_le_ofReal_iff (by positivity), Real.dist_eq] at h1
          linarith [le_abs_self (P.point ω - y)]
      _ ≤ _ := P.mass_interval h n _
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [mul_assoc, ← Real.rpow_add hb0]
          refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb1.le ?_) (by norm_num)
          have := mul_le_mul_of_nonneg_left (hN n) hs.le
          rw [hd]; linarith
  have bound : ∀ S : Set ℝ, Metric.ediam S ≤ 1 → m S ≤ ENNReal.ofReal K * Metric.ediam S ^ d := by
    intro S hS
    rcases eq_or_ne (Metric.ediam S) 0 with h0 | h0
    · have hlim : Tendsto (fun n : ℕ => ENNReal.ofReal
          (3 * (b : ℝ) ^ (sdim b A * C) * (b : ℝ) ^ (-(d * n)))) atTop (𝓝 0) := by
        rw [← ENNReal.ofReal_zero]
        refine ENNReal.tendsto_ofReal ?_
        have h3 := ((tendsto_rpow_atBot_of_base_gt_one _ hb1).comp (tendsto_neg_atTop_atBot.comp
          (tendsto_natCast_atTop_atTop.const_mul_atTop hd0))).const_mul (3 * (b : ℝ) ^ (sdim b A * C))
        simpa using h3
      have : m S ≤ 0 := ge_of_tendsto' hlim fun n => hmass n S (by rw [h0]; exact zero_le)
      exact this.trans zero_le
    · have hfin : Metric.ediam S ≠ ∞ := ne_top_of_le_ne_top ENNReal.one_ne_top hS
      set D := (Metric.ediam S).toReal with hD
      have hD0 : 0 < D := ENNReal.toReal_pos h0 hfin
      have hD1 : D ≤ 1 := by
        have := ENNReal.toReal_mono ENNReal.one_ne_top hS; simpa using this
      have hDe : Metric.ediam S = ENNReal.ofReal D := (ENNReal.ofReal_toReal hfin).symm
      obtain ⟨n, n1, n2⟩ := exists_nat_pow_near_of_lt_one hD0 hD1 (y := (b : ℝ)⁻¹) (by positivity)
        (inv_lt_one_of_one_lt₀ hb1)
      refine (hmass n S (by rw [hDe, ← inv_pow]; exact ENNReal.ofReal_le_ofReal n2)).trans ?_
      rw [hDe, ENNReal.ofReal_rpow_of_pos hD0, ← ENNReal.ofReal_mul hK0.le]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [hK, mul_assoc _ ((b : ℝ) ^ d)]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      have h4 : (b : ℝ) ^ (-(d * n)) = (b : ℝ) ^ d * (((b : ℝ)⁻¹) ^ (n + 1)) ^ d := by
        rw [inv_pow, ← Real.rpow_natCast, ← Real.rpow_neg hb0.le, ← Real.rpow_mul hb0.le,
          ← Real.rpow_add hb0]
        congr 1; push_cast; ring
      rw [h4]; gcongr
  have hC0 : ENNReal.ofReal K ≠ 0 := by rw [Ne, ENNReal.ofReal_eq_zero, not_le]; exact hK0
  have hle : (ENNReal.ofReal K)⁻¹ • m ≤ OuterMeasure.mkMetric (X := ℝ) fun r => r ^ d := by
    refine OuterMeasure.le_mkMetric _ _ 1 one_pos fun S hS => ?_
    calc (ENNReal.ofReal K)⁻¹ * m S
        ≤ (ENNReal.ofReal K)⁻¹ * (ENNReal.ofReal K * Metric.ediam S ^ d) := by
          gcongr; exact bound S hS
      _ = Metric.ediam S ^ d := ENNReal.inv_mul_cancel_left hC0 ENNReal.ofReal_ne_top
  have hpos : Measure.hausdorffMeasure d E ≠ 0 := by
    have h1 := hle E
    rw [← Measure.mkMetric_toOuterMeasure] at h1
    have h2 : (ENNReal.ofReal K)⁻¹ * m E ≤ Measure.hausdorffMeasure d E := h1
    intro h0
    rw [h0, nonpos_iff_eq_zero, mul_eq_zero, hmS] at h2
    exact h2.elim (ENNReal.inv_ne_zero.2 ENNReal.ofReal_ne_top) hE
  exact le_dimH_of_hausdorffMeasure_ne_zero (d := d.toNNReal) (s := E)
    (by rwa [Real.coe_toNNReal d hd0.le])

end Scheme

end

end CantorMahlerKoksma
