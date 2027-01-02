import Conjectures.RelayInitialSlope.Rates
import Conjectures.RelayInitialSlope.Test
import Mathlib.Analysis.Calculus.Deriv.Basic

/-!
# The block identities and the criterion for unit slope

Identity (3) writes the loss of a block input as a divergence plus the gaps. Identity (4) writes the
gain of a report. A family of tests whose losses are negligible against the cost of the report gives
unit initial slope.
-/

set_option linter.unusedSectionVars false

open Finset Filter Topology
open scoped Classical

namespace RelayInitialSlope

lemma dv_piLaw {ι S : Type*} [Fintype ι] [DecidableEq ι] [Fintype S] {w q : ι → S → ℝ}
    (hw : ∀ i, IsLaw (w i)) (h : ∀ i s, w i s ≠ 0 → q i s ≠ 0) :
    dv (piLaw w) (piLaw q) = ∑ i, dv (w i) (q i) := by
  have h1 : ∀ s, piLaw w s * Real.logb 2 (piLaw w s / piLaw q s) =
      ∑ i, piLaw w s * Real.logb 2 (w i (s i) / q i (s i)) := fun s => by
    by_cases h0 : piLaw w s = 0
    · simp [h0]
    · have h2 := fun i => prod_ne_zero_iff.1 h0 i (mem_univ i)
      rw [← mul_sum]
      congr 1
      unfold piLaw
      rw [← prod_div_distrib, Real.logb_prod _ _ fun i _ => div_ne_zero (h2 i) (h i _ (h2 i))]
  unfold dv
  rw [sum_congr rfl fun s _ => h1 s, sum_comm]
  exact sum_congr rfl fun i _ => piLaw_one hw i fun a => Real.logb 2 (w i a / q i a)

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {W : X → Y → ℝ} {V : X → Z → ℝ}
  {Ps : X → ℝ}

section
variable (hW : IsChannel W) (hPs : CapacityAchieving W Ps)
include hW hPs

/-- **Identity (3).** The loss `n C - I(X^n; Y^n)` is the divergence of the output block from the
product reference plus the expected gaps. -/
theorem block_loss {n : ℕ} {P : (Fin n → X) → ℝ} (hP : IsLaw P) :
    n * mutInfo Ps W - mutInfo P (blk W) =
      dv (out P (blk W)) (piLaw fun _ => out Ps W) + ∑ x, P x * ∑ i, gapAt W Ps (x i) := by
  have hq : ∀ x y, W x y ≠ 0 → out Ps W y ≠ 0 := fun x y h => (out_pos_of_row hW hPs h).ne'
  rw [mutInfo_golden hP (blk_isChannel hW) (q := piLaw fun _ => out Ps W) fun x y _ h =>
    prod_ne_zero_iff.2 fun i _ => hq _ _ (prod_ne_zero_iff.1 h i (mem_univ i))]
  have h1 : ∀ x : Fin n → X, dv (blk W x) (piLaw fun _ => out Ps W) =
      n * mutInfo Ps W - ∑ i, gapAt W Ps (x i) := fun x => by
    rw [show blk W x = piLaw fun i => W (x i) from rfl, dv_piLaw (fun i => hW (x i))
      fun i s => hq _ _]
    unfold gapAt
    simp [sum_sub_distrib]
  simp only [h1, mul_sub, sum_sub_distrib, ← sum_mul, hP.sum_one]; ring

variable (hV : IsChannel V)
include hV

/-- **Identity (4).** The gain of a report over `n C`. -/
theorem block_gain {n : ℕ} {𝒥 : Type*} [Fintype 𝒥] {P : (Fin n → X) → ℝ} (hP : IsLaw P)
    (J : (Fin n → Z) → 𝒥) :
    reportInfo P (blk W) (blk V) J - n * mutInfo Ps W = reportCost P (blk W) (blk V) J -
      reportNoise P (blk W) (blk V) J - (n * mutInfo Ps W - mutInfo P (blk W)) := by
  rw [reportInfo_eq (blk_isChannel hW) (blk_isChannel hV) hP]; ring

lemma mutInfo_nonneg {P : X → ℝ} (hP : IsLaw P) : 0 ≤ mutInfo P W :=
  MI_nonneg (ioLaw_isLaw hP hW) _ _

/-- A block test gives a lower bound of the capacity for small pipe rates. -/
theorem capacity_ge_of_test [Nonempty X] {n : ℕ} (hn : 0 < n) {𝒥 : Type*} [Fintype 𝒥]
    {P : (Fin n → X) → ℝ} (hP : IsLaw P) (J : (Fin n → Z) → 𝒥) {ε : ℝ} (ε0 : 0 < ε) (ε1 : ε < 1)
    (hc : 0 < reportCost P (blk W) (blk V) J)
    (h : n * mutInfo Ps W - mutInfo P (blk W) + reportNoise P (blk W) (blk V) J ≤
      ε * reportCost P (blk W) (blk V) J) {R : ℝ} (R0 : 0 < R)
    (hR : R ≤ reportCost P (blk W) (blk V) J / n) :
    mutInfo Ps W + (1 - ε) ^ 2 * R ≤ capacity W V R := by
  have hg := block_gain hW hPs hV hP J
  set c := reportCost P (blk W) (blk V) J
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have C0 := mutInfo_nonneg hW hPs hV hPs.1
  have e0 : 0 < 1 - ε := by linarith
  rw [le_div_iff₀ n0] at hR
  set θ := (1 - ε) * (R * n / c)
  have θ0 : 0 ≤ θ := by positivity
  have t1 : R * n / c ≤ 1 := by rw [div_le_one hc]; exact hR
  have θ1 : θ ≤ 1 := by
    have : 0 ≤ R * n / c := by positivity
    nlinarith
  have hcost : θ * (c / n) = (1 - ε) * R := by simp only [θ]; field_simp
  have hlow : mutInfo Ps W + (1 - ε) ^ 2 * R ≤
      θ * (reportInfo P (blk W) (blk V) J / n) + (1 - θ) * mutInfo Ps W := by
    have h1 : (1 - ε) * c ≤ reportInfo P (blk W) (blk V) J - n * mutInfo Ps W := by
      rw [hg]; linarith
    have h2 := mul_le_mul_of_nonneg_left h1 (div_nonneg θ0 n0.le)
    have h3 : θ / n * ((1 - ε) * c) = (1 - ε) ^ 2 * R := by
      calc _ = (1 - ε) * (θ * (c / n)) := by ring
        _ = _ := by rw [hcost]; ring
    have h4 : θ / n * (reportInfo P (blk W) (blk V) J - n * mutInfo Ps W) =
        θ * (reportInfo P (blk W) (blk V) J / n) - θ * mutInfo Ps W := by field_simp
    rw [h3, h4] at h2; linarith
  refine le_of_forall_lt fun r hr => ?_
  have hpos : 0 < mutInfo Ps W + (1 - ε) ^ 2 * R := by positivity
  obtain ⟨r', h1, h2⟩ := exists_between (max_lt hr hpos)
  exact (le_max_left _ _).trans_lt (h1.trans_le ((achievable_block hW hV hn hP J hPs.1 θ0 θ1
    ((le_max_right _ _).trans h1.le) (by rw [hcost]; nlinarith) (h2.trans_le hlow)).le_capacity
      hW hV))

/-- **The criterion for unit slope.** If the loss `Δ` and the entropy of the report given the input
are negligible against the entropy of the report given the destination block, the capacity has right
derivative one at zero. -/
theorem unit_slope_of_tests [Nonempty X]
    (h : ∀ ε > 0, ∃ n : ℕ, 0 < n ∧ ∃ P : (Fin n → X) → ℝ, IsLaw P ∧ ∃ J : (Fin n → Z) → Bool,
      0 < reportCost P (blk W) (blk V) J ∧
      n * mutInfo Ps W - mutInfo P (blk W) + reportNoise P (blk W) (blk V) J ≤
        ε * reportCost P (blk W) (blk V) J) :
    HasDerivWithinAt (capacity W V) 1 (Set.Ici 0) 0 := by
  rw [hasDerivWithinAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro c hc
  obtain ⟨n, hn, P, hP, J, hcost, hle⟩ := h (min (c / 2) (1 / 2)) (lt_min (by linarith) (by norm_num))
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hnhds : Set.Iic (reportCost P (blk W) (blk V) J / n) ∈ 𝓝[Set.Ici 0] (0 : ℝ) :=
    mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (by positivity))
  filter_upwards [hnhds, self_mem_nhdsWithin] with R h1 h2
  rw [capacity_zero hW hV hPs]
  simp only [sub_zero, smul_eq_mul, mul_one, Real.norm_eq_abs]
  rcases (Set.mem_Ici.1 h2).eq_or_lt with h3 | h3
  · rw [← h3, capacity_zero hW hV hPs]; simp
  · have a1 := capacity_le_add hW hV hPs h3.le
    have a2 := capacity_ge_of_test hW hPs hV hn hP J (ε := min (c / 2) (1 / 2))
      (lt_min (by linarith) (by norm_num)) ((min_le_right _ _).trans_lt (by norm_num)) hcost hle h3 h1
    have a3 : 1 - c ≤ (1 - min (c / 2) (1 / 2)) ^ 2 := by
      have := min_le_left (c / 2) (1 / 2 : ℝ)
      nlinarith [sq_nonneg (min (c / 2) (1 / 2 : ℝ))]
    have a4 := mul_le_mul_of_nonneg_right a3 h3.le
    rw [abs_of_pos h3, abs_le]
    constructor
    · linarith
    · have : 0 ≤ c * R := by positivity
      linarith

end

end RelayInitialSlope
