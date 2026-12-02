import Conjectures.NemethSeberryShuFourthMoment
import Conjectures.NemethSeberryShuAntipodalSwap
import Conjectures.NemethSeberryShuAsymptoticReduction
import Conjectures.NemethSeberryShuQuadratic

/-!
# Quantitative `O(1 / p)` Fourier profiles for Németh–Seberry–Shu

Completes the Lean formalization of Section 1 of the written quadratic
refinement (`docs/nss/quadratic-refinement.md`), credited to Cinna Davis and
GPT-6.2 Astra:

1. Explicit integer-interval circle caps `sectorCap p m ⊆ ZMod p` (`m : Fin 12`)
   of cardinality at least `p / 60` (`120 ≤ p`), every element of which has
   real projection at least `24 / 25` along `sectorUnit m = exp(2π i m / 12)`.
2. Joint Bernoulli sampling (`select_fourth_moment_with_event`) combining the
   fourth-moment bulk bound with second-moment control of all 12 cap counts.
3. Exact-cardinality support repair (`repair_support`) followed by iterated
   antipodal swaps (`antipodal_swap_refinement`), yielding for every prime
   `q ≥ 680_000_000`, every dense row sum `k ∈ denseRowSums q`, and every
   `a ∈ [1/24, 1/12]` a support `S ⊆ ZMod q` of exact size `k` such that:
   - every non-zero normalized Fourier mode satisfies `‖k⁻¹ * supportFourier S l‖ ≤ 1 / 2`,
   - `‖k⁻¹ * supportFourier S 1 - a / (k / q)‖ ≤ 12 / q`, and
   - `|‖k⁻¹ * supportFourier S 1‖^2 - (a / (k / q))^2| +
        ∑_{l ∉ {0, 1, -1}} ‖k⁻¹ * supportFourier S l‖^4 ≤ 42_482_889 / q`.
-/

open Finset MeasureTheory
open scoped ComplexConjugate ENNReal NNReal

namespace NemethSeberryShu

noncomputable section

/-- Integer lower endpoint `⌈(m / 12) * p⌉` of the `m`-th circle cap. -/
def capStart (p : ℕ) (m : Fin 12) : ℕ :=
  (5 * m.val * p + 59) / 60

/-- Integer upper endpoint `⌊(m / 12 + 1 / 30) * p⌋` of the `m`-th circle cap. -/
def capEnd (p : ℕ) (m : Fin 12) : ℕ :=
  (5 * m.val + 2) * p / 60

/-- The `m`-th circle cap in `ZMod p`, defined as the image of `[capStart p m, capEnd p m]`. -/
def sectorCap (p : ℕ) [NeZero p] (m : Fin 12) : Finset (ZMod p) :=
  (Finset.Icc (capStart p m) (capEnd p m)).image (Nat.cast : ℕ → ZMod p)

private theorem capEnd_lt {p : ℕ} (hp : 1 ≤ p) (m : Fin 12) : capEnd p m < p := by
  fin_cases m <;> simp [capEnd] <;> omega

private theorem capStart_mul_ge (p : ℕ) (m : Fin 12) :
    5 * m.val * p ≤ 60 * capStart p m := by
  fin_cases m <;> simp [capStart] <;> omega

private theorem capEnd_mul_le (p : ℕ) (m : Fin 12) :
    60 * capEnd p m ≤ (5 * m.val + 2) * p := by
  fin_cases m <;> simp [capEnd] <;> omega

theorem sectorCap_card_ge {p : ℕ} [NeZero p] (hp : 120 ≤ p) (m : Fin 12) :
    p / 60 ≤ (sectorCap p m).card := by
  have hp1 : 1 ≤ p := by omega
  have hinj : Set.InjOn (Nat.cast : ℕ → ZMod p)
      (Finset.Icc (capStart p m) (capEnd p m) : Set ℕ) := by
    intro x hx y hy hxy
    have hx_lt : x < p := lt_of_le_of_lt (Finset.mem_Icc.mp hx).2 (capEnd_lt hp1 m)
    have hy_lt : y < p := lt_of_le_of_lt (Finset.mem_Icc.mp hy).2 (capEnd_lt hp1 m)
    have hv := congrArg ZMod.val hxy
    rwa [ZMod.val_natCast_of_lt hx_lt, ZMod.val_natCast_of_lt hy_lt] at hv
  unfold sectorCap
  rw [Finset.card_image_of_injOn hinj, Nat.card_Icc]
  fin_cases m <;> simp [capStart, capEnd] <;> omega

theorem sectorCap_align {p : ℕ} [NeZero p] (m : Fin 12) {s : ZMod p}
    (hs : s ∈ sectorCap p m) :
    (24 / 25 : ℝ) ≤ (ZMod.stdAddChar s * conj (sectorUnit m)).re := by
  unfold sectorCap at hs
  obtain ⟨j, hj_mem, rfl⟩ := Finset.mem_image.mp hs
  obtain ⟨hj_lo, hj_hi⟩ := Finset.mem_Icc.mp hj_mem
  have hp_pos : 0 < (p : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne p))
  have hp0 : (p : ℝ) ≠ 0 := hp_pos.ne'
  have hlo_nat : 5 * m.val * p ≤ 60 * j :=
    (capStart_mul_ge p m).trans (Nat.mul_le_mul_left 60 hj_lo)
  have hhi_nat : 60 * j ≤ (5 * m.val + 2) * p :=
    (Nat.mul_le_mul_left 60 hj_hi).trans (capEnd_mul_le p m)
  have hlo_real : (5 : ℝ) * (m.val : ℝ) * (p : ℝ) ≤ 60 * (j : ℝ) := by exact_mod_cast hlo_nat
  have hhi_real : 60 * (j : ℝ) ≤ (5 * (m.val : ℝ) + 2) * (p : ℝ) := by exact_mod_cast hhi_nat
  let δ : ℝ := (j : ℝ) / p - (m.val : ℝ) / 12
  have hδ0 : 0 ≤ δ := by
    dsimp [δ]
    rw [sub_nonneg, div_le_div_iff₀ (by norm_num : (0 : ℝ) < 12) hp_pos]
    linarith
  have hδ_hi : δ ≤ 1 / 30 := by
    dsimp [δ]
    apply (sub_le_iff_le_add).2
    rw [div_le_iff₀ hp_pos]
    linarith
  have hchar : ZMod.stdAddChar (j : ZMod p) =
      Complex.exp (((2 * Real.pi * ((j : ℝ) / p) : ℝ) : ℂ) * Complex.I) := by
    have hcast : (j : ZMod p) = ((j : ℤ) : ZMod p) := by simp
    rw [hcast, ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring
  have hconj : conj (sectorUnit m) =
      Complex.exp (((-(2 * Real.pi * (m.val : ℝ) / 12)) : ℝ) * Complex.I) := by
    unfold sectorUnit
    rw [← Circle.coe_inv_eq_conj, ← Circle.exp_neg, Circle.coe_exp]
  have hre : (ZMod.stdAddChar (j : ZMod p) * conj (sectorUnit m)).re =
      Real.cos (2 * Real.pi * δ) := by
    let φ : ℝ := 2 * Real.pi * δ
    rw [hchar, hconj, ← Complex.exp_add]
    have hexp : ((2 * Real.pi * ((j : ℝ) / p) : ℝ) : ℂ) * Complex.I +
        (((-(2 * Real.pi * (m.val : ℝ) / 12)) : ℝ) : ℂ) * Complex.I =
        (φ : ℂ) * Complex.I := by
      dsimp [φ, δ]
      push_cast
      ring
    have hcs_re : (Complex.exp ((φ : ℂ) * Complex.I)).re = Real.cos φ := by
      rw [Complex.exp_mul_I]
      have h1 : (Complex.cos (φ : ℂ)).re = Real.cos φ := by
        rw [← Complex.ofReal_cos, Complex.ofReal_re]
      have h2 : (Complex.sin (φ : ℂ) * Complex.I).re = 0 := by
        rw [← Complex.ofReal_sin, Complex.mul_re, Complex.ofReal_re, Complex.I_re,
          Complex.ofReal_im, Complex.I_im]
        ring
      rw [Complex.add_re, h1, h2, add_zero]
    rw [hexp, hcs_re]
  have hangle_lo : 0 ≤ 2 * Real.pi * δ := mul_nonneg (by positivity) hδ0
  have hangle_hi : 2 * Real.pi * δ ≤ 21 / 100 := by
    have hpi := Real.pi_lt_d2
    nlinarith
  have hsq : (2 * Real.pi * δ) ^ 2 ≤ (21 / 100 : ℝ) ^ 2 := by nlinarith
  have hcos := Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * δ)
  rw [hre]
  linarith

private def capIndicatorWeight (p : ℕ) [NeZero p] (m : Fin 12) (i : ZMod p) : ℂ :=
  if i ∈ sectorCap p m then 1 else 0

private theorem norm_capIndicatorWeight_le (p : ℕ) [NeZero p] (m : Fin 12) (i : ZMod p) :
    ‖capIndicatorWeight p m i‖ ≤ 1 := by
  unfold capIndicatorWeight
  split_ifs <;> simp

private theorem sum_capIndicatorWeight {p : ℕ} [NeZero p] (m : Fin 12) (T : Finset (ZMod p)) :
    (∑ i ∈ T, capIndicatorWeight p m i) = ((sectorCap p m ∩ T).card : ℂ) := by
  unfold capIndicatorWeight
  rw [← Finset.sum_filter]
  have hflt : (T.filter fun i => i ∈ sectorCap p m) = sectorCap p m ∩ T := by
    ext i
    simp [and_comm]
  rw [hflt, sum_const, nsmul_eq_mul, mul_one]

/-- Unnormalized quantitative Fourier sampling (`docs/nss/quadratic-refinement.md`, §1):
for every prime `p ≥ 30_000_000`, dense row sum `k`, and `a ∈ [1/24, 1/12]`, there
exists `S ⊆ ZMod p` with `S.card = k`, `‖supportFourier S 1 - a * p‖ < 4`, and
`∑_{l ∉ {0, 1, -1}} ‖supportFourier S l‖^4 ≤ 524_480 * p^3`. -/
theorem quantitative_unnormalized_fourier_sampling {p : ℕ} [Fact p.Prime]
    (hp_large : 30000000 ≤ p) (k : ℕ) (hk : k ≤ p) {a : ℝ}
    (hρ₀ : 1 / 3 ≤ (k : ℝ) / p) (hρ₁ : (k : ℝ) / p ≤ 2 / 3)
    (ha₀ : 1 / 24 ≤ a) (ha₁ : a ≤ 1 / 12) :
    ∃ S : Finset (ZMod p), S.card = k ∧
      ‖supportFourier S 1 - (a : ℂ) * (p : ℂ)‖ < 4 ∧
      (∑ l ∈ nonPeakBulkFrequencies p, ‖supportFourier S l‖ ^ 4) ≤ 524480 * (p : ℝ) ^ 3 := by
  let ρ : ℝ := (k : ℝ) / p
  let q : ZMod p → ℝ≥0 := fun i => (inclusionProbability ρ a i).toNNReal
  have hq_coe (i : ZMod p) : (q i : ℝ) = inclusionProbability ρ a i :=
    Real.coe_toNNReal _ (by linarith [(inclusionProbability_bounds hρ₀ hρ₁ ha₀ ha₁ i).1])
  have hq1 (i : ZMod p) : q i ≤ 1 := by
    apply NNReal.coe_le_coe.1
    rw [hq_coe i, NNReal.coe_one]
    exact (inclusionProbability_bounds hρ₀ hρ₁ ha₀ ha₁ i).2.trans (by norm_num)
  have hp_pos : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  let μ := bernoulliProduct q hq1
  let capVar (ω : ZMod p → Bool) : ℝ :=
    ∑ m : Fin 12, ‖centeredComplexSum q (capIndicatorWeight p m) ω‖ ^ 2
  let bad : Set (ZMod p → Bool) := {ω | 24 * (p : ℝ) ≤ capVar ω}
  have hbad : μ.real bad < 5 / 8 := by
    have hind_int : (∫ ω, bad.indicator (fun _ => (1 : ℝ)) ω ∂μ) = μ.real bad :=
      integral_indicator_one MeasurableSet.of_discrete
    have hpwise : ∀ ω : ZMod p → Bool,
        bad.indicator (fun _ => (1 : ℝ)) ω ≤ (24 * (p : ℝ))⁻¹ * capVar ω := by
      intro ω
      by_cases hm : ω ∈ bad
      · simp only [Set.indicator_of_mem hm]
        have hge : 24 * (p : ℝ) ≤ capVar ω := hm
        have hmul := mul_le_mul_of_nonneg_left hge (show 0 ≤ (24 * (p : ℝ))⁻¹ by positivity)
        have h24 : 24 * (p : ℝ) ≠ 0 := by positivity
        rwa [inv_mul_cancel₀ h24] at hmul
      · simp only [Set.indicator_of_notMem hm]
        exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sq_nonneg _)
    have hmono := integral_mono (Integrable.of_finite (μ := μ))
      (Integrable.of_finite (μ := μ)) hpwise
    rw [hind_int, integral_const_mul,
      integral_finsetSum univ (fun _ _ => Integrable.of_finite (μ := μ))] at hmono
    have hsum_le : (∑ m : Fin 12, ∫ ω, ‖centeredComplexSum q (capIndicatorWeight p m) ω‖ ^ 2 ∂μ) ≤
        12 * (p : ℝ) := by
      have hterm (m : Fin 12) :
          (∫ ω, ‖centeredComplexSum q (capIndicatorWeight p m) ω‖ ^ 2 ∂μ) ≤ (p : ℝ) := by
        simpa only [ZMod.card] using
          centeredComplexSum_second_moment_le q hq1 (norm_capIndicatorWeight_le p m)
      calc
        _ ≤ ∑ _m : Fin 12, (p : ℝ) := sum_le_sum fun m _ => hterm m
        _ = 12 * (p : ℝ) := by simp
    have hhalf : (24 * (p : ℝ))⁻¹ * (12 * (p : ℝ)) = 1 / 2 := by
      have hp0 : (p : ℝ) ≠ 0 := hp_pos.ne'
      field_simp
      norm_num
    have hle : μ.real bad ≤ 1 / 2 := by
      calc
        μ.real bad ≤ (24 * (p : ℝ))⁻¹ *
            (∑ m : Fin 12, ∫ ω, ‖centeredComplexSum q (capIndicatorWeight p m) ω‖ ^ 2 ∂μ) := hmono
        _ ≤ (24 * (p : ℝ))⁻¹ * (12 * (p : ℝ)) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = 1 / 2 := hhalf
    linarith
  obtain ⟨ω, hnot_bad, hY0, hY1, hYB⟩ :=
    select_fourth_moment_with_event q hq1 (nonPeakBulkFrequencies p) bad hbad
  let U := supportOfBool ω
  let E : ℝ := Real.sqrt (8 * (p : ℝ))
  let rp : ℝ := Real.sqrt (p : ℝ)
  have hrp_nn : 0 ≤ rp := Real.sqrt_nonneg _
  have hrp_sq : rp ^ 2 = (p : ℝ) := Real.sq_sqrt hp_pos.le
  have hE_sq : E ^ 2 = 8 * (p : ℝ) := Real.sq_sqrt (by positivity)
  have hE_le_3rp : E ≤ 3 * rp := by
    have hsq : E ^ 2 ≤ (3 * rp) ^ 2 := by
      rw [hE_sq]
      calc
        8 * (p : ℝ) ≤ 9 * (p : ℝ) := by linarith
        _ = 9 * rp ^ 2 := by rw [hrp_sq]
        _ = (3 * rp) ^ 2 := by ring
    exact le_of_sq_le_sq hsq (by positivity)
  have hY_eq (l : ZMod p) : centeredFourierSample q l ω =
      supportFourier U l - inclusionFourier ρ a l :=
    centeredFourierSample_eq_sub ρ a hρ₀ hρ₁ ha₀ ha₁ l ω
  have h1_ne0 : (1 : ZMod p) ≠ 0 := by
    have : Fact (1 < p) := ⟨by omega⟩
    exact one_ne_zero
  have hn1_ne0 : (-1 : ZMod p) ≠ 0 := neg_ne_zero.mpr h1_ne0
  have hn1_ne1 : (-1 : ZMod p) ≠ 1 := by
    rw [ne_eq, ZMod.neg_one_eq_one_iff]
    omega
  have hinc0 : inclusionFourier ρ a (0 : ZMod p) = (k : ℂ) := by
    have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
    unfold inclusionFourier
    rw [inclusionProbability_fourier]
    simp [ρ, Complex.ofReal_div, hp0, h1_ne0, hn1_ne0]
  have hinc1 : inclusionFourier ρ a (1 : ZMod p) = (a : ℂ) * (p : ℂ) := by
    unfold inclusionFourier
    rw [inclusionProbability_fourier]
    have hsum : (1 : ZMod p) + 1 ≠ 0 := fun h =>
      hn1_ne1 (eq_neg_of_add_eq_zero_left h).symm
    simp [h1_ne0, hsum]
  have hinc_bulk {l : ZMod p} (hl : l ∈ nonPeakBulkFrequencies p) :
      inclusionFourier ρ a l = 0 := by
    have hl1 : l ≠ -1 := (mem_erase.mp hl).1
    have hl2 : l ≠ 1 := (mem_erase.mp (mem_erase.mp hl).2).1
    have hl0 : l ≠ 0 := (mem_erase.mp (mem_erase.mp (mem_erase.mp hl).2).2).1
    have hadd : l + 1 ≠ 0 := fun h => hl1 (eq_neg_of_add_eq_zero_left h)
    have hsub : l - 1 ≠ 0 := sub_ne_zero.mpr hl2
    unfold inclusionFourier
    rw [inclusionProbability_fourier]
    simp [hl0, hadd, hsub]
  have hU0_norm : ‖(U.card : ℂ) - (k : ℂ)‖ ≤ E := by
    have hsup0 : supportFourier U 0 = (U.card : ℂ) := by
      simp [supportFourier, AddChar.map_zero_eq_one]
    rw [hY_eq 0, hsup0, hinc0, ← hE_sq] at hY0
    exact le_of_sq_le_sq hY0 (by positivity)
  have hsize : (((U.card - k) + (k - U.card) : ℕ) : ℝ) ≤ E := by
    have hcard_abs : (((U.card - k) + (k - U.card) : ℕ) : ℝ) = |(U.card : ℝ) - k| := by
      rcases le_total U.card k with h | h
      · have hr : (U.card : ℝ) ≤ k := by exact_mod_cast h
        rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_of_nonpos (sub_nonpos.2 hr)]
        ring
      · have hr : (k : ℝ) ≤ U.card := by exact_mod_cast h
        rw [Nat.sub_eq_zero_of_le h, Nat.add_zero, Nat.cast_sub h, abs_of_nonneg (sub_nonneg.2 hr)]
    rw [hcard_abs]
    simpa only [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] using hU0_norm
  have hU1_norm : ‖supportFourier U 1 - (a : ℂ) * (p : ℂ)‖ ≤ E := by
    rw [hY_eq 1, hinc1, ← hE_sq] at hY1
    exact le_of_sq_le_sq hY1 (by positivity)
  have hkp : k ≤ Fintype.card (ZMod p) := by simpa [ZMod.card] using hk
  obtain ⟨S₀, hS₀_card, hS₀_diff⟩ := repair_support U hkp
  have hmode (l i : ZMod p) : ‖ZMod.stdAddChar (l * i)‖ ≤ 1 := by
    simp [ZMod.stdAddChar_apply]
  have hS₀_step (l : ZMod p) : ‖supportFourier S₀ l - supportFourier U l‖ ≤ E :=
    (hS₀_diff (fun i => ZMod.stdAddChar (l * i)) (hmode l)).trans hsize
  have hS₀_1 : ‖(a : ℂ) * (p : ℂ) - supportFourier S₀ 1‖ ≤ 6 * rp := by
    rw [norm_sub_rev]
    have htri : supportFourier S₀ 1 - (a : ℂ) * (p : ℂ) =
        (supportFourier S₀ 1 - supportFourier U 1) +
          (supportFourier U 1 - (a : ℂ) * (p : ℂ)) := by abel
    have h2E : ‖supportFourier S₀ 1 - (a : ℂ) * (p : ℂ)‖ ≤ 2 * E := by
      rw [htri, two_mul]
      exact (norm_add_le _ _).trans (add_le_add (hS₀_step 1) hU1_norm)
    linarith
  let N : ℕ := ⌊6 * rp⌋₊
  have hN_gt : 6 * rp - 1 < (N : ℝ) := Nat.sub_one_lt_floor (6 * rp)
  have hN_le : (N : ℝ) ≤ 6 * rp := Nat.floor_le (by positivity)
  have hS₀_lt_N4 : ‖(a : ℂ) * (p : ℂ) - supportFourier S₀ 1‖ < (N : ℝ) + 4 := by
    linarith
  have hrp_large : 5400 ≤ rp := by
    have hsq : (5400 : ℝ) ^ 2 ≤ rp ^ 2 := by
      rw [hrp_sq]
      have : (30000000 : ℝ) ≤ p := by exact_mod_cast hp_large
      linarith
    exact le_of_sq_le_sq hsq (by positivity)
  have hp_vs_rp : 5040 * rp + 360 ≤ (p : ℝ) := by
    have hprod : 5400 * rp ≤ rp ^ 2 := by nlinarith
    rw [hrp_sq] at hprod
    linarith
  have hpool (m : Fin 12) :
      N ≤ (sectorCap p m ∩ S₀).card ∧ N ≤ (sectorCap p m \ S₀).card := by
    have hvar_lt : capVar ω < 24 * (p : ℝ) := lt_of_not_ge hnot_bad
    have hsingle : ‖centeredComplexSum q (capIndicatorWeight p m) ω‖ ^ 2 ≤ capVar ω := by
      dsimp only [capVar]
      exact single_le_sum
        (fun m' _ => sq_nonneg ‖centeredComplexSum q (capIndicatorWeight p m') ω‖) (mem_univ m)
    have hm_sq : ‖centeredComplexSum q (capIndicatorWeight p m) ω‖ ^ 2 ≤ (5 * rp) ^ 2 := by
      calc
        ‖centeredComplexSum q (capIndicatorWeight p m) ω‖ ^ 2 ≤ 24 * (p : ℝ) :=
          hsingle.trans hvar_lt.le
        _ ≤ 25 * (p : ℝ) := by linarith
        _ = 25 * rp ^ 2 := by rw [hrp_sq]
        _ = (5 * rp) ^ 2 := by ring
    have hm_norm : ‖centeredComplexSum q (capIndicatorWeight p m) ω‖ ≤ 5 * rp :=
      le_of_sq_le_sq hm_sq (by positivity)
    let μ_cap : ℝ := ∑ i ∈ sectorCap p m, inclusionProbability ρ a i
    have hsum_cap_eq : centeredComplexSum q (capIndicatorWeight p m) ω =
        ((((sectorCap p m ∩ U).card : ℝ) - μ_cap : ℝ) : ℂ) := by
      rw [centeredComplexSum_eq_sub, sum_capIndicatorWeight]
      have hq_sum : (∑ i : ZMod p, ((q i : ℝ) : ℂ) * capIndicatorWeight p m i) = (μ_cap : ℂ) := by
        unfold capIndicatorWeight
        simp_rw [hq_coe, mul_ite, mul_one, mul_zero, ← Finset.sum_filter,
          Finset.filter_mem_eq_inter, Finset.univ_inter]
        simp [μ_cap]
      rw [hq_sum]
      push_cast
      rfl
    have hU_cap_diff : |((sectorCap p m ∩ U).card : ℝ) - μ_cap| ≤ 5 * rp := by
      rw [hsum_cap_eq, Complex.norm_real, Real.norm_eq_abs] at hm_norm
      exact hm_norm
    have hS₀_U_cap : |((sectorCap p m ∩ S₀).card : ℝ) - ((sectorCap p m ∩ U).card : ℝ)| ≤ 3 * rp := by
      have hd := (hS₀_diff (capIndicatorWeight p m) (norm_capIndicatorWeight_le p m)).trans hsize
      rw [sum_capIndicatorWeight, sum_capIndicatorWeight, ← Complex.ofReal_natCast,
        ← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real,
        Real.norm_eq_abs] at hd
      exact hd.trans hE_le_3rp
    have hS₀_cap_diff : |((sectorCap p m ∩ S₀).card : ℝ) - μ_cap| ≤ 8 * rp := by
      have htri := abs_sub_le ((sectorCap p m ∩ S₀).card : ℝ)
        ((sectorCap p m ∩ U).card : ℝ) μ_cap
      linarith
    have hμ_lo : ((sectorCap p m).card : ℝ) / 6 ≤ μ_cap := by
      have hle : (∑ _i ∈ sectorCap p m, (1 / 6 : ℝ)) ≤ μ_cap :=
        sum_le_sum fun i _ => (inclusionProbability_bounds hρ₀ hρ₁ ha₀ ha₁ i).1
      simpa [nsmul_eq_mul, div_eq_mul_inv] using hle
    have hμ_hi : μ_cap ≤ 5 * ((sectorCap p m).card : ℝ) / 6 := by
      have hle : μ_cap ≤ ∑ _i ∈ sectorCap p m, (5 / 6 : ℝ) :=
        sum_le_sum fun i _ => (inclusionProbability_bounds hρ₀ hρ₁ ha₀ ha₁ i).2
      have hconst : (∑ _i ∈ sectorCap p m, (5 / 6 : ℝ)) = 5 * ((sectorCap p m).card : ℝ) / 6 := by
        rw [sum_const, nsmul_eq_mul]
        ring
      linarith
    have hcap_card_nat : p / 60 ≤ (sectorCap p m).card :=
      sectorCap_card_ge (by omega) m
    have hp_div : (p : ℝ) / 60 - 1 ≤ ((p / 60 : ℕ) : ℝ) := by
      have hdiv : p - 59 ≤ 60 * (p / 60) := by omega
      have hdiv_r : (p : ℝ) - 59 ≤ 60 * ((p / 60 : ℕ) : ℝ) := by
        have := (Nat.cast_le (α := ℝ)).mpr hdiv
        rw [Nat.cast_sub (by omega)] at this
        push_cast at this
        exact this
      linarith
    have hcap_card_r : (p : ℝ) / 60 - 1 ≤ ((sectorCap p m).card : ℝ) :=
      hp_div.trans (Nat.cast_le.mpr hcap_card_nat)
    have hpart : ((sectorCap p m ∩ S₀).card : ℝ) + ((sectorCap p m \ S₀).card : ℝ) =
        ((sectorCap p m).card : ℝ) := by
      exact_mod_cast Finset.card_inter_add_card_sdiff (sectorCap p m) S₀
    have habs := abs_le.mp hS₀_cap_diff
    have hin_r : (N : ℝ) ≤ ((sectorCap p m ∩ S₀).card : ℝ) := by linarith
    have hout_r : (N : ℝ) ≤ ((sectorCap p m \ S₀).card : ℝ) := by linarith
    exact ⟨Nat.cast_le.mp hin_r, Nat.cast_le.mp hout_r⟩
  obtain ⟨S, hScard, hS1_lt, hS_drift⟩ :=
    antipodal_swap_refinement (sectorCap p) (fun m _ hs => sectorCap_align m hs)
      N S₀ ((a : ℂ) * (p : ℂ)) hS₀_lt_N4 hpool
  refine ⟨S, hScard.trans hS₀_card, hS1_lt, ?_⟩
  have hterm (l : ZMod p) (hl : l ∈ nonPeakBulkFrequencies p) :
      ‖supportFourier S l‖ ^ 4 ≤
        8 * ((16 * rp) ^ 4 + ‖centeredFourierSample q l ω‖ ^ 4) := by
    have hU_eq : supportFourier U l = centeredFourierSample q l ω := by
      rw [hY_eq l, hinc_bulk hl, sub_zero]
    have hSU : ‖supportFourier S l - supportFourier U l‖ ≤ 16 * rp := by
      have hid : supportFourier S l - supportFourier U l =
          (supportFourier S l - supportFourier S₀ l) +
            (supportFourier S₀ l - supportFourier U l) := by abel
      rw [hid]
      have htri := (norm_add_le _ _).trans (add_le_add (hS_drift l) (hS₀_step l))
      linarith
    have htri : ‖supportFourier S l‖ ≤ 16 * rp + ‖centeredFourierSample q l ω‖ := by
      have hid : supportFourier S l =
          (supportFourier S l - supportFourier U l) + supportFourier U l := by abel
      have hn := norm_add_le (supportFourier S l - supportFourier U l) (supportFourier U l)
      rw [← hid] at hn
      rw [hU_eq] at hn hSU
      linarith
    exact (pow_le_pow_left₀ (norm_nonneg _) htri 4).trans (pow_four_add_le _ _)
  have hsum1 : (∑ l ∈ nonPeakBulkFrequencies p, ‖supportFourier S l‖ ^ 4) ≤
      ∑ l ∈ nonPeakBulkFrequencies p, 8 * ((16 * rp) ^ 4 + ‖centeredFourierSample q l ω‖ ^ 4) :=
    sum_le_sum hterm
  have hrp4 : (16 * rp) ^ 4 = 65536 * (p : ℝ) ^ 2 := by
    calc
      (16 * rp) ^ 4 = 65536 * (rp ^ 2) ^ 2 := by ring
      _ = 65536 * (p : ℝ) ^ 2 := by rw [hrp_sq]
  have hcardB : ((nonPeakBulkFrequencies p).card : ℝ) ≤ (p : ℝ) := by
    have : (nonPeakBulkFrequencies p).card ≤ Fintype.card (ZMod p) := Finset.card_le_univ _
    simpa only [ZMod.card] using (Nat.cast_le.mpr this)
  have hrew : (∑ l ∈ nonPeakBulkFrequencies p,
      8 * ((16 * rp) ^ 4 + ‖centeredFourierSample q l ω‖ ^ 4)) =
      8 * ((nonPeakBulkFrequencies p).card : ℝ) * (16 * rp) ^ 4 +
        8 * (∑ l ∈ nonPeakBulkFrequencies p, ‖centeredFourierSample q l ω‖ ^ 4) := by
    rw [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul]
    ring
  rw [hrew, hrp4] at hsum1
  have hcard_prod : 8 * ((nonPeakBulkFrequencies p).card : ℝ) * (65536 * (p : ℝ) ^ 2) ≤
      524288 * (p : ℝ) ^ 3 := by
    have hm := mul_le_mul_of_nonneg_right hcardB (show 0 ≤ 524288 * (p : ℝ) ^ 2 by positivity)
    linarith
  linarith

/-- Normalized quantitative Fourier profile existence (`docs/nss/quadratic-refinement.md`, §1):
for every prime `q ≥ 680_000_000`, every dense row sum `k ∈ denseRowSums q`, and
every `a ∈ [1/24, 1/12]`, there exists a support `S ⊆ ZMod q` of exact size `k`
whose normalized non-zero Fourier modes are bounded by `1 / 2` and whose combined
squared-modulus peak error and bulk fourth-power sum is at most `42_482_889 / q`. -/
theorem quantitative_fourier_profile_exists :
    ∃ C > (0 : ℝ), ∃ N : ℕ, ∀ q : Nat.Primes, N ≤ q.val →
      ∀ k : denseRowSums q.val, ∀ a ∈ Set.Icc (1 / 24 : ℝ) (1 / 12),
        ∃ S : Finset (ZMod q.val), S.card = k.val ∧
          (∀ l : ZMod q.val, l ≠ 0 → ‖(k.val : ℂ)⁻¹ * supportFourier S l‖ ≤ 1 / 2) ∧
          ‖(k.val : ℂ)⁻¹ * supportFourier S 1 -
              ((a / ((k.val : ℝ) / q.val) : ℝ) : ℂ)‖ ≤ 12 / (q.val : ℝ) ∧
          |‖(k.val : ℂ)⁻¹ * supportFourier S 1‖ ^ 2 -
              (a / ((k.val : ℝ) / q.val)) ^ 2| +
            (∑ l ∈ nonPeakBulkFrequencies q.val,
              ‖(k.val : ℂ)⁻¹ * supportFourier S l‖ ^ 4) ≤ C / (q.val : ℝ) := by
  refine ⟨42482889, by norm_num, 680000000, fun q hq k a ha => ?_⟩
  let p := q.val
  have : Fact p.Prime := ⟨q.property⟩
  have hp_pos : 0 < (p : ℝ) := by exact_mod_cast q.property.pos
  have hd := density_mem_denseRowInterval q.property.pos k.property
  obtain ⟨S, hScard, hS1_lt, hSB⟩ :=
    quantitative_unnormalized_fourier_sampling (p := p) (by omega) k.val
      (denseRowSums_lt q.property.two_le k.property).le hd.1 hd.2 ha.1 ha.2
  have hk_pos : 0 < (k.val : ℝ) := by
    have hh := (le_div_iff₀ hp_pos).1 hd.1
    linarith
  have hpk : (p : ℝ) ≤ 3 * (k.val : ℝ) := by
    have hh := (le_div_iff₀ hp_pos).1 hd.1
    linarith
  have hpeak_err : ‖(k.val : ℂ)⁻¹ * supportFourier S 1 -
      ((a / ((k.val : ℝ) / p) : ℝ) : ℂ)‖ ≤ 12 / (p : ℝ) := by
    have hscale : (k.val : ℂ)⁻¹ * ((a : ℂ) * (p : ℂ)) =
        ((a / ((k.val : ℝ) / p) : ℝ) : ℂ) := by
      have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp_pos.ne'
      have hkC : (k.val : ℂ) ≠ 0 := by exact_mod_cast hk_pos.ne'
      push_cast
      field_simp
    rw [← hscale, ← mul_sub, norm_mul, norm_inv, Complex.norm_natCast, ← div_eq_inv_mul]
    have hle1 : ‖supportFourier S 1 - (a : ℂ) * (p : ℂ)‖ / (k.val : ℝ) ≤ 4 / (k.val : ℝ) :=
      div_le_div_of_nonneg_right hS1_lt.le hk_pos.le
    have hle2 : 4 / (k.val : ℝ) ≤ 12 / (p : ℝ) :=
      (div_le_div_iff₀ hk_pos hp_pos).2 (by linarith)
    exact hle1.trans hle2
  let t : ℝ := a / ((k.val : ℝ) / p)
  have ht_nn : 0 ≤ t := div_nonneg (by linarith [ha.1]) (by linarith [hd.1])
  have ht_le : t ≤ 1 / 4 := (div_le_iff₀ (by linarith [hd.1])).2 (by linarith [ha.2, hd.1])
  have hp_ge : (680000000 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hq
  have h12_le : 12 / (p : ℝ) ≤ 1 / 4 := (div_le_iff₀ hp_pos).2 (by linarith)
  have hlam1_le : ‖(k.val : ℂ)⁻¹ * supportFourier S 1‖ ≤ 1 / 2 := by
    have htri : ‖(k.val : ℂ)⁻¹ * supportFourier S 1‖ ≤
        ‖(k.val : ℂ)⁻¹ * supportFourier S 1 - ((t : ℝ) : ℂ)‖ + ‖((t : ℝ) : ℂ)‖ := by
      simpa using norm_add_le ((k.val : ℂ)⁻¹ * supportFourier S 1 - ((t : ℝ) : ℂ)) ((t : ℝ) : ℂ)
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht_nn] at htri
    linarith [show ‖(k.val : ℂ)⁻¹ * supportFourier S 1 - ((t : ℝ) : ℂ)‖ ≤ 12 / (p : ℝ) from hpeak_err]
  have hlamn1_eq : ‖(k.val : ℂ)⁻¹ * supportFourier S (-1)‖ =
      ‖(k.val : ℂ)⁻¹ * supportFourier S 1‖ := by
    have hconj : supportFourier S (-1) = conj (supportFourier S 1) := by
      unfold supportFourier
      rw [map_sum]
      apply sum_congr rfl
      intro i _
      rw [neg_mul, one_mul, standardCharacter_neg]
    rw [norm_mul, norm_mul, hconj, RCLike.norm_conj]
  have hbulk_norm : (∑ l ∈ nonPeakBulkFrequencies p,
      ‖(k.val : ℂ)⁻¹ * supportFourier S l‖ ^ 4) ≤ 42482880 / (p : ℝ) := by
    have hterm_eq (l : ZMod p) :
        ‖(k.val : ℂ)⁻¹ * supportFourier S l‖ ^ 4 =
          ((k.val : ℝ) ^ 4)⁻¹ * ‖supportFourier S l‖ ^ 4 := by
      rw [norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
    simp_rw [hterm_eq, ← mul_sum]
    have hk4_pos : 0 < (k.val : ℝ) ^ 4 := pow_pos hk_pos 4
    have hp4_le : (p : ℝ) ^ 4 ≤ 81 * (k.val : ℝ) ^ 4 := by
      have : (p : ℝ) ^ 4 ≤ (3 * (k.val : ℝ)) ^ 4 :=
        pow_le_pow_left₀ hp_pos.le hpk 4
      linarith
    have hstep1 : ((k.val : ℝ) ^ 4)⁻¹ * (∑ l ∈ nonPeakBulkFrequencies p, ‖supportFourier S l‖ ^ 4) ≤
        ((k.val : ℝ) ^ 4)⁻¹ * (524480 * (p : ℝ) ^ 3) :=
      mul_le_mul_of_nonneg_left hSB (by positivity)
    have hstep2 : ((k.val : ℝ) ^ 4)⁻¹ * (524480 * (p : ℝ) ^ 3) ≤ 42482880 / (p : ℝ) := by
      rw [← div_eq_inv_mul, div_le_div_iff₀ hk4_pos hp_pos]
      nlinarith
    exact hstep1.trans hstep2
  have hall_half : ∀ l : ZMod p, l ≠ 0 → ‖(k.val : ℂ)⁻¹ * supportFourier S l‖ ≤ 1 / 2 := by
    intro l hl0
    by_cases hl1 : l = 1
    · subst hl1; exact hlam1_le
    · by_cases hln1 : l = -1
      · subst hln1; rw [hlamn1_eq]; exact hlam1_le
      · have hmem : l ∈ nonPeakBulkFrequencies p := by
          unfold nonPeakBulkFrequencies
          exact mem_erase.mpr ⟨hln1, mem_erase.mpr ⟨hl1, mem_erase.mpr ⟨hl0, mem_univ l⟩⟩⟩
        have h4 : ‖(k.val : ℂ)⁻¹ * supportFourier S l‖ ^ 4 ≤ 42482880 / (p : ℝ) :=
          (single_le_sum (fun _ _ => by positivity) hmem).trans hbulk_norm
        have h16 : 42482880 / (p : ℝ) ≤ (1 / 2 : ℝ) ^ 4 := by
          rw [div_le_iff₀ hp_pos]
          linarith
        have hpow : ‖(k.val : ℂ)⁻¹ * supportFourier S l‖ ^ 4 ≤ (1 / 2 : ℝ) ^ 4 := h4.trans h16
        by_contra! hgt
        have hge : (1 / 2 : ℝ) ^ 4 < ‖(k.val : ℂ)⁻¹ * supportFourier S l‖ ^ 4 :=
          pow_lt_pow_left₀ hgt (by norm_num) (by decide)
        linarith
  have hsq_err : |‖(k.val : ℂ)⁻¹ * supportFourier S 1‖ ^ 2 - t ^ 2| ≤ 9 / (p : ℝ) := by
    let u : ℝ := ‖(k.val : ℂ)⁻¹ * supportFourier S 1‖
    have hu_nn : 0 ≤ u := norm_nonneg _
    have hdiff_abs : |u - t| ≤ 12 / (p : ℝ) := by
      have hrev : |u - ‖((t : ℝ) : ℂ)‖| ≤
          ‖(k.val : ℂ)⁻¹ * supportFourier S 1 - ((t : ℝ) : ℂ)‖ :=
        abs_norm_sub_norm_le _ _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht_nn] at hrev
      exact hrev.trans hpeak_err
    have hsum_le : u + t ≤ 3 / 4 := by
      dsimp [u]
      linarith
    have hut_nn : 0 ≤ u + t := add_nonneg hu_nn ht_nn
    calc
      |u ^ 2 - t ^ 2| = |(u - t) * (u + t)| := by
        rw [show u ^ 2 - t ^ 2 = (u - t) * (u + t) by ring]
      _ = |u - t| * |u + t| := abs_mul _ _
      _ = |u - t| * (u + t) := by rw [abs_of_nonneg hut_nn]
      _ ≤ (12 / (p : ℝ)) * (3 / 4) :=
        mul_le_mul hdiff_abs hsum_le hut_nn (by positivity)
      _ = 9 / (p : ℝ) := by ring
  refine ⟨S, hScard, hall_half, hpeak_err, ?_⟩
  have hcomb : 9 / (p : ℝ) + 42482880 / (p : ℝ) = 42482889 / (p : ℝ) := by ring
  dsimp only [p, t] at hsq_err hbulk_norm hcomb
  linarith

/-- Unconditional proof of `QuantitativeFourierProfiles` from
`Conjectures.NemethSeberryShuAsymptoticReduction` (tracked in `#1191`). -/
theorem quantitativeFourierProfiles : QuantitativeFourierProfiles := by
  obtain ⟨C, hC, N, hN⟩ := quantitative_fourier_profile_exists
  refine ⟨C, hC, max N 5, fun q hq k a ha => ?_⟩
  have hqN : N ≤ q.val := (le_max_left N 5).trans hq
  have hq5 : 5 ≤ q.val := (le_max_right N 5).trans hq
  obtain ⟨S, hScard, hall_half, _, hbound⟩ := hN q hqN k a ha
  have h1_ne0 : (1 : ZMod q.val) ≠ 0 := by
    have : Fact (1 < q.val) := ⟨by omega⟩
    exact one_ne_zero
  have hn1_ne0 : (-1 : ZMod q.val) ≠ 0 := neg_ne_zero.mpr h1_ne0
  have hcf_half : ∀ l : ZMod q.val, ‖centeredFourier S l‖ ≤ 1 / 2 := by
    intro l
    by_cases hl0 : l = 0
    · simp [centeredFourier, hl0]
    · simpa only [centeredFourier, ite_eq_right_iff.mpr fun h => (hl0 h).elim, hScard]
        using hall_half l hl0
  have hcf1 : centeredFourier S 1 = (k.val : ℂ)⁻¹ * supportFourier S 1 := by
    simp [centeredFourier, h1_ne0, hScard]
  have hbulk_eq : (∑ l ∈ bulkFrequencies q.val, ‖centeredFourier S l‖ ^ 4) =
      ∑ l ∈ nonPeakBulkFrequencies q.val, ‖(k.val : ℂ)⁻¹ * supportFourier S l‖ ^ 4 := by
    have h0_mem : (0 : ZMod q.val) ∈ bulkFrequencies q.val := by
      unfold bulkFrequencies
      exact mem_erase.mpr ⟨hn1_ne0.symm, mem_erase.mpr ⟨h1_ne0.symm, mem_univ 0⟩⟩
    have herase : (bulkFrequencies q.val).erase 0 = nonPeakBulkFrequencies q.val := by
      ext l
      simp only [bulkFrequencies, nonPeakBulkFrequencies, mem_erase, mem_univ, and_true]
      tauto
    rw [← Finset.sum_erase_add (bulkFrequencies q.val) _ h0_mem]
    have hz : ‖centeredFourier S 0‖ ^ 4 = 0 := by simp [centeredFourier]
    rw [hz, add_zero, herase]
    apply sum_congr rfl
    intro l hl
    have hl0 : l ≠ 0 :=
      (mem_erase.mp (mem_erase.mp (mem_erase.mp hl).2).2).1
    simp [centeredFourier, hl0, hScard]
  refine ⟨S, hScard, hcf_half, ?_⟩
  rwa [hcf1, hbulk_eq]

/-- Unconditional `O(1 / p)` convergence of `logDeterminantCorrection S` to
`permanentLogProfile (k / p) a` uniformly across all dense row sums `p/3 ≤ k ≤ 2p/3`
and all `a ∈ [1/24, 1/12]`. -/
theorem quantitative_logDeterminant_profile :
    ∃ C > (0 : ℝ), ∃ N : ℕ, ∀ q : Nat.Primes, N ≤ q.val →
      ∀ k : denseRowSums q.val, ∀ a ∈ Set.Icc (1 / 24 : ℝ) (1 / 12),
        ∃ S : Finset (ZMod q.val), S.card = k.val ∧
          (∀ l, ‖centeredFourier S l‖ ≤ 1 / 2) ∧
          |logDeterminantCorrection S -
              permanentLogProfile ((k.val : ℝ) / q.val) a| ≤ C / q.val := by
  obtain ⟨C, hC, N, hN⟩ := quantitativeFourierProfiles
  refine ⟨C, hC, max N 5, fun q hq k a ha => ?_⟩
  have hqN : N ≤ q.val := (le_max_left N 5).trans hq
  have hq5 : 5 ≤ q.val := (le_max_right N 5).trans hq
  obtain ⟨S, hc, hs, he⟩ := hN q hqN k a ha
  have hρ := density_mem_denseRowInterval q.property.pos k.property
  have hρ0 : 0 < (k.val : ℝ) / q.val := lt_of_lt_of_le (by norm_num) hρ.1
  have hne : S.Nonempty := by
    apply Finset.card_pos.mp
    rw [hc]
    by_contra! h
    have hz : k.val = 0 := by omega
    simp [hz] at hρ0
  have ht4 : a / ((k.val : ℝ) / q.val) ≤ 1 / 4 :=
    (div_le_iff₀ hρ0).2 (by linarith [ha.2, hρ.1])
  have ht : (a / ((k.val : ℝ) / q.val)) ^ 2 ≤ 1 / 4 := by
    have ht0 : 0 ≤ a / ((k.val : ℝ) / q.val) := div_nonneg (by linarith [ha.1]) hρ0.le
    nlinarith
  have hdist : (1 : ZMod q.val) ≠ -1 := by
    intro h
    rcases ZMod.neg_one_eq_one_iff.mp h.symm with h | h <;> omega
  have hd := logDeterminantCorrection_profile hne hdist (by simpa only [hc] using ht) hs
  rw [hc] at hd
  exact ⟨S, hc, hs, hd.trans he⟩

/-- With `QuantitativeFourierProfiles` now proved unconditionally, the dense-row
linear-per-row permanent bound (`#1191`) reduces to the single analytic rate
`QuantitativeLogPermanentDeterminant`. -/
theorem dense_families_of_quantitative_permanentDeterminant
    (hP : QuantitativeLogPermanentDeterminant) :
    ∃ W : ℕ, 0 < W ∧ ∃ N : ℕ, W ≤ N ∧ ∀ q : Nat.Primes, N ≤ q.val →
      HasDensePermanentFamilies q (q.val / W) :=
  dense_families_of_quantitative_log_profile
    (quantitativeLogProfile_of_fourier_and_permanentDeterminant quantitativeFourierProfiles hP)

/-- Single-hypothesis reduction of the quadratic lower bound along the original
dense-row `[p/3, 2p/3]` route. -/
theorem quadratic_lower_bound_of_quantitative_permanentDeterminant
    (hP : QuantitativeLogPermanentDeterminant) :
    ∃ c > (0 : ℝ), ∃ N : ℕ, ∀ q : Nat.Primes, N ≤ q.val →
      c * (q.val : ℝ) ^ 2 ≤ (primePermanentCount q : ℝ) :=
  quadratic_lower_bound_of_fourier_and_permanentDeterminant quantitativeFourierProfiles hP

end

end NemethSeberryShu
