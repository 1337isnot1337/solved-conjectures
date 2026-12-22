import Definitions.Def_Prove2MeCirculantPermanents
import Mathlib

/-!
Ported from the solved-conjectures repository,
https://github.com/1337isnot1337/solved-conjectures, commit 63769c62
(directory `lean/Conjectures/`, modules `NemethSeberryShu*`), Lean formalization by
Cinna Davis (PRs #611 and #1192), with the components credited in
`results/nemeth-seberry-shu/FORMALIZATION.md`; disproof by OpenAI Codex and Cinna Davis.
This file uses only the imports `Definitions.Def_Prove2MeCirculantPermanents` and `Mathlib`.

Modified for Prove2Me: the 32 source modules are concatenated in dependency order
(imports, `module` and `public section` lines removed), backported from Lean 4.35 /
Mathlib 56a00585 to Lean 4.33.1 / Mathlib 0df444a3, and a new bridge
(`nss_circulant_eq`, `nss_permanentValues_eq`) identifies the platform's
`Prove2MeCirculantPermanents.permanentValues` with the source's `permanentValues`.

The source code is distributed under the MIT License:

MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

set_option autoImplicit false
-- ===== from lean/Conjectures/NemethSeberryShuConcentration.lean =====
section
/-! Real weighted indicator concentration for the Fourier sampling step. -/

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace NemethSeberryShu

noncomputable section

variable {Ω α : Type*} [MeasurableSpace Ω]
variable {μ : Measure Ω}

private def weightedIndicator (b : ℝ) (x : Bool) : ℝ := if x then b else 0

private theorem measurable_weightedIndicator (b : ℝ) : Measurable (weightedIndicator b) :=
  measurable_of_countable _

private theorem weightedIndicator_bounds (b : ℝ) (x : Bool) :
    weightedIndicator b x ∈ Set.Icc (min 0 b) (max 0 b) := by
  cases x
  · exact ⟨min_le_left _ _, le_max_left _ _⟩
  · exact ⟨min_le_right _ _, le_max_right _ _⟩

private theorem indicator_subgaussian [IsProbabilityMeasure μ] {X : Ω → Bool}
    (hX : Measurable X) (b : ℝ) (hb : |b| ≤ 1) :
    HasSubgaussianMGF
      (fun ω => weightedIndicator b (X ω) - ∫ z, weightedIndicator b (X z) ∂μ)
      (1 / 4 : ℝ≥0) μ := by
  have hsub := hasSubgaussianMGF_of_mem_Icc (μ := μ)
    (((measurable_weightedIndicator b).comp hX).aemeasurable)
    (Filter.Eventually.of_forall fun ω => weightedIndicator_bounds b (X ω))
  have hwidth : max 0 b - min 0 b = |b| := by
    by_cases h : 0 ≤ b
    · simp [max_eq_right h, min_eq_left h, abs_of_nonneg h]
    · have h' : b ≤ 0 := le_of_not_ge h
      simp [max_eq_left h', min_eq_right h', abs_of_nonpos h']
  have hn : ‖max 0 b - min 0 b‖ ≤ 1 := by rw [hwidth, Real.norm_eq_abs, abs_abs]; exact hb
  refine ⟨hsub.integrable_exp_mul, fun t => (hsub.mgf_le t).trans ?_⟩
  apply Real.exp_le_exp.mpr
  have hnn : 0 ≤ ‖max 0 b - min 0 b‖ := norm_nonneg _
  have hsq : (‖max 0 b - min 0 b‖ / 2) ^ 2 ≤ 1 / 4 := by
    nlinarith [mul_nonneg hnn (sub_nonneg.2 hn)]
  push_cast
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsq (sq_nonneg _)) (by norm_num)

private def centeredIndicator (μ : Measure Ω) (X : Ω → Bool) (b : ℝ) (ω : Ω) : ℝ :=
  weightedIndicator b (X ω) - ∫ z, weightedIndicator b (X z) ∂μ

/-- One side of the real weighted Fourier tail, in the units of the source. -/
theorem indicator_sum_tail [Fintype α] [IsProbabilityMeasure μ] {X : α → Ω → Bool}
    (hX : ∀ i, Measurable (X i)) (hIndep : iIndepFun X μ) (b : α → ℝ)
    (hb : ∀ i, |b i| ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ ∑ i, centeredIndicator μ (X i) (b i) ω} ≤
      Real.exp (-(2 * t ^ 2) / (Fintype.card α : ℝ)) := by
  have hC : iIndepFun (fun i => centeredIndicator μ (X i) (b i)) μ := by
    let g (i : α) (x : Bool) : ℝ :=
      weightedIndicator (b i) x - ∫ z, weightedIndicator (b i) (X i z) ∂μ
    exact hIndep.comp g (fun _ => measurable_of_countable _)
  have h := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hC
    (c := fun _ => (1 / 4 : ℝ≥0)) (s := univ)
    (fun i _ => indicator_subgaussian (hX i) (b i) (hb i)) ht
  convert h using 1
  push_cast
  rw [sum_const, card_univ, nsmul_eq_mul]
  congr 1
  ring

private theorem weightedIndicator_neg (b : ℝ) (x : Bool) :
    weightedIndicator (-b) x = -weightedIndicator b x := by
  cases x <;> simp [weightedIndicator]

private theorem centeredIndicator_neg (μ : Measure Ω) (X : Ω → Bool) (b : ℝ) (ω : Ω) :
    centeredIndicator μ X (-b) ω = -centeredIndicator μ X b ω := by
  simp only [centeredIndicator, weightedIndicator_neg, integral_neg]
  ring

/-- Two-sided probability bound for the real weighted indicator sum. -/
theorem indicator_sum_abs_tail [Fintype α] [IsProbabilityMeasure μ] {X : α → Ω → Bool}
    (hX : ∀ i, Measurable (X i)) (hIndep : iIndepFun X μ) (b : α → ℝ)
    (hb : ∀ i, |b i| ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    μ.real {ω | t ≤ |∑ i, centeredIndicator μ (X i) (b i) ω|} ≤
      2 * Real.exp (-(2 * t ^ 2) / (Fintype.card α : ℝ)) := by
  let sum (ω : Ω) := ∑ i, centeredIndicator μ (X i) (b i) ω
  have hPlus := indicator_sum_tail hX hIndep b hb ht
  have hMinus := indicator_sum_tail hX hIndep (fun i => -b i) (by simpa using hb) ht
  simp only [centeredIndicator_neg, sum_neg_distrib] at hMinus
  have hset : {ω | t ≤ |sum ω|} = {ω | t ≤ sum ω} ∪ {ω | t ≤ -sum ω} := by
    ext ω
    simp only [Set.mem_union, Set.mem_ofPred_eq, abs_eq_max_neg, le_max_iff]
  change μ.real {ω | t ≤ |sum ω|} ≤ _
  rw [hset, two_mul]
  exact (measureReal_union_le _ _).trans (add_le_add hPlus hMinus)

private def bernoulliMarginal {α : Type*} (q : α → ℝ≥0) (hq : ∀ i, q i ≤ 1) (i : α) :
    Measure Bool :=
  bernoulliMeasure true false ⟨(q i : ℝ), ⟨by positivity, by exact_mod_cast hq i⟩⟩

private instance bernoulliMarginal_probability {α : Type*}
    (q : α → ℝ≥0) (hq : ∀ i, q i ≤ 1) (i : α) :
    IsProbabilityMeasure (bernoulliMarginal q hq i) := by
  unfold bernoulliMarginal
  infer_instance

private theorem integral_indicator_prod [Fintype α] (q : α → ℝ≥0) (hq : ∀ i, q i ≤ 1)
    (i : α) (b : ℝ) :
    (∫ ω : α → Bool, weightedIndicator b (ω i) ∂Measure.pi (bernoulliMarginal q hq)) =
      (q i : ℝ) * b := by
  rw [integral_comp_eval (measurable_weightedIndicator b).aestronglyMeasurable]
  rw [bernoulliMarginal, integral_bernoulliMeasure]
  simp [weightedIndicator, smul_eq_mul]

/-- Simultaneously approximate the weighted means of a finite family of real
modes by one binary support. -/
theorem select_real_modes {β : Type*} [Fintype α] [Fintype β] (q : α → ℝ≥0)
    (hq : ∀ i, q i ≤ 1) (b : β → α → ℝ) (hb : ∀ l i, |b l i| ≤ 1)
    {t : ℝ} (ht : 0 ≤ t)
    (hsmall : 2 * (Fintype.card β : ℝ) *
      Real.exp (-(2 * t ^ 2) / (Fintype.card α : ℝ)) < 1) :
    ∃ S : Finset α, ∀ l, |(∑ i ∈ S, b l i) - ∑ i, (q i : ℝ) * b l i| < t := by
  classical
  let μ := Measure.pi (bernoulliMarginal q hq)
  have hX (i : α) : Measurable (fun ω : α → Bool => ω i) := measurable_pi_apply i
  have hIndep : iIndepFun (fun i (ω : α → Bool) => ω i) μ :=
    iIndepFun_pi (μ := bernoulliMarginal q hq) (X := fun _ => id)
      (fun _ => aemeasurable_id)
  let bad (l : β) : Set (α → Bool) :=
    {ω | t ≤ |∑ i, centeredIndicator μ (fun ω : α → Bool => ω i) (b l i) ω|}
  have hBad : μ.real (⋃ l, bad l) < 1 := by
    apply lt_of_le_of_lt (measureReal_iUnion_fintype_le bad)
    calc
      _ ≤ ∑ _l : β, (2 * Real.exp (-(2 * t ^ 2) / (Fintype.card α : ℝ))) := by
        apply sum_le_sum
        intro l _
        exact indicator_sum_abs_tail hX hIndep (b l) (hb l) ht
      _ = 2 * (Fintype.card β : ℝ) * Real.exp (-(2 * t ^ 2) / (Fintype.card α : ℝ)) := by
        simp [nsmul_eq_mul]
        ring
      _ < 1 := hsmall
  obtain ⟨ω, hω⟩ : ∃ ω, ω ∉ ⋃ l, bad l := by
    by_contra! h
    have he : (⋃ l, bad l) = Set.univ := Set.eq_univ_iff_forall.2 h
    rw [he] at hBad
    simp at hBad
  let S := univ.filter (fun i => ω i = true)
  refine ⟨S, fun l => ?_⟩
  have hgood : |∑ i, centeredIndicator μ (fun ω : α → Bool => ω i) (b l i) ω| < t := by
    apply lt_of_not_ge
    exact fun h => hω (Set.mem_iUnion.2 ⟨l, h⟩)
  have hs : (∑ i ∈ S, b l i) = ∑ i, weightedIndicator (b l i) (ω i) := by
    simp [S, sum_filter, weightedIndicator]
  simp only [centeredIndicator, μ, integral_indicator_prod, sum_sub_distrib] at hgood
  rwa [hs]

end

end NemethSeberryShu
end

-- ===== from lean/Conjectures/NemethSeberryShuFourierRepair.lean =====
section
/-! The deterministic support-cardinality repair in the circulant Fourier
construction. One repaired support works simultaneously for every bounded mode. -/

open Finset

namespace NemethSeberryShu

private theorem sum_difference_of_subset {α : Type*} [DecidableEq α] {S T : Finset α}
    (hST : S ⊆ T) (f : α → ℂ) (hf : ∀ i, ‖f i‖ ≤ 1) :
    ‖(∑ i ∈ T, f i) - (∑ i ∈ S, f i)‖ ≤ (T.card - S.card : ℕ) := by
  have hdiff : (∑ i ∈ T, f i) - (∑ i ∈ S, f i) = ∑ i ∈ T \ S, f i := by
    exact sub_eq_of_eq_add (sum_sdiff hST).symm
  rw [hdiff, ← card_sdiff_of_subset hST]
  calc
    _ ≤ ∑ i ∈ T \ S, ‖f i‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ T \ S, (1 : ℝ) := sum_le_sum (fun i _ => hf i)
    _ = _ := by simp

/-- A support can be resized with at most one unit of Fourier change per
element inserted or deleted. The same support works for every frequency. -/
theorem repair_support {α : Type*} [Fintype α] [DecidableEq α] (S : Finset α) {k : ℕ}
    (hk : k ≤ Fintype.card α) :
    ∃ T : Finset α, T.card = k ∧ ∀ f : α → ℂ, (∀ i, ‖f i‖ ≤ 1) →
      ‖(∑ i ∈ T, f i) - (∑ i ∈ S, f i)‖ ≤ ((S.card - k) + (k - S.card) : ℕ) := by
  rcases le_total k S.card with h | h
  · obtain ⟨T, _, ht, hcard⟩ := exists_subsuperset_card_eq (empty_subset S)
      (by simp : (∅ : Finset α).card ≤ k) h
    refine ⟨T, hcard, fun f hf => ?_⟩
    rw [norm_sub_rev, Nat.sub_eq_zero_of_le h, Nat.add_zero, ← hcard]
    exact sum_difference_of_subset ht f hf
  · obtain ⟨T, ht, _, hcard⟩ := exists_subsuperset_card_eq (subset_univ S) h (by simpa using hk)
    refine ⟨T, hcard, fun f hf => ?_⟩
    rw [Nat.sub_eq_zero_of_le h, Nat.zero_add, ← hcard]
    exact sum_difference_of_subset ht f hf

/-- The uniform Fourier error after the row size is repaired. -/
theorem repair_with_uniform_error {α ι : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) {k : ℕ} (hk : k ≤ Fintype.card α)
    (modes : ι → α → ℂ) (target : ι → ℂ) (E : ℝ)
    (hmode : ∀ l i, ‖modes l i‖ ≤ 1)
    (hsize : (((S.card - k) + (k - S.card) : ℕ) : ℝ) ≤ E)
    (herror : ∀ l, ‖(∑ i ∈ S, modes l i) - target l‖ ≤ E) :
    ∃ T : Finset α, T.card = k ∧ ∀ l, ‖(∑ i ∈ T, modes l i) - target l‖ ≤ 2 * E := by
  obtain ⟨T, hT, hbound⟩ := repair_support S hk
  refine ⟨T, hT, fun l => ?_⟩
  have htri : (∑ i ∈ T, modes l i) - target l =
      ((∑ i ∈ T, modes l i) - ∑ i ∈ S, modes l i) +
        ((∑ i ∈ S, modes l i) - target l) := by abel
  rw [htri, two_mul]
  exact (norm_add_le _ _).trans
    (add_le_add ((hbound _ (hmode l)).trans hsize) (herror l))

end NemethSeberryShu
end

-- ===== from lean/Conjectures/NemethSeberryShuFourierTarget.lean =====
section
/-! The deterministic Fourier target for Németh–Seberry–Shu. The
probabilities of the biased support are admissible and their Fourier
means have exactly the three prescribed modes. -/

open Finset
open scoped ComplexConjugate

namespace NemethSeberryShu

noncomputable section

variable {p : ℕ} [NeZero p]

/-- The inclusion probability for a coordinate of the circulant support. -/
def inclusionProbability (ρ a : ℝ) (i : ZMod p) : ℝ :=
  ρ + 2 * a * (ZMod.stdAddChar i).re

theorem inclusionProbability_bounds {ρ a : ℝ} (hρ₀ : 1 / 3 ≤ ρ) (hρ₁ : ρ ≤ 2 / 3)
    (ha₀ : 1 / 24 ≤ a) (ha₁ : a ≤ 1 / 12) (i : ZMod p) :
    1 / 6 ≤ inclusionProbability ρ a i ∧ inclusionProbability ρ a i ≤ 5 / 6 := by
  have hnorm : ‖ZMod.stdAddChar i‖ = 1 := by simp [ZMod.stdAddChar_apply, Circle.norm_coe]
  have h := Complex.abs_re_le_norm (ZMod.stdAddChar i)
  rw [hnorm] at h
  have hRe := abs_le.1 h
  have h0 : 0 ≤ 2 * a := by linarith
  have hl := mul_le_mul_of_nonneg_left hRe.1 h0
  have hu := mul_le_mul_of_nonneg_left hRe.2 h0
  unfold inclusionProbability
  exact ⟨by linarith, by linarith⟩

theorem standardCharacter_neg (i : ZMod p) :
    ZMod.stdAddChar (-i) = conj (ZMod.stdAddChar i) := by
  simp only [ZMod.stdAddChar_apply, Circle.norm_coe, AddChar.map_neg_eq_inv]
  exact Circle.coe_inv_eq_conj _

theorem standardCharacter_sum (t : ZMod p) :
    ∑ i : ZMod p, ZMod.stdAddChar (t * i) = if t = 0 then (p : ℂ) else 0 := by
  split_ifs with h
  · simp only [h, zero_mul, AddChar.map_zero_eq_one, sum_const, card_univ, ZMod.card,
      nsmul_eq_mul, mul_one]
  · exact AddChar.sum_eq_zero_of_ne_one (ZMod.isPrimitive_stdAddChar p h)

private theorem character_expand (ρ a : ℝ) (i l : ZMod p) :
    (inclusionProbability ρ a i : ℂ) * ZMod.stdAddChar (l * i) =
      (ρ : ℂ) * ZMod.stdAddChar (l * i) +
      (a : ℂ) * ZMod.stdAddChar ((l + 1) * i) +
      (a : ℂ) * ZMod.stdAddChar ((l - 1) * i) := by
  have hc : ZMod.stdAddChar i + ZMod.stdAddChar (-i) =
      (2 : ℂ) * (ZMod.stdAddChar i).re := by
    rw [standardCharacter_neg]
    exact RCLike.add_conj _
  have hprob : (inclusionProbability ρ a i : ℂ) =
      (ρ : ℂ) + (a : ℂ) * (ZMod.stdAddChar i + ZMod.stdAddChar (-i)) := by
    rw [hc]
    unfold inclusionProbability
    push_cast
    ring
  rw [hprob, add_mul l 1 i, sub_mul l 1 i, one_mul,
    sub_eq_add_neg (l * i) i,
    AddChar.map_add_eq_mul ZMod.stdAddChar (l * i) i,
    AddChar.map_add_eq_mul ZMod.stdAddChar (l * i) (-i)]
  ring

/-- The exact complex Fourier mean of the biased support. Including frequency
collisions makes the identity valid at every positive order. -/
theorem inclusionProbability_fourier (ρ a : ℝ) (l : ZMod p) :
    (∑ i : ZMod p, (inclusionProbability ρ a i : ℂ) * ZMod.stdAddChar (l * i)) =
      (ρ : ℂ) * (if l = 0 then (p : ℂ) else 0) +
      (a : ℂ) * (if l + 1 = 0 then (p : ℂ) else 0) +
      (a : ℂ) * (if l - 1 = 0 then (p : ℂ) else 0) := by
  simp only [character_expand, sum_add_distrib, ← mul_sum, standardCharacter_sum]

end

end NemethSeberryShu
end

-- ===== from lean/Conjectures/NemethSeberryShuFourierSampling.lean =====
section
/-! The exact, all-frequency support sampling and cardinality repair from
the Németh–Seberry–Shu proof. -/

open Finset

namespace NemethSeberryShu

noncomputable section

variable {p : ℕ} [NeZero p]

/-- Fourier coefficient of the indicator of a support. -/
def supportFourier (S : Finset (ZMod p)) (l : ZMod p) : ℂ :=
  ∑ i ∈ S, ZMod.stdAddChar (l * i)

/-- Fourier mean of the independent inclusion model. -/
def inclusionFourier (ρ a : ℝ) (l : ZMod p) : ℂ :=
  ∑ i : ZMod p, (inclusionProbability ρ a i : ℂ) * ZMod.stdAddChar (l * i)

private def realMode (l : ZMod p × Bool) (i : ZMod p) : ℝ :=
  if l.2 then (ZMod.stdAddChar (l.1 * i)).im else (ZMod.stdAddChar (l.1 * i)).re

private theorem realMode_bound (l : ZMod p × Bool) (i : ZMod p) : |realMode l i| ≤ 1 := by
  have hnorm : ‖ZMod.stdAddChar (l.1 * i)‖ = 1 := by simp [ZMod.stdAddChar_apply, Circle.norm_coe]
  cases l with
  | mk l b =>
    cases b
    · exact (Complex.abs_re_le_norm _).trans_eq hnorm
    · exact (Complex.abs_im_le_norm _).trans_eq hnorm

private theorem fourier_tail_small (hp : 2 ≤ p) :
    2 * (Fintype.card (ZMod p × Bool) : ℝ) *
      Real.exp (-(2 * (Real.sqrt (2 * (p : ℝ) * Real.log p)) ^ 2) /
        (Fintype.card (ZMod p) : ℝ)) < 1 := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (0 : ℝ) < p := by linarith
  have hlog : 0 ≤ Real.log p := Real.log_nonneg (by linarith)
  rw [Fintype.card_prod]
  simp only [ZMod.card, Fintype.card_bool]
  push_cast
  rw [Real.sq_sqrt (by positivity : 0 ≤ 2 * (p : ℝ) * Real.log p)]
  rw [show -(2 * (2 * (p : ℝ) * Real.log p)) / p = -(4 * Real.log p) by
    field_simp [hp0.ne']
    ring]
  rw [Real.exp_neg, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num,
    Real.exp_nat_mul, Real.exp_log hp0]
  have hpow : (2 : ℝ) ^ 3 ≤ (p : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hp2 3
  have hp4 : 4 * (p : ℝ) < (p : ℝ) ^ 4 := by
    calc
      _ < (2 : ℝ) ^ 3 * p := by norm_num; linarith
      _ ≤ (p : ℝ) ^ 3 * p := mul_le_mul_of_nonneg_right hpow hp0.le
      _ = _ := by ring
  rw [← div_eq_mul_inv]
  apply (div_lt_iff₀ (by positivity)).2
  nlinarith

/-- Every admissible bias has a single binary support whose Fourier
coefficients are uniformly within the source sampling error. -/
theorem approximate_all_fourier_modes_of_admissible (hp : 2 ≤ p) {ρ a : ℝ}
    (h : ∀ i : ZMod p, inclusionProbability ρ a i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ S : Finset (ZMod p), ∀ l,
      ‖supportFourier S l - inclusionFourier ρ a l‖ ≤ 2 * Real.sqrt ((p : ℝ) * Real.log p) := by
  let q (i : ZMod p) := (inclusionProbability ρ a i).toNNReal
  have hq (i : ZMod p) : (q i : ℝ) = inclusionProbability ρ a i :=
    Real.coe_toNNReal _ (h i).1
  have hq1 (i : ZMod p) : q i ≤ 1 := by
    apply NNReal.coe_le_coe.1
    rw [hq, NNReal.coe_one]
    exact (h i).2
  let t := Real.sqrt (2 * (p : ℝ) * Real.log p)
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  obtain ⟨S, hS⟩ := select_real_modes q hq1 realMode realMode_bound ht (fourier_tail_small hp)
  refine ⟨S, fun l => ?_⟩
  let z := supportFourier S l - inclusionFourier ρ a l
  have hre : |z.re| < t := by
    have he := hS (l, false)
    simp only [hq, realMode, Bool.false_eq_true, ite_false] at he
    simpa [z, supportFourier, inclusionFourier, Complex.sub_re, Complex.re_sum, Complex.mul_re]
      using he
  have him : |z.im| < t := by
    have he := hS (l, true)
    simp only [hq, realMode, ite_true] at he
    simpa [z, supportFourier, inclusionFourier, Complex.sub_im, Complex.im_sum, Complex.mul_im]
      using he
  have hsquare {x : ℝ} (hx : |x| < t) : x ^ 2 ≤ t ^ 2 := by
    obtain ⟨hlo, hhi⟩ := abs_lt.1 hx
    nlinarith [mul_nonneg (sub_nonneg.2 hhi.le) (show 0 ≤ t + x by linarith)]
  have hpc : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have hprod : 0 ≤ (p : ℝ) * Real.log p := by
    exact mul_nonneg (by positivity) (Real.log_nonneg hpc)
  have htsq : t ^ 2 = 2 * (p : ℝ) * Real.log p := Real.sq_sqrt (by
    have hlog := Real.log_nonneg hpc
    positivity)
  have hs : ‖z‖ ^ 2 ≤ (2 * Real.sqrt ((p : ℝ) * Real.log p)) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, mul_pow, Real.sq_sqrt hprod]
    nlinarith [hsquare hre, hsquare him]
  exact le_of_sq_le_sq hs (by positivity)

/-- The sampling statement on the original dense-row parameter rectangle. -/
theorem approximate_all_fourier_modes (hp : 2 ≤ p) {ρ a : ℝ}
    (hρ₀ : 1 / 3 ≤ ρ) (hρ₁ : ρ ≤ 2 / 3) (ha₀ : 1 / 24 ≤ a) (ha₁ : a ≤ 1 / 12) :
    ∃ S : Finset (ZMod p), ∀ l,
      ‖supportFourier S l - inclusionFourier ρ a l‖ ≤ 2 * Real.sqrt ((p : ℝ) * Real.log p) :=
  approximate_all_fourier_modes_of_admissible hp fun i =>
    let hi := inclusionProbability_bounds hρ₀ hρ₁ ha₀ ha₁ i
    ⟨(by norm_num : (0 : ℝ) ≤ 1 / 6).trans hi.1, hi.2.trans (by norm_num)⟩

private theorem supportFourier_zero (S : Finset (ZMod p)) :
    supportFourier S 0 = (S.card : ℂ) := by
  simp [supportFourier, AddChar.map_zero_eq_one]

private theorem inclusionFourier_zero [Fact p.Prime] (k : ℕ) (a : ℝ) :
    inclusionFourier ((k : ℝ) / p) a (0 : ZMod p) = (k : ℂ) := by
  have hp0 : (p : ℂ) ≠ 0 := by
    exact_mod_cast (Fact.out : p.Prime).ne_zero
  unfold inclusionFourier
  rw [inclusionProbability_fourier]
  simp [Complex.ofReal_div, hp0]

private theorem card_error_real (x y : ℕ) :
    (((x - y) + (y - x) : ℕ) : ℝ) = |(x : ℝ) - y| := by
  rcases le_total x y with h | h
  · have hr : (x : ℝ) ≤ y := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_of_nonpos (sub_nonpos.2 hr)]
    ring
  · have hr : (y : ℝ) ≤ x := by exact_mod_cast h
    rw [Nat.sub_eq_zero_of_le h, Nat.add_zero, Nat.cast_sub h, abs_of_nonneg (sub_nonneg.2 hr)]

/-- A binary support with precisely row sum `k`, Fourier peak amplitude
`p*a`, and the uniform error of the written sampling argument. -/
theorem exact_row_fourier_sampling_of_admissible [Fact p.Prime] (k : ℕ) (hk : k ≤ p)
    {a : ℝ} (h : ∀ i : ZMod p, inclusionProbability ((k : ℝ) / p) a i ∈ Set.Icc (0 : ℝ) 1) :
    ∃ S : Finset (ZMod p), S.card = k ∧ ∀ l,
      ‖supportFourier S l - inclusionFourier ((k : ℝ) / p) a l‖ ≤
        4 * Real.sqrt ((p : ℝ) * Real.log p) := by
  obtain ⟨U, hU⟩ := approximate_all_fourier_modes_of_admissible (Fact.out : p.Prime).two_le h
  let E := 2 * Real.sqrt ((p : ℝ) * Real.log p)
  have hs0 : ‖(U.card : ℂ) - (k : ℂ)‖ ≤ E := by
    simpa only [supportFourier_zero, inclusionFourier_zero] using hU 0
  have hsize : (((U.card - k) + (k - U.card) : ℕ) : ℝ) ≤ E := by
    rw [card_error_real]
    simpa only [← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] using hs0
  let modes (l i : ZMod p) := ZMod.stdAddChar (l * i)
  have hmode (l i : ZMod p) : ‖modes l i‖ ≤ 1 := by
    simp [modes, ZMod.stdAddChar_apply, Circle.norm_coe]
  have hkp : k ≤ Fintype.card (ZMod p) := by simpa [ZMod.card] using hk
  obtain ⟨S, hS, hError⟩ := repair_with_uniform_error U hkp modes
    (inclusionFourier ((k : ℝ) / p) a) E hmode hsize hU
  refine ⟨S, hS, fun l => ?_⟩
  have hnorm := hError l
  change ‖supportFourier S l - inclusionFourier ((k : ℝ) / p) a l‖ ≤ 2 * E at hnorm
  refine hnorm.trans_eq ?_
  dsimp [E]
  ring


/-- Exact row sum and uniform Fourier sampling on the original parameter rectangle. -/
theorem exact_row_fourier_sampling [Fact p.Prime] (k : ℕ) (hk : k ≤ p) {a : ℝ}
    (hρ₀ : 1 / 3 ≤ (k : ℝ) / p) (hρ₁ : (k : ℝ) / p ≤ 2 / 3)
    (ha₀ : 1 / 24 ≤ a) (ha₁ : a ≤ 1 / 12) :
    ∃ S : Finset (ZMod p), S.card = k ∧ ∀ l,
      ‖supportFourier S l - inclusionFourier ((k : ℝ) / p) a l‖ ≤
        4 * Real.sqrt ((p : ℝ) * Real.log p) :=
  exact_row_fourier_sampling_of_admissible k hk fun i =>
    let hi := inclusionProbability_bounds hρ₀ hρ₁ ha₀ ha₁ i
    ⟨(by norm_num : (0 : ℝ) ≤ 1 / 6).trans hi.1, hi.2.trans (by norm_num)⟩

end

end NemethSeberryShu
end

-- ===== from lean/Conjectures/NemethSeberryShuCongruence.lean =====
section
/-!
# Németh–Seberry–Shu conjecture

This file verifies the exact combinatorial input in §3 of
`results/nemeth-seberry-shu/PROOF.md`: the binary case of the
Brualdi–Newman permanent congruence.  It is a supporting theorem, not a
formalization of the asymptotic disproof.  The Fourier-profile and uniform
permanent-asymptotic inputs remain separate obligations.

The binary circulant has the source convention `C i j = 1` iff `j - i ∈ S`.
The permanent is Mathlib's actual `Matrix.permanent`, rather than a new
unconnected counting definition.
-/

namespace NemethSeberryShu

open scoped BigOperators

variable {p : ℕ}

/-- The binary circulant with row support `S`, using the source's orientation. -/
def binaryCirculant (S : Finset (ZMod p)) : Matrix (ZMod p) (ZMod p) ℕ :=
  fun i j ↦ if j - i ∈ S then 1 else 0

/-- Permutations contributing a one to the binary-circulant permanent. -/
def SupportedPerm (S : Finset (ZMod p)) :=
  {σ : Equiv.Perm (ZMod p) // ∀ i, i - σ i ∈ S}

noncomputable instance [NeZero p] (S : Finset (ZMod p)) : Fintype (SupportedPerm S) := by
  classical
  unfold SupportedPerm
  infer_instance

/-- Simultaneous translation of the rows and columns of a permutation. -/
def translateConjugate (c : ZMod p) (σ : Equiv.Perm (ZMod p)) : Equiv.Perm (ZMod p) :=
  (Equiv.addLeft (-c)).trans (σ.trans (Equiv.addLeft c))

@[simp] theorem translateConjugate_apply (c : ZMod p) (σ : Equiv.Perm (ZMod p))
    (i : ZMod p) : translateConjugate c σ i = c + σ (i - c) := by
  simp [translateConjugate, sub_eq_add_neg, add_comm]

theorem translateConjugate_supported (S : Finset (ZMod p)) (c : ZMod p)
    (σ : SupportedPerm S) : ∀ i, i - translateConjugate c σ.val i ∈ S := by
  intro i
  rw [translateConjugate_apply]
  have he : i - (c + σ.val (i - c)) = (i - c) - σ.val (i - c) := by abel
  rw [he]
  exact σ.property (i - c)

noncomputable instance supportedPermAction (S : Finset (ZMod p)) :
    MulAction (Multiplicative (ZMod p)) (SupportedPerm S) where
  smul c σ := ⟨translateConjugate c.toAdd σ.val, translateConjugate_supported S c.toAdd σ⟩
  one_smul σ := by
    apply Subtype.ext
    ext i
    change translateConjugate 0 σ.val i = σ.val i
    simp
  mul_smul c d σ := by
    apply Subtype.ext
    ext i
    change translateConjugate (c.toAdd + d.toAdd) σ.val i =
      translateConjugate c.toAdd (translateConjugate d.toAdd σ.val) i
    simp [sub_sub, add_assoc]

@[simp] theorem supported_smul_apply (S : Finset (ZMod p))
    (c : Multiplicative (ZMod p)) (σ : SupportedPerm S) (i : ZMod p) :
    (c • σ).val i = c.toAdd + σ.val (i - c.toAdd) := by
  change translateConjugate c.toAdd σ.val i = _
  exact translateConjugate_apply _ _ _

/-- A fixed admissible permutation is a translation. -/
theorem fixed_perm_apply (S : Finset (ZMod p))
    (σ : MulAction.fixedPoints (Multiplicative (ZMod p)) (SupportedPerm S))
    (i : ZMod p) : σ.val.val i = i + σ.val.val 0 := by
  have h := MulAction.mem_fixedPoints.mp σ.property (Multiplicative.ofAdd i)
  have hi := congrArg (fun τ : SupportedPerm S ↦ τ.val i) h
  simpa using hi.symm

/-- The support element labeling a fixed permutation. -/
def fixedPermToSupport (S : Finset (ZMod p))
    (σ : MulAction.fixedPoints (Multiplicative (ZMod p)) (SupportedPerm S)) : S :=
  ⟨-σ.val.val 0, by simpa using σ.val.property 0⟩

/-- A support element gives the constant-displacement permutation. -/
def supportToFixedPerm (S : Finset (ZMod p)) (s : S) :
    MulAction.fixedPoints (Multiplicative (ZMod p)) (SupportedPerm S) := by
  refine ⟨⟨Equiv.addRight (-s.val), ?_⟩, ?_⟩
  · intro i
    simp
  · apply MulAction.mem_fixedPoints.mpr
    intro c
    apply Subtype.ext
    ext i
    change translateConjugate c.toAdd (Equiv.addRight (-s.val)) i = i + -s.val
    simp [sub_eq_add_neg, add_comm, add_left_comm]

/-- Fixed points of simultaneous translation are exactly the `|S|` translations. -/
def fixedPermEquivSupport (S : Finset (ZMod p)) :
    MulAction.fixedPoints (Multiplicative (ZMod p)) (SupportedPerm S) ≃ S where
  toFun := fixedPermToSupport S
  invFun := supportToFixedPerm S
  left_inv σ := by
    apply Subtype.ext
    apply Subtype.ext
    ext i
    simp [supportToFixedPerm, fixedPermToSupport, fixed_perm_apply S σ i]
  right_inv s := by
    apply Subtype.ext
    simp [fixedPermToSupport, supportToFixedPerm]

variable [NeZero p]

/-- The actual permanent counts precisely the admissible permutations. -/
theorem permanent_eq_card_supported (S : Finset (ZMod p)) :
    (binaryCirculant S).permanent = Nat.card (SupportedPerm S) := by
  classical
  simp only [Matrix.permanent, binaryCirculant, Finset.prod_boole, Finset.mem_univ,
    forall_const]
  simp [SupportedPerm, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Brualdi–Newman, Theorem 3.2, for a binary circulant of prime order. -/
theorem permanent_modEq_card (hp : p.Prime) (S : Finset (ZMod p)) :
    (binaryCirculant S).permanent ≡ S.card [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  have hG : IsPGroup p (Multiplicative (ZMod p)) := by
    apply IsPGroup.of_card (n := 1)
    simp
  have h := hG.card_modEq_card_fixedPoints (SupportedPerm S)
  rw [Nat.card_congr (fixedPermEquivSupport S)] at h
  simpa [permanent_eq_card_supported, Nat.card_eq_fintype_card] using h

/-- Distinct proper row sums cannot produce the same permanent. -/
theorem card_eq_of_permanent_eq (hp : p.Prime) (S T : Finset (ZMod p))
    (hS : S.card < p) (hT : T.card < p)
    (h : (binaryCirculant S).permanent = (binaryCirculant T).permanent) :
    S.card = T.card := by
  have hs := permanent_modEq_card hp S
  rw [h] at hs
  exact (hs.symm.trans (permanent_modEq_card hp T)).eq_of_lt_of_lt hS hT

/-- The finite set of all binary-circulant permanent values at this order. -/
noncomputable def permanentValues (p : ℕ) [NeZero p] : Finset ℕ :=
  Finset.univ.image fun S : Finset (ZMod p) ↦ (binaryCirculant S).permanent

theorem permanent_mem_values (S : Finset (ZMod p)) :
    (binaryCirculant S).permanent ∈ permanentValues p := by
  classical
  exact Finset.mem_image.mpr ⟨S, Finset.mem_univ S, rfl⟩

/-- The exact cross-row-sum counting step of the written NSS disproof.

The hypotheses concern genuine circulant supports, with `M` distinct values
for every row sum in `K`.  The row sums have to be strictly less than `p`:
the empty and full supports have the same residue modulo `p`.
-/
theorem row_family_count (hp : p.Prime) (K : Finset ℕ) (M : ℕ)
    (hK : ∀ k ∈ K, k < p)
    (S : K → Fin M → Finset (ZMod p))
    (hcard : ∀ k j, (S k j).card = k.val)
    (hsep : ∀ k, Function.Injective fun j ↦ (binaryCirculant (S k j)).permanent) :
    M * K.card ≤ (permanentValues p).card := by
  classical
  let f : K × Fin M → permanentValues p := fun t ↦
    ⟨(binaryCirculant (S t.1 t.2)).permanent, permanent_mem_values _⟩
  have hf : Function.Injective f := by
    rintro ⟨k, i⟩ ⟨l, j⟩ hij
    have he : (binaryCirculant (S k i)).permanent =
        (binaryCirculant (S l j)).permanent := congrArg Subtype.val hij
    have hk : k = l := by
      apply Subtype.ext
      have hs := card_eq_of_permanent_eq hp (S k i) (S l j)
        (by rw [hcard]; exact hK k.val k.property)
        (by rw [hcard]; exact hK l.val l.property) he
      simpa only [hcard] using hs
    subst l
    have hi := hsep k he
    subst j
    rfl
  have hc := Fintype.card_le_of_injective f hf
  simpa [mul_comm] using hc

end NemethSeberryShu
end

-- ===== from lean/Conjectures/NemethSeberryShuFourierSpectral.lean =====
section
/-! Exact Fourier eigenvectors and Parseval identity for the actual binary
circulant matrix. -/

open Finset
open scoped ComplexConjugate Matrix

namespace NemethSeberryShu

noncomputable section

variable {p : ℕ} [NeZero p]

/-- Orthogonality of the columns of the finite Fourier matrix. -/
theorem character_orthogonality (i j : ZMod p) :
    (∑ l : ZMod p, ZMod.stdAddChar (l * i) * conj (ZMod.stdAddChar (l * j))) =
      if i = j then (p : ℂ) else 0 := by
  simp_rw [← standardCharacter_neg, ← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← mul_sub]
  simp_rw [mul_comm _ (i - j)]
  rw [standardCharacter_sum]
  simp [sub_eq_zero]

/-- Parseval for the unnormalized Fourier coefficients of a binary support. -/
theorem supportFourier_parseval (S : Finset (ZMod p)) :
    (∑ l : ZMod p, ‖supportFourier S l‖ ^ 2) = (p : ℝ) * S.card := by
  have hc (l : ZMod p) :
      (‖supportFourier S l‖ ^ 2 : ℂ) =
        ∑ i ∈ S, ∑ j ∈ S, ZMod.stdAddChar (l * i) * conj (ZMod.stdAddChar (l * j)) := by
    have h : supportFourier S l * conj (supportFourier S l) =
        (‖supportFourier S l‖ ^ 2 : ℂ) := by
      exact RCLike.mul_conj _
    rw [← h, supportFourier, map_sum, Finset.sum_mul_sum]
  apply Complex.ofReal_injective
  push_cast
  simp_rw [hc]
  rw [sum_comm]
  calc
    _ = ∑ i ∈ S, ∑ j ∈ S, ∑ l : ZMod p,
        ZMod.stdAddChar (l * i) * conj (ZMod.stdAddChar (l * j)) := by
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
    _ = (p : ℂ) * S.card := by
      simp_rw [character_orthogonality]
      simp [nsmul_eq_mul, mul_comm]

/-- The actual binary circulant over the complex numbers has the standard
Fourier eigenvectors, with the source's support Fourier coefficients. -/
theorem binaryCirculant_mulVec_character (S : Finset (ZMod p)) (l : ZMod p) :
    ((binaryCirculant S).map (Nat.cast : ℕ → ℂ)).mulVec
      (fun i => ZMod.stdAddChar (l * i)) =
        supportFourier S l • (fun i => ZMod.stdAddChar (l * i)) := by
  funext i
  simp only [Matrix.mulVec_apply, dotProduct, Matrix.row, Matrix.map_apply, binaryCirculant,
    Nat.cast_ite, Nat.cast_one, Nat.cast_zero, Pi.smul_apply, smul_eq_mul]
  let f (j : ZMod p) :=
    (if j - i ∈ S then (1 : ℂ) else 0) * ZMod.stdAddChar (l * j)
  have hshift : (∑ j : ZMod p, f j) = ∑ j : ZMod p, f (j + i) :=
    (Equiv.sum_comp (Equiv.addRight i) f).symm
  change (∑ j : ZMod p, f j) = _
  rw [hshift]
  have hterm (j : ZMod p) : f (j + i) =
      if j ∈ S then ZMod.stdAddChar (l * j) * ZMod.stdAddChar (l * i) else 0 := by
    dsimp [f]
    rw [add_sub_cancel_right, mul_add, AddChar.map_add_eq_mul]
    split_ifs <;> simp
  simp_rw [hterm]
  have hfilter : (univ.filter fun j : ZMod p => j ∈ S) = S := by
    ext j
    simp
  rw [← sum_filter, hfilter, ← sum_mul]
  rfl

end

end NemethSeberryShu
end

-- ===== from lean/Conjectures/NemethSeberryShuDeterminant.lean =====
section
/-! Finite Fourier factorization of the determinant in the permanent approximation. -/

open Finset
open scoped ComplexConjugate Matrix

namespace NemethSeberryShu

noncomputable section

variable {p : ℕ} [NeZero p]

/-- The binary circulant divided by its row sum, over the reals. -/
def normalizedCirculant (S : Finset (ZMod p)) : Matrix (ZMod p) (ZMod p) ℝ :=
  (S.card : ℝ)⁻¹ • (binaryCirculant S).map (Nat.cast : ℕ → ℝ)

/-- The normalized circulant centered at the all-ones matrix divided by its order. -/
def centeredCirculant (S : Finset (ZMod p)) : Matrix (ZMod p) (ZMod p) ℝ :=
  normalizedCirculant S - Matrix.of (fun _ _ => (p : ℝ)⁻¹)

omit [NeZero p] in
private theorem normalizedCirculant_apply (S : Finset (ZMod p)) (i j : ZMod p) :
    normalizedCirculant S i j = if j - i ∈ S then (S.card : ℝ)⁻¹ else 0 := by
  simp [normalizedCirculant, binaryCirculant, Matrix.smul_apply, Matrix.map_apply,
    smul_eq_mul, mul_ite]

/-- The normalized binary circulant is doubly stochastic for every nonempty support. -/
theorem normalizedCirculant_doublyStochastic (S : Finset (ZMod p)) (hS : S.Nonempty) :
    normalizedCirculant S ∈ doublyStochastic ℝ (ZMod p) := by
  let f (i : ZMod p) := if i ∈ S then (S.card : ℝ)⁻¹ else 0
  have hcard : (S.card : ℝ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hS
  have hsum : (∑ i, f i) = 1 := by
    simp [f, sum_ite_mem, nsmul_eq_mul, hcard]
  apply mem_doublyStochastic_iff_sum.mpr
  refine ⟨fun i j => ?_, fun i => ?_, fun j => ?_⟩
  · rw [normalizedCirculant_apply]
    split <;> positivity
  · simp only [normalizedCirculant_apply]
    exact (Equiv.sum_comp (Equiv.subRight i) f).trans hsum
  · simp only [normalizedCirculant_apply]
    exact (Equiv.sum_comp (Equiv.subLeft j) f).trans hsum

/-- The centered entries satisfy the uniform entry bound used by the permanent estimate. -/
theorem centeredCirculant_entry_bound (S : Finset (ZMod p))
    (hdense : (p : ℝ) ≤ 3 * S.card) (i j : ZMod p) :
    |centeredCirculant S i j| ≤ 2 / (p : ℝ) := by
  have hp : 0 < (p : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hk : 0 < (S.card : ℝ) := by linarith
  have hle : (S.card : ℝ)⁻¹ ≤ 3 / (p : ℝ) := by
    rw [← one_div]
    exact (div_le_div_iff₀ hk hp).2 (by linarith)
  have hp0 : 0 ≤ (p : ℝ)⁻¹ := inv_nonneg.mpr hp.le
  have hk0 : 0 ≤ (S.card : ℝ)⁻¹ := inv_nonneg.mpr hk.le
  simp only [centeredCirculant, Matrix.sub_apply, normalizedCirculant_apply, Matrix.of_apply]
  apply abs_le.mpr
  rw [div_eq_mul_inv] at hle ⊢
  split <;> constructor <;> linarith

/-- The Fourier eigenvalue of the centered normalized circulant. -/
def centeredFourier (S : Finset (ZMod p)) (l : ZMod p) : ℂ :=
  if l = 0 then 0 else (S.card : ℂ)⁻¹ * supportFourier S l

def fourierMatrix (p : ℕ) [NeZero p] : Matrix (ZMod p) (ZMod p) ℂ :=
  fun i l => ZMod.stdAddChar (l * i)

theorem fourierMatrix_gram :
    (fourierMatrix p)ᴴ * fourierMatrix p = (p : ℂ) • 1 := by
  ext l l'
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, fourierMatrix,
    Matrix.smul_apply, smul_eq_mul, RCLike.star_def]
  simp_rw [mul_comm (conj (ZMod.stdAddChar (l * _))), mul_comm l, mul_comm l']
  rw [character_orthogonality]
  by_cases h : l = l'
  · subst l'
    simp
  · simp [h, Ne.symm h]

theorem centeredCirculant_eigenvector (S : Finset (ZMod p)) (hS : S.Nonempty)
    (l : ZMod p) :
    ((centeredCirculant S).map Complex.ofRealHom).mulVec
      (fun i => ZMod.stdAddChar (l * i)) =
      centeredFourier S l • (fun i => ZMod.stdAddChar (l * i)) := by
  let C := (binaryCirculant S).map (Nat.cast : ℕ → ℂ)
  let J : Matrix (ZMod p) (ZMod p) ℂ := Matrix.of (fun _ _ => (p : ℂ)⁻¹)
  have hmap : (centeredCirculant S).map Complex.ofRealHom = (S.card : ℂ)⁻¹ • C - J := by
    ext i j
    simp [centeredCirculant, normalizedCirculant, C, J, Matrix.map_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply]
  rw [hmap, Matrix.sub_mulVec, Matrix.smul_mulVec, binaryCirculant_mulVec_character]
  have hJ (i : ZMod p) : (J.mulVec (fun i => ZMod.stdAddChar (l * i))) i =
      (p : ℂ)⁻¹ * (if l = 0 then (p : ℂ) else 0) := by
    change (∑ i : ZMod p, (p : ℂ)⁻¹ * ZMod.stdAddChar (l * i)) = _
    rw [← Finset.mul_sum, standardCharacter_sum]
  funext i
  rw [Pi.sub_apply, hJ]
  simp only [Pi.smul_apply, smul_eq_mul]
  unfold centeredFourier
  split_ifs with h
  · subst l
    have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
    have hk : (S.card : ℂ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hS
    simp [supportFourier, AddChar.map_zero_eq_one, hp, hk]
  · simp
    ring

/-- The actual real Gram determinant is the product of the squared-modulus
Fourier factors. No asymptotic approximation is used in this identity. -/
theorem centeredCirculant_det (S : Finset (ZMod p)) (hS : S.Nonempty) :
    (1 - (centeredCirculant S)ᵀ * centeredCirculant S).det =
      ∏ l : ZMod p, (1 - ‖centeredFourier S l‖ ^ 2) := by
  let F := fourierMatrix p
  let A := (centeredCirculant S).map Complex.ofRealHom
  let D := Matrix.diagonal (centeredFourier S)
  have hgram : Fᴴ * F = (p : ℂ) • 1 := fourierMatrix_gram
  have hAF : A * F = F * D := by
    ext i l
    rw [Matrix.mul_diagonal]
    exact (congrFun (centeredCirculant_eigenvector S hS l) i).trans (mul_comm ..)
  have hFA : Fᴴ * Aᴴ = Dᴴ * Fᴴ := by
    simpa only [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose hAF
  have hprod : Fᴴ * (1 - Aᴴ * A) * F = (p : ℂ) • (1 - Dᴴ * D) := by
    calc
      _ = Fᴴ * F - (Fᴴ * Aᴴ) * (A * F) := by noncomm_ring
      _ = Fᴴ * F - Dᴴ * (Fᴴ * F) * D := by
        rw [hAF, hFA]
        noncomm_ring
      _ = _ := by
        rw [hgram, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, smul_sub]
  have hp : (p : ℂ) ^ Fintype.card (ZMod p) ≠ 0 := by
    exact pow_ne_zero _ (by exact_mod_cast NeZero.ne p)
  have hdet := congrArg Matrix.det hprod
  have hg := congrArg Matrix.det hgram
  simp only [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at hg hdet
  have hd : (1 - Aᴴ * A).det = (1 - Dᴴ * D).det := by
    rw [show Fᴴ.det * (1 - Aᴴ * A).det * F.det =
      Fᴴ.det * F.det * (1 - Aᴴ * A).det by ring, hg] at hdet
    exact mul_left_cancel₀ hp hdet
  have hdiag : 1 - Dᴴ * D =
      Matrix.diagonal (fun l => (1 - ‖centeredFourier S l‖ ^ 2 : ℝ) : ZMod p → ℂ) := by
    ext i j
    by_cases h : i = j
    · subst j
      simpa [D, Matrix.conjTranspose_apply, Matrix.mul_diagonal, RCLike.star_def, mul_comm]
        using congrArg ((1 : ℂ) - ·) (RCLike.mul_conj (centeredFourier S i))
    · simp [D, h]
  apply Complex.ofReal_injective
  have hmap : (1 - (centeredCirculant S)ᵀ * centeredCirculant S).map Complex.ofRealHom =
      1 - Aᴴ * A := by
    have hA : ((centeredCirculant S)ᵀ).map Complex.ofRealHom = Aᴴ := by
      ext i j
      simp [A, Matrix.map_apply, Matrix.transpose_apply, Matrix.conjTranspose_apply,
        RCLike.star_def]
    have hM := Matrix.map_mul (f := Complex.ofRealHom)
      (L := (centeredCirculant S)ᵀ) (M := centeredCirculant S)
    ext i j
    have hM' := congrArg (fun M : Matrix (ZMod p) (ZMod p) ℂ => M i j) hM
    change Complex.ofRealHom (((centeredCirculant S)ᵀ * centeredCirculant S) i j) = _ at hM'
    rw [Matrix.map_apply, Matrix.sub_apply, map_sub, hM', hA, Matrix.sub_apply]
    by_cases h : i = j
    · subst j
      simp [A]
    · simp [A, h]
  change Complex.ofRealHom ((1 - (centeredCirculant S)ᵀ * centeredCirculant S).det) =
    Complex.ofRealHom _
  rw [Complex.ofRealHom.map_det]
  change ((1 - (centeredCirculant S)ᵀ * centeredCirculant S).map Complex.ofRealHom).det = _
  rw [hmap, hd, hdiag, Matrix.det_diagonal, map_prod]
  rfl

end

end NemethSeberryShu
end

-- ===== from lean/Conjectures/NemethSeberryShuCounting.lean =====
section
/-!
# Németh–Seberry–Shu conjecture

The counting reduction in §3 of the existing written disproof.  This file
does not assume the conjecture's negation.  It isolates the genuinely missing
analytic input as the existence of arbitrarily many distinct permanent
values at every dense row sum, uniformly for all sufficiently large primes.
The reduction from that input is fully checked; the input is not yet checked.
-/

namespace NemethSeberryShu

/-- Integer row sums in the source's closed density interval `[p/3, 2p/3]`. -/
def denseRowSums (p : ℕ) : Finset ℕ :=
  Finset.Icc ((p + 2) / 3) (2 * p / 3)

theorem denseRowSums_card (p : ℕ) :
    (denseRowSums p).card = 2 * p / 3 + 1 - (p + 2) / 3 := by
  simp [denseRowSums]

theorem denseRowSums_lt {p k : ℕ} (hp : 2 ≤ p) (hk : k ∈ denseRowSums p) : k < p := by
  simp only [denseRowSums, Finset.mem_Icc] at hk
  omega

/-- A convenient uniform linear lower bound; the exact count is above. -/
theorem four_mul_denseRowSums_card {p : ℕ} (hp : 2 ≤ p) :
    p ≤ 4 * (denseRowSums p).card := by
  rw [denseRowSums_card]
  omega

instance primeOrder_neZero (q : Nat.Primes) : NeZero q.val :=
  ⟨q.property.ne_zero⟩

/-- The quantity `V(p)` from the source, on the type of prime orders. -/
noncomputable def primePermanentCount (q : Nat.Primes) : ℕ :=
  (permanentValues q.val).card

/-- The exact finite-family output needed from the unformalized analytic argument. -/
def HasDensePermanentFamilies (q : Nat.Primes) (M : ℕ) : Prop :=
  ∃ S : denseRowSums q.val → Fin M → Finset (ZMod q.val),
    (∀ k j, (S k j).card = k.val) ∧
    ∀ k, Function.Injective fun j ↦ (binaryCirculant (S k j)).permanent

theorem dense_family_count (q : Nat.Primes) (M : ℕ)
    (h : HasDensePermanentFamilies q M) :
    M * (2 * q.val / 3 + 1 - (q.val + 2) / 3) ≤ primePermanentCount q := by
  obtain ⟨S, hcard, hsep⟩ := h
  rw [← denseRowSums_card]
  exact row_family_count q.property (denseRowSums q.val) M
    (fun _ hk ↦ denseRowSums_lt q.property.two_le hk) S hcard hsep

/-- Uniform dense-row separation implies eventual domination of every linear bound.

The premise is still an open formalization obligation: §1 constructs Fourier
profiles and §2 uses the uniform permanent approximation to establish it.
-/
theorem eventually_superlinear_of_dense_families
    (hfamilies : ∀ M : ℕ, ∃ N : ℕ, ∀ q : Nat.Primes, N ≤ q.val →
      HasDensePermanentFamilies q M) :
    ∀ B : ℕ, ∃ N : ℕ, ∀ q : Nat.Primes, N ≤ q.val →
      B * q.val < primePermanentCount q := by
  intro B
  obtain ⟨N, hN⟩ := hfamilies (4 * (B + 1))
  refine ⟨N, fun q hq ↦ ?_⟩
  have hc := dense_family_count q (4 * (B + 1)) (hN q hq)
  rw [← denseRowSums_card] at hc
  have hd := four_mul_denseRowSums_card q.property.two_le
  have hm := Nat.mul_le_mul_left (B + 1) hd
  have hp := q.property.pos
  nlinarith

/-- In particular the dense-family premise rules out the conjectured `O(p)` bound.

Natural constants suffice to express a linear upper bound for the
natural-valued counting function.  There is no bound asserted without the
explicit family premise.
-/
theorem no_eventual_linear_bound_of_dense_families
    (hfamilies : ∀ M : ℕ, ∃ N : ℕ, ∀ q : Nat.Primes, N ≤ q.val →
      HasDensePermanentFamilies q M) :
    ¬ ∃ B N : ℕ, ∀ q : Nat.Primes, N ≤ q.val →
      primePermanentCount q ≤ B * q.val := by
  rintro ⟨B, N, hbound⟩
  obtain ⟨K, hK⟩ := eventually_superlinear_of_dense_families hfamilies B
  obtain ⟨p, hpge, hp⟩ := Nat.exists_infinite_primes (max N K)
  let q : Nat.Primes := ⟨p, hp⟩
  have hN : N ≤ q.val := (le_max_left N K).trans hpge
  have hK' : K ≤ q.val := (le_max_right N K).trans hpge
  exact (not_lt_of_ge (hbound q hN)) (hK q hK')

end NemethSeberryShu
end

-- ===== from lean/Conjectures/NemethSeberryShuLogSeparation.lean =====
section
namespace NemethSeberryShu

/-- The logarithmic determinant correction for the two exceptional modes. -/
noncomputable def logModeCorrection (x : ℝ) := -Real.log (1 - x) - x

theorem logModeCorrection_strictMono :
    StrictMonoOn logModeCorrection (Set.Ioo (0 : ℝ) 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
  · intro x hx
    have h : 1 - x ≠ 0 := ne_of_gt (sub_pos.mpr hx.2)
    exact (((continuousAt_const.sub continuousAt_id).log h).neg.sub
      continuousAt_id).continuousWithinAt
  · intro x hx
    have hx' : x ∈ Set.Ioo (0 : ℝ) 1 := interior_subset hx
    have hpos : 0 < 1 - x := sub_pos.mpr hx'.2
    have hD : HasDerivAt logModeCorrection ((1 - x)⁻¹ - 1) x := by
      convert (((((hasDerivAt_const x (1 : ℝ)).sub (hasDerivAt_id x)).log
          hpos.ne').neg).sub (hasDerivAt_id x)) using 1 <;>
        first
        | rfl
        | (funext y; simp [logModeCorrection])
        | simp only [Pi.sub_apply, id_eq, zero_sub, neg_div, neg_neg, one_div]
    rw [hD.deriv]
    have hi : 1 < (1 - x)⁻¹ := (one_lt_inv₀ hpos).mpr (by linarith [hx'.1])
    linarith

/-- The real-valued limit profile in §2 of the written disproof. -/
noncomputable def permanentLogProfile (density amplitude : ℝ) :=
    (density⁻¹ - 1) / 2 + logModeCorrection ((amplitude / density) ^ 2)

private theorem mode_mem_interval {density amplitude : ℝ}
    (hρ : density ∈ Set.Icc (1 / 3 : ℝ) (2 / 3))
    (ha : amplitude ∈ Set.Icc (1 / 24 : ℝ) (1 / 12)) :
    (amplitude / density) ^ 2 ∈ Set.Ioo (0 : ℝ) 1 := by
  have hd : 0 < density := lt_of_lt_of_le (by norm_num) hρ.1
  have hapos : 0 < amplitude := lt_of_lt_of_le (by norm_num) ha.1
  have hq : 0 < amplitude / density := div_pos hapos hd
  have hlt : amplitude / density < 1 :=
    (div_lt_one₀ hd).2 ((ha.2.trans_lt (by norm_num)).trans_le hρ.1)
  exact ⟨by positivity, by nlinarith [mul_pos hq (sub_pos.mpr hlt)]⟩

theorem permanentLogProfile_strictMono {density : ℝ}
    (hρ : density ∈ Set.Icc (1 / 3 : ℝ) (2 / 3)) :
    StrictMonoOn (permanentLogProfile density) (Set.Icc (1 / 24 : ℝ) (1 / 12)) := by
  intro a ha b hb hab
  have hd : 0 < density := lt_of_lt_of_le (by norm_num) hρ.1
  have hap : 0 < a / density := div_pos (lt_of_lt_of_le (by norm_num) ha.1) hd
  have hbp : 0 < b / density := div_pos (lt_of_lt_of_le (by norm_num) hb.1) hd
  have hq : a / density < b / density := (div_lt_div_iff_of_pos_right hd).2 hab
  have hs : (a / density) ^ 2 < (b / density) ^ 2 := by
    nlinarith [mul_pos (sub_pos.mpr hq) (add_pos hbp hap)]
  exact add_lt_add_right
    (logModeCorrection_strictMono (mode_mem_interval hρ ha) (mode_mem_interval hρ hb) hs) _

theorem permanentLogProfile_continuousOn {amplitude : ℝ}
    (ha : amplitude ∈ Set.Icc (1 / 24 : ℝ) (1 / 12)) :
    ContinuousOn (fun density => permanentLogProfile density amplitude)
      (Set.Icc (1 / 3 : ℝ) (2 / 3)) := by
  intro density hdensity
  have hd : 0 < density := lt_of_lt_of_le (by norm_num) hdensity.1
  have hlt := (mode_mem_interval hdensity ha).2
  have hq : ContinuousAt (fun r : ℝ => (amplitude / r) ^ 2) density :=
    (continuousAt_const.div continuousAt_id hd.ne').pow 2
  have hl := (continuousAt_const.sub hq).log (ne_of_gt (sub_pos.mpr hlt))
  have hbase : ContinuousAt (fun r : ℝ => (r⁻¹ - 1) / 2) density :=
    ((continuousAt_id.inv₀ hd.ne').sub continuousAt_const).div_const 2
  exact (hbase.add (hl.neg.sub hq)).continuousWithinAt

/-- An amplitude pair separates uniformly for every real density in the closed
dense-row interval. This is the compactness step, not a permanent asymptotic. -/
theorem permanentLogProfile_uniform_gap {a b : ℝ}
    (ha : a ∈ Set.Icc (1 / 24 : ℝ) (1 / 12))
    (hb : b ∈ Set.Icc (1 / 24 : ℝ) (1 / 12)) (hab : a < b) :
    ∃ ε > 0, ∀ ρ ∈ Set.Icc (1 / 3 : ℝ) (2 / 3),
      ε ≤ permanentLogProfile ρ b - permanentLogProfile ρ a := by
  apply isCompact_Icc.exists_forall_le'
    ((permanentLogProfile_continuousOn hb).sub (permanentLogProfile_continuousOn ha))
  intro ρ hρ
  exact sub_pos.mpr (permanentLogProfile_strictMono hρ ha hb hab)

/-- A common separation constant for all distinct ordered members of a finite
increasing list of amplitudes, uniform over the full density interval. -/
theorem permanentLogProfile_finite_uniform_gap {m : ℕ} (a : Fin m → ℝ)
    (ha : ∀ j, a j ∈ Set.Icc (1 / 24 : ℝ) (1 / 12)) (hmono : StrictMono a) :
    ∃ ε > 0, ∀ ρ ∈ Set.Icc (1 / 3 : ℝ) (2 / 3), ∀ i j, i < j →
      ε ≤ permanentLogProfile ρ (a j) - permanentLogProfile ρ (a i) := by
  classical
  have hpair (q : Fin m × Fin m) :
      ∃ ε > 0, ∀ ρ ∈ Set.Icc (1 / 3 : ℝ) (2 / 3), q.1 < q.2 →
        ε ≤ permanentLogProfile ρ (a q.2) - permanentLogProfile ρ (a q.1) := by
    by_cases h : q.1 < q.2
    · obtain ⟨ε, hε, H⟩ := permanentLogProfile_uniform_gap
        (ha q.1) (ha q.2) (hmono h)
      exact ⟨ε, hε, fun ρ hρ _ => H ρ hρ⟩
    · exact ⟨1, by norm_num, fun _ _ h' => (h h').elim⟩
  choose Δ hΔ hbound using hpair
  by_cases h : (Finset.univ : Finset (Fin m × Fin m)).Nonempty
  · refine ⟨Finset.univ.inf' h Δ, ?_, ?_⟩
    · exact (Finset.lt_inf'_iff h).2 (fun q _ => hΔ q)
    · intro ρ hρ i j hij
      exact (Finset.inf'_le Δ (Finset.mem_univ (i, j))).trans
        (hbound (i, j) ρ hρ hij)
  · refine ⟨1, by norm_num, ?_⟩
    intro _ _ i j _
    exact (h ⟨(i, j), Finset.mem_univ _⟩).elim

/-- Tiny uniform profile errors on a finite increasing amplitude set force
strict ordering of the observed real values. -/
theorem strictly_ordered_of_profile_error {m : ℕ} (a : Fin m → ℝ)
    (ha : ∀ j, a j ∈ Set.Icc (1 / 24 : ℝ) (1 / 12)) (hmono : StrictMono a) :
    ∃ η > 0, ∀ ρ ∈ Set.Icc (1 / 3 : ℝ) (2 / 3), ∀ y : Fin m → ℝ,
      (∀ j, |y j - permanentLogProfile ρ (a j)| ≤ η) → StrictMono y := by
  obtain ⟨ε, hε, H⟩ := permanentLogProfile_finite_uniform_gap a ha hmono
  refine ⟨ε / 3, by positivity, ?_⟩
  intro ρ hρ y hy i j hij
  have hg := H ρ hρ i j hij
  have hi := (abs_le.mp (hy i)).2
  have hj := (abs_le.mp (hy j)).1
  linarith

/-- A finite increasing family of allowed amplitudes, including the empty case. -/
theorem exists_amplitude_family (m : ℕ) :
    ∃ a : Fin m → ℝ, (∀ j, a j ∈ Set.Icc (1 / 24 : ℝ) (1 / 12)) ∧ StrictMono a := by
  let a (j : Fin m) : ℝ := 1 / 24 + (j.val : ℝ) / (24 * m)
  refine ⟨a, ?_, ?_⟩
  · intro j
    have hm : 0 < (m : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
    have hj : (j.val : ℝ) < (m : ℝ) := by exact_mod_cast j.isLt
    have hden : 0 < 24 * (m : ℝ) := by positivity
    have hq : (j.val : ℝ) / (24 * m) ≤ 1 / 24 :=
      (div_le_iff₀ hden).2 (by linarith)
    have hq0 : 0 ≤ (j.val : ℝ) / (24 * m) := by positivity
    exact ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
  · intro i j hij
    have hm : 0 < (m : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt j.isLt)
    have hden : 0 < 24 * (m : ℝ) := by positivity
    have hij' : (i.val : ℝ) < (j.val : ℝ) := by exact_mod_cast hij
    exact add_lt_add_right ((div_lt_div_iff_of_pos_right hden).2 hij') _

theorem density_mem_denseRowInterval {p k : ℕ} (hp : 0 < p)
    (hk : k ∈ denseRowSums p) :
    (k : ℝ) / p ∈ Set.Icc (1 / 3 : ℝ) (2 / 3) := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  simp only [denseRowSums, Finset.mem_Icc] at hk
  have hl : p ≤ 3 * k := by omega
  have hu : 3 * k ≤ 2 * p := by omega
  have hl' : (p : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast hl
  have hu' : 3 * (k : ℝ) ≤ 2 * (p : ℝ) := by exact_mod_cast hu
  exact ⟨(le_div_iff₀ hp').2 (by linarith), (div_le_iff₀ hp').2 (by linarith)⟩

/-- The normalized logarithmic permanent used in §2. -/
noncomputable def normalizedLogPermanent {p : ℕ} [NeZero p] (k : ℕ) (S : Finset (ZMod p)) : ℝ :=
  Real.log (((p : ℝ) ^ p * ((binaryCirculant S).permanent : ℝ)) /
    ((p.factorial : ℝ) * (k : ℝ) ^ p))

/-- The still-unformalized uniform consequence of the permanent asymptotic. -/
def UniformLogProfileApproximation : Prop :=
  ∀ η > (0 : ℝ), ∃ N : ℕ, ∀ q : Nat.Primes, N ≤ q.val →
    ∀ k : denseRowSums q.val, ∀ a ∈ Set.Icc (1 / 24 : ℝ) (1 / 12),
      ∃ S : Finset (ZMod q.val), S.card = k.val ∧
        |normalizedLogPermanent k.val S -
            permanentLogProfile ((k.val : ℝ) / q.val) a| ≤ η

/-- The uniform log-profile approximation alone would discharge the remaining
dense-family premise, without assuming positivity or injectivity of a transform. -/
theorem dense_families_of_uniform_log_profile (h : UniformLogProfileApproximation) :
    ∀ m : ℕ, ∃ N : ℕ, ∀ q : Nat.Primes, N ≤ q.val →
      HasDensePermanentFamilies q m := by
  intro m
  obtain ⟨a, ha, hm⟩ := exists_amplitude_family m
  obtain ⟨η, hη, H⟩ := strictly_ordered_of_profile_error a ha hm
  obtain ⟨N, hN⟩ := h η hη
  refine ⟨N, fun q hq => ?_⟩
  have hex (k : denseRowSums q.val) (j : Fin m) :=
    hN q hq k (a j) (ha j)
  choose S hcard herror using hex
  refine ⟨S, hcard, fun k i j hij => ?_⟩
  have hstrict := H ((k.val : ℝ) / q.val)
    (density_mem_denseRowInterval q.property.pos k.property)
    (fun j => normalizedLogPermanent k.val (S k j)) (herror k)
  have he : normalizedLogPermanent k.val (S k i) =
      normalizedLogPermanent k.val (S k j) := by
    exact congrArg (fun n : ℕ => Real.log (((q.val : ℝ) ^ q.val * (n : ℝ)) /
      ((q.val.factorial : ℝ) * (k.val : ℝ) ^ q.val))) hij
  exact hstrict.injective he

/-- The original linear bound is impossible if the normalized-log profile
convergence is established uniformly. No approximation axiom is introduced. -/
theorem no_eventual_linear_bound_of_uniform_log_profile
    (h : UniformLogProfileApproximation) :
    ¬ ∃ B N : ℕ, ∀ q : Nat.Primes, N ≤ q.val →
      primePermanentCount q ≤ B * q.val :=
  no_eventual_linear_bound_of_dense_families (dense_families_of_uniform_log_profile h)

end NemethSeberryShu
end

-- ===== from lean/Conjectures/NemethSeberryShuQuadratic.lean =====
section
/-! Quantitative amplitude separation and counting for the quadratic lower bound. -/

namespace NemethSeberryShu

theorem logModeCorrection_sub_lower {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) (hy : y < 1) :
    x * (y - x) ≤ logModeCorrection y - logModeCorrection x := by
  have hx' : 0 < 1 - x := by linarith
  have hy' : 0 < 1 - y := by linarith
  have h := Real.log_le_sub_one_of_pos (div_pos hy' hx')
  rw [Real.log_div hy'.ne' hx'.ne'] at h
  have hdiv : (1 - y) / (1 - x) - 1 = -(y - x) / (1 - x) := by
    field_simp
    ring
  rw [hdiv, neg_div] at h
  have hfrac : y - x ≤ (y - x) / (1 - x) := by
    apply (le_div_iff₀ hx').2
    nlinarith [mul_nonneg hx (sub_nonneg.mpr hxy)]
  have hextra : x * (y - x) ≤ x * ((y - x) / (1 - x)) :=
    mul_le_mul_of_nonneg_left hfrac hx
  have hid : x * ((y - x) / (1 - x)) = (y - x) / (1 - x) - (y - x) := by
    field_simp
    ring
  rw [hid] at hextra
  unfold logModeCorrection
  linarith

/-- An explicit slope bound for the profile, uniform over the entire dense interval. -/
theorem permanentLogProfile_sub_lower {ρ a b : ℝ}
    (hρ : ρ ∈ Set.Icc (1 / 3 : ℝ) (2 / 3))
    (ha : a ∈ Set.Icc (1 / 24 : ℝ) (1 / 12))
    (hb : b ∈ Set.Icc (1 / 24 : ℝ) (1 / 12)) (hab : a ≤ b) :
    (b - a) / 4096 ≤ permanentLogProfile ρ b - permanentLogProfile ρ a := by
  obtain ⟨hlρ, huρ⟩ := hρ
  obtain ⟨hla, hua⟩ := ha
  obtain ⟨hlb, hub⟩ := hb
  have hρpos : 0 < ρ := by linarith
  have hdiva : (1 / 16 : ℝ) ≤ a / ρ := (le_div_iff₀ hρpos).2 (by linarith)
  have hdivb : b / ρ < 1 := (div_lt_one₀ hρpos).2 (by linarith)
  have hdiff : b - a ≤ (b - a) / ρ := by
    apply (le_div_iff₀ hρpos).2
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) (show 0 ≤ 1 - ρ by linarith)]
  have hsum : (1 / 12 : ℝ) ≤ (b + a) / ρ := (le_div_iff₀ hρpos).2 (by linarith)
  have hsqdiff : (b - a) / 12 ≤ (b / ρ) ^ 2 - (a / ρ) ^ 2 := by
    have hprod := mul_le_mul hdiff hsum (by norm_num : (0 : ℝ) ≤ 1 / 12)
      (by positivity : 0 ≤ (b - a) / ρ)
    rw [show (b - a) / ρ * ((b + a) / ρ) = (b / ρ) ^ 2 - (a / ρ) ^ 2 by
      ring] at hprod
    linarith
  have hgap : 0 ≤ (b / ρ) ^ 2 - (a / ρ) ^ 2 :=
    (div_nonneg (sub_nonneg.mpr hab) (by norm_num : (0 : ℝ) ≤ 12)).trans hsqdiff
  have hsqb : (b / ρ) ^ 2 < 1 := by
    have hpos : 0 < b / ρ := div_pos (by linarith) hρpos
    nlinarith [mul_pos (sub_pos.mpr hdivb) (show 0 < 1 + b / ρ by linarith)]
  have hsqa : (1 / 256 : ℝ) ≤ (a / ρ) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hdiva) (show 0 ≤ a / ρ + 1 / 16 by linarith)]
  have hprod := mul_le_mul hsqa hsqdiff (by positivity : 0 ≤ (b - a) / 12)
    (sq_nonneg (a / ρ))
  have hmode := logModeCorrection_sub_lower (sq_nonneg (a / ρ)) (sub_nonneg.mp hgap) hsqb
  unfold permanentLogProfile
  linarith

/-- The rate required of the analytic and Fourier steps in the written refinement. -/
def QuantitativeLogProfileApproximation : Prop :=
  ∃ C > (0 : ℝ), ∃ N : ℕ, ∀ q : Nat.Primes, N ≤ q.val →
    ∀ k : denseRowSums q.val, ∀ a ∈ Set.Icc (1 / 24 : ℝ) (1 / 12),
      ∃ S : Finset (ZMod q.val), S.card = k.val ∧
        |normalizedLogPermanent k.val S -
            permanentLogProfile ((k.val : ℝ) / q.val) a| ≤ C / q.val

/-- An error of order `1/p` permits a uniform grid with linearly many
distinct permanents at every dense row sum. -/
theorem dense_families_of_quantitative_log_profile (h : QuantitativeLogProfileApproximation) :
    ∃ W : ℕ, 0 < W ∧ ∃ N : ℕ, W ≤ N ∧ ∀ q : Nat.Primes, N ≤ q.val →
      HasDensePermanentFamilies q (q.val / W) := by
  obtain ⟨C, hC, N, hN⟩ := h
  obtain ⟨L, hL⟩ := exists_nat_gt (8192 * C)
  have hLpos : 0 < (L : ℝ) := by linarith
  let W := 24 * L
  have hWpos : 0 < W := by
    have : 0 < L := by exact_mod_cast hLpos
    exact Nat.mul_pos (by decide) this
  refine ⟨W, hWpos, max N W, le_max_right .., fun q hq => ?_⟩
  have hp : 0 < (q.val : ℝ) := by exact_mod_cast q.property.pos
  let a (j : Fin (q.val / W)) : ℝ := 1 / 24 + (j.val : ℝ) * L / q.val
  have ha (j : Fin (q.val / W)) : a j ∈ Set.Icc (1 / 24 : ℝ) (1 / 12) := by
    have hj : j.val * W ≤ q.val :=
      (Nat.mul_le_mul_right W j.isLt.le).trans (Nat.div_mul_le_self _ _)
    have hj' : (j.val : ℝ) * (24 * (L : ℝ)) ≤ q.val := by exact_mod_cast hj
    have hu : (j.val : ℝ) * L / q.val ≤ 1 / 24 := by
      apply (div_le_iff₀ hp).2
      linarith
    have hl : 0 ≤ (j.val : ℝ) * L / q.val := by positivity
    exact ⟨by dsimp [a]; linarith, by dsimp [a]; linarith⟩
  have hex (k : denseRowSums q.val) (j : Fin (q.val / W)) :=
    hN q ((le_max_left N W).trans hq) k (a j) (ha j)
  choose S hcard herror using hex
  refine ⟨S, hcard, fun k => ?_⟩
  have hstrict : StrictMono fun j => normalizedLogPermanent k.val (S k j) := by
    intro i j hij
    have hij' : (i.val : ℝ) + 1 ≤ j.val := by
      exact_mod_cast (Nat.succ_le_of_lt (show i.val < j.val from hij))
    have hstep : (L : ℝ) / q.val ≤ a j - a i := by
      have hmul := mul_le_mul_of_nonneg_right hij' hLpos.le
      dsimp [a]
      rw [add_sub_add_left_eq_sub, ← sub_div]
      apply (div_le_div_iff_of_pos_right hp).2
      linarith
    have hab := sub_nonneg.mp ((div_nonneg hLpos.le hp.le).trans hstep)
    have hgap := permanentLogProfile_sub_lower
      (density_mem_denseRowInterval q.property.pos k.property) (ha i) (ha j) hab
    have hrate : 2 * (C / q.val) < ((L : ℝ) / q.val) / 4096 := by
      have hcast : (8192 * C) / (q.val : ℝ) < (L : ℝ) / q.val :=
        (div_lt_div_iff_of_pos_right hp).2 hL
      rw [mul_div_assoc] at hcast
      linarith
    have hi := (abs_le.mp (herror k i)).2
    have hj := (abs_le.mp (herror k j)).1
    linarith
  intro i j hij
  exact hstrict.injective (congrArg (fun n : ℕ =>
    Real.log (((q.val : ℝ) ^ q.val * (n : ℝ)) /
      ((q.val.factorial : ℝ) * (k.val : ℝ) ^ q.val))) hij)

/-- The quadratic lower bound for the number of actual binary-circulant permanent
values, conditional only on the quantitative normalized-log approximation. -/
theorem quadratic_lower_bound_of_quantitative_log_profile
    (h : QuantitativeLogProfileApproximation) :
    ∃ c > (0 : ℝ), ∃ N : ℕ, ∀ q : Nat.Primes, N ≤ q.val →
      c * (q.val : ℝ) ^ 2 ≤ (primePermanentCount q : ℝ) := by
  obtain ⟨W, hW, N, hNW, hN⟩ := dense_families_of_quantitative_log_profile h
  refine ⟨1 / (8 * (W : ℝ)), by positivity, N, fun q hq => ?_⟩
  have hmod := Nat.mod_lt q.val hW
  have heq := Nat.mod_add_div q.val W
  have hWle : W ≤ q.val := hNW.trans hq
  have hWmul : W ≤ W * (q.val / W) := by
    have hge := (Nat.le_div_iff_mul_le hW).2 (by simpa using hWle : 1 * W ≤ q.val)
    simpa using Nat.mul_le_mul_left W hge
  have hp : q.val ≤ 2 * (W * (q.val / W)) := by omega
  have hd := four_mul_denseRowSums_card q.property.two_le
  have hc := dense_family_count q (q.val / W) (hN q hq)
  rw [← denseRowSums_card] at hc
  have hmul := Nat.mul_le_mul hp hd
  have hqbound : q.val ^ 2 ≤ 8 * W * primePermanentCount q := by
    calc
      q.val ^ 2 = q.val * q.val := sq _
      _ ≤ (2 * (W * (q.val / W))) * (4 * (denseRowSums q.val).card) := hmul
      _ = (8 * W) * ((q.val / W) * (denseRowSums q.val).card) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hc
  have hreal : (q.val : ℝ) ^ 2 ≤ 8 * (W : ℝ) * (primePermanentCount q : ℝ) := by
    exact_mod_cast hqbound
  rw [div_mul_eq_mul_div, one_mul]
  exact (div_le_iff₀ (by positivity)).2 (by simpa only [mul_comm] using hreal)

end NemethSeberryShu
end

-- ===== from lean/Conjectures/NemethSeberryShuPermanentExpansion.lean =====
section
/-! An exact Gamma-integral representation of the normalized permanent. -/

open Finset MeasureTheory Set

namespace NemethSeberryShu

noncomputable section

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

def partialPermanentSum (B : Matrix ι ι ℝ) (s : Finset ι) : ℝ :=
  ∑ σ : Equiv.Perm ι, ∏ i ∈ s, B (σ i) i

theorem permanent_add_constant (B : Matrix ι ι ℝ) (c : ℝ) :
    (B + Matrix.of (fun _ _ => c)).permanent =
      ∑ s : Finset ι, c ^ (Fintype.card ι - s.card) * partialPermanentSum B s := by
  unfold Matrix.permanent partialPermanentSum
  simp only [Matrix.add_apply, Matrix.of_apply, Fintype.prod_add]
  rw [sum_comm]
  apply sum_congr rfl
  intro s _
  rw [mul_sum]
  apply sum_congr rfl
  intro σ _
  rw [Finset.prod_const, Finset.card_compl, mul_comm]

/-- The generating polynomial of partial permutation weights. Each extendible
partial permutation of size `k` contributes through `(n-k)!` extensions
to the sum, so the factorial denominator gives its weight once. -/
def permanentExpansion (B : Matrix ι ι ℝ) (z : ℝ) : ℝ :=
  ∑ s : Finset ι, z ^ s.card *
    (partialPermanentSum B s / ((Fintype.card ι - s.card).factorial : ℝ))

private theorem gamma_monomial (k : ℕ) :
    (∫ x in Ioi (0 : ℝ), Real.exp (-x) * x ^ k) = (k.factorial : ℝ) := by
  have h := Real.Gamma_eq_integral (show 0 < (k : ℝ) + 1 by positivity)
  simpa only [Real.Gamma_nat_eq_factorial, add_sub_cancel_right, Real.rpow_natCast] using h.symm

private theorem integrable_gamma_monomial (k : ℕ) :
    IntegrableOn (fun x : ℝ => Real.exp (-x) * x ^ k) (Ioi 0) := by
  have h := Real.GammaIntegral_convergent (show 0 < (k : ℝ) + 1 by positivity)
  simpa only [add_sub_cancel_right, Real.rpow_natCast] using h

/-- For a matrix `B` of positive order `n`, the normalized permanent of
`B + J/n` is the Gamma(n+1, 1) average of the partial-permutation polynomial
evaluated at `n/t`. The formula holds for arbitrary real entries. -/
theorem normalized_permanent_eq_gamma_integral (B : Matrix ι ι ℝ)
    (hn : 0 < Fintype.card ι) :
    let n := Fintype.card ι
    (n : ℝ) ^ n * (B + Matrix.of (fun _ _ => (n : ℝ)⁻¹)).permanent / (n.factorial : ℝ) =
      (∫ t in Ioi (0 : ℝ), Real.exp (-t) * t ^ n * permanentExpansion B ((n : ℝ) / t)) /
        (n.factorial : ℝ) := by
  let n := Fintype.card ι
  change (n : ℝ) ^ n * _ / _ = _ / _
  congr 1
  let a (s : Finset ι) : ℝ :=
    (n : ℝ) ^ s.card * (partialPermanentSum B s / ((n - s.card).factorial : ℝ))
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hcard (s : Finset ι) : s.card ≤ n := Finset.card_le_univ s
  have hpow (s : Finset ι) (x : ℝ) (hx : x ≠ 0) :
      x ^ n * ((n : ℝ) / x) ^ s.card = x ^ (n - s.card) * (n : ℝ) ^ s.card := by
    have hxpow : x ^ n = x ^ (n - s.card) * x ^ s.card := by
      rw [← pow_add, Nat.sub_add_cancel (hcard s)]
    rw [hxpow, div_pow]
    field_simp
  have hfun : EqOn (fun t : ℝ => Real.exp (-t) * t ^ n * permanentExpansion B ((n : ℝ) / t))
      (fun t : ℝ => ∑ s : Finset ι, (Real.exp (-t) * t ^ (n - s.card)) * a s) (Ioi 0) := by
    intro t ht
    have ht0 : t ≠ 0 := (mem_Ioi.mp ht).ne'
    simp only [permanentExpansion, mul_sum]
    apply sum_congr rfl
    intro s _
    rw [← mul_assoc, mul_assoc (Real.exp (-t)), hpow s t ht0]
    dsimp [a]
    ring
  rw [setIntegral_congr_fun measurableSet_Ioi hfun]
  rw [integral_finsetSum univ (fun s _ => (integrable_gamma_monomial (n - s.card)).mul_const _)]
  simp only [integral_mul_const, gamma_monomial]
  rw [permanent_add_constant, mul_sum]
  apply sum_congr rfl
  intro s _
  have hn' : n - s.card + s.card = n := Nat.sub_add_cancel (hcard s)
  have hfac : ((n - s.card).factorial : ℝ) ≠ 0 := by positivity
  have hleft : (n : ℝ) ^ n * (n : ℝ)⁻¹ ^ (n - s.card) = (n : ℝ) ^ s.card := by
    have hpower : (n : ℝ) ^ n = (n : ℝ) ^ (n - s.card) * (n : ℝ) ^ s.card := by
      rw [← pow_add, hn']
    rw [hpower, inv_pow]
    field_simp
  dsimp [a]
  rw [← mul_assoc, hleft]
  field_simp

end

end NemethSeberryShu
end

-- ===== from lean/Conjectures/NemethSeberryShuProfile.lean =====
section
/-! Scalar error estimates and the exact remaining permanent approximation. -/

open Finset MeasureTheory
open scoped ComplexConjugate Matrix

namespace NemethSeberryShu

noncomputable section

variable {p : ℕ} [NeZero p]

/-- The logarithm of the inverse square root of the actual Gram determinant. -/
def logDeterminantCorrection (S : Finset (ZMod p)) : ℝ :=
  -Real.log (1 - (centeredCirculant S)ᵀ * centeredCirculant S).det / 2

theorem normalizedLogPermanent_eq_matrix {S : Finset (ZMod p)} {k : ℕ}
    (hcard : S.card = k) :
    normalizedLogPermanent k S =
      Real.log (((p : ℝ) ^ p * (normalizedCirculant S).permanent) / (p.factorial : ℝ)) := by
  have hmap : ((binaryCirculant S).map (Nat.cast : ℕ → ℝ)).permanent =
      ((binaryCirculant S).permanent : ℝ) := by
    simp only [Matrix.permanent, Nat.cast_sum, Nat.cast_prod, Matrix.map_apply]
  rw [normalizedCirculant, Matrix.permanent_smul, ZMod.card, hmap, hcard, inv_pow,
    normalizedLogPermanent]
  congr 1
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The exact Gamma-integral reduction for the actual normalized log permanent. -/
theorem normalizedLogPermanent_eq_gamma_integral {S : Finset (ZMod p)} {k : ℕ}
    (hcard : S.card = k) :
    normalizedLogPermanent k S = Real.log (
      (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t) * t ^ p *
        permanentExpansion (centeredCirculant S) ((p : ℝ) / t)) / (p.factorial : ℝ)) := by
  rw [normalizedLogPermanent_eq_matrix hcard]
  congr 1
  have hp : 0 < Fintype.card (ZMod p) := by rw [ZMod.card]; exact Nat.pos_of_ne_zero (NeZero.ne p)
  have h := normalized_permanent_eq_gamma_integral (centeredCirculant S) hp
  dsimp only at h
  simpa only [ZMod.card, centeredCirculant, sub_add_cancel] using h

theorem centeredFourier_neg (S : Finset (ZMod p)) (l : ZMod p) :
    centeredFourier S (-l) = conj (centeredFourier S l) := by
  by_cases hl : l = 0
  · simp [hl, centeredFourier]
  · simp only [centeredFourier, neg_eq_zero, hl, ite_false, map_mul, map_inv₀,
      Complex.conj_natCast]
    congr 1
    simp [supportFourier, neg_mul, standardCharacter_neg, map_sum]

theorem centeredFourier_parseval {S : Finset (ZMod p)} (hS : S.Nonempty) :
    (∑ l : ZMod p, ‖centeredFourier S l‖ ^ 2) = (p : ℝ) / S.card - 1 := by
  have hcard : (S.card : ℝ) ≠ 0 := by exact_mod_cast card_ne_zero.mpr hS
  have hzero : supportFourier S 0 = (S.card : ℂ) := by
    simp [supportFourier, AddChar.map_zero_eq_one]
  have hsplit := sum_erase_add (s := (univ : Finset (ZMod p)))
    (fun l => ‖supportFourier S l‖ ^ 2) (mem_univ 0)
  rw [hzero, Complex.norm_natCast, supportFourier_parseval] at hsplit
  rw [← sum_erase_add (s := univ) _ (mem_univ (0 : ZMod p))]
  simp only [centeredFourier, ite_true, norm_zero, zero_pow two_ne_zero, add_zero]
  have he (l : ZMod p) (hl : l ∈ univ.erase (0 : ZMod p)) :
      ‖(if l = 0 then 0 else (S.card : ℂ)⁻¹ * supportFourier S l)‖ ^ 2 =
        ((S.card : ℝ)⁻¹)^2 * ‖supportFourier S l‖ ^ 2 := by
    rw [if_neg (ne_of_mem_erase hl), norm_mul, norm_inv, Complex.norm_natCast, mul_pow]
  rw [sum_congr rfl he, ← mul_sum, show
    (∑ l ∈ univ.erase (0 : ZMod p), ‖supportFourier S l‖ ^ 2) =
      (p : ℝ) * S.card - (S.card : ℝ) ^ 2 by linarith]
  field_simp

private theorem logModeCorrection_abs_le {x : ℝ} (hx : 0 ≤ x) (hhalf : x ≤ 1 / 4) :
    |logModeCorrection x| ≤ 2 * x ^ 2 := by
  have hlt : |x| < 1 := by rw [abs_of_nonneg hx]; linarith
  have h := Real.abs_log_sub_add_sum_range_le hlt 1
  simp only [sum_range_one, zero_add, pow_one, Nat.cast_zero, div_one, abs_of_nonneg hx] at h
  have h' : |logModeCorrection x| ≤ x ^ 2 / (1 - x) := by
    rw [logModeCorrection, show -Real.log (1 - x) - x = -(x + Real.log (1 - x)) by ring,
      abs_neg]
    exact h
  refine h'.trans ((div_le_iff₀ (by linarith)).2 ?_)
  nlinarith [mul_nonneg (sq_nonneg x) (show 0 ≤ 1 - 2 * x by linarith)]

private theorem logModeCorrection_lipschitz {x y : ℝ}
    (hx : x ∈ Set.Icc 0 (1 / 4)) (hy : y ∈ Set.Icc 0 (1 / 4)) :
    |logModeCorrection x - logModeCorrection y| ≤ |x - y| := by
  have ordered (u v : ℝ) (hu : u ∈ Set.Icc 0 (1 / 4)) (hv : v ∈ Set.Icc 0 (1 / 4))
      (h : u ≤ v) :
      0 ≤ logModeCorrection v - logModeCorrection u ∧
        logModeCorrection v - logModeCorrection u ≤ v - u := by
    have hu' : 0 < 1 - u := by linarith [hu.2]
    have hv' : 0 < 1 - v := by linarith [hv.2]
    have h₁ := Real.log_le_sub_one_of_pos (div_pos hv' hu')
    have h₂ := Real.log_le_sub_one_of_pos (div_pos hu' hv')
    rw [Real.log_div hv'.ne' hu'.ne'] at h₁
    rw [Real.log_div hu'.ne' hv'.ne'] at h₂
    have h₁' : (1 - v) / (1 - u) - 1 ≤ u - v := by
      rw [div_sub_one hu'.ne']
      apply (div_le_iff₀ hu').2
      nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr h)]
    have h₂' : (1 - u) / (1 - v) - 1 ≤ 2 * (v - u) := by
      rw [div_sub_one hv'.ne']
      apply (div_le_iff₀ hv').2
      nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1 - 2 * v by linarith [hv.2])]
    unfold logModeCorrection
    constructor <;> linarith
  rcases le_total x y with h | h
  · obtain ⟨he, hd⟩ := ordered x y hx hy h
    rw [abs_sub_comm (logModeCorrection x), abs_sub_comm x, abs_of_nonneg he,
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact hd
  · obtain ⟨he, hd⟩ := ordered y x hy hx h
    rwa [abs_of_nonneg he, abs_of_nonneg (sub_nonneg.mpr h)]

/-- All frequencies except the two conjugate peaks. The zero frequency is
included here and contributes zero for the centered matrix. -/
def bulkFrequencies (p : ℕ) [NeZero p] : Finset (ZMod p) :=
  (univ.erase (1 : ZMod p)).erase (-1)

/-- The deterministic error in the logarithmic profile consists of the error in
the squared exceptional modulus and the sum of the fourth powers of the bulk. -/
theorem logDeterminantCorrection_profile {S : Finset (ZMod p)} (hS : S.Nonempty)
    (hdistinct : (1 : ZMod p) ≠ -1) {a : ℝ}
    (ha : (a / ((S.card : ℝ) / p)) ^ 2 ≤ 1 / 4)
    (hgap : ∀ l, ‖centeredFourier S l‖ ≤ 1 / 2) :
    |logDeterminantCorrection S - permanentLogProfile ((S.card : ℝ) / p) a| ≤
      |‖centeredFourier S 1‖ ^ 2 - (a / ((S.card : ℝ) / p)) ^ 2| +
        ∑ l ∈ bulkFrequencies p, ‖centeredFourier S l‖ ^ 4 := by
  let x (l : ZMod p) := ‖centeredFourier S l‖ ^ 2
  let t := (a / ((S.card : ℝ) / p)) ^ 2
  have hx (l : ZMod p) : x l ∈ Set.Icc 0 (1 / 4) := by
    refine ⟨sq_nonneg _, ?_⟩
    dsimp [x]
    nlinarith [norm_nonneg (centeredFourier S l), hgap l]
  have hpos (l : ZMod p) : 0 < 1 - x l := by linarith [(hx l).2]
  have hsplit (f : ZMod p → ℝ) : ∑ l, f l =
      (∑ l ∈ bulkFrequencies p, f l) + f (-1) + f 1 := by
    have hmem : (-1 : ZMod p) ∈ univ.erase 1 :=
      mem_erase.mpr ⟨hdistinct.symm, mem_univ _⟩
    rw [bulkFrequencies, sum_erase_add (univ.erase 1) f hmem,
      sum_erase_add univ f (mem_univ _)]
  have hneg : x (-1) = x 1 := by simp [x, centeredFourier_neg]
  have hid : logDeterminantCorrection S - permanentLogProfile ((S.card : ℝ) / p) a =
      (logModeCorrection (x 1) - logModeCorrection t) +
        (∑ l ∈ bulkFrequencies p, logModeCorrection (x l)) / 2 := by
    unfold logDeterminantCorrection permanentLogProfile
    rw [centeredCirculant_det S hS]
    change -Real.log (∏ l, (1 - x l)) / 2 -
      ((((S.card : ℝ) / p)⁻¹ - 1) / 2 + logModeCorrection t) = _
    rw [Real.log_prod (fun l _ => (hpos l).ne')]
    have hpar : (∑ l, x l) = ((S.card : ℝ) / p)⁻¹ - 1 := by
      rw [inv_div]
      exact centeredFourier_parseval hS
    rw [← hpar]
    have hadd : ∑ l, logModeCorrection (x l) =
        -(∑ l, Real.log (1 - x l)) - ∑ l, x l := by
      simp [logModeCorrection, sum_sub_distrib, sum_neg_distrib]
    calc
      _ = (-(∑ l, Real.log (1 - x l)) - ∑ l, x l) / 2 - logModeCorrection t := by ring
      _ = _ := by
        rw [← hadd, hsplit (fun l => logModeCorrection (x l)), hneg]
        ring
  rw [hid]
  have hsum : |∑ l ∈ bulkFrequencies p, logModeCorrection (x l)| ≤
      2 * ∑ l ∈ bulkFrequencies p, ‖centeredFourier S l‖ ^ 4 := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    apply sum_le_sum
    intro l _
    have h := logModeCorrection_abs_le (hx l).1 (hx l).2
    simpa [x, ← pow_mul] using h
  have htri := abs_add_le (logModeCorrection (x 1) - logModeCorrection t)
    ((∑ l ∈ bulkFrequencies p, logModeCorrection (x l)) / 2)
  rw [abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at htri
  have hlip := logModeCorrection_lipschitz (hx 1) (show t ∈ Set.Icc 0 (1 / 4) from
    ⟨sq_nonneg _, ha⟩)
  change _ ≤ |x 1 - t| + _
  linarith

end

end NemethSeberryShu
end

-- ===== from lean/Conjectures/NemethSeberryShuAsymptoticReduction.lean =====
section
/-! The two separately stated inputs to the permanent counting argument. -/

open Filter Finset
open scoped Topology

namespace NemethSeberryShu

private noncomputable def samplingError (p : ℕ) : ℝ :=
  12 * (Real.sqrt ((p : ℝ) * Real.log p) / p)

private theorem samplingError_tendsto : Tendsto samplingError atTop (𝓝 0) := by
  have hlog : Tendsto (fun p : ℝ => Real.log p / p) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
  have h := ((Real.continuous_sqrt.tendsto 0).comp
    (hlog.comp (tendsto_natCast_atTop_atTop : Tendsto (Nat.cast : ℕ → ℝ) _ _))).const_mul 12
  rw [Real.sqrt_zero, mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with p hp
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hl : 0 ≤ Real.log p := Real.log_nonneg hp'
  dsimp [Function.comp_def, samplingError]
  rw [Real.sqrt_div hl, Real.sqrt_mul (by positivity : 0 ≤ (p : ℝ))]
  have hroot : Real.sqrt (p : ℝ) ≠ 0 := (Real.sqrt_pos.2 (by linarith)).ne'
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  field_simp
  rw [Real.sq_sqrt (by positivity : 0 ≤ (p : ℝ))]

private theorem sample_centered_fourier (q : Nat.Primes) (hq : 2 < q.val)
    (k : ℕ) (hkq : k ≤ q.val) (hd : 1 / 3 ≤ (k : ℝ) / q.val) {a : ℝ}
    (ha : ∀ i : ZMod q.val, inclusionProbability ((k : ℝ) / q.val) a i ∈ Set.Icc 0 1) :
    ∃ S : Finset (ZMod q.val), S.card = k ∧
      ‖centeredFourier S 1 - ((a / ((k : ℝ) / q.val) : ℝ) : ℂ)‖ ≤
        samplingError q.val ∧
      ∀ l ∈ bulkFrequencies q.val, ‖centeredFourier S l‖ ≤ samplingError q.val := by
  let p := q.val
  have : Fact p.Prime := ⟨q.property⟩
  obtain ⟨S, hS, he⟩ := exact_row_fourier_sampling_of_admissible k hkq ha
  have hp : 0 < (p : ℝ) := by exact_mod_cast q.property.pos
  have hk : 0 < (k : ℝ) := by
    have hh := (le_div_iff₀ hp).1 hd
    linarith
  have hpk : (p : ℝ) ≤ 3 * (k : ℝ) := by
    have hh := (le_div_iff₀ hp).1 hd
    linarith
  have hn1 : (-1 : ZMod p) ≠ 1 := by
    have : Fact (2 < p) := ⟨by omega⟩
    exact ZMod.neg_one_ne_one
  have h1 : (1 : ZMod p) ≠ 0 := by
    have : Fact (1 < p) := ⟨by omega⟩
    exact one_ne_zero
  have hpC : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have hkC : (k : ℂ) ≠ 0 := by exact_mod_cast hk.ne'
  have he' (l : ZMod p) :
      ‖(k : ℂ)⁻¹ * (supportFourier S l -
        inclusionFourier ((k : ℝ) / p) a l)‖ ≤ samplingError p := by
    rw [norm_mul, norm_inv, Complex.norm_natCast, ← div_eq_inv_mul]
    have hroot := Real.sqrt_nonneg ((p : ℝ) * Real.log p)
    have hle : 4 * Real.sqrt ((p : ℝ) * Real.log p) / (k : ℝ) ≤ samplingError p := by
      unfold samplingError
      rw [← mul_div_assoc]
      apply (div_le_div_iff₀ hk hp).2
      nlinarith [mul_nonneg hroot (sub_nonneg.mpr hpk)]
    exact (div_le_div_of_nonneg_right (he l) hk.le).trans hle
  refine ⟨S, hS, ?_, ?_⟩
  · have hpeak : inclusionFourier ((k : ℝ) / p) a (1 : ZMod p) = (a : ℂ) * (p : ℂ) := by
      unfold inclusionFourier
      rw [inclusionProbability_fourier]
      have hsum : (1 : ZMod p) + 1 ≠ 0 := fun h =>
        hn1 (eq_neg_of_add_eq_zero_left h).symm
      simp [h1, hsum]
    have he₁ := he' 1
    rw [hpeak, mul_sub] at he₁
    have hscale : (k : ℂ)⁻¹ * ((a : ℂ) * (p : ℂ)) =
        ((a / ((k : ℝ) / p) : ℝ) : ℂ) := by
      push_cast
      field_simp
    simpa only [centeredFourier, if_neg h1, hS, hscale] using he₁
  · intro l hl
    by_cases hz : l = 0
    · simp [centeredFourier, hz]
      unfold samplingError
      positivity
    have hne : l ≠ -1 ∧ l ≠ 1 := by
      simpa [bulkFrequencies] using hl
    have hadd : l + 1 ≠ 0 := fun h => hne.1 (eq_neg_of_add_eq_zero_left h)
    have hsub : l - 1 ≠ 0 := sub_ne_zero.mpr hne.2
    have hbulk : inclusionFourier ((k : ℝ) / p) a l = 0 := by
      unfold inclusionFourier
      rw [inclusionProbability_fourier]
      simp [hz, hadd, hsub]
    simpa only [hbulk, sub_zero, centeredFourier, if_neg hz, hS] using he' l

private theorem two_peaks_distinct (q : Nat.Primes) (hq : 2 < q.val) :
    (1 : ZMod q.val) ≠ -1 := by
  intro h
  have : Fact (2 < q.val) := ⟨hq⟩
  exact ZMod.neg_one_ne_one h.symm

/-- The Fourier construction and determinant analysis supply the full uniform
logarithmic profile for the determinant itself. -/
theorem uniform_logDeterminant_profile_of_admissible :
    ∀ η > (0 : ℝ), ∃ N : ℕ, ∀ q : Nat.Primes, N ≤ q.val →
      ∀ (k : ℕ), k ≤ q.val → 1 / 3 ≤ (k : ℝ) / q.val →
      ∀ (a : ℝ), a / ((k : ℝ) / q.val) ∈ Set.Icc 0 (1 / 4) →
        (∀ i : ZMod q.val, inclusionProbability ((k : ℝ) / q.val) a i ∈ Set.Icc 0 1) →
        ∃ S : Finset (ZMod q.val), S.card = k ∧
          (∀ l, ‖centeredFourier S l‖ ≤ 1 / 2) ∧
          |logDeterminantCorrection S - permanentLogProfile ((k : ℝ) / q.val) a| ≤ η := by
  intro η hη
  have hε : 0 < min (1 / 4 : ℝ) (η / 2) := lt_min (by norm_num) (by linarith)
  have hev := samplingError_tendsto.eventually (eventually_lt_nhds hε)
  obtain ⟨N, hN⟩ := eventually_atTop.mp hev
  refine ⟨max N 3, fun q hq k hk hρ a ht hprob => ?_⟩
  have hq3 : 2 < q.val := (le_max_right N 3).trans hq
  have he : samplingError q.val < min (1 / 4 : ℝ) (η / 2) := hN _ ((le_max_left N 3).trans hq)
  have he4 := (lt_min_iff.mp he).1
  have heη := (lt_min_iff.mp he).2
  have he0 : 0 ≤ samplingError q.val := by unfold samplingError; positivity
  obtain ⟨S, hS, hex, hbulk⟩ := sample_centered_fourier q hq3 k hk hρ hprob
  have hρ0 : 0 < (k : ℝ) / q.val := by linarith
  let t := a / ((k : ℝ) / q.val)
  have ht0 : 0 ≤ t := ht.1
  have ht4 : t ≤ 1 / 4 := ht.2
  have hnorm : ‖(t : ℂ)‖ = t := by simp [abs_of_nonneg ht0]
  have hex' : |‖centeredFourier S 1‖ - t| ≤ samplingError q.val := by
    simpa only [hnorm] using (abs_norm_sub_norm_le (centeredFourier S 1) (t : ℂ)).trans hex
  have hpeak : ‖centeredFourier S 1‖ ≤ 1 / 2 := by
    linarith [(abs_le.mp hex').2]
  have hspectral (l : ZMod q.val) : ‖centeredFourier S l‖ ≤ 1 / 2 := by
    by_cases h1 : l = 1
    · simpa [h1] using hpeak
    by_cases hn : l = -1
    · simpa [hn, centeredFourier_neg] using hpeak
    exact (hbulk l (by simp [bulkFrequencies, hn, h1])).trans (by linarith)
  have hne : S.Nonempty := by
    apply Finset.card_pos.mp
    rw [hS]
    by_contra! h
    have hz : k = 0 := by omega
    simp [hz] at hρ0
  have hsum := centeredFourier_parseval hne
  rw [hS] at hsum
  have hsum' : ∑ l : ZMod q.val, ‖centeredFourier S l‖ ^ 2 ≤ 2 := by
    rw [hsum, ← inv_div]
    have h := (inv_le_comm₀ hρ0 (by norm_num : (0 : ℝ) < 3)).2
      (by norm_num; exact hρ)
    linarith
  have hB : (∑ l ∈ bulkFrequencies q.val, ‖centeredFourier S l‖ ^ 4) ≤
      2 * samplingError q.val ^ 2 := by
    calc
      _ ≤ ∑ l ∈ bulkFrequencies q.val,
          samplingError q.val ^ 2 * ‖centeredFourier S l‖ ^ 2 := by
        apply sum_le_sum
        intro l hl
        rw [show (4 : ℕ) = 2 + 2 by decide, pow_add]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hbulk l hl) 2)
          (sq_nonneg _)
      _ ≤ ∑ l : ZMod q.val, samplingError q.val ^ 2 * ‖centeredFourier S l‖ ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => by positivity)
      _ ≤ _ := by rw [← mul_sum, mul_comm 2]; gcongr
  have ht2 : t ^ 2 ≤ 1 / 4 := by nlinarith
  have hpeakerr : |‖centeredFourier S 1‖ ^ 2 - t ^ 2| ≤ samplingError q.val := by
    rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) ht0)]
    rw [mul_comm]
    exact (mul_le_mul hex' (show ‖centeredFourier S 1‖ + t ≤ 1 by linarith)
      (add_nonneg (norm_nonneg _) ht0) he0).trans_eq (mul_one _)
  have hprofile := logDeterminantCorrection_profile hne (two_peaks_distinct q hq3)
    (by simpa only [hS] using ht2) hspectral
  rw [hS] at hprofile
  refine ⟨S, hS, hspectral, hprofile.trans ?_⟩
  change |‖centeredFourier S 1‖ ^ 2 - t ^ 2| + _ ≤ _
  nlinarith [mul_nonneg he0 (show 0 ≤ 1 / 2 - samplingError q.val by linarith)]

/-- The uniform determinant profile for all row sums and amplitudes of the original proof. -/
theorem uniform_logDeterminant_profile :
    ∀ η > (0 : ℝ), ∃ N : ℕ, ∀ q : Nat.Primes, N ≤ q.val →
      ∀ k : denseRowSums q.val, ∀ a ∈ Set.Icc (1 / 24 : ℝ) (1 / 12),
        ∃ S : Finset (ZMod q.val), S.card = k.val ∧
          (∀ l, ‖centeredFourier S l‖ ≤ 1 / 2) ∧
          |logDeterminantCorrection S -
            permanentLogProfile ((k.val : ℝ) / q.val) a| ≤ η := by
  intro η hη
  obtain ⟨N, hN⟩ := uniform_logDeterminant_profile_of_admissible η hη
  refine ⟨N, fun q hq k a ha => ?_⟩
  have hρ := density_mem_denseRowInterval q.property.pos k.property
  have hρ0 : 0 < (k.val : ℝ) / q.val := by linarith [hρ.1]
  have ht : a / ((k.val : ℝ) / q.val) ∈ Set.Icc 0 (1 / 4) :=
    ⟨div_nonneg (by linarith [ha.1]) hρ0.le,
      (div_le_iff₀ hρ0).2 (by linarith [ha.2, hρ.1])⟩
  refine hN q hq k.val (denseRowSums_lt q.property.two_le k.property).le hρ.1 a ht
    (fun i => ?_)
  have hb := inclusionProbability_bounds hρ.1 hρ.2 ha.1 ha.2 i
  exact ⟨(by norm_num : (0 : ℝ) ≤ 1 / 6).trans hb.1, hb.2.trans (by norm_num)⟩

/-- The uniform McCullagh–Divoux–Wang input restricted to the Fourier-diagonalized
dense binary circulants. It is stated as a proposition to be proved. -/
def UniformLogPermanentDeterminant : Prop :=
  ∀ η > (0 : ℝ), ∃ N : ℕ, ∀ q : Nat.Primes, N ≤ q.val →
    ∀ (k : denseRowSums q.val) (S : Finset (ZMod q.val)), S.card = k.val →
      (∀ l, ‖centeredFourier S l‖ ≤ 1 / 2) →
      |normalizedLogPermanent k.val S - logDeterminantCorrection S| ≤ η

theorem uniformLogProfile_of_permanentDeterminant (h : UniformLogPermanentDeterminant) :
    UniformLogProfileApproximation := by
  intro η hη
  obtain ⟨N₁, h₁⟩ := uniform_logDeterminant_profile (η / 2) (by positivity)
  obtain ⟨N₂, h₂⟩ := h (η / 2) (by positivity)
  refine ⟨max N₁ N₂, fun q hq k a ha => ?_⟩
  obtain ⟨S, hc, hs, he⟩ := h₁ q ((le_max_left ..).trans hq) k a ha
  have hd := h₂ q ((le_max_right ..).trans hq) k S hc hs
  exact ⟨S, hc, (abs_sub_le _ (logDeterminantCorrection S) _).trans (by linarith)⟩

theorem eventually_superlinear_of_permanentDeterminant (h : UniformLogPermanentDeterminant) :
    ∀ B : ℕ, ∃ N : ℕ, ∀ q : Nat.Primes, N ≤ q.val →
      B * q.val < primePermanentCount q :=
  eventually_superlinear_of_dense_families
    (dense_families_of_uniform_log_profile (uniformLogProfile_of_permanentDeterminant h))

/-- The precise original disproof follows from the single analytic input. -/
theorem no_eventual_linear_bound_of_permanentDeterminant (h : UniformLogPermanentDeterminant) :
    ¬ ∃ B N : ℕ, ∀ q : Nat.Primes, N ≤ q.val → primePermanentCount q ≤ B * q.val :=
  no_eventual_linear_bound_of_uniform_log_profile (uniformLogProfile_of_permanentDeterminant h)

/-- The quantitative Fourier construction required by the written refinement. -/
def QuantitativeFourierProfiles : Prop :=
  ∃ C > (0 : ℝ), ∃ N : ℕ, ∀ q : Nat.Primes, N ≤ q.val →
    ∀ k : denseRowSums q.val, ∀ a ∈ Set.Icc (1 / 24 : ℝ) (1 / 12),
      ∃ S : Finset (ZMod q.val), S.card = k.val ∧
        (∀ l, ‖centeredFourier S l‖ ≤ 1 / 2) ∧
        |‖centeredFourier S 1‖ ^ 2 - (a / ((k.val : ℝ) / q.val)) ^ 2| +
          (∑ l ∈ bulkFrequencies q.val, ‖centeredFourier S l‖ ^ 4) ≤ C / q.val

/-- The rate of the uniform permanent approximation used in the refinement. -/
def QuantitativeLogPermanentDeterminant : Prop :=
  ∃ C > (0 : ℝ), ∃ N : ℕ, ∀ q : Nat.Primes, N ≤ q.val →
    ∀ (k : denseRowSums q.val) (S : Finset (ZMod q.val)), S.card = k.val →
      (∀ l, ‖centeredFourier S l‖ ≤ 1 / 2) →
      |normalizedLogPermanent k.val S - logDeterminantCorrection S| ≤ C / q.val

theorem quantitativeLogProfile_of_fourier_and_permanentDeterminant
    (hF : QuantitativeFourierProfiles) (hP : QuantitativeLogPermanentDeterminant) :
    QuantitativeLogProfileApproximation := by
  obtain ⟨C, hC, N, hN⟩ := hF
  obtain ⟨D, hD, M, hM⟩ := hP
  refine ⟨C + D, add_pos hC hD, max (max N M) 3, fun q hq k a ha => ?_⟩
  have hq3 : 2 < q.val := (le_max_right (max N M) 3).trans hq
  have hqNM : max N M ≤ q.val := (le_max_left (max N M) 3).trans hq
  obtain ⟨S, hc, hs, he⟩ := hN q ((le_max_left N M).trans hqNM) k a ha
  have hp := hM q ((le_max_right N M).trans hqNM) k S hc hs
  have hρ := density_mem_denseRowInterval q.property.pos k.property
  have hρ0 : 0 < (k.val : ℝ) / q.val := lt_of_lt_of_le (by norm_num) hρ.1
  have hne : S.Nonempty := by
    apply Finset.card_pos.mp
    rw [hc]
    by_contra! h
    have hz : k.val = 0 := by omega
    simp [hz] at hρ0
  have ht0 : 0 ≤ a / ((k.val : ℝ) / q.val) := div_nonneg (by linarith [ha.1]) hρ0.le
  have ht4 : a / ((k.val : ℝ) / q.val) ≤ 1 / 4 :=
    (div_le_iff₀ hρ0).2 (by linarith [ha.2, hρ.1])
  have ht : (a / ((k.val : ℝ) / q.val)) ^ 2 ≤ 1 / 4 := by nlinarith
  have hd := logDeterminantCorrection_profile hne (two_peaks_distinct q hq3)
    (by simpa only [hc] using ht) hs
  rw [hc] at hd
  refine ⟨S, hc, (abs_sub_le _ (logDeterminantCorrection S) _).trans ?_⟩
  rw [add_div]
  linarith [hd.trans he]

/-- The quadratic bound follows from the quantitative Fourier construction and
the rate of the permanent approximation. -/
theorem quadratic_lower_bound_of_fourier_and_permanentDeterminant
    (hF : QuantitativeFourierProfiles) (hP : QuantitativeLogPermanentDeterminant) :
    ∃ c > (0 : ℝ), ∃ N : ℕ, ∀ q : Nat.Primes, N ≤ q.val →
      c * (q.val : ℝ) ^ 2 ≤ (primePermanentCount q : ℝ) :=
  quadratic_lower_bound_of_quantitative_log_profile
    (quantitativeLogProfile_of_fourier_and_permanentDeterminant hF hP)

end NemethSeberryShu
end

-- ===== from lean/Conjectures/NemethSeberryShuSwapLipschitz.lean =====
section
/-! The exact logarithmic Gram determinant changes by order `1 / p` under one
support exchange in the dense, uniformly bounded Fourier regime. -/

open Finset

namespace NemethSeberryShu

noncomputable section

theorem logModeCorrection_lipschitz_weighted {x y : ℝ}
    (hx : x ∈ Set.Icc 0 (1 / 4)) (hy : y ∈ Set.Icc 0 (1 / 4)) :
    |logModeCorrection x - logModeCorrection y| ≤ 2 * max x y * |x - y| := by
  have ordered {u v : ℝ} (hu : u ∈ Set.Icc 0 (1 / 4))
      (hv : v ∈ Set.Icc 0 (1 / 4)) (huv : u ≤ v) :
      0 ≤ logModeCorrection v - logModeCorrection u ∧
        logModeCorrection v - logModeCorrection u ≤ 2 * v * (v - u) := by
    have hu' : 0 < 1 - u := by linarith [hu.2]
    have hv' : 0 < 1 - v := by linarith [hv.2]
    have h₁ := Real.log_le_sub_one_of_pos (div_pos hv' hu')
    have h₂ := Real.log_le_sub_one_of_pos (div_pos hu' hv')
    rw [Real.log_div hv'.ne' hu'.ne'] at h₁
    rw [Real.log_div hu'.ne' hv'.ne'] at h₂
    have h₁' : (1 - v) / (1 - u) - 1 ≤ u - v := by
      rw [div_sub_one hu'.ne', div_le_iff₀ hu']
      nlinarith [mul_nonneg hu.1 (sub_nonneg.mpr huv)]
    have h₂' : (1 - u) / (1 - v) - 1 ≤ (v - u) + 2 * v * (v - u) := by
      rw [div_sub_one hv'.ne', div_le_iff₀ hv']
      have hprod := mul_nonneg (mul_nonneg hv.1 (sub_nonneg.mpr huv))
        (show 0 ≤ 1 - 2 * v by linarith [hv.2])
      nlinarith only [hprod]
    unfold logModeCorrection
    exact ⟨by linarith, by linarith⟩
  rcases le_total x y with h | h
  · obtain ⟨hpos, hle⟩ := ordered hx hy h
    simpa only [abs_sub_comm (logModeCorrection x), abs_sub_comm x,
      abs_of_nonneg hpos, abs_of_nonneg (sub_nonneg.mpr h), max_eq_right h] using hle
  · obtain ⟨hpos, hle⟩ := ordered hy hx h
    simpa only [abs_of_nonneg hpos, abs_of_nonneg (sub_nonneg.mpr h), max_eq_left h] using hle

variable {p : ℕ} [NeZero p]

/-- Subtracting the quadratic term leaves exactly the sum of the scalar corrections. -/
theorem logDeterminantCorrection_eq_sum_mode {S : Finset (ZMod p)}
    (hS : S.Nonempty) (hgap : ∀ l, ‖centeredFourier S l‖ ≤ 1 / 2) :
    logDeterminantCorrection S =
      ((p : ℝ) / S.card - 1 + ∑ l : ZMod p,
        logModeCorrection (‖centeredFourier S l‖ ^ 2)) / 2 := by
  have hpos (l : ZMod p) : 0 < 1 - ‖centeredFourier S l‖ ^ 2 := by
    nlinarith [norm_nonneg (centeredFourier S l), hgap l]
  unfold logDeterminantCorrection
  rw [centeredCirculant_det S hS, Real.log_prod (fun l _ => (hpos l).ne'),
    ← centeredFourier_parseval hS]
  simp only [logModeCorrection, sum_sub_distrib, sum_neg_distrib]
  ring

/-- On a fixed-cardinality slice, Parseval cancels the quadratic contribution
to the difference. The remaining dependence on the perturbation is weighted by
the squared moduli. -/
theorem logDeterminantCorrection_lipschitz_fourier {S T : Finset (ZMod p)}
    (hS : S.Nonempty) (hT : T.Nonempty) (hcard : S.card = T.card)
    (hSgap : ∀ l, ‖centeredFourier S l‖ ≤ 1 / 2)
    (hTgap : ∀ l, ‖centeredFourier T l‖ ≤ 1 / 2) {δ : ℝ} (hδ : 0 ≤ δ)
    (hclose : ∀ l, ‖centeredFourier S l - centeredFourier T l‖ ≤ δ) :
    |logDeterminantCorrection S - logDeterminantCorrection T| ≤
      2 * δ * ((p : ℝ) / S.card - 1) := by
  let x (l : ZMod p) := ‖centeredFourier S l‖ ^ 2
  let y (l : ZMod p) := ‖centeredFourier T l‖ ^ 2
  have hx (l : ZMod p) : x l ∈ Set.Icc 0 (1 / 4) := by
    refine ⟨sq_nonneg _, ?_⟩
    dsimp [x]
    nlinarith [norm_nonneg (centeredFourier S l), hSgap l]
  have hy (l : ZMod p) : y l ∈ Set.Icc 0 (1 / 4) := by
    refine ⟨sq_nonneg _, ?_⟩
    dsimp [y]
    nlinarith [norm_nonneg (centeredFourier T l), hTgap l]
  have hpoint (l : ZMod p) : |logModeCorrection (x l) - logModeCorrection (y l)| ≤
      2 * δ * (x l + y l) := by
    have hxy : |x l - y l| ≤ δ := by
      have hnonneg : 0 ≤ ‖centeredFourier S l‖ + ‖centeredFourier T l‖ := by positivity
      dsimp [x, y]
      rw [sq_sub_sq, abs_mul, abs_of_nonneg hnonneg]
      calc
        _ ≤ (‖centeredFourier S l‖ + ‖centeredFourier T l‖) * δ :=
          mul_le_mul_of_nonneg_left
            ((abs_norm_sub_norm_le _ _).trans (hclose l)) hnonneg
        _ ≤ δ := by
          simpa only [one_mul] using mul_le_mul_of_nonneg_right
            (show ‖centeredFourier S l‖ + ‖centeredFourier T l‖ ≤ 1 by
              linarith [hSgap l, hTgap l]) hδ
    have hmax : max (x l) (y l) ≤ x l + y l :=
      max_le (le_add_of_nonneg_right (hy l).1) (le_add_of_nonneg_left (hx l).1)
    calc
      _ ≤ 2 * max (x l) (y l) * |x l - y l| :=
        logModeCorrection_lipschitz_weighted (hx l) (hy l)
      _ ≤ 2 * max (x l) (y l) * δ :=
        mul_le_mul_of_nonneg_left hxy (by positivity)
      _ = (2 * δ) * max (x l) (y l) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hmax (by positivity)
  have hsum : |∑ l, (logModeCorrection (x l) - logModeCorrection (y l))| ≤
      2 * δ * (∑ l, (x l + y l)) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    exact sum_le_sum (fun l _ => hpoint l)
  rw [sum_add_distrib, show (∑ l, x l) = _ from centeredFourier_parseval hS,
    show (∑ l, y l) = _ from centeredFourier_parseval hT, ← hcard] at hsum
  rw [logDeterminantCorrection_eq_sum_mode hS hSgap,
    logDeterminantCorrection_eq_sum_mode hT hTgap, ← hcard]
  change |((p : ℝ) / S.card - 1 + ∑ l, logModeCorrection (x l)) / 2 -
    ((p : ℝ) / S.card - 1 + ∑ l, logModeCorrection (y l)) / 2| ≤ _
  rw [← sub_div, add_sub_add_left_eq_sub, ← sum_sub_distrib, abs_div,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith

omit [NeZero p] in
private theorem card_eq_of_exchange {S T : Finset (ZMod p)} {a b : ZMod p}
    (ha : a ∈ S) (hb : b ∈ T) (hexchange : S.erase a = T.erase b) : S.card = T.card := by
  have h := congrArg Finset.card hexchange
  rw [card_erase_of_mem ha, card_erase_of_mem hb] at h
  have hS := card_pos.mpr (⟨a, ha⟩ : S.Nonempty)
  have hT := card_pos.mpr (⟨b, hb⟩ : T.Nonempty)
  omega

/-- A single exchange changes each normalized centered Fourier coefficient by at most `2 / k`. -/
theorem centeredFourier_exchange_bound {S T : Finset (ZMod p)} {a b : ZMod p}
    (ha : a ∈ S) (hb : b ∈ T) (hexchange : S.erase a = T.erase b)
    (l : ZMod p) : ‖centeredFourier S l - centeredFourier T l‖ ≤ 2 / S.card := by
  have hcard := card_eq_of_exchange ha hb hexchange
  by_cases hl : l = 0
  · simp [centeredFourier, hl]; positivity
  rw [centeredFourier, centeredFourier, if_neg hl, if_neg hl, ← hcard, ← mul_sub]
  have hdiff : supportFourier S l - supportFourier T l =
      ZMod.stdAddChar (l * a) - ZMod.stdAddChar (l * b) := by
    unfold supportFourier
    rw [← sum_erase_add S _ ha, ← sum_erase_add T _ hb, hexchange]
    abel
  rw [hdiff, norm_mul, norm_inv, Complex.norm_natCast, div_eq_mul_inv, mul_comm 2]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  calc
    _ ≤ ‖ZMod.stdAddChar (l * a)‖ + ‖ZMod.stdAddChar (l * b)‖ := norm_sub_le _ _
    _ = 2 := by simp [ZMod.stdAddChar_apply, Circle.norm_coe, one_add_one_eq_two]

/-- Adjacent equal-size supports with uniformly small Fourier modes have nearby
exact logarithmic Gram determinants. -/
theorem logDeterminantCorrection_exchange_bound {S T : Finset (ZMod p)} {a b : ZMod p}
    (ha : a ∈ S) (hb : b ∈ T) (hexchange : S.erase a = T.erase b)
    (hSgap : ∀ l, ‖centeredFourier S l‖ ≤ 1 / 2)
    (hTgap : ∀ l, ‖centeredFourier T l‖ ≤ 1 / 2) :
    |logDeterminantCorrection S - logDeterminantCorrection T| ≤
      (4 / S.card) * ((p : ℝ) / S.card - 1) := by
  have hS : S.Nonempty := ⟨a, ha⟩
  have hT : T.Nonempty := ⟨b, hb⟩
  have hcard := card_eq_of_exchange ha hb hexchange
  convert logDeterminantCorrection_lipschitz_fourier hS hT hcard hSgap hTgap
    (show (0 : ℝ) ≤ 2 / S.card by positivity)
    (centeredFourier_exchange_bound ha hb hexchange) using 1
  ring

/-- The dense-slice bound for one step of a support exchange path. -/
theorem logDeterminantCorrection_dense_exchange_bound {S T : Finset (ZMod p)} {a b : ZMod p}
    (ha : a ∈ S) (hb : b ∈ T) (hexchange : S.erase a = T.erase b)
    (hdense : (p : ℝ) ≤ 3 * S.card)
    (hSgap : ∀ l, ‖centeredFourier S l‖ ≤ 1 / 2)
    (hTgap : ∀ l, ‖centeredFourier T l‖ ≤ 1 / 2) :
    |logDeterminantCorrection S - logDeterminantCorrection T| ≤ 24 / (p : ℝ) := by
  have hScard : 0 < S.card := card_pos.mpr ⟨a, ha⟩
  have hk : (0 : ℝ) < S.card := by exact_mod_cast hScard
  have hp : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hratio : (p : ℝ) / S.card - 1 ≤ 2 := by
    have hdiv := (div_le_iff₀ hk).2 hdense
    linarith
  calc
    _ ≤ (4 / S.card) * ((p : ℝ) / S.card - 1) :=
      logDeterminantCorrection_exchange_bound ha hb hexchange hSgap hTgap
    _ ≤ (4 / S.card) * 2 := mul_le_mul_of_nonneg_left hratio (by positivity)
    _ ≤ _ := by
      rw [div_mul_eq_mul_div, show (4 : ℝ) * 2 = 8 by norm_num, div_le_div_iff₀ hk hp]
      linarith

end

end NemethSeberryShu
end

-- ===== from lean/Conjectures/NemethSeberryShuNearFull.lean =====
section
/-! A fixed interval of near-full row sums suitable for the finite rook bounds. -/

open Finset
open scoped Matrix

namespace NemethSeberryShu

/-- Integer row sums with density between `1-1/8192` and `1-1/16384`. -/
def nearFullRowSums (p : ℕ) : Finset ℕ :=
  Icc ((16382 * p + 16383) / 16384) (16383 * p / 16384)

theorem nearFullRowSums_lt {p k : ℕ} (hp : 0 < p) (hk : k ∈ nearFullRowSums p) :
    k < p := by
  simp only [nearFullRowSums, mem_Icc] at hk
  omega

theorem nearFullRowSums_card_lower {p : ℕ} (hp : 65536 ≤ p) :
    p ≤ 32768 * (nearFullRowSums p).card := by
  simp only [nearFullRowSums, Nat.card_Icc]
  omega

theorem nearFullRowDensity {p k : ℕ} (hp : 0 < p) (hk : k ∈ nearFullRowSums p) :
    (k : ℝ) / p ∈ Set.Icc (1 - 1 / 8192 : ℝ) (1 - 1 / 16384) := by
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  simp only [nearFullRowSums, mem_Icc] at hk
  have h₁ : 16382 * p ≤ 16384 * k := by omega
  have h₂ : 16384 * k ≤ 16383 * p := by omega
  have h₁' : 16382 * (p : ℝ) ≤ 16384 * (k : ℝ) := by exact_mod_cast h₁
  have h₂' : 16384 * (k : ℝ) ≤ 16383 * (p : ℝ) := by exact_mod_cast h₂
  exact ⟨(le_div_iff₀ hp').2 (by linarith), (div_le_iff₀ hp').2 (by linarith)⟩

noncomputable section

variable {p : ℕ} [NeZero p]

private theorem nearFull_circulant_entry (S : Finset (ZMod p))
    (hS : S.card ∈ nearFullRowSums p) (i j : ZMod p) :
    |centeredCirculant S i j| =
      if j - i ∈ S then (S.card : ℝ)⁻¹ - (p : ℝ)⁻¹ else (p : ℝ)⁻¹ := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hr := nearFullRowDensity hp hS
  have hk : 0 < (S.card : ℝ) := by
    have h := (le_div_iff₀ hp').1 hr.1
    linarith
  have hkq : (S.card : ℝ) ≤ p := by exact_mod_cast (nearFullRowSums_lt hp hS).le
  simp only [centeredCirculant, normalizedCirculant, Matrix.sub_apply, Matrix.of_apply,
    binaryCirculant, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Nat.cast_ite,
    Nat.cast_one, Nat.cast_zero]
  split_ifs
  · rw [mul_one, abs_of_nonneg]
    exact sub_nonneg.mpr ((inv_le_inv₀ hp' hk).2 hkq)
  · rw [mul_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)]

theorem nearFull_circulant_entry_bound (S : Finset (ZMod p))
    (hS : S.card ∈ nearFullRowSums p) (i j : ZMod p) :
    |centeredCirculant S i j| ≤ (p : ℝ)⁻¹ := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have h := (le_div_iff₀ hp').1 (nearFullRowDensity hp hS).1
  have hk : 0 < (S.card : ℝ) := by linarith
  rw [nearFull_circulant_entry S hS]
  split_ifs
  · have he : (S.card : ℝ)⁻¹ ≤ 2 * (p : ℝ)⁻¹ := by
      rw [← one_div, ← div_eq_mul_inv]
      exact (div_le_div_iff₀ hk hp').2 (by linarith)
    linarith
  · exact le_rfl

theorem nearFull_circulant_absolute_sums (S : Finset (ZMod p))
    (hS : S.card ∈ nearFullRowSums p) :
    (∀ i, (∑ j, |centeredCirculant S i j|) ≤ 1 / 4096) ∧
      (∀ j, (∑ i, |centeredCirculant S i j|) ≤ 1 / 4096) := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have h := (nearFullRowDensity hp hS).1
  have hk : 0 < (S.card : ℝ) := by linarith [(le_div_iff₀ hp').1 h]
  let f (i : ZMod p) := if i ∈ S then (S.card : ℝ)⁻¹ - (p : ℝ)⁻¹ else (p : ℝ)⁻¹
  have hsum : (∑ i, f i) ≤ 1 / 4096 := by
    have hf (i : ZMod p) : f i = (if i ∈ S then (S.card : ℝ)⁻¹ - 2 * (p : ℝ)⁻¹ else 0) +
        (p : ℝ)⁻¹ := by
      by_cases hi : i ∈ S
      · simp [f, hi]
        ring
      · simp [f, hi]
    rw [sum_congr rfl fun i _ => hf i, sum_add_distrib, sum_ite_mem]
    simp only [univ_inter, sum_const, card_univ, ZMod.card, nsmul_eq_mul]
    have hk' : (S.card : ℝ) * ((S.card : ℝ)⁻¹ - 2 * (p : ℝ)⁻¹) +
        (p : ℝ) * (p : ℝ)⁻¹ = 2 * (1 - (S.card : ℝ) / p) := by
      field_simp
      ring
    rw [hk']
    linarith
  constructor
  · intro i
    simp_rw [nearFull_circulant_entry S hS]
    exact ((Equiv.sum_comp (Equiv.subRight i) f).trans_le hsum)
  · intro j
    simp_rw [nearFull_circulant_entry S hS]
    exact ((Equiv.sum_comp (Equiv.subLeft j) f).trans_le hsum)

/-- Centering a nonempty normalized circulant makes both sets of sums zero. -/
theorem centeredCirculant_sum_eq_zero (S : Finset (ZMod p)) (hS : S.Nonempty) :
    (∀ i, (∑ j, centeredCirculant S i j) = 0) ∧
      (∀ j, (∑ i, centeredCirculant S i j) = 0) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  obtain ⟨_, hrow, hcol⟩ := mem_doublyStochastic_iff_sum.mp
    (normalizedCirculant_doublyStochastic S hS)
  constructor
  · intro i
    simp only [centeredCirculant, Matrix.sub_apply, Matrix.of_apply, sum_sub_distrib,
      hrow, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_inv_cancel₀ hp, sub_self]
  · intro j
    simp only [centeredCirculant, Matrix.sub_apply, Matrix.of_apply, sum_sub_distrib,
      hcol, sum_const, card_univ, ZMod.card, nsmul_eq_mul, mul_inv_cancel₀ hp, sub_self]

/-- Every support of a near-full row sum has the same useful spectral bound. -/
theorem nearFull_centeredFourier_bound (S : Finset (ZMod p))
    (hS : S.card ∈ nearFullRowSums p) (l : ZMod p) :
    ‖centeredFourier S l‖ ≤ 1 / 2 := by
  by_cases hl : l = 0
  · simp [centeredFourier, hl]
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hp' : 0 < (p : ℝ) := by exact_mod_cast hp
  have hcard : S.card ≤ p := (nearFullRowSums_lt hp hS).le
  have h := (le_div_iff₀ hp').1 (nearFullRowDensity hp hS).1
  have hk : 0 < (S.card : ℝ) := by linarith
  have hcompl : supportFourier S l = -supportFourier Sᶜ l := by
    have hsum := sum_add_sum_compl S (fun i => (ZMod.stdAddChar (l * i) : ℂ))
    rw [standardCharacter_sum, if_neg hl] at hsum
    exact eq_neg_of_add_eq_zero_left hsum
  have hnorm : ‖supportFourier Sᶜ l‖ ≤ (p : ℝ) - S.card := by
    unfold supportFourier
    apply (norm_sum_le _ _).trans
    simp [ZMod.stdAddChar_apply, Circle.norm_coe, card_compl, ZMod.card, Nat.cast_sub hcard]
  rw [centeredFourier, if_neg hl, hcompl, norm_mul, norm_inv, Complex.norm_natCast, norm_neg]
  rw [← div_eq_inv_mul]
  exact (div_le_iff₀ hk).2 (hnorm.trans (by linarith))

private theorem nearFull_bias_admissible {ρ a : ℝ}
    (hρ : ρ ∈ Set.Icc (1 - 1 / 8192 : ℝ) (1 - 1 / 16384))
    (ha : a ∈ Set.Icc (1 / 262144 : ℝ) (1 / 131072))
    (i : ZMod p) : inclusionProbability ρ a i ∈ Set.Icc (0 : ℝ) 1 := by
  have hn : ‖ZMod.stdAddChar i‖ = 1 := by simp [ZMod.stdAddChar_apply, Circle.norm_coe]
  have h := abs_le.mp ((Complex.abs_re_le_norm _).trans_eq hn)
  have ha0 : 0 ≤ 2 * a := by linarith [ha.1]
  have hL := mul_le_mul_of_nonneg_left h.1 ha0
  have hU := mul_le_mul_of_nonneg_left h.2 ha0
  unfold inclusionProbability
  exact ⟨by linarith [hρ.1, ha.2], by linarith [hρ.2, ha.2]⟩

private theorem nearFull_profile_gap :
    ∃ ε > (0 : ℝ), ∀ ρ ∈ Set.Icc (1 - 1 / 8192 : ℝ) (1 - 1 / 16384),
      ε ≤ permanentLogProfile ρ (1 / 131072) - permanentLogProfile ρ (1 / 262144) := by
  let a : ℝ := 1 / 262144
  let b : ℝ := 1 / 131072
  refine ⟨a ^ 2 * (b ^ 2 - a ^ 2), by norm_num [a, b], fun ρ hρ => ?_⟩
  have hρ0 : 0 < ρ := by linarith [hρ.1]
  have hρ1 : ρ ≤ 1 := by linarith [hρ.2]
  have hρ2 : ρ ^ 2 ≤ 1 := by nlinarith
  have ha : a ≤ a / ρ := (le_div_iff₀ hρ0).2 (by
    exact (mul_le_of_le_one_right (by positivity) hρ1))
  have ha' : a ^ 2 ≤ (a / ρ) ^ 2 := pow_le_pow_left₀ (by positivity) ha 2
  have hb' : 0 < b / ρ := by positivity
  have hb : b / ρ < 1 := (div_lt_one₀ hρ0).2 (by dsimp [b]; linarith [hρ.1])
  have hb2 : (b / ρ) ^ 2 < 1 := by
    nlinarith [mul_pos (sub_pos.mpr hb) (show 0 < 1 + b / ρ by linarith)]
  have hdiff : b ^ 2 - a ^ 2 ≤ (b / ρ) ^ 2 - (a / ρ) ^ 2 := by
    rw [show (b / ρ) ^ 2 = b ^ 2 / ρ ^ 2 from div_pow _ _ _,
      show (a / ρ) ^ 2 = a ^ 2 / ρ ^ 2 from div_pow _ _ _, ← sub_div]
    apply (le_div_iff₀ (by positivity : 0 < ρ ^ 2)).2
    exact mul_le_of_le_one_right (by norm_num [a, b]) hρ2
  have hdiff' : (a / ρ) ^ 2 ≤ (b / ρ) ^ 2 := by
    have hn : 0 ≤ b ^ 2 - a ^ 2 := by norm_num [a, b]
    linarith
  have hprod := mul_le_mul ha' hdiff (by norm_num [a, b] : 0 ≤ b ^ 2 - a ^ 2) (sq_nonneg _)
  have hcor := logModeCorrection_sub_lower (sq_nonneg (a / ρ)) hdiff' hb2
  change _ ≤ permanentLogProfile ρ b - permanentLogProfile ρ a
  unfold permanentLogProfile
  linarith

/-- Two determinant values have a fixed positive log gap in every near-full row. -/
theorem nearFull_logDeterminant_endpoints :
    ∃ ε > (0 : ℝ), ∃ N : ℕ, ∀ q : Nat.Primes, N ≤ q.val →
      ∀ k ∈ nearFullRowSums q.val, ∃ S T : Finset (ZMod q.val),
        S.card = k ∧ T.card = k ∧ ε ≤ logDeterminantCorrection T - logDeterminantCorrection S := by
  obtain ⟨δ, hδ, hgap⟩ := nearFull_profile_gap
  obtain ⟨N, hN⟩ := uniform_logDeterminant_profile_of_admissible (δ / 4) (by positivity)
  refine ⟨δ / 2, by positivity, N, fun q hq k hk => ?_⟩
  have hρ := nearFullRowDensity q.property.pos hk
  have hρ0 : 0 < (k : ℝ) / q.val := by linarith [hρ.1]
  have hρ' : 1 / 3 ≤ (k : ℝ) / q.val := by linarith [hρ.1]
  have ha (a : ℝ) (ha : a ∈ Set.Icc (1 / 262144 : ℝ) (1 / 131072)) :
      a / ((k : ℝ) / q.val) ∈ Set.Icc 0 (1 / 4) := by
    exact ⟨div_nonneg (by linarith [ha.1]) hρ0.le,
      (div_le_iff₀ hρ0).2 (by linarith [hρ.1, ha.2])⟩
  have get (a : ℝ) (ham : a ∈ Set.Icc (1 / 262144 : ℝ) (1 / 131072)) :=
    hN q hq k (nearFullRowSums_lt q.property.pos hk).le hρ' a (ha a ham)
      (fun i => nearFull_bias_admissible hρ ham i)
  obtain ⟨S, hS, _, hSe⟩ := get (1 / 262144) (by constructor <;> norm_num)
  obtain ⟨T, hT, _, hTe⟩ := get (1 / 131072) (by constructor <;> norm_num)
  have hg := hgap ((k : ℝ) / q.val) hρ
  exact ⟨S, T, hS, hT, by linarith [(abs_le.mp hSe).2, (abs_le.mp hTe).1]⟩

end

end NemethSeberryShu
end

-- ===== from lean/Conjectures/NemethSeberryShuExchangeCount.lean =====
section
/-! Counting distinct values along single exchanges of equal-size supports. -/

namespace NemethSeberryShu

open Finset

variable {α : Type*} [DecidableEq α] {k : ℕ} {f : Finset α → ℝ} {L : ℝ}

/-- A function with bounded changes under exchanges reaches the interval of
width `L` above each threshold between its endpoint values. -/
theorem exchange_intermediate_value
    (hL : 0 ≤ L)
    (hstep : ∀ {S T : Finset α} {a b : α}, S.card = k → T.card = k →
      a ∈ S → b ∈ T → S.erase a = T.erase b → |f S - f T| ≤ L)
    {S T : Finset α} (hS : S.card = k) (hT : T.card = k)
    {t : ℝ} (hst : f S ≤ t) (htt : t ≤ f T) :
    ∃ U : Finset α, U.card = k ∧ t ≤ f U ∧ f U ≤ t + L := by
  have reach (n : ℕ) : ∀ (S : Finset α), S.card = k → f S ≤ t → (S \ T).card = n →
      ∃ U : Finset α, U.card = k ∧ t ≤ f U ∧ f U ≤ t + L := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hS hst hn
      by_cases hsub : S ⊆ T
      · have hST := eq_of_subset_of_card_le hsub (hT.trans hS.symm).le
        exact ⟨T, hT, htt, by linarith [hST ▸ hst]⟩
      have hleft : (S \ T).Nonempty :=
        nonempty_iff_ne_empty.mpr fun h => hsub (sdiff_eq_empty_iff_subset.mp h)
      have hright : (T \ S).Nonempty := by
        rw [← card_pos, ← card_sdiff_eq_card_sdiff_iff.mpr (hS.trans hT.symm)]
        exact card_pos.mpr hleft
      obtain ⟨a, ha⟩ := hleft
      obtain ⟨b, hb⟩ := hright
      obtain ⟨haS, haT⟩ := mem_sdiff.mp ha
      obtain ⟨hbT, hbS⟩ := mem_sdiff.mp hb
      let U := insert b (S.erase a)
      have hb' : b ∉ S.erase a := fun h => hbS (mem_of_mem_erase h)
      have hU : U.card = k := by
        rw [show U = insert b (S.erase a) from rfl, card_insert_of_notMem hb',
          card_erase_of_mem haS, hS]
        have hpos := card_pos.mpr ⟨a, haS⟩
        omega
      have hdiff : U \ T = (S \ T).erase a := by
        rw [show U = insert b (S.erase a) from rfl, insert_sdiff_of_mem _ hbT]
        ext x
        simp only [mem_sdiff, mem_erase]
        tauto
      have hdecrease : (U \ T).card < n := by
        rw [← hn, hdiff]
        exact card_erase_lt_of_mem ha
      by_cases hut : t ≤ f U
      · have hchange := hstep hS hU haS (mem_insert_self b _) (erase_insert hb').symm
        exact ⟨U, hU, hut, by linarith [(abs_le.mp hchange).1]⟩
      · exact ih _ hdecrease U hU (le_of_lt (lt_of_not_ge hut)) rfl
  exact reach _ S hS hst rfl

/-- An exchange bound and endpoint gap give one distinct value per interval
in a grid whose spacing strictly exceeds the exchange bound. -/
theorem exchange_distinct_values
    (hL : 0 ≤ L)
    (hstep : ∀ {S T : Finset α} {a b : α}, S.card = k → T.card = k →
      a ∈ S → b ∈ T → S.erase a = T.erase b → |f S - f T| ≤ L)
    {S T : Finset α} (hS : S.card = k) (hT : T.card = k)
    {m : ℕ} {d : ℝ} (hspacing : L < d) (hgap : m * d ≤ f T - f S) :
    ∃ U : Fin m → Finset α, (∀ j, (U j).card = k) ∧ Function.Injective (f ∘ U) := by
  have hd := hL.trans_lt hspacing
  let t (j : Fin m) : ℝ := f S + (j.val : ℝ) * d
  have hreach (j : Fin m) : ∃ U : Finset α,
      U.card = k ∧ t j ≤ f U ∧ f U ≤ t j + L := by
    have hj : (j.val : ℝ) ≤ m := by exact_mod_cast j.isLt.le
    apply exchange_intermediate_value hL hstep hS hT
    · change f S ≤ f S + (j.val : ℝ) * d
      linarith [mul_nonneg (Nat.cast_nonneg j.val : (0 : ℝ) ≤ j.val) hd.le]
    · have hmul := mul_le_mul_of_nonneg_right hj hd.le
      dsimp only [t]
      linarith
  choose U hU using hreach
  refine ⟨U, fun j => (hU j).1, ?_⟩
  apply StrictMono.injective
  intro i j hij
  have hij' : (i.val : ℝ) + 1 ≤ j.val := by
    exact_mod_cast (Nat.succ_le_of_lt hij : i.val + 1 ≤ j.val)
  have hmul := mul_le_mul_of_nonneg_right hij' hd.le
  have ht : t i + L < t j := by
    dsimp only [t]
    rw [add_mul, one_mul] at hmul
    linarith
  exact (hU i).2.2.trans_lt (ht.trans_le (hU j).2.1)

/-- A bound `C / p` per exchange and a gap at least `2 * C / W` give
`p / W` distinct values on supports of the same size. -/
theorem exchange_distinct_values_nat_div
    {p W : ℕ} (hp : 0 < p) (hW : 0 < W) {C : ℝ} (hC : 0 < C)
    (hstep : ∀ {S T : Finset α} {a b : α}, S.card = k → T.card = k →
      a ∈ S → b ∈ T → S.erase a = T.erase b → |f S - f T| ≤ C / p)
    {S T : Finset α} (hS : S.card = k) (hT : T.card = k)
    (hgap : 2 * C / W ≤ f T - f S) :
    ∃ U : Fin (p / W) → Finset α, (∀ j, (U j).card = k) ∧ Function.Injective (f ∘ U) := by
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hW' : (0 : ℝ) < W := by exact_mod_cast hW
  have hspacing : C / (p : ℝ) < 2 * C / p :=
    div_lt_div_of_pos_right (by linarith) hp'
  apply exchange_distinct_values (div_nonneg hC.le hp'.le) hstep hS hT hspacing
  refine le_trans ?_ hgap
  have hquot : ((p / W : ℕ) : ℝ) * W ≤ p := by exact_mod_cast Nat.div_mul_le_self p W
  rw [← mul_div_assoc, div_le_div_iff₀ hp' hW']
  calc
    _ = (((p / W : ℕ) : ℝ) * W) * (2 * C) := mul_right_comm _ _ _
    _ ≤ (p : ℝ) * (2 * C) := mul_le_mul_of_nonneg_right hquot (mul_nonneg (by norm_num) hC.le)
    _ = _ := mul_comm _ _

end NemethSeberryShu
end

-- ===== from lean/Conjectures/NemethSeberryShuNearFullCounting.lean =====
section
/-! The near-full permanent count from a uniform logarithmic approximation rate. -/

namespace NemethSeberryShu

open Finset

/-- A uniform inverse-order error bound for the normalized log permanent on all
supports in the near-full row interval. -/
def NearFullLogPermanentDeterminantRate : Prop :=
  ∃ D > (0 : ℝ), ∃ N : ℕ, ∀ q : Nat.Primes, N ≤ q.val →
    ∀ S : Finset (ZMod q.val), S.card ∈ nearFullRowSums q.val →
      |normalizedLogPermanent S.card S - logDeterminantCorrection S| ≤ D / q.val

/-- The rate gives linearly many distinct permanent values in each near-full row. -/
theorem nearFull_permanent_families_of_rate (hrate : NearFullLogPermanentDeterminantRate) :
    ∃ W : ℕ, 0 < W ∧ ∃ N : ℕ, ∀ q : Nat.Primes, N ≤ q.val →
      ∀ k : nearFullRowSums q.val, ∃ U : Fin (q.val / W) → Finset (ZMod q.val),
        (∀ j, (U j).card = k.val) ∧
        Function.Injective (fun j => (binaryCirculant (U j)).permanent) := by
  obtain ⟨D, hD, N₁, hN₁⟩ := hrate
  obtain ⟨δ, hδ, N₀, hN₀⟩ := nearFull_logDeterminant_endpoints
  let C : ℝ := 24 + 2 * D
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨W, hW⟩ := exists_nat_gt (2 * C / (δ / 2))
  have hW' : (0 : ℝ) < W := (by positivity : 0 < 2 * C / (δ / 2)).trans hW
  have hWpos : 0 < W := by exact_mod_cast hW'
  have hgrid : 2 * C / W ≤ δ / 2 := by
    apply (div_le_iff₀ hW').2
    rw [mul_comm (δ / 2)]
    exact ((div_lt_iff₀ (by positivity : 0 < δ / 2)).1 hW).le
  obtain ⟨P, hP⟩ := exists_nat_ge (4 * D / δ)
  refine ⟨W, hWpos, max (max N₀ N₁) P, fun q hq k => ?_⟩
  have hp : (0 : ℝ) < q.val := by exact_mod_cast q.property.pos
  have hPq : (P : ℝ) ≤ q.val := by exact_mod_cast (show P ≤ q.val by omega)
  have hsmall : D / (q.val : ℝ) ≤ δ / 4 := by
    have h := (div_le_iff₀ hδ).1 (hP.trans hPq)
    exact (div_le_iff₀ hp).2 (by nlinarith only [h])
  obtain ⟨S, T, hS, hT, hgap⟩ := hN₀ q (by omega) k.val k.property
  let f (A : Finset (ZMod q.val)) := normalizedLogPermanent k.val A
  have herr {A : Finset (ZMod q.val)} (hA : A.card = k.val) :
      |f A - logDeterminantCorrection A| ≤ D / q.val := by
    have hk : A.card ∈ nearFullRowSums q.val := hA.symm ▸ k.property
    simpa only [f, hA] using hN₁ q (by omega) A hk
  have hgap' : δ / 2 ≤ f T - f S := by
    linarith [(abs_le.mp (herr hS)).2, (abs_le.mp (herr hT)).1]
  have hstep {A B : Finset (ZMod q.val)} {a b : ZMod q.val}
      (hA : A.card = k.val) (hB : B.card = k.val) (ha : a ∈ A) (hb : b ∈ B)
      (hexchange : A.erase a = B.erase b) : |f A - f B| ≤ C / q.val := by
    have hρ := (le_div_iff₀ hp).1 (nearFullRowDensity q.property.pos k.property).1
    have hdense : (q.val : ℝ) ≤ 3 * A.card := by rw [hA]; linarith
    have hdet := logDeterminantCorrection_dense_exchange_bound ha hb hexchange hdense
      (nearFull_centeredFourier_bound A (hA.symm ▸ k.property))
      (nearFull_centeredFourier_bound B (hB.symm ▸ k.property))
    obtain ⟨hA₁, hA₂⟩ := abs_le.mp (herr hA)
    obtain ⟨hB₁, hB₂⟩ := abs_le.mp (herr hB)
    obtain ⟨hdet₁, hdet₂⟩ := abs_le.mp hdet
    dsimp only [C]
    rw [add_div, mul_div_assoc]
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  obtain ⟨U, hcard, hinj⟩ := exchange_distinct_values_nat_div
    q.property.pos hWpos hC hstep hS hT (hgrid.trans hgap')
  refine ⟨U, hcard, fun i j hij => hinj ?_⟩
  exact congrArg (fun n : ℕ => Real.log (((q.val : ℝ) ^ q.val * (n : ℝ)) /
    ((q.val.factorial : ℝ) * (k.val : ℝ) ^ q.val))) hij

/-- The prime-order congruence adds the counts from separate near-full rows. -/
theorem nearFull_permanent_count_of_rate (hrate : NearFullLogPermanentDeterminantRate) :
    ∃ W : ℕ, 0 < W ∧ ∃ N : ℕ, ∀ q : Nat.Primes, N ≤ q.val →
      (q.val / W) * (nearFullRowSums q.val).card ≤ primePermanentCount q := by
  obtain ⟨W, hW, N, hN⟩ := nearFull_permanent_families_of_rate hrate
  refine ⟨W, hW, N, fun q hq => ?_⟩
  have family := hN q hq
  choose U hcard hsep using family
  exact row_family_count q.property (nearFullRowSums q.val) (q.val / W)
    (fun _ hk => nearFullRowSums_lt q.property.pos hk) U hcard hsep

/-- The uniform rate implies an eventual quadratic lower bound, in natural
numbers after scaling the count by one fixed positive integer. -/
theorem scaled_quadratic_lower_bound_of_nearFull_rate
    (hrate : NearFullLogPermanentDeterminantRate) :
    ∃ K : ℕ, 0 < K ∧ ∃ N : ℕ, ∀ q : Nat.Primes, N ≤ q.val →
      q.val ^ 2 ≤ K * primePermanentCount q := by
  obtain ⟨W, hW, N, hN⟩ := nearFull_permanent_count_of_rate hrate
  refine ⟨65536 * W, by positivity, max (max W N) 65536, fun q hq => ?_⟩
  have hfloor : 1 ≤ q.val / W := (Nat.le_div_iff_mul_le hW).2 (by rw [one_mul]; omega)
  have hrem : q.val % W ≤ W * (q.val / W) :=
    (Nat.mod_lt _ hW).le.trans (by simpa using Nat.mul_le_mul_left W hfloor)
  have hdiv : q.val ≤ 2 * W * (q.val / W) := by
    have hdecomp := Nat.mod_add_div q.val W
    rw [mul_assoc, two_mul]
    omega
  have hrow := nearFullRowSums_card_lower (p := q.val) (by omega)
  calc
    q.val ^ 2 ≤ (2 * W * (q.val / W)) * (32768 * (nearFullRowSums q.val).card) := by
      simpa only [pow_two] using Nat.mul_le_mul hdiv hrow
    _ = (65536 * W) * ((q.val / W) * (nearFullRowSums q.val).card) := by ring
    _ ≤ (65536 * W) * primePermanentCount q := Nat.mul_le_mul_left _ (hN q (by omega))

/-- The number of distinct permanent values is eventually bounded below by a
positive constant times the square of the prime order. -/
theorem quadratic_lower_bound_of_nearFull_rate (hrate : NearFullLogPermanentDeterminantRate) :
    ∃ c > (0 : ℝ), ∃ N : ℕ, ∀ q : Nat.Primes, N ≤ q.val →
      c * (q.val : ℝ) ^ 2 ≤ (primePermanentCount q : ℝ) := by
  obtain ⟨K, hK, N, hN⟩ := scaled_quadratic_lower_bound_of_nearFull_rate hrate
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  refine ⟨1 / (K : ℝ), by positivity, N, fun q hq => ?_⟩
  have hcount : (q.val : ℝ) ^ 2 ≤ (K : ℝ) * (primePermanentCount q : ℝ) := by
    exact_mod_cast hN q hq
  rw [one_div, ← div_eq_inv_mul]
  exact (div_le_iff₀ hK').2 (hcount.trans_eq (mul_comm _ _))

theorem eventually_superlinear_of_nearFull_rate (hrate : NearFullLogPermanentDeterminantRate) :
    ∀ B : ℕ, ∃ N : ℕ, ∀ q : Nat.Primes, N ≤ q.val →
      B * q.val < primePermanentCount q := by
  obtain ⟨K, hK, N, hN⟩ := scaled_quadratic_lower_bound_of_nearFull_rate hrate
  refine fun B => ⟨max N (K * B + 1), fun q hq => ?_⟩
  have hgap : K * (B * q.val) < q.val ^ 2 := by
    rw [← mul_assoc, pow_two]
    exact Nat.mul_lt_mul_of_pos_right (by omega) q.property.pos
  exact lt_of_not_ge fun h =>
    (not_lt_of_ge ((hN q (by omega)).trans (Nat.mul_le_mul_left K h))) hgap

/-- The near-full rate rules out the conjectured eventual linear bound. -/
theorem no_eventual_linear_bound_of_nearFull_rate (hrate : NearFullLogPermanentDeterminantRate) :
    ¬ ∃ B N : ℕ, ∀ q : Nat.Primes, N ≤ q.val →
      primePermanentCount q ≤ B * q.val := by
  rintro ⟨B, N, hbound⟩
  obtain ⟨M, hM⟩ := eventually_superlinear_of_nearFull_rate hrate B
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (max N M)
  let q : Nat.Primes := ⟨p, hprime⟩
  exact (not_lt_of_ge (hbound q (by dsimp [q]; omega))) (hM q (by dsimp [q]; omega))

end NemethSeberryShu
end

-- ===== from lean/Conjectures/NemethSeberryShuNearFullCountingPrefactor.lean =====
section
/-! Passing from a rate for the normalized permanent to its logarithm. -/

namespace NemethSeberryShu

open Finset

/-- The near-full permanent factor approximates the determinant factor at a
uniform inverse-order rate. -/
def NearFullPermanentDeterminantRate : Prop :=
  ∃ D > (0 : ℝ), ∃ N : ℕ, ∀ q : Nat.Primes, N ≤ q.val →
    ∀ S : Finset (ZMod q.val), S.card ∈ nearFullRowSums q.val →
      |((q.val : ℝ) ^ q.val * (normalizedCirculant S).permanent) / (q.val.factorial : ℝ) -
          Real.exp (logDeterminantCorrection S)| ≤ D / q.val

private theorem one_le_exp_logDeterminantCorrection_priv {p : ℕ} [NeZero p]
    (S : Finset (ZMod p)) (hS : S.card ∈ nearFullRowSums p) :
    1 ≤ Real.exp (logDeterminantCorrection S) := by
  have hp : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have hdensity := (le_div_iff₀ hp').1 (nearFullRowDensity hp hS).1
  have hk : (0 : ℝ) < S.card := by nlinarith
  have hnonempty : S.Nonempty := card_pos.mp (by exact_mod_cast hk)
  have hgap := nearFull_centeredFourier_bound S hS
  rw [← Real.exp_zero, Real.exp_le_exp, logDeterminantCorrection_eq_sum_mode hnonempty hgap]
  apply div_nonneg _ (by norm_num)
  have hcard : (S.card : ℝ) ≤ p := by exact_mod_cast (nearFullRowSums_lt hp hS).le
  have hquad : (0 : ℝ) ≤ (p : ℝ) / S.card - 1 :=
    sub_nonneg.mpr ((le_div_iff₀ hk).2 (by simpa only [one_mul] using hcard))
  refine add_nonneg hquad (sum_nonneg fun l _ => ?_)
  have hnorm := norm_nonneg (centeredFourier S l)
  have hupper := hgap l
  have hprod := mul_nonneg (sub_nonneg.mpr hupper) (show 0 ≤ 1 / 2 + ‖centeredFourier S l‖ by linarith)
  have hpos : 0 < 1 - ‖centeredFourier S l‖ ^ 2 := by nlinarith only [hprod]
  have hlog := Real.log_le_sub_one_of_pos hpos
  unfold logModeCorrection
  linarith

private theorem abs_log_sub_log_le_two_mul_abs_sub {x y : ℝ}
    (hx : 1 / 2 ≤ x) (hy : 1 / 2 ≤ y) : |Real.log x - Real.log y| ≤ 2 * |x - y| := by
  have upper {u v : ℝ} (hu : 1 / 2 ≤ u) (hv : 1 / 2 ≤ v) :
      Real.log u - Real.log v ≤ 2 * |u - v| := by
    have hu' : 0 < u := by linarith
    have hv' : 0 < v := by linarith
    have h := Real.log_le_sub_one_of_pos (div_pos hu' hv')
    rw [Real.log_div hu'.ne' hv'.ne', div_sub_one hv'.ne'] at h
    refine h.trans ((div_le_iff₀ hv').2 ?_)
    calc
      u - v ≤ |u - v| := le_abs_self _
      _ = (2 * |u - v|) * (1 / 2) := by ring
      _ ≤ (2 * |u - v|) * v := mul_le_mul_of_nonneg_left hv (by positivity)
  have h := upper hy hx
  rw [abs_sub_comm y x] at h
  exact abs_le.mpr ⟨by linarith, upper hx hy⟩

/-- The determinant factor is at least one, so the uniform rate passes to
logarithms on the eventual interval where both factors are at least one half. -/
theorem nearFullLogPermanentDeterminantRate_of_prefactor
    (hrate : NearFullPermanentDeterminantRate) : NearFullLogPermanentDeterminantRate := by
  obtain ⟨D, hD, N, hN⟩ := hrate
  obtain ⟨P, hP⟩ := exists_nat_ge (2 * D)
  refine ⟨2 * D, by positivity, max N P, fun q hq S hS => ?_⟩
  have hp : (0 : ℝ) < q.val := by exact_mod_cast q.property.pos
  have hPq : (P : ℝ) ≤ q.val := by exact_mod_cast (show P ≤ q.val by omega)
  have hsmall : D / (q.val : ℝ) ≤ 1 / 2 := (div_le_iff₀ hp).2 (by linarith)
  let x : ℝ := ((q.val : ℝ) ^ q.val * (normalizedCirculant S).permanent) / (q.val.factorial : ℝ)
  let y : ℝ := Real.exp (logDeterminantCorrection S)
  have hxy : |x - y| ≤ D / q.val := hN q (by omega) S hS
  have hy : 1 ≤ y := one_le_exp_logDeterminantCorrection_priv S hS
  have hx : 1 / 2 ≤ x := by linarith [(abs_le.mp hxy).1]
  rw [normalizedLogPermanent_eq_matrix rfl, ← Real.log_exp (logDeterminantCorrection S)]
  calc
    |Real.log x - Real.log y| ≤ 2 * |x - y| := abs_log_sub_log_le_two_mul_abs_sub hx (by linarith)
    _ ≤ (2 * D) / q.val := by
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hxy (by norm_num)

end NemethSeberryShu
end

-- ===== from lean/Conjectures/NemethSeberryShuRookInclusionExclusion.lean =====
section
/-! Determinant inclusion-exclusion for partial permutations. -/

open Finset
open scoped Matrix

namespace NemethSeberryShu

noncomputable section

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- The real sign of a permutation. -/
def realPermSign (σ : Equiv.Perm ι) : ℝ := ((Equiv.Perm.sign σ : ℤˣ) : ℤ)

/-- A sum over assignments constant on the cycles of each labeled permutation. -/
def rookContraction (B : Matrix α α ℝ) (σ τ : Equiv.Perm ι) : ℝ :=
  ∑ x : ι → α, ∑ y : ι → α,
    if (∀ t, x (σ t) = x t) ∧ (∀ t, y (τ t) = y t) then ∏ t, B (x t) (y t) else 0

private def equalityMatrix (x : ι → α) : Matrix ι ι ℝ :=
  Matrix.of fun i j => if x i = x j then 1 else 0

omit [Fintype α] in
private theorem equalityMatrix_det (x : ι → α) :
    (equalityMatrix x).det = if Function.Injective x then 1 else 0 := by
  classical
  by_cases hx : Function.Injective x
  · rw [if_pos hx, show equalityMatrix x = 1 from ?_, Matrix.det_one]
    ext i j
    simp [equalityMatrix, hx.eq_iff, Matrix.one_apply]
  · rw [if_neg hx]
    obtain ⟨i, j, hij, hne⟩ : ∃ i j, x i = x j ∧ i ≠ j := by
      simpa [Function.Injective, not_forall] using hx
    apply Matrix.det_zero_of_row_eq hne
    funext k
    simp [equalityMatrix, hij]

omit [Fintype α] in
private theorem equalityMatrix_det_expansion (x : ι → α) :
    (equalityMatrix x).det = ∑ σ : Equiv.Perm ι, if ∀ t, x (σ t) = x t then realPermSign σ else 0 := by
  rw [Matrix.det_apply']
  apply sum_congr rfl
  intro σ _
  rw [show (∏ t, equalityMatrix x (σ t) t) =
      (if ∀ t, x (σ t) = x t then 1 else 0) from ?_]
  · split <;> simp [realPermSign]
  · simp only [equalityMatrix, Matrix.of_apply, Fintype.prod_ite_zero, prod_const_one]

/-- In the labeled rook coefficient, injectivity on the two sides can be
replaced by an alternating sum over the two cycle partitions. -/
theorem injective_rook_sum_eq_contractions (B : Matrix α α ℝ) :
    (∑ x : ι → α, ∑ y : ι → α,
        if Function.Injective x ∧ Function.Injective y then ∏ t, B (x t) (y t) else 0) =
      ∑ σ : Equiv.Perm ι, ∑ τ : Equiv.Perm ι,
        realPermSign σ * realPermSign τ * rookContraction B σ τ := by
  classical
  have hentry (x y : ι → α) :
      (if Function.Injective x ∧ Function.Injective y then ∏ t, B (x t) (y t) else 0) =
        (equalityMatrix x).det * (equalityMatrix y).det * ∏ t, B (x t) (y t) := by
    rw [equalityMatrix_det, equalityMatrix_det]
    by_cases hx : Function.Injective x <;> by_cases hy : Function.Injective y <;> simp [hx, hy]
  simp_rw [hentry, equalityMatrix_det_expansion, sum_mul_sum, sum_mul, rookContraction, mul_sum]
  let W (x y : ι → α) (σ τ : Equiv.Perm ι) :=
    (if ∀ t, x (σ t) = x t then realPermSign σ else 0) *
      (if ∀ t, y (τ t) = y t then realPermSign τ else 0) * ∏ t, B (x t) (y t)
  calc
    _ = ∑ xy : (ι → α) × (ι → α), ∑ στ : Equiv.Perm ι × Equiv.Perm ι,
          W xy.1 xy.2 στ.1 στ.2 := by simp [W, Fintype.sum_prod_type]
    _ = ∑ στ : Equiv.Perm ι × Equiv.Perm ι, ∑ xy : (ι → α) × (ι → α),
          W xy.1 xy.2 στ.1 στ.2 := sum_comm
    _ = _ := by
      simp only [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro σ _
      apply sum_congr rfl
      intro τ _
      apply sum_congr rfl
      intro x _
      apply sum_congr rfl
      intro y _
      by_cases hx : ∀ t, x (σ t) = x t <;> by_cases hy : ∀ t, y (τ t) = y t <;> simp [W, hx, hy]

/-- A fixed point in the first cycle partition gives zero when all column
sums vanish. Only contractions with blocks of size at least two survive. -/
theorem rookContraction_eq_zero_of_left_fixed (B : Matrix α α ℝ)
    (hB : ∀ j, ∑ i, B i j = 0) (σ τ : Equiv.Perm ι) {t : ι} (ht : σ t = t) :
    rookContraction B σ τ = 0 := by
  classical
  unfold rookContraction
  rw [sum_comm]
  apply sum_eq_zero
  intro y _
  let e := Equiv.funSplitAt t α
  let fill (z : α) (f : {i // i ≠ t} → α) (i : ι) : α :=
    if h : i = t then z else f ⟨i, h⟩
  have hfill (z f) : e.symm (z, f) = fill z f := by
    funext i
    simp only [e, fill, Equiv.funSplitAt_symm_apply]
  rw [← e.symm.sum_comp]
  let term (z : α) (f : {i // i ≠ t} → α) :=
    if (∀ i, e.symm (z, f) (σ i) = e.symm (z, f) i) ∧ (∀ i, y (τ i) = y i) then
      ∏ i, B (e.symm (z, f) i) (y i) else 0
  change (∑ v : α × ({i // i ≠ t} → α), term v.1 v.2) = 0
  rw [Fintype.sum_prod_type_right']
  dsimp only [term]
  apply sum_eq_zero
  intro f _
  have hconst (z : α) :
      (∀ i, fill z f (σ i) = fill z f i) ↔
        (∀ (i : ι) (hi : i ≠ t), f ⟨σ i, fun h => hi (σ.injective (h.trans ht.symm))⟩ = f ⟨i, hi⟩) := by
    constructor
    · intro h i hi
      have hσi : σ i ≠ t := fun h => hi (σ.injective (h.trans ht.symm))
      simpa [fill, hi, hσi] using h i
    · intro h i
      by_cases hi : i = t
      · subst i
        rw [ht]
      · have hσi : σ i ≠ t := fun h => hi (σ.injective (h.trans ht.symm))
        simpa [fill, hi, hσi] using h i hi
  have hprod (z : α) : (∏ i, B (fill z f i) (y i)) =
      (∏ i ∈ univ.erase t, B (fill z f i) (y i)) * B z (y t) := by
    calc
      _ = (∏ i ∈ univ.erase t, B (fill z f i) (y i)) * B (fill z f t) (y t) :=
        (prod_erase_mul _ _ (mem_univ t)).symm
      _ = _ := by simp [fill]
  let ref := ∏ i ∈ univ.erase t, B (fill (y t) f i) (y i)
  have hprod' (z : α) : (∏ i, B (fill z f i) (y i)) = ref * B z (y t) := by
    rw [hprod]
    congr 1
    apply prod_congr rfl
    intro i hi
    simp [fill, ne_of_mem_erase hi]
  simp_rw [hfill, hconst, hprod']
  split_ifs with hh
  · rw [← mul_sum, hB, mul_zero]
  · simp

private theorem rookContraction_transpose (B : Matrix α α ℝ) (σ τ : Equiv.Perm ι) :
    rookContraction Bᵀ σ τ = rookContraction B τ σ := by
  classical
  unfold rookContraction
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  by_cases hx : ∀ t, x (σ t) = x t <;> by_cases hy : ∀ t, y (τ t) = y t <;>
    simp [hx, hy, Matrix.transpose_apply]

/-- A fixed point in the second cycle partition gives zero when all row
sums vanish. -/
theorem rookContraction_eq_zero_of_right_fixed (B : Matrix α α ℝ)
    (hB : ∀ i, ∑ j, B i j = 0) (σ τ : Equiv.Perm ι) {t : ι} (ht : τ t = t) :
    rookContraction B σ τ = 0 := by
  rw [← rookContraction_transpose]
  exact rookContraction_eq_zero_of_left_fixed Bᵀ hB τ σ ht

end

end NemethSeberryShu
end

-- ===== from lean/Conjectures/NemethSeberryShuAlternativePairContraction.lean =====
section
/-! Fourier evaluation of the terms indexed by two partitions into pairs. -/

open Finset Classical
open scoped BigOperators

namespace NemethSeberryShu

noncomputable section

variable {p : ℕ} [NeZero p]

/-- Inverse Fourier transform for the centered normalized circulant. -/
theorem centeredCirculant_fourier_entry (S : Finset (ZMod p)) (hS : S.Nonempty)
    (i j : ZMod p) :
    (centeredCirculant S i j : ℂ) = (p : ℂ)⁻¹ *
      ∑ l : ZMod p, centeredFourier S l * ZMod.stdAddChar (l * i) *
        ZMod.stdAddChar (-(l * j)) := by
  classical
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hk : (S.card : ℂ) ≠ 0 := by exact_mod_cast Finset.card_ne_zero.mpr hS
  have hf (l : ZMod p) : centeredFourier S l =
      (S.card : ℂ)⁻¹ * supportFourier S l - if l = 0 then 1 else 0 := by
    by_cases hl : l = 0
    · subst l
      simp [centeredFourier, supportFourier, hk]
    · simp [centeredFourier, hl]
  simp_rw [hf, sub_mul, sum_sub_distrib]
  have hzero : (∑ l : ZMod p, (if l = 0 then (1 : ℂ) else 0) *
      ZMod.stdAddChar (l * i) * ZMod.stdAddChar (-(l * j))) = 1 := by
    simp [ite_mul]
  rw [hzero, mul_sub, mul_one]
  have hterm (s : ZMod p) :
      (∑ l : ZMod p, ZMod.stdAddChar (l * s) * ZMod.stdAddChar (l * i) *
        ZMod.stdAddChar (-(l * j))) = if s = j - i then (p : ℂ) else 0 := by
    simp_rw [← AddChar.map_add_eq_mul, ← sub_eq_add_neg, ← mul_add, ← mul_sub]
    simp_rw [mul_comm _ (s + i - j)]
    rw [standardCharacter_sum]
    have heq : s + i - j = 0 ↔ s = j - i := by
      rw [sub_eq_zero, eq_sub_iff_add_eq]
    simp only [heq]
  have hs : (∑ x ∈ S, if x = j - i then (p : ℂ) else 0) =
      if j - i ∈ S then (p : ℂ) else 0 := by simp
  have hsum : (∑ l : ZMod p, (S.card : ℂ)⁻¹ * supportFourier S l *
      ZMod.stdAddChar (l * i) * ZMod.stdAddChar (-(l * j))) =
      (S.card : ℂ)⁻¹ * (if j - i ∈ S then (p : ℂ) else 0) := by
    simp only [supportFourier, mul_assoc]
    rw [← mul_sum]
    simp_rw [sum_mul, ← mul_assoc]
    rw [sum_comm]
    simp_rw [hterm]
    rw [hs]
  rw [hsum]
  simp only [centeredCirculant, Matrix.sub_apply, normalizedCirculant,
    Matrix.smul_apply, Matrix.map_apply, Matrix.of_apply, smul_eq_mul, binaryCirculant]
  push_cast
  split <;> simp_all [mul_assoc, mul_comm, mul_left_comm]

variable {α β η : Type*} [Fintype α] [Fintype β] [Fintype η]

/-- A frequency assignment contributes to a pairing when paired labels sum to zero. -/
def PairFrequenciesCancel (e : α × Bool ≃ η) (l : η → ZMod p) : Prop :=
  ∀ a, l (e (a, false)) + l (e (a, true)) = 0

/-- A fixed-point-free involution is charted by the smaller point of each pair
and a Boolean choice of endpoint. -/
def pairingChart [LinearOrder η] (σ : Equiv.Perm η) (hs : Function.Involutive σ)
    (hn : ∀ i, σ i ≠ i) : {i // i < σ i} × Bool ≃ η where
  toFun ib := if ib.2 then σ ib.1 else ib.1
  invFun i := if hi : i < σ i then (⟨i, hi⟩, false) else
    (⟨σ i, by rw [hs]; exact lt_of_le_of_ne (le_of_not_gt hi) (hn i)⟩, true)
  left_inv := by
    rintro ⟨⟨i, hi⟩, b⟩
    cases b
    · simp [hi]
    · have h : ¬ σ i < σ (σ i) := by rw [hs]; exact not_lt_of_gt hi
      simpa [h] using hs i
  right_inv i := by
    by_cases hi : i < σ i <;> simp [hi, hs i]

omit [Fintype η] in
theorem pairingChart_opposite [LinearOrder η] (σ : Equiv.Perm η)
    (hs : Function.Involutive σ) (hn : ∀ i, σ i ≠ i)
    (a : {i // i < σ i}) (b : Bool) :
    pairingChart σ hs hn (a, !b) = σ (pairingChart σ hs hn (a, b)) := by
  cases b <;> simp [pairingChart, hs a.1]

/-- A function invariant under a pairing is uniquely determined by its value
on one endpoint of each pair. -/
def invariantLabelsEquiv {γ : Type*} (σ : Equiv.Perm η) (e : α × Bool ≃ η)
    (he : ∀ a b, e (a, !b) = σ (e (a, b))) :
    (α → γ) ≃ {x : η → γ // ∀ t, x (σ t) = x t} where
  toFun x := ⟨fun t => x (e.symm t).1, by
    intro t
    obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective t
    change x (e.symm (σ (e (a, b)))).1 = x (e.symm (e (a, b))).1
    rw [← he, e.symm_apply_apply, e.symm_apply_apply]⟩
  invFun x a := x.1 (e (a, false))
  left_inv x := by funext a; simp
  right_inv x := by
    apply Subtype.ext
    funext t
    obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective t
    change x.1 (e ((e.symm (e (a, b))).1, false)) = x.1 (e (a, b))
    rw [e.symm_apply_apply]
    cases b
    · rfl
    · exact ((x.2 (e (a, false))).symm).trans (congrArg x.1 (he a false).symm)

omit [NeZero p] [Fintype α] [Fintype η] in
/-- The endpoint cancellation condition can also be expressed directly in
terms of the underlying involution. -/
theorem pairFrequenciesCancel_iff (σ : Equiv.Perm η) (e : α × Bool ≃ η)
    (he : ∀ a b, e (a, !b) = σ (e (a, b))) (l : η → ZMod p) :
    PairFrequenciesCancel e l ↔ ∀ t, l (σ t) = -l t := by
  constructor
  · intro h t
    obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective t
    rw [← he]
    have ha := h a
    cases b <;> simp only [Bool.not_false, Bool.not_true]
    · exact eq_neg_of_add_eq_zero_right ha
    · exact eq_neg_of_add_eq_zero_left ha
  · intro h a
    have ha := h (e (a, false))
    rw [← he] at ha
    change l (e (a, true)) = -l (e (a, false)) at ha
    rw [ha, add_neg_cancel]

private theorem prod_pair_character (e : α × Bool ≃ η)
    (l : η → ZMod p) (x : α → ZMod p) :
    (∏ t : η, ZMod.stdAddChar (l t * x (e.symm t).1)) =
      ∏ a : α, ZMod.stdAddChar ((l (e (a, false)) + l (e (a, true))) * x a) := by
  rw [← Equiv.prod_comp e, Fintype.prod_prod_type]
  apply prod_congr rfl
  intro a _
  rw [Fintype.prod_bool, add_mul, AddChar.map_add_eq_mul]
  simp [mul_comm]

/-- Pairwise character orthogonality for the independent labels of the blocks. -/
theorem sum_pair_characters [DecidableEq α] (e : α × Bool ≃ η) (l : η → ZMod p) :
    (∑ x : α → ZMod p, ∏ t : η,
      ZMod.stdAddChar (l t * x (e.symm t).1)) =
      if PairFrequenciesCancel e l then (p : ℂ) ^ Fintype.card α else 0 := by
  classical
  simp_rw [prod_pair_character]
  rw [← Fintype.prod_sum (fun a i =>
    ZMod.stdAddChar ((l (e (a, false)) + l (e (a, true))) * i))]
  simp_rw [standardCharacter_sum]
  by_cases h : PairFrequenciesCancel e l
  · have h' : ∀ a, l (e (a, false)) + l (e (a, true)) = 0 := h
    simp [h, h']
  · simp only [PairFrequenciesCancel, not_forall] at h
    obtain ⟨a, ha⟩ := h
    have hz : (∏ a' : α, if l (e (a', false)) + l (e (a', true)) = 0 then
        (p : ℂ) else 0) = 0 := by
      apply prod_eq_zero (mem_univ a)
      simp [ha]
    rw [hz, if_neg]
    exact fun hc => ha (hc a)

/-- The double paired contraction is a sum over frequency assignments with
opposite labels on both sets of pairs. -/
theorem sum_paired_centeredCirculant [DecidableEq α] [DecidableEq β] [DecidableEq η]
    (S : Finset (ZMod p)) (hS : S.Nonempty)
    (e : α × Bool ≃ η) (f : β × Bool ≃ η) :
    (∑ x : α → ZMod p, ∑ y : β → ZMod p, ∏ t : η,
      (centeredCirculant S (x (e.symm t).1) (y (f.symm t).1) : ℂ)) =
      ∑ l : η → ZMod p, if PairFrequenciesCancel e l ∧ PairFrequenciesCancel f l then
        ∏ t : η, centeredFourier S (l t) else 0 := by
  let w (l : η → ZMod p) := ∏ t : η, centeredFourier S (l t)
  let a (l : η → ZMod p) (x : α → ZMod p) :=
    ∏ t : η, ZMod.stdAddChar (l t * x (e.symm t).1)
  let b (l : η → ZMod p) (y : β → ZMod p) :=
    ∏ t : η, ZMod.stdAddChar (-(l t) * y (f.symm t).1)
  have hprod (x : α → ZMod p) (y : β → ZMod p) :
      (∏ t : η, (centeredCirculant S (x (e.symm t).1) (y (f.symm t).1) : ℂ)) =
        (p : ℂ)⁻¹ ^ Fintype.card η * (∑ l : η → ZMod p, w l * a l x * b l y) := by
    simp_rw [centeredCirculant_fourier_entry S hS, ← neg_mul]
    rw [Finset.prod_mul_distrib, Finset.prod_const, card_univ, Fintype.prod_sum]
    simp_rw [Finset.prod_mul_distrib]
    rfl
  have hcomm : (∑ x : α → ZMod p, ∑ y : β → ZMod p, ∑ l : η → ZMod p,
      w l * a l x * b l y) = ∑ l : η → ZMod p, ∑ x : α → ZMod p,
        ∑ y : β → ZMod p, w l * a l x * b l y := by
    calc
      _ = ∑ x : α → ZMod p, ∑ l : η → ZMod p, ∑ y : β → ZMod p,
          w l * a l x * b l y := by
        apply sum_congr rfl
        exact fun _ _ => sum_comm
      _ = _ := sum_comm
  simp_rw [hprod, ← mul_sum]
  rw [hcomm, mul_sum]
  apply sum_congr rfl
  intro l _
  have ha := sum_pair_characters e l
  have hb := sum_pair_characters f (fun t => -l t)
  have hneg : PairFrequenciesCancel f (fun t => -l t) ↔ PairFrequenciesCancel f l := by
    simp only [PairFrequenciesCancel, ← neg_add, neg_eq_zero]
  rw [show (∑ x : α → ZMod p, ∑ y : β → ZMod p, w l * a l x * b l y) =
      w l * (∑ x : α → ZMod p, a l x) * (∑ y : β → ZMod p, b l y) by
    calc
      _ = ∑ x : α → ZMod p, w l * a l x * (∑ y : β → ZMod p, b l y) := by
        simp only [mul_sum]
      _ = _ := by rw [← sum_mul, ← mul_sum]]
  rw [show (∑ x : α → ZMod p, a l x) = _ from ha,
    show (∑ y : β → ZMod p, b l y) = _ from hb]
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have he : Fintype.card η = Fintype.card α * 2 := by
    simpa using (Fintype.card_congr e).symm
  have hf : Fintype.card η = Fintype.card β * 2 := by
    simpa using (Fintype.card_congr f).symm
  have hc : Fintype.card α + Fintype.card β = Fintype.card η := by omega
  by_cases h₁ : PairFrequenciesCancel e l <;> by_cases h₂ : PairFrequenciesCancel f l
  · rw [if_pos h₁, if_pos (hneg.mpr h₂), if_pos ⟨h₁, h₂⟩]
    rw [show (p : ℂ)⁻¹ ^ Fintype.card η *
      (w l * (p : ℂ) ^ Fintype.card α * (p : ℂ) ^ Fintype.card β) =
      w l * ((p : ℂ)⁻¹ ^ Fintype.card η * (p : ℂ) ^
        (Fintype.card α + Fintype.card β)) by rw [pow_add]; ring]
    rw [hc, ← mul_pow, inv_mul_cancel₀ hp, one_pow, mul_one]
  · simp [h₁, h₂, hneg]
  · simp [h₁]
  · simp [h₁]

/-- For pairings, the rook contraction counts frequency assignments with
opposite labels across both matching permutations. -/
theorem rookContraction_pairing_fourier [LinearOrder η] (S : Finset (ZMod p))
    (hS : S.Nonempty) (σ τ : Equiv.Perm η)
    (hs : Function.Involutive σ) (ht : Function.Involutive τ)
    (hsn : ∀ i, σ i ≠ i) (htn : ∀ i, τ i ≠ i) :
    (rookContraction (centeredCirculant S) σ τ : ℂ) =
      ∑ l : η → ZMod p,
        if (∀ i, l (σ i) = -l i) ∧ (∀ i, l (τ i) = -l i) then
          ∏ i, centeredFourier S (l i) else 0 := by
  let e := pairingChart σ hs hsn
  let f := pairingChart τ ht htn
  let E := invariantLabelsEquiv σ e (pairingChart_opposite σ hs hsn) (γ := ZMod p)
  let F := invariantLabelsEquiv τ f (pairingChart_opposite τ ht htn) (γ := ZMod p)
  let Q := {v : (η → ZMod p) × (η → ZMod p) //
    (∀ t, v.1 (σ t) = v.1 t) ∧ (∀ t, v.2 (τ t) = v.2 t)}
  let G : (∀ a : {i // i < σ i}, ZMod p) × (∀ b : {i // i < τ i}, ZMod p) ≃ Q :=
    (E.prodCongr F).trans {
      toFun v := ⟨(v.1.1, v.2.1), v.1.2, v.2.2⟩
      invFun v := (⟨v.1.1, v.2.1⟩, ⟨v.1.2, v.2.2⟩)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let H (v : (η → ZMod p) × (η → ZMod p)) : ℂ :=
    if (∀ t, v.1 (σ t) = v.1 t) ∧ (∀ t, v.2 (τ t) = v.2 t) then
      ∏ t, (centeredCirculant S (v.1 t) (v.2 t) : ℂ) else 0
  unfold rookContraction
  push_cast
  have hc (x y : η → ZMod p) :
      (↑(if (∀ t, x (σ t) = x t) ∧ (∀ t, y (τ t) = y t) then
        ∏ t, centeredCirculant S (x t) (y t) else 0) : ℂ) = H (x, y) := by
    unfold H
    split <;> simp_all
  simp_rw [hc]
  rw [← Fintype.sum_prod_type H]
  unfold H
  rw [← sum_filter, ← sum_subtype_eq_sum_filter]
  have hU : Finset.subtype (fun v : (η → ZMod p) × (η → ZMod p) =>
      (∀ t, v.1 (σ t) = v.1 t) ∧ (∀ t, v.2 (τ t) = v.2 t)) univ =
      (univ : Finset Q) := by
    ext v
    simp
  rw [hU]
  rw [← G.sum_comp, Fintype.sum_prod_type]
  change (∑ x : {i // i < σ i} → ZMod p, ∑ y : {i // i < τ i} → ZMod p, ∏ t : η,
    (centeredCirculant S (x (e.symm t).1) (y (f.symm t).1) : ℂ)) = _
  refine (sum_paired_centeredCirculant S hS e f).trans ?_
  simp only [pairFrequenciesCancel_iff σ e (pairingChart_opposite σ hs hsn),
    pairFrequenciesCancel_iff τ f (pairingChart_opposite τ ht htn)]

/-- The two possible signs of a nonzero frequency are paired by negation. -/
def negateFrequency : Equiv.Perm {l : ZMod p // l ≠ 0} :=
  (Equiv.neg (ZMod p)).subtypeEquiv fun l => by simp

@[instance_reducible] private def frequencyOrder : LinearOrder {l : ZMod p // l ≠ 0} :=
  LinearOrder.lift' (fun l => l.1.val) fun _ _ h =>
    Subtype.ext (ZMod.val_injective p h)

/-- One representative for each opposite pair of nonzero frequencies. -/
def FrequencyPairs (p : ℕ) := {l : {l : ZMod p // l ≠ 0} // l.1.val < (-l.1).val}

instance : Fintype (FrequencyPairs p) := inferInstanceAs (Fintype (Subtype _))

omit [NeZero p] in
private theorem negateFrequency_involutive : Function.Involutive (negateFrequency (p := p)) := by
  intro l
  apply Subtype.ext
  exact neg_neg l.1

omit [NeZero p] in
private theorem negateFrequency_ne_self [Fact p.Prime] (hp : 2 < p)
    (l : {l : ZMod p // l ≠ 0}) : negateFrequency l ≠ l := by
  intro h
  have hz : (-l.1 : ZMod p) = l.1 := congrArg Subtype.val h
  have hm : (2 : ZMod p) * l.1 = 0 := by
    rw [two_mul]
    exact (congrArg (fun u => u + l.1) hz.symm).trans (neg_add_cancel _)
  have h2 : (2 : ZMod p) ≠ 0 := by
    rw [← Nat.cast_ofNat, Ne, ZMod.natCast_eq_zero_iff]
    exact fun h => (not_le_of_gt hp) (Nat.le_of_dvd (by decide) h)
  exact l.2 ((mul_eq_zero.mp hm).resolve_left h2)

/-- Signed frequency representatives parametrizing all nonzero frequencies. -/
def signedFrequencyEquiv [Fact p.Prime] (hp : 2 < p) :
    FrequencyPairs p × Bool ≃ {l : ZMod p // l ≠ 0} := by
  letI := frequencyOrder (p := p)
  exact pairingChart negateFrequency negateFrequency_involutive (negateFrequency_ne_self hp)

@[simp] theorem signedFrequencyEquiv_false [Fact p.Prime] (hp : 2 < p) (c : FrequencyPairs p) :
    signedFrequencyEquiv hp (c, false) = c.1 := rfl

theorem signedFrequencyEquiv_true [Fact p.Prime] (hp : 2 < p) (c : FrequencyPairs p) (b : Bool) :
    (signedFrequencyEquiv hp (c, !b)).1 = -(signedFrequencyEquiv hp (c, b)).1 := by
  exact congrArg Subtype.val
    (@pairingChart_opposite _ (frequencyOrder (p := p)) _ _ (negateFrequency_ne_self hp) c b)

end

end NemethSeberryShu
end

-- ===== from lean/Conjectures/NemethSeberryShuAlternativePairCounting.lean =====
section
/-! Counting frequency words with individually labeled fibers. -/

namespace NemethSeberryShu

open Classical
open scoped BigOperators

noncomputable section

variable {α ν : Type*}

private def sigmaFstFiberEquiv (β : ν → Type*) (c : ν) :
    {x : Sigma β // x.1 = c} ≃ β c where
  toFun x := x.2 ▸ x.1.2
  invFun y := ⟨⟨c, y⟩, rfl⟩
  left_inv := by rintro ⟨⟨d, y⟩, rfl⟩; rfl
  right_inv _ := rfl

/-- Words with labeled fibers are bijections to the disjoint union of labels. -/
def fiberLabelingEquiv (β : ν → Type*) :
    (Σ f : α → ν, ∀ c, {i : α // f i = c} ≃ β c) ≃ (α ≃ Sigma β) where
  toFun x := (Equiv.sigmaFiberEquiv x.1).symm.trans (Equiv.sigmaCongrRight x.2)
  invFun e := ⟨fun i => (e i).1, fun c =>
    (Equiv.subtypeEquiv e (fun _ => Iff.rfl)).trans (sigmaFstFiberEquiv β c)⟩
  left_inv := by
    rintro ⟨f, e⟩
    refine Sigma.ext (by rfl) ?_
    apply heq_of_eq
    funext c
    apply Equiv.ext
    rintro ⟨x, hx⟩
    subst c
    rfl
  right_inv := by
    intro e
    apply Equiv.ext
    intro i
    rfl

/-- The weighted count of all words of specified multiplicities. -/
theorem card_fiberLabelings [Fintype α] [Fintype ν] (r : ν → ℕ)
    (hr : ∑ c, r c = Fintype.card α) :
    Nat.card (Σ f : α → ν, ∀ c, {i : α // f i = c} ≃ Fin (r c)) =
      (Fintype.card α).factorial := by
  classical
  rw [Nat.card_congr (fiberLabelingEquiv (fun c => Fin (r c))), Nat.card_eq_fintype_card]
  apply Fintype.card_equiv
  apply Fintype.equivOfCardEq
  simpa [Fintype.card_sigma] using hr.symm

/-- A word of fixed multiplicities equipped with a permutation inside each
fiber has the same count as a fully labeled word. -/
theorem card_fiberPermutations [Fintype α] [Fintype ν] (r : ν → ℕ)
    (hr : ∑ c, r c = Fintype.card α) :
    Nat.card (Σ f : {f : α → ν // ∀ c, Fintype.card {i : α // f i = c} = r c},
      ∀ c, Equiv.Perm {i : α // f.1 i = c}) = (Fintype.card α).factorial := by
  let A := {f : α → ν // ∀ c, Fintype.card {i : α // f i = c} = r c}
  let E (f : A) (c : ν) : {i : α // f.1 i = c} ≃ Fin (r c) :=
    Fintype.equivOfCardEq (by simpa using f.2 c)
  let G (f : A) : (∀ c, Equiv.Perm {i : α // f.1 i = c}) ≃
      (∀ c, {i : α // f.1 i = c} ≃ Fin (r c)) :=
    Equiv.piCongrRight fun c => Equiv.equivCongr (Equiv.refl _) (E f c)
  let H : (Σ f : A, ∀ c, {i : α // f.1 i = c} ≃ Fin (r c)) ≃
      (Σ f : α → ν, ∀ c, {i : α // f i = c} ≃ Fin (r c)) :=
    Equiv.sigmaSubtypeEquivOfSubset (fun f : α → ν => ∀ c, {i : α // f i = c} ≃ Fin (r c))
      (fun f => ∀ c, Fintype.card {i : α // f i = c} = r c)
      (fun _ e c => by simpa using Fintype.card_congr (e c))
  exact (Nat.card_congr ((Equiv.sigmaCongrRight G).trans H)).trans (card_fiberLabelings r hr)

/-- Multiplicities of all colors in a word of fixed length. -/
abbrev WordMultiplicities (ν : Type*) [Fintype ν] (n : ℕ) :=
  {r : ν → Fin (n + 1) // ∑ c : ν, (r c : ℕ) = n}

private def wordMultiplicities [Fintype α] [Fintype ν] (f : α → ν) :
    WordMultiplicities ν (Fintype.card α) :=
  ⟨fun c => ⟨Fintype.card {i : α // f i = c},
      Nat.lt_succ_of_le (Fintype.card_subtype_le _)⟩, by
    change (∑ c : ν, Fintype.card {i : α // f i = c}) = Fintype.card α
    rw [← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv f)⟩

/-- Grouping weighted words by multiplicities removes the fiber factorials. -/
theorem sum_fiberPermutationWeights [Fintype α] [DecidableEq α] [Fintype ν]
    {R : Type*} [CommSemiring R]
    (w : ν → R) :
    (∑ f : α → ν, ∑ _ : ∀ c, Equiv.Perm {i : α // f i = c}, ∏ i : α, w (f i)) =
      ∑ r : WordMultiplicities ν (Fintype.card α),
        (Fintype.card α).factorial • ∏ c : ν, w c ^ (r.1 c : ℕ) := by
  let D (f : α → ν) := ∀ c, Equiv.Perm {i : α // f i = c}
  let H (x : Sigma D) := wordMultiplicities x.1
  let W (x : Sigma D) := ∏ i : α, w (x.1 i)
  have hW (x : Sigma D) : W x = ∏ c : ν, w c ^ ((H x).1 c : ℕ) := by
    dsimp [W]
    rw [← (Equiv.sigmaFiberEquiv x.1).prod_comp, Fintype.prod_sigma]
    apply Finset.prod_congr rfl
    intro c _
    change (∏ i : {i : α // x.1 i = c}, w (x.1 i.1)) = _
    calc
      _ = ∏ _ : {i : α // x.1 i = c}, w c := by
        apply Finset.prod_congr rfl
        intro i _
        exact congrArg w i.2
      _ = _ := by simp [H, wordMultiplicities]
  have hcard (r : WordMultiplicities ν (Fintype.card α)) :
      Nat.card {x : Sigma D // H x = r} = (Fintype.card α).factorial := by
    let P (f : α → ν) := ∀ c, Fintype.card {i : α // f i = c} = (r.1 c : ℕ)
    have hP (x : Sigma D) : H x = r ↔ P x.1 := by
      constructor
      · intro h c
        exact congrArg (fun s : WordMultiplicities ν (Fintype.card α) => (s.1 c : ℕ)) h
      · intro h
        apply Subtype.ext
        funext c
        exact Fin.ext (h c)
    let E := (Equiv.subtypeEquivRight hP).trans (Equiv.subtypeSigmaEquiv D P)
    exact (Nat.card_congr E).trans (card_fiberPermutations (fun c => (r.1 c : ℕ)) r.2)
  change (∑ f : α → ν, ∑ v : D f, W ⟨f, v⟩) = _
  rw [← Fintype.sum_sigma W, ← Fintype.sum_fiberwise H W]
  apply Finset.sum_congr rfl
  intro r _
  have hval (x : {x : Sigma D // H x = r}) : W x.1 = ∏ c : ν, w c ^ (r.1 c : ℕ) := by
    rw [hW, x.2]
  simp_rw [hval, Finset.sum_const, Finset.card_univ]
  rw [← Nat.card_eq_fintype_card, hcard]

/-- Permutations that pair labels with the same color and opposite signs. -/
def OppositeMatching (f : α → ν × Bool) :=
  {σ : Equiv.Perm α // Function.Involutive σ ∧
    ∀ i, f (σ i) = ((f i).1, !(f i).2)}

private def oppositeOnSigma {f : α → ν × Bool}
    (e : ∀ c, {i : α // f i = (c, false)} ≃ {i : α // f i = (c, true)}) :
    (Σ v : ν × Bool, {i : α // f i = v}) → (Σ v : ν × Bool, {i : α // f i = v})
  | ⟨(c, false), x⟩ => ⟨(c, true), e c x⟩
  | ⟨(c, true), x⟩ => ⟨(c, false), (e c).symm x⟩

private theorem oppositeOnSigma_involutive {f : α → ν × Bool}
    (e : ∀ c, {i : α // f i = (c, false)} ≃ {i : α // f i = (c, true)}) :
    Function.Involutive (oppositeOnSigma e) := by
  rintro ⟨⟨c, b⟩, x⟩
  cases b <;> simp [oppositeOnSigma]

private def pairedFiberEquiv {f : α → ν × Bool} (σ : OppositeMatching f) (c : ν) :
    {i : α // f i = (c, false)} ≃ {i : α // f i = (c, true)} where
  toFun i := ⟨σ.1 i, by rw [σ.2.2, i.2]; rfl⟩
  invFun i := ⟨σ.1 i, by rw [σ.2.2, i.2]; rfl⟩
  left_inv i := Subtype.ext (σ.2.1 i)
  right_inv i := Subtype.ext (σ.2.1 i)

private def matchingOfFiberEquiv {f : α → ν × Bool}
    (e : ∀ c, {i : α // f i = (c, false)} ≃ {i : α // f i = (c, true)}) :
    OppositeMatching f := by
  let E := Equiv.sigmaFiberEquiv f
  let g (i : α) := E (oppositeOnSigma e (E.symm i))
  have hg : Function.Involutive g := by
    intro i
    simp [g, oppositeOnSigma_involutive e (E.symm i)]
  refine ⟨hg.toPerm g, hg, fun i => ?_⟩
  change f (E (oppositeOnSigma e (E.symm i))) = ((f i).1, !(f i).2)
  have hfst (x : Σ v : ν × Bool, {i : α // f i = v}) :
      (oppositeOnSigma e x).1 = (x.1.1, !x.1.2) := by
    obtain ⟨⟨c, b⟩, x⟩ := x
    cases b <;> rfl
  exact (oppositeOnSigma e (E.symm i)).2.2.trans (hfst (E.symm i))

/-- A pairing respecting signed colors is a family of bijections between opposite fibers. -/
def oppositeMatchingEquiv (f : α → ν × Bool) :
    OppositeMatching f ≃ (∀ c, {i : α // f i = (c, false)} ≃ {i : α // f i = (c, true)}) where
  toFun := pairedFiberEquiv
  invFun := matchingOfFiberEquiv
  left_inv σ := by
    apply Subtype.ext
    apply Equiv.ext
    intro i
    have htag (b : Bool) (hb : (f i).2 = b) :
        (Equiv.sigmaFiberEquiv f).symm i = ⟨((f i).1, b), ⟨i, Prod.ext rfl hb⟩⟩ := by
      apply (Equiv.sigmaFiberEquiv f).injective
      simp
    change (Equiv.sigmaFiberEquiv f)
      (oppositeOnSigma (pairedFiberEquiv σ) ((Equiv.sigmaFiberEquiv f).symm i)) = σ.1 i
    cases h : (f i).2 <;> rw [htag _ h] <;> rfl
  right_inv e := by
    funext c
    apply Equiv.ext
    intro i
    apply Subtype.ext
    have htag : (Equiv.sigmaFiberEquiv f).symm i = ⟨(c, false), i⟩ := by
      apply (Equiv.sigmaFiberEquiv f).injective
      simp
    change (Equiv.sigmaFiberEquiv f)
      (oppositeOnSigma e ((Equiv.sigmaFiberEquiv f).symm i)) = (e c i).1
    rw [htag]
    rfl

variable {η : Type*}

/-- The sign at one endpoint determines the sign at the other endpoint. -/
def signedPairWord (e : α × Bool ≃ η) (w : α → ν × Bool) (t : η) : ν × Bool :=
  ((w (e.symm t).1).1, Bool.xor (w (e.symm t).1).2 (e.symm t).2)

@[simp] theorem signedPairWord_chart (e : α × Bool ≃ η) (w : α → ν × Bool) (a : α) (b : Bool) :
    signedPairWord e w (e (a, b)) = ((w a).1, Bool.xor (w a).2 b) := by
  simp [signedPairWord]

/-- Compatible signed words are determined freely on one representative of each pair. -/
def signedPairWordEquiv (e : α × Bool ≃ η) :
    (α → ν × Bool) ≃ {f : η → ν × Bool //
      ∀ a, f (e (a, true)) = ((f (e (a, false))).1, !(f (e (a, false))).2)} where
  toFun w := ⟨signedPairWord e w, by intro a; simp⟩
  invFun f a := f.1 (e (a, false))
  left_inv w := by funext a; simp
  right_inv f := by
    apply Subtype.ext
    funext t
    obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective t
    change signedPairWord e (fun a => f.1 (e (a, false))) (e (a, b)) = f.1 (e (a, b))
    cases b
    · simp
    · rw [f.2 a]
      simp

/-- Each signed fiber of a paired word is the corresponding ordinary fiber
on the set of pairs. -/
def signedPairWordFiberEquiv (e : α × Bool ≃ η) (w : α → ν × Bool) (c : ν) (b : Bool) :
    {t : η // signedPairWord e w t = (c, b)} ≃ {a : α // (w a).1 = c} where
  toFun t := ⟨(e.symm t.1).1, congrArg Prod.fst t.2⟩
  invFun a := ⟨e (a.1, Bool.xor (w a.1).2 b), by
    rw [signedPairWord_chart]
    apply Prod.ext a.2
    cases hb : (w a.1).2 <;> cases b <;> rfl⟩
  left_inv := by
    rintro ⟨t, ht⟩
    apply Subtype.ext
    obtain ⟨⟨a, k⟩, rfl⟩ := e.surjective t
    have hb : Bool.xor (w a).2 k = b :=
      congrArg Prod.snd ((signedPairWord_chart e w a k).symm.trans ht)
    change e ((e.symm (e (a, k))).1, Bool.xor (w (e.symm (e (a, k))).1).2 b) = e (a, k)
    rw [e.symm_apply_apply, ← hb]
    cases ha : (w a).2 <;> cases k <;> rfl
  right_inv a := by
    apply Subtype.ext
    change (e.symm (e (a.1, Bool.xor (w a.1).2 b))).1 = a.1
    simp

/-- After one matching is fixed, the other one amounts to a permutation in
each ordinary frequency fiber. -/
def signedPairWordMatchingEquiv (e : α × Bool ≃ η) (w : α → ν × Bool) :
    OppositeMatching (signedPairWord e w) ≃ (∀ c, Equiv.Perm {a : α // (w a).1 = c}) :=
  (oppositeMatchingEquiv _).trans (Equiv.piCongrRight fun c =>
    Equiv.equivCongr (signedPairWordFiberEquiv e w c false) (signedPairWordFiberEquiv e w c true))

instance [Fintype η] (f : η → ν × Bool) : Fintype (OppositeMatching f) :=
  inferInstanceAs (Fintype (Subtype _))

/-- Fixing the first pairing, the sum over compatible signed frequency words
and their second pairings is the homogeneous mode sum, with the ordering and
sign choices counted by `2^n n!`. -/
theorem sum_matching_signedPairWord [Fintype α] [DecidableEq α] [Fintype ν] [Fintype η]
    {R : Type*} [CommSemiring R] (e : α × Bool ≃ η) (w : ν → R) :
    (∑ f : α → ν × Bool, ∑ _ : OppositeMatching (signedPairWord e f), ∏ i : α, w (f i).1) =
      (2 ^ (Fintype.card α)) • (∑ r : WordMultiplicities ν (Fintype.card α),
        (Fintype.card α).factorial • ∏ c : ν, w c ^ (r.1 c : ℕ)) := by
  let E : (α → ν × Bool) ≃ (α → ν) × (α → Bool) := {
    toFun f := (fun a => (f a).1, fun a => (f a).2)
    invFun f a := (f.1 a, f.2 a)
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let D (f : α → ν) := ∀ c, Equiv.Perm {i : α // f i = c}
  let W (f : α → ν) := ∑ _ : D f, ∏ i : α, w (f i)
  have hterm (f : α → ν × Bool) :
      (∑ _ : OppositeMatching (signedPairWord e f), ∏ i : α, w (f i).1) = W (E f).1 := by
    exact Fintype.sum_equiv (signedPairWordMatchingEquiv e f) _ _ (fun _ => rfl)
  simp_rw [hterm]
  rw [E.sum_comp (fun z => W z.1), Fintype.sum_prod_type_right' (f := fun a (_ : α → Bool) => W a)]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ]
  change (2 ^ (Fintype.card α)) • (∑ f : α → ν, ∑ _ : D f, ∏ i : α, w (f i)) = _
  rw [sum_fiberPermutationWeights]

end

end NemethSeberryShu
end

-- ===== from lean/Conjectures/NemethSeberryShuAlternativePairing.lean =====
section
/-! The pairing contribution to a labeled rook coefficient. -/

open Classical
open scoped BigOperators

namespace NemethSeberryShu

noncomputable section

/-- The permutations whose cycle partitions consist entirely of pairs. -/
def RookPairing (η : Type*) := {σ : Equiv.Perm η // Function.Involutive σ ∧ ∀ i, σ i ≠ i}

instance {η : Type*} [Fintype η] : Fintype (RookPairing η) :=
  inferInstanceAs (Fintype (Subtype _))

/-- The contribution from two fixed-point-free involutions in degree `m`. -/
def pairingRookCoefficient {α : Type*} [Fintype α] [DecidableEq α]
    (B : Matrix α α ℝ) (m : ℕ) : ℝ :=
  (∑ σ : RookPairing (Fin m), ∑ τ : RookPairing (Fin m), rookContraction B σ.1 τ.1) /
    (m.factorial : ℝ)

end

end NemethSeberryShu
end

-- ===== from lean/Conjectures/NemethSeberryShuAlternativePairCoefficient.lean =====
section
/-! The pairing contribution to a labeled rook coefficient. -/

open Finset Classical
open scoped BigOperators ComplexConjugate

namespace NemethSeberryShu

noncomputable section

private theorem rookPairing_cycleType (m r : ℕ) (hr : m = 2 * r) (σ : Equiv.Perm (Fin m)) :
    (Function.Involutive σ ∧ ∀ i, σ i ≠ i) ↔ σ.cycleType = Multiset.replicate r 2 := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  constructor
  · rintro ⟨hσ, hfix⟩
    have hp : σ ^ 2 = 1 := by
      apply Equiv.ext
      intro i
      simpa only [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using hσ i
    have hct := Equiv.Perm.cycleType_of_pow_prime_eq_one hp
    have hs : σ.support = univ := by ext i; simp [hfix]
    have hc : σ.cycleType.card = r := by
      have hsum : 2 * σ.cycleType.card = m := calc
        _ = (Multiset.replicate σ.cycleType.card (2 : ℕ)).sum := by simp [Nat.mul_comm]
        _ = #σ.support := hct ▸ (Equiv.Perm.sum_cycleType σ)
        _ = m := by simp [hs]
      omega
    rwa [hc] at hct
  · intro hct
    have hp : σ ^ 2 = 1 := Equiv.Perm.pow_prime_eq_one_iff.mpr (by
      rw [hct]
      exact fun _ => Multiset.eq_of_mem_replicate)
    have hs : σ.support = univ := by
      apply eq_univ_of_card
      rw [← Equiv.Perm.sum_cycleType, hct, Fintype.card_fin, hr]
      simp [Nat.mul_comm]
    refine ⟨fun i => ?_, fun i => Equiv.Perm.mem_support.mp (hs ▸ mem_univ i)⟩
    simpa only [pow_two, Equiv.Perm.mul_apply, Equiv.Perm.one_apply] using Equiv.congr_fun hp i

/-- Number of pairings multiplied by the choices of ordering and orientation. -/
theorem card_rookPairing_mul (r : ℕ) :
    Fintype.card (RookPairing (Fin (2 * r))) * (2 ^ r * r.factorial) = (2 * r).factorial := by
  let P : Finset (Equiv.Perm (Fin (2 * r))) := univ.filter (fun σ => σ.cycleType = Multiset.replicate r 2)
  have hcard : Fintype.card (RookPairing (Fin (2 * r))) = P.card := by
    let E : RookPairing (Fin (2 * r)) ≃ P := Equiv.subtypeEquivRight fun σ =>
      (rookPairing_cycleType _ _ rfl σ).trans (by simp [P])
    rw [Fintype.card_congr E, Fintype.card_coe]
  have h := Equiv.Perm.card_of_cycleType_mul_eq (Fin (2 * r)) (Multiset.replicate r 2)
  have hr : (Multiset.replicate r (2 : ℕ)).sum = 2 * r := by simp [Nat.mul_comm]
  have hf : (∏ n ∈ (Multiset.replicate r (2 : ℕ)).toFinset,
      ((Multiset.replicate r (2 : ℕ)).count n).factorial) = r.factorial := by
    by_cases hr : r = 0 <;> simp [Multiset.toFinset_replicate, hr]
  have h2 (n : ℕ) (hn : n ∈ Multiset.replicate r (2 : ℕ)) : 2 ≤ n := by
    rw [Multiset.eq_of_mem_replicate hn]
  have hp : 2 * r ≤ 2 * r ∧ ∀ a ∈ Multiset.replicate r 2, 2 ≤ a := ⟨le_rfl, h2⟩
  rw [hcard]
  simpa only [P, hr, hf, Fintype.card_fin, Nat.sub_self, Nat.factorial_zero, one_mul,
    Multiset.prod_replicate, if_pos hp] using h

/-- An odd number of labeled edges has no pairing contribution. -/
theorem pairingRookCoefficient_odd {α : Type*} [Fintype α] [DecidableEq α]
    (B : Matrix α α ℝ) (r : ℕ) : pairingRookCoefficient B (2 * r + 1) = 0 := by
  have H : IsEmpty (RookPairing (Fin (2 * r + 1))) := ⟨fun σ => by
    let e := pairingChart σ.1 σ.2.1 σ.2.2
    have h := Fintype.card_congr e
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin] at h
    omega⟩
  simp [pairingRookCoefficient]

variable {p : ℕ} [Fact p.Prime]

/-- The weight of one pair of opposite Fourier frequencies. -/
def pairFrequencyWeight (S : Finset (ZMod p)) (c : FrequencyPairs p) : ℝ :=
  ‖centeredFourier S c.1.1‖ ^ 2

/-- The complete homogeneous polynomial in the squared frequency moduli. -/
def frequencyPairCoefficient (S : Finset (ZMod p)) (r : ℕ) : ℝ :=
  ∑ m : WordMultiplicities (FrequencyPairs p) r, ∏ c : FrequencyPairs p,
    pairFrequencyWeight S c ^ (m.1 c : ℕ)

variable {η : Type*} [Fintype η] [DecidableEq η]

private def evalFrequencyWord (hp : 2 < p) (f : η → FrequencyPairs p × Bool) (t : η) : ZMod p :=
  (signedFrequencyEquiv hp (f t)).1

private theorem sum_frequency_words_nonzero {R : Type*} [AddCommMonoid R] (hp : 2 < p)
    (F : (η → ZMod p) → R) (hF : ∀ l i, l i = 0 → F l = 0) :
    (∑ l : η → ZMod p, F l) = ∑ w : η → FrequencyPairs p × Bool, F (evalFrequencyWord hp w) := by
  let E : (η → FrequencyPairs p × Bool) ≃ {l : η → ZMod p // ∀ i, l i ≠ 0} :=
    (Equiv.piCongrRight fun _ => signedFrequencyEquiv hp).trans Equiv.subtypePiEquivPi.symm
  rw [show (∑ w : η → FrequencyPairs p × Bool, F (evalFrequencyWord hp w)) =
      ∑ l : {l : η → ZMod p // ∀ i, l i ≠ 0}, F l.1 from E.sum_comp (fun l => F l.1)]
  rw [← sum_subtype (univ.filter fun l : η → ZMod p => ∀ i, l i ≠ 0) (by simp), sum_filter]
  apply sum_congr rfl
  intro l _
  split
  · rfl
  · rename_i h
    obtain ⟨i, hi⟩ : ∃ i, l i = 0 := by simpa [not_forall] using h
    exact hF l i hi

omit [Fintype η] [DecidableEq η] in
private theorem evalFrequencyWord_opposite (hp : 2 < p) (f : η → FrequencyPairs p × Bool)
    (i j : η) : evalFrequencyWord hp f i = -evalFrequencyWord hp f j ↔
      f i = ((f j).1, !(f j).2) := by
  change (signedFrequencyEquiv hp (f i)).1 = -(signedFrequencyEquiv hp ((f j).1, (f j).2)).1 ↔ _
  rw [← signedFrequencyEquiv_true hp (f j).1 (f j).2]
  exact Subtype.ext_iff.symm.trans (signedFrequencyEquiv hp).injective.eq_iff

private theorem sum_ite_subtype {A R : Type*} [Fintype A] [AddCommMonoid R]
    (P : A → Prop) [DecidablePred P] (W : A → R) :
    (∑ a : A, if P a then W a else 0) = ∑ a : Subtype P, W a.1 := by
  rw [← sum_subtype (univ.filter P) (by simp), sum_filter]

private def compatibleWord (f : η → FrequencyPairs p × Bool) (σ : Equiv.Perm η) : Prop :=
  ∀ i, f (σ i) = ((f i).1, !(f i).2)

private def compatibleMatchingEquiv (f : η → FrequencyPairs p × Bool) :
    {τ : RookPairing η // compatibleWord f τ.1} ≃ OppositeMatching f where
  toFun τ := ⟨τ.1.1, τ.1.2.1, τ.2⟩
  invFun τ := ⟨⟨τ.1, τ.2.1, fun i h => by
    have hh := τ.2.2 i
    rw [h] at hh
    have hsign := congrArg Prod.snd hh
    cases hs : (f i).2 <;> simp [hs] at hsign⟩, τ.2.2⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

omit [DecidableEq η] in
private theorem signedPairWord_weight {α : Type*} [Fintype α] (hp : 2 < p)
    (S : Finset (ZMod p)) (e : α × Bool ≃ η) (f : α → FrequencyPairs p × Bool) :
    (∏ t : η, centeredFourier S (evalFrequencyWord hp (signedPairWord e f) t)) =
      ∏ a : α, (pairFrequencyWeight S (f a).1 : ℂ) := by
  rw [← e.prod_comp, Fintype.prod_prod_type]
  apply prod_congr rfl
  intro a _
  rw [Fintype.prod_bool]
  have htrue := signedFrequencyEquiv_true hp (f a).1 false
  simp only [Bool.not_false, signedFrequencyEquiv_false] at htrue
  cases h : (f a).2 <;>
    simp [evalFrequencyWord, h, htrue, centeredFourier_neg, pairFrequencyWeight,
      RCLike.mul_conj, mul_comm]

omit [Fact p.Prime] [Fintype η] [DecidableEq η] in
private theorem compatibleWord_iff {α : Type*} (σ : Equiv.Perm η) (e : α × Bool ≃ η)
    (he : ∀ a b, e (a, !b) = σ (e (a, b))) (f : η → FrequencyPairs p × Bool) :
    compatibleWord f σ ↔
      ∀ a, f (e (a, true)) = ((f (e (a, false))).1, !(f (e (a, false))).2) := by
  constructor
  · intro h a
    exact (congrArg f (he a false)).trans (h (e (a, false)))
  · intro h i
    obtain ⟨⟨a, b⟩, rfl⟩ := e.surjective i
    rw [← he]
    cases b
    · exact h a
    · have hx := congrArg (fun z : FrequencyPairs p × Bool => (z.1, !z.2)) (h a)
      simpa using hx.symm

private theorem sum_rookContraction_pairing_modes (hp : 2 < p)
    (S : Finset (ZMod p)) (hS : S.Nonempty) (r : ℕ) (σ : RookPairing (Fin (2 * r))) :
    (∑ τ : RookPairing (Fin (2 * r)), (rookContraction (centeredCirculant S) σ.1 τ.1 : ℂ)) =
      (2 ^ r * r.factorial) • (frequencyPairCoefficient S r : ℂ) := by
  let ι := Fin (2 * r)
  let _ : DecidableEq ι := inferInstanceAs (DecidableEq (Fin (2 * r)))
  let α := {i : ι // i < σ.1 i}
  let F := FrequencyPairs p
  let e : α × Bool ≃ ι := pairingChart σ.1 σ.2.1 σ.2.2
  let W (f : ι → F × Bool) : ℂ := ∏ i, centeredFourier S (evalFrequencyWord hp f i)
  let X (f : ι → F × Bool) : Prop := compatibleWord f σ.1
  let V (f : ι → F × Bool) : ℂ := ∑ τ : RookPairing ι,
    if compatibleWord f τ.1 then W f else 0
  let E : (α → F × Bool) ≃ {f : ι → F × Bool // X f} :=
    (signedPairWordEquiv e).trans (Equiv.subtypeEquivRight fun f =>
      (compatibleWord_iff σ.1 e (pairingChart_opposite σ.1 σ.2.1 σ.2.2) f).symm)
  have hr : Fintype.card α = r := by
    have h := Fintype.card_congr e
    rw [Fintype.card_prod, Fintype.card_bool] at h
    change Fintype.card α * 2 = Fintype.card (Fin (2 * r)) at h
    rw [Fintype.card_fin] at h
    omega
  have hterm (τ : RookPairing ι) :
      (rookContraction (centeredCirculant S) σ.1 τ.1 : ℂ) =
        ∑ f : ι → F × Bool, if X f ∧ compatibleWord f τ.1 then W f else 0 := by
    rw [rookContraction_pairing_fourier S hS σ.1 τ.1 σ.2.1 τ.2.1 σ.2.2 τ.2.2]
    let T (l : ι → ZMod p) : ℂ :=
      if (∀ i, l (σ.1 i) = -l i) ∧ (∀ i, l (τ.1 i) = -l i) then
        ∏ i, centeredFourier S (l i) else 0
    have hzero (l : ι → ZMod p) (i : ι) (hi : l i = 0) : T l = 0 := by
      unfold T
      split
      · apply prod_eq_zero (mem_univ i)
        simp [hi, centeredFourier]
      · rfl
    calc
      _ = ∑ l : ι → ZMod p, T l := by
        apply sum_congr
        · ext l; simp
        · intro l _
          unfold T
          split_ifs <;> rfl
      _ = ∑ f : ι → F × Bool, T (evalFrequencyWord hp f) :=
        sum_frequency_words_nonzero hp T hzero
      _ = _ := by
        simp only [T, X, compatibleWord, W, evalFrequencyWord_opposite]
        apply sum_congr (by ext g; simp)
        intro f _
        let P := (∀ i : Fin (2 * r), f (σ.1 i) = ((f i).1, !(f i).2)) ∧
          (∀ i : ι, f (τ.1 i) = ((f i).1, !(f i).2))
        let Q := (∀ i : ι, f (σ.1 i) = ((f i).1, !(f i).2)) ∧
          (∀ i : ι, f (τ.1 i) = ((f i).1, !(f i).2))
        by_cases h : P
        · have hP : P := h
          have hQ : Q := h
          simp only [P, Q] at hP hQ
          rw [if_pos hP]
          exact (if_pos hQ).symm
        · have hP : ¬ P := h
          have hQ : ¬ Q := h
          simp only [P, Q] at hP hQ
          rw [if_neg hP]
          exact (if_neg hQ).symm
  have hV (f : α → F × Bool) :
      V (E f).1 = ∑ _ : OppositeMatching (signedPairWord e f),
        ∏ a : α, (pairFrequencyWeight S (f a).1 : ℂ) := by
    change (∑ τ : RookPairing ι, if compatibleWord (signedPairWord e f) τ.1 then
      W (signedPairWord e f) else 0) = _
    rw [sum_ite_subtype]
    exact Fintype.sum_equiv (compatibleMatchingEquiv (signedPairWord e f)) _ _
      (fun _ => signedPairWord_weight hp S e f)
  calc
    _ = ∑ f : ι → F × Bool, ∑ τ : RookPairing ι,
          if X f ∧ compatibleWord f τ.1 then W f else 0 := by
        simp_rw [hterm]
        exact sum_comm
    _ = ∑ f : ι → F × Bool, if X f then V f else 0 := by
        apply sum_congr rfl
        intro f _
        by_cases h : X f <;> simp [h, V]
    _ = ∑ f : {f : ι → F × Bool // X f}, V f.1 := sum_ite_subtype _ _
    _ = ∑ f : α → F × Bool, V (E f).1 := (E.sum_comp fun f => V f.1).symm
    _ = ∑ f : α → F × Bool, ∑ _ : OppositeMatching (signedPairWord e f),
          ∏ a : α, (pairFrequencyWeight S (f a).1 : ℂ) := by
        apply sum_congr rfl
        exact fun f _ => hV f
    _ = _ := by
        refine (sum_matching_signedPairWord e (fun c => (pairFrequencyWeight S c : ℂ))).trans ?_
        rw [hr]
        rw [← smul_sum, smul_smul]
        simp [frequencyPairCoefficient, Complex.ofReal_sum]

/-- Exact even pairing coefficient, expressed as a homogeneous Fourier sum. -/
theorem pairingRookCoefficient_even (hp : 2 < p) (S : Finset (ZMod p)) (hS : S.Nonempty) (r : ℕ) :
    pairingRookCoefficient (centeredCirculant S) (2 * r) = frequencyPairCoefficient S r := by
  apply Complex.ofReal_injective
  simp only [pairingRookCoefficient, Complex.ofReal_div, Complex.ofReal_sum]
  simp_rw [sum_rookContraction_pairing_modes hp S hS r]
  rw [sum_const, card_univ, smul_smul, card_rookPairing_mul]
  have h : (((2 * r).factorial : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero _
  simpa [nsmul_eq_mul, mul_div_cancel_left₀ _ h, mul_comm] using
    (mul_div_cancel_left₀ (frequencyPairCoefficient S r : ℂ) h)

end

end NemethSeberryShu
end

-- ===== from lean/Conjectures/NemethSeberryShuPairingGeometric.lean =====
section
/-! The geometric generating series for frequency-pair multiplicities and its
exact evaluation as the inverse square root of the Gram determinant. -/

open Classical Filter Finset
open scoped BigOperators Matrix

namespace NemethSeberryShu

noncomputable section

variable {ν : Type*} [Fintype ν]

private def multiplicityBoxEmbedding (n : ℕ) : (ν → Fin (n + 1)) ↪ (ν → ℕ) where
  toFun m c := m c
  inj' := by
    intro m m' h
    funext c
    exact Fin.ext (congrFun h c)

private theorem hasSum_geometric_pi (x : ν → ℝ) (hx0 : ∀ c, 0 ≤ x c)
    (hx1 : ∀ c, x c < 1) :
    HasSum (fun m : ν → ℕ => ∏ c, x c ^ m c) (∏ c, (1 - x c)⁻¹) := by
  classical
  let f (m : ν → ℕ) : ℝ := ∏ c, x c ^ m c
  let box (n : ℕ) : Finset (ν → ℕ) := univ.map (multiplicityBoxEmbedding n)
  have hf : ∀ m, 0 ≤ f m := fun m => prod_nonneg fun c _ => pow_nonneg (hx0 c) _
  have hbox : Tendsto box atTop atTop := by
    apply tendsto_atTop_atTop.mpr
    intro u
    refine ⟨u.sup (fun m => univ.sup m), ?_⟩
    intro n hn m hm
    apply Finset.mem_map.mpr
    refine ⟨fun c => ⟨m c, Nat.lt_succ_of_le ?_⟩, mem_univ _, rfl⟩
    exact (le_sup (mem_univ c)).trans ((le_sup hm).trans hn)
  have hboxsum (n : ℕ) :
      (∑ m ∈ box n, f m) = ∏ c : ν, ∑ k ∈ range (n + 1), x c ^ k := by
    unfold box
    rw [sum_map]
    simp_rw [← Fin.sum_univ_eq_sum_range]
    exact (Fintype.prod_sum (fun (c : ν) (i : Fin (n + 1)) => x c ^ (i : ℕ))).symm
  have hlimit : Tendsto (fun n => ∑ m ∈ box n, f m) atTop
      (nhds (∏ c, (1 - x c)⁻¹)) := by
    simp_rw [hboxsum]
    apply tendsto_finsetProd
    intro c _
    exact (hasSum_geometric_of_lt_one (hx0 c) (hx1 c)).tendsto_sum_nat.comp
      (tendsto_atTop_atTop.mpr fun b => ⟨b, fun a h => by omega⟩)
  have hs : Summable f := by
    apply summable_of_sum_le hf (c := ∏ c, (1 - x c)⁻¹)
    intro u
    apply ge_of_tendsto hlimit
    filter_upwards [hbox.eventually_ge_atTop u] with n hn
    exact sum_mono_set_of_nonneg hf hn
  apply hasSum_of_subseq_of_summable (s := box) _ hbox hlimit
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hf _)] using hs

private def multiplicityFiberEquiv (r : ℕ) :
    WordMultiplicities ν r ≃ {m : ν → ℕ // ∑ c, m c = r} where
  toFun m := ⟨fun c => m.1 c, m.2⟩
  invFun m := ⟨fun c => ⟨m.1 c, Nat.lt_succ_of_le (calc
    m.1 c ≤ ∑ d, m.1 d := single_le_sum (fun d _ => Nat.zero_le (m.1 d)) (mem_univ c)
    _ = r := m.2)⟩, m.2⟩
  left_inv _ := Subtype.ext (funext fun _ => Fin.ext rfl)
  right_inv _ := rfl

private def multiplicityTotalEquiv : (Σ r : ℕ, WordMultiplicities ν r) ≃ (ν → ℕ) :=
  (Equiv.sigmaCongrRight multiplicityFiberEquiv).trans
    (Equiv.sigmaFiberEquiv (fun m : ν → ℕ => ∑ c, m c))

/-- Summing all complete homogeneous coefficients in a finite set of
nonnegative weights gives the product of the coordinate geometric series. -/
theorem hasSum_wordMultiplicities_geometric (x : ν → ℝ) (hx0 : ∀ c, 0 ≤ x c)
    (hx1 : ∀ c, x c < 1) :
    HasSum (fun r => ∑ m : WordMultiplicities ν r, ∏ c, x c ^ (m.1 c : ℕ))
      (∏ c, (1 - x c)⁻¹) := by
  classical
  have h := multiplicityTotalEquiv.hasSum_iff.mpr (hasSum_geometric_pi x hx0 hx1)
  exact h.sigma (fun r => hasSum_fintype fun m : WordMultiplicities ν r =>
    ∏ c, x c ^ (m.1 c : ℕ))

variable {p : ℕ} [Fact p.Prime]

/-- Pairing opposite frequencies turns the Gram determinant into a square. -/
theorem centeredCirculant_det_eq_pairing_square (hp : 2 < p) {S : Finset (ZMod p)}
    (hS : S.Nonempty) :
    (1 - (centeredCirculant S)ᵀ * centeredCirculant S).det =
      (∏ c : FrequencyPairs p, (1 - ‖centeredFourier S c.1.1‖ ^ 2)) ^ 2 := by
  classical
  let f (l : ZMod p) := 1 - ‖centeredFourier S l‖ ^ 2
  have hf0 : f 0 = 1 := by simp [f, centeredFourier]
  rw [centeredCirculant_det S hS]
  change (∏ l : ZMod p, f l) = _
  rw [← prod_erase_mul univ f (mem_univ 0), hf0, mul_one]
  rw [prod_subtype (p := fun l : ZMod p => l ≠ 0) (univ.erase 0) (by simp) f,
    ← (signedFrequencyEquiv hp).prod_comp,
    Fintype.prod_prod_type]
  simp only [Fintype.prod_bool, signedFrequencyEquiv_false]
  have htrue (c : FrequencyPairs p) :
      (signedFrequencyEquiv hp (c, true)).1 = -c.1.1 := by
    simpa only [Bool.not_false, signedFrequencyEquiv_false] using
      signedFrequencyEquiv_true hp c false
  have hneg (l : ZMod p) : f (-l) = f l := by
    simp only [f, centeredFourier_neg, Complex.norm_conj]
  calc
    _ = ∏ c : FrequencyPairs p, f c.1.1 * f c.1.1 := by
      apply prod_congr rfl
      intro c _
      exact congrArg (fun y => f y * f c.1.1) (htrue c) |>.trans
        (congrArg (· * f c.1.1) (hneg c.1.1))
    _ = _ := by
      change (∏ c : FrequencyPairs p, f c.1.1 * f c.1.1) =
        (∏ c : FrequencyPairs p, f c.1.1) ^ 2
      rw [Finset.prod_mul_distrib, pow_two]

/-- The product of the coordinate geometric sums is the exponential of the
exact logarithmic determinant correction. -/
theorem pairingGeometricProduct_eq_exp_logDeterminantCorrection (hp : 2 < p)
    {S : Finset (ZMod p)} (hS : S.Nonempty) (hgap : ∀ l, ‖centeredFourier S l‖ < 1) :
    (∏ c : FrequencyPairs p, (1 - ‖centeredFourier S c.1.1‖ ^ 2)⁻¹) =
      Real.exp (logDeterminantCorrection S) := by
  let a : ℝ := ∏ c : FrequencyPairs p, (1 - ‖centeredFourier S c.1.1‖ ^ 2)
  have ha : 0 < a := by
    apply prod_pos
    intro c _
    exact sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) (hgap _) two_ne_zero)
  calc
    _ = a⁻¹ := Finset.prod_inv_distrib (fun c : FrequencyPairs p =>
      1 - ‖centeredFourier S c.1.1‖ ^ 2)
    _ = Real.exp (logDeterminantCorrection S) := ?_
  rw [logDeterminantCorrection,
    centeredCirculant_det_eq_pairing_square hp hS]
  change a⁻¹ = Real.exp (-Real.log (a ^ 2) / 2)
  rw [Real.log_pow]
  push_cast
  rw [show -((2 : ℝ) * Real.log a) / 2 = -Real.log a by ring,
    Real.exp_neg, Real.exp_log ha]

/-- The logarithmic correction is nonnegative under the Fourier gap. -/
theorem one_le_exp_logDeterminantCorrection (hp : 2 < p) {S : Finset (ZMod p)}
    (hS : S.Nonempty) (hgap : ∀ l, ‖centeredFourier S l‖ < 1) :
    1 ≤ Real.exp (logDeterminantCorrection S) := by
  rw [← pairingGeometricProduct_eq_exp_logDeterminantCorrection hp hS hgap]
  apply Finset.one_le_prod
  intro c _
  refine (one_le_inv₀ (sub_pos.mpr ?_)).2 (sub_le_self _ (sq_nonneg _))
  exact pow_lt_one₀ (norm_nonneg _) (hgap _) two_ne_zero

end

end NemethSeberryShu
end

-- ===== from lean/Conjectures/NemethSeberryShuPairingGeometricSeries.lean =====
section
/-! Evaluating the infinite series of pairing contributions. -/

open Finset
open scoped BigOperators

namespace NemethSeberryShu

noncomputable section

variable {p : ℕ} [Fact p.Prime]

/-- The sum of the coefficients over frequency multiplicities is precisely
the inverse square root of the Gram determinant. -/
theorem hasSum_frequencyPairCoefficient (hp : 2 < p) {S : Finset (ZMod p)}
    (hS : S.Nonempty) (hgap : ∀ l, ‖centeredFourier S l‖ < 1) :
    HasSum (frequencyPairCoefficient S) (Real.exp (logDeterminantCorrection S)) := by
  rw [← pairingGeometricProduct_eq_exp_logDeterminantCorrection hp hS hgap]
  exact hasSum_wordMultiplicities_geometric (pairFrequencyWeight S)
    (fun _ => sq_nonneg _) (fun c => pow_lt_one₀ (norm_nonneg _) (hgap c.1.1) two_ne_zero)

/-- The even pairing terms sum to the determinant correction, with odd
pairing terms contributing zero. -/
theorem hasSum_pairingRookCoefficient (hp : 2 < p) {S : Finset (ZMod p)}
    (hS : S.Nonempty) (hgap : ∀ l, ‖centeredFourier S l‖ < 1) :
    HasSum (pairingRookCoefficient (centeredCirculant S))
      (Real.exp (logDeterminantCorrection S)) := by
  let double (r : ℕ) := 2 * r
  have hinj : Function.Injective double := by
    intro a b hab
    change 2 * a = 2 * b at hab
    omega
  have hzero (n : ℕ) (hn : n ∉ Set.range double) :
      pairingRookCoefficient (centeredCirculant S) n = 0 := by
    have hn' : 2 * (n / 2) ≠ n := fun h => hn ⟨n / 2, h⟩
    exact (congrArg (pairingRookCoefficient (centeredCirculant S))
      (show n = 2 * (n / 2) + 1 by omega)).trans
        (pairingRookCoefficient_odd (centeredCirculant S) (n / 2))
  refine (hinj.hasSum_iff (f := pairingRookCoefficient (centeredCirculant S)) hzero).mp ?_
  have heven : pairingRookCoefficient (centeredCirculant S) ∘ double =
      frequencyPairCoefficient S := funext (pairingRookCoefficient_even hp S hS)
  rw [heven]
  exact hasSum_frequencyPairCoefficient hp hS hgap

end

end NemethSeberryShu
end

-- ===== from lean/Conjectures/NemethSeberryShuRookCoefficients.lean =====
section
/-! Finite rook coefficients for real matrices. -/

open Finset
open scoped BigOperators

namespace NemethSeberryShu

noncomputable section

variable {ι : Type*} [DecidableEq ι] [Fintype ι]

/-- The coefficient of degree `m` in the rook polynomial, parametrized by
ordered pairs of injections. The factorial forgets their common ordering. -/
def rookCoefficient (B : Matrix ι ι ℝ) (m : ℕ) : ℝ :=
  (∑ x : Fin m ↪ ι, ∑ y : Fin m ↪ ι, ∏ t, B (x t) (y t)) / (m.factorial : ℝ)

private def partialRook (B : Matrix ι ι ℝ) (s : Finset ι) : ℝ :=
  ∑ x : s ↪ ι, ∏ t : s, B (x t) t

private def permEmbeddingEquiv : Equiv.Perm ι ≃ (ι ↪ ι) where
  toFun σ := σ.toEmbedding
  invFun f := Equiv.ofBijective f ⟨f.injective, Finite.surjective_of_injective f.injective⟩
  left_inv _ := Equiv.ext fun _ => rfl
  right_inv _ := DFunLike.ext _ _ fun _ => rfl

private def permRestrictionEquiv (s : Finset ι) :
    Equiv.Perm ι ≃ Σ f : s ↪ ι, ({i // i ∉ s} ↪ ↥(Set.range f)ᶜ) :=
  permEmbeddingEquiv.trans
    (((Equiv.sumCompl (· ∈ s)).symm.embeddingCongr (Equiv.refl _)).trans
      Equiv.sumEmbeddingEquivSigmaEmbeddingRestricted)

private theorem permRestrictionEquiv_fst (s : Finset ι) (σ : Equiv.Perm ι) (t : s) :
    (permRestrictionEquiv s σ).1 t = σ t := rfl

private theorem card_permRestrictionComplement (s : Finset ι) (f : s ↪ ι) :
    Fintype.card ({i // i ∉ s} ↪ ↥(Set.range f)ᶜ) =
      (Fintype.card ι - s.card).factorial := by
  classical
  have hs : Fintype.card {i // i ∉ s} = Fintype.card ι - s.card := by
    rw [← Fintype.card_coe s]
    exact Fintype.card_compl_set (s : Set ι)
  have hf : Fintype.card ↥(Set.range f)ᶜ = Fintype.card ι - s.card := by
    rw [Fintype.card_compl_set, Fintype.card_range, Fintype.card_coe]
  rw [Fintype.card_embedding_eq, hs, hf, Nat.descFactorial_self]

private theorem sum_perm_eq_factorial_mul_partialRook (B : Matrix ι ι ℝ) (s : Finset ι) :
    (∑ σ : Equiv.Perm ι, ∏ t ∈ s, B (σ t) t) =
      ((Fintype.card ι - s.card).factorial : ℝ) * partialRook B s := by
  classical
  calc
    _ = ∑ p : (Σ f : s ↪ ι, {i // i ∉ s} ↪ ↥(Set.range f)ᶜ),
          ∏ t : s, B (p.1 t) t := by
      apply Fintype.sum_equiv (permRestrictionEquiv s)
      intro σ
      rw [Finset.prod_subtype (F := inferInstanceAs (Fintype s))
        s (fun _ => Iff.rfl) (fun t => B (σ t) t)]
      simp only [permRestrictionEquiv_fst]
    _ = _ := by
      rw [Fintype.sum_sigma, partialRook, mul_sum]
      simp only [sum_const, card_univ, nsmul_eq_mul, card_permRestrictionComplement]

omit [DecidableEq ι] [Fintype ι] in
private theorem finsetEquiv_heq {m : ℕ} {s t : Finset ι} (h : s = t)
    {e : Fin m ≃ s} {f : Fin m ≃ t} (happly : ∀ k, (e k : ι) = f k) : HEq e f := by
  subst t
  exact heq_of_eq (Equiv.ext fun k => Subtype.ext (happly k))

private def embeddingFinEquiv (m : ℕ) :
    (Fin m ↪ ι) ≃ Σ s : {s : Finset ι // s.card = m}, Fin m ≃ ↥s.val where
  toFun f :=
    let s := univ.map f
    let e : Fin m ≃ s := Equiv.ofBijective
      (fun t => ⟨f t, mem_map.mpr ⟨t, mem_univ _, rfl⟩⟩)
      ⟨fun x y h => f.injective (congrArg Subtype.val h), by
        rintro ⟨i, hi⟩
        obtain ⟨t, _, rfl⟩ := mem_map.mp hi
        exact ⟨t, rfl⟩⟩
    ⟨⟨s, by simp [s]⟩, e⟩
  invFun p := p.2.toEmbedding.trans (Function.Embedding.subtype (· ∈ p.1.val))
  left_inv f := DFunLike.ext _ _ fun _ => rfl
  right_inv := by
    rintro ⟨⟨s, hs⟩, e⟩
    have h : univ.map (e.toEmbedding.trans (Function.Embedding.subtype (· ∈ s))) = s := by
      ext i
      constructor
      · rintro hi
        obtain ⟨t, _, rfl⟩ := mem_map.mp hi
        exact (e t).property
      · intro hi
        exact mem_map.mpr ⟨e.symm ⟨i, hi⟩, mem_univ _, by simp⟩
    have hs' : (⟨univ.map (e.toEmbedding.trans (Function.Embedding.subtype (· ∈ s))),
          by simp⟩ : {s : Finset ι // s.card = m}) = ⟨s, hs⟩ := Subtype.ext h
    apply Sigma.ext hs'
    exact finsetEquiv_heq h (fun _ => rfl)

omit [DecidableEq ι] [Fintype ι] in
private theorem embeddingFinEquiv_apply (m : ℕ) (f : Fin m ↪ ι) (t : Fin m) :
    ((embeddingFinEquiv m f).2 t : ι) = f t := rfl

private theorem sum_embedding_eq_factorial_mul_partialRook (B : Matrix ι ι ℝ) (m : ℕ) :
    (∑ y : Fin m ↪ ι, ∑ x : Fin m ↪ ι, ∏ t, B (x t) (y t)) =
      (m.factorial : ℝ) * ∑ s : {s : Finset ι // s.card = m}, partialRook B s.val := by
  classical
  calc
    _ = ∑ p : (Σ s : {s : Finset ι // s.card = m}, Fin m ≃ ↥s.val), partialRook B p.1.val := by
      apply Fintype.sum_equiv (embeddingFinEquiv m)
      intro y
      let e := (embeddingFinEquiv m y).2
      apply Fintype.sum_equiv (e.embeddingCongr (Equiv.refl ι))
      intro x
      change (∏ t : Fin m, B (x t) (y t)) =
        ∏ t : ↥(embeddingFinEquiv m y).1.val, B (x (e.symm t)) t
      apply Fintype.prod_equiv e
      intro t
      simp only [Equiv.symm_apply_apply]
      rw [embeddingFinEquiv_apply m y]
    _ = _ := by
      rw [Fintype.sum_sigma, mul_sum]
      apply sum_congr rfl
      rintro ⟨s, hs⟩ -
      simp only [sum_const, card_univ, nsmul_eq_mul]
      rw [Fintype.card_equiv (s.equivFinOfCardEq hs).symm, Fintype.card_fin]

private theorem rookCoefficient_eq_sum_partialRook (B : Matrix ι ι ℝ) (m : ℕ) :
    rookCoefficient B m = ∑ s : {s : Finset ι // s.card = m}, partialRook B s.val := by
  unfold rookCoefficient
  rw [sum_comm, sum_embedding_eq_factorial_mul_partialRook, mul_comm, mul_div_cancel_right₀]
  positivity

private theorem sum_by_card (B : Matrix ι ι ℝ) (w : ℕ → ℝ) :
    (∑ s : Finset ι, w s.card * partialRook B s) =
      ∑ m ∈ range (Fintype.card ι + 1), w m * rookCoefficient B m := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := Finset.card)
    (t := range (Fintype.card ι + 1))
    (fun s _ => mem_range.mpr (Nat.lt_succ_of_le (card_le_univ s)))]
  apply sum_congr rfl
  intro m _
  rw [Finset.sum_subtype (p := fun s : Finset ι => s.card = m) _ (fun s => by simp),
    rookCoefficient_eq_sum_partialRook, mul_sum]
  apply sum_congr rfl
  intro s _
  rw [s.property]

/-- The rook polynomial expressed as a sum in its degree. -/
theorem permanentExpansion_eq_sum_rookCoefficient (B : Matrix ι ι ℝ) (z : ℝ) :
    permanentExpansion B z =
      ∑ m ∈ range (Fintype.card ι + 1), z ^ m * rookCoefficient B m := by
  have h (s : Finset ι) :
      partialPermanentSum B s / ((Fintype.card ι - s.card).factorial : ℝ) = partialRook B s := by
    rw [partialPermanentSum, sum_perm_eq_factorial_mul_partialRook, mul_comm, mul_div_cancel_right₀]
    positivity
  simp_rw [permanentExpansion, h]
  exact sum_by_card B (z ^ ·)

omit [DecidableEq ι] in
private theorem sum_abs_prod_embedding_le (B : Matrix ι ι ℝ) (m : ℕ) (x : Fin m ↪ ι)
    {ε : ℝ} (hrow : ∀ i, ∑ j, |B i j| ≤ ε) :
    (∑ y : Fin m ↪ ι, ∏ t, |B (x t) (y t)|) ≤ ε ^ m := by
  classical
  let e : (Fin m ↪ ι) ↪ (Fin m → ι) := ⟨fun y => y, DFunLike.coe_injective⟩
  have hmap := Finset.sum_map univ e (fun y => ∏ t, |B (x t) (y t)|)
  change (∑ y ∈ univ.map e, ∏ t, |B (x t) (y t)|) =
    (∑ y : Fin m ↪ ι, ∏ t, |B (x t) (y t)|) at hmap
  rw [← hmap]
  calc
    _ ≤ ∑ y : Fin m → ι, ∏ t, |B (x t) (y t)| := by
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intro y _ _
      positivity
    _ = ∏ t, ∑ j, |B (x t) j| := (Fintype.prod_sum (fun (t : Fin m) (j : ι) => |B (x t) j|)).symm
    _ ≤ ε ^ m := by
      have hconst : (∏ _ : Fin m, ε) = ε ^ m := by simp
      rw [← hconst]
      apply prod_le_prod (fun t _ => sum_nonneg (fun j _ => abs_nonneg _))
      intro t _
      exact hrow (x t)

omit [DecidableEq ι] in
/-- A uniform bound on the absolute row sums bounds each rook coefficient. -/
theorem abs_rookCoefficient_le (B : Matrix ι ι ℝ) (m : ℕ) {ε : ℝ}
    (hrow : ∀ i, ∑ j, |B i j| ≤ ε) :
    |rookCoefficient B m| ≤ ((Fintype.card ι).choose m : ℝ) * ε ^ m := by
  classical
  unfold rookCoefficient
  have hm : 0 < (m.factorial : ℝ) := by positivity
  rw [abs_div, abs_of_pos hm, div_le_iff₀ hm]
  calc
    _ ≤ ∑ x : Fin m ↪ ι, ∑ y : Fin m ↪ ι, ∏ t, |B (x t) (y t)| := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      apply sum_le_sum
      intro x _
      simpa only [Finset.abs_prod] using
        abs_sum_le_sum_abs (fun y : Fin m ↪ ι => ∏ t, B (x t) (y t)) univ
    _ ≤ ∑ _ : Fin m ↪ ι, ε ^ m := by
      exact sum_le_sum fun x _ => sum_abs_prod_embedding_le B m x hrow
    _ = _ := by
      simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_embedding_eq,
        Fintype.card_fin, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
      ring

/-- The normalized permanent of a constant matrix plus a perturbation, expanded
in the rook coefficients of the perturbation. -/
theorem normalized_permanent_eq_sum_rookCoefficient (B : Matrix ι ι ℝ)
    (hn : 0 < Fintype.card ι) :
    let n := Fintype.card ι
    (n : ℝ) ^ n * (B + Matrix.of (fun _ _ => (n : ℝ)⁻¹)).permanent / (n.factorial : ℝ) =
      ∑ m ∈ range (n + 1),
        ((n : ℝ) ^ m * ((n - m).factorial : ℝ) / (n.factorial : ℝ)) * rookCoefficient B m := by
  let n := Fintype.card ι
  change (n : ℝ) ^ n * _ / _ = _
  rw [permanent_add_constant, mul_sum, Finset.sum_div]
  rw [← sum_by_card B (fun m => (n : ℝ) ^ m * ((n - m).factorial : ℝ) / (n.factorial : ℝ))]
  apply sum_congr rfl
  intro s _
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hpower : (n : ℝ) ^ n * ((n : ℝ)⁻¹) ^ (n - s.card) = (n : ℝ) ^ s.card := by
    have hsplit : (n : ℝ) ^ n = (n : ℝ) ^ (n - s.card) * (n : ℝ) ^ s.card := by
      rw [← pow_add, Nat.sub_add_cancel (card_le_univ s)]
    rw [hsplit, inv_pow]
    field_simp
  rw [partialPermanentSum, sum_perm_eq_factorial_mul_partialRook, ← mul_assoc, hpower]
  ring

/-- Summation over injections can be expressed by an indicator on the full
function space. -/
theorem sum_embedding_eq_sum_ite_injective {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (f : (α → β) → ℝ) :
    (∑ x : α ↪ β, f x) = ∑ x : α → β, if Function.Injective x then f x else 0 := by
  classical
  rw [← sum_filter]
  exact (Fintype.sum_equiv (Equiv.subtypeInjectiveEquivEmbedding α β).symm
      _ (fun x => f x.val) (fun _ => rfl)).trans
    (sum_subtype (p := Function.Injective) _ (fun x => by simp) f).symm

/-- Each rook coefficient is a sum over functions with the two injectivity
indicators inside the summand. -/
theorem rookCoefficient_eq_sum_ite_injective (B : Matrix ι ι ℝ) (m : ℕ) :
    rookCoefficient B m =
      (∑ x : Fin m → ι, ∑ y : Fin m → ι,
        if Function.Injective x ∧ Function.Injective y then ∏ t, B (x t) (y t) else 0) /
          (m.factorial : ℝ) := by
  classical
  unfold rookCoefficient
  congr 1
  rw [sum_embedding_eq_sum_ite_injective (fun x => ∑ y : Fin m ↪ ι, ∏ t, B (x t) (y t))]
  apply sum_congr rfl
  intro x _
  split_ifs with hx
  · rw [sum_embedding_eq_sum_ite_injective (fun y => ∏ t, B (x t) (y t))]
    apply sum_congr rfl
    intro y _
    simp [hx]
  · simp [hx]

omit [DecidableEq ι] in
/-- The degree weights in the normalized permanent cancel the binomial
coefficient in the absolute rook bound. -/
theorem abs_normalized_rookCoefficient_le (B : Matrix ι ι ℝ) {m : ℕ}
    (hm : m ≤ Fintype.card ι) {ε : ℝ} (hrow : ∀ i, ∑ j, |B i j| ≤ ε) :
    let n := Fintype.card ι
    |((n : ℝ) ^ m * ((n - m).factorial : ℝ) / (n.factorial : ℝ)) * rookCoefficient B m| ≤
      ((n : ℝ) * ε) ^ m / (m.factorial : ℝ) := by
  let n := Fintype.card ι
  change |((n : ℝ) ^ m * ((n - m).factorial : ℝ) / (n.factorial : ℝ)) * _| ≤ _
  rw [abs_mul, abs_of_nonneg (by positivity :
    0 ≤ (n : ℝ) ^ m * ((n - m).factorial : ℝ) / (n.factorial : ℝ))]
  refine (mul_le_mul_of_nonneg_left (abs_rookCoefficient_le B m hrow) (by positivity)).trans_eq ?_
  have hchoose : (n.choose m : ℝ) * (m.factorial : ℝ) * ((n - m).factorial : ℝ) =
      (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hm
  rw [mul_pow]
  field_simp
  linear_combination ((n : ℝ) ^ m * ε ^ m) * hchoose

private theorem pow_div_factorial_le_of_four_mul_le {a q : ℝ} {m : ℕ}
    (ha : 0 ≤ a) (hm : 0 < m) (hsmall : 4 * a ≤ q * (m : ℝ)) :
    a ^ m / (m.factorial : ℝ) ≤ q ^ m := by
  have hmR : 0 < (m : ℝ) := by exact_mod_cast hm
  have hexp : Real.exp 1 ≤ 4 := by
    have h := Real.exp_bound_div_one_sub_of_interval
      (show 0 ≤ (1 / 2 : ℝ) by norm_num) (show (1 / 2 : ℝ) < 1 by norm_num)
    norm_num at h
    rw [show (1 : ℝ) = 1 / 2 + 1 / 2 by norm_num, Real.exp_add]
    nlinarith [Real.exp_pos (1 / 2)]
  have hseries : (m : ℝ) ^ m / (m.factorial : ℝ) ≤ (4 : ℝ) ^ m := by
    refine (Real.pow_div_factorial_le_exp _ hmR.le m).trans ?_
    simpa only [← Real.exp_nat_mul, mul_one] using
      (pow_le_pow_left₀ (Real.exp_nonneg 1) hexp m)
  calc
    _ = (a / (m : ℝ)) ^ m * ((m : ℝ) ^ m / (m.factorial : ℝ)) := by
      rw [div_pow]
      field_simp
    _ ≤ (a / (m : ℝ)) ^ m * (4 : ℝ) ^ m :=
      mul_le_mul_of_nonneg_left hseries (by positivity)
    _ = (4 * a / (m : ℝ)) ^ m := by rw [← mul_pow]; ring
    _ ≤ q ^ m := pow_le_pow_left₀ (by positivity) ((div_le_iff₀ hmR).mpr hsmall) m

omit [DecidableEq ι] in
/-- Above degree `n / 64`, a sufficiently small absolute row sum gives
a geometric majorant for the normalized rook terms. -/
theorem abs_normalized_rookCoefficient_le_geometric (B : Matrix ι ι ℝ) {m : ℕ}
    (hm : m ≤ Fintype.card ι) (hlarge : Fintype.card ι / 64 < m)
    (hrow : ∀ i, ∑ j, |B i j| ≤ 1 / 4096) :
    let n := Fintype.card ι
    |((n : ℝ) ^ m * ((n - m).factorial : ℝ) / (n.factorial : ℝ)) * rookCoefficient B m| ≤
      (1 / 16 : ℝ) ^ m := by
  refine (abs_normalized_rookCoefficient_le B hm hrow).trans ?_
  have hlarge' : Fintype.card ι < m * 64 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 64)).mp hlarge
  have hlargeR : (Fintype.card ι : ℝ) < (m : ℝ) * 64 := by exact_mod_cast hlarge'
  apply pow_div_factorial_le_of_four_mul_le (by positivity) (by omega)
  linarith

private theorem sum_Ioc_half_pow_le (L n : ℕ) :
    (∑ m ∈ Ioc L n, (1 / 2 : ℝ) ^ m) ≤ 1 / ((L : ℝ) + 1) := by
  have hIoc : Ioc L n = Ico (L + 1) (n + 1) := by
    ext m
    simp only [mem_Ioc, mem_Ico]
    omega
  have hpow : (L : ℝ) + 1 ≤ (2 : ℝ) ^ L := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := L))
  rw [hIoc, sum_Ico_eq_sum_range]
  simp_rw [pow_add (1 / 2 : ℝ) (L + 1), ← mul_sum]
  calc
    _ ≤ (1 / 2 : ℝ) ^ (L + 1) * 2 :=
      mul_le_mul_of_nonneg_left (sum_geometric_two_le _) (by positivity)
    _ = 1 / (2 : ℝ) ^ L := by rw [pow_succ, div_pow]; ring
    _ ≤ _ := one_div_le_one_div_of_le (by positivity) hpow

omit [DecidableEq ι] in
/-- The sum of the high-degree absolute normalized rook terms is at most
`64 / n` when the absolute row sums are bounded by `1 / 4096`. -/
theorem normalized_rook_tail_le (B : Matrix ι ι ℝ) (hn : 0 < Fintype.card ι)
    (hrow : ∀ i, ∑ j, |B i j| ≤ 1 / 4096) :
    let n := Fintype.card ι
    (∑ m ∈ Ioc (n / 64) n,
        |((n : ℝ) ^ m * ((n - m).factorial : ℝ) / (n.factorial : ℝ)) * rookCoefficient B m|) ≤
      64 / (n : ℝ) := by
  let n := Fintype.card ι
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hcut : n < (n / 64 + 1) * 64 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 64)).mp (Nat.lt_succ_self _)
  have hcutR : (n : ℝ) < ((n / 64 : ℕ) + 1 : ℝ) * 64 := by exact_mod_cast hcut
  calc
    _ ≤ ∑ m ∈ Ioc (n / 64) n, (1 / 2 : ℝ) ^ m := by
      apply sum_le_sum
      intro m hm
      obtain ⟨hlarge, hupper⟩ := mem_Ioc.mp hm
      exact (abs_normalized_rookCoefficient_le_geometric B hupper hlarge hrow).trans
        (pow_le_pow_left₀ (by norm_num) (by norm_num) m)
    _ ≤ 1 / ((n / 64 : ℕ) + 1 : ℝ) := sum_Ioc_half_pow_le (n / 64) n
    _ ≤ _ := (div_le_div_iff₀ (by positivity) hnR).mpr (by linarith)

end

end NemethSeberryShu
end

-- ===== from lean/Conjectures/NemethSeberryShuRookContractionBound.lean =====
section
/-! An absolute estimate for the paired-permutation rook contractions. -/

open Finset
open scoped Matrix

namespace NemethSeberryShu

noncomputable section

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

omit [DecidableEq ι] [DecidableEq α] in
/-- Summing the column-block variables uses one row sum per block.
The other positions contribute a pointwise entry bound. -/
private theorem abs_blockContraction_le
    {β γ : Type*} [Fintype β] [DecidableEq β] [Fintype γ] [DecidableEq γ]
    (B : Matrix α α ℝ) (p : ι → β) (q : ι → γ)
    (hq : Function.Surjective q) (hn : 0 < Fintype.card α)
    (hcard : Fintype.card β + Fintype.card γ ≤ Fintype.card ι)
    {ε : ℝ}
    (hB : ∀ i j, |B i j| ≤ (Fintype.card α : ℝ)⁻¹)
    (hrow : ∀ i, ∑ j, |B i j| ≤ ε) :
    |∑ x : β → α, ∑ y : γ → α, ∏ t, B (x (p t)) (y (q t))| ≤
      ε ^ Fintype.card γ /
        (Fintype.card α : ℝ) ^ (Fintype.card ι - (Fintype.card β + Fintype.card γ)) := by
  classical
  let n : ℝ := Fintype.card α
  have hn' : 0 < n := by simpa [n] using hn
  obtain ⟨r, hr⟩ := hq.hasRightInverse
  let s : Finset ι := univ.image r
  have hs : s ⊆ univ := subset_univ _
  have hscard : s.card = Fintype.card γ := by
    simp [s, card_image_of_injective _ hr.injective]
  have hrest : (univ \ s).card = Fintype.card ι - Fintype.card γ := by
    rw [card_sdiff_of_subset hs, card_univ, hscard]
  have hterm (x : β → α) (y : γ → α) :
      |∏ t, B (x (p t)) (y (q t))| ≤
        (n⁻¹ ^ (Fintype.card ι - Fintype.card γ)) *
          ∏ a, |B (x (p (r a))) (y a)| := by
    rw [Finset.abs_prod, ← prod_sdiff hs]
    have hpivot :
        (∏ t ∈ s, |B (x (p t)) (y (q t))|) = ∏ a, |B (x (p (r a))) (y a)| := by
      rw [show s = univ.image r from rfl, prod_image hr.injective.injOn]
      simp only [show ∀ a, q (r a) = a from hr]
    rw [hpivot]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [← hrest, ← prod_const]
    exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun _ _ => hB _ _)
  have hinner (x : β → α) :
      |∑ y : γ → α, ∏ t, B (x (p t)) (y (q t))| ≤
        n⁻¹ ^ (Fintype.card ι - Fintype.card γ) * ε ^ Fintype.card γ := by
    calc
      _ ≤ ∑ y : γ → α, |∏ t, B (x (p t)) (y (q t))| :=
        abs_sum_le_sum_abs _ _
      _ ≤ ∑ y : γ → α, n⁻¹ ^ (Fintype.card ι - Fintype.card γ) *
            ∏ a, |B (x (p (r a))) (y a)| := sum_le_sum fun y _ => hterm x y
      _ = n⁻¹ ^ (Fintype.card ι - Fintype.card γ) *
            ∏ a, ∑ j, |B (x (p (r a))) j| := by
        rw [← mul_sum, ← Fintype.prod_sum (fun a j => |B (x (p (r a))) j|)]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← card_univ, ← prod_const]
        exact Finset.prod_le_prod (fun _ _ => by positivity) (fun _ _ => hrow _)
  calc
    _ ≤ ∑ x : β → α, |∑ y : γ → α, ∏ t, B (x (p t)) (y (q t))| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : β → α, n⁻¹ ^ (Fintype.card ι - Fintype.card γ) * ε ^ Fintype.card γ :=
      sum_le_sum fun x _ => hinner x
    _ = _ := by
      have hsub : Fintype.card ι - Fintype.card γ =
          Fintype.card β + (Fintype.card ι - (Fintype.card β + Fintype.card γ)) := by
        omega
      simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_fun,
        Nat.cast_pow, ← show n = (Fintype.card α : ℝ) from rfl, hsub, pow_add, inv_pow]
      rw [div_eq_mul_inv]
      calc
        _ = (n ^ Fintype.card β * (n ^ Fintype.card β)⁻¹) *
              (ε ^ Fintype.card γ *
                (n ^ (Fintype.card ι - (Fintype.card β + Fintype.card γ)))⁻¹) := by ring
        _ = _ := by rw [mul_inv_cancel₀ (pow_ne_zero _ hn'.ne'), one_mul]

private noncomputable def rookCycleBlock (σ : Equiv.Perm ι) (hσ : ∀ t, σ t ≠ t)
    (t : ι) : σ.cycleFactorsFinset := by
  classical
  exact ⟨σ.cycleOf t, Equiv.Perm.cycleOf_mem_cycleFactorsFinset_iff.mpr
    (Equiv.Perm.mem_support.mpr (hσ t))⟩

private theorem rookCycleBlock_surjective (σ : Equiv.Perm ι) (hσ : ∀ t, σ t ≠ t) :
    Function.Surjective (rookCycleBlock σ hσ) := by
  classical
  intro c
  obtain ⟨t, ht⟩ := (Equiv.Perm.mem_cycleFactorsFinset_iff.mp c.property).1.nonempty_support
  exact ⟨t, Subtype.ext ((σ.eq_cycleOf_of_mem_cycleFactorsFinset_iff _ c.property t).2 ht).symm⟩

private noncomputable def rookCycleAssignmentEquiv (σ : Equiv.Perm ι) (hσ : ∀ t, σ t ≠ t) :
    (σ.cycleFactorsFinset → α) ≃ {x : ι → α // ∀ t, x (σ t) = x t} := by
  classical
  let r := (rookCycleBlock_surjective σ hσ).hasRightInverse.choose
  have hr : Function.RightInverse r (rookCycleBlock σ hσ) :=
    (rookCycleBlock_surjective σ hσ).hasRightInverse.choose_spec
  refine
    { toFun := fun a => ⟨fun t => a (rookCycleBlock σ hσ t), ?_⟩
      invFun := fun x c => x.val (r c)
      left_inv := fun a => funext fun c => congrArg a (hr c)
      right_inv := ?_ }
  · intro t
    apply congrArg a
    exact Subtype.ext (Equiv.Perm.cycleOf_self_apply σ t)
  · intro x
    apply Subtype.ext
    funext t
    have hr' : σ.cycleOf (r (rookCycleBlock σ hσ t)) = σ.cycleOf t :=
      congrArg Subtype.val (hr (rookCycleBlock σ hσ t))
    obtain ⟨k, hk⟩ :=
      ((Equiv.Perm.sameCycle_iff_cycleOf_eq_of_mem_support
        (Equiv.Perm.mem_support.mpr (hσ (r (rookCycleBlock σ hσ t))))
        (Equiv.Perm.mem_support.mpr (hσ t))).2 hr').exists_nat_pow_eq
    have hinv (k : ℕ) (u : ι) : x.val ((σ ^ k) u) = x.val u := by
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, x.property, ih]
    change x.val (r (rookCycleBlock σ hσ t)) = x.val t
    calc
      _ = x.val ((σ ^ k) (r (rookCycleBlock σ hσ t))) := (hinv k _).symm
      _ = _ := congrArg x.val hk

private theorem rookContraction_eq_blockContraction (B : Matrix α α ℝ) (σ τ : Equiv.Perm ι)
    (hσ : ∀ t, σ t ≠ t) (hτ : ∀ t, τ t ≠ t) :
    rookContraction B σ τ =
      ∑ x : σ.cycleFactorsFinset → α, ∑ y : τ.cycleFactorsFinset → α,
        ∏ t, B (x (rookCycleBlock σ hσ t)) (y (rookCycleBlock τ hτ t)) := by
  classical
  unfold rookContraction
  have hsplit (x : ι → α) :
      (∑ y : ι → α, if (∀ t, x (σ t) = x t) ∧ (∀ t, y (τ t) = y t) then
          ∏ t, B (x t) (y t) else 0) =
        if ∀ t, x (σ t) = x t then
          ∑ y : ι → α, if ∀ t, y (τ t) = y t then ∏ t, B (x t) (y t) else 0
        else 0 := by
    by_cases hx : ∀ t, x (σ t) = x t <;> simp [hx]
  simp_rw [hsplit, ← sum_filter, ← sum_subtype_eq_sum_filter, subtype_univ]
  rw [← (rookCycleAssignmentEquiv (α := α) σ hσ).sum_comp]
  apply sum_congr rfl
  intro x _
  rw [← (rookCycleAssignmentEquiv (α := α) τ hτ).sum_comp]
  rfl

/-- For fixed-point-free permutations, row and column absolute-sum bounds
give the estimate determined by the total number of cycles. -/
theorem abs_rookContraction_le (B : Matrix α α ℝ) (σ τ : Equiv.Perm ι)
    (hσ : ∀ t, σ t ≠ t) (hτ : ∀ t, τ t ≠ t) (hn : 0 < Fintype.card α)
    {η : ℝ} (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1)
    (hB : ∀ i j, |B i j| ≤ (Fintype.card α : ℝ)⁻¹)
    (hrow : ∀ i, ∑ j, |B i j| ≤ η ^ 2)
    (hcol : ∀ j, ∑ i, |B i j| ≤ η ^ 2) :
    |rookContraction B σ τ| ≤
      η ^ (σ.cycleType.card + τ.cycleType.card) /
        (Fintype.card α : ℝ) ^ (Fintype.card ι - (σ.cycleType.card + τ.cycleType.card)) := by
  classical
  have hc (π : Equiv.Perm ι) : Fintype.card π.cycleFactorsFinset = π.cycleType.card := by
    simp [Equiv.Perm.cycleType_def]
  have htwo (π : Equiv.Perm ι) : 2 * π.cycleType.card ≤ Fintype.card ι := by
    have h : π.cycleType.card • (2 : ℕ) ≤ π.cycleType.sum :=
      Multiset.card_nsmul_le_sum fun _ h => Equiv.Perm.two_le_of_mem_cycleType h
    simpa [nsmul_eq_mul, mul_comm] using h.trans π.sum_cycleType_le
  have hcard : Fintype.card σ.cycleFactorsFinset + Fintype.card τ.cycleFactorsFinset ≤
      Fintype.card ι := by
    simp only [hc]
    have hσ' := htwo σ
    have hτ' := htwo τ
    omega
  have hy := abs_blockContraction_le B (rookCycleBlock σ hσ) (rookCycleBlock τ hτ)
    (rookCycleBlock_surjective τ hτ) hn hcard hB hrow
  have hx := abs_blockContraction_le Bᵀ (rookCycleBlock τ hτ) (rookCycleBlock σ hσ)
    (rookCycleBlock_surjective σ hσ) hn (by omega) (fun i j => hB j i) hcol
  simp only [hc] at hy hx
  simp only [Matrix.transpose_apply] at hx
  rw [sum_comm, add_comm τ.cycleType.card σ.cycleType.card] at hx
  rw [rookContraction_eq_blockContraction B σ τ hσ hτ]
  rcases le_total σ.cycleType.card τ.cycleType.card with h | h
  · refine hy.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hη₀ hη₁ (by omega)
  · refine hx.trans (div_le_div_of_nonneg_right ?_ (by positivity))
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hη₀ hη₁ (by omega)

end

end NemethSeberryShu
end

-- ===== from lean/Conjectures/NemethSeberryShuRookCycleCount.lean =====
section
/-! Counting derangements by the number of cycles for the rook expansion. -/

open Finset

namespace NemethSeberryShu

noncomputable section

/-- The permutations of `m` labels with full support and exactly `a` cycles. -/
def rookDerangementsByCycles (m a : ℕ) : Finset (Equiv.Perm (Fin m)) :=
  univ.filter fun σ => σ.support = univ ∧ σ.cycleType.card = a

@[simp]
theorem mem_rookDerangementsByCycles {m a : ℕ} {σ : Equiv.Perm (Fin m)} :
    σ ∈ rookDerangementsByCycles m a ↔ (∀ i, σ i ≠ i) ∧ σ.cycleType.card = a := by
  simp [rookDerangementsByCycles, Finset.eq_univ_iff_forall, Equiv.Perm.mem_support]

theorem rookDerangementsByCycles_cycles_le {m a : ℕ} {σ : Equiv.Perm (Fin m)}
    (hσ : σ ∈ rookDerangementsByCycles m a) : a ≤ m / 2 := by
  obtain ⟨hs, hc⟩ := (mem_filter.mp hσ).2
  have hsum : σ.cycleType.sum = m := by
    rw [Equiv.Perm.sum_cycleType, hs, card_univ, Fintype.card_fin]
  have htwo : σ.cycleType.card • (2 : ℕ) ≤ σ.cycleType.sum :=
    Multiset.card_nsmul_le_sum fun _ h => Equiv.Perm.two_le_of_mem_cycleType h
  simp only [nsmul_eq_mul, Nat.cast_id, hc, hsum] at htwo
  omega

private theorem countPerms_mul_factorials (M : Multiset ℕ) :
    (∏ n ∈ M.toFinset, (M.count n).factorial) * M.countPerms = M.card.factorial := by
  have h := Nat.multinomial_spec (s := M.toFinsupp.support) (f := M.toFinsupp)
  have hsum : (∑ n ∈ M.toFinsupp.support, M.toFinsupp n) = M.card := by
    simp
  rw [hsum] at h
  simpa [Multiset.countPerms, Finsupp.multinomial_eq, Multiset.toFinsupp_support] using h

private theorem card_cycleType_fiber_mul_le {m a : ℕ} (M : Multiset ℕ)
    (hsum : M.sum = m) (hcard : M.card = a) (hparts : ∀ n ∈ M, 2 ≤ n) :
    ((rookDerangementsByCycles m a).filter (fun σ => σ.cycleType = M)).card *
        a.factorial * 2 ^ a ≤ m.factorial * M.countPerms := by
  have hfiber := Equiv.Perm.card_of_cycleType_mul_eq (Fin m) M
  simp only [Fintype.card_fin, hsum, le_refl, true_and, Nat.sub_self, Nat.factorial_zero,
    one_mul, if_pos hparts] at hfiber
  have hsub : (rookDerangementsByCycles m a).filter (fun σ => σ.cycleType = M) ⊆
      (univ.filter fun σ : Equiv.Perm (Fin m) => σ.cycleType = M) := by
    intro σ hσ
    exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hσ).2⟩
  have hprod : 2 ^ a ≤ M.prod := hcard ▸ Multiset.pow_card_le_prod hparts
  calc
    _ ≤ (univ.filter fun σ : Equiv.Perm (Fin m) => σ.cycleType = M).card *
          a.factorial * M.prod := Nat.mul_le_mul (Nat.mul_le_mul_right _ (card_le_card hsub)) hprod
    _ = m.factorial * M.countPerms := by
      rw [← hfiber, ← hcard, ← countPerms_mul_factorials]
      ring

private theorem prod_map_half_pow (M : Multiset ℕ) :
    (M.map fun n => (1 / 2 : ℝ) ^ n).prod = (1 / 2 : ℝ) ^ M.sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons n M ih => rw [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, ih, pow_add]

private theorem sum_countPerms_le (m a : ℕ) :
    ∑ M ∈ ((Ico 2 (m + 1)).sym a).filter (fun M => M.val.sum = m), M.val.countPerms ≤ 2 ^ m := by
  let S := (Ico 2 (m + 1)).sym a
  let T := S.filter (fun M => M.val.sum = m)
  let w (M : Sym ℕ a) : ℝ := M.val.countPerms * (M.val.map fun n => (1 / 2 : ℝ) ^ n).prod
  have hgeom : (∑ n ∈ Ico 2 (m + 1), (1 / 2 : ℝ) ^ n) ≤ 1 :=
    (geom_sum_Ico_le_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).trans
      (by norm_num)
  have hnonneg : ∀ M, 0 ≤ w M := by
    intro M
    dsimp only [w]
    rw [prod_map_half_pow]
    positivity
  have hbound : (∑ M ∈ T, (M.val.countPerms : ℝ)) * (1 / 2 : ℝ) ^ m ≤ 1 := by
    calc
      _ = ∑ M ∈ T, w M := by
        rw [sum_mul]
        apply sum_congr rfl
        intro M hM
        dsimp only [w]
        rw [prod_map_half_pow, (mem_filter.mp hM).2]
      _ ≤ ∑ M ∈ S, w M := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun M _ _ => hnonneg M
      _ = (∑ n ∈ Ico 2 (m + 1), (1 / 2 : ℝ) ^ n) ^ a := (Finset.sum_pow _ _).symm
      _ ≤ 1 := pow_le_one₀ (sum_nonneg fun _ _ => by positivity) hgeom
  have hinv : (1 / 2 : ℝ) ^ m * (2 : ℝ) ^ m = 1 := by
    rw [← mul_pow, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_pow]
  have hreal : (∑ M ∈ T, (M.val.countPerms : ℝ)) ≤ (2 : ℝ) ^ m := by
    calc
      _ = ((∑ M ∈ T, (M.val.countPerms : ℝ)) * (1 / 2 : ℝ) ^ m) * 2 ^ m := by
        rw [mul_assoc, hinv, mul_one]
      _ ≤ 1 * 2 ^ m := mul_le_mul_of_nonneg_right hbound (by positivity)
      _ = _ := one_mul _
  exact_mod_cast hreal

/-- Multiplying the cardinality by `a!` and by `2^a` gives a bound uniform in `a`. -/
theorem rookDerangementsByCycles_card_mul_le (m a : ℕ) :
    (rookDerangementsByCycles m a).card * a.factorial * 2 ^ a ≤ m.factorial * 2 ^ m := by
  let T := ((Ico 2 (m + 1)).sym a).filter (fun M => M.val.sum = m)
  let emb : Sym ℕ a ↪ Multiset ℕ := ⟨Subtype.val, Subtype.val_injective⟩
  have hmaps : ∀ σ ∈ rookDerangementsByCycles m a, σ.cycleType ∈ T.map emb := by
    intro σ hσ
    obtain ⟨hsupport, hcard⟩ := (mem_filter.mp hσ).2
    have hsum : σ.cycleType.sum = m := by
      rw [Equiv.Perm.sum_cycleType, hsupport, card_univ, Fintype.card_fin]
    refine mem_map.mpr ⟨⟨σ.cycleType, hcard⟩, mem_filter.mpr ⟨?_, hsum⟩, rfl⟩
    apply mem_sym_iff.mpr
    intro n hn
    change n ∈ σ.cycleType at hn
    exact mem_Ico.mpr ⟨Equiv.Perm.two_le_of_mem_cycleType hn,
      Nat.lt_succ_of_le (hsum ▸ Multiset.le_sum_of_mem hn)⟩
  rw [card_eq_sum_card_fiberwise hmaps, sum_map, sum_mul, sum_mul]
  calc
    _ ≤ ∑ M ∈ T, m.factorial * M.val.countPerms := by
      apply sum_le_sum
      intro M hM
      exact card_cycleType_fiber_mul_le M.val (mem_filter.mp hM).2 M.property
        (fun n hn => (mem_Ico.mp (mem_sym_iff.mp (mem_filter.mp hM).1 n hn)).1)
    _ = m.factorial * ∑ M ∈ T, M.val.countPerms := (mul_sum _ _ _).symm
    _ ≤ _ := Nat.mul_le_mul_left _ (sum_countPerms_le m a)

/-- The number of derangements of `m` labels having `a` cycles. -/
theorem rookDerangementsByCycles_card_le (m a : ℕ) :
    ((rookDerangementsByCycles m a).card : ℝ) ≤
      (m.factorial : ℝ) / a.factorial * (1 / 2 : ℝ) ^ a * 2 ^ m := by
  have h : ((rookDerangementsByCycles m a).card : ℝ) * a.factorial * (2 : ℝ) ^ a ≤
      (m.factorial : ℝ) * 2 ^ m := by exact_mod_cast rookDerangementsByCycles_card_mul_le m a
  rw [mul_assoc, ← le_div_iff₀ (by positivity)] at h
  refine h.trans_eq ?_
  rw [one_div, inv_pow]
  first
  | (field_simp; done)
  | (field_simp; ring)

private theorem factorial_le_cycle_pair_scale {m a b : ℕ} (hab : a + b ≤ m) :
    m.factorial ≤ (a.factorial * 2 ^ a) * (b.factorial * 2 ^ b) * m ^ (m - a - b) := by
  have hsub : m - (m - (a + b)) = a + b := by omega
  have hchoose : (a + b).choose a * a.factorial * b.factorial = (a + b).factorial := by
    simpa only [Nat.add_sub_cancel_left] using
      Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
  calc
    _ = (a + b).factorial * m.descFactorial (m - (a + b)) := by
      rw [← Nat.factorial_mul_descFactorial (Nat.sub_le m (a + b)), hsub]
    _ ≤ (2 ^ (a + b) * a.factorial * b.factorial) * m ^ (m - (a + b)) := by
      rw [← hchoose]
      exact Nat.mul_le_mul
        (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.choose_le_two_pow (a + b) a)))
        (Nat.descFactorial_le_pow _ _)
    _ = _ := by rw [pow_add, Nat.sub_sub]; ring

/-- The pair count with prescribed cycle numbers, multiplied out over `m!`. -/
theorem rookDerangementsByCycles_pair_card_le (m a b : ℕ) :
    (rookDerangementsByCycles m a).card * (rookDerangementsByCycles m b).card ≤
      m.factorial * (4 ^ m * m ^ (m - a - b)) := by
  by_cases ha : (rookDerangementsByCycles m a).Nonempty
  · by_cases hb : (rookDerangementsByCycles m b).Nonempty
    · obtain ⟨σ, hσ⟩ := ha
      obtain ⟨τ, hτ⟩ := hb
      have ha' := rookDerangementsByCycles_cycles_le hσ
      have hb' := rookDerangementsByCycles_cycles_le hτ
      have hab : a + b ≤ m := by omega
      let Q := (a.factorial * 2 ^ a) * (b.factorial * 2 ^ b)
      have hQ : 0 < Q := by dsimp [Q]; positivity
      apply Nat.le_of_mul_le_mul_right _ hQ
      calc
        _ = ((rookDerangementsByCycles m a).card * a.factorial * 2 ^ a) *
            ((rookDerangementsByCycles m b).card * b.factorial * 2 ^ b) := by dsimp [Q]; ring
        _ ≤ (m.factorial * 2 ^ m) * (m.factorial * 2 ^ m) :=
          Nat.mul_le_mul (rookDerangementsByCycles_card_mul_le m a)
            (rookDerangementsByCycles_card_mul_le m b)
        _ = (m.factorial * 4 ^ m) * m.factorial := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, mul_pow]
          ring
        _ ≤ (m.factorial * 4 ^ m) * (Q * m ^ (m - a - b)) :=
          Nat.mul_le_mul_left _ (factorial_le_cycle_pair_scale hab)
        _ = _ := by ring
    · simp [Finset.not_nonempty_iff_eq_empty.mp hb]
  · simp [Finset.not_nonempty_iff_eq_empty.mp ha]

/-- The pair count after the factorial normalization in a rook coefficient. -/
theorem rookDerangementsByCycles_pair_card_div_le (m a b : ℕ) :
    ((rookDerangementsByCycles m a).card : ℝ) * (rookDerangementsByCycles m b).card /
      (m.factorial : ℝ) ≤ 4 ^ m * (m : ℝ) ^ (m - a - b) := by
  apply (div_le_iff₀ (by positivity)).mpr
  rw [mul_comm _ (m.factorial : ℝ)]
  exact_mod_cast rookDerangementsByCycles_pair_card_le m a b

end

end NemethSeberryShu
end

-- ===== from lean/Conjectures/NemethSeberryShuRookRateBounds.lean =====
section
/-! Quantitative scalar bounds for the low-degree rook expansion. -/

open Finset
open scoped BigOperators

namespace NemethSeberryShu

noncomputable section

/-- The coefficient multiplying the degree-`m` rook term in the normalized
permanent of a matrix of size `n`. -/
def rookNormalization (n m : ℕ) : ℝ :=
  (n : ℝ) ^ m * ((n - m).factorial : ℝ) / (n.factorial : ℝ)

theorem rookNormalization_nonneg (n m : ℕ) : 0 ≤ rookNormalization n m := by
  unfold rookNormalization
  positivity

private theorem rookNormalization_succ {n m : ℕ} (hm : m < n) :
    rookNormalization n (m + 1) =
      rookNormalization n m * ((n : ℝ) / ((n : ℝ) - (m : ℝ))) := by
  have hsub : n - m = (n - (m + 1)) + 1 := by omega
  have hfac : ((n - m).factorial : ℝ) =
      ((n : ℝ) - (m : ℝ)) * ((n - (m + 1)).factorial : ℝ) := by
    conv_lhs => rw [hsub, Nat.factorial_succ, Nat.cast_mul]
    conv_rhs => rw [← Nat.cast_sub hm.le, hsub]
  have hden : 0 < (n : ℝ) - (m : ℝ) :=
    sub_pos.mpr (by exact_mod_cast hm)
  unfold rookNormalization
  rw [hfac, pow_succ]
  field_simp

/-- For degree at most `n / 64`, the factorial weight is close to one
and at most `2 ^ m`. -/
theorem rookNormalization_bounds {n m : ℕ} (hn : 0 < n) (hm : m ≤ n / 64) :
    1 ≤ rookNormalization n m ∧
      rookNormalization n m ≤ (2 : ℝ) ^ m ∧
      rookNormalization n m - 1 ≤ (2 * (m : ℝ) ^ 2 / (n : ℝ)) * (2 : ℝ) ^ m := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  induction m with
  | zero =>
      have hfac : (n.factorial : ℝ) ≠ 0 := by positivity
      simp [rookNormalization, hfac]
  | succ m ih =>
      have hsmall : (m + 1) * 64 ≤ n :=
        (Nat.le_div_iff_mul_le (by decide : 0 < 64)).mp hm
      have hhalf : (m : ℝ) * 2 ≤ (n : ℝ) := by
        have : m * 2 ≤ n := by omega
        exact_mod_cast this
      have hm_lt : m < n := by omega
      have hden : 0 < (n : ℝ) - (m : ℝ) :=
        sub_pos.mpr (by exact_mod_cast hm_lt)
      have hmR : 0 ≤ (m : ℝ) := by positivity
      have hfactorLower : 1 ≤ (n : ℝ) / ((n : ℝ) - (m : ℝ)) := by
        apply (le_div_iff₀ hden).mpr
        linarith
      have hfactorUpper : (n : ℝ) / ((n : ℝ) - (m : ℝ)) ≤ 2 := by
        apply (div_le_iff₀ hden).mpr
        linarith
      have hfactorError :
          (n : ℝ) / ((n : ℝ) - (m : ℝ)) - 1 ≤ 2 * (m : ℝ) / (n : ℝ) := by
        have heq :
            (n : ℝ) / ((n : ℝ) - (m : ℝ)) - 1 =
              (m : ℝ) / ((n : ℝ) - (m : ℝ)) := by
          field_simp
          ring
        rw [heq]
        apply (div_le_div_iff₀ hden hnR).mpr
        nlinarith [mul_nonneg hmR (sub_nonneg.mpr hhalf)]
      obtain ⟨hciLower, hciUpper, hciError⟩ := ih (by omega)
      have hciNonneg := rookNormalization_nonneg n m
      rw [rookNormalization_succ hm_lt, pow_succ (2 : ℝ) m]
      refine ⟨?_, ?_, ?_⟩
      · simpa only [one_mul] using mul_le_mul hciLower hfactorLower (by norm_num) hciNonneg
      · exact mul_le_mul hciUpper hfactorUpper (by positivity) (by positivity)
      · rw [Nat.cast_succ]
        calc
          _ = (rookNormalization n m - 1) +
                rookNormalization n m * ((n : ℝ) / ((n : ℝ) - (m : ℝ)) - 1) := by ring
          _ ≤ (2 * (m : ℝ) ^ 2 / (n : ℝ)) * (2 : ℝ) ^ m +
                (2 : ℝ) ^ m * (2 * (m : ℝ) / (n : ℝ)) := by
            apply add_le_add hciError
            exact mul_le_mul hciUpper hfactorError (by linarith) (by positivity)
          _ = ((2 * (m : ℝ) ^ 2 + 2 * (m : ℝ)) / (n : ℝ)) * (2 : ℝ) ^ m := by ring
          _ ≤ ((2 * ((m : ℝ) + 1) ^ 2 * 2) / (n : ℝ)) * (2 : ℝ) ^ m := by
            gcongr
            nlinarith [sq_nonneg (m : ℝ)]
          _ = _ := by ring

/-- Extract one inverse power of the matrix size from a term with
positive defect `d`. -/
theorem rook_defect_term_le {n m d : ℕ}
    (hn : 0 < n) (hm : m ≤ n / 64) (hd : 1 ≤ d) (hdm : d ≤ m) :
    (4 : ℝ) ^ m * ((m : ℝ) / (n : ℝ)) ^ d * (1 / 64 : ℝ) ^ (m - d) ≤
      64 * ((m : ℝ) / (n : ℝ)) * (1 / 16 : ℝ) ^ m := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hr : (m : ℝ) / (n : ℝ) ≤ 1 / 64 := by
    have h := (Nat.le_div_iff_mul_le (by decide : 0 < 64)).mp hm
    have hR : (m : ℝ) * 64 ≤ (n : ℝ) := by exact_mod_cast h
    apply (div_le_iff₀ hnR).mpr
    linarith
  have hpow : ((m : ℝ) / (n : ℝ)) ^ d =
      ((m : ℝ) / (n : ℝ)) * ((m : ℝ) / (n : ℝ)) ^ (d - 1) := by
    nth_rw 1 [show d = (d - 1) + 1 by omega]
    rw [pow_succ']
  have hpow' : (1 / 64 : ℝ) ^ (m - 1) = 64 * (1 / 64 : ℝ) ^ m := by
    nth_rw 2 [show m = (m - 1) + 1 by omega]
    rw [pow_succ]
    ring
  calc
    _ = (4 : ℝ) ^ m * (((m : ℝ) / (n : ℝ)) * ((m : ℝ) / (n : ℝ)) ^ (d - 1)) *
          (1 / 64 : ℝ) ^ (m - d) := by rw [hpow]
    _ ≤ (4 : ℝ) ^ m * (((m : ℝ) / (n : ℝ)) * (1 / 64 : ℝ) ^ (d - 1)) *
          (1 / 64 : ℝ) ^ (m - d) := by
      gcongr
    _ = ((m : ℝ) / (n : ℝ)) * ((4 : ℝ) ^ m * (1 / 64 : ℝ) ^ (m - 1)) := by
      rw [show m - 1 = (d - 1) + (m - d) by omega, pow_add]
      ring
    _ = _ := by
      rw [hpow', show (1 / 16 : ℝ) = 4 * (1 / 64) by norm_num, mul_pow]
      ring

/-- The bound for a positive defect after including the factorial weight. -/
theorem normalized_rook_defect_term_le {n m d : ℕ}
    (hn : 0 < n) (hm : m ≤ n / 64) (hd : 1 ≤ d) (hdm : d ≤ m) :
    rookNormalization n m *
        ((4 : ℝ) ^ m * ((m : ℝ) / (n : ℝ)) ^ d * (1 / 64 : ℝ) ^ (m - d)) ≤
      64 * (m : ℝ) * (1 / 8 : ℝ) ^ m / (n : ℝ) := by
  calc
    _ ≤ (2 : ℝ) ^ m * (64 * ((m : ℝ) / (n : ℝ)) * (1 / 16 : ℝ) ^ m) :=
      mul_le_mul (rookNormalization_bounds hn hm).2.1 (rook_defect_term_le hn hm hd hdm)
        (by positivity) (by positivity)
    _ = _ := by
      rw [show (1 / 8 : ℝ) = 2 * (1 / 16) by norm_num, mul_pow]
      ring

/-- Weighting a geometrically small term by the error in the factorial
normalization gives a reciprocal-order bound. -/
theorem rookNormalization_error_mul_geometric_le {n m : ℕ}
    (hn : 0 < n) (hm : m ≤ n / 64) :
    (rookNormalization n m - 1) * (1 / 16 : ℝ) ^ m ≤
      2 * (m : ℝ) ^ 2 * (1 / 8 : ℝ) ^ m / (n : ℝ) := by
  calc
    _ ≤ (2 * (m : ℝ) ^ 2 / (n : ℝ)) * (2 : ℝ) ^ m * (1 / 16 : ℝ) ^ m :=
      mul_le_mul_of_nonneg_right (rookNormalization_bounds hn hm).2.2 (by positivity)
    _ = _ := by
      rw [show (1 / 8 : ℝ) = 2 * (1 / 16) by norm_num, mul_pow]
      ring

/-- Combine the error for a degree with the error from its factorial
normalization. -/
theorem abs_normalized_rook_error_le {n m : ℕ} (hn : 0 < n) (hm : m ≤ n / 64)
    {a b : ℝ}
    (hdefect : |a - b| ≤ ((m : ℝ) + 1) ^ 2 *
      (64 * ((m : ℝ) / (n : ℝ)) * (1 / 16 : ℝ) ^ m))
    (hlead : |b| ≤ ((m : ℝ) + 1) ^ 2 * (1 / 16 : ℝ) ^ m) :
    |rookNormalization n m * a - b| ≤
      66 * ((m : ℝ) + 1) ^ 4 * (1 / 8 : ℝ) ^ m / (n : ℝ) := by
  obtain ⟨hc₁, hc₂, _⟩ := rookNormalization_bounds hn hm
  have hc : 0 ≤ rookNormalization n m := rookNormalization_nonneg n m
  have hdiff : 0 ≤ rookNormalization n m - 1 := sub_nonneg.mpr hc₁
  have hdefect' : rookNormalization n m * |a - b| ≤
      ((m : ℝ) + 1) ^ 2 * (64 * (m : ℝ) * (1 / 8 : ℝ) ^ m / (n : ℝ)) := by
    refine (mul_le_mul hc₂ hdefect (abs_nonneg _) (by positivity)).trans_eq ?_
    rw [show (1 / 8 : ℝ) = 2 * (1 / 16) by norm_num, mul_pow]
    ring
  have hlead' : (rookNormalization n m - 1) * |b| ≤
      ((m : ℝ) + 1) ^ 2 * (2 * (m : ℝ) ^ 2 * (1 / 8 : ℝ) ^ m / (n : ℝ)) := by
    calc
      _ ≤ (rookNormalization n m - 1) * (((m : ℝ) + 1) ^ 2 * (1 / 16 : ℝ) ^ m) :=
        mul_le_mul_of_nonneg_left hlead hdiff
      _ = ((m : ℝ) + 1) ^ 2 * ((rookNormalization n m - 1) * (1 / 16 : ℝ) ^ m) := by
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (rookNormalization_error_mul_geometric_le hn hm)
        (by positivity)
  rw [show rookNormalization n m * a - b =
    rookNormalization n m * (a - b) + (rookNormalization n m - 1) * b by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_nonneg hc, abs_of_nonneg hdiff]
  calc
    _ ≤ _ := add_le_add hdefect' hlead'
    _ = (((m : ℝ) + 1) ^ 2 * (64 * (m : ℝ) + 2 * (m : ℝ) ^ 2)) *
          (1 / 8 : ℝ) ^ m / (n : ℝ) := by ring
    _ ≤ _ := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc
        _ ≤ ((m : ℝ) + 1) ^ 2 * (66 * ((m : ℝ) + 1) ^ 2) := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          nlinarith [sq_nonneg (m : ℝ), Nat.cast_nonneg (α := ℝ) m]
        _ = _ := by ring

/-- A polynomial factor of fixed degree preserves the uniform reciprocal
rate when summing a geometric term over a finite degree range. -/
theorem rook_rate_sum_bound (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {n A : ℝ}, 0 ≤ n → 0 ≤ A → ∀ (s : Finset ℕ) (f : ℕ → ℝ),
        (∀ m ∈ s, f m ≤ A * ((m : ℝ) + 1) ^ k * (1 / 8 : ℝ) ^ m / n) →
        (∑ m ∈ s, f m) ≤ A * C / n := by
  let w : ℕ → ℝ := fun m => ((m : ℝ) + 1) ^ k * (1 / 8 : ℝ) ^ m
  have hs : Summable w := by
    have h := summable_pow_mul_geometric_of_norm_lt_one k
      (r := (1 / 8 : ℝ)) (by norm_num)
    have h' := ((summable_nat_add_iff 1).mpr h).mul_right (8 : ℝ)
    refine h'.congr (fun m => ?_)
    simp only [w, Nat.cast_add, Nat.cast_one, pow_succ (1 / 8 : ℝ)]
    ring
  have hw (m : ℕ) : 0 ≤ w m := by dsimp [w]; positivity
  refine ⟨∑' m, w m, tsum_nonneg hw, ?_⟩
  intro n A hn hA s f h
  calc
    _ ≤ ∑ m ∈ s, (A / n) * w m := by
      apply sum_le_sum
      intro m hm
      refine (h m hm).trans_eq ?_
      dsimp [w]
      ring
    _ = (A / n) * ∑ m ∈ s, w m := (mul_sum _ _ _).symm
    _ ≤ (A / n) * ∑' m, w m :=
      mul_le_mul_of_nonneg_left (hs.sum_le_tsum s (fun m _ => hw m)) (div_nonneg hA hn)
    _ = _ := by ring

/-- The weighted low-degree approximation errors have a uniform reciprocal
bound over any finite set of degrees below the cutoff. -/
theorem normalized_rook_low_error_sum_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (_ : 0 < n) (s : Finset ℕ) (a b : ℕ → ℝ),
      (∀ m ∈ s, m ≤ n / 64) →
      (∀ m ∈ s, |a m - b m| ≤ ((m : ℝ) + 1) ^ 2 *
        (64 * ((m : ℝ) / (n : ℝ)) * (1 / 16 : ℝ) ^ m)) →
      (∀ m ∈ s, |b m| ≤ ((m : ℝ) + 1) ^ 2 * (1 / 16 : ℝ) ^ m) →
      (∑ m ∈ s, |rookNormalization n m * a m - b m|) ≤ C / (n : ℝ) := by
  obtain ⟨C, hC, hsum⟩ := rook_rate_sum_bound 4
  refine ⟨66 * C, by positivity, ?_⟩
  intro n hn s a b hsmall hdefect hlead
  refine hsum (by positivity) (by norm_num) s _ fun m hm => ?_
  exact abs_normalized_rook_error_le hn (hsmall m hm) (hdefect m hm) (hlead m hm)

end

end NemethSeberryShu
end

-- ===== from lean/Conjectures/NemethSeberryShuRookComparison.lean =====
section
/-! Comparing the finite rook expansion to its pairing contribution. -/

open Finset
open scoped Matrix

namespace NemethSeberryShu

noncomputable section

variable {α : Type*} [Fintype α] [DecidableEq α]

private def cyclePairSum (B : Matrix α α ℝ) (m a b : ℕ) : ℝ :=
  (∑ σ ∈ rookDerangementsByCycles m a, ∑ τ ∈ rookDerangementsByCycles m b,
    realPermSign σ * realPermSign τ * rookContraction B σ τ) / (m.factorial : ℝ)

private theorem card_cycleType_le_half {m : ℕ} {σ : Equiv.Perm (Fin m)}
    (hσ : ∀ i, σ i ≠ i) : σ.cycleType.card ≤ m / 2 :=
  rookDerangementsByCycles_cycles_le (mem_rookDerangementsByCycles.mpr ⟨hσ, rfl⟩)

private theorem rookCoefficient_eq_sum_cyclePairSum (B : Matrix α α ℝ) (m : ℕ)
    (hrow : ∀ i, ∑ j, B i j = 0) (hcol : ∀ j, ∑ i, B i j = 0) :
    rookCoefficient B m = ∑ a ∈ range (m + 1), ∑ b ∈ range (m + 1), cyclePairSum B m a b := by
  classical
  rw [rookCoefficient_eq_sum_ite_injective, injective_rook_sum_eq_contractions]
  simp only [cyclePairSum, ← sum_div]
  congr 1
  let d := univ.filter fun σ : Equiv.Perm (Fin m) => ∀ i, σ i ≠ i
  let w (σ τ : Equiv.Perm (Fin m)) :=
    realPermSign σ * realPermSign τ * rookContraction B σ τ
  change (∑ σ, ∑ τ, w σ τ) = _
  have hgood : ∀ σ ∈ d, σ.cycleType.card ∈ range (m+1) := by
    intro σ hσ
    have h := card_cycleType_le_half (mem_filter.mp hσ).2
    exact mem_range.mpr (by omega)
  have hfiber (a : ℕ) : d.filter (fun σ => σ.cycleType.card = a) = rookDerangementsByCycles m a := by
    ext σ
    simp [d]
  have houter : (∑ σ, ∑ τ, w σ τ) = ∑ σ ∈ d, ∑ τ, w σ τ := by
    symm
    apply sum_subset (filter_subset _ _)
    intro σ _ hσ
    have hbad : ¬ ∀ i, σ i ≠ i := by simpa [d] using hσ
    obtain ⟨i, hi⟩ := not_forall.mp hbad
    apply sum_eq_zero
    intro τ _
    simp [w, rookContraction_eq_zero_of_left_fixed B hcol σ τ (not_not.mp hi)]
  rw [houter]
  have hinner (σ : Equiv.Perm (Fin m)) : (∑ τ, w σ τ) = ∑ τ ∈ d, w σ τ := by
    symm
    apply sum_subset (filter_subset _ _)
    intro τ _ hτ
    have hbad : ¬ ∀ i, τ i ≠ i := by simpa [d] using hτ
    obtain ⟨i, hi⟩ := not_forall.mp hbad
    simp [w, rookContraction_eq_zero_of_right_fixed B hrow σ τ (not_not.mp hi)]
  simp_rw [hinner]
  rw [← sum_fiberwise_of_maps_to hgood (fun σ => ∑ τ ∈ d, w σ τ)]
  apply sum_congr rfl
  intro a _
  rw [hfiber]
  simp_rw [← sum_fiberwise_of_maps_to hgood (w _), hfiber]
  exact sum_comm

private theorem abs_realPermSign {m : ℕ} (σ : Equiv.Perm (Fin m)) :
    |realPermSign σ| = 1 := by
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;> simp [realPermSign, hs]

private theorem cycle_pair_abs_le (B : Matrix α α ℝ) (m a b : ℕ)
    (hn : 0 < Fintype.card α)
    (hentry : ∀ i j, |B i j| ≤ (Fintype.card α : ℝ)⁻¹)
    (hrow : ∀ i, ∑ j, |B i j| ≤ 1 / 4096)
    (hcol : ∀ j, ∑ i, |B i j| ≤ 1 / 4096) :
    |cyclePairSum B m a b| ≤
      4 ^ m * ((m : ℝ) / Fintype.card α) ^ (m - a - b) * (1/64 : ℝ) ^ (a+b) := by
  let n := Fintype.card α
  let l := (1/64 : ℝ) ^ (a+b) / (n : ℝ) ^ (m-a-b)
  have hfac : (0 : ℝ) < m.factorial := by positivity
  have hsum : |∑ σ ∈ rookDerangementsByCycles m a, ∑ τ ∈ rookDerangementsByCycles m b,
        realPermSign σ * realPermSign τ * rookContraction B σ τ| ≤
      ((rookDerangementsByCycles m a).card : ℝ) * (rookDerangementsByCycles m b).card * l := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_assoc, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro σ hσ
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro τ hτ
    rcases mem_rookDerangementsByCycles.mp hσ with ⟨hσf, hσc⟩
    rcases mem_rookDerangementsByCycles.mp hτ with ⟨hτf, hτc⟩
    have h := abs_rookContraction_le B σ τ hσf hτf hn (η := 1/64)
      (by norm_num) (by norm_num) hentry
      (by simpa only [show (1/64 : ℝ)^2 = 1/4096 by norm_num] using hrow)
      (by simpa only [show (1/64 : ℝ)^2 = 1/4096 by norm_num] using hcol)
    simpa only [abs_mul, abs_realPermSign, one_mul, hσc, hτc, l, n, Nat.sub_sub, Fintype.card_fin] using h
  rw [cyclePairSum, abs_div, abs_of_pos hfac]
  calc
    _ ≤ (((rookDerangementsByCycles m a).card : ℝ) *
          (rookDerangementsByCycles m b).card * l) / m.factorial :=
      div_le_div_of_nonneg_right hsum hfac.le
    _ = (((rookDerangementsByCycles m a).card : ℝ) *
          (rookDerangementsByCycles m b).card / m.factorial) * l := by ring
    _ ≤ (4 ^ m * (m : ℝ) ^ (m-a-b)) * l :=
      mul_le_mul_of_nonneg_right (rookDerangementsByCycles_pair_card_div_le m a b) (by positivity)
    _ = _ := by dsimp [l, n]; rw [div_pow]; ring

private theorem pairing_iff_maximal_cycles {m : ℕ} {σ : Equiv.Perm (Fin m)}
    (hσ : ∀ i, σ i ≠ i) :
    Function.Involutive σ ↔ 2 * σ.cycleType.card = m := by
  have hsum : σ.cycleType.sum = m := by
    rw [Equiv.Perm.sum_cycleType, show σ.support = univ from by
      ext i
      simp [Equiv.Perm.mem_support, hσ i], card_univ, Fintype.card_fin]
  have hp : σ ^ 2 = 1 ↔ Function.Involutive σ := by
    rw [pow_two]
    constructor
    · intro h i
      exact congrArg (fun g : Equiv.Perm (Fin m) => g i) h
    · intro h
      apply Equiv.ext
      intro i
      exact h i
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← hp, Equiv.Perm.pow_prime_eq_one_iff]
  constructor
  · intro h
    have hr : σ.cycleType = Multiset.replicate σ.cycleType.card 2 :=
      Multiset.eq_replicate.mpr ⟨rfl, h⟩
    conv at hsum => lhs; rw [hr]
    simpa [mul_comm] using hsum
  · intro h z hz
    have he := Multiset.cons_erase hz
    have hl : (σ.cycleType.erase z).card • (2 : ℕ) ≤ (σ.cycleType.erase z).sum :=
      Multiset.card_nsmul_le_sum (fun t ht => Equiv.Perm.two_le_of_mem_cycleType
        (Multiset.mem_of_mem_erase ht))
    have hh : z + (σ.cycleType.erase z).sum = m := by rw [← Multiset.sum_cons, he, hsum]
    have hc : (σ.cycleType.erase z).card + 1 = σ.cycleType.card := by
      rw [← Multiset.card_cons, he]
    have hl' : 2 * (σ.cycleType.erase z).card ≤ (σ.cycleType.erase z).sum := by
      simpa only [nsmul_eq_mul, Nat.cast_id, mul_comm] using hl
    have hz₂ := Equiv.Perm.two_le_of_mem_cycleType hz
    omega

private theorem maximal_group_sign_product {m a b : ℕ} {σ τ : Equiv.Perm (Fin m)}
    (hσ : σ ∈ rookDerangementsByCycles m a) (hτ : τ ∈ rookDerangementsByCycles m b)
    (hab : a+b=m) : realPermSign σ * realPermSign τ = 1 := by
  have hσb := rookDerangementsByCycles_cycles_le hσ
  have hτb := rookDerangementsByCycles_cycles_le hτ
  rcases mem_rookDerangementsByCycles.mp hσ with ⟨hσf, hσc⟩
  rcases mem_rookDerangementsByCycles.mp hτ with ⟨hτf, hτc⟩
  have hsum (g : Equiv.Perm (Fin m)) (hg : ∀ i, g i ≠ i) : g.cycleType.sum = m := by
    rw [Equiv.Perm.sum_cycleType, show g.support = univ from by
      ext i
      simp [Equiv.Perm.mem_support, hg i], card_univ, Fintype.card_fin]
  have hs : σ.sign = τ.sign := by
    rw [Equiv.Perm.sign_of_cycleType, Equiv.Perm.sign_of_cycleType, hsum σ hσf,
      hsum τ hτf, hσc, hτc, show a=b by omega]
  rw [show realPermSign σ = realPermSign τ by unfold realPermSign; rw [hs]]
  rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with ht | ht <;> simp [realPermSign, ht]

private theorem cyclePairSum_eq_zero_of_large {B : Matrix α α ℝ} {m a b : ℕ}
    (h : m / 2 < a ∨ m / 2 < b) : cyclePairSum B m a b = 0 := by
  have hempty (c) (hc : m / 2 < c) : rookDerangementsByCycles m c = ∅ :=
    eq_empty_iff_forall_notMem.mpr (fun σ hin =>
      (not_le_of_gt hc) (rookDerangementsByCycles_cycles_le hin))
  rcases h with ha | hb
  · simp [cyclePairSum, hempty a ha]
  · simp [cyclePairSum, hempty b hb]

private theorem pairingCoefficient_odd {B : Matrix α α ℝ} {m : ℕ} (hm : 2 * (m / 2) ≠ m) :
    pairingRookCoefficient B m = 0 := by
  unfold pairingRookCoefficient
  apply div_eq_zero_iff.mpr
  left
  apply sum_eq_zero
  intro σ _
  have hc := (pairing_iff_maximal_cycles σ.2.2).1 σ.2.1
  exact (hm (by omega)).elim

private theorem pairingCoefficient_even {B : Matrix α α ℝ} {m : ℕ} (hm : 2 * (m / 2) = m) :
    pairingRookCoefficient B m = cyclePairSum B m (m / 2) (m / 2) := by
  classical
  have hgroup (σ : Equiv.Perm (Fin m)) :
      σ ∈ rookDerangementsByCycles m (m / 2) ↔
        Function.Involutive σ ∧ ∀ i, σ i ≠ i := by
    rw [mem_rookDerangementsByCycles]
    constructor
    · rintro ⟨hf, hc⟩
      exact ⟨(pairing_iff_maximal_cycles hf).2 (by omega), hf⟩
    · rintro ⟨hi, hf⟩
      have hc := (pairing_iff_maximal_cycles hf).1 hi
      exact ⟨hf, by omega⟩
  let e : RookPairing (Fin m) ≃ ↥(rookDerangementsByCycles m (m/2)) := {
    toFun := fun σ => ⟨σ.1, (hgroup σ.1).mpr σ.2⟩
    invFun := fun σ => show RookPairing (Fin m) from
      ⟨σ.1, (hgroup σ.1).mp σ.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  have hs (f : Equiv.Perm (Fin m) → ℝ) :
      (∑ σ : RookPairing (Fin m), f σ.1) = ∑ σ ∈ rookDerangementsByCycles m (m/2), f σ := by
    calc
      _ = ∑ σ : ↥(rookDerangementsByCycles m (m/2)), f σ.1 :=
        Fintype.sum_equiv e _ _ (fun _ => rfl)
      _ = _ := by exact sum_attach _ _
  unfold pairingRookCoefficient cyclePairSum
  congr 1
  calc
    _ = ∑ σ ∈ rookDerangementsByCycles m (m / 2),
        ∑ τ ∈ rookDerangementsByCycles m (m / 2), rookContraction B σ τ := by
      rw [hs (fun σ => ∑ τ : RookPairing (Fin m), rookContraction B σ τ.1)]
      apply sum_congr rfl
      intro σ _
      exact hs (rookContraction B σ)
    _ = _ := by
      apply sum_congr rfl
      intro σ hσ
      apply sum_congr rfl
      intro τ hτ
      rw [maximal_group_sign_product hσ hτ (by omega), one_mul]

/-- Uniform geometric bound for the leading coefficient at every degree. -/
theorem abs_pairingRookCoefficient_le (B : Matrix α α ℝ) (m : ℕ)
    (hn : 0 < Fintype.card α)
    (hentry : ∀ i j, |B i j| ≤ (Fintype.card α : ℝ)⁻¹)
    (hrow : ∀ i, ∑ j, |B i j| ≤ 1 / 4096)
    (hcol : ∀ j, ∑ i, |B i j| ≤ 1 / 4096) :
    |pairingRookCoefficient B m| ≤ (1 / 16 : ℝ) ^ m := by
  by_cases hm : 2 * (m / 2) = m
  · rw [pairingCoefficient_even hm]
    have h := cycle_pair_abs_le B m (m/2) (m/2) hn hentry hrow hcol
    have hs : m - m / 2 - m / 2 = 0 := by omega
    rw [hs, pow_zero, mul_one, show m/2 + m/2 = m by omega, ← mul_pow] at h
    norm_num at h ⊢
    exact h
  · rw [pairingCoefficient_odd hm, abs_zero]
    positivity

/-- The positive-defect groups contribute at most the stated majorant. -/
theorem abs_rookCoefficient_sub_pairing_le (B : Matrix α α ℝ) (m : ℕ)
    (hn : 0 < Fintype.card α) (hm : m ≤ Fintype.card α / 64)
    (hentry : ∀ i j, |B i j| ≤ (Fintype.card α : ℝ)⁻¹)
    (hrow : ∀ i, ∑ j, |B i j| ≤ 1 / 4096)
    (hcol : ∀ j, ∑ i, |B i j| ≤ 1 / 4096)
    (hr0 : ∀ i, ∑ j, B i j = 0) (hc0 : ∀ j, ∑ i, B i j = 0) :
    |rookCoefficient B m - pairingRookCoefficient B m| ≤
      ((m : ℝ) + 1) ^ 2 * (64 * ((m : ℝ) / Fintype.card α) * (1 / 16 : ℝ) ^ m) := by
  let c := 64 * ((m : ℝ) / Fintype.card α) * (1 / 16 : ℝ) ^ m
  have hpair : pairingRookCoefficient B m =
      ∑ a ∈ range (m+1), ∑ b ∈ range (m+1),
        if a+b=m then cyclePairSum B m a b else 0 := by
    by_cases he : 2*(m/2)=m
    · rw [pairingCoefficient_even he]
      symm
      rw [sum_eq_single (m/2)]
      · rw [sum_eq_single (m/2), if_pos (by omega)]
        · intro b _ hb
          rw [if_neg (by omega)]
        · intro hm
          exact (hm (mem_range.mpr (by omega))).elim
      · intro a _ ha
        apply sum_eq_zero
        intro b _
        by_cases hb : a+b=m
        · rw [if_pos hb, cyclePairSum_eq_zero_of_large (by omega)]
        · rw [if_neg hb]
      · intro hm
        exact (hm (mem_range.mpr (by omega))).elim
    · rw [pairingCoefficient_odd he]
      symm
      apply sum_eq_zero
      intro a _
      apply sum_eq_zero
      intro b _
      by_cases hab : a+b=m
      · rw [if_pos hab, cyclePairSum_eq_zero_of_large (by omega)]
      · rw [if_neg hab]
  rw [rookCoefficient_eq_sum_cyclePairSum B m hr0 hc0, hpair, ← sum_sub_distrib]
  simp_rw [← sum_sub_distrib]
  have ht (a b : ℕ) :
      |cyclePairSum B m a b - if a+b=m then cyclePairSum B m a b else 0| ≤ c := by
    by_cases hab : a+b=m
    · rw [if_pos hab, sub_self, abs_zero]
      dsimp [c]
      positivity
    rw [if_neg hab, sub_zero]
    by_cases hl : m/2 < a ∨ m/2 < b
    · rw [cyclePairSum_eq_zero_of_large hl, abs_zero]
      dsimp [c]
      positivity
    have h := cycle_pair_abs_le B m a b hn hentry hrow hcol
    have hd : 1 ≤ m - a - b := by omega
    have hdm : m-a-b ≤ m := by omega
    have hs : m - (m-a-b) = a+b := by omega
    exact h.trans (by simpa only [c, hs] using rook_defect_term_le hn hm hd hdm)
  calc
    _ ≤ ∑ a ∈ range (m+1), ∑ b ∈ range (m+1), c := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      apply sum_le_sum
      intro a _
      exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun b _ => ht a b))
    _ = _ := by simp [c, nsmul_eq_mul]; ring


end

end NemethSeberryShu
end

-- ===== from lean/Conjectures/NemethSeberryShuRookUniformEstimate.lean =====
section
/-! Summing the rook coefficient estimates in the normalized permanent. -/

open Finset
open scoped BigOperators

namespace NemethSeberryShu

private theorem abs_tsum_geometric_tail_le {f : ℕ → ℝ}
    (h : ∀ m, ‖f m‖ ≤ (1 / 2 : ℝ) ^ m) (L : ℕ) :
    |∑' m : ℕ, f (m + (L + 1))| ≤ 1 / ((L : ℝ) + 1) := by
  have hgeometric : Summable (fun m : ℕ => (1 / 2 : ℝ) ^ (m + (L + 1))) :=
    (summable_nat_add_iff (L + 1)).mpr summable_geometric_two
  have hnorm : Summable (fun m : ℕ => ‖f (m + (L + 1))‖) :=
    hgeometric.of_nonneg_of_le (fun _ => norm_nonneg _) (fun m => h (m + (L + 1)))
  have hpow : (L : ℝ) + 1 ≤ (2 : ℝ) ^ L := by
    exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := L))
  calc
    _ ≤ ∑' m : ℕ, ‖f (m + (L + 1))‖ := by
      simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hnorm
    _ ≤ ∑' m : ℕ, (1 / 2 : ℝ) ^ (m + (L + 1)) :=
      hnorm.tsum_le_tsum (fun m => h (m + (L + 1))) hgeometric
    _ = 1 / (2 : ℝ) ^ L := by
      simp_rw [pow_add (1 / 2 : ℝ) _ (L + 1)]
      rw [tsum_mul_right, tsum_geometric_two, pow_succ, div_pow]
      ring
    _ ≤ _ := one_div_le_one_div_of_le (by positivity) hpow

/-- A uniform low-degree comparison and a geometric pairing bound give a
reciprocal-order estimate for the normalized permanent. -/
theorem normalized_permanent_sub_pairing_tsum_le :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {α : Type*} [Fintype α] [DecidableEq α] (B : Matrix α α ℝ),
        let n := Fintype.card α
        0 < n →
        (∀ i, ∑ j, |B i j| ≤ 1 / 4096) →
        (∀ m ≤ n / 64, |rookCoefficient B m - pairingRookCoefficient B m| ≤
          ((m : ℝ) + 1) ^ 2 * (64 * ((m : ℝ) / (n : ℝ)) * (1 / 16 : ℝ) ^ m)) →
        (∀ m, |pairingRookCoefficient B m| ≤ (1 / 16 : ℝ) ^ m) →
        |(n : ℝ) ^ n * (B + Matrix.of (fun _ _ => (n : ℝ)⁻¹)).permanent /
          (n.factorial : ℝ) - ∑' m, pairingRookCoefficient B m| ≤ C / (n : ℝ) := by
  obtain ⟨C, hC, hlow⟩ := normalized_rook_low_error_sum_le
  refine ⟨C + 128, by positivity, ?_⟩
  intro α _ _ B n hn hrow hcompare hlead
  let L := n / 64
  let a : ℕ → ℝ := fun m => rookNormalization n m * rookCoefficient B m
  let b : ℕ → ℝ := pairingRookCoefficient B
  have hnR : 0 < (n : ℝ) := by exact_mod_cast hn
  have hLle : L ≤ n := Nat.div_le_self _ _
  have hcut : n < (L + 1) * 64 :=
    (Nat.div_lt_iff_lt_mul (by decide : 0 < 64)).mp (Nat.lt_succ_self L)
  have hcutR : (n : ℝ) < ((L : ℝ) + 1) * 64 := by exact_mod_cast hcut
  have hlo :
      |(∑ m ∈ range (L + 1), a m) - ∑ m ∈ range (L + 1), b m| ≤ C / (n : ℝ) := by
    rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine hlow n hn (range (L + 1)) (rookCoefficient B) b
      (fun m hm => Nat.lt_succ_iff.mp (mem_range.mp hm))
      (fun m hm => hcompare m (Nat.lt_succ_iff.mp (mem_range.mp hm))) ?_
    intro m _
    refine (hlead m).trans ?_
    have hsq : 1 ≤ ((m : ℝ) + 1) ^ 2 := by
      nlinarith [sq_nonneg (m : ℝ), Nat.cast_nonneg (α := ℝ) m]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right hsq (show 0 ≤ (1 / 16 : ℝ) ^ m by positivity)
  have hahi : |∑ m ∈ Ioc L n, a m| ≤ 64 / (n : ℝ) :=
    (abs_sum_le_sum_abs _ _).trans (normalized_rook_tail_le B hn hrow)
  have hbhalf (m : ℕ) : ‖b m‖ ≤ (1 / 2 : ℝ) ^ m := by
    rw [Real.norm_eq_abs]
    exact (hlead m).trans (pow_le_pow_left₀ (by norm_num) (by norm_num) m)
  have hbs : Summable b :=
    (summable_geometric_two.of_nonneg_of_le (fun m => norm_nonneg (b m)) hbhalf).of_norm
  have hbhi : |∑' m : ℕ, b (m + (L + 1))| ≤ 64 / (n : ℝ) := by
    refine (abs_tsum_geometric_tail_le hbhalf L).trans ?_
    exact (div_le_div_iff₀ (by positivity) hnR).mpr (by linarith)
  have hsplit :
      (∑ m ∈ range (L + 1), a m) + (∑ m ∈ Ioc L n, a m) = ∑ m ∈ range (n + 1), a m := by
    have hIco : Ioc L n = Ico (L + 1) (n + 1) := by
      ext m
      simp only [mem_Ioc, mem_Ico]
      omega
    rw [hIco, sum_range_add_sum_Ico _ (Nat.succ_le_succ hLle)]
  have hp :
      (n : ℝ) ^ n * (B + Matrix.of (fun _ _ => (n : ℝ)⁻¹)).permanent /
        (n.factorial : ℝ) = ∑ m ∈ range (n + 1), a m :=
    normalized_permanent_eq_sum_rookCoefficient B hn
  change |(n : ℝ) ^ n * (B + Matrix.of (fun _ _ => (n : ℝ)⁻¹)).permanent /
    (n.factorial : ℝ) - ∑' m, b m| ≤ _
  rw [hp, ← hsplit, ← hbs.sum_add_tsum_nat_add (L + 1)]
  let u := (∑ m ∈ range (L + 1), a m) - ∑ m ∈ range (L + 1), b m
  let v := ∑ m ∈ Ioc L n, a m
  let w := ∑' m : ℕ, b (m + (L + 1))
  have hparts : |u + v - w| ≤ |u| + |v| + |w| := by
    have h := abs_sub_le (u + v) 0 w
    rw [sub_zero, zero_sub, abs_neg] at h
    exact h.trans (add_le_add (abs_add_le u v) le_rfl)
  calc
    _ = |u + v - w| := by
      dsimp [u, v, w]
      congr 1
      ring
    _ ≤ |u| + |v| + |w| := hparts
    _ ≤ C / (n : ℝ) + 64 / (n : ℝ) + 64 / (n : ℝ) :=
      add_le_add (add_le_add hlo hahi) hbhi
    _ = _ := by ring

end NemethSeberryShu
end

-- ===== from lean/Conjectures/NemethSeberryShu.lean =====
section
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
end

-- ===== bridge to the platform definitions (new, written for this port) =====
section NSSBridge

theorem nss_circulant_eq (n : ℕ) (S : Finset (Fin (n + 1))) :
    Prove2MeCirculantPermanents.circulant (n + 1) S =
      NemethSeberryShu.binaryCirculant (p := n + 1) (S : Finset (ZMod (n + 1))) := by
  classical
  funext i j
  simp only [Prove2MeCirculantPermanents.circulant, NemethSeberryShu.binaryCirculant]
  congr 1
  apply propext
  change (∃ s ∈ S, ((i : ZMod (n + 1)).val + (s : ZMod (n + 1)).val) % (n + 1) =
      (j : ZMod (n + 1)).val) ↔ ((j : ZMod (n + 1)) - (i : ZMod (n + 1))) ∈ S
  constructor
  · rintro ⟨s, hs, h⟩
    have hij : i + s = j := Fin.ext (by rw [Fin.val_add]; exact h)
    have hji : j - i = s := by rw [← hij]; exact add_sub_cancel_left i s
    exact (congrArg (· ∈ S) hji).mpr hs
  · intro h
    refine ⟨_, h, ?_⟩
    rw [← Fin.val_add]
    simp

theorem nss_permanentValues_eq (n : ℕ) :
    Prove2MeCirculantPermanents.permanentValues (n + 1) =
      NemethSeberryShu.permanentValues (n + 1) := by
  classical
  ext v
  simp only [Prove2MeCirculantPermanents.permanentValues, NemethSeberryShu.permanentValues,
    Finset.mem_image, Finset.mem_powerset, Finset.subset_univ, true_and, Finset.mem_univ]
  constructor
  · rintro ⟨S, rfl⟩
    refine ⟨S, ?_⟩
    rw [nss_circulant_eq]
    rfl
  · rintro ⟨S, rfl⟩
    refine ⟨(show Finset (Fin (n + 1)) from S), ?_⟩
    rw [nss_circulant_eq]
    rfl

end NSSBridge

theorem solution :
    ∃ (c : ℝ) (P₀ : ℕ), 0 < c ∧ ∀ p ≥ P₀, p.Prime →
      c * (p : ℝ)^2 ≤ (Prove2MeCirculantPermanents.permanentValues p).card := by
  obtain ⟨c, hc, N, hN⟩ := NemethSeberryShu.quadratic_lower_bound
  refine ⟨c, max N 2, hc, fun p hp hprime => ?_⟩
  have h := hN ⟨p, hprime⟩ (le_trans (le_max_left _ _) hp)
  obtain ⟨n, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by have := hprime.two_le; omega⟩
  rw [nss_permanentValues_eq]
  exact h
