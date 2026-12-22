import Mathlib
import Definitions.Def_Prove2MePartitionSigns

/-
Ported from 1337isnot1337/solved-conjectures, commit 63769c6281f5d47c3a71d7af4c062648b277f25b,
files lean/Conjectures/GawronUlasPartition{Series,Cusps,Bounds,Signs}.lean, curated by OpenAI
Codex and Cinna Davis. The conjecture is Conjecture 4.3 of Maciej Gawron and Maciej Ulas. Used under the MIT License:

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

Changes for Prove2Me: the four modules merged into one file in dependency order (imports removed,
each module wrapped in its own `section`); for the platform's Lean v4.33.1 / Mathlib 0df444a,
the repository's own replay patches: `ite_eq_left h`/`ite_eq_right h` replaced by `if_pos h`/`if_neg h`
and one `dsimp [a]` made `try dsimp [a]` (Cusps), and one `simp [root, ZMod.stdAddChar_apply]`
replaced by `simpa only [root, ZMod.stdAddChar_apply] using Circle.norm_coe (ZMod.toCircle j)`
(Signs); and the final theorem `solution`, which applies `gawron_ulas_partition_signs`
(the platform's definitions unfold to the same terms as the original ones).
-/

-- ===== from lean/Conjectures/GawronUlasPartitionSeries.lean =====
section
/-!
# The signed partition series for parts `1 mod 3`

A partition is specified by the multiplicity of each allowed part. We group the
absolutely convergent sum over these partitions by total weight, and identify
it with the exponential of a Lambert series.
-/

open scoped BigOperators
open Finset

namespace GawronUlasPartitionSigns

/-- Multiplicities of the parts `3 * j + 1`, with only finitely many nonzero. -/
abbrev Multiplicities := Π₀ _ : ℕ, ℕ

def weight (p : Multiplicities) : ℕ := ∑ j ∈ p.support, (3 * j + 1) * p j

def length (p : Multiplicities) : ℕ := ∑ j ∈ p.support, p j

/-- Unordered partitions of `n` into parts congruent to `1` modulo `3`. -/
abbrev RestrictedPartition (n : ℕ) := {p : Multiplicities // weight p = n}

private theorem le_weight {p : Multiplicities} {j : ℕ} (hj : j ∈ p.support) :
    (3 * j + 1) * p j ≤ weight p := by
  unfold weight
  exact Finset.single_le_sum (f := fun i ↦ (3 * i + 1) * p i) (fun _ _ ↦ Nat.zero_le _) hj

private theorem multiplicity_le_weight (p : Multiplicities) (j : ℕ) : p j ≤ weight p := by
  by_cases hj : j ∈ p.support
  · exact (Nat.le_mul_of_pos_left _ (by omega)).trans (le_weight hj)
  · simp [DFinsupp.notMem_support_iff.mp hj]

private theorem index_lt_weight {p : Multiplicities} {j : ℕ} (hj : j ∈ p.support) :
    j < weight p := by
  have hp : 0 < p j := Nat.pos_of_ne_zero (DFinsupp.mem_support_iff.mp hj)
  have h := (Nat.le_mul_of_pos_right (3 * j + 1) hp).trans (le_weight hj)
  omega

noncomputable instance (n : ℕ) : Fintype (RestrictedPartition n) := by
  let f (p : RestrictedPartition n) (j : Fin n) : Fin (n + 1) :=
    ⟨p.val j.val, by
      have h := multiplicity_le_weight p.val j.val
      rw [p.property] at h
      exact Nat.lt_succ_of_le h⟩
  refine Fintype.ofInjective f ?_
  intro p q hpq
  apply Subtype.ext
  ext j
  by_cases hj : j < n
  · exact congrArg Fin.val (congrFun hpq ⟨j, hj⟩)
  · have hp : j ∉ p.val.support := fun h ↦ hj (p.property ▸ index_lt_weight h)
    have hq : j ∉ q.val.support := fun h ↦ hj (q.property ▸ index_lt_weight h)
    rw [DFinsupp.notMem_support_iff.mp hp, DFinsupp.notMem_support_iff.mp hq]

/-- The number with even length minus the number with odd length. -/
noncomputable def signedCount (n : ℕ) : ℤ :=
  ∑ p : RestrictedPartition n, (-1) ^ length p.val

/-- Generating function of the signed counts. -/
noncomputable def series (z : ℂ) : ℂ := ∑' n : ℕ, (signedCount n : ℂ) * z ^ n

private theorem summable_fin_prod {K A : Type*} [NormedField K] [CompleteSpace K] {n : ℕ}
    (f : Fin n → A → K) (h : ∀ i, Summable (fun a ↦ ‖f i a‖)) :
    Summable (fun a : Fin n → A ↦ ‖∏ i, f i (a i)‖) ∧
      (∑' a : Fin n → A, ∏ i, f i (a i)) = ∏ i, ∑' a, f i a := by
  classical
  induction n with
  | zero =>
    have : Unique (Fin 0 → A) := ⟨⟨Fin.elim0⟩, fun _ ↦ funext fun i ↦ i.elim0⟩
    have : Fintype (Fin 0 → A) := Fintype.ofFinite _
    refine ⟨?_, by simp⟩
    simpa using (hasSum_fintype (fun _ : Fin 0 → A ↦ (1 : ℝ))).summable
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n + 1) ↦ A)
    have htail := ih (fun i ↦ f i.succ) (fun i ↦ h i.succ)
    constructor
    · rw [← e.summable_iff]
      simpa [e, Function.comp_def, Fin.prod_univ_succ] using (h 0).mul_norm htail.1
    · rw [← e.tsum_eq, Fin.prod_univ_succ, ← htail.2,
        tsum_mul_tsum_of_summable_norm (h 0) htail.1]
      exact tsum_congr fun a ↦ by simp [e, Fin.prod_univ_succ]

private theorem summable_fintype_prod {K A ι : Type*} [NormedField K] [CompleteSpace K] [Fintype ι]
    (f : ι → A → K) (h : ∀ i, Summable (fun a ↦ ‖f i a‖)) :
    Summable (fun a : ι → A ↦ ‖∏ i, f i (a i)‖) ∧
      (∑' a : ι → A, ∏ i, f i (a i)) = ∏ i, ∑' a, f i a := by
  classical
  let e := Fintype.equivFin ι
  let E : (Fin (Fintype.card ι) → A) ≃ (ι → A) := Equiv.arrowCongr e.symm (Equiv.refl A)
  have P (a : Fin (Fintype.card ι) → A) :
      (∏ i, f i (E a i)) = ∏ i, f (e.symm i) (a i) :=
    Fintype.prod_equiv e _ _ fun i ↦ by simp [E]
  have hs := summable_fin_prod (fun i ↦ f (e.symm i)) (fun i ↦ h (e.symm i))
  refine ⟨?_, ?_⟩
  · rw [← E.summable_iff]
    simpa only [Function.comp_def, P] using hs.1
  · rw [← E.tsum_eq]
    simp only [P, hs.2]
    exact Fintype.prod_equiv e.symm _ _ fun _ ↦ rfl

private def succEquiv : ℕ ≃ {m : ℕ // m ≠ 0} where
  toFun n := ⟨n + 1, by omega⟩
  invFun m := m.val - 1
  left_inv n := by simp
  right_inv m := Subtype.ext (by have := m.property; dsimp; omega)

private theorem summable_norm_pow_pos {K : Type*} [NormedField K] {x : K} (hx : ‖x‖ < 1) :
    Summable (fun m : {m : ℕ // m ≠ 0} ↦ ‖x ^ m.val‖) := by
  rw [← succEquiv.summable_iff]
  simpa [Function.comp_def, succEquiv, pow_succ, norm_mul, norm_pow] using
    (summable_geometric_of_lt_one (norm_nonneg x) hx).mul_right ‖x‖

private theorem pow_pos_sum {K : Type*} [NormedField K] [CompleteSpace K]
    {x : K} (hx : ‖x‖ < 1) :
    (∑' m : {m : ℕ // m ≠ 0}, x ^ m.val) = x / (1 - x) := by
  rw [← succEquiv.tsum_eq]
  simp only [succEquiv, Equiv.coe_fn_mk, pow_succ]
  rw [tsum_mul_right, tsum_geometric_of_norm_lt_one hx, mul_comm, div_eq_mul_inv]

private abbrev SupportData := Σ s : Finset ℕ, ∀ _ : s, {m : ℕ // m ≠ 0}

private noncomputable abbrev partitionEquiv : Multiplicities ≃ SupportData :=
  DFinsupp.sigmaFinsetFunEquiv

private theorem term_eq_prod (z : ℂ) (p : Multiplicities) :
    (-1 : ℂ) ^ length p * z ^ weight p =
      ∏ j : (partitionEquiv p).1, (-z ^ (3 * j.val + 1)) ^ ((partitionEquiv p).2 j).val := by
  change _ = ∏ j : p.support, (-z ^ (3 * j.val + 1)) ^ p j.val
  simp only [length, weight, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  rw [Finset.prod_coe_sort p.support (fun j : ℕ ↦ (-z ^ (3 * j + 1)) ^ p j)]
  exact Finset.prod_congr rfl fun j _ ↦ by rw [pow_mul, ← mul_pow, neg_one_mul]

private theorem norm_part_lt_one {z : ℂ} (hz : ‖z‖ < 1) (j : ℕ) :
    ‖-z ^ (3 * j + 1)‖ < 1 := by
  rw [norm_neg, norm_pow]
  exact pow_lt_one₀ (norm_nonneg _) hz (by omega)

private theorem geomPart_summable {r : ℝ} (hr : 0 ≤ r) (hr' : r < 1) :
    Summable (fun j : ℕ ↦ r ^ (3 * j + 1) / (1 - r ^ (3 * j + 1))) := by
  refine ((summable_geometric_of_lt_one hr hr').div_const (1 - r)).of_nonneg_of_le
    (fun j ↦ div_nonneg (pow_nonneg hr _) (sub_nonneg.mpr (pow_le_one₀ hr hr'.le)))
    (fun j ↦ ?_)
  have h₁ : r ^ (3 * j + 1) ≤ r := by
    simpa only [pow_one] using pow_le_pow_of_le_one hr hr'.le (show 1 ≤ 3 * j + 1 by omega)
  exact div_le_div₀ (pow_nonneg hr _) (pow_le_pow_of_le_one hr hr'.le (by omega))
    (sub_pos.mpr hr') (by linarith)

private theorem partitionTerms (z : ℂ) (hz : ‖z‖ < 1) :
    Summable (fun p : Multiplicities ↦ ‖(-1 : ℂ) ^ length p * z ^ weight p‖) ∧
      (∑' p : Multiplicities, (-1 : ℂ) ^ length p * z ^ weight p) =
        ∏' j : ℕ, (1 + z ^ (3 * j + 1))⁻¹ := by
  let x (j : ℕ) := -z ^ (3 * j + 1)
  let f (s : Finset ℕ) (a : ∀ _ : s, {m : ℕ // m ≠ 0}) := ∏ j : s, x j.val ^ (a j).val
  have hpart (j : ℕ) : ‖x j‖ < 1 := norm_part_lt_one hz j
  have hs (s : Finset ℕ) := summable_fintype_prod
    (fun (j : s) (m : {m : ℕ // m ≠ 0}) ↦ x j.val ^ m.val)
    (fun j ↦ summable_norm_pow_pos (hpart j.val))
  have hn : Summable (fun a : SupportData ↦ ‖f a.1 a.2‖) := by
    rw [summable_sigma_of_nonneg (fun _ ↦ norm_nonneg _)]
    refine ⟨fun s ↦ (hs s).1, ?_⟩
    let g (j : ℕ) := ‖z‖ ^ (3 * j + 1) / (1 - ‖z‖ ^ (3 * j + 1))
    have hg (j : ℕ) : 0 ≤ g j := div_nonneg (pow_nonneg (norm_nonneg _) _)
      (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hz.le))
    have hsum (s : Finset ℕ) : (∑' a, ‖f s a‖) = ∏ j ∈ s, g j := by
      have hnr (j : ℕ) : ‖(‖x j‖ : ℝ)‖ < 1 := by simpa using hpart j
      have H := summable_fintype_prod (fun (j : s) (m : {m : ℕ // m ≠ 0}) ↦
        (‖x j.val‖ : ℝ) ^ m.val) (fun j ↦ summable_norm_pow_pos (hnr j.val))
      simp only [f, norm_prod, norm_pow]
      rw [H.2]
      simp_rw [fun j : s ↦ pow_pos_sum (hnr j.val)]
      simp only [x, norm_neg, norm_pow]
      exact Finset.prod_coe_sort s g
    simp_rw [hsum]
    exact summable_finsetProd_of_summable_nonneg hg (geomPart_summable (norm_nonneg _) hz)
  constructor
  · rw [← partitionEquiv.summable_iff] at hn
    simpa only [Function.comp_def, term_eq_prod, f, x] using hn
  · have H := partitionEquiv.tsum_eq (fun a : SupportData ↦ f a.1 a.2)
    simp only [f, x, ← term_eq_prod] at H
    rw [H]
    change (∑' a : SupportData, f a.1 a.2) = _
    rw [hn.of_norm.tsum_sigma]
    simp_rw [show ∀ s, (∑' a, f s a) = ∏ j ∈ s, x j / (1 - x j) from fun s ↦ by
      unfold f
      rw [(hs s).2]
      simp_rw [fun j : s ↦ pow_pos_sum (hpart j.val)]
      exact Finset.prod_coe_sort s (fun j ↦ x j / (1 - x j))]
    have hfun (j : ℕ) : (1 + z ^ (3 * j + 1))⁻¹ = 1 + x j / (1 - x j) := by
      have hne : 1 - x j ≠ 0 := sub_ne_zero.mpr (fun h ↦ by simpa [← h] using hpart j)
      rw [show 1 + z ^ (3 * j + 1) = 1 - x j by simp [x]]
      field_simp [hne]
      ring
    simp_rw [hfun]
    exact (tprod_one_add (by
      apply summable_finsetProd_of_summable_norm
      refine (geomPart_summable (norm_nonneg _) hz).of_nonneg_of_le (fun _ ↦ norm_nonneg _) ?_
      intro j
      rw [norm_div]
      refine div_le_div₀ (pow_nonneg (norm_nonneg z) _) (by simp [x, norm_pow]) ?_ ?_
      · simpa [x, norm_pow] using sub_pos.mpr (hpart j)
      · have hb := norm_sub_norm_le (1 : ℂ) (x j)
        simpa [x, norm_pow] using hb)).symm

theorem series_hasSum (z : ℂ) (hz : ‖z‖ < 1) :
    HasSum (fun n : ℕ ↦ (signedCount n : ℂ) * z ^ n)
      (∏' j : ℕ, (1 + z ^ (3 * j + 1))⁻¹) := by
  let f (p : Multiplicities) := (-1 : ℂ) ^ length p * z ^ weight p
  have hs := (partitionTerms z hz).1.of_norm.hasSum
  rw [(partitionTerms z hz).2] at hs
  have h := (Equiv.sigmaFiberEquiv weight).hasSum_iff.mpr hs
  refine (h.sigma (fun n ↦ hasSum_fintype (fun p : RestrictedPartition n ↦ f p.val))).congr_fun ?_
  intro n
  simp [f, signedCount, Finset.sum_mul, show ∀ p : RestrictedPartition n, weight p.val = n from
    fun p ↦ p.property]

/-- The logarithmic Lambert series, indexed by positive integers `j + 1`. -/
noncomputable def lambert (z : ℂ) : ℂ := ∑' j : ℕ,
  ((-z) ^ (j + 1) / (j + 1)) / (1 - z ^ (3 * (j + 1)))

theorem series_eq_exp_lambert (z : ℂ) (hz : ‖z‖ < 1) : series z = Complex.exp (lambert z) := by
  let f (p : ℕ × ℕ) := (-1 : ℂ) ^ (p.2 + 1) * z ^ ((3 * p.1 + 1) * (p.2 + 1)) /
    (p.2 + 1)
  have hf : Summable f := by
    apply Summable.of_norm
    have hg := summable_geometric_of_lt_one (norm_nonneg z) hz
    refine (hg.mul_of_nonneg hg (fun _ ↦ by positivity) (fun _ ↦ by positivity)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) ?_
    intro p
    have h₁ : (1 : ℝ) ≤ p.2 + 1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
    simpa only [f, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      ← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (p.2 : ℝ) + 1), ← pow_add, div_one] using
      (div_le_div₀ (pow_nonneg (norm_nonneg z) _)
        (pow_le_pow_of_le_one (norm_nonneg z) hz.le
          (show p.1 + p.2 ≤ (3 * p.1 + 1) * (p.2 + 1) by nlinarith))
        (by norm_num : (0 : ℝ) < 1) h₁ : ‖z‖ ^ _ / _ ≤ ‖z‖ ^ _ / 1)
  have hrow (i : ℕ) : (∑' j : ℕ, f (i, j)) = -Complex.log (1 + z ^ (3 * i + 1)) := by
    convert (Complex.hasSum_taylorSeries_neg_log' (norm_part_lt_one hz i)).tsum_eq using 1
    · refine tsum_congr fun j ↦ ?_
      simp only [f, neg_eq_neg_one_mul (z ^ (3 * i + 1)), mul_pow, pow_mul]
    · simp [sub_neg_eq_add]
  have hcol (j : ℕ) : (∑' i : ℕ, f (i, j)) =
      ((-z) ^ (j + 1) / (j + 1)) / (1 - z ^ (3 * (j + 1))) := by
    have hh : ‖z ^ (3 * (j + 1))‖ < 1 := by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hz (by omega)
    rw [div_eq_mul_inv, ← tsum_geometric_of_norm_lt_one hh, ← tsum_mul_left]
    refine tsum_congr fun i ↦ ?_
    simp only [f, neg_eq_neg_one_mul z, mul_pow, ← pow_mul]
    rw [show (3 * i + 1) * (j + 1) = (j + 1) + (3 * (j + 1)) * i by ring, pow_add]
    ring
  have H := hf.hasSum.prod_fiberwise (fun i ↦ (hf.prod_factor i).hasSum)
  have hlog : HasSum (fun i : ℕ ↦ -Complex.log (1 + z ^ (3 * i + 1))) (lambert z) := by
    have heq : (∑' p, f p) = lambert z := by
      rw [← (Equiv.prodComm ℕ ℕ).tsum_eq]
      change (∑' p : ℕ × ℕ, f p.swap) = _
      rw [hf.prod_symm.tsum_prod]
      exact tsum_congr hcol
    rw [← heq]
    exact H.congr_fun fun i ↦ (hrow i).symm
  have hprod := hlog.cexp
  have hp : HasProd (fun i : ℕ ↦ (1 + z ^ (3 * i + 1))⁻¹) (Complex.exp (lambert z)) := by
    refine hprod.congr_fun fun i ↦ ?_
    have hne : 1 + z ^ (3 * i + 1) ≠ 0 := by
      rw [← sub_neg_eq_add]
      exact sub_ne_zero.mpr fun h ↦ by simpa [← h] using norm_part_lt_one hz i
    simp [Complex.exp_neg, Complex.exp_log hne]
  exact (series_hasSum z hz).tsum_eq.trans hp.tprod_eq

end GawronUlasPartitionSigns
end

-- ===== from lean/Conjectures/GawronUlasPartitionCusps.lean =====
section
/-! # Boundary limits of the signed partition series -/

open Filter Complex
open scoped Topology

namespace GawronUlasPartitionSigns

noncomputable def approach (η v : ℂ) (t : ℝ) : ℂ := η * Complex.exp (-v * t)

theorem norm_approach {η v : ℂ} (hη : ‖η‖ = 1) (hv : v.re = 1) (t : ℝ) :
    ‖approach η v t‖ = Real.exp (-t) := by
  simp [approach, hη, Complex.norm_exp, Complex.mul_re, hv]

noncomputable def cuspTerm (η : ℂ) (j : ℕ) : ℂ :=
  if η ^ (3 * (j + 1)) = 1 then (-η) ^ (j + 1) / ((j : ℂ) + 1) ^ 2 else 0

noncomputable def cuspRate (η v : ℂ) : ℝ := ((∑' j, cuspTerm η j) / (3 * v)).re

private theorem summable_inv_succ_sq : Summable (fun j : ℕ ↦ ((j : ℝ) + 1)⁻¹ ^ 2) := by
  simpa only [Nat.cast_add, Nat.cast_one, inv_pow] using
    ((summable_nat_add_iff 1).2 ((Real.summable_nat_pow_inv).2 (by decide : 1 < (2 : ℕ))))

theorem norm_cuspTerm_le {η : ℂ} (hη : ‖η‖ = 1) (j : ℕ) :
    ‖cuspTerm η j‖ ≤ ((j : ℝ) + 1)⁻¹ ^ 2 := by
  unfold cuspTerm
  split_ifs
  · simp [norm_pow, hη, ← Complex.ofReal_natCast, ← Complex.ofReal_one,
      ← Complex.ofReal_add, Complex.norm_real, abs_of_nonneg (by positivity : 0 ≤ (j : ℝ) + 1)]
  · simpa only [norm_zero] using sq_nonneg (((j : ℝ) + 1)⁻¹)

theorem summable_cuspTerm {η : ℂ} (hη : ‖η‖ = 1) : Summable (cuspTerm η) :=
  (summable_inv_succ_sq.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (norm_cuspTerm_le hη)).of_norm

private theorem approach_pow (η v : ℂ) (t : ℝ) (n : ℕ) :
    approach η v t ^ n = η ^ n * Complex.exp (-(n : ℂ) * v * t) := by
  rw [approach, mul_pow, ← Complex.exp_nat_mul]
  congr 2
  ring

private noncomputable def scaledTerm (η v : ℂ) (t : ℝ) (j : ℕ) : ℂ :=
  (t : ℂ) * (((-approach η v t) ^ (j + 1) / (j + 1)) /
    (1 - approach η v t ^ (3 * (j + 1))))

private theorem tendsto_exp_slope (a : ℂ) :
    Tendsto (fun z : ℂ ↦ (1 - Complex.exp (-a * z)) / z) (𝓝[≠] 0) (𝓝 a) := by
  have h : HasDerivAt (fun z : ℂ ↦ 1 - Complex.exp (-a * z)) a 0 := by
    simpa using (((hasDerivAt_id (0 : ℂ)).const_mul (-a)).cexp.const_sub 1)
  simpa [div_eq_mul_inv, mul_comm, smul_eq_mul] using h.tendsto_slope_zero

private theorem tendsto_ofReal_right : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] 0) (𝓝[≠] 0) := by
  rw [tendsto_nhdsWithin_iff]
  refine ⟨Complex.continuous_ofReal.continuousAt.continuousWithinAt, ?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact fun h ↦ (ne_of_gt ht) (Complex.ofReal_eq_zero.mp h)

private theorem tendsto_scaledTerm (η v : ℂ) (hv : v.re = 1) (j : ℕ) :
    Tendsto (fun t ↦ scaledTerm η v t j) (𝓝[>] 0) (𝓝 (cuspTerm η j / (3 * v))) := by
  let a : ℂ := (3 * ((j : ℂ) + 1)) * v
  have hvne : v ≠ 0 := fun h ↦ by simp [h] at hv
  have hn : (j : ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  have hane : a ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) hn) hvne
  have ht : Tendsto (fun t : ℝ ↦ (t : ℂ)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_ofReal_right.mono_right nhdsWithin_le_nhds
  have hz : Tendsto (approach η v) (𝓝[>] 0) (𝓝 η) := by
    change Tendsto (fun t : ℝ ↦ η * Complex.exp (-v * t)) (𝓝[>] 0) (𝓝 η)
    simpa using ((tendsto_const_nhds.mul ht).cexp.const_mul η :
      Tendsto (fun t : ℝ ↦ η * Complex.exp (-v * t)) _ (𝓝 (η * Complex.exp (-v * 0))))
  have hnum := (hz.neg.pow (j + 1)).div_const ((j : ℂ) + 1)
  by_cases h : η ^ (3 * (j + 1)) = 1
  · have H := hnum.div ((tendsto_exp_slope a).comp tendsto_ofReal_right) hane
    have hlim : (-η) ^ (j + 1) / ((j : ℂ) + 1) / a = cuspTerm η j / (3 * v) := by
      simp only [cuspTerm, if_pos h, div_div]
      congr 1
      try dsimp [a]
      ring
    rw [hlim] at H
    refine H.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    change ((-approach η v t) ^ (j + 1) / ((j : ℂ) + 1)) /
      ((1 - Complex.exp (-a * t)) / (t : ℂ)) = _
    rw [scaledTerm, approach_pow, h, one_mul]
    have ha : -(↑(3 * (j + 1)) : ℂ) * v * t = -a * t := by simp [a, Nat.cast_mul]
    rw [ha, div_div_eq_mul_div, mul_comm, mul_div_assoc]
  · have H := (ht.mul hnum).div ((hz.pow (3 * (j + 1))).const_sub 1) (sub_ne_zero.mpr (Ne.symm h))
    simpa only [scaledTerm, cuspTerm, if_neg h, zero_mul, zero_div, Pi.div_def,
      mul_div_assoc] using H

private theorem scaledTerm_bound {η v : ℂ} (hη : ‖η‖ = 1) (hv : v.re = 1)
    {t : ℝ} (ht : 0 < t) (j : ℕ) : ‖scaledTerm η v t j‖ ≤ ((j : ℝ) + 1)⁻¹ ^ 2 := by
  let n : ℝ := j + 1
  let u : ℝ := n * t
  have hn : 0 < n := by dsimp [n]; positivity
  have hu : 0 < u := mul_pos hn ht
  have hnorm (m : ℕ) : ‖approach η v t ^ m‖ = Real.exp (-(m : ℝ) * t) := by
    rw [norm_pow, norm_approach hη hv, ← Real.exp_nat_mul]
    congr 1
    ring
  have hb : 1 - Real.exp (-3 * u) ≤ ‖1 - approach η v t ^ (3 * (j + 1))‖ := by
    have H := norm_sub_norm_le (1 : ℂ) (approach η v t ^ (3 * (j + 1)))
    rw [norm_one, hnorm] at H
    convert H using 3
    push_cast
    simp [u, n]
    ring
  have hden : 0 < 1 - Real.exp (-3 * u) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have he : u * Real.exp (-u) ≤ 1 - Real.exp (-3 * u) := by
    have hh : u ≤ Real.exp u - Real.exp (-2 * u) := by
      have h₁ := Real.add_one_le_exp u
      have h₂ : Real.exp (-2 * u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      linarith
    have heq : Real.exp (-3 * u) * Real.exp u = Real.exp (-2 * u) := by
      rw [← Real.exp_add]
      congr 1
      ring
    apply (le_of_mul_le_mul_right · (Real.exp_pos u))
    rw [sub_mul, one_mul, heq, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    exact hh
  have hnum : ‖(-approach η v t) ^ (j + 1)‖ = Real.exp (-(↑(j + 1) : ℝ) * t) := by
    rw [norm_pow, norm_neg, ← norm_pow, hnorm]
  rw [scaledTerm, norm_mul, norm_div, norm_div, hnum, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos ht]
  have hnc : ‖(j : ℂ) + 1‖ = n := by
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hn]
  rw [hnc]
  change t * (Real.exp (-(↑(j + 1) : ℝ) * t) / n /
    ‖1 - approach η v t ^ (3 * (j + 1))‖) ≤ n⁻¹ ^ 2
  rw [show -(↑(j + 1) : ℝ) * t = -u by push_cast; dsimp [u, n]; ring]
  calc
    _ ≤ t * (Real.exp (-u) / n / (1 - Real.exp (-3 * u))) := by gcongr
    _ = (u * Real.exp (-u) / (1 - Real.exp (-3 * u))) * n⁻¹ ^ 2 := by
      field_simp
      simp [u]
      ring
    _ ≤ 1 * n⁻¹ ^ 2 := mul_le_mul_of_nonneg_right ((div_le_one hden).mpr he) (sq_nonneg _)
    _ = _ := one_mul _

theorem tendsto_cuspRate {η v : ℂ} (hη : ‖η‖ = 1) (hv : v.re = 1) :
    Tendsto (fun t : ℝ ↦ t * Real.log ‖series (approach η v t)‖) (𝓝[>] 0) (𝓝 (cuspRate η v)) := by
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have H := tendsto_tsum_of_dominated_convergence summable_inv_succ_sq (tendsto_scaledTerm η v hv)
    (Filter.Eventually.mono hpos fun _ ht j ↦ scaledTerm_bound hη hv ht j)
  have HR := Complex.continuous_re.continuousAt.tendsto.comp H
  rw [tsum_div_const] at HR
  refine HR.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  have hz : ‖approach η v t‖ < 1 := by
    rw [norm_approach hη hv]
    exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)
  rw [Function.comp_apply, series_eq_exp_lambert _ hz, Complex.norm_exp, Real.log_exp]
  unfold scaledTerm
  rw [tsum_mul_left, ← lambert, Complex.re_ofReal_mul]

end GawronUlasPartitionSigns
end

-- ===== from lean/Conjectures/GawronUlasPartitionBounds.lean =====
section
/-!
# Separation of radial and oblique rates

For parts `1 mod 3`, the growth-rate series can be bounded by a few terms
and a telescoping majorant. No evaluation of the dilogarithm is needed.
-/

open Filter Complex Finset
open scoped Topology

namespace GawronUlasPartitionSigns

private theorem tail_bound {η : ℂ} (hη : ‖η‖ = 1) {N : ℕ} (hN : 0 < N) :
    ‖∑' j : ℕ, cuspTerm η (j + N)‖ ≤ 1 / (N : ℝ) := by
  have hs := (summable_cuspTerm hη).comp_injective (add_left_injective N)
  have hn := hs.norm
  refine (norm_tsum_le_tsum_norm hn).trans ?_
  apply le_of_tendsto hn.hasSum.tendsto_sum_nat
  apply Eventually.of_forall
  intro m
  have hm (j : ℕ) : ‖cuspTerm η (j + N)‖ ≤
      (1 / ((j : ℝ) + N)) - (1 / ((j : ℝ) + N + 1)) := by
    refine (norm_cuspTerm_le hη _).trans ?_
    have hpos : (0 : ℝ) < (j : ℝ) + N := by positivity
    push_cast
    field_simp [hpos.ne', (show (0 : ℝ) < (j : ℝ) + N + 1 by positivity).ne']
    nlinarith
  have H (k : ℕ) : (∑ j ∈ range k, ‖cuspTerm η (j + N)‖) ≤
      1 / (N : ℝ) - 1 / ((k : ℝ) + N) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, Nat.cast_succ]
      rw [show (k : ℝ) + 1 + N = (k : ℝ) + N + 1 by ring]
      linarith [hm k]
  exact (H m).trans (sub_le_self _ (by positivity))

private theorem partial_re_bound {η : ℂ} (hη : ‖η‖ = 1) {N : ℕ} (hN : 0 < N) :
    (∑' j, cuspTerm η j).re ≤ (∑ j ∈ range N, cuspTerm η j).re + 1 / (N : ℝ) := by
  rw [← (summable_cuspTerm hη).sum_add_tsum_nat_add N, Complex.add_re]
  exact add_le_add le_rfl ((Complex.re_le_norm _).trans (tail_bound hη hN))

private theorem cuspTerm_cube {η : ℂ} (h : η ^ 3 = 1) (j : ℕ) :
    cuspTerm η j = (-η) ^ (j + 1) / ((j : ℂ) + 1) ^ 2 := by
  simp [cuspTerm, pow_mul, h]

private theorem cube_sq {η : ℂ} (hη : ‖η‖ = 1) (h3 : η ^ 3 = 1) :
    η ^ 2 = starRingEnd ℂ η := by
  have hne : η ≠ 0 := by intro h; simp [h] at hη
  have H : η * η ^ 2 = η * starRingEnd ℂ η := by
    rw [← pow_succ', h3, Complex.mul_conj, Complex.normSq_eq_norm_sq, hη]
    norm_num
  exact mul_left_cancel₀ hne H

private theorem cube_re {η : ℂ} (hη : ‖η‖ = 1) (h3 : η ^ 3 = 1) (hne : η ≠ 1) :
    η.re = -1 / 2 := by
  have h : (η - 1) * (η ^ 2 + η + 1) = 0 := by linear_combination h3
  have h' := (mul_eq_zero.mp h).resolve_left (sub_ne_zero.mpr hne)
  have H := congrArg Complex.re h'
  rw [cube_sq hη h3] at H
  simp only [Complex.add_re, Complex.conj_re, Complex.one_re, Complex.zero_re] at H
  linarith

theorem radial_rate_le {η : ℂ} (hη : ‖η‖ = 1) : cuspRate η 1 ≤ 1 / 6 := by
  suffices H : (∑' j, cuspTerm η j).re ≤ 1 / 2 by
    simp only [cuspRate, mul_one, Complex.div_re]
    norm_num [Complex.normSq_ofNat] at *
    linarith
  by_cases h3 : η ^ 3 = 1
  · by_cases he : η = 1
    · subst η
      have H := partial_re_bound hη (N := 1) (by decide)
      norm_num [sum_range_succ, cuspTerm_cube h3] at H ⊢
      linarith
    · have hre := cube_re hη h3 he
      have h₂ : (-η) ^ 2 = starRingEnd ℂ η := (neg_sq η).trans (cube_sq hη h3)
      have h₃ : (-η) ^ 3 = -1 := by rw [neg_pow, h3]; norm_num
      have h₄ : (-η) ^ 4 = η := by rw [show (4 : ℕ) = 3 + 1 by decide, pow_succ, h₃]; simp
      have H := partial_re_bound hη (N := 4) (by decide)
      simp_rw [cuspTerm_cube h3] at H ⊢
      norm_num [sum_range_succ, h₂, h₃, h₄, Complex.div_re,
        Complex.normSq_ofNat, hre] at H
      linarith
  · by_cases h6 : η ^ 6 = 1
    · have hs : η ^ 3 = -1 := by
        have he : (η ^ 3) ^ 2 = 1 := by rw [← pow_mul]; exact h6
        exact (sq_eq_one_iff.mp he).resolve_left h3
      have hnorm (j : ℕ) : ‖cuspTerm η j‖ ≤
          if Even (j + 1) then ((j : ℝ) + 1)⁻¹ ^ 2 else 0 := by
        split_ifs with hj
        · exact norm_cuspTerm_le hη j
        · have ho : Odd (j + 1) := Nat.not_even_iff_odd.mp hj
          norm_num [cuspTerm, pow_mul, hs, ho.neg_one_pow]
      have H := partial_re_bound hη (N := 7) (by decide)
      have H' : (∑ j ∈ range 7, cuspTerm η j).re ≤
          ∑ j ∈ range 7, if Even (j + 1) then ((j : ℝ) + 1)⁻¹ ^ 2 else 0 := by
        rw [Complex.re_sum]
        exact sum_le_sum fun j _ ↦ (Complex.re_le_norm _).trans (hnorm j)
      refine H.trans ((add_le_add H' le_rfl).trans ?_)
      norm_num [sum_range_succ, Nat.even_iff]
    · have H := partial_re_bound hη (N := 2) (by decide)
      simpa [sum_range_succ, cuspTerm, h3, h6] using H

/-- The cube root with negative imaginary part, used for the oblique path. -/
noncomputable def obliqueRoot : ℂ := ⟨-1 / 2, -√(3 : ℝ) / 2⟩

private theorem root_sq : obliqueRoot ^ 2 = starRingEnd ℂ obliqueRoot := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  apply Complex.ext <;> simp [pow_two, Complex.mul_re, Complex.mul_im, obliqueRoot] <;> nlinarith

theorem norm_obliqueRoot : ‖obliqueRoot‖ = 1 := by
  have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have H : ‖obliqueRoot‖ ^ 2 = 1 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [obliqueRoot]
    nlinarith
  nlinarith [norm_nonneg obliqueRoot]

private theorem root_cube : obliqueRoot ^ 3 = 1 := by
  rw [pow_succ, root_sq, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_obliqueRoot]
  norm_num

theorem oblique_rate_gt : 1 / 6 < cuspRate obliqueRoot (1 + I) := by
  have h₂ : (-obliqueRoot) ^ 2 = starRingEnd ℂ obliqueRoot := (neg_sq _).trans root_sq
  have h₃ : (-obliqueRoot) ^ 3 = -1 := by rw [neg_pow, root_cube]; norm_num
  have h₄ : (-obliqueRoot) ^ 4 = obliqueRoot := by rw [pow_succ, h₃]; simp
  have h₅ : (-obliqueRoot) ^ 5 = -starRingEnd ℂ obliqueRoot := by
    rw [pow_succ, h₄, mul_neg, ← pow_two, root_sq]
  have h₆ : (-obliqueRoot) ^ 6 = 1 := by rw [show (6 : ℕ) = 3 * 2 by decide, pow_mul, h₃]; norm_num
  let d : ℂ := 3 * (1 + I)
  have hdiv (z : ℂ) : (z / d).re = (z.re + z.im) / 6 := by
    norm_num [d, Complex.div_re, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
    ring
  have hd : 4 ≤ ‖d‖ := by
    have H : ‖d‖ ^ 2 = 18 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      norm_num [d, Complex.mul_re, Complex.mul_im]
    nlinarith [norm_nonneg d]
  have hpart : (5 / 24 : ℝ) < ((∑ j ∈ range 6, cuspTerm obliqueRoot j) / d).re := by
    have hs := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
    have hlow : (17 / 10 : ℝ) < √(3 : ℝ) := by nlinarith [Real.sqrt_nonneg (3 : ℝ)]
    rw [hdiv]
    simp_rw [cuspTerm_cube root_cube]
    norm_num [sum_range_succ, h₂, h₃, h₄, h₅, h₆, Complex.div_re, Complex.div_im,
      Complex.normSq_ofNat]
    simp [obliqueRoot]
    linarith
  have htail : ‖(∑' j : ℕ, cuspTerm obliqueRoot (j + 6)) / d‖ ≤ 1 / 24 := by
    rw [norm_div]
    calc
      _ ≤ (1 / 6) / 4 := div_le_div₀ (by positivity) (by
        simpa using tail_bound norm_obliqueRoot (N := 6) (by decide)) (by norm_num) hd
      _ = _ := by norm_num
  have htailRe := (abs_le.mp (Complex.abs_re_le_norm
    ((∑' j : ℕ, cuspTerm obliqueRoot (j + 6)) / d))).1
  change _ < ((∑' j, cuspTerm obliqueRoot j) / d).re
  rw [← (summable_cuspTerm norm_obliqueRoot).sum_add_tsum_nat_add 6, add_div, Complex.add_re]
  linarith

end GawronUlasPartitionSigns
end

-- ===== from lean/Conjectures/GawronUlasPartitionSigns.lean =====
section
/-!
# Gawron–Ulas, Conjecture 4.3

Eventual periodicity of the signs would express the absolute-coefficient
series as a finite linear combination of radial evaluations, up to a bounded
polynomial. This contradicts the strictly larger oblique growth rate.
-/

open Filter Complex Finset
open scoped Topology

namespace GawronUlasPartitionSigns

private theorem periodic_eq_of_mod_eq {f : ℕ → ℤ} {q N : ℕ}
    (h : ∀ n ≥ N, f (n + q) = f n) {i j : ℕ} (hi : N ≤ i) (hj : N ≤ j)
    (hmod : i % q = j % q) : f i = f j := by
  have hr (m : ℕ) (hm : N ≤ m) (k : ℕ) : f (m + q * k) = f m := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, h _ (le_trans hm (Nat.le_add_right _ _)), ih]
  have hh : i + q * (j / q) = j + q * (i / q) := by
    have h₁ := Nat.mod_add_div i q
    have h₂ := Nat.mod_add_div j q
    omega
  rw [← hr i hi (j / q), hh, hr j hj]

private noncomputable def root {q : ℕ} [NeZero q] (j : ZMod q) : ℂ := ZMod.stdAddChar j

private theorem norm_root {q : ℕ} [NeZero q] (j : ZMod q) : ‖root j‖ = 1 := by
  simpa only [root, ZMod.stdAddChar_apply] using Circle.norm_coe (ZMod.toCircle j)

private noncomputable def mode {q : ℕ} [NeZero q] (s : ZMod q → ℂ) (j : ZMod q) : ℂ :=
  (q : ℂ)⁻¹ * ZMod.dft s j

private theorem expand_modes {q : ℕ} [NeZero q] (s : ZMod q → ℂ) (n : ℕ) :
    s (n : ZMod q) = ∑ j : ZMod q, mode s j * root j ^ n := by
  have h := congrFun (ZMod.dft.symm_apply_apply s) (n : ZMod q)
  rw [ZMod.invDFT_apply] at h
  rw [← h, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun j _ ↦ ?_
  have H := (ZMod.stdAddChar (N := q)).map_nsmul_eq_pow n j
  rw [nsmul_eq_mul, mul_comm] at H
  rw [root, ← H]
  simp only [mode, smul_eq_mul]
  ring

private theorem hasSum_weighted {q : ℕ} [NeZero q] (s : ZMod q → ℂ) {r : ℝ}
    (hr : 0 ≤ r) (hr' : r < 1) :
    HasSum (fun n : ℕ ↦ s n * (signedCount n : ℂ) * (r : ℂ) ^ n)
      (∑ j : ZMod q, mode s j * series (root j * r)) := by
  have h (j : ZMod q) : ‖root j * (r : ℂ)‖ < 1 := by
    simpa [norm_mul, norm_root, Real.norm_eq_abs, abs_of_nonneg hr] using hr'
  have hs (j : ZMod q) : HasSum (fun n : ℕ ↦ mode s j *
       ((signedCount n : ℂ) * (root j * r) ^ n)) (mode s j * series (root j * r)) := by
    have H := series_hasSum _ (h j)
    rw [← H.tsum_eq] at H
    exact H.mul_left _
  refine (hasSum_sum (s := Finset.univ) fun j _ ↦ hs j).congr_fun ?_
  intro n
  rw [expand_modes s n, sum_mul, sum_mul]
  refine sum_congr rfl fun j _ ↦ ?_
  rw [mul_pow]
  ring

private noncomputable def correction {q : ℕ} [NeZero q] (s : ZMod q → ℂ) (n : ℕ) : ℂ :=
  ((signedCount n).natAbs : ℂ) - s n * (signedCount n : ℂ)

private theorem bound_by_radial {q : ℕ} [NeZero q] {N : ℕ} (s : ZMod q → ℂ)
    (h : ∀ n ≥ N, s n = ((signedCount n).sign : ℂ)) {z : ℂ} (hz : ‖z‖ < 1) :
    ‖series z‖ ≤ (∑ n ∈ range N, ‖correction s n‖) +
      ∑ j : ZMod q, ‖mode s j‖ * ‖series (root j * (‖z‖ : ℂ))‖ := by
  let r := ‖z‖
  have hr : 0 ≤ r := norm_nonneg z
  have hzero (n : ℕ) (hn : N ≤ n) : correction s n = 0 := by
    rw [correction, h n hn, ← Int.cast_mul, Int.sign_mul_self_eq_natAbs, Int.cast_natCast, sub_self]
  have hc : HasSum (fun n : ℕ ↦ correction s n * (r : ℂ) ^ n)
      (∑ n ∈ range N, correction s n * (r : ℂ) ^ n) := by
    refine hasSum_sum_of_ne_finset_zero ?_
    intro n hn
    rw [hzero n (Nat.le_of_not_gt (fun hl ↦ hn (mem_range.mpr hl))), zero_mul]
  have H := ((hasSum_weighted s hr hz).add hc).congr_fun (g := fun n : ℕ ↦
    ((signedCount n).natAbs : ℂ) * (r : ℂ) ^ n) fun n ↦ by unfold correction; ring
  have H' := (Complex.hasSum_re H).congr_fun (g := fun n : ℕ ↦
      ‖(signedCount n : ℂ) * z ^ n‖) fun n ↦ by
    rw [norm_mul, norm_pow, Complex.norm_intCast, ← Int.cast_abs, ← Int.natCast_natAbs,
      Int.cast_natCast, ← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  calc
    ‖series z‖ ≤ ∑' n : ℕ, ‖(signedCount n : ℂ) * z ^ n‖ := norm_tsum_le_tsum_norm H'.summable
    _ = _ := H'.tsum_eq
    _ ≤ _ := Complex.re_le_norm _
    _ ≤ ‖∑ j : ZMod q, mode s j * series (root j * (r : ℂ))‖ +
        ‖∑ n ∈ range N, correction s n * (r : ℂ) ^ n‖ := norm_add_le _ _
    _ ≤ _ := by
      rw [add_comm]
      apply add_le_add
      · refine (norm_sum_le _ _).trans (sum_le_sum fun n _ ↦ ?_)
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ hr hz.le)
      · simpa only [norm_mul] using norm_sum_le (Finset.univ : Finset (ZMod q))
          (fun j ↦ mode s j * series (root j * (r : ℂ)))

private theorem approach_mem_disk {η v : ℂ} (hη : ‖η‖ = 1) (hv : v.re = 1) {t : ℝ}
    (ht : 0 < t) : ‖approach η v t‖ < 1 := by
  rw [norm_approach hη hv]
  exact Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr ht)

private theorem norm_series_approach_pos {η v : ℂ} (hη : ‖η‖ = 1) (hv : v.re = 1)
    {t : ℝ} (ht : 0 < t) : 0 < ‖series (approach η v t)‖ := by
  rw [series_eq_exp_lambert _ (approach_mem_disk hη hv ht), Complex.norm_exp]
  exact Real.exp_pos _

private theorem radial_eventually {η : ℂ} (hη : ‖η‖ = 1) {u : ℝ} (hu : 1 / 6 < u) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ‖series (η * (Real.exp (-t) : ℂ))‖ ≤ Real.exp (u / t) := by
  have H := (tendsto_order.1 (tendsto_cuspRate hη Complex.one_re)).2 _
    ((radial_rate_le hη).trans_lt hu)
  filter_upwards [H, self_mem_nhdsWithin] with t h (ht : 0 < t)
  have hp := norm_series_approach_pos hη Complex.one_re ht
  have he : approach η 1 t = η * (Real.exp (-t) : ℂ) := by simp [approach, Complex.ofReal_exp]
  rw [← he]
  exact (Real.log_le_iff_le_exp hp).mp ((le_div_iff₀ ht).2 (by simpa only [mul_comm] using h.le))

/-- Gawron–Ulas, Conjecture 4.3: the signed restricted partition counts do not even
have eventually periodic signs. -/
theorem gawron_ulas_partition_signs :
    ¬ ∃ q : ℕ, 0 < q ∧ ∃ N : ℕ, ∀ n ≥ N,
      (signedCount (n + q)).sign = (signedCount n).sign := by
  rintro ⟨q, hq, N, h⟩
  have : NeZero q := ⟨hq.ne'⟩
  let s (j : ZMod q) : ℂ := ((signedCount (j.val + N * q)).sign : ℂ)
  have hs (n : ℕ) (hn : N ≤ n) : s n = ((signedCount n).sign : ℂ) := by
    have hNq : N ≤ N * q := Nat.le_mul_of_pos_right _ hq
    have hm : (n : ZMod q).val + N * q ≥ N := hNq.trans (Nat.le_add_left _ _)
    have hmod : ((n : ZMod q).val + N * q) % q = n % q := by
      rw [ZMod.val_natCast, Nat.add_mul_mod_self_right, Nat.mod_mod]
    simp only [s]
    rw [periodic_eq_of_mod_eq (f := fun m ↦ (signedCount m).sign) h hm hn hmod]
  obtain ⟨u, hu, hu'⟩ := exists_between oblique_rate_gt
  have hu0 : 0 < u := lt_trans (by norm_num) hu
  let C := ∑ n ∈ range N, ‖correction s n‖
  let W := ∑ j : ZMod q, ‖mode s j‖
  let K := 1 + C + W
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hW : 0 ≤ W := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hK : 0 < K := by dsimp [K]; linarith
  have H : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ j : ZMod q,
      ‖series (root j * (Real.exp (-t) : ℂ))‖ ≤ Real.exp (u / t) := by
    rw [Filter.eventually_all]
    exact fun j ↦ radial_eventually (norm_root j) hu
  have hv : (1 + I : ℂ).re = 1 := by simp
  have HB : ∀ᶠ t : ℝ in 𝓝[>] 0, t * Real.log ‖series (approach obliqueRoot (1 + I) t)‖ ≤
      t * Real.log K + u := by
    filter_upwards [H, self_mem_nhdsWithin] with t ht (ht' : 0 < t)
    let z := approach obliqueRoot (1 + I) t
    have hz : ‖z‖ < 1 := approach_mem_disk norm_obliqueRoot hv ht'
    have hp : 0 < ‖series z‖ := norm_series_approach_pos norm_obliqueRoot hv ht'
    have hB := bound_by_radial s hs hz
    have hz' : ‖z‖ = Real.exp (-t) := norm_approach norm_obliqueRoot hv t
    rw [hz'] at hB
    have hE : 1 ≤ Real.exp (u / t) := Real.one_le_exp_iff.mpr (div_nonneg hu0.le ht'.le)
    have hB' : ‖series z‖ ≤ K * Real.exp (u / t) := by
      calc
        _ ≤ C + ∑ j : ZMod q, ‖mode s j‖ * ‖series (root j * (Real.exp (-t) : ℂ))‖ := hB
        _ ≤ C + W * Real.exp (u / t) := by
          unfold W
          rw [sum_mul]
          exact add_le_add le_rfl (sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left (ht j) (norm_nonneg _))
        _ ≤ K * Real.exp (u / t) := by
          dsimp [K]
          nlinarith [mul_le_mul_of_nonneg_left hE hC, Real.exp_pos (u / t)]
    have hl := Real.log_le_log hp hB'
    rw [Real.log_mul hK.ne' (Real.exp_ne_zero _), Real.log_exp] at hl
    have hl' := mul_le_mul_of_nonneg_left hl ht'.le
    rwa [mul_add, mul_div_cancel₀ _ ht'.ne'] at hl'
  have hlim : Tendsto (fun t : ℝ ↦ t * Real.log K + u) (𝓝[>] 0) (𝓝 u) := by
    have hh : Tendsto (fun t : ℝ ↦ t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa using (hh.mul_const (Real.log K)).add_const u
  exact (not_le_of_gt hu') (le_of_tendsto_of_tendsto
    (tendsto_cuspRate norm_obliqueRoot hv) hlim HB)

end GawronUlasPartitionSigns
end

open Prove2MePartitionSigns

open scoped BigOperators

theorem solution :
    ¬ ∃ q : ℕ, 0 < q ∧ ∃ N : ℕ, ∀ n ≥ N,
      (signedCount (n+q)).sign = (signedCount n).sign :=
  GawronUlasPartitionSigns.gawron_ulas_partition_signs
