import Definitions.Def_Prove2MeLiChromaticCoefficient
import Mathlib
import Definitions.Def_Prove2MeLiChromaticCoefficient_SC_defs
import Theorems.Thm_Prove2MeLiChromaticCoefficient_SC_LiFinal_all_partition_types
import Theorems.Thm_Prove2MeLiChromaticCoefficient_SC_LiNegativeCoefficient_coefficient_eq
/-
Ported from 1337isnot1337/solved-conjectures, commit 63769c6281f5d47c3a71d7af4c062648b277f25b
(results/li-coefficient-sign): the 43 modules lean/Conjectures/Li*.lean in the import closure of
LiCounterexample.lean and LiNegativeCoefficient.lean. Collection curated by OpenAI Codex and Cinna Davis;
the original 38-module development is by aadrianvv (PR #35), the six further modules and the verification
were coordinated in issues #39, #40 and #41. Used under the MIT License:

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

Changes for Prove2Me: imports removed; the modules concatenated in import order, each in a `section`, and
wrapped in `namespace Prove2MeLiChromaticCoefficient.SC`; backports for Lean v4.33.1 / Mathlib 0df444a3:
`ite_eq_left`/`ite_eq_right`/`dite_eq_left`/`dite_eq_right` with a condition argument renamed
`if_pos`/`if_neg`/`dif_pos`/`dif_neg`; two `esymm` zero cases closed by
`simp [Multiset.esymm, Multiset.powersetCard_zero_left]`; one `decide` made `decide +kernel`;
`Finsupp.notMem_support_iff` -> `MvPolynomial.notMem_support_iff`, `AddMonoidAlgebra.coeff_zero` ->
`MvPolynomial.coeff_zero`; `Matrix.cons_val_one`, `Matrix.cons_val_two`, `Matrix.head_cons` added to some
simp sets; a `variable {V : Type*}` line added; `Dual.ext` goals given a `simp +decide` first attempt; the three
`_of_card` corollaries of LiNegativeCoefficient (unused here) removed. The proof is split into Prove2Me items
by skeleton subtraction: this file is the source text with every declaration outside it deleted.
New in this port (not part of the source): the section `LiP` (bridge to the platform's statement: weighted
homogeneity of elementary coordinates in `Fin n`, N-colour coordinates as a rename of the 31-colour ones,
integer coordinates, the coefficient map on shapes, the platform's tree equals `Li.T`, connected partitions
<-> `IsPartition`/`ConnIn`) and the final `theorem solution`.
-/
-- [fp_sc2] Prove2Me split of the solved-conjectures proof (see the credit and licence comment below).
-- Solution: generated from the source by skeleton subtraction (declarations outside this piece deleted;
-- namespaces, sections, `open`, `variable` lines kept verbatim). The bridge to the platform statement (new) follows the source part.
set_option autoImplicit false
set_option linter.all false
set_option linter.unusedVariables false
set_option maxErrors 100000
set_option Elab.async false
namespace Prove2MeLiChromaticCoefficient.SC
-- [split: register the source namespaces, so that `open` lines find them when their declarations live in other files]
namespace Dual end Dual
namespace Dual.mk end Dual.mk
namespace Li end Li
namespace Li.LiBridge end Li.LiBridge
namespace Li.LiFinal325 end Li.LiFinal325
namespace Li.LiFinal325.IsBlock2 end Li.LiFinal325.IsBlock2
namespace Li.LiFinal325.IsMatchingOf end Li.LiFinal325.IsMatchingOf
namespace Li.LiTriples2 end Li.LiTriples2
namespace LiBridge end LiBridge
namespace LiCoefficientExtraction end LiCoefficientExtraction
namespace LiCompute end LiCompute
namespace LiCounterexample end LiCounterexample
namespace LiElim end LiElim
namespace LiEmap end LiEmap
namespace LiEvaluation end LiEvaluation
namespace LiFinal end LiFinal
namespace LiFull end LiFull
namespace LiInterpolation end LiInterpolation
namespace LiMonomial end LiMonomial
namespace LiNegativeCoefficient end LiNegativeCoefficient
namespace LiTrunc end LiTrunc
namespace LiWeighted end LiWeighted
namespace instDecidableEqDual end instDecidableEqDual
namespace instReprDual end instReprDual
-- ===== from lean/Conjectures/LiTrunc.lean =====
section
/-!
# The `t^2 = 0` truncation bridge

This file relates the coefficient of `t` in a polynomial over `ℚ` to the
`ε`-component of its image in the dual numbers `ℚ[ε]/(ε^2)`, and shows that
this truncation commutes with polynomial evaluation.  It is the bridge
between the exact `ℚ[t]` specialization and the finite dual-number
computation.
-/

open Polynomial MvPolynomial
open scoped BigOperators

namespace LiTrunc




















lemma inr_one_pow_add_two (n : ℕ) :
    ((TrivSqZeroExt.inr (1 : ℚ) : TZ) ^ (n + 2)) = 0 := by
  induction n with
  | zero => simp [pow_two]
  | succ n ih =>
      rw [show n + 1 + 2 = (n + 2) + 1 by omega, pow_succ, ih, zero_mul]



/-- The `ε`-component of the truncation is the coefficient of `t`. -/
theorem snd_truncAlg (p : Polynomial ℚ) :
    (truncAlg p).snd = p.coeff 1 := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      rw [map_add, TrivSqZeroExt.snd_add, hp, hq, Polynomial.coeff_add]
  | monomial n a =>
      rw [truncAlg, Polynomial.eval₂AlgHom_apply, Polynomial.eval₂_monomial,
        Polynomial.coeff_monomial]
      cases n with
      | zero =>
          simp [TrivSqZeroExt.algebraMap_eq_inl]
      | succ n =>
          cases n with
          | zero =>
              simp [TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.snd_mul]
          | succ n =>
              rw [inr_one_pow_add_two, mul_zero]
              simp



/-- Truncation commutes with multivariate polynomial evaluation. -/
theorem truncAlg_aeval (w : Fin 3 → Polynomial ℚ) (g : MvPolynomial (Fin 3) ℚ) :
    truncAlg (MvPolynomial.aeval w g) =
      MvPolynomial.aeval (fun i => truncAlg (w i)) g := by
  have h : (truncAlg.comp (MvPolynomial.aeval w) : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] TZ)
      = MvPolynomial.aeval (fun i => truncAlg (w i)) := by
    rw [MvPolynomial.aeval_unique (truncAlg.comp (MvPolynomial.aeval w))]
    congr 1
    funext i
    show truncAlg (MvPolynomial.aeval w (MvPolynomial.X i)) = truncAlg (w i)
    rw [MvPolynomial.aeval_X]
  exact DFunLike.congr_fun h g


end LiTrunc
end

-- ===== from lean/Conjectures/LiDualFull.lean =====
section
/-!
# A dedicated dual-number ring

`TrivSqZeroExt ℚ ℚ` is definitionally `ℚ × ℚ`; using it through an `abbrev`
lets Lean pick the componentwise product ring structure.  This file provides a
structure `Dual` with the intended square-zero multiplication
`(a,b)*(c,d) = (ac, ad+bc)`, transported from `TrivSqZeroExt ℚ ℚ`.
-/




namespace Dual













































































































end Dual






end

-- ===== from lean/Conjectures/LiChromatic.lean =====
section
open SimpleGraph MvPolynomial
open scoped BigOperators

namespace Li

variable {V : Type*} [Fintype V] [DecidableEq V]




















theorem chromPoly_isHomogeneous (G : SimpleGraph V) [DecidableRel G.Adj] :
    (chromPoly G).IsHomogeneous (Fintype.card V) := by
  rw [chromPoly]
  apply IsHomogeneous.sum
  intro κ _
  have := IsHomogeneous.prod (s := Finset.univ)
    (φ := fun v : V => (MvPolynomial.X (κ v) : MvPolynomial (Fin 3) ℚ))
    (n := fun _ => 1) (by intro v _; exact isHomogeneous_X _ _)
  simpa using this


variable {A : Type*} [CommRing A] [Algebra ℚ A]


theorem aeval_chromPoly (G : SimpleGraph V) [DecidableRel G.Adj] (w : Fin 3 → A) :
    MvPolynomial.aeval w (chromPoly G) =
      ∑ κ ∈ Finset.univ.filter (proper3 G), ∏ v : V, w (κ v) := by
  rw [chromPoly, map_sum]
  apply Finset.sum_congr rfl
  intro κ _
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro v _
  simp


end Li
end

-- ===== from lean/Conjectures/LiDualTrunc.lean =====
section
/-!
# The `Dual`-valued truncation `ℚ[t] → ℚ[ε]/(ε²)`

This bridges the `TrivSqZeroExt`-valued truncation in `LiTrunc` to the
dedicated dual-number ring `Dual`, and records the compatibility with
multivariate polynomial evaluation.
-/

open MvPolynomial

namespace Li








lemma truncDual_snd (p : Polynomial ℚ) : (truncDual p).c1 = p.coeff 1 := by
  change (LiTrunc.truncAlg p).snd = p.coeff 1
  exact LiTrunc.snd_truncAlg p









lemma ofTZ_aeval (w : Fin 3 → TrivSqZeroExt ℚ ℚ) (g : MvPolynomial (Fin 3) ℚ) :
    Dual.ofTZ (MvPolynomial.aeval w g) =
      MvPolynomial.aeval (fun i => Dual.ofTZ (w i)) g := by
  have h : (ofTZAlg.comp (MvPolynomial.aeval w) : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] Dual)
      = MvPolynomial.aeval (fun i => Dual.ofTZ (w i)) := by
    rw [MvPolynomial.aeval_unique (ofTZAlg.comp (MvPolynomial.aeval w))]
    congr 1
    funext i
    show Dual.ofTZ (MvPolynomial.aeval w (MvPolynomial.X i)) = Dual.ofTZ (w i)
    rw [MvPolynomial.aeval_X]
  exact DFunLike.congr_fun h g



lemma truncDual_aeval (w : Fin 3 → Polynomial ℚ) (g : MvPolynomial (Fin 3) ℚ) :
    truncDual (MvPolynomial.aeval w g) =
      MvPolynomial.aeval (fun i => truncDual (w i)) g := by
  have h1 : truncDual (MvPolynomial.aeval w g)
      = Dual.ofTZ (MvPolynomial.aeval (fun i => LiTrunc.truncAlg (w i)) g) := by
    change Dual.ofTZ (LiTrunc.truncAlg (MvPolynomial.aeval w g)) = _
    rw [LiTrunc.truncAlg_aeval]
  rw [h1, ofTZ_aeval]
  rfl



/-- Composition of multivariate polynomial evaluations. -/
lemma aeval_aeval {A : Type*} [CommSemiring A] [Algebra ℚ A]
    (f : Fin 3 → MvPolynomial (Fin 3) ℚ) (w : Fin 3 → A)
    (p : MvPolynomial (Fin 3) ℚ) :
    MvPolynomial.aeval w (MvPolynomial.aeval f p) =
      MvPolynomial.aeval (fun i => MvPolynomial.aeval w (f i)) p := by
  have h : ((MvPolynomial.aeval w).comp (MvPolynomial.aeval f) :
      MvPolynomial (Fin 3) ℚ →ₐ[ℚ] A)
      = MvPolynomial.aeval (fun i => MvPolynomial.aeval w (f i)) := by
    rw [MvPolynomial.aeval_unique ((MvPolynomial.aeval w).comp (MvPolynomial.aeval f))]
    congr 1
    funext i
    show MvPolynomial.aeval w (MvPolynomial.aeval f (MvPolynomial.X i)) =
      MvPolynomial.aeval w (f i)
    rw [MvPolynomial.aeval_X]
  exact DFunLike.congr_fun h p


end Li
end

-- ===== from lean/Conjectures/LiWeighted.lean =====
section
/-!
# Weighted-homogeneity transfer for the `e`-basis map
-/

open MvPolynomial
open scoped BigOperators

namespace LiWeighted





theorem isHomogeneous_esymm (n : ℕ) :
    (esymm (Fin 3) ℚ n).IsHomogeneous n := by
  rw [esymm_eq_sum_subtype]
  apply IsHomogeneous.sum
  intro t _
  have h := IsHomogeneous.prod (s := (t : Finset (Fin 3)))
    (φ := fun i => (X i : MvPolynomial (Fin 3) ℚ)) (n := fun _ => 1)
    (by intro i _; exact isHomogeneous_X _ _)
  have ht : (t : Finset (Fin 3)).card = n := t.2
  simpa [ht] using h



/-- The `e`-basis map sends weighted-homogeneous degree `n` to homogeneous degree `n`. -/
theorem aeval_esymm_weightedHomogeneous {p : MvPolynomial (Fin 3) ℚ} {n : ℕ}
    (hp : IsWeightedHomogeneous wt p n) :
    IsHomogeneous (aeval (fun i : Fin 3 => esymm (Fin 3) ℚ (i + 1)) p) n := by
  have hsum : aeval (fun i : Fin 3 => esymm (Fin 3) ℚ (i + 1)) p
      = ∑ s ∈ p.support,
          aeval (fun i : Fin 3 => esymm (Fin 3) ℚ (i + 1)) (monomial s (p.coeff s)) := by
    conv_lhs => rw [MvPolynomial.as_sum p]
    rw [map_sum]
  rw [hsum]
  apply IsHomogeneous.sum
  intro s hs
  rw [MvPolynomial.aeval_monomial]
  have hcoeff : p.coeff s ≠ 0 := by
    simpa using hs
  have hweight : Finsupp.weight wt s = n := hp hcoeff
  have hprod : s.prod (fun i k => esymm (Fin 3) ℚ (i + 1) ^ k)
      = ∏ i : Fin 3, esymm (Fin 3) ℚ (i + 1) ^ s i := by
    rw [Finsupp.prod_of_support_subset s (Finset.subset_univ _)
      (fun i k => esymm (Fin 3) ℚ (i + 1) ^ k) (by intro i _; simp)]
  rw [hprod, ← hweight, Finsupp.weight_eq_sum]
  simp only [nsmul_eq_mul]
  apply IsHomogeneous.C_mul
  apply IsHomogeneous.prod
  intro i _
  simpa [wt, mul_comm] using (isHomogeneous_esymm (i.val + 1)).pow (s i)


end LiWeighted
end

-- ===== from lean/Conjectures/LiMonomial.lean =====
section
open MvPolynomial
open scoped BigOperators

namespace LiMonomial





lemma eps_sq : eps * eps = 0 := by
  ext <;> simp [eps]






lemma eps_pow_add_two (c : ℕ) : eps ^ (c + 2) = 0 := by
  induction c with
  | zero =>
      rw [show 0 + 2 = 1 + 1 by omega, pow_succ_custom]
      simp [eps_sq]
  | succ c ih =>
      rw [show c + 1 + 2 = (c + 2) + 1 by omega, pow_succ_custom, ih, mul_zero]



lemma eps_pow (c : ℕ) : eps ^ c = if c = 0 then 1 else if c = 1 then eps else 0 := by
  match c with
  | 0 => simp
  | 1 => simp
  | c + 2 => rw [eps_pow_add_two c]; simp



lemma v1_pow (b : ℕ) :
    (Dual.mk (-1) 0 : Dual) ^ b = Dual.mk ((-1 : ℚ) ^ b) 0 := by
  induction b with
  | zero => rfl
  | succ b ih =>
      rw [pow_succ_custom, ih]
      ext <;> simp [pow_succ]






lemma snd_eps_pow (c : ℕ) : (eps ^ c).c1 = if c = 1 then 1 else 0 := by
  rw [eps_pow]
  by_cases h0 : c = 0 <;> by_cases h1 : c = 1 <;> simp [h0, h1, eps]



lemma c0_v1_pow (b : ℕ) : ((Dual.mk (-1) 0 : Dual) ^ b).c0 = (-1 : ℚ) ^ b := by
  rw [v1_pow]



lemma c1_v1_pow (b : ℕ) : ((Dual.mk (-1) 0 : Dual) ^ b).c1 = 0 := by
  rw [v1_pow]



lemma c0_v0_pow (a : ℕ) : ((0 : Dual) ^ a).c0 = if a = 0 then 1 else 0 := by
  match a with
  | 0 => simp
  | a + 1 => rw [pow_succ_custom]; simp



lemma c1_v0_pow (a : ℕ) : ((0 : Dual) ^ a).c1 = 0 := by
  match a with
  | 0 => simp
  | a + 1 => rw [pow_succ_custom]; simp



theorem snd_prod_v (d : Fin 3 →₀ ℕ) (h : Finsupp.weight LiWeighted.wt d = 31) :
    (∏ i : Fin 3, v i ^ d i).c1 =
      if d = (Finsupp.single 1 14 + Finsupp.single 2 1) then 1 else 0 := by
  have hw : d 0 + 2 * d 1 + 3 * d 2 = 31 := by
    simpa [Finsupp.weight_eq_sum, LiWeighted.wt, Fin.sum_univ_three, mul_comm, mul_left_comm,
      mul_assoc] using h
  rw [Fin.prod_univ_three]
  have hv0 : v 0 = 0 := by decide
  have hv1 : v 1 = Dual.mk (-1) 0 := by decide
  have hv2 : v 2 = eps := by decide
  rw [hv0, hv1, hv2]
  rw [Dual.snd_mul, Dual.snd_mul, c0_v0_pow, c1_v0_pow, c0_v1_pow, c1_v1_pow,
    snd_eps_pow]
  by_cases hd : d = (Finsupp.single 1 14 + Finsupp.single 2 1)
  · rw [hd, if_pos rfl]
    simp [Finsupp.add_apply]
    rw [c0_v1_pow]
    norm_num
  · rw [if_neg hd]
    by_cases h0 : d 0 = 0
    · by_cases h2 : d 2 = 1
      · have h1 : d 1 = 14 := by omega
        exact absurd (by
          ext i
          fin_cases i <;> simp [h0, h1, h2, Finsupp.single_eq_same]) hd
      · simp [h0, h2]
    · simp [h0]






theorem snd_aeval_of_weighted (p : MvPolynomial (Fin 3) ℚ)
    (hp : IsWeightedHomogeneous LiWeighted.wt p 31) :
    (MvPolynomial.aeval v p).c1 =
      p.coeff (Finsupp.single 1 14 + Finsupp.single 2 1) := by
  have hsum : (MvPolynomial.aeval v p).c1 = sndHom (∑ d ∈ p.support,
      MvPolynomial.aeval v (MvPolynomial.monomial d (p.coeff d))) := by
    conv_lhs => rw [MvPolynomial.as_sum p]
    rw [map_sum]
    rfl
  rw [hsum, map_sum]
  have hterm : ∀ d ∈ p.support,
      sndHom (MvPolynomial.aeval v (MvPolynomial.monomial d (p.coeff d)))
        = if d = (Finsupp.single 1 14 + Finsupp.single 2 1) then p.coeff d else 0 := by
    intro d hd
    rw [MvPolynomial.aeval_monomial]
    have hd31 : Finsupp.weight LiWeighted.wt d = 31 := hp (Finsupp.mem_support_iff.mp hd)
    have hprod : (d.prod fun i k => v i ^ k) = ∏ i : Fin 3, v i ^ d i := by
      rw [Finsupp.prod_of_support_subset d (Finset.subset_univ _)
        (fun i k => v i ^ k) (by intro i _; simp)]
    rw [hprod, Dual.algebraMap_eq_mk]
    change (Dual.mk (p.coeff d) 0 * (∏ i : Fin 3, v i ^ d i)).c1 =
      if d = (Finsupp.single 1 14 + Finsupp.single 2 1) then p.coeff d else 0
    rw [Dual.snd_mul]
    simp only [zero_mul, add_zero]
    rw [snd_prod_v d hd31]
    by_cases hd' : d = (Finsupp.single 1 14 + Finsupp.single 2 1)
    · rw [if_pos hd', if_pos hd']; ring
    · rw [if_neg hd', if_neg hd']; ring
  rw [Finset.sum_congr rfl hterm]
  by_cases h : (Finsupp.single 1 14 + Finsupp.single 2 1) ∈ p.support
  · rw [Finset.sum_eq_single (Finsupp.single 1 14 + Finsupp.single 2 1)]
    · rw [if_pos rfl]
    · intro d _ hde
      rw [if_neg hde]
    · intro hnot
      exact absurd h hnot
  · rw [Finset.sum_eq_zero]
    · rw [MvPolynomial.notMem_support_iff.mp h]
    · intro d hd
      rw [if_neg]
      rintro rfl
      exact h hd


end LiMonomial
end

-- ===== from lean/Conjectures/LiEmapFinal.lean =====
section
/-!
# `e`-basis values at the truncated dual weights
-/

namespace LiEmap

open MvPolynomial
open scoped BigOperators












theorem aeval_esymm_one :
    MvPolynomial.aeval wD (MvPolynomial.esymm (Fin 3) ℚ 1) = 0 := by
  rw [MvPolynomial.esymm_one]
  simp only [Fin.sum_univ_three]
  apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num



theorem aeval_esymm_two :
    MvPolynomial.aeval wD (MvPolynomial.esymm (Fin 3) ℚ 2) = Dual.mk (-1) 0 := by
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, Finset.esymm_map_val]
  rw [show Finset.powersetCard 2 (Finset.univ : Finset (Fin 3))
      = ({{0, 1}, {0, 2}, {1, 2}} : Finset (Finset (Fin 3))) from by decide]
  rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
  simp [Finset.prod_insert, Finset.prod_singleton, wD_zero, wD_one, wD_two]
  apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num



theorem aeval_esymm_three :
    MvPolynomial.aeval wD (MvPolynomial.esymm (Fin 3) ℚ 3) = Dual.mk 0 1 := by
  rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, Finset.esymm_map_val]
  rw [show Finset.powersetCard 3 (Finset.univ : Finset (Fin 3))
      = ({Finset.univ} : Finset (Finset (Fin 3))) from by decide]
  rw [Finset.sum_singleton]
  rw [show (Finset.univ : Finset (Fin 3)).prod wD = wD 0 * wD 1 * wD 2 from by
    rw [Fin.prod_univ_three]]
  simp [wD_zero, wD_one, wD_two]
  apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num



/-- The general form: `aeval wD (e_{i+1})` is the vector `[0, -1, ε]`. -/
theorem aeval_esymm_vec (i : Fin 3) :
    MvPolynomial.aeval wD (MvPolynomial.esymm (Fin 3) ℚ (i + 1))
      = ![0, Dual.mk (-1) 0, Dual.mk 0 1] i := by
  fin_cases i
  · simpa using aeval_esymm_one
  · simpa using aeval_esymm_two
  · simpa using aeval_esymm_three


end LiEmap
end

-- ===== from lean/Conjectures/LiWeighted2.lean =====
section
/-!
# Transfer of weighted homogeneity along the `e`-basis map

The map `aeval (fun i => esymm (Fin 3) ℚ (i + 1)) : MvPolynomial (Fin 3) ℚ → MvPolynomial (Fin 3) ℚ`
sends a polynomial weighted homogeneous of weighted degree `n` (for the weights `1, 2, 3`) to a
homogeneous polynomial of degree `n` (`LiWeighted.aeval_esymm_weightedHomogeneous`).  It is injective
(fundamental theorem of symmetric polynomials).  Hence a polynomial whose `e`-image is homogeneous
of degree `31` is weighted homogeneous of weighted degree `31`
(`LiWeighted.weightedHomogeneous_of_aeval`).  As a corollary, the `e`-basis coordinates
(`esymmAlgEquiv.symm`) of a symmetric homogeneous polynomial of degree `31` are weighted
homogeneous of weighted degree `31` (`LiWeighted.weightedHomogeneous_symm`).

The proof proceeds coefficientwise.  For a monomial `s` of `e`-weight `d ≠ 31`, the component
`q := weightedHomogeneousComponent wt d p` is nonzero but `aeval esymm q = 0`: it equals the
`d`-homogeneous component of the (degree `31`) image `aeval esymm p`, which vanishes because
`d ≠ 31`.  Injectivity of `aeval esymm` forces `q = 0`, a contradiction with `q.coeff s ≠ 0`.
-/

open MvPolynomial
open scoped BigOperators

namespace LiWeighted


/-- Every monomial has `e`-weight at most `3` times its total degree. -/
theorem wt_le_three_degree (s : Fin 3 →₀ ℕ) : Finsupp.weight wt s ≤ 3 * s.degree := by
  rw [Finsupp.weight_eq_sum, Finsupp.degree_eq_sum]
  simp only [smul_eq_mul]
  calc ∑ i : Fin 3, s i * wt i ≤ ∑ i : Fin 3, 3 * s i := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h : wt i ≤ 3 := by simp only [wt]; omega
        rw [mul_comm]; exact Nat.mul_le_mul_right _ h
    _ = 3 * ∑ i : Fin 3, s i := by rw [Finset.mul_sum]



/-- Every polynomial is the sum of its weighted homogeneous components, for weights in
`Finset.range (p.totalDegree * 3 + 1)` (all possible weights, by `wt_le_three_degree`). -/
theorem decomp_range (p : MvPolynomial (Fin 3) ℚ) :
    p = ∑ m ∈ Finset.range (p.totalDegree * 3 + 1),
        MvPolynomial.weightedHomogeneousComponent wt m p := by
  set f : ℕ → MvPolynomial (Fin 3) ℚ := fun m => MvPolynomial.weightedHomogeneousComponent wt m p
  have hfs : (Function.support f).Finite :=
    MvPolynomial.weightedHomogeneousComponent_finsupp (w := wt) (φ := p)
  have h : (∑ᶠ (m : ℕ), f m) = p :=
    MvPolynomial.sum_weightedHomogeneousComponent (R := ℚ) (w := wt) (φ := p)
  rw [show (∑ᶠ (m : ℕ), f m) = ∑ m ∈ Set.Finite.toFinset hfs, f m from finsum_eq_sum f hfs] at h
  have hsub : Set.Finite.toFinset hfs ⊆ Finset.range (p.totalDegree * 3 + 1) := by
    intro m hm
    rw [Finset.mem_range]
    have hne : f m ≠ 0 := by
      intro h0
      have hmem := (Set.Finite.mem_toFinset hfs (a := m)).mp hm
      rw [Function.mem_support] at hmem
      exact hmem h0
    obtain ⟨d, hd⟩ := MvPolynomial.exists_coeff_ne_zero hne
    have hwd : Finsupp.weight wt d = m :=
      MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous m p hd
    have hdm : d ∈ p.support := by
      rw [MvPolynomial.mem_support_iff]
      intro h0
      apply hd
      rw [MvPolynomial.coeff_weightedHomogeneousComponent, if_pos hwd, h0]
    have h1 : Finsupp.weight wt d ≤ 3 * p.totalDegree :=
      calc Finsupp.weight wt d ≤ 3 * d.degree := wt_le_three_degree d
        _ ≤ 3 * p.totalDegree :=
              Nat.mul_le_mul_left 3 (Finset.le_sup (f := fun s => s.degree) hdm)
    omega
  have hRHS : (∑ m ∈ Set.Finite.toFinset hfs, f m) =
      ∑ m ∈ Finset.range (p.totalDegree * 3 + 1), f m := by
    refine Finset.sum_subset hsub ?_
    intro x _ hx
    rw [show f x = MvPolynomial.weightedHomogeneousComponent wt x p from rfl]
    rw [MvPolynomial.weightedHomogeneousComponent_eq_zero_of_notMem]
    intro hmem
    apply hx
    refine (Set.Finite.mem_toFinset hfs).mpr ?_
    rw [Function.mem_support]
    show MvPolynomial.weightedHomogeneousComponent wt x p ≠ 0
    obtain ⟨d, hd, hwd⟩ := Finset.mem_image.mp hmem
    intro h0
    have := congrArg (fun q => q.coeff d) h0
    simp only [MvPolynomial.coeff_zero] at this
    rw [MvPolynomial.coeff_weightedHomogeneousComponent, if_pos hwd] at this
    exact (MvPolynomial.mem_support_iff.mp hd) this
  rw [hRHS] at h
  exact h.symm



/-- The `aeval esymm`-image decomposes over the weight range. -/
theorem aeval_decomp (p : MvPolynomial (Fin 3) ℚ) :
    MvPolynomial.aeval (fun i : Fin 3 => MvPolynomial.esymm (Fin 3) ℚ (i + 1)) p =
      ∑ m ∈ Finset.range (p.totalDegree * 3 + 1),
        MvPolynomial.aeval (fun i : Fin 3 => MvPolynomial.esymm (Fin 3) ℚ (i + 1))
          (MvPolynomial.weightedHomogeneousComponent wt m p) := by
  conv_lhs => rw [decomp_range p]
  rw [map_sum]



/-- For `d` in the weight range, the `d`-homogeneous component of the `aeval esymm`-image is the
`aeval esymm`-image of the `d`-weighted component. -/
theorem homogeneousComponent_aeval (d : ℕ) (p : MvPolynomial (Fin 3) ℚ)
    (hd : d ∈ Finset.range (p.totalDegree * 3 + 1)) :
    MvPolynomial.homogeneousComponent d
        (MvPolynomial.aeval (fun i : Fin 3 => MvPolynomial.esymm (Fin 3) ℚ (i + 1)) p) =
      MvPolynomial.aeval (fun i : Fin 3 => MvPolynomial.esymm (Fin 3) ℚ (i + 1))
        (MvPolynomial.weightedHomogeneousComponent wt d p) := by
  classical
  conv_lhs => rw [aeval_decomp p]
  rw [show MvPolynomial.homogeneousComponent d
        (∑ m ∈ Finset.range (p.totalDegree * 3 + 1),
          MvPolynomial.aeval (fun i : Fin 3 => MvPolynomial.esymm (Fin 3) ℚ (i + 1))
            (MvPolynomial.weightedHomogeneousComponent wt m p)) =
        ∑ m ∈ Finset.range (p.totalDegree * 3 + 1),
          MvPolynomial.homogeneousComponent d
            (MvPolynomial.aeval (fun i : Fin 3 => MvPolynomial.esymm (Fin 3) ℚ (i + 1))
              (MvPolynomial.weightedHomogeneousComponent wt m p)) from
      map_sum (MvPolynomial.homogeneousComponent d) _ _]
  rw [Finset.sum_eq_single_of_mem (M := MvPolynomial (Fin 3) ℚ) d hd]
  · exact MvPolynomial.homogeneousComponent_eq_self (n := d)
      (aeval_esymm_weightedHomogeneous
        (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous d p))
  · intro m _ hmd
    rw [MvPolynomial.homogeneousComponent_eq_zero' (n := d)]
    intro dm hdm
    have hHom : (MvPolynomial.aeval (fun i : Fin 3 => MvPolynomial.esymm (Fin 3) ℚ (i + 1))
        (MvPolynomial.weightedHomogeneousComponent wt m p)).IsHomogeneous m :=
      aeval_esymm_weightedHomogeneous
        (MvPolynomial.weightedHomogeneousComponent_isWeightedHomogeneous m p)
    exact fun h => hmd ((hHom (Finsupp.mem_support_iff.mp hdm)).symm.trans (by
      rw [Finsupp.degree_eq_weight_one] at h; exact h))



/-- The `e`-basis map `aeval esymm` is injective, hence vanishes only at zero. -/
theorem aeval_esymm_eq_zero_iff {q : MvPolynomial (Fin 3) ℚ} :
    MvPolynomial.aeval (fun i : Fin 3 => MvPolynomial.esymm (Fin 3) ℚ (i + 1)) q = 0 ↔ q = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
  have hinj : Function.Injective
      (MvPolynomial.aeval (fun i : Fin 3 => MvPolynomial.esymm (Fin 3) ℚ (i + 1)) :
        MvPolynomial (Fin 3) ℚ →ₐ[ℚ] MvPolynomial (Fin 3) ℚ) := by
    have h0 := MvPolynomial.esymmAlgHom_injective (σ := Fin 3) (R := ℚ) (n := 3) (by decide)
    intro a b hab
    refine h0 ?_
    have hab' : ((MvPolynomial.esymmAlgHom (Fin 3) ℚ 3) a).val =
        ((MvPolynomial.esymmAlgHom (Fin 3) ℚ 3) b).val := by
      rw [MvPolynomial.esymmAlgHom_apply, MvPolynomial.esymmAlgHom_apply]
      exact hab
    exact Subtype.ext hab'
  exact hinj (by rw [h, map_zero])



/-- **Main lemma.**  The preimage under `aeval esymm` of a homogeneous polynomial of degree `31`
is weighted homogeneous of weighted degree `31`. -/
theorem weightedHomogeneous_of_aeval
    {p : MvPolynomial (Fin 3) ℚ}
    (hg : (MvPolynomial.aeval (fun i : Fin 3 => MvPolynomial.esymm (Fin 3) ℚ (i + 1)) p).IsHomogeneous 31) :
    MvPolynomial.IsWeightedHomogeneous LiWeighted.wt p 31 := by
  classical
  rw [MvPolynomial.IsWeightedHomogeneous]
  intro s hs
  by_contra hne
  -- The weight of `s` lies in the finite range of components.
  have hmem : Finsupp.weight wt s ∈ Finset.range (p.totalDegree * 3 + 1) := by
    rw [Finset.mem_range]
    have hdm : s ∈ p.support := by
      rw [MvPolynomial.mem_support_iff]; exact hs
    have h1 : Finsupp.weight wt s ≤ 3 * p.totalDegree := by
      calc Finsupp.weight wt s ≤ 3 * s.degree := wt_le_three_degree s
        _ ≤ 3 * p.totalDegree :=
              Nat.mul_le_mul_left 3 (Finset.le_sup (f := fun x => x.degree) hdm)
    omega
  -- The `d`-homogeneous component of `aeval esymm p` vanishes since it is homogeneous of
  -- degree `31 ≠ d`.
  have hzero : MvPolynomial.homogeneousComponent (Finsupp.weight wt s)
      (MvPolynomial.aeval (fun i : Fin 3 => MvPolynomial.esymm (Fin 3) ℚ (i + 1)) p) = 0 := by
    apply MvPolynomial.homogeneousComponent_eq_zero' (n := Finsupp.weight wt s)
    intro dm hdm hdeg
    apply hne
    have hdeg' : Finsupp.degree dm = 31 := by
      have hdm' : ((MvPolynomial.aeval
          (fun i : Fin 3 => MvPolynomial.esymm (Fin 3) ℚ (i + 1)) p)).coeff dm ≠ 0 :=
        MvPolynomial.mem_support_iff.mp hdm
      have := hg hdm'
      rw [Finsupp.degree_eq_weight_one]
      exact this
    exact hdeg.symm.trans hdeg'
  -- Hence the `d`-weight component maps to zero, and thus vanishes by injectivity.
  have himg : MvPolynomial.aeval (fun i : Fin 3 => MvPolynomial.esymm (Fin 3) ℚ (i + 1))
      (MvPolynomial.weightedHomogeneousComponent wt (Finsupp.weight wt s) p) = 0 := by
    rw [← homogeneousComponent_aeval (Finsupp.weight wt s) p hmem]; exact hzero
  have hcomp : MvPolynomial.weightedHomogeneousComponent wt (Finsupp.weight wt s) p = 0 :=
    aeval_esymm_eq_zero_iff.mp himg
  -- But its coefficient at `s` is nonzero: contradiction.
  have hcoeff : (MvPolynomial.weightedHomogeneousComponent wt (Finsupp.weight wt s) p).coeff s ≠ 0 := by
    rw [MvPolynomial.coeff_weightedHomogeneousComponent, if_pos rfl]; exact hs
  rw [hcomp] at hcoeff
  exact hcoeff rfl



/-- **Corollary.**  The coordinates of a symmetric homogeneous polynomial of degree `31` in the
elementary symmetric basis are weighted homogeneous of weighted degree `31`. -/
theorem weightedHomogeneous_symm
    (g : MvPolynomial (Fin 3) ℚ) (hg : g.IsSymmetric) (hh : g.IsHomogeneous 31) :
    MvPolynomial.IsWeightedHomogeneous LiWeighted.wt
      ((MvPolynomial.esymmAlgEquiv (Fin 3) ℚ (n := 3) (by decide)).symm ⟨g, hg⟩) 31 := by
  apply weightedHomogeneous_of_aeval
  have h1 : MvPolynomial.aeval (fun i : Fin 3 => MvPolynomial.esymm (Fin 3) ℚ (i + 1))
      ((MvPolynomial.esymmAlgEquiv (Fin 3) ℚ (n := 3) (by decide)).symm ⟨g, hg⟩) = g := by
    have h2 := (MvPolynomial.esymmAlgEquiv (Fin 3) ℚ (n := 3) (by decide)).apply_symm_apply ⟨g, hg⟩
    have h3 := congrArg Subtype.val h2
    rw [MvPolynomial.esymmAlgEquiv_apply] at h3
    rwa [MvPolynomial.esymmAlgHom_apply] at h3
  rw [h1]
  exact hh


end LiWeighted
end

-- ===== from lean/Conjectures/LiSpecFinal.lean =====
section
/-!
# The specialization lemma for the Li coefficient
-/

open MvPolynomial
open scoped BigOperators

namespace Li





/-- The specialization lemma. -/
theorem specialization_coeff (g : MvPolynomial (Fin 3) ℚ) (hg : g.IsSymmetric)
    (hh : g.IsHomogeneous 31) :
    ((MvPolynomial.esymmAlgEquiv (Fin 3) ℚ (n := 3) (by decide)).symm ⟨g, hg⟩).coeff
      (Finsupp.single (1 : Fin 3) 14 + Finsupp.single (2 : Fin 3) 1)
    = (MvPolynomial.aeval wPoly g).coeff 1 := by
  classical
  let p : MvPolynomial (Fin 3) ℚ :=
    (MvPolynomial.esymmAlgEquiv (Fin 3) ℚ (n := 3) (by decide)).symm ⟨g, hg⟩
  have hgp : MvPolynomial.aeval (fun i : Fin 3 => MvPolynomial.esymm (Fin 3) ℚ (i + 1)) p = g := by
    have h2 := (MvPolynomial.esymmAlgEquiv (Fin 3) ℚ (n := 3) (by decide)).apply_symm_apply ⟨g, hg⟩
    have h3 := congrArg Subtype.val h2
    rw [MvPolynomial.esymmAlgEquiv_apply] at h3
    rwa [MvPolynomial.esymmAlgHom_apply] at h3
  have hp : MvPolynomial.IsWeightedHomogeneous LiWeighted.wt p 31 :=
    LiWeighted.weightedHomogeneous_symm g hg hh
  rw [show (MvPolynomial.esymmAlgEquiv (Fin 3) ℚ (n := 3) (by decide)).symm ⟨g, hg⟩ = p from rfl]
  rw [← LiMonomial.snd_aeval_of_weighted p hp]
  rw [← hgp]
  rw [← truncDual_snd (MvPolynomial.aeval wPoly
    (MvPolynomial.aeval (fun i : Fin 3 => MvPolynomial.esymm (Fin 3) ℚ (i + 1)) p))]
  rw [truncDual_aeval]
  rw [aeval_aeval]
  have hwD : (fun j : Fin 3 => truncDual (wPoly j)) = LiEmap.wD := by
    funext j
    fin_cases j
    · change truncDual (1 + Polynomial.C (1/2) * Polynomial.X) = Dual.mk 1 (1/2)
      simp [truncDual_C, truncDual_X]
      ext <;> simp
    · change truncDual (-1 + Polynomial.C (1/2) * Polynomial.X) = Dual.mk (-1) (1/2)
      simp [truncDual_C, truncDual_X]
      ext <;> simp
    · change truncDual (-Polynomial.X) = Dual.mk 0 (-1)
      simp [truncDual_X]
      ext <;> simp
  rw [hwD]
  have hvec : ∀ i : Fin 3, MvPolynomial.aeval LiEmap.wD
      (MvPolynomial.esymm (Fin 3) ℚ (i + 1)) = LiMonomial.v i := by
    intro i
    rw [LiEmap.aeval_esymm_vec]
    fin_cases i <;> rfl
  simp only [hvec]


end Li
end

-- ===== from lean/Conjectures/LiEliminate.lean =====
section
open SimpleGraph
open scoped BigOperators

namespace LiElim

variable {V : Type*} [DecidableEq V]

section Basic

variable {R : Type*} [CommRing R]








lemma colorEquiv_symm_none (S : Finset V) (ℓ : V) (hℓ : ℓ ∈ S)
    (p : Fin 3 × ({v // v ∈ S.erase ℓ} → Fin 3)) :
    (colorEquiv S ℓ hℓ).symm p ⟨ℓ, hℓ⟩ = p.1 := by
  simp [colorEquiv]



lemma colorEquiv_symm_some (S : Finset V) (ℓ : V) (hℓ : ℓ ∈ S)
    (p : Fin 3 × ({v // v ∈ S.erase ℓ} → Fin 3))
    (v : {v // v ∈ S.erase ℓ}) :
    (colorEquiv S ℓ hℓ).symm p ⟨v.1, Finset.mem_of_mem_erase v.2⟩ = p.2 v := by
  have hv : (v : V) ≠ ℓ := fun hv => (Finset.mem_erase.mp v.2).1 hv
  simp [colorEquiv, hv]



/-- Splitting the product over `S` at `p`. -/
theorem prod_split_at (S : Finset V) (p : V) (hp : p ∈ S) (w : V → Fin 3 → R)
    (κ : {v // v ∈ S} → Fin 3) :
    S.attach.prod (fun v => w v.1 (κ v))
      = w p (κ ⟨p, hp⟩) *
        (S.erase p).attach.prod (fun v => w v.1 (κ ⟨v.1, Finset.mem_of_mem_erase v.2⟩)) := by
  classical
  let f : V → R := fun v => if hv : v ∈ S then w v (κ ⟨v, hv⟩) else 0
  have hleft : S.attach.prod (fun v => w v.1 (κ v)) = S.attach.prod (fun v => f v.1) := by
    apply Finset.prod_congr rfl
    intro v _
    simp only [f]
    rw [dif_pos v.2]
  rw [hleft]
  rw [← Finset.mul_prod_erase S.attach (fun v => f v.1) (Finset.mem_attach S ⟨p, hp⟩)]
  congr 1
  · simp only [f]
    rw [dif_pos hp]
  · rw [Finset.prod_erase_attach]
    rw [show (S.erase p).attach.prod (fun v => w v.1 (κ ⟨v.1, Finset.mem_of_mem_erase v.2⟩))
        = (S.erase p).attach.prod (fun v => f v.1) from by
      apply Finset.prod_congr rfl
      intro v _
      simp only [f]
      rw [dif_pos (Finset.mem_of_mem_erase v.2)]]
    rw [← Finset.prod_attach (S.erase p) f]



/-- Splitting the product over `S` at the eliminated leaf `ℓ`, in terms of the
`colorEquiv` coordinates. -/
theorem prod_split (S : Finset V) (ℓ : V) (hℓ : ℓ ∈ S) (w : V → Fin 3 → R)
    (p : Fin 3 × ({v // v ∈ S.erase ℓ} → Fin 3)) :
    S.attach.prod (fun v => w v.1 ((colorEquiv S ℓ hℓ).symm p v))
      = w ℓ p.1 *
        (S.erase ℓ).attach.prod (fun v => w v.1 (p.2 v)) := by
  rw [prod_split_at S ℓ hℓ w ((colorEquiv S ℓ hℓ).symm p)]
  congr 1
  · rw [colorEquiv_symm_none]
  · apply Finset.prod_congr rfl
    intro v _
    rw [colorEquiv_symm_some]



/-- The properness condition splits at the leaf `ℓ`. -/
theorem proper_split (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (ℓ p : V) (hℓ : ℓ ∈ S) (hp : p ∈ S) (hℓp : G.Adj ℓ p)
    (hleaf : ∀ x ∈ S, G.Adj ℓ x → x = p)
    (i : Fin 3) (κ' : {v // v ∈ S.erase ℓ} → Fin 3) :
    (∀ u v : {v // v ∈ S}, G.Adj u v →
        (colorEquiv S ℓ hℓ).symm (i, κ') u ≠ (colorEquiv S ℓ hℓ).symm (i, κ') v)
      ↔ (∀ u v : {v // v ∈ S.erase ℓ}, G.Adj u v → κ' u ≠ κ' v) ∧
        i ≠ κ' ⟨p, by rw [Finset.mem_erase]; exact ⟨Ne.symm hℓp.ne, hp⟩⟩ := by
  classical
  have hpne : (p : V) ≠ ℓ := Ne.symm hℓp.ne
  have hp' : p ∈ S.erase ℓ := by rw [Finset.mem_erase]; exact ⟨hpne, hp⟩
  constructor
  · intro h
    constructor
    · intro u v huv
      have := h ⟨u.1, Finset.mem_of_mem_erase u.2⟩ ⟨v.1, Finset.mem_of_mem_erase v.2⟩ huv
      simpa [colorEquiv_symm_some] using this
    · intro hi
      have hcontra := h ⟨ℓ, hℓ⟩ ⟨p, hp⟩ hℓp
      rw [colorEquiv_symm_none] at hcontra
      rw [colorEquiv_symm_some S ℓ hℓ (i, κ') ⟨p, hp'⟩] at hcontra
      exact hcontra hi
  · rintro ⟨hproper, hne⟩ u v huv
    by_cases hu : (u : V) = ℓ
    · have hvp : (v : V) = p := hleaf v.1 v.2 (hu ▸ huv)
      have hu' : u = ⟨ℓ, hℓ⟩ := Subtype.ext hu
      have hv' : v = ⟨p, hp⟩ := Subtype.ext hvp
      rw [hu', hv', colorEquiv_symm_none]
      rw [colorEquiv_symm_some S ℓ hℓ (i, κ') ⟨p, hp'⟩]
      exact hne
    · by_cases hv : (v : V) = ℓ
      · have hup : (u : V) = p := hleaf u.1 u.2 (hv ▸ huv.symm)
        have hu' : u = ⟨p, hp⟩ := Subtype.ext hup
        have hv' : v = ⟨ℓ, hℓ⟩ := Subtype.ext hv
        rw [hu', hv', colorEquiv_symm_none]
        rw [colorEquiv_symm_some S ℓ hℓ (i, κ') ⟨p, hp'⟩]
        exact Ne.symm hne
      · rw [colorEquiv_symm_some S ℓ hℓ (i, κ') ⟨u.1, by
            rw [Finset.mem_erase]; exact ⟨hu, u.2⟩⟩]
        rw [colorEquiv_symm_some S ℓ hℓ (i, κ') ⟨v.1, by
            rw [Finset.mem_erase]; exact ⟨hv, v.2⟩⟩]
        exact hproper ⟨u.1, by rw [Finset.mem_erase]; exact ⟨hu, u.2⟩⟩
          ⟨v.1, by rw [Finset.mem_erase]; exact ⟨hv, v.2⟩⟩ huv



/-- The elementary sum identity used in the elimination step. -/
lemma sum_ite_zero_else (w : Fin 3 → R) (c : Fin 3) :
    (∑ i : Fin 3, (if i = c then (0 : R) else w i)) = (∑ j : Fin 3, w j) - w c := by
  fin_cases c <;> simp [Fin.sum_univ_three] <;> ring



/-- One leaf elimination step.  The weight of the parent absorbs the sum of the
weights of the removed leaf over colours different from the parent's colour. -/
theorem partFunOn_erase (G : SimpleGraph V) [DecidableRel G.Adj]
    (S : Finset V) (ℓ p : V) (hℓ : ℓ ∈ S) (hp : p ∈ S) (hℓp : G.Adj ℓ p)
    (hleaf : ∀ x ∈ S, G.Adj ℓ x → x = p) (w : V → Fin 3 → R) :
    partFunOn G S w =
      partFunOn G (S.erase ℓ)
        (Function.update w p (fun i => w p i * ((∑ j : Fin 3, w ℓ j) - w ℓ i))) := by
  classical
  have hpne : (p : V) ≠ ℓ := Ne.symm hℓp.ne
  have hp' : p ∈ S.erase ℓ := by rw [Finset.mem_erase]; exact ⟨hpne, hp⟩
  rw [partFunOn, partFunOn]
  have hsum_equiv :
      (∑ κ : {v // v ∈ S} → Fin 3,
        if (∀ u v : {v // v ∈ S}, G.Adj u v → κ u ≠ κ v) then
          S.attach.prod (fun v => w v.1 (κ v)) else 0)
      = ∑ q : Fin 3 × ({v // v ∈ S.erase ℓ} → Fin 3),
        if (∀ u v : {v // v ∈ S}, G.Adj u v →
            (colorEquiv S ℓ hℓ).symm q u ≠ (colorEquiv S ℓ hℓ).symm q v) then
          S.attach.prod (fun v => w v.1 ((colorEquiv S ℓ hℓ).symm q v)) else 0 := by
    exact Fintype.sum_equiv (colorEquiv S ℓ hℓ) _ _ (by intro x; simp)
  rw [hsum_equiv]
  let F : Fin 3 × ({v // v ∈ S.erase ℓ} → Fin 3) → R := fun q =>
    if (∀ u v : {v // v ∈ S}, G.Adj u v →
        (colorEquiv S ℓ hℓ).symm q u ≠ (colorEquiv S ℓ hℓ).symm q v) then
      S.attach.prod (fun v => w v.1 ((colorEquiv S ℓ hℓ).symm q v))
    else 0
  have hsplit : (∑ q, F q) = ∑ κ' : {v // v ∈ S.erase ℓ} → Fin 3, ∑ i : Fin 3, F (i, κ') := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [hsplit]
  apply Finset.sum_congr rfl
  intro κ' _
  set c : Fin 3 := κ' ⟨p, hp'⟩
  let P : R := (S.erase ℓ).attach.prod (fun v => w v.1 (κ' v))
  let P' : R := ((S.erase ℓ).erase p).attach.prod
    (fun v => w v.1 (κ' ⟨v.1, Finset.mem_of_mem_erase v.2⟩))
  by_cases hproper : ∀ u v : {v // v ∈ S.erase ℓ}, G.Adj u v → κ' u ≠ κ' v
  · have hstep : ∀ i : Fin 3, F (i, κ') = if i = c then 0 else w ℓ i * P := by
      intro i
      by_cases hi : i = c
      · subst hi
        have hnot : ¬ (∀ u v : {v // v ∈ S}, G.Adj u v →
            (colorEquiv S ℓ hℓ).symm (c, κ') u ≠ (colorEquiv S ℓ hℓ).symm (c, κ') v) :=
          fun h => ((proper_split G S ℓ p hℓ hp hℓp hleaf c κ').mp h).2 rfl
        simp only [F]
        by_cases h : (∀ u v : {v // v ∈ S}, G.Adj u v →
            (colorEquiv S ℓ hℓ).symm (c, κ') u ≠ (colorEquiv S ℓ hℓ).symm (c, κ') v)
        · exact absurd h hnot
        · rw [if_neg h]
          simp
      · have hif : (∀ u v : {v // v ∈ S}, G.Adj u v →
            (colorEquiv S ℓ hℓ).symm (i, κ') u ≠ (colorEquiv S ℓ hℓ).symm (i, κ') v) :=
          (proper_split G S ℓ p hℓ hp hℓp hleaf i κ').mpr ⟨hproper, hi⟩
        simp only [F, if_pos hif, if_neg hi]
        rw [prod_split]
    rw [Finset.sum_congr rfl (fun i _ => hstep i)]
    have hfac : (∑ i : Fin 3, (if i = c then 0 else w ℓ i * P))
        = (∑ i : Fin 3, (if i = c then 0 else w ℓ i)) * P := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : i = c <;> simp [hi]
    rw [hfac, sum_ite_zero_else]
    rw [if_pos hproper]
    have hP : P = w p c * P' := by
      simp only [P, P', c]
      rw [prod_split_at (S.erase ℓ) p hp' w κ']
    have hP' : ((S.erase ℓ).attach.prod (fun v =>
        Function.update w p (fun i => w p i * ((∑ j : Fin 3, w ℓ j) - w ℓ i)) v.1 (κ' v)))
        = (w p c * ((∑ j : Fin 3, w ℓ j) - w ℓ c)) * P' := by
      rw [prod_split_at (S.erase ℓ) p hp' (Function.update w p
        (fun i => w p i * ((∑ j : Fin 3, w ℓ j) - w ℓ i))) κ']
      rw [Function.update_self]
      congr 1
      apply Finset.prod_congr rfl
      intro v hv
      have hvne : (v : V) ≠ p := (Finset.mem_erase.mp v.2).1
      simp only [Function.update, dif_neg hvne]
    rw [hP, hP']
    ring
  · have hzero : ∀ i : Fin 3, F (i, κ') = 0 := by
      intro i
      have hnot : ¬ (∀ u v : {v // v ∈ S}, G.Adj u v →
          (colorEquiv S ℓ hℓ).symm (i, κ') u ≠ (colorEquiv S ℓ hℓ).symm (i, κ') v) :=
        fun h => hproper ((proper_split G S ℓ p hℓ hp hℓp hleaf i κ').mp h).1
      simp only [F]
      by_cases h : (∀ u v : {v // v ∈ S}, G.Adj u v →
          (colorEquiv S ℓ hℓ).symm (i, κ') u ≠ (colorEquiv S ℓ hℓ).symm (i, κ') v)
      · exact absurd h hnot
      · rw [if_neg h]
    rw [Finset.sum_congr rfl (fun i _ => hzero i)]
    rw [if_neg hproper]
    simp


end Basic

end LiElim
end

-- ===== from lean/Conjectures/LiBridge.lean =====
section
/-!
# Bridge between the leaf-elimination partition function and `aeval`

The elimination module `LiEliminate` works with colourings of a finite subtype
`{v // v ∈ S}`.  This file identifies the case `S = univ` with the
`MvPolynomial.aeval` evaluation of the three-variable chromatic polynomial.
-/

open scoped BigOperators

namespace LiBridge

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {A : Type*} [CommRing A]


/-- The partition function on the whole vertex set, as an `if`-sum. -/
theorem partFunOn_univ (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : V → Fin 3 → A) :
    LiElim.partFunOn G Finset.univ w =
      ∑ κ : V → Fin 3, if Li.proper3 G κ then ∏ v : V, w v (κ v) else 0 := by
  classical
  rw [LiElim.partFunOn]
  let e : ({v // v ∈ (Finset.univ : Finset V)} → Fin 3) ≃ (V → Fin 3) :=
    Equiv.arrowCongr (Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _))
      (Equiv.refl (Fin 3))
  -- Each summand only involves the colouring through its composite with `e`.
  have hterm : ∀ x : ({v // v ∈ (Finset.univ : Finset V)} → Fin 3),
      (if (∀ u v : {v // v ∈ (Finset.univ : Finset V)}, G.Adj u v → x u ≠ x v) then
        (Finset.univ).attach.prod (fun v => w v.1 (x v))
      else 0) =
      (if Li.proper3 G (fun v => x ⟨v, Finset.mem_univ v⟩) then
        ∏ v : V, w v (x ⟨v, Finset.mem_univ v⟩)
      else 0) := by
    intro x
    by_cases h : (∀ u v : {v // v ∈ (Finset.univ : Finset V)}, G.Adj u v → x u ≠ x v)
    · have h' : Li.proper3 G (fun v => x ⟨v, Finset.mem_univ v⟩) := by
        intro u v huv
        exact h ⟨u, Finset.mem_univ u⟩ ⟨v, Finset.mem_univ v⟩ huv
      rw [if_pos h, if_pos h']
      rw [Finset.prod_attach_univ]
    · have h' : ¬ Li.proper3 G (fun v => x ⟨v, Finset.mem_univ v⟩) := by
        intro hh
        apply h
        intro u v huv
        exact hh u.1 v.1 huv
      rw [if_neg h, if_neg h']
  simp only [hterm]
  refine Fintype.sum_equiv e _ _ (fun x => ?_)
  have hx : e x = fun v => x ⟨v, Finset.mem_univ v⟩ := by
    funext v
    simp [e, Equiv.arrowCongr]
  rw [hx]


end LiBridge
end

-- ===== from lean/Conjectures/LiBasic.lean =====
section
/-!
# Li's coefficient-sign counterexample: the explicit tree

This file defines the explicit 31-vertex tree from
`results/li-coefficient-sign/PROOF.md` and proves its structural properties:
it is a tree of maximum degree four, it is neither a spider nor a caterpillar,
its unique degree-four vertex has exactly one leaf neighbour, and its
bipartition has class sizes 15 and 16.

Vertices are `0, ..., 30`.  Consecutive vertices on each of the paths
`(0,1)`, `(0,2,3)`, `(0,4,...,14)`, `(8,15)`, `(0,16,...,30)` are adjacent.
-/

open SimpleGraph

namespace Li


























theorem edgeFinset_card : T.edgeFinset.card = 30 := by decide



theorem card_edgeSet : Nat.card T.edgeSet = 30 := by
  rw [Nat.card_eq_fintype_card, ← SimpleGraph.edgeFinset_card, edgeFinset_card]









theorem par_adj_all : ∀ v : Fin 31, v ≠ 0 → T.Adj v (parOf v) := by decide



theorem par_rank_all : ∀ v : Fin 31, v ≠ 0 → rankOf (parOf v) < rankOf v := by decide



/-- Every vertex is reachable from the root `0`. -/
theorem reachable_zero (v : Fin 31) : T.Reachable v 0 := by
  have aux : ∀ n, ∀ v : Fin 31, rankOf v = n → T.Reachable v 0 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro v hv
      by_cases h0 : v = 0
      · subst h0
        exact SimpleGraph.Reachable.rfl
      · have hlt : rankOf (parOf v) < rankOf v := par_rank_all v h0
        have hwalk : T.Reachable v (parOf v) :=
          ⟨SimpleGraph.Walk.cons (par_adj_all v h0) SimpleGraph.Walk.nil⟩
        exact hwalk.trans (ih (rankOf (parOf v)) (by omega) (parOf v) rfl)
  exact aux (rankOf v) v rfl



theorem T_connected : T.Connected :=
  ⟨fun u v => (reachable_zero u).trans (reachable_zero v).symm⟩



/-- The counterexample graph is a tree. -/
theorem T_isTree : T.IsTree := by
  rw [SimpleGraph.isTree_iff_connected_and_card]
  refine ⟨T_connected, ?_⟩
  rw [card_edgeSet]
  simp [Nat.card_eq_fintype_card]
































































end Li
end

-- ===== from lean/Conjectures/LiCompute.lean =====
section
/-!
# Numerical certificate for the Li coefficient, over the dual numbers

Each step of the leaf-elimination chain records only the updated weight of the
parent vertex.  The final root value is therefore a concrete dual number and
the kernel arithmetic is small.  The result is the `t`-coefficient `29`.
-/

open SimpleGraph
open scoped BigOperators

namespace LiCompute































































































































































































lemma update1 :
    Function.update W0 29 (fun i => W0 29 i * ((∑ j : Fin 3, W0 30 j) - W0 30 i)) = W1 := by
  funext v i
  by_cases hv : v = 29
  · subst hv
    simp only [Function.update_self, W1]
    rw [if_pos trivial]
    fin_cases i
    · change W0 29 0 * ((∑ j : Fin 3, W0 30 j) - W0 30 0) = Dual.mk (-1) (-1)
      simp only [W0, wR, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W0 29 1 * ((∑ j : Fin 3, W0 30 j) - W0 30 1) = Dual.mk (-1) 1
      simp only [W0, wR, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W0 29 2 * ((∑ j : Fin 3, W0 30 j) - W0 30 2) = Dual.mk 0 0
      simp only [W0, wR, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
  · rw [Function.update_of_ne hv]
    simp [W1, if_neg hv]



lemma update2 :
    Function.update W1 28 (fun i => W1 28 i * ((∑ j : Fin 3, W1 29 j) - W1 29 i)) = W2 := by
  funext v i
  by_cases hv : v = 28
  · subst hv
    simp only [Function.update_self, W2]
    rw [if_pos trivial]
    fin_cases i
    · change W1 28 0 * ((∑ j : Fin 3, W1 29 j) - W1 29 0) = Dual.mk (-1) (1/2)
      simp only [W0, W1, wR, T1, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W1 28 1 * ((∑ j : Fin 3, W1 29 j) - W1 29 1) = Dual.mk 1 (1/2)
      simp only [W0, W1, wR, T1, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W1 28 2 * ((∑ j : Fin 3, W1 29 j) - W1 29 2) = Dual.mk 0 2
      simp only [W0, W1, wR, T1, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
  · rw [Function.update_of_ne hv]
    simp [W2, if_neg hv]



lemma update3 :
    Function.update W2 27 (fun i => W2 27 i * ((∑ j : Fin 3, W2 28 j) - W2 28 i)) = W3 := by
  funext v i
  by_cases hv : v = 27
  · subst hv
    simp only [Function.update_self, W3]
    rw [if_pos trivial]
    fin_cases i
    · change W2 27 0 * ((∑ j : Fin 3, W2 28 j) - W2 28 0) = Dual.mk 1 3
      simp only [W0, W1, W2, wR, T1, T2, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W2 27 1 * ((∑ j : Fin 3, W2 28 j) - W2 28 1) = Dual.mk 1 (-3)
      simp only [W0, W1, W2, wR, T1, T2, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W2 27 2 * ((∑ j : Fin 3, W2 28 j) - W2 28 2) = Dual.mk 0 0
      simp only [W0, W1, W2, wR, T1, T2, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
  · rw [Function.update_of_ne hv]
    simp [W3, if_neg hv]



lemma update4 :
    Function.update W3 26 (fun i => W3 26 i * ((∑ j : Fin 3, W3 27 j) - W3 27 i)) = W4 := by
  funext v i
  by_cases hv : v = 26
  · subst hv
    simp only [Function.update_self, W4]
    rw [if_pos trivial]
    fin_cases i
    · change W3 26 0 * ((∑ j : Fin 3, W3 27 j) - W3 27 0) = Dual.mk 1 (-5/2)
      simp only [W0, W1, W2, W3, wR, T1, T2, T3, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W3 26 1 * ((∑ j : Fin 3, W3 27 j) - W3 27 1) = Dual.mk (-1) (-5/2)
      simp only [W0, W1, W2, W3, wR, T1, T2, T3, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W3 26 2 * ((∑ j : Fin 3, W3 27 j) - W3 27 2) = Dual.mk 0 (-2)
      simp only [W0, W1, W2, W3, wR, T1, T2, T3, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
  · rw [Function.update_of_ne hv]
    simp [W4, if_neg hv]



lemma update5 :
    Function.update W4 25 (fun i => W4 25 i * ((∑ j : Fin 3, W4 26 j) - W4 26 i)) = W5 := by
  funext v i
  by_cases hv : v = 25
  · subst hv
    simp only [Function.update_self, W5]
    rw [if_pos trivial]
    fin_cases i
    · change W4 25 0 * ((∑ j : Fin 3, W4 26 j) - W4 26 0) = Dual.mk (-1) (-5)
      simp only [W0, W1, W2, W3, W4, wR, T1, T2, T3, T4, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W4 25 1 * ((∑ j : Fin 3, W4 26 j) - W4 26 1) = Dual.mk (-1) 5
      simp only [W0, W1, W2, W3, W4, wR, T1, T2, T3, T4, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W4 25 2 * ((∑ j : Fin 3, W4 26 j) - W4 26 2) = Dual.mk 0 0
      simp only [W0, W1, W2, W3, W4, wR, T1, T2, T3, T4, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
  · rw [Function.update_of_ne hv]
    simp [W5, if_neg hv]



lemma update6 :
    Function.update W5 24 (fun i => W5 24 i * ((∑ j : Fin 3, W5 25 j) - W5 25 i)) = W6 := by
  funext v i
  by_cases hv : v = 24
  · subst hv
    simp only [Function.update_self, W6]
    rw [if_pos trivial]
    fin_cases i
    · change W5 24 0 * ((∑ j : Fin 3, W5 25 j) - W5 25 0) = Dual.mk (-1) (9/2)
      simp only [W0, W1, W2, W3, W4, W5, wR, T1, T2, T3, T4, T5, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W5 24 1 * ((∑ j : Fin 3, W5 25 j) - W5 25 1) = Dual.mk 1 (9/2)
      simp only [W0, W1, W2, W3, W4, W5, wR, T1, T2, T3, T4, T5, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W5 24 2 * ((∑ j : Fin 3, W5 25 j) - W5 25 2) = Dual.mk 0 2
      simp only [W0, W1, W2, W3, W4, W5, wR, T1, T2, T3, T4, T5, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
  · rw [Function.update_of_ne hv]
    simp [W6, if_neg hv]



lemma update7 :
    Function.update W6 23 (fun i => W6 23 i * ((∑ j : Fin 3, W6 24 j) - W6 24 i)) = W7 := by
  funext v i
  by_cases hv : v = 23
  · subst hv
    simp only [Function.update_self, W7]
    rw [if_pos trivial]
    fin_cases i
    · change W6 23 0 * ((∑ j : Fin 3, W6 24 j) - W6 24 0) = Dual.mk 1 7
      simp only [W0, W1, W2, W3, W4, W5, W6, wR, T1, T2, T3, T4, T5, T6, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W6 23 1 * ((∑ j : Fin 3, W6 24 j) - W6 24 1) = Dual.mk 1 (-7)
      simp only [W0, W1, W2, W3, W4, W5, W6, wR, T1, T2, T3, T4, T5, T6, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W6 23 2 * ((∑ j : Fin 3, W6 24 j) - W6 24 2) = Dual.mk 0 0
      simp only [W0, W1, W2, W3, W4, W5, W6, wR, T1, T2, T3, T4, T5, T6, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
  · rw [Function.update_of_ne hv]
    simp [W7, if_neg hv]



lemma update8 :
    Function.update W7 22 (fun i => W7 22 i * ((∑ j : Fin 3, W7 23 j) - W7 23 i)) = W8 := by
  funext v i
  by_cases hv : v = 22
  · subst hv
    simp only [Function.update_self, W8]
    rw [if_pos trivial]
    fin_cases i
    · change W7 22 0 * ((∑ j : Fin 3, W7 23 j) - W7 23 0) = Dual.mk 1 (-13/2)
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, wR, T1, T2, T3, T4, T5, T6, T7, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W7 22 1 * ((∑ j : Fin 3, W7 23 j) - W7 23 1) = Dual.mk (-1) (-13/2)
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, wR, T1, T2, T3, T4, T5, T6, T7, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W7 22 2 * ((∑ j : Fin 3, W7 23 j) - W7 23 2) = Dual.mk 0 (-2)
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, wR, T1, T2, T3, T4, T5, T6, T7, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
  · rw [Function.update_of_ne hv]
    simp [W8, if_neg hv]



lemma update9 :
    Function.update W8 21 (fun i => W8 21 i * ((∑ j : Fin 3, W8 22 j) - W8 22 i)) = W9 := by
  funext v i
  by_cases hv : v = 21
  · subst hv
    simp only [Function.update_self, W9]
    rw [if_pos trivial]
    fin_cases i
    · change W8 21 0 * ((∑ j : Fin 3, W8 22 j) - W8 22 0) = Dual.mk (-1) (-9)
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, wR, T1, T2, T3, T4, T5, T6, T7, T8, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W8 21 1 * ((∑ j : Fin 3, W8 22 j) - W8 22 1) = Dual.mk (-1) 9
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, wR, T1, T2, T3, T4, T5, T6, T7, T8, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W8 21 2 * ((∑ j : Fin 3, W8 22 j) - W8 22 2) = Dual.mk 0 0
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, wR, T1, T2, T3, T4, T5, T6, T7, T8, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
  · rw [Function.update_of_ne hv]
    simp [W9, if_neg hv]



lemma update10 :
    Function.update W9 20 (fun i => W9 20 i * ((∑ j : Fin 3, W9 21 j) - W9 21 i)) = W10 := by
  funext v i
  by_cases hv : v = 20
  · subst hv
    simp only [Function.update_self, W10]
    rw [if_pos trivial]
    fin_cases i
    · change W9 20 0 * ((∑ j : Fin 3, W9 21 j) - W9 21 0) = Dual.mk (-1) (17/2)
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W9 20 1 * ((∑ j : Fin 3, W9 21 j) - W9 21 1) = Dual.mk 1 (17/2)
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W9 20 2 * ((∑ j : Fin 3, W9 21 j) - W9 21 2) = Dual.mk 0 2
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
  · rw [Function.update_of_ne hv]
    simp [W10, if_neg hv]



lemma update11 :
    Function.update W10 19 (fun i => W10 19 i * ((∑ j : Fin 3, W10 20 j) - W10 20 i)) = W11 := by
  funext v i
  by_cases hv : v = 19
  · subst hv
    simp only [Function.update_self, W11]
    rw [if_pos trivial]
    fin_cases i
    · change W10 19 0 * ((∑ j : Fin 3, W10 20 j) - W10 20 0) = Dual.mk 1 11
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W10 19 1 * ((∑ j : Fin 3, W10 20 j) - W10 20 1) = Dual.mk 1 (-11)
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W10 19 2 * ((∑ j : Fin 3, W10 20 j) - W10 20 2) = Dual.mk 0 0
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
  · rw [Function.update_of_ne hv]
    simp [W11, if_neg hv]



lemma update12 :
    Function.update W11 18 (fun i => W11 18 i * ((∑ j : Fin 3, W11 19 j) - W11 19 i)) = W12 := by
  funext v i
  by_cases hv : v = 18
  · subst hv
    simp only [Function.update_self, W12]
    rw [if_pos trivial]
    fin_cases i
    · change W11 18 0 * ((∑ j : Fin 3, W11 19 j) - W11 19 0) = Dual.mk 1 (-21/2)
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W11 18 1 * ((∑ j : Fin 3, W11 19 j) - W11 19 1) = Dual.mk (-1) (-21/2)
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W11 18 2 * ((∑ j : Fin 3, W11 19 j) - W11 19 2) = Dual.mk 0 (-2)
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
  · rw [Function.update_of_ne hv]
    simp [W12, if_neg hv]



lemma update13 :
    Function.update W12 17 (fun i => W12 17 i * ((∑ j : Fin 3, W12 18 j) - W12 18 i)) = W13 := by
  funext v i
  by_cases hv : v = 17
  · subst hv
    simp only [Function.update_self, W13]
    rw [if_pos trivial]
    fin_cases i
    · change W12 17 0 * ((∑ j : Fin 3, W12 18 j) - W12 18 0) = Dual.mk (-1) (-13)
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W12 17 1 * ((∑ j : Fin 3, W12 18 j) - W12 18 1) = Dual.mk (-1) 13
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W12 17 2 * ((∑ j : Fin 3, W12 18 j) - W12 18 2) = Dual.mk 0 0
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
  · rw [Function.update_of_ne hv]
    simp [W13, if_neg hv]



lemma update14 :
    Function.update W13 16 (fun i => W13 16 i * ((∑ j : Fin 3, W13 17 j) - W13 17 i)) = W14 := by
  funext v i
  by_cases hv : v = 16
  · subst hv
    simp only [Function.update_self, W14]
    rw [if_pos trivial]
    fin_cases i
    · change W13 16 0 * ((∑ j : Fin 3, W13 17 j) - W13 17 0) = Dual.mk (-1) (25/2)
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W13 16 1 * ((∑ j : Fin 3, W13 17 j) - W13 17 1) = Dual.mk 1 (25/2)
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W13 16 2 * ((∑ j : Fin 3, W13 17 j) - W13 17 2) = Dual.mk 0 2
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
  · rw [Function.update_of_ne hv]
    simp [W14, if_neg hv]



lemma update15 :
    Function.update W14 0 (fun i => W14 0 i * ((∑ j : Fin 3, W14 16 j) - W14 16 i)) = W15 := by
  funext v i
  by_cases hv : v = 0
  · subst hv
    simp only [Function.update_self, W15]
    rw [if_pos trivial]
    fin_cases i
    · change W14 0 0 * ((∑ j : Fin 3, W14 16 j) - W14 16 0) = Dual.mk 1 15
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W14 0 1 * ((∑ j : Fin 3, W14 16 j) - W14 16 1) = Dual.mk 1 (-15)
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W14 0 2 * ((∑ j : Fin 3, W14 16 j) - W14 16 2) = Dual.mk 0 0
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
  · rw [Function.update_of_ne hv]
    simp [W15, if_neg hv]



lemma update16 :
    Function.update W15 13 (fun i => W15 13 i * ((∑ j : Fin 3, W15 14 j) - W15 14 i)) = W16 := by
  funext v i
  by_cases hv : v = 13
  · subst hv
    simp only [Function.update_self, W16]
    rw [if_pos trivial]
    fin_cases i
    · change W15 13 0 * ((∑ j : Fin 3, W15 14 j) - W15 14 0) = Dual.mk (-1) (-1)
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W15 13 1 * ((∑ j : Fin 3, W15 14 j) - W15 14 1) = Dual.mk (-1) 1
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W15 13 2 * ((∑ j : Fin 3, W15 14 j) - W15 14 2) = Dual.mk 0 0
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
  · rw [Function.update_of_ne hv]
    simp [W16, if_neg hv]



lemma update17 :
    Function.update W16 12 (fun i => W16 12 i * ((∑ j : Fin 3, W16 13 j) - W16 13 i)) = W17 := by
  funext v i
  by_cases hv : v = 12
  · subst hv
    simp only [Function.update_self, W17]
    rw [if_pos trivial]
    fin_cases i
    · change W16 12 0 * ((∑ j : Fin 3, W16 13 j) - W16 13 0) = Dual.mk (-1) (1/2)
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W16 12 1 * ((∑ j : Fin 3, W16 13 j) - W16 13 1) = Dual.mk 1 (1/2)
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W16 12 2 * ((∑ j : Fin 3, W16 13 j) - W16 13 2) = Dual.mk 0 2
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
  · rw [Function.update_of_ne hv]
    simp [W17, if_neg hv]



lemma update18 :
    Function.update W17 11 (fun i => W17 11 i * ((∑ j : Fin 3, W17 12 j) - W17 12 i)) = W18 := by
  funext v i
  by_cases hv : v = 11
  · subst hv
    simp only [Function.update_self, W18]
    rw [if_pos trivial]
    fin_cases i
    · change W17 11 0 * ((∑ j : Fin 3, W17 12 j) - W17 12 0) = Dual.mk 1 3
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W17 11 1 * ((∑ j : Fin 3, W17 12 j) - W17 12 1) = Dual.mk 1 (-3)
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W17 11 2 * ((∑ j : Fin 3, W17 12 j) - W17 12 2) = Dual.mk 0 0
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
  · rw [Function.update_of_ne hv]
    simp [W18, if_neg hv]



lemma update19 :
    Function.update W18 10 (fun i => W18 10 i * ((∑ j : Fin 3, W18 11 j) - W18 11 i)) = W19 := by
  funext v i
  by_cases hv : v = 10
  · subst hv
    simp only [Function.update_self, W19]
    rw [if_pos trivial]
    fin_cases i
    · change W18 10 0 * ((∑ j : Fin 3, W18 11 j) - W18 11 0) = Dual.mk 1 (-5/2)
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W18 10 1 * ((∑ j : Fin 3, W18 11 j) - W18 11 1) = Dual.mk (-1) (-5/2)
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W18 10 2 * ((∑ j : Fin 3, W18 11 j) - W18 11 2) = Dual.mk 0 (-2)
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
  · rw [Function.update_of_ne hv]
    simp [W19, if_neg hv]



lemma update20 :
    Function.update W19 9 (fun i => W19 9 i * ((∑ j : Fin 3, W19 10 j) - W19 10 i)) = W20 := by
  funext v i
  by_cases hv : v = 9
  · subst hv
    simp only [Function.update_self, W20]
    rw [if_pos trivial]
    fin_cases i
    · change W19 9 0 * ((∑ j : Fin 3, W19 10 j) - W19 10 0) = Dual.mk (-1) (-5)
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W19 9 1 * ((∑ j : Fin 3, W19 10 j) - W19 10 1) = Dual.mk (-1) 5
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W19 9 2 * ((∑ j : Fin 3, W19 10 j) - W19 10 2) = Dual.mk 0 0
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
  · rw [Function.update_of_ne hv]
    simp [W20, if_neg hv]



lemma update21 :
    Function.update W20 8 (fun i => W20 8 i * ((∑ j : Fin 3, W20 9 j) - W20 9 i)) = W21 := by
  funext v i
  by_cases hv : v = 8
  · subst hv
    simp only [Function.update_self, W21]
    rw [if_pos trivial]
    fin_cases i
    · change W20 8 0 * ((∑ j : Fin 3, W20 9 j) - W20 9 0) = Dual.mk (-1) (9/2)
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19, T20, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W20 8 1 * ((∑ j : Fin 3, W20 9 j) - W20 9 1) = Dual.mk 1 (9/2)
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19, T20, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W20 8 2 * ((∑ j : Fin 3, W20 9 j) - W20 9 2) = Dual.mk 0 2
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19, T20, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
  · rw [Function.update_of_ne hv]
    simp [W21, if_neg hv]



lemma update22 :
    Function.update W21 8 (fun i => W21 8 i * ((∑ j : Fin 3, W21 15 j) - W21 15 i)) = W22 := by
  funext v i
  by_cases hv : v = 8
  · subst hv
    simp only [Function.update_self, W22]
    rw [if_pos trivial]
    fin_cases i
    · change W21 8 0 * ((∑ j : Fin 3, W21 15 j) - W21 15 0) = Dual.mk 1 (-4)
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19, T20, T21, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W21 8 1 * ((∑ j : Fin 3, W21 15 j) - W21 15 1) = Dual.mk 1 4
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19, T20, T21, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W21 8 2 * ((∑ j : Fin 3, W21 15 j) - W21 15 2) = Dual.mk 0 0
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19, T20, T21, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
  · rw [Function.update_of_ne hv]
    simp [W22, if_neg hv]



lemma update23 :
    Function.update W22 7 (fun i => W22 7 i * ((∑ j : Fin 3, W22 8 j) - W22 8 i)) = W23 := by
  funext v i
  by_cases hv : v = 7
  · subst hv
    simp only [Function.update_self, W23]
    rw [if_pos trivial]
    fin_cases i
    · change W22 7 0 * ((∑ j : Fin 3, W22 8 j) - W22 8 0) = Dual.mk 1 (9/2)
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19, T20, T21, T22, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W22 7 1 * ((∑ j : Fin 3, W22 8 j) - W22 8 1) = Dual.mk (-1) (9/2)
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19, T20, T21, T22, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W22 7 2 * ((∑ j : Fin 3, W22 8 j) - W22 8 2) = Dual.mk 0 (-2)
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19, T20, T21, T22, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
  · rw [Function.update_of_ne hv]
    simp [W23, if_neg hv]



lemma update24 :
    Function.update W23 6 (fun i => W23 6 i * ((∑ j : Fin 3, W23 7 j) - W23 7 i)) = W24 := by
  funext v i
  by_cases hv : v = 6
  · subst hv
    simp only [Function.update_self, W24]
    rw [if_pos trivial]
    fin_cases i
    · change W23 6 0 * ((∑ j : Fin 3, W23 7 j) - W23 7 0) = Dual.mk (-1) 2
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19, T20, T21, T22, T23, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W23 6 1 * ((∑ j : Fin 3, W23 7 j) - W23 7 1) = Dual.mk (-1) (-2)
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19, T20, T21, T22, T23, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W23 6 2 * ((∑ j : Fin 3, W23 7 j) - W23 7 2) = Dual.mk 0 0
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19, T20, T21, T22, T23, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
  · rw [Function.update_of_ne hv]
    simp [W24, if_neg hv]



lemma update25 :
    Function.update W24 5 (fun i => W24 5 i * ((∑ j : Fin 3, W24 6 j) - W24 6 i)) = W25 := by
  funext v i
  by_cases hv : v = 5
  · subst hv
    simp only [Function.update_self, W25]
    rw [if_pos trivial]
    fin_cases i
    · change W24 5 0 * ((∑ j : Fin 3, W24 6 j) - W24 6 0) = Dual.mk (-1) (-5/2)
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19, T20, T21, T22, T23, T24, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W24 5 1 * ((∑ j : Fin 3, W24 6 j) - W24 6 1) = Dual.mk 1 (-5/2)
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19, T20, T21, T22, T23, T24, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W24 5 2 * ((∑ j : Fin 3, W24 6 j) - W24 6 2) = Dual.mk 0 2
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19, T20, T21, T22, T23, T24, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
  · rw [Function.update_of_ne hv]
    simp [W25, if_neg hv]



lemma update26 :
    Function.update W25 4 (fun i => W25 4 i * ((∑ j : Fin 3, W25 5 j) - W25 5 i)) = W26 := by
  funext v i
  by_cases hv : v = 4
  · subst hv
    simp only [Function.update_self, W26]
    rw [if_pos trivial]
    fin_cases i
    · change W25 4 0 * ((∑ j : Fin 3, W25 5 j) - W25 5 0) = Dual.mk 1 0
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19, T20, T21, T22, T23, T24, T25, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W25 4 1 * ((∑ j : Fin 3, W25 5 j) - W25 5 1) = Dual.mk 1 0
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19, T20, T21, T22, T23, T24, T25, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W25 4 2 * ((∑ j : Fin 3, W25 5 j) - W25 5 2) = Dual.mk 0 0
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19, T20, T21, T22, T23, T24, T25, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
  · rw [Function.update_of_ne hv]
    simp [W26, if_neg hv]



lemma update27 :
    Function.update W26 0 (fun i => W26 0 i * ((∑ j : Fin 3, W26 4 j) - W26 4 i)) = W27 := by
  funext v i
  by_cases hv : v = 0
  · subst hv
    simp only [Function.update_self, W27]
    rw [if_pos trivial]
    fin_cases i
    · change W26 0 0 * ((∑ j : Fin 3, W26 4 j) - W26 4 0) = Dual.mk 1 15
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19, T20, T21, T22, T23, T24, T25, T26, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W26 0 1 * ((∑ j : Fin 3, W26 4 j) - W26 4 1) = Dual.mk 1 (-15)
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19, T20, T21, T22, T23, T24, T25, T26, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W26 0 2 * ((∑ j : Fin 3, W26 4 j) - W26 4 2) = Dual.mk 0 0
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19, T20, T21, T22, T23, T24, T25, T26, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
  · rw [Function.update_of_ne hv]
    simp [W27, if_neg hv]



lemma update28 :
    Function.update W27 2 (fun i => W27 2 i * ((∑ j : Fin 3, W27 3 j) - W27 3 i)) = W28 := by
  funext v i
  by_cases hv : v = 2
  · subst hv
    simp only [Function.update_self, W28]
    rw [if_pos trivial]
    fin_cases i
    · change W27 2 0 * ((∑ j : Fin 3, W27 3 j) - W27 3 0) = Dual.mk (-1) (-1)
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19, T20, T21, T22, T23, T24, T25, T26, T27, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W27 2 1 * ((∑ j : Fin 3, W27 3 j) - W27 3 1) = Dual.mk (-1) 1
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19, T20, T21, T22, T23, T24, T25, T26, T27, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W27 2 2 * ((∑ j : Fin 3, W27 3 j) - W27 3 2) = Dual.mk 0 0
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19, T20, T21, T22, T23, T24, T25, T26, T27, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
  · rw [Function.update_of_ne hv]
    simp [W28, if_neg hv]



lemma update29 :
    Function.update W28 0 (fun i => W28 0 i * ((∑ j : Fin 3, W28 2 j) - W28 2 i)) = W29 := by
  funext v i
  by_cases hv : v = 0
  · subst hv
    simp only [Function.update_self, W29]
    rw [if_pos trivial]
    fin_cases i
    · change W28 0 0 * ((∑ j : Fin 3, W28 2 j) - W28 2 0) = Dual.mk (-1) (-14)
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19, T20, T21, T22, T23, T24, T25, T26, T27, T28, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W28 0 1 * ((∑ j : Fin 3, W28 2 j) - W28 2 1) = Dual.mk (-1) 14
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19, T20, T21, T22, T23, T24, T25, T26, T27, T28, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W28 0 2 * ((∑ j : Fin 3, W28 2 j) - W28 2 2) = Dual.mk 0 0
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19, T20, T21, T22, T23, T24, T25, T26, T27, T28, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
  · rw [Function.update_of_ne hv]
    simp [W29, if_neg hv]



lemma update30 :
    Function.update W29 0 (fun i => W29 0 i * ((∑ j : Fin 3, W29 1 j) - W29 1 i)) = W30 := by
  funext v i
  by_cases hv : v = 0
  · subst hv
    simp only [Function.update_self, W30]
    rw [if_pos trivial]
    fin_cases i
    · change W29 0 0 * ((∑ j : Fin 3, W29 1 j) - W29 1 0) = Dual.mk 1 (29/2)
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19, T20, T21, T22, T23, T24, T25, T26, T27, T28, T29, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W29 0 1 * ((∑ j : Fin 3, W29 1 j) - W29 1 1) = Dual.mk (-1) (29/2)
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19, T20, T21, T22, T23, T24, T25, T26, T27, T28, T29, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
    · change W29 0 2 * ((∑ j : Fin 3, W29 1 j) - W29 1 2) = Dual.mk 0 0
      simp only [W0, W1, W2, W3, W4, W5, W6, W7, W8, W9, W10, W11, W12, W13, W14, W15, W16, W17, W18, W19, W20, W21, W22, W23, W24, W25, W26, W27, W28, W29, wR, T1, T2, T3, T4, T5, T6, T7, T8, T9, T10, T11, T12, T13, T14, T15, T16, T17, T18, T19, T20, T21, T22, T23, T24, T25, T26, T27, T28, T29, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]
      apply Dual.ext <;> first | (simp +decide <;> norm_num) | norm_num
  · rw [Function.update_of_ne hv]
    simp [W30, if_neg hv]



lemma partFunOn_zero (w : Fin 31 → Fin 3 → Dual) :
    LiElim.partFunOn Li.T ({0} : Finset (Fin 31)) w = w 0 0 + w 0 1 + w 0 2 := by
  classical
  let e0 : {v // v ∈ ({0} : Finset (Fin 31))} := ⟨0, Finset.mem_singleton_self 0⟩
  have e0_unique : ∀ a : {v // v ∈ ({0} : Finset (Fin 31))}, a = e0 := by
    intro a
    exact Subtype.ext (Finset.mem_singleton.mp a.2)
  have hproper : ∀ κ : {v // v ∈ ({0} : Finset (Fin 31))} → Fin 3,
      (∀ u v : {v // v ∈ ({0} : Finset (Fin 31))}, Li.T.Adj u v → κ u ≠ κ v) := by
    intro κ u v huv
    have hu : (u : Fin 31) = 0 := Finset.mem_singleton.mp u.2
    have hv : (v : Fin 31) = 0 := Finset.mem_singleton.mp v.2
    rw [hu, hv] at huv
    exact (Li.T.loopless.irrefl 0 huv).elim
  let ee : ({v // v ∈ ({0} : Finset (Fin 31))} → Fin 3) ≃ Fin 3 :=
    { toFun := fun κ => κ e0
      invFun := fun i => fun _ => i
      left_inv := fun κ => by
        funext a
        rw [e0_unique a]
      right_inv := fun i => rfl }
  rw [LiElim.partFunOn]
  trans ∑ κ : {v // v ∈ ({0} : Finset (Fin 31))} → Fin 3, w 0 (κ e0)
  · apply Finset.sum_congr rfl
    intro κ _
    rw [if_pos (hproper κ)]
    have hattach : ({0} : Finset (Fin 31)).attach = {e0} := by
      ext a
      simp only [Finset.mem_attach, Finset.mem_singleton, true_iff]
      exact e0_unique a
    rw [hattach, Finset.prod_singleton]
  · rw [Fintype.sum_equiv ee _ _ ?_]
    · rw [Fin.sum_univ_three]
    · intro κ
      rfl



set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem coeff_29 : (LiElim.partFunOn Li.T Finset.univ W0).c1 = 29 := by
  have step1 : LiElim.partFunOn Li.T Finset.univ W0 = LiElim.partFunOn Li.T (Finset.univ.erase 30) W1 := by
    rw [LiElim.partFunOn_erase Li.T Finset.univ 30 29 (by decide) (by decide) (by decide) (by decide) W0, update1]
  rw [step1]
  have step2 : LiElim.partFunOn Li.T (Finset.univ.erase 30) W1 = LiElim.partFunOn Li.T ((Finset.univ.erase 30).erase 29) W2 := by
    rw [LiElim.partFunOn_erase Li.T (Finset.univ.erase 30) 29 28 (by decide) (by decide) (by decide) (by decide) W1, update2]
  rw [step2]
  have step3 : LiElim.partFunOn Li.T ((Finset.univ.erase 30).erase 29) W2 = LiElim.partFunOn Li.T (((Finset.univ.erase 30).erase 29).erase 28) W3 := by
    rw [LiElim.partFunOn_erase Li.T ((Finset.univ.erase 30).erase 29) 28 27 (by decide) (by decide) (by decide) (by decide) W2, update3]
  rw [step3]
  have step4 : LiElim.partFunOn Li.T (((Finset.univ.erase 30).erase 29).erase 28) W3 = LiElim.partFunOn Li.T ((((Finset.univ.erase 30).erase 29).erase 28).erase 27) W4 := by
    rw [LiElim.partFunOn_erase Li.T (((Finset.univ.erase 30).erase 29).erase 28) 27 26 (by decide) (by decide) (by decide) (by decide) W3, update4]
  rw [step4]
  have step5 : LiElim.partFunOn Li.T ((((Finset.univ.erase 30).erase 29).erase 28).erase 27) W4 = LiElim.partFunOn Li.T (((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26) W5 := by
    rw [LiElim.partFunOn_erase Li.T ((((Finset.univ.erase 30).erase 29).erase 28).erase 27) 26 25 (by decide) (by decide) (by decide) (by decide) W4, update5]
  rw [step5]
  have step6 : LiElim.partFunOn Li.T (((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26) W5 = LiElim.partFunOn Li.T ((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25) W6 := by
    rw [LiElim.partFunOn_erase Li.T (((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26) 25 24 (by decide) (by decide) (by decide) (by decide) W5, update6]
  rw [step6]
  have step7 : LiElim.partFunOn Li.T ((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25) W6 = LiElim.partFunOn Li.T (((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24) W7 := by
    rw [LiElim.partFunOn_erase Li.T ((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25) 24 23 (by decide) (by decide) (by decide) (by decide) W6, update7]
  rw [step7]
  have step8 : LiElim.partFunOn Li.T (((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24) W7 = LiElim.partFunOn Li.T ((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23) W8 := by
    rw [LiElim.partFunOn_erase Li.T (((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24) 23 22 (by decide) (by decide) (by decide) (by decide) W7, update8]
  rw [step8]
  have step9 : LiElim.partFunOn Li.T ((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23) W8 = LiElim.partFunOn Li.T (((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22) W9 := by
    rw [LiElim.partFunOn_erase Li.T ((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23) 22 21 (by decide) (by decide) (by decide) (by decide) W8, update9]
  rw [step9]
  have step10 : LiElim.partFunOn Li.T (((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22) W9 = LiElim.partFunOn Li.T ((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21) W10 := by
    rw [LiElim.partFunOn_erase Li.T (((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22) 21 20 (by decide) (by decide) (by decide) (by decide) W9, update10]
  rw [step10]
  have step11 : LiElim.partFunOn Li.T ((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21) W10 = LiElim.partFunOn Li.T (((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20) W11 := by
    rw [LiElim.partFunOn_erase Li.T ((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21) 20 19 (by decide) (by decide) (by decide) (by decide) W10, update11]
  rw [step11]
  have step12 : LiElim.partFunOn Li.T (((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20) W11 = LiElim.partFunOn Li.T ((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19) W12 := by
    rw [LiElim.partFunOn_erase Li.T (((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20) 19 18 (by decide) (by decide) (by decide) (by decide) W11, update12]
  rw [step12]
  have step13 : LiElim.partFunOn Li.T ((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19) W12 = LiElim.partFunOn Li.T (((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18) W13 := by
    rw [LiElim.partFunOn_erase Li.T ((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19) 18 17 (by decide) (by decide) (by decide) (by decide) W12, update13]
  rw [step13]
  have step14 : LiElim.partFunOn Li.T (((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18) W13 = LiElim.partFunOn Li.T ((((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18).erase 17) W14 := by
    rw [LiElim.partFunOn_erase Li.T (((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18) 17 16 (by decide) (by decide) (by decide) (by decide) W13, update14]
  rw [step14]
  have step15 : LiElim.partFunOn Li.T ((((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18).erase 17) W14 = LiElim.partFunOn Li.T (((((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18).erase 17).erase 16) W15 := by
    rw [LiElim.partFunOn_erase Li.T ((((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18).erase 17) 16 0 (by decide) (by decide) (by decide) (by decide) W14, update15]
  rw [step15]
  have step16 : LiElim.partFunOn Li.T (((((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18).erase 17).erase 16) W15 = LiElim.partFunOn Li.T ((((((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18).erase 17).erase 16).erase 14) W16 := by
    rw [LiElim.partFunOn_erase Li.T (((((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18).erase 17).erase 16) 14 13 (by decide) (by decide) (by decide) (by decide) W15, update16]
  rw [step16]
  have step17 : LiElim.partFunOn Li.T ((((((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18).erase 17).erase 16).erase 14) W16 = LiElim.partFunOn Li.T (((((((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18).erase 17).erase 16).erase 14).erase 13) W17 := by
    rw [LiElim.partFunOn_erase Li.T ((((((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18).erase 17).erase 16).erase 14) 13 12 (by decide) (by decide) (by decide) (by decide) W16, update17]
  rw [step17]
  have step18 : LiElim.partFunOn Li.T (((((((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18).erase 17).erase 16).erase 14).erase 13) W17 = LiElim.partFunOn Li.T ((((((((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18).erase 17).erase 16).erase 14).erase 13).erase 12) W18 := by
    rw [LiElim.partFunOn_erase Li.T (((((((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18).erase 17).erase 16).erase 14).erase 13) 12 11 (by decide) (by decide) (by decide) (by decide) W17, update18]
  rw [step18]
  have step19 : LiElim.partFunOn Li.T ((((((((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18).erase 17).erase 16).erase 14).erase 13).erase 12) W18 = LiElim.partFunOn Li.T (((((((((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18).erase 17).erase 16).erase 14).erase 13).erase 12).erase 11) W19 := by
    rw [LiElim.partFunOn_erase Li.T ((((((((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18).erase 17).erase 16).erase 14).erase 13).erase 12) 11 10 (by decide) (by decide) (by decide) (by decide) W18, update19]
  rw [step19]
  have step20 : LiElim.partFunOn Li.T (((((((((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18).erase 17).erase 16).erase 14).erase 13).erase 12).erase 11) W19 = LiElim.partFunOn Li.T ((((((((((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18).erase 17).erase 16).erase 14).erase 13).erase 12).erase 11).erase 10) W20 := by
    rw [LiElim.partFunOn_erase Li.T (((((((((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18).erase 17).erase 16).erase 14).erase 13).erase 12).erase 11) 10 9 (by decide) (by decide) (by decide) (by decide) W19, update20]
  rw [step20]
  have step21 : LiElim.partFunOn Li.T ((((((((((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18).erase 17).erase 16).erase 14).erase 13).erase 12).erase 11).erase 10) W20 = LiElim.partFunOn Li.T (((((((((((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18).erase 17).erase 16).erase 14).erase 13).erase 12).erase 11).erase 10).erase 9) W21 := by
    rw [LiElim.partFunOn_erase Li.T ((((((((((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18).erase 17).erase 16).erase 14).erase 13).erase 12).erase 11).erase 10) 9 8 (by decide) (by decide) (by decide) (by decide) W20, update21]
  rw [step21]
  have step22 : LiElim.partFunOn Li.T (((((((((((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18).erase 17).erase 16).erase 14).erase 13).erase 12).erase 11).erase 10).erase 9) W21 = LiElim.partFunOn Li.T ((((((((((((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18).erase 17).erase 16).erase 14).erase 13).erase 12).erase 11).erase 10).erase 9).erase 15) W22 := by
    rw [LiElim.partFunOn_erase Li.T (((((((((((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18).erase 17).erase 16).erase 14).erase 13).erase 12).erase 11).erase 10).erase 9) 15 8 (by decide) (by decide) (by decide) (by decide) W21, update22]
  rw [step22]
  have step23 : LiElim.partFunOn Li.T ((((((((((((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18).erase 17).erase 16).erase 14).erase 13).erase 12).erase 11).erase 10).erase 9).erase 15) W22 = LiElim.partFunOn Li.T (((((((((((((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18).erase 17).erase 16).erase 14).erase 13).erase 12).erase 11).erase 10).erase 9).erase 15).erase 8) W23 := by
    rw [LiElim.partFunOn_erase Li.T ((((((((((((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18).erase 17).erase 16).erase 14).erase 13).erase 12).erase 11).erase 10).erase 9).erase 15) 8 7 (by decide) (by decide) (by decide) (by decide) W22, update23]
  rw [step23]
  have step24 : LiElim.partFunOn Li.T (((((((((((((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18).erase 17).erase 16).erase 14).erase 13).erase 12).erase 11).erase 10).erase 9).erase 15).erase 8) W23 = LiElim.partFunOn Li.T ((((((((((((((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18).erase 17).erase 16).erase 14).erase 13).erase 12).erase 11).erase 10).erase 9).erase 15).erase 8).erase 7) W24 := by
    rw [LiElim.partFunOn_erase Li.T (((((((((((((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18).erase 17).erase 16).erase 14).erase 13).erase 12).erase 11).erase 10).erase 9).erase 15).erase 8) 7 6 (by decide) (by decide) (by decide) (by decide) W23, update24]
  rw [step24]
  have step25 : LiElim.partFunOn Li.T ((((((((((((((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18).erase 17).erase 16).erase 14).erase 13).erase 12).erase 11).erase 10).erase 9).erase 15).erase 8).erase 7) W24 = LiElim.partFunOn Li.T (((((((((((((((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18).erase 17).erase 16).erase 14).erase 13).erase 12).erase 11).erase 10).erase 9).erase 15).erase 8).erase 7).erase 6) W25 := by
    rw [LiElim.partFunOn_erase Li.T ((((((((((((((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18).erase 17).erase 16).erase 14).erase 13).erase 12).erase 11).erase 10).erase 9).erase 15).erase 8).erase 7) 6 5 (by decide) (by decide) (by decide) (by decide) W24, update25]
  rw [step25]
  have step26 : LiElim.partFunOn Li.T (((((((((((((((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18).erase 17).erase 16).erase 14).erase 13).erase 12).erase 11).erase 10).erase 9).erase 15).erase 8).erase 7).erase 6) W25 = LiElim.partFunOn Li.T ((((((((((((((((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18).erase 17).erase 16).erase 14).erase 13).erase 12).erase 11).erase 10).erase 9).erase 15).erase 8).erase 7).erase 6).erase 5) W26 := by
    rw [LiElim.partFunOn_erase Li.T (((((((((((((((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18).erase 17).erase 16).erase 14).erase 13).erase 12).erase 11).erase 10).erase 9).erase 15).erase 8).erase 7).erase 6) 5 4 (by decide) (by decide) (by decide) (by decide) W25, update26]
  rw [step26]
  have step27 : LiElim.partFunOn Li.T ((((((((((((((((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18).erase 17).erase 16).erase 14).erase 13).erase 12).erase 11).erase 10).erase 9).erase 15).erase 8).erase 7).erase 6).erase 5) W26 = LiElim.partFunOn Li.T (((((((((((((((((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18).erase 17).erase 16).erase 14).erase 13).erase 12).erase 11).erase 10).erase 9).erase 15).erase 8).erase 7).erase 6).erase 5).erase 4) W27 := by
    rw [LiElim.partFunOn_erase Li.T ((((((((((((((((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18).erase 17).erase 16).erase 14).erase 13).erase 12).erase 11).erase 10).erase 9).erase 15).erase 8).erase 7).erase 6).erase 5) 4 0 (by decide) (by decide) (by decide) (by decide) W26, update27]
  rw [step27]
  have step28 : LiElim.partFunOn Li.T (((((((((((((((((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18).erase 17).erase 16).erase 14).erase 13).erase 12).erase 11).erase 10).erase 9).erase 15).erase 8).erase 7).erase 6).erase 5).erase 4) W27 = LiElim.partFunOn Li.T ((((((((((((((((((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18).erase 17).erase 16).erase 14).erase 13).erase 12).erase 11).erase 10).erase 9).erase 15).erase 8).erase 7).erase 6).erase 5).erase 4).erase 3) W28 := by
    rw [LiElim.partFunOn_erase Li.T (((((((((((((((((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18).erase 17).erase 16).erase 14).erase 13).erase 12).erase 11).erase 10).erase 9).erase 15).erase 8).erase 7).erase 6).erase 5).erase 4) 3 2 (by decide) (by decide) (by decide) (by decide) W27, update28]
  rw [step28]
  have step29 : LiElim.partFunOn Li.T ((((((((((((((((((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18).erase 17).erase 16).erase 14).erase 13).erase 12).erase 11).erase 10).erase 9).erase 15).erase 8).erase 7).erase 6).erase 5).erase 4).erase 3) W28 = LiElim.partFunOn Li.T (((((((((((((((((((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18).erase 17).erase 16).erase 14).erase 13).erase 12).erase 11).erase 10).erase 9).erase 15).erase 8).erase 7).erase 6).erase 5).erase 4).erase 3).erase 2) W29 := by
    rw [LiElim.partFunOn_erase Li.T ((((((((((((((((((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18).erase 17).erase 16).erase 14).erase 13).erase 12).erase 11).erase 10).erase 9).erase 15).erase 8).erase 7).erase 6).erase 5).erase 4).erase 3) 2 0 (by decide) (by decide) (by decide) (by decide) W28, update29]
  rw [step29]
  have step30 : LiElim.partFunOn Li.T (((((((((((((((((((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18).erase 17).erase 16).erase 14).erase 13).erase 12).erase 11).erase 10).erase 9).erase 15).erase 8).erase 7).erase 6).erase 5).erase 4).erase 3).erase 2) W29 = LiElim.partFunOn Li.T ((((((((((((((((((((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18).erase 17).erase 16).erase 14).erase 13).erase 12).erase 11).erase 10).erase 9).erase 15).erase 8).erase 7).erase 6).erase 5).erase 4).erase 3).erase 2).erase 1) W30 := by
    rw [LiElim.partFunOn_erase Li.T (((((((((((((((((((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18).erase 17).erase 16).erase 14).erase 13).erase 12).erase 11).erase 10).erase 9).erase 15).erase 8).erase 7).erase 6).erase 5).erase 4).erase 3).erase 2) 1 0 (by decide) (by decide) (by decide) (by decide) W29, update30]
  rw [step30]
  have hS : ((((((((((((((((((((((((((((((Finset.univ.erase 30).erase 29).erase 28).erase 27).erase 26).erase 25).erase 24).erase 23).erase 22).erase 21).erase 20).erase 19).erase 18).erase 17).erase 16).erase 14).erase 13).erase 12).erase 11).erase 10).erase 9).erase 15).erase 8).erase 7).erase 6).erase 5).erase 4).erase 3).erase 2).erase 1) = ({0} : Finset (Fin 31)) := by decide
  rw [hS, partFunOn_zero]
  simp only [W30, T30, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Dual.snd_add]
  norm_num


end LiCompute
end

-- ===== from lean/Conjectures/LiMain.lean =====
section
/-!
# The coefficient theorem for Li's counterexample

The coefficient of `e₃ e₂¹⁴` in the three-variable chromatic symmetric
polynomial of the explicit tree `Li.T` is `+29`.
-/

open MvPolynomial
open scoped BigOperators

namespace Li


/-- The numerical `t`-coefficient is `29`. -/
theorem coeff_eq_29 : (MvPolynomial.aeval wPoly (chromPoly T)).coeff 1 = 29 := by
  rw [← truncDual_snd (MvPolynomial.aeval wPoly (chromPoly T))]
  rw [truncDual_aeval]
  have hw : (fun i => truncDual (wPoly i)) = LiCompute.wR := by
    funext i
    fin_cases i
    · change truncDual (1 + Polynomial.C (1/2) * Polynomial.X) = Dual.mk 1 (1/2)
      simp [truncDual_C, truncDual_X]
      ext <;> simp
    · change truncDual (-1 + Polynomial.C (1/2) * Polynomial.X) = Dual.mk (-1) (1/2)
      simp [truncDual_C, truncDual_X]
      ext <;> simp
    · change truncDual (-Polynomial.X) = Dual.mk 0 (-1)
      simp [truncDual_X]
      ext <;> simp
  rw [hw]
  have hbridge : MvPolynomial.aeval LiCompute.wR (chromPoly T)
      = LiElim.partFunOn T Finset.univ (fun _ => LiCompute.wR) := by
    rw [aeval_chromPoly, Finset.sum_filter, ← LiBridge.partFunOn_univ]
  rw [hbridge]
  exact LiCompute.coeff_29



/-- **The Li coefficient theorem.**  The coefficient of `e₃ e₂¹⁴` in the
three-variable chromatic symmetric polynomial of the explicit 31-vertex tree is
`+29`. -/
theorem li_coefficient :
    ((MvPolynomial.esymmAlgEquiv (Fin 3) ℚ (n := 3) (by decide)).symm
      ⟨chromPoly T, chromPoly_isSymmetric T⟩).coeff
      (Finsupp.single (1 : Fin 3) 14 + Finsupp.single (2 : Fin 3) 1) = 29 := by
  rw [specialization_coeff (chromPoly T) (chromPoly_isSymmetric T)
    (chromPoly_isHomogeneous T)]
  exact coeff_eq_29


end Li
end

-- ===== from lean/Conjectures/LiFullCoeff.lean =====
section
/-!
# The full chromatic symmetric function of Li's tree

`Li.li_coefficient` proves the coefficient of `e₃ e₂¹⁴` in the three-variable
chromatic symmetric polynomial of the explicit 31-vertex tree `T`.

This file formalizes the bridge to the *full* chromatic symmetric function: the
sum over proper colourings by an arbitrary finite colour set, evaluated in as
many variables as there are colours.  Since the chromatic symmetric function of a
graph of order `31` is homogeneous of degree `31`, the coefficient of
`e₃ e₂¹⁴` is computed faithfully by the three-variable restriction: the
elementary basis element `e_j` with `j > 3` vanishes when only three variables are
kept, and `e_j` with `j ≤ 3` restricts to the corresponding elementary symmetric
polynomial in three variables.

The main result is `Li.full_li_coefficient`.
-/

open MvPolynomial SimpleGraph
open scoped BigOperators

open Li

namespace LiFull

/-! ## Multiset elementary symmetric functions and zero extension -/

section MultisetEsymm

open Finset

variable {R : Type*} [CommSemiring R]


/-- Recurrence for the multiset elementary symmetric functions. -/
lemma esymm_cons (a : R) (s : Multiset R) (n : ℕ) :
    (a ::ₘ s).esymm (n + 1) = s.esymm (n + 1) + a * s.esymm n := by
  rw [Multiset.esymm, Multiset.esymm, Multiset.esymm, Multiset.powersetCard_cons,
    Multiset.map_add, Multiset.sum_add]
  rw [show (Multiset.map Multiset.prod (Multiset.powersetCard (n + 1) s)).sum
      = s.esymm (n + 1) from rfl]
  rw [Multiset.map_map]
  rw [show (Multiset.prod ∘ Multiset.cons a) = fun x : Multiset R => a * x.prod by
    funext x; exact Multiset.prod_cons a x]
  rw [Multiset.sum_map_mul_left]



/-- Prepending a zero does not change the `n`-th elementary symmetric function. -/
lemma esymm_cons_zero (s : Multiset R) (n : ℕ) :
    (0 ::ₘ s).esymm (n + 1) = s.esymm (n + 1) := by
  rw [esymm_cons, zero_mul, add_zero]



/-- Adding a block of zeros does not change the `n`-th elementary symmetric function. -/
lemma esymm_replicate_zero_add (s : Multiset R) (c n : ℕ) :
    (Multiset.replicate c 0 + s).esymm n = s.esymm n := by
  induction c with
  | zero => simp
  | succ c ih =>
      rw [Multiset.replicate_succ]
      cases n with
      | zero => simp [Multiset.esymm, Multiset.powersetCard_zero_left]
      | succ n =>
          rw [Multiset.cons_add, esymm_cons_zero, ih]



omit [CommSemiring R] in
/-- The multiset of values of a function on `Fin (n+1)`, split off at `0`. -/
lemma multiset_map_univ_fin_succ {n : ℕ} (f : Fin (n + 1) → R) :
    (Finset.univ.val.map f : Multiset R)
      = f 0 ::ₘ (Finset.univ.val.map (fun i : Fin n => f i.succ)) := by
  rw [Finset.val_univ_fin, List.finRange_succ]
  simp only [List.map_cons, List.map_map, Multiset.map_coe]
  rfl



/-- A function that is identically zero has multiset of values a block of zeros. -/
lemma multiset_map_univ_fin_of_zero {n : ℕ} (f : Fin (n + 1) → R)
    (hf : ∀ i : Fin (n + 1), f i = 0) :
    (Finset.univ.val.map f : Multiset R) = Multiset.replicate (n+1) 0 := by
  rw [show f = fun _ => (0:R) from funext hf]
  simp [Finset.val_univ_fin, Multiset.coe_replicate, Multiset.replicate_succ]



/-- **Zero extension for elementary symmetric functions.**  If `f : Fin n → R`
agrees with `h : Fin j → R` on the first `j` coordinates and vanishes elsewhere,
then all elementary symmetric evaluations agree. -/
lemma esymm_map_univ_fin_eq {n j : ℕ} (hj : j ≤ n) (f : Fin n → R)
    (hf : ∀ i : Fin n, j ≤ i.val → f i = 0) (k : ℕ) :
    (Finset.univ.val.map f).esymm k
      = (Finset.univ.val.map (fun i : Fin j => f (Fin.castLE hj i))).esymm k := by
  induction n generalizing j k with
  | zero =>
      have hj0 : j = 0 := by omega
      subst hj0
      simp
  | succ n ih =>
      cases j with
      | zero =>
          have hrep : (Finset.univ.val.map f : Multiset R) = Multiset.replicate (n+1) 0 :=
            multiset_map_univ_fin_of_zero f (fun i => hf i (by omega))
          rw [hrep]
          have h := esymm_replicate_zero_add (0 : Multiset R) (n+1) k
          rw [show (Multiset.replicate (n+1) 0 : Multiset R)
              = Multiset.replicate (n+1) 0 + 0 by simp]
          rw [h]
          simp
      | succ j' =>
          have hj' : j' ≤ n := by omega
          rw [multiset_map_univ_fin_succ]
          rw [multiset_map_univ_fin_succ
            (fun i : Fin (j' + 1) => f (Fin.castLE (by omega : j' + 1 ≤ n + 1) i))]
          have hf' : ∀ i : Fin n, j' ≤ i.val → (fun i : Fin n => f i.succ) i = 0 := by
            intro i hi
            apply hf
            simp only [Fin.val_succ]
            omega
          have hEq : ∀ m, (Multiset.map (fun i : Fin n => f i.succ) univ.val).esymm m
              = (Multiset.map
                  (fun i : Fin j' => f (Fin.castLE (by omega : j' + 1 ≤ n + 1) (Fin.succ i)))
                  univ.val).esymm m := by
            intro m
            have h := ih hj' (fun i : Fin n => f i.succ) hf' m
            convert h using 2
            rw [show (fun i : Fin j' => f (Fin.castLE (by omega : j' + 1 ≤ n + 1) (Fin.succ i)))
                = (fun i : Fin j' => f (Fin.castLE hj' i).succ) from by
              funext i
              congr 1]
          cases k with
          | zero => simp [Multiset.esymm, Multiset.powersetCard_zero_left]
          | succ k =>
              rw [esymm_cons, esymm_cons, hEq k, hEq (k+1)]
              congr 1



/-- Zero extension, stated for `aeval` of an elementary symmetric polynomial. -/
lemma aeval_esymm_eq_of_zero_extend {R S : Type*} [CommSemiring R] [CommSemiring S]
    [Algebra R S] {n m : ℕ} (hmn : m ≤ n) (f : Fin n → S) (h : Fin m → S)
    (hf : ∀ i : Fin n, f i = if hi : i.val < m then h ⟨i.val, hi⟩ else 0) (k : ℕ) :
    aeval f (esymm (Fin n) R k) = aeval h (esymm (Fin m) R k) := by
  rw [aeval_esymm_eq_multiset_esymm, aeval_esymm_eq_multiset_esymm]
  have hf' : ∀ i : Fin n, m ≤ i.val → f i = 0 := by
    intro i hi
    rw [hf i]
    simp only [hi, Nat.not_lt, dif_neg]
  rw [esymm_map_univ_fin_eq hmn f hf' k]
  rw [show (fun i : Fin m => f (Fin.castLE hmn i)) = h from by
    funext i
    rw [hf (Fin.castLE hmn i)]
    simp]


end MultisetEsymm

/-! ## Reindexing sums over function spaces -/

section SumPi

variable {α β γ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α]
  [DecidableEq β] [AddCommMonoid M]


/-- A sum over all functions `α → β` of a term that vanishes whenever a value
lies outside the range of an embedding `γ ↪ β` equals the sum over functions
`α → γ`. -/
lemma sum_pi_of_vanishing (e : γ ↪ β) (F : (α → β) → M)
    (hF : ∀ f : α → β, ∀ x : α, f x ∉ Set.range (⇑e) → F f = 0) :
    ∑ f : α → β, F f = ∑ g : α → γ, F (fun x => e (g x)) := by
  classical
  let e' : (α → γ) → (α → β) := fun g => fun x => e (g x)
  have he' : Function.Injective e' := by
    intro g h hgh
    funext x
    exact e.injective (congrFun hgh x)
  have hzero : ∀ f : α → β, f ∉ Finset.univ.image e' → F f = 0 := by
    intro f hf
    by_contra hFne
    have hall : ∀ x : α, f x ∈ Set.range (⇑e) := by
      intro x
      by_contra hx
      exact hFne (hF f x hx)
    choose g hg using hall
    exact hf (Finset.mem_image.mpr ⟨g, Finset.mem_univ _, funext hg⟩)
  calc ∑ f : α → β, F f
      = ∑ f ∈ Finset.univ.image e', F f :=
          (Finset.sum_subset (by simp) (fun f _ hf => hzero f hf)).symm
    _ = ∑ g : α → γ, F (e' g) := by
        rw [Finset.sum_image]
        intro a _ b _ hab
        exact he' hab


end SumPi

/-! ## The full chromatic symmetric function -/

section FullChromatic

variable {V : Type*} [Fintype V] [DecidableEq V]






















end FullChromatic

/-! ## The three-variable restriction -/

section Restriction











lemma mem_range_iota_iff (i : Fin 31) : i ∈ Set.range (⇑iota) ↔ i.val < 3 := by
  constructor
  · rintro ⟨j, rfl⟩
    exact j.isLt
  · intro h
    exact ⟨⟨i.val, h⟩, by ext; rfl⟩



lemma restrict3_iota (j : Fin 3) : restrict3 (iota j) = MvPolynomial.X j := by
  simp [restrict3, iota]



lemma restrict3_of_not_mem (i : Fin 31) (h : i ∉ Set.range (⇑iota)) : restrict3 i = 0 := by
  have : ¬ i.val < 3 := fun hv => h ((mem_range_iota_iff i).mpr hv)
  simp [restrict3, this]



lemma kill31_X (i : Fin 31) : kill31 (MvPolynomial.X i) = restrict3 i := by
  simp [kill31]



/-- **Faithfulness of the three-variable restriction on the chromatic symmetric
function.**  Restricting all variables with index `≥ 3` to zero gives exactly the
three-variable chromatic symmetric polynomial. -/
theorem aeval_restrict3_fullChromPoly_T :
    MvPolynomial.aeval restrict3 (fullChromPoly T) = chromPoly T := by
  classical
  have hproper_iff : ∀ g : Fin 31 → Fin 3,
      fullProper T (fun x => iota (g x)) ↔ Li.proper3 T g := by
    intro g
    constructor
    · intro h u v huv heq
      exact h u v huv (by show iota (g u) = iota (g v); rw [heq])
    · intro h u v huv heq
      exact h u v huv (iota.injective heq)
  rw [fullChromPoly, map_sum]
  simp only [map_prod, MvPolynomial.aeval_X]
  rw [Finset.sum_filter]
  rw [sum_pi_of_vanishing iota
    (fun κ : Fin 31 → Fin 31 => if fullProper T κ then ∏ v, restrict3 (κ v) else 0)]
  · rw [Li.chromPoly, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro g _
    by_cases hp : Li.proper3 T g
    · rw [if_pos hp, if_pos ((hproper_iff g).mpr hp)]
      apply Finset.prod_congr rfl
      intro v _
      exact restrict3_iota (g v)
    · rw [if_neg hp, if_neg (fun h => hp ((hproper_iff g).mp h))]
  · intro κ x hx
    have h0 : restrict3 (κ x) = 0 := restrict3_of_not_mem (κ x) hx
    by_cases hproper : fullProper T κ
    · rw [if_pos hproper]
      rw [Finset.prod_eq_zero (Finset.mem_univ x) h0]
    · rw [if_neg hproper]


end Restriction

/-! ## Coefficient preservation under the three-variable restriction -/

section KillCoeff


lemma kill31_X_iota (j : Fin 3) : kill31 (MvPolynomial.X (iota j)) = MvPolynomial.X j := by
  rw [kill31_X, restrict3_iota]



lemma kill31_X_of_not_mem (i : Fin 31) (h : i ∉ Set.range (⇑iota)) :
    kill31 (MvPolynomial.X i) = 0 := by
  rw [kill31_X, restrict3_of_not_mem i h]



lemma kill31_C (c : ℚ) : kill31 (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [kill31]



lemma kill31_rename_iota (q : MvPolynomial (Fin 3) ℚ) :
    kill31 (MvPolynomial.rename (⇑iota) q) = q := by
  rw [MvPolynomial.rename_eq_aeval]
  change ((kill31).comp (MvPolynomial.aeval (MvPolynomial.X ∘ ⇑iota))) q = q
  rw [MvPolynomial.comp_aeval]
  simp only [Function.comp_apply, kill31_X_iota]
  simp



lemma kill31_monomial_of_support (d : Fin 31 →₀ ℕ) (c : ℚ)
    (hd : ↑d.support ⊆ Set.range (⇑iota)) :
    kill31 (MvPolynomial.monomial d c)
      = MvPolynomial.monomial (Finsupp.comapDomain (⇑iota) d iota.injective.injOn) c := by
  have hd_eq : Finsupp.embDomain iota (Finsupp.comapDomain (⇑iota) d iota.injective.injOn) = d :=
    Finsupp.embDomain_comapDomain hd
  conv_lhs => rw [← hd_eq]
  rw [Finsupp.embDomain_eq_mapDomain, ← MvPolynomial.rename_monomial]
  rw [kill31_rename_iota]



lemma kill31_monomial_of_not_support (d : Fin 31 →₀ ℕ) (c : ℚ)
    (hd : ¬ ↑d.support ⊆ Set.range (⇑iota)) :
    kill31 (MvPolynomial.monomial d c) = 0 := by
  obtain ⟨i, hi, hir⟩ := Set.not_subset.mp hd
  rw [MvPolynomial.monomial_eq]
  rw [map_mul, kill31_C]
  rw [Finsupp.prod, map_prod]
  rw [Finset.prod_eq_zero (i := i) hi]
  · simp
  · rw [map_pow, kill31_X_of_not_mem i hir]
    have hdi : d i ≠ 0 := Finsupp.mem_support_iff.mp hi
    exact zero_pow hdi



lemma comapDomain_eq_iff {d : Fin 31 →₀ ℕ} {e : Fin 3 →₀ ℕ}
    (hd : ↑d.support ⊆ Set.range (⇑iota)) :
    Finsupp.comapDomain (⇑iota) d iota.injective.injOn = e
      ↔ d = Finsupp.embDomain iota e := by
  constructor
  · intro h
    rw [← Finsupp.embDomain_comapDomain (f := iota) (g := d) hd, h]
  · intro h
    rw [h]
    exact Finsupp.comapDomain_embDomain iota e



lemma kill31_monomial_coeff (d : Fin 31 →₀ ℕ) (c : ℚ) (e : Fin 3 →₀ ℕ) :
    (kill31 (MvPolynomial.monomial d c)).coeff e
      = if d = Finsupp.embDomain iota e then c else 0 := by
  by_cases hd : ↑d.support ⊆ Set.range (⇑iota)
  · rw [kill31_monomial_of_support d c hd, MvPolynomial.coeff_monomial]
    by_cases h : Finsupp.comapDomain (⇑iota) d iota.injective.injOn = e
    · rw [if_pos h, if_pos ((comapDomain_eq_iff hd).mp h)]
    · have hne : ¬ (d = Finsupp.embDomain iota e) :=
        fun h' => h ((comapDomain_eq_iff hd).mpr h')
      rw [if_neg h, if_neg hne]
  · have hne : d ≠ Finsupp.embDomain iota e := by
      intro hde
      exact hd ((Finsupp.mem_range_embDomain_iff iota d).mp ⟨e, hde.symm⟩)
    rw [kill31_monomial_of_not_support d c hd]
    simp [hne]



/-- Coefficient extraction through the three-variable restriction: for any
polynomial in 31 variables, the coefficients at `e` and at the embedded
exponent `e` agree. -/
lemma kill31_coeff (q : MvPolynomial (Fin 31) ℚ) (e : Fin 3 →₀ ℕ) :
    (kill31 q).coeff e = q.coeff (Finsupp.embDomain iota e) := by
  conv_lhs => rw [MvPolynomial.as_sum q]
  conv_rhs => rw [MvPolynomial.as_sum q]
  rw [map_sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [kill31_monomial_coeff, MvPolynomial.coeff_monomial]


end KillCoeff

/-! ## The bridge theorem -/

section Bridge








lemma esymm_fin3_eq_zero_of_gt {k : ℕ} (hk : 3 < k) :
    MvPolynomial.esymm (Fin 3) ℚ k = 0 := by
  rw [MvPolynomial.esymm]
  have h : (Finset.univ : Finset (Fin 3)).card < k := by simpa using hk
  rw [Finset.powersetCard_eq_empty.mpr h]
  simp



/-- The elementary symmetric functions of the zero-extended vector agree with
those of the three variables. -/
lemma aeval_restrict3_esymm (k : ℕ) :
    MvPolynomial.aeval restrict3 (MvPolynomial.esymm (Fin 31) ℚ k)
      = MvPolynomial.esymm (Fin 3) ℚ k := by
  have h := aeval_esymm_eq_of_zero_extend (R := ℚ) (S := MvPolynomial (Fin 3) ℚ)
    (by decide : 3 ≤ 31) restrict3
    (fun j : Fin 3 => MvPolynomial.X j) (by intro i; rfl) k
  simpa using h



lemma aeval_esymm31_fullECoords :
    MvPolynomial.aeval (fun i : Fin 31 => MvPolynomial.esymm (Fin 31) ℚ (i.val + 1))
      fullECoords = fullChromPoly T := by
  have h2 := (MvPolynomial.esymmAlgEquiv (Fin 31) ℚ (n := 31) (by decide)).apply_symm_apply
    ⟨fullChromPoly T, fullChromPoly_isSymmetric T⟩
  have h3 := congrArg Subtype.val h2
  rw [MvPolynomial.esymmAlgEquiv_apply] at h3
  rw [MvPolynomial.esymmAlgHom_apply] at h3
  simpa [fullECoords] using h3



lemma aeval_esymm3_chromECoords :
    MvPolynomial.aeval (fun j : Fin 3 => MvPolynomial.esymm (Fin 3) ℚ (j.val + 1))
      chromECoords = chromPoly T := by
  have h2 := (MvPolynomial.esymmAlgEquiv (Fin 3) ℚ (n := 3) (by decide)).apply_symm_apply
    ⟨chromPoly T, chromPoly_isSymmetric T⟩
  have h3 := congrArg Subtype.val h2
  rw [MvPolynomial.esymmAlgEquiv_apply] at h3
  rw [MvPolynomial.esymmAlgHom_apply] at h3
  simpa [chromECoords] using h3



/-- The `aeval` map along the three-variable elementary generators factors
through the three-variable restriction. -/
lemma aeval_esymm3_factors :
    (MvPolynomial.aeval (fun i : Fin 31 => MvPolynomial.esymm (Fin 3) ℚ (i.val + 1)))
      = (MvPolynomial.aeval (fun j : Fin 3 => MvPolynomial.esymm (Fin 3) ℚ (j.val + 1))).comp
          kill31 := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply, kill31_X]
  simp only [restrict3]
  by_cases h : i.val < 3
  · rw [dif_pos h]
    simp
  · rw [dif_neg h]
    rw [MvPolynomial.aeval_X]
    have hzero : MvPolynomial.esymm (Fin 3) ℚ (i.val + 1) = 0 :=
      esymm_fin3_eq_zero_of_gt (by omega)
    simp [hzero]



/-- Injectivity of the three-variable elementary basis map. -/
lemma aeval_esymm3_injective :
    Function.Injective (fun q : MvPolynomial (Fin 3) ℚ =>
      MvPolynomial.aeval (fun j : Fin 3 => MvPolynomial.esymm (Fin 3) ℚ (j.val + 1)) q) := by
  intro a b hab
  apply MvPolynomial.esymmAlgHom_injective (σ := Fin 3) (R := ℚ) (n := 3) (by decide)
  apply Subtype.ext
  rw [MvPolynomial.esymmAlgHom_apply, MvPolynomial.esymmAlgHom_apply]
  exact hab



/-- The full `e`-coordinates restrict to the three-variable `e`-coordinates. -/
lemma kill31_fullECoords : kill31 fullECoords = chromECoords := by
  apply aeval_esymm3_injective
  change MvPolynomial.aeval (fun j : Fin 3 => MvPolynomial.esymm (Fin 3) ℚ (j.val + 1))
      (kill31 fullECoords)
      = MvPolynomial.aeval (fun j : Fin 3 => MvPolynomial.esymm (Fin 3) ℚ (j.val + 1))
          chromECoords
  have hL : MvPolynomial.aeval (fun j : Fin 3 => MvPolynomial.esymm (Fin 3) ℚ (j.val + 1))
      (kill31 fullECoords)
      = MvPolynomial.aeval (fun i : Fin 31 => MvPolynomial.esymm (Fin 3) ℚ (i.val + 1))
          fullECoords := by
    rw [show (MvPolynomial.aeval (fun j : Fin 3 => MvPolynomial.esymm (Fin 3) ℚ (j.val + 1)))
        (kill31 fullECoords)
        = ((MvPolynomial.aeval (fun j : Fin 3 => MvPolynomial.esymm (Fin 3) ℚ (j.val + 1))).comp
            kill31) fullECoords from rfl]
    rw [← aeval_esymm3_factors]
  rw [hL]
  have hM : MvPolynomial.aeval (fun i : Fin 31 => MvPolynomial.esymm (Fin 3) ℚ (i.val + 1))
      fullECoords = chromPoly T := by
    have h1 : (fun i : Fin 31 => MvPolynomial.esymm (Fin 3) ℚ (i.val + 1))
        = (fun i : Fin 31 =>
            MvPolynomial.aeval restrict3 (MvPolynomial.esymm (Fin 31) ℚ (i.val + 1))) := by
      funext i
      exact (aeval_restrict3_esymm (i.val + 1)).symm
    rw [h1]
    rw [show (MvPolynomial.aeval (fun i : Fin 31 =>
          MvPolynomial.aeval restrict3 (MvPolynomial.esymm (Fin 31) ℚ (i.val + 1))))
        fullECoords
        = MvPolynomial.aeval restrict3
            (MvPolynomial.aeval (fun i : Fin 31 => MvPolynomial.esymm (Fin 31) ℚ (i.val + 1))
              fullECoords) from by
      rw [← MvPolynomial.comp_aeval]
      rfl]
    rw [aeval_esymm31_fullECoords, aeval_restrict3_fullChromPoly_T]
  rw [hM, aeval_esymm3_chromECoords]



/-- The index `e₃ e₂¹⁴` in `31` variables is the image of the index in `3`
variables. -/
lemma embDomain_iota_lambda :
    Finsupp.embDomain iota
        (Finsupp.single (1 : Fin 3) 14 + Finsupp.single (2 : Fin 3) 1)
      = (Finsupp.single (1 : Fin 31) 14 + Finsupp.single (2 : Fin 31) 1) := by
  rw [Finsupp.embDomain_add, Finsupp.embDomain_single, Finsupp.embDomain_single]
  have h1 : iota (1 : Fin 3) = (1 : Fin 31) := by ext; rfl
  have h2 : iota (2 : Fin 3) = (2 : Fin 31) := by ext; rfl
  rw [h1, h2]



/-- **Restriction/faithfulness of the `e₃ e₂¹⁴` coefficient.**  The coefficient of
`e₃ e₂¹⁴` in the full chromatic symmetric function of `T` (with `31` variables)
equals the corresponding coefficient in the three-variable chromatic symmetric
polynomial.  This is the precise statement that no `e_j` with `j > 3` contributes
to this coefficient. -/
theorem full_coeff_eq_three_variable_coeff :
    fullECoords.coeff (Finsupp.single (1 : Fin 31) 14 + Finsupp.single (2 : Fin 31) 1)
      = chromECoords.coeff (Finsupp.single (1 : Fin 3) 14 + Finsupp.single (2 : Fin 3) 1) := by
  rw [← embDomain_iota_lambda]
  rw [← kill31_coeff fullECoords (Finsupp.single (1 : Fin 3) 14 + Finsupp.single (2 : Fin 3) 1)]
  rw [kill31_fullECoords]


end Bridge

end LiFull

namespace Li


/-- **The full coefficient theorem.**  The coefficient of `e₃ e₂¹⁴` in the
chromatic symmetric function of the explicit 31-vertex tree, evaluated with 31
variables, is `+29`. -/
theorem full_li_coefficient :
    ((MvPolynomial.esymmAlgEquiv (Fin 31) ℚ (n := 31) (by decide)).symm
      ⟨LiFull.fullChromPoly T, LiFull.fullChromPoly_isSymmetric T⟩).coeff
      (Finsupp.single (1 : Fin 31) 14 + Finsupp.single (2 : Fin 31) 1) = 29 := by
  change LiFull.fullECoords.coeff
    (Finsupp.single (1 : Fin 31) 14 + Finsupp.single (2 : Fin 31) 1) = 29
  rw [LiFull.full_coeff_eq_three_variable_coeff]
  exact Li.li_coefficient


end Li
end

-- ===== from lean/Conjectures/LiFullCoeffTrunc.lean =====
section
/-!
# Independence of the colour set for the full chromatic symmetric function

`Li.full_li_coefficient` proves the coefficient of `e₃ e₂¹⁴` for the chromatic
symmetric function of `Li.T` evaluated with `31` variables (colourings into
`Fin 31`).  A graph on `31` vertices cannot use more than `31` colours in a
proper colouring, so any larger colour set must give the same coefficient; this
file proves that invariance in Lean.

The main results are

* `LiFull.fullChromPolyOn`: the full chromatic symmetric function over an
  arbitrary finite colour type;
* `LiFull.aeval_restrictFin_fullChromPoly_T`: restricting an `N`-colour
  chromatic symmetric function (`N ≥ 31`) to the first `31` colours gives the
  `31`-colour one;
* `LiFull.killMN_coeff`: coefficient extraction through the restriction of the
  `e`-basis variables;
* `Li.full_li_coefficient_fin`: for every `N ≥ 31`, the `e₃ e₂¹⁴` coefficient is
  `29`;
* `Li.full_li_coefficient_of_card`: the same for an arbitrary finite colour
  type of cardinality at least `31`.
-/

open MvPolynomial SimpleGraph
open scoped BigOperators
open Li

namespace LiFull

/-! ## The full chromatic symmetric function over an arbitrary colour type -/

section FullOn

variable {V σ : Type*} [Fintype V] [DecidableEq V] [Fintype σ] [DecidableEq σ]




















/-- The full chromatic symmetric function over any colour type is homogeneous
of degree the number of vertices. -/
theorem fullChromPolyOn_isHomogeneous (G : SimpleGraph V) [DecidableRel G.Adj] :
    (fullChromPolyOn (σ := σ) G).IsHomogeneous (Fintype.card V) := by
  rw [fullChromPolyOn]
  apply IsHomogeneous.sum
  intro κ _
  have := IsHomogeneous.prod (s := Finset.univ)
    (φ := fun v : V => (MvPolynomial.X (κ v) : MvPolynomial σ ℚ))
    (n := fun _ => 1) (by intro v _; exact isHomogeneous_X _ _)
  simpa using this


end FullOn







section RestrictFin

variable {N : ℕ}








lemma mem_range_iotaN_iff (hN : 31 ≤ N) (i : Fin N) :
    i ∈ Set.range (⇑(iotaN hN)) ↔ i.val < 31 := by
  constructor
  · rintro ⟨j, rfl⟩
    exact j.isLt
  · intro h
    exact ⟨⟨i.val, h⟩, by ext; rfl⟩



lemma restrictFin_iotaN (hN : 31 ≤ N) (j : Fin 31) :
    restrictFin hN (iotaN hN j) = MvPolynomial.X j := by
  simp [restrictFin, iotaN]



lemma restrictFin_of_not_mem (hN : 31 ≤ N) (i : Fin N)
    (h : i ∉ Set.range (⇑(iotaN hN))) : restrictFin hN i = 0 := by
  have : ¬ i.val < 31 := fun hv => h ((mem_range_iotaN_iff hN i).mpr hv)
  simp [restrictFin, this]



/-- **Restriction to `31` colours.**  Setting all colours `≥ 31` to zero in the
`N`-colour chromatic symmetric function gives the `31`-colour one. -/
theorem aeval_restrictFin_fullChromPoly_T (hN : 31 ≤ N) :
    MvPolynomial.aeval (restrictFin hN) (fullChromPolyOn (σ := Fin N) T)
      = fullChromPoly T := by
  classical
  have hproper : ∀ g : Fin 31 → Fin 31,
      fullProperOn T (fun x => iotaN hN (g x)) ↔ fullProperOn T g := by
    intro g
    constructor
    · intro h u v huv heq
      exact h u v huv (by show iotaN hN (g u) = iotaN hN (g v); rw [heq])
    · intro h u v huv heq
      exact h u v huv ((iotaN hN).injective heq)
  rw [fullChromPolyOn, map_sum]
  simp only [map_prod, MvPolynomial.aeval_X]
  rw [Finset.sum_filter]
  rw [sum_pi_of_vanishing (iotaN hN)
    (fun κ : Fin 31 → Fin N => if fullProperOn T κ then ∏ v, restrictFin hN (κ v) else 0)]
  · rw [← fullChromPolyOn_fin31, fullChromPolyOn, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro g _
    by_cases hp : fullProperOn T g
    · rw [if_pos hp, if_pos ((hproper g).mpr hp)]
      apply Finset.prod_congr rfl
      intro v _
      exact restrictFin_iotaN hN (g v)
    · rw [if_neg hp, if_neg (fun h => hp ((hproper g).mp h))]
  · intro κ x hx
    have h0 : restrictFin hN (κ x) = 0 := restrictFin_of_not_mem hN (κ x) hx
    by_cases hproper : fullProperOn T κ
    · rw [if_pos hproper, Finset.prod_eq_zero (Finset.mem_univ x) h0]
    · rw [if_neg hproper]


end RestrictFin

/-! ## Coefficient preservation for a general restriction `Fin m ↪ Fin n` -/

section KillMN

variable {m n : ℕ} (hmn : m ≤ n)











lemma mem_range_iotaMN_iff (i : Fin n) :
    i ∈ Set.range (⇑(iotaMN hmn)) ↔ i.val < m := by
  constructor
  · rintro ⟨j, rfl⟩
    exact j.isLt
  · intro h
    exact ⟨⟨i.val, h⟩, by ext; rfl⟩



lemma restrictMN_iotaMN (j : Fin m) :
    restrictMN (n := n) m (iotaMN hmn j) = MvPolynomial.X j := by
  simp [restrictMN, iotaMN]



lemma restrictMN_of_not_mem (i : Fin n) (h : i ∉ Set.range (⇑(iotaMN hmn))) :
    restrictMN (n := n) m i = 0 := by
  have : ¬ i.val < m := fun hv => h ((mem_range_iotaMN_iff hmn i).mpr hv)
  simp [restrictMN, this]



lemma killMN_X (i : Fin n) :
    killMN (n := n) m (MvPolynomial.X i) = restrictMN (n := n) m i := by
  simp [killMN]



lemma killMN_X_iotaMN (j : Fin m) :
    killMN (n := n) m (MvPolynomial.X (iotaMN hmn j)) = MvPolynomial.X j := by
  rw [killMN_X, restrictMN_iotaMN]



lemma killMN_X_of_not_mem (i : Fin n) (h : i ∉ Set.range (⇑(iotaMN hmn))) :
    killMN (n := n) m (MvPolynomial.X i) = 0 := by
  rw [killMN_X, restrictMN_of_not_mem hmn i h]



lemma killMN_C (c : ℚ) :
    killMN (n := n) m (MvPolynomial.C c) = MvPolynomial.C c := by
  simp [killMN]



lemma killMN_rename_iotaMN (q : MvPolynomial (Fin m) ℚ) :
    killMN (n := n) m (MvPolynomial.rename (⇑(iotaMN hmn)) q) = q := by
  rw [MvPolynomial.rename_eq_aeval]
  change ((killMN (n := n) m).comp
    (MvPolynomial.aeval (MvPolynomial.X ∘ ⇑(iotaMN hmn)))) q = q
  rw [MvPolynomial.comp_aeval]
  simp only [Function.comp_apply, killMN_X_iotaMN]
  simp



lemma killMN_monomial_of_support (d : Fin n →₀ ℕ) (c : ℚ)
    (hd : ↑d.support ⊆ Set.range (⇑(iotaMN hmn))) :
    killMN (n := n) m (MvPolynomial.monomial d c)
      = MvPolynomial.monomial
          (Finsupp.comapDomain (⇑(iotaMN hmn)) d (iotaMN hmn).injective.injOn) c := by
  have hd_eq : Finsupp.embDomain (iotaMN hmn)
      (Finsupp.comapDomain (⇑(iotaMN hmn)) d (iotaMN hmn).injective.injOn) = d :=
    Finsupp.embDomain_comapDomain hd
  conv_lhs => rw [← hd_eq]
  rw [Finsupp.embDomain_eq_mapDomain, ← MvPolynomial.rename_monomial]
  rw [killMN_rename_iotaMN]



lemma killMN_monomial_of_not_support (d : Fin n →₀ ℕ) (c : ℚ)
    (hd : ¬ ↑d.support ⊆ Set.range (⇑(iotaMN hmn))) :
    killMN (n := n) m (MvPolynomial.monomial d c) = 0 := by
  obtain ⟨i, hi, hir⟩ := Set.not_subset.mp hd
  rw [MvPolynomial.monomial_eq]
  rw [map_mul, killMN_C]
  rw [Finsupp.prod, map_prod]
  rw [Finset.prod_eq_zero (i := i) hi]
  · simp
  · rw [map_pow, killMN_X_of_not_mem hmn i hir]
    have hdi : d i ≠ 0 := Finsupp.mem_support_iff.mp hi
    exact zero_pow hdi



lemma comapDomain_eq_iff_MN {d : Fin n →₀ ℕ} {e : Fin m →₀ ℕ}
    (hd : ↑d.support ⊆ Set.range (⇑(iotaMN hmn))) :
    Finsupp.comapDomain (⇑(iotaMN hmn)) d (iotaMN hmn).injective.injOn = e
      ↔ d = Finsupp.embDomain (iotaMN hmn) e := by
  constructor
  · intro h
    rw [← Finsupp.embDomain_comapDomain (f := iotaMN hmn) (g := d) hd, h]
  · intro h
    rw [h]
    exact Finsupp.comapDomain_embDomain (iotaMN hmn) e



lemma killMN_monomial_coeff (d : Fin n →₀ ℕ) (c : ℚ) (e : Fin m →₀ ℕ) :
    (killMN (n := n) m (MvPolynomial.monomial d c)).coeff e
      = if d = Finsupp.embDomain (iotaMN hmn) e then c else 0 := by
  by_cases hd : ↑d.support ⊆ Set.range (⇑(iotaMN hmn))
  · rw [killMN_monomial_of_support hmn d c hd, MvPolynomial.coeff_monomial]
    by_cases h : Finsupp.comapDomain (⇑(iotaMN hmn)) d (iotaMN hmn).injective.injOn = e
    · rw [if_pos h, if_pos ((comapDomain_eq_iff_MN hmn hd).mp h)]
    · have hne : ¬ (d = Finsupp.embDomain (iotaMN hmn) e) :=
        fun h' => h ((comapDomain_eq_iff_MN hmn hd).mpr h')
      rw [if_neg h, if_neg hne]
  · have hne : d ≠ Finsupp.embDomain (iotaMN hmn) e := by
      intro hde
      exact hd ((Finsupp.mem_range_embDomain_iff (iotaMN hmn) d).mp ⟨e, hde.symm⟩)
    rw [killMN_monomial_of_not_support hmn d c hd]
    simp [hne]



/-- Coefficient extraction through the restriction: for any polynomial in `n`
variables, the coefficient at `e` and at the embedded exponent agree. -/
lemma killMN_coeff (q : MvPolynomial (Fin n) ℚ) (e : Fin m →₀ ℕ) :
    (killMN (n := n) m q).coeff e = q.coeff (Finsupp.embDomain (iotaMN hmn) e) := by
  conv_lhs => rw [MvPolynomial.as_sum q]
  conv_rhs => rw [MvPolynomial.as_sum q]
  rw [map_sum, MvPolynomial.coeff_sum, MvPolynomial.coeff_sum]
  apply Finset.sum_congr rfl
  intro d _
  rw [killMN_monomial_coeff hmn, MvPolynomial.coeff_monomial]


end KillMN

/-! ## The coefficient is independent of `N ≥ 31` -/

section BridgeFin

variable {N : ℕ}





/-- The `k`-th elementary symmetric function in `m` variables vanishes for
`k > m`. -/
lemma esymm_fin_eq_zero_of_gt {m k : ℕ} (hk : m < k) :
    MvPolynomial.esymm (Fin m) ℚ k = 0 := by
  rw [MvPolynomial.esymm]
  have h : (Finset.univ : Finset (Fin m)).card < k := by simpa using hk
  rw [Finset.powersetCard_eq_empty.mpr h]
  simp



/-- The elementary symmetric functions of the restricted vector agree with those
of the `31` variables. -/
lemma aeval_restrictMN_esymm (hN : 31 ≤ N) (k : ℕ) :
    MvPolynomial.aeval (restrictMN (n := N) 31) (MvPolynomial.esymm (Fin N) ℚ k)
      = MvPolynomial.esymm (Fin 31) ℚ k := by
  have h := aeval_esymm_eq_of_zero_extend (R := ℚ) (S := MvPolynomial (Fin 31) ℚ)
    (n := N) (m := 31) hN (restrictMN (n := N) 31)
    (fun j : Fin 31 => MvPolynomial.X j) (by intro i; rfl) k
  simpa using h



lemma aeval_esymmN_fullECoordsFin (hN : 31 ≤ N) :
    MvPolynomial.aeval (fun i : Fin N => MvPolynomial.esymm (Fin N) ℚ (i.val + 1))
      (fullECoordsFin hN) = fullChromPolyOn (σ := Fin N) T := by
  have h2 := (MvPolynomial.esymmAlgEquiv (Fin N) ℚ (n := N) (Fintype.card_fin N)).apply_symm_apply
    ⟨fullChromPolyOn (σ := Fin N) T, fullChromPolyOn_isSymmetric T⟩
  have h3 := congrArg Subtype.val h2
  rw [MvPolynomial.esymmAlgEquiv_apply] at h3
  rw [MvPolynomial.esymmAlgHom_apply] at h3
  simpa [fullECoordsFin] using h3



/-- The map along the `31`-variable elementary generators factors through the
restriction from `N` to `31` colours. -/
lemma aeval_esymm31_factors_fin (_hN : 31 ≤ N) :
    (MvPolynomial.aeval (fun i : Fin N => MvPolynomial.esymm (Fin 31) ℚ (i.val + 1)))
      = (MvPolynomial.aeval (fun j : Fin 31 => MvPolynomial.esymm (Fin 31) ℚ (j.val + 1))).comp
          (killMN (n := N) 31) := by
  apply MvPolynomial.algHom_ext
  intro i
  rw [AlgHom.comp_apply, killMN_X]
  simp only [restrictMN]
  by_cases h : i.val < 31
  · rw [dif_pos h]
    simp
  · rw [dif_neg h]
    rw [MvPolynomial.aeval_X]
    have hzero : MvPolynomial.esymm (Fin 31) ℚ (i.val + 1) = 0 :=
      esymm_fin_eq_zero_of_gt (by omega)
    simp [hzero]



/-- Injectivity of the elementary basis map in `m` variables. -/
lemma aeval_esymm_fin_injective (m : ℕ) :
    Function.Injective (fun q : MvPolynomial (Fin m) ℚ =>
      MvPolynomial.aeval (fun j : Fin m => MvPolynomial.esymm (Fin m) ℚ (j.val + 1)) q) := by
  intro a b hab
  apply MvPolynomial.esymmAlgHom_injective (σ := Fin m) (R := ℚ) (n := m)
    (by rw [Fintype.card_fin])
  apply Subtype.ext
  rw [MvPolynomial.esymmAlgHom_apply, MvPolynomial.esymmAlgHom_apply]
  exact hab



/-- The full `e`-coordinates for `N` colours restrict to the `31`-colour
`e`-coordinates. -/
lemma killMN_fullECoords (hN : 31 ≤ N) :
    killMN (n := N) 31 (fullECoordsFin hN) = fullECoords := by
  apply aeval_esymm_fin_injective 31
  change MvPolynomial.aeval (fun j : Fin 31 => MvPolynomial.esymm (Fin 31) ℚ (j.val + 1))
      (killMN (n := N) 31 (fullECoordsFin hN))
      = MvPolynomial.aeval (fun j : Fin 31 => MvPolynomial.esymm (Fin 31) ℚ (j.val + 1))
          fullECoords
  have hL : MvPolynomial.aeval (fun j : Fin 31 => MvPolynomial.esymm (Fin 31) ℚ (j.val + 1))
      (killMN (n := N) 31 (fullECoordsFin hN))
      = MvPolynomial.aeval (fun i : Fin N => MvPolynomial.esymm (Fin 31) ℚ (i.val + 1))
          (fullECoordsFin hN) := by
    rw [show (MvPolynomial.aeval (fun j : Fin 31 => MvPolynomial.esymm (Fin 31) ℚ (j.val + 1)))
        (killMN (n := N) 31 (fullECoordsFin hN))
        = ((MvPolynomial.aeval (fun j : Fin 31 => MvPolynomial.esymm (Fin 31) ℚ (j.val + 1))).comp
            (killMN (n := N) 31)) (fullECoordsFin hN) from rfl]
    rw [← aeval_esymm31_factors_fin hN]
  rw [hL]
  have hM : MvPolynomial.aeval (fun i : Fin N => MvPolynomial.esymm (Fin 31) ℚ (i.val + 1))
      (fullECoordsFin hN) = fullChromPoly T := by
    have h1 : (fun i : Fin N => MvPolynomial.esymm (Fin 31) ℚ (i.val + 1))
        = (fun i : Fin N =>
            MvPolynomial.aeval (restrictMN (n := N) 31)
              (MvPolynomial.esymm (Fin N) ℚ (i.val + 1))) := by
      funext i
      exact (aeval_restrictMN_esymm hN (i.val + 1)).symm
    rw [h1]
    rw [show (MvPolynomial.aeval (fun i : Fin N =>
          MvPolynomial.aeval (restrictMN (n := N) 31)
            (MvPolynomial.esymm (Fin N) ℚ (i.val + 1)))) (fullECoordsFin hN)
        = MvPolynomial.aeval (restrictMN (n := N) 31)
            (MvPolynomial.aeval (fun i : Fin N =>
              MvPolynomial.esymm (Fin N) ℚ (i.val + 1)) (fullECoordsFin hN)) from by
      rw [← MvPolynomial.comp_aeval]
      rfl]
    rw [aeval_esymmN_fullECoordsFin hN]
    rw [show MvPolynomial.aeval (restrictMN (n := N) 31) =
        MvPolynomial.aeval (restrictFin hN) from rfl]
    rw [aeval_restrictFin_fullChromPoly_T hN]
  rw [hM, aeval_esymm31_fullECoords]






/-- The base `31`-variable coefficient, restated for `fullECoords`. -/
lemma fullECoords_coeff_29 :
    fullECoords.coeff (Finsupp.single (1 : Fin 31) 14 + Finsupp.single (2 : Fin 31) 1) = 29 := by
  simpa [fullECoords] using Li.full_li_coefficient


end BridgeFin

/-! ## Transport along an equivalence of colour types -/

section RenameOn

variable {V σ τ : Type*} [Fintype V] [DecidableEq V] [Fintype σ] [DecidableEq σ]
  [Fintype τ] [DecidableEq τ]




end RenameOn

section CardBridge

variable {σ : Type*} [Fintype σ] [DecidableEq σ]




end CardBridge

end LiFull

namespace Li







end Li
end

-- ===== from lean/Conjectures/LiPartitionsFinalCore.lean =====
section
/-!
# Kernel-reducible component-size checker for edge cuts of `Li.T`

Everything here is plain structural recursion on `Nat` and `List` (no `Array`,
no `BEq`, no `Finset`), so `decide` reduces it in the kernel.

`rootedEdges` lists the 30 edges of `Li.T` in child order, `(u, v) =
(parOf v, v)` for `v = 1, …, 30`; edge index `idx` has child `idx + 1`.
Bit `idx` of a cut mask is set exactly when edge `idx` is removed.

`sizes mask` computes the multiset of connected-component sizes of the
spanning subgraph of `Li.T` that keeps the edges whose bit is clear, as a
decreasing `List Nat`.  The implementation is a union-find over vertex-set
bitmasks: a component is a pair `(vertex set, size)`, and a kept edge unions
the two components containing its endpoints.  This is deliberately written in
the smallest possible fragment of Lean so that the 6,842 witness rows of the
edge-cut certificate can be checked by ordinary kernel `decide`.

The packed frontier DP that was the initial draft of this file did not pass its
own sanity checks (`sizes 0 = [31]`); it has been replaced by this checker.
-/

open SimpleGraph
open Li

set_option maxRecDepth 100000

namespace LiFinal

/-! ## Edge table in child order -/

















/-- Every rooted edge is an edge of `Li.T`. -/
theorem rooted_adj (e : Fin 31 × Fin 31) (he : e ∈ rootedEdges) : Li.T.Adj e.1 e.2 := by
  revert e
  decide





/-! ## Components as vertex bitmasks -/































/-! ## Certificate rows -/




























end LiFinal
end

-- ===== from lean/Conjectures/LiPartitionsFinalEnum.lean =====
section
/-!
# A computable enumeration of the integer partitions of `31`

`partsAux n k` lists the partitions of `n` whose parts are at most `k`, in
decreasing order.  The recursion decides whether the part `k` is used:

* either all parts are at most `k - 1`, giving `partsAux n (k - 1)`;
* or the part `k` is used, and the rest is a partition of `n - k` with parts
  at most `k`, giving `(k :: ·)` applied to `partsAux (n - k) k`.

The definition is written with an explicit fuel argument, so it is structurally
recursive on the fuel and the kernel can reduce it.  (A direct well-founded
recursion is rejected by `decide`, which cannot reduce the well-founded
fixpoint.)  The wrapper `partsAux n k` uses fuel `n + k`.

`mem_partsAuxF` proves that every decreasing list of positive integers summing
to `n`, with every part at most `k`, occurs in `partsAuxF fuel n k` whenever
`n + k ≤ fuel`.  Specializing to `n = k = 31` gives the completeness of the
enumeration used by the edge-cut certificate.
-/

namespace LiFinal



















end LiFinal
end

-- ===== from lean/Conjectures/LiPartitionsGraph.lean =====
section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open SimpleGraph

namespace LiFinal


























theorem cutGraph_adj_iff (mask : Nat) (u v : Fin 31) :
    (cutGraph mask).Adj u v ↔
      ∃ i : Fin 30,
        ¬ mask.testBit i.val ∧
          (((edgeAt i).1 = u ∧ (edgeAt i).2 = v) ∨
           ((edgeAt i).1 = v ∧ (edgeAt i).2 = u)) := by
  unfold cutGraph prefixGraph
  rfl



theorem edgeAt_rooted (i : Fin 30) : edgeAt i ∈ rootedEdges := by
  unfold edgeAt
  exact List.getElem_mem (by rw [rootedEdges_length]; exact i.isLt)



theorem cutGraph_adj_T (mask : Nat) (u v : Fin 31) (h : (cutGraph mask).Adj u v) :
    Li.T.Adj u v := by
  rw [cutGraph_adj_iff] at h
  rcases h with ⟨i, hi, h | h⟩
  · rw [← h.1, ← h.2]
    exact rooted_adj (edgeAt i) (edgeAt_rooted i)
  · rw [← h.1, ← h.2]
    exact (rooted_adj (edgeAt i) (edgeAt_rooted i)).symm






























/-! ## The union-find representation invariant -/

























































































































































































theorem insertDesc_perm (x : Nat) (l : List Nat) : (insertDesc x l).Perm (x :: l) := by
  induction l with
  | nil => simp [insertDesc]
  | cons y ys ih =>
    simp only [insertDesc]
    split
    · simp
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)



theorem sortDesc_perm (l : List Nat) : (sortDesc l).Perm l := by
  induction l with
  | nil => simp [sortDesc]
  | cons x xs ih =>
    exact (insertDesc_perm x (sortDesc xs)).trans (List.Perm.cons x ih)















theorem suppFinset_mem {H : SimpleGraph (Fin 31)} (C : H.ConnectedComponent) (v : Fin 31) :
    v ∈ suppFinset H C ↔ v ∈ C.supp := by
  classical
  simp [suppFinset]
































end LiFinal
end

-- ===== from lean/Conjectures/LiPartitionsFinalData00.lean =====
section
/-!
# Edge-cut certificate rows 0..499

Generated by `scripts/li_partitions_final_enum.py` from the verified
witness rows of `scripts/li_partitions_final.py` (canonical SHA-256
`30f51845828f4ec7b33a3762698b5a02148368d63a3503da3f496336f5f0fffd`).
The partition column follows the enumeration order of
`LiPartitionsFinalEnum.partsAux 31 31`.
-/

namespace LiFinal

set_option maxHeartbeats 0
set_option maxRecDepth 100000







end LiFinal
end

-- ===== from lean/Conjectures/LiPartitionsFinalData01.lean =====
section
/-!
# Edge-cut certificate rows 500..999

Generated by `scripts/li_partitions_final_enum.py` from the verified
witness rows of `scripts/li_partitions_final.py` (canonical SHA-256
`30f51845828f4ec7b33a3762698b5a02148368d63a3503da3f496336f5f0fffd`).
The partition column follows the enumeration order of
`LiPartitionsFinalEnum.partsAux 31 31`.
-/

namespace LiFinal

set_option maxHeartbeats 0
set_option maxRecDepth 100000







end LiFinal
end

-- ===== from lean/Conjectures/LiPartitionsFinalData02.lean =====
section
/-!
# Edge-cut certificate rows 1000..1499

Generated by `scripts/li_partitions_final_enum.py` from the verified
witness rows of `scripts/li_partitions_final.py` (canonical SHA-256
`30f51845828f4ec7b33a3762698b5a02148368d63a3503da3f496336f5f0fffd`).
The partition column follows the enumeration order of
`LiPartitionsFinalEnum.partsAux 31 31`.
-/

namespace LiFinal

set_option maxHeartbeats 0
set_option maxRecDepth 100000







end LiFinal
end

-- ===== from lean/Conjectures/LiPartitionsFinalData03.lean =====
section
/-!
# Edge-cut certificate rows 1500..1999

Generated by `scripts/li_partitions_final_enum.py` from the verified
witness rows of `scripts/li_partitions_final.py` (canonical SHA-256
`30f51845828f4ec7b33a3762698b5a02148368d63a3503da3f496336f5f0fffd`).
The partition column follows the enumeration order of
`LiPartitionsFinalEnum.partsAux 31 31`.
-/

namespace LiFinal

set_option maxHeartbeats 0
set_option maxRecDepth 100000







end LiFinal
end

-- ===== from lean/Conjectures/LiPartitionsFinalData04.lean =====
section
/-!
# Edge-cut certificate rows 2000..2499

Generated by `scripts/li_partitions_final_enum.py` from the verified
witness rows of `scripts/li_partitions_final.py` (canonical SHA-256
`30f51845828f4ec7b33a3762698b5a02148368d63a3503da3f496336f5f0fffd`).
The partition column follows the enumeration order of
`LiPartitionsFinalEnum.partsAux 31 31`.
-/

namespace LiFinal

set_option maxHeartbeats 0
set_option maxRecDepth 100000







end LiFinal
end

-- ===== from lean/Conjectures/LiPartitionsFinalData05.lean =====
section
/-!
# Edge-cut certificate rows 2500..2999

Generated by `scripts/li_partitions_final_enum.py` from the verified
witness rows of `scripts/li_partitions_final.py` (canonical SHA-256
`30f51845828f4ec7b33a3762698b5a02148368d63a3503da3f496336f5f0fffd`).
The partition column follows the enumeration order of
`LiPartitionsFinalEnum.partsAux 31 31`.
-/

namespace LiFinal

set_option maxHeartbeats 0
set_option maxRecDepth 100000







end LiFinal
end

-- ===== from lean/Conjectures/LiPartitionsFinalData06.lean =====
section
/-!
# Edge-cut certificate rows 3000..3499

Generated by `scripts/li_partitions_final_enum.py` from the verified
witness rows of `scripts/li_partitions_final.py` (canonical SHA-256
`30f51845828f4ec7b33a3762698b5a02148368d63a3503da3f496336f5f0fffd`).
The partition column follows the enumeration order of
`LiPartitionsFinalEnum.partsAux 31 31`.
-/

namespace LiFinal

set_option maxHeartbeats 0
set_option maxRecDepth 100000







end LiFinal
end

-- ===== from lean/Conjectures/LiPartitionsFinalData07.lean =====
section
/-!
# Edge-cut certificate rows 3500..3999

Generated by `scripts/li_partitions_final_enum.py` from the verified
witness rows of `scripts/li_partitions_final.py` (canonical SHA-256
`30f51845828f4ec7b33a3762698b5a02148368d63a3503da3f496336f5f0fffd`).
The partition column follows the enumeration order of
`LiPartitionsFinalEnum.partsAux 31 31`.
-/

namespace LiFinal

set_option maxHeartbeats 0
set_option maxRecDepth 100000







end LiFinal
end

-- ===== from lean/Conjectures/LiPartitionsFinalData08.lean =====
section
/-!
# Edge-cut certificate rows 4000..4499

Generated by `scripts/li_partitions_final_enum.py` from the verified
witness rows of `scripts/li_partitions_final.py` (canonical SHA-256
`30f51845828f4ec7b33a3762698b5a02148368d63a3503da3f496336f5f0fffd`).
The partition column follows the enumeration order of
`LiPartitionsFinalEnum.partsAux 31 31`.
-/

namespace LiFinal

set_option maxHeartbeats 0
set_option maxRecDepth 100000







end LiFinal
end

-- ===== from lean/Conjectures/LiPartitionsFinalData09.lean =====
section
/-!
# Edge-cut certificate rows 4500..4999

Generated by `scripts/li_partitions_final_enum.py` from the verified
witness rows of `scripts/li_partitions_final.py` (canonical SHA-256
`30f51845828f4ec7b33a3762698b5a02148368d63a3503da3f496336f5f0fffd`).
The partition column follows the enumeration order of
`LiPartitionsFinalEnum.partsAux 31 31`.
-/

namespace LiFinal

set_option maxHeartbeats 0
set_option maxRecDepth 100000







end LiFinal
end

-- ===== from lean/Conjectures/LiPartitionsFinalData10.lean =====
section
/-!
# Edge-cut certificate rows 5000..5499

Generated by `scripts/li_partitions_final_enum.py` from the verified
witness rows of `scripts/li_partitions_final.py` (canonical SHA-256
`30f51845828f4ec7b33a3762698b5a02148368d63a3503da3f496336f5f0fffd`).
The partition column follows the enumeration order of
`LiPartitionsFinalEnum.partsAux 31 31`.
-/

namespace LiFinal

set_option maxHeartbeats 0
set_option maxRecDepth 100000







end LiFinal
end

-- ===== from lean/Conjectures/LiPartitionsFinalData11.lean =====
section
/-!
# Edge-cut certificate rows 5500..5999

Generated by `scripts/li_partitions_final_enum.py` from the verified
witness rows of `scripts/li_partitions_final.py` (canonical SHA-256
`30f51845828f4ec7b33a3762698b5a02148368d63a3503da3f496336f5f0fffd`).
The partition column follows the enumeration order of
`LiPartitionsFinalEnum.partsAux 31 31`.
-/

namespace LiFinal

set_option maxHeartbeats 0
set_option maxRecDepth 100000







end LiFinal
end

-- ===== from lean/Conjectures/LiPartitionsFinalData12.lean =====
section
/-!
# Edge-cut certificate rows 6000..6499

Generated by `scripts/li_partitions_final_enum.py` from the verified
witness rows of `scripts/li_partitions_final.py` (canonical SHA-256
`30f51845828f4ec7b33a3762698b5a02148368d63a3503da3f496336f5f0fffd`).
The partition column follows the enumeration order of
`LiPartitionsFinalEnum.partsAux 31 31`.
-/

namespace LiFinal

set_option maxHeartbeats 0
set_option maxRecDepth 100000







end LiFinal
end

-- ===== from lean/Conjectures/LiPartitionsFinalData13.lean =====
section
/-!
# Edge-cut certificate rows 6500..6841

Generated by `scripts/li_partitions_final_enum.py` from the verified
witness rows of `scripts/li_partitions_final.py` (canonical SHA-256
`30f51845828f4ec7b33a3762698b5a02148368d63a3503da3f496336f5f0fffd`).
The partition column follows the enumeration order of
`LiPartitionsFinalEnum.partsAux 31 31`.
-/

namespace LiFinal

set_option maxHeartbeats 0
set_option maxRecDepth 100000







end LiFinal
end

-- ===== from lean/Conjectures/LiPartitionsFinal.lean =====
section
/-!
# Every integer partition of `31` is a connected partition type of `Li.T`

`Li.T` is the 31-vertex tree of `Conjectures/LiBasic.lean`.  Cutting a set of
its edges leaves a spanning forest; the sizes of its connected components form
an integer partition of `31`.  This file proves the converse: every one of the
`p(31) = 6842` integer partitions of `31` occurs as the component-size
multiset of some edge cut.

The witness data are the 6,842 rows generated by
`scripts/li_partitions_final_enum.py` from the verified edge-cut dynamic
program of `scripts/li_partitions_final.py` (canonical SHA-256
`30f51845828f4ec7b33a3762698b5a02148368d63a3503da3f496336f5f0fffd`); the rows
are in the order of the computable partition enumeration
`LiFinal.partsAux 31 31`.  Every row is checked in the kernel by `decide`
against the component-size checker `LiFinal.sizes` of
`Conjectures/LiPartitionsFinalCore.lean`.

The main results are:

* `certificate_ok`: all 6,842 rows pass the kernel checker;
* `certificate_parts`: the partition columns of the certificate are exactly
  `partsAux 31 31`;
* `all_partition_types`: every integer partition of `31` is realized by some
  cut mask;
* `T_hasAllPartitionTypes`: the tree `Li.T` has all connected partition types.
-/

namespace LiFinal

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-! ## The certificate -/






















/-! ## The coverage theorem -/



















end LiFinal
end

-- ===== from lean/Conjectures/LiPartitionsCount.lean =====
section
/-!
# Exact count and duplicate-freeness of the integer partitions of `31`

`Conjectures/LiPartitionsFinalEnum.lean` defines the computable enumeration
`LiFinal.partsAux 31 31` and proves that it is complete: every decreasing,
positive list summing to `31` occurs in it.  `Conjectures/LiPartitionsFinal.lean`
derives `(partsAux 31 31).length = 6842` from the edge-cut certificate.

This module closes the two statements that the certificate comparison alone
does not provide at the level of the enumeration:

* `partsAuxF_nodup`: a structural proof, for every `fuel`, `n` and `k`, that
  `partsAuxF fuel n k` contains no repeated list (no `decide`, no native code);
* `partsAux_31_nodup`, `partsAux_31_length_exact`: the enumeration of the
  partitions of `31` is duplicate-free and has exactly 6,842 rows;
* `mem_partsAux_31_iff`: the enumeration is also sound, so its rows are
  exactly the integer partitions of `31` (exhaustive and precise);
* `card_partitions_31`: the type of integer partitions of `31` has cardinality
  6,842, with the finset `(partsAux 31 31).toFinset` as its `Fintype` data.

The only concrete computation is the kernel-checked evaluation of the length
of the closed list `partsAux 31 31`; duplicate-freeness is proved structurally
for all parameters.
-/

namespace LiFinal

set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-! ## Invariants of the fueled enumeration -/
















/-! ## Duplicate-freeness -/




/-! ## The partition count for `31` -/

























end LiFinal
end

-- ===== from lean/Conjectures/LiTriples2.lean =====
section
/-!
# Connected partitions of type `(3, 2^14)` in `Li.T`

This file records the count of connected partitions of type `(3, 2^{14})` of the 31-vertex
tree `Li.T` of `Conjectures/LiBasic.lean`, which is `b_{(3,2^{14})}(Li.T) = 8` as asserted
in `results/li-coefficient-sign/PROOF.md`.

## Contents

* `edgeList`: the 30 edges of `Li.T`;
* `impossible_walk`, `eq_of_reachable_of_isolated`: triviality of any walk ending at a
  vertex that has no neighbours (the core step of leaf removal in a forest);
* `allTriples`: the 33 listed connected triples of `Li.T`;
* `goodTriples`: the 8 connected triples whose complement in `T` has a perfect matching;
* `good1`–`good8`: explicit perfect matchings on the complement of each of the 8 triples,
  checked by kernel computation;
* `goodTriples_card`: the list count `8`.  The actual connected-partition count
  `b_{(3,2^14)}(Li.T) = 8` is proved in `Conjectures/LiTriplesFinal.lean`.

## What is proved and what is not

Proved here: the vertex data of `Li.T`; the listed connected triples; for each of the eight
triples `{0,1,16}, {16,17,18}, …, {28,29,30}` an explicit perfect matching of its
complement in `T`; and the count `goodTriples.length = 8`.

The bridge from these data to the actual connected partitions of type `(3, 2^14)` is
completed in `Conjectures/LiTriplesFinal.lean` via uniqueness of perfect matchings in a
tree and the resulting bijection with `goodTriples`.
-/

open SimpleGraph

namespace Li
namespace LiTriples2

/-! ## The certified data of `Li.T` -/


instance instDecRel : DecidableRel Li.T.Adj := by
  unfold Li.T
  intro u v
  unfold Li.pathEdges
  exact inferInstanceAs (Decidable (u ≠ v ∧ ((u, v) ∈ Li.pathEdges ∨ (v, u) ∈ Li.pathEdges)))





/-! ## Counting helpers -/







variable {V : Type*}

/-! ## Triviality of walks into a sink -/







/-! ## Connected partitions and the 8 triples -/













/-! ## Explicit perfect matchings on the complements -/








































end LiTriples2
end Li
end

-- ===== from lean/Conjectures/LiTriplesBridge.lean =====
section
/-!
# Connected partitions of type `(3, 2^14)` in `Li.T`: the bridge

This file starts the bridge between genuine connected partitions of `Li.T` of type
`(3, 2^{14})` and the "good triples" of `Conjectures/LiTriples2.lean`.

## What is proved here

* `WalkIn`, `ConnIn`: `ConnIn S` says the vertex set `S` spans a connected subgraph of `Li.T`.
* `conn2_adj`: a two-element vertex set spanning a connected subgraph of `Li.T` is an edge
  (so a connected 2-block is a single edge of `T`).
* `no_triangle`: `Li.T` has no triangle (a tree fact, checked by kernel).
* `IsPerfectMatchingH` with explicit checks `pv1`, `pv2`, and `pv8` for representative
  good triples; the eight `good1`–`good8` kernel checks live in `LiTriples2`.
* `Partition325`: the type of connected partitions of type `(3, 2^{14})` of `Li.T`.

## Status

The final cardinality `Fintype.card Partition325 = 8` is proved in
`Conjectures/LiTriplesFinal.lean`, using uniqueness of perfect matchings in a tree and
the resulting bijection with the eight good triples.  This file supplies the bridge
predicates and the preliminary lemmas used there.
-/

open SimpleGraph

namespace Li
namespace LiBridge




/-! ## Vertex sets spanning connected subgraphs -/














/-- A connected set of at least two vertices contains an edge of `Li.T`. -/
theorem edge_of_conn {S : Finset (Fin 31)} (h2 : 2 ≤ S.card) (hC : ConnIn S) :
    ∃ u ∈ S, ∃ v ∈ S, Li.T.Adj u v := by
  obtain ⟨hne, hconn⟩ := hC
  obtain ⟨u, hu⟩ := hne
  have hrest : (S.erase u).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have : S.card = 1 := by rw [← Finset.card_erase_add_one hu, he, Finset.card_empty]
    omega
  obtain ⟨v, hv⟩ := hrest
  have hvS : v ∈ S := Finset.mem_of_mem_erase hv
  have hvu : v ≠ u := Finset.ne_of_mem_erase hv
  obtain ⟨p, hp⟩ := hconn u hu v hvS
  have hnil : ¬ p.Nil := by
    intro h0
    have hlen : p.length = 0 := by rw [SimpleGraph.Walk.length_eq_zero_iff]; exact h0
    have h1 : p.getVert 0 = p.getVert p.length := by rw [hlen]
    rw [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length] at h1
    exact hvu h1.symm
  obtain ⟨w, huw, q, hq⟩ := SimpleGraph.Walk.not_nil_iff.mp hnil
  have hwS : w ∈ S := by rw [hq] at hp; exact hp w (by simp)
  exact ⟨u, hu, w, hwS, huw⟩



/-- The first edge of a walk inside `S` starting at `z` lands in `S`. -/
theorem first_step_in {S : Finset (Fin 31)} {z u : Fin 31} (p : Li.T.Walk z u)
    (hp : WalkIn S p) (_hz : z ∈ S) (hzu : z ≠ u) : ∃ y ∈ S, Li.T.Adj z y := by
  have hnil : ¬ p.Nil := by
    intro h0
    have hlen : p.length = 0 := by rw [SimpleGraph.Walk.length_eq_zero_iff]; exact h0
    have h1 : p.getVert 0 = p.getVert p.length := by rw [hlen]
    rw [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length] at h1
    exact hzu h1
  obtain ⟨w, hzw, q, hpq⟩ := SimpleGraph.Walk.not_nil_iff.mp hnil
  have hwS : w ∈ S := by rw [hpq] at hp; exact hp w (by simp)
  exact ⟨w, hwS, hzw⟩



/-- A connected three-element vertex set is a path of length two. -/
theorem conn3_path {S : Finset (Fin 31)} (hS : S.card = 3) (hC : ConnIn S) :
    ∃ a b c, a ≠ b ∧ b ≠ c ∧ a ≠ c ∧ S = {a, b, c} ∧ Li.T.Adj a b ∧ Li.T.Adj b c := by
  obtain ⟨u, huS, v, hvS, huv⟩ := edge_of_conn (by omega) hC
  have huv_ne : u ≠ v := huv.1
  have hsub_uv : ({u, v} : Finset (Fin 31)) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact huS
    · exact hvS
  have hcard_uv : ({u, v} : Finset (Fin 31)).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp [huv_ne]), Finset.card_singleton]
  have hrest : (S \ {u, v}).Nonempty := by
    have key := Finset.card_sdiff_add_card_eq_card hsub_uv
    rw [hcard_uv, hS] at key
    have hcard_sd : (S \ {u, v}).card = 1 := by omega
    exact Finset.card_pos.mp (by omega)
  obtain ⟨z, hzSd⟩ := hrest
  have hzS : z ∈ S := (Finset.mem_sdiff.mp hzSd).1
  have hzuv : z ∉ ({u, v} : Finset (Fin 31)) := (Finset.mem_sdiff.mp hzSd).2
  have hzu : z ≠ u := fun h => hzuv (by simp [h])
  have hzv : z ≠ v := fun h => hzuv (by simp [h])
  have hSuvz : S = {u, v, z} := by
    have hsub : ({u, v, z} : Finset (Fin 31)) ⊆ S := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact huS
      · exact hvS
      · exact hzS
    have hcard3 : ({u, v, z} : Finset (Fin 31)).card = 3 := by
      have h1 : u ∉ ({v, z} : Finset (Fin 31)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
        exact ⟨huv_ne, fun h => hzu h.symm⟩
      have h2 : v ∉ ({z} : Finset (Fin 31)) := by
        simp only [Finset.mem_singleton]
        exact fun h => hzv h.symm
      rw [Finset.card_insert_of_notMem h1, Finset.card_insert_of_notMem h2, Finset.card_singleton]
    exact (Finset.eq_of_subset_of_card_le hsub (by omega)).symm
  obtain ⟨p, hp⟩ := hC.2 z hzS u huS
  obtain ⟨y, hyS, hzy⟩ := first_step_in p hp hzS hzu
  have hyuvz : y ∈ ({u, v, z} : Finset (Fin 31)) := by rw [← hSuvz]; exact hyS
  have hyz : y ≠ z := fun h => hzy.1 (h.symm ▸ rfl)
  simp only [Finset.mem_insert, Finset.mem_singleton] at hyuvz
  rcases hyuvz with hyu | hyv | hyz'
  · refine ⟨v, u, z, huv_ne.symm, hzu.symm, hzv.symm, ?_, huv.symm, ?_⟩
    · rw [hSuvz, Finset.insert_comm v u {z}]
    · have : Li.T.Adj u z := hyu ▸ hzy.symm
      exact this
  · refine ⟨u, v, z, huv_ne, hzv.symm, hzu.symm, ?_, huv, ?_⟩
    · rw [hSuvz]
    · have : Li.T.Adj v z := hyv ▸ hzy.symm
      exact this
  · exact absurd hyz' hyz


/-! ## Perfect matchings as edge lists -/






















/-! ## Connected partitions of type (3, 2^14) -/
















end LiBridge
end Li
end

-- ===== from lean/Conjectures/LiTriplesFinal.lean =====
section
/-!
# Connected partitions of type `(3, 2^14)` in `Li.T`: the final count

This file completes the bridge between genuine connected partitions of `Li.T`
of type `(3, 2^{14})` and the eight "good triples" of
`Conjectures/LiTriples2.lean`.

The mathematical content is:

* a perfect matching of a subset of a tree is unique (proved by removing the
  vertex of maximal distance from the root `0`, whose partner is forced);
* an exhaustive, kernel-reducible matching search, with soundness and
  completeness;
* the resulting bijection between connected partitions of type `(3, 2^{14})`
  and the eight good triples;
* the final count `Fintype.card {P // Partition325 P} = 8`.
-/

open SimpleGraph

namespace Li
namespace LiFinal325


instance instDecRel : DecidableRel Li.T.Adj := LiTriples2.instDecRel


/-! ## Matchings as sets of two-element blocks -/













/-! ## Uniqueness of perfect matchings in a tree -/







/-! ## An exhaustive, kernel-reducible matching search -/


/-- The neighbours of `v` inside `H`, as a list. -/
def nbrList (H : Finset (Fin 31)) (v : Fin 31) : List (Fin 31) :=
  (List.finRange 31).filter (fun w => decide (Li.T.Adj v w) && decide (w ∈ H))



theorem mem_nbrList {H : Finset (Fin 31)} {v w : Fin 31} :
    w ∈ nbrList H v ↔ Li.T.Adj v w ∧ w ∈ H := by
  simp [nbrList, Bool.and_eq_true]



/-- Exhaustive perfect-matching search, processing vertices in list order. -/
def matchSearch : List (Fin 31) → Finset (Fin 31) → Bool
  | [], H => decide (H = ∅)
  | v :: vs, H =>
      if v ∈ H then (nbrList H v).any (fun w => matchSearch vs (H.erase v |>.erase w))
      else matchSearch vs H



/-- `hasPM H` is `true` iff `H` has a perfect matching inside `Li.T`. -/
def hasPM (H : Finset (Fin 31)) : Bool := matchSearch (List.finRange 31) H



theorem union_sdiff_pair {H : Finset (Fin 31)} {u v : Fin 31} (hu : u ∈ H) (hv : v ∈ H) :
    ({u, v} : Finset (Fin 31)) ∪ (H \ {u, v}) = H := by
  ext x
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro (h | ⟨h, -⟩)
    · rcases h with rfl | rfl <;> assumption
    · exact h
  · intro hx
    by_cases h : x = u
    · exact Or.inl (Or.inl h)
    · by_cases h' : x = v
      · exact Or.inl (Or.inr h')
      · exact Or.inr ⟨hx, by simp [h, h']⟩



/-- Inserting a new two-element block into a matching of the complementary set
gives a matching of the whole set. -/
theorem IsMatchingOf.insert {H : Finset (Fin 31)} {M : Finset (Finset (Fin 31))}
    {u v : Fin 31} (hu : u ∈ H) (hv : v ∈ H) (huv : Li.T.Adj u v)
    (hM : IsMatchingOf M (H \ {u, v})) :
    IsMatchingOf (insert {u, v} M) H := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B hB
    rcases Finset.mem_insert.mp hB with hBuv | hBM
    · rw [hBuv]
      exact ⟨by simp [huv.1], u, v, rfl, huv⟩
    · exact hM.1 B hBM
  · intro B hB x hx
    rcases Finset.mem_insert.mp hB with hBuv | hBM
    · rw [hBuv] at hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hu
      · exact hv
    · exact Finset.mem_sdiff.mp (hM.2.1 B hBM hx) |>.1
  · intro B hB C hC hne
    rcases Finset.mem_insert.mp hB with hBuv | hBM
    · rcases Finset.mem_insert.mp hC with hCuv | hCM
      · exact absurd (hBuv.trans hCuv.symm) hne
      · rw [hBuv, Finset.disjoint_left]
        intro x hx hxC
        exact (Finset.mem_sdiff.mp (hM.2.1 C hCM hxC)).2 hx
    · rcases Finset.mem_insert.mp hC with hCuv | hCM
      · rw [hCuv, Finset.disjoint_left]
        intro x hxB hx
        exact (Finset.mem_sdiff.mp (hM.2.1 B hBM hxB)).2 hx
      · exact hM.2.2.1 B hBM C hCM hne
  · rw [Finset.biUnion_insert]
    simp only [id]
    rw [hM.2.2.2, union_sdiff_pair hu hv]



theorem matchSearch_sound : ∀ (vs : List (Fin 31)) (H : Finset (Fin 31)),
    matchSearch vs H = true → ∃ M, IsMatchingOf M H := by
  intro vs
  induction vs with
  | nil =>
    intro H h
    have hH : H = ∅ := of_decide_eq_true h
    subst hH
    exact ⟨∅, by refine ⟨?_, ?_, ?_, ?_⟩ <;> simp⟩
  | cons v vs ih =>
    intro H h
    by_cases hv : v ∈ H
    · rw [matchSearch, if_pos hv] at h
      obtain ⟨w, hw, hwsearch⟩ := List.any_eq_true.mp h
      obtain ⟨M, hM⟩ := ih (H.erase v |>.erase w) hwsearch
      have hadj : Li.T.Adj v w := (mem_nbrList.mp hw).1
      have hwH : w ∈ H := (mem_nbrList.mp hw).2
      have hEq : (H.erase v).erase w = H \ {v, w} := by
        ext x
        simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        tauto
      rw [hEq] at hM
      exact ⟨insert {v, w} M, hM.insert hv hwH hadj⟩
    · rw [matchSearch, if_neg hv] at h
      exact ih H h



theorem matchSearch_complete : ∀ (vs : List (Fin 31)) (H : Finset (Fin 31)),
    (∀ x ∈ H, x ∈ vs) → (∃ M, IsMatchingOf M H) → matchSearch vs H = true := by
  intro vs
  induction vs with
  | nil =>
    intro H hcover h
    obtain ⟨M, hM⟩ := h
    have hH : H = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro x hx
      exact List.not_mem_nil (hcover x hx)
    subst hH
    simp [matchSearch]
  | cons v vs ih =>
    intro H hcover h
    obtain ⟨M, hM⟩ := h
    by_cases hv : v ∈ H
    · rw [matchSearch, if_pos hv]
      have hvM : v ∈ M.biUnion id := by rw [hM.2.2.2]; exact hv
      obtain ⟨B, hBM, hvB⟩ := Finset.mem_biUnion.mp hvM
      obtain ⟨w, hBw, hvw⟩ := (hM.1 B hBM).exists_partner hvB
      have hwH : w ∈ H := hM.2.1 B hBM (by rw [hBw]; simp)
      have hEq : (H.erase v).erase w = H \ B := by
        rw [hBw]
        ext x
        simp only [Finset.mem_erase, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
        tauto
      have hsub : ∀ x ∈ H \ B, x ∈ vs := by
        intro x hx
        have hxH := (Finset.mem_sdiff.mp hx).1
        rcases List.mem_cons.mp (hcover x hxH) with h | h
        · subst h
          exact absurd ((Finset.mem_sdiff.mp hx).2) (by rw [hBw]; simp)
        · exact h
      have hM' : IsMatchingOf (M.erase B) (H \ B) := hM.erase hBM
      have hsearch : matchSearch vs ((H.erase v).erase w) = true := by
        rw [hEq]
        exact ih (H \ B) hsub ⟨M.erase B, hM'⟩
      exact List.any_eq_true.mpr ⟨w, mem_nbrList.mpr ⟨hvw, hwH⟩, hsearch⟩
    · have hcover' : ∀ x ∈ H, x ∈ vs := by
        intro x hx
        rcases List.mem_cons.mp (hcover x hx) with h | h
        · subst h
          exact absurd hx hv
        · exact h
      rw [matchSearch, if_neg hv]
      exact ih H hcover' ⟨M, hM⟩



theorem hasPM_iff (H : Finset (Fin 31)) :
    hasPM H = true ↔ ∃ M, IsMatchingOf M H := by
  constructor
  · exact matchSearch_sound (List.finRange 31) H
  · intro h
    exact matchSearch_complete (List.finRange 31) H (fun x _ => List.mem_finRange x) h


/-! ## The eight good triples and the finite classification -/





theorem goodTripleSets_card : goodTripleSets.card = 8 := by decide



set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem goodTripleSets_hasPM :
    ∀ S ∈ goodTripleSets, hasPM (Finset.univ \ S) = true := by
  intro S hS
  simp only [goodTripleSets, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
    or_false] at hS
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide



set_option maxRecDepth 400000 in
set_option maxHeartbeats 0 in
theorem path_triple_classify :
    ∀ a b c : Fin 31, a ≠ b → b ≠ c → a ≠ c → Li.T.Adj a b → Li.T.Adj b c →
      hasPM (Finset.univ \ ({a, b, c} : Finset (Fin 31))) = true →
      ({a, b, c} : Finset (Fin 31)) ∈ goodTripleSets := by
  decide


/-! ## Walks staying inside a vertex set -/








theorem walkIn_triple {S : Finset (Fin 31)} {a b c : Fin 31} (ha : a ∈ S) (hb : b ∈ S)
    (hc : c ∈ S) (h1 : Li.T.Adj a b) (h2 : Li.T.Adj b c) :
    LiBridge.WalkIn S (SimpleGraph.Walk.cons h1
      (SimpleGraph.Walk.cons h2 (SimpleGraph.Walk.nil (G := Li.T) (u := c)))) := by
  intro x hx
  rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons,
    SimpleGraph.Walk.support_nil] at hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact ha
  rcases List.mem_cons.mp hx' with rfl | hx''
  · exact hb
  · rw [List.mem_singleton.mp hx'']
    exact hc









/-- A path of two edges spans a connected subgraph. -/
theorem connIn_of_path {a b c : Fin 31} (hab : a ≠ b) (hbc : b ≠ c) (_hac : a ≠ c)
    (h1 : Li.T.Adj a b) (h2 : Li.T.Adj b c) :
    LiBridge.ConnIn ({a, b, c} : Finset (Fin 31)) := by
  constructor
  · exact ⟨a, by simp⟩
  · intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
    · exact ⟨SimpleGraph.Walk.nil, walkIn_nil (by simp)⟩
    · exact ⟨SimpleGraph.Walk.cons h1 SimpleGraph.Walk.nil,
        walkIn_pair (by simp) (by simp) h1⟩
    · exact ⟨SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil),
        walkIn_triple (by simp) (by simp) (by simp) h1 h2⟩
    · exact ⟨SimpleGraph.Walk.cons h1.symm SimpleGraph.Walk.nil,
        walkIn_pair (by simp) (by simp) h1.symm⟩
    · exact ⟨SimpleGraph.Walk.nil, walkIn_nil (by simp)⟩
    · exact ⟨SimpleGraph.Walk.cons h2 SimpleGraph.Walk.nil,
        walkIn_pair (by simp) (by simp) h2⟩
    · exact ⟨SimpleGraph.Walk.cons h2.symm (SimpleGraph.Walk.cons h1.symm SimpleGraph.Walk.nil),
        walkIn_triple (by simp) (by simp) (by simp) h2.symm h1.symm⟩
    · exact ⟨SimpleGraph.Walk.cons h2.symm SimpleGraph.Walk.nil,
        walkIn_pair (by simp) (by simp) h2.symm⟩
    · exact ⟨SimpleGraph.Walk.nil, walkIn_nil (by simp)⟩


/-! ## The three-block of a `(3, 2^14)`-partition -/

























/-! ## Building a partition from a connected triple and a matching -/










/-! ## The bijection and the count -/





/-- Membership in the eight triples gives the connectivity data. -/
theorem goodTripleSets_card3 : ∀ S ∈ goodTripleSets, S.card = 3 := by
  intro S hS
  simp only [goodTripleSets, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
    or_false] at hS
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals decide



theorem goodTripleSets_connIn : ∀ S ∈ goodTripleSets, LiBridge.ConnIn S := by
  intro S hS
  simp only [goodTripleSets, List.mem_toFinset, List.mem_cons, List.not_mem_nil,
    or_false] at hS
  rcases hS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h := connIn_of_path (a := 1) (b := 0) (c := 16) (by decide) (by decide) (by decide)
      (by decide) (by decide)
    rwa [show ({1, 0, 16} : Finset (Fin 31)) = {0, 1, 16} by decide] at h
  · exact connIn_of_path (a := 16) (b := 17) (c := 18) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  · exact connIn_of_path (a := 18) (b := 19) (c := 20) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  · exact connIn_of_path (a := 20) (b := 21) (c := 22) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  · exact connIn_of_path (a := 22) (b := 23) (c := 24) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  · exact connIn_of_path (a := 24) (b := 25) (c := 26) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  · exact connIn_of_path (a := 26) (b := 27) (c := 28) (by decide) (by decide) (by decide)
      (by decide) (by decide)
  · exact connIn_of_path (a := 28) (b := 29) (c := 30) (by decide) (by decide) (by decide)
      (by decide) (by decide)



/-- The classification: a connected triple whose complement has a perfect matching
is one of the eight listed triples. -/
theorem goodTripleData_iff (S : Finset (Fin 31)) : GoodTripleData S ↔ S ∈ goodTripleSets := by
  constructor
  · rintro ⟨h3, hC, ⟨M, hM⟩⟩
    obtain ⟨a, b, c, hab, hbc, hac, hS, hadj1, hadj2⟩ := LiBridge.conn3_path h3 hC
    have hM' : IsMatchingOf M (Finset.univ \ ({a, b, c} : Finset (Fin 31))) := by
      rw [← hS]
      exact hM
    have hpm : hasPM (Finset.univ \ ({a, b, c} : Finset (Fin 31))) = true :=
      (hasPM_iff _).mpr ⟨M, hM'⟩
    have hclass := path_triple_classify a b c hab hbc hac hadj1 hadj2 hpm
    rwa [← hS] at hclass
  · intro hS
    exact ⟨goodTripleSets_card3 S hS, goodTripleSets_connIn S hS,
      (hasPM_iff _).mp (goodTripleSets_hasPM S hS)⟩

















section ClassicalDecidable

attribute [local instance] Classical.propDecidable


theorem card_goodTripleData :
    Fintype.card {S : Finset (Fin 31) // GoodTripleData S} = 8 := by
  classical
  rw [Fintype.card_congr (Equiv.subtypeEquivRight goodTripleData_iff)]
  rw [Fintype.card_coe, goodTripleSets_card]



/-- **The connected-partition count.** `Li.T` has exactly eight connected
partitions into one block of size three and fourteen blocks of size two. -/
theorem b_triple_pairs :
    Fintype.card {P : Finset (Finset (Fin 31)) // LiBridge.Partition325 P} = 8 := by
  classical
  rw [Fintype.card_congr partEquiv, card_goodTripleData]


end ClassicalDecidable

end LiFinal325
end Li
end

-- ===== from lean/Conjectures/LiCounterexample.lean =====
section
/-!
# Li's counterexample as an actual connected vertex partition

The coefficient, tree, and certificate theorems are the contribution of
`aadrianvv` in pull request #35. This module assembles their conclusions and
transports the cut-component certificates to partitions into connected vertex
blocks. In particular, the coverage theorem uses the same block-connectivity
predicate as the exact count of the eight triple-plus-pair partitions.

The coefficient is taken in the elementary symmetric basis of the proper
colouring polynomial, not defined by the computed value. The final statements
have no mathematical premises.
-/

open SimpleGraph

namespace LiCounterexample


/-- The support of a connected component determines that component. -/
theorem suppFinset_injective (H : SimpleGraph (Fin 31)) :
    Function.Injective (LiFinal.suppFinset H) := by
  intro C D hCD
  apply SimpleGraph.ConnectedComponent.supp_injective
  ext v
  rw [← LiFinal.suppFinset_mem, ← LiFinal.suppFinset_mem, hCD]



/-- A component of a spanning subgraph of `T` is a connected vertex block in `T`.
Every walk used by the conclusion stays inside the component support. -/
theorem suppFinset_connIn {H : SimpleGraph (Fin 31)} (hHT : H ≤ Li.T)
    (C : H.ConnectedComponent) : Li.LiBridge.ConnIn (LiFinal.suppFinset H C) := by
  classical
  constructor
  · obtain ⟨v, hv⟩ := C.nonempty_supp
    exact ⟨v, (LiFinal.suppFinset_mem C v).mpr hv⟩
  · intro u hu v hv
    have huC := (LiFinal.suppFinset_mem C u).mp hu
    have hvC := (LiFinal.suppFinset_mem C v).mp hv
    obtain ⟨p⟩ := C.reachable_of_mem_supp huC hvC
    refine ⟨p.mapLe hHT, ?_⟩
    intro x hx
    have hxP : x ∈ p.support := by
      simpa only [SimpleGraph.Walk.support_mapLe_eq_support] using hx
    apply (LiFinal.suppFinset_mem C x).mpr
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at huC ⊢
    have hux : H.connectedComponentMk u = H.connectedComponentMk x :=
      SimpleGraph.ConnectedComponent.sound (p.takeUntil x hxP).reachable
    exact hux.symm.trans huC



/-- The component supports of a complete component list form a vertex partition. -/
theorem component_supports_partition (H : SimpleGraph (Fin 31))
    (C : List H.ConnectedComponent) (hC : ∀ D : H.ConnectedComponent, D ∈ C) :
    Li.LiBridge.IsPartition ((C.map (LiFinal.suppFinset H)).toFinset) := by
  classical
  constructor
  · intro B hB
    obtain ⟨D, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hB)
    obtain ⟨v, hv⟩ := D.nonempty_supp
    exact ⟨v, (LiFinal.suppFinset_mem D v).mpr hv⟩
  constructor
  · intro B hB D hD hBD
    obtain ⟨B', _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hB)
    obtain ⟨D', _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hD)
    apply Finset.disjoint_left.mpr
    intro v hvB hvD
    have heq : B' = D' := SimpleGraph.ConnectedComponent.eq_of_common_vertex
      ((LiFinal.suppFinset_mem B' v).mp hvB)
      ((LiFinal.suppFinset_mem D' v).mp hvD)
    exact hBD (congrArg (LiFinal.suppFinset H) heq)
  · apply Finset.eq_univ_of_forall
    intro v
    refine Finset.mem_biUnion.mpr ⟨LiFinal.suppFinset H (H.connectedComponentMk v), ?_, ?_⟩
    · apply List.mem_toFinset.mpr
      exact List.mem_map.mpr ⟨H.connectedComponentMk v, hC _, rfl⟩
    · exact (LiFinal.suppFinset_mem (H.connectedComponentMk v) v).mpr rfl






/-- The cut-component notion of partition type gives an actual connected
partition into vertex blocks. -/
theorem connectedPartitionType_blocks {p : List Nat}
    (hp : LiFinal.ConnectedPartitionType p) : ConnectedPartitionOfType p := by
  classical
  obtain ⟨mask, C, hnodup, hcomplete, htype⟩ := hp
  let H := LiFinal.cutGraph mask
  have hHT : H ≤ Li.T := fun u v huv => LiFinal.cutGraph_adj_T mask u v huv
  let blocks := C.map (LiFinal.suppFinset H)
  have hblocks : blocks.Nodup := List.Nodup.map (suppFinset_injective H) hnodup
  refine ⟨blocks.toFinset, component_supports_partition H C hcomplete, ?_, ?_⟩
  · intro B hB
    obtain ⟨D, _, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hB)
    exact suppFinset_connIn hHT D
  · rw [List.toFinset_val, List.dedup_eq_self.mpr hblocks, Multiset.map_coe]
    change ((C.map (LiFinal.suppFinset H)).map Finset.card : Multiset Nat) = ↑p
    rw [List.map_map]
    change (C.map (LiFinal.componentCard H) : Multiset Nat) = ↑p
    rw [htype]
    exact Multiset.coe_eq_coe.mpr (LiFinal.sortDesc_perm _).symm



/-- Every integer partition of 31 occurs as an actual connected vertex partition. -/
theorem all_partition_types (p : List Nat) (hp : LiFinal.IsPartitionOf 31 p) :
    ConnectedPartitionOfType p :=
  connectedPartitionType_blocks (LiFinal.all_partition_types p hp)























attribute [local instance] Classical.propDecidable




end LiCounterexample
end

-- ===== from lean/Conjectures/LiEvaluationData.lean =====
section
/-!
# Five exact three-colour evaluations of Li's tree

For `r = 1, ..., 5`, this module evaluates the actual chromatic polynomial
at `(1, r, -1-r)`. It uses the general leaf-elimination theorem contributed
by aadrianvv in PR #35. The numerical update tables are untrusted data:
every entry is proved by exact arithmetic, and the graph-theoretic
leaf conditions are checked separately before the thirty steps are joined.

These evaluations supply data for elementary-coefficient interpolation.
They are not, by themselves, a coefficient-extraction theorem.
-/

open scoped BigOperators

namespace LiEvaluation











































































































































































































































































































































end LiEvaluation
end

-- ===== from lean/Conjectures/LiCoefficientExtraction.lean =====
section
/-!
# Extracting the five `e₂,e₃` coefficients in weighted degree 31

After setting the degree-one elementary generator to zero, only the exponent
pairs `(14,1)`, `(11,3)`, `(8,5)`, `(5,7)` and `(2,9)` can remain. This lemma
turns exact proper-colouring evaluations into equations for those five genuine
elementary-basis coefficients. It does not assume any numerical coefficient.
-/

open MvPolynomial
open scoped BigOperators

namespace LiCoefficientExtraction

























section Evaluation

variable {R : Type*} [CommRing R] [Algebra ℚ R]













end Evaluation

end LiCoefficientExtraction
end

-- ===== from lean/Conjectures/LiCoefficientInterpolation.lean =====
section
/-!
# Exact interpolation of the five elementary coefficients at `e₁ = 0`

A symmetric homogeneous polynomial of degree `31` in three variables has only
five elementary monomials that survive `e₁ = 0`:
`e₂¹⁴ e₃`, `e₂¹¹ e₃³`, `e₂⁸ e₃⁵`, `e₂⁵ e₃⁷`, and `e₂² e₃⁹`.

This file proves exact coefficient extraction from the five colour evaluations
`(1, r, -1-r)` with `r = 1, ..., 5`. The integer matrix identities are proved
in Lean. No value of the chromatic polynomial is assumed or computed here.
The concrete tree evaluations are a separate input to applications.
-/

open MvPolynomial
open scoped BigOperators

namespace LiInterpolation














































end LiInterpolation
end

-- ===== from lean/Conjectures/LiNegativeCoefficient.lean =====
section
/-!
# The negative elementary coefficient of Li's tree

This file certifies the supplementary coefficient `-6304` in the research
note. The five proper-colouring evaluations use the leaf-elimination
machinery contributed by aadrianvv in PR #35. The evaluation and interpolation
modules supplied by the team coordinating in issue #40 provide the exact
five equations; the full-colour transfer also uses aadrianvv's development.

No numerical coefficient is assumed: the five elementary coefficients follow
from the checked evaluations and the proved inverse matrix. All five full
elementary coefficient identities hold for every finite colour type of
cardinality at least 31.

The formal ambient objects are finite polynomials: the proper-colouring
polynomial is expressed in elementary coordinates by the inverse of
`MvPolynomial.esymmAlgEquiv`. Stability under every finite colour set with
at least 31 elements identifies the coefficient of the stable chromatic
symmetric function. In particular, `Li.not_elementary_positive` is literally
failure of coefficientwise nonnegativity of `LiFull.fullECoords`, the full
31-colour elementary coordinates. The development does not construct a
separate infinite-variable symmetric-function ring.
-/

open MvPolynomial
open scoped BigOperators

namespace LiNegativeCoefficient

















theorem embDomain_negative_index :
    Finsupp.embDomain LiFull.iota
      (Finsupp.single (1 : Fin 3) 8 + Finsupp.single (2 : Fin 3) 5) =
      Finsupp.single (1 : Fin 31) 8 + Finsupp.single (2 : Fin 31) 5 := by
  rw [Finsupp.embDomain_add, Finsupp.embDomain_single, Finsupp.embDomain_single]
  rfl


end LiNegativeCoefficient

namespace Li


/-- All five `e₂,e₃` coefficients in the full 31-colour elementary basis. -/
theorem full_e2e3_coefficients (i : Fin 5) :
    ((MvPolynomial.esymmAlgEquiv (Fin 31) ℚ (n := 31) (by decide)).symm
      ⟨LiFull.fullChromPoly T, LiFull.fullChromPoly_isSymmetric T⟩).coeff
      (Finsupp.embDomain LiFull.iota (LiInterpolation.exponents i)) =
        LiNegativeCoefficient.values i := by
  change LiFull.fullECoords.coeff
    (Finsupp.embDomain LiFull.iota (LiInterpolation.exponents i)) = _
  rw [← LiFull.kill31_coeff LiFull.fullECoords (LiInterpolation.exponents i),
    LiFull.kill31_fullECoords]
  exact LiNegativeCoefficient.coefficient_eq i







/-- The negative coefficient stated in the note: `[e₂⁸ e₃⁵] X_T = -6304`.
The coefficient is taken in the full elementary-symmetric basis. -/
theorem full_negative_coefficient :
    ((MvPolynomial.esymmAlgEquiv (Fin 31) ℚ (n := 31) (by decide)).symm
      ⟨LiFull.fullChromPoly T, LiFull.fullChromPoly_isSymmetric T⟩).coeff
      (Finsupp.single (1 : Fin 31) 8 + Finsupp.single (2 : Fin 31) 5) = -6304 := by
  rw [← LiNegativeCoefficient.embDomain_negative_index]
  exact full_e2e3_coefficients 2








end Li
end


/-! ## Bridge to the platform statement (new for this port; not part of the source) -/

open Prove2MeLiChromaticCoefficient

open scoped BigOperators

/-! ## Bridge to the platform's statement (new for this port) -/

namespace LiP

open MvPolynomial

/-! ### Weighted homogeneity of the elementary coordinates, in any number of variables
(the repository's `LiWeighted` argument for `Fin 3`, generalized to `Fin n`). -/

def wtN (n : ℕ) : Fin n → ℕ := fun i => i.val + 1

theorem isHomogeneous_esymmN (n k : ℕ) : (esymm (Fin n) ℚ k).IsHomogeneous k := by
  rw [esymm_eq_sum_subtype]
  apply IsHomogeneous.sum
  intro t _
  have h := IsHomogeneous.prod (s := (t : Finset (Fin n)))
    (φ := fun i => (X i : MvPolynomial (Fin n) ℚ)) (n := fun _ => 1)
    (by intro i _; exact isHomogeneous_X _ _)
  have ht : (t : Finset (Fin n)).card = k := t.2
  simpa [ht] using h

theorem aeval_esymmN_weightedHomogeneous {n : ℕ} {p : MvPolynomial (Fin n) ℚ} {d : ℕ}
    (hp : IsWeightedHomogeneous (wtN n) p d) :
    IsHomogeneous (aeval (fun i : Fin n => esymm (Fin n) ℚ (i.val + 1)) p) d := by
  have hsum : aeval (fun i : Fin n => esymm (Fin n) ℚ (i.val + 1)) p
      = ∑ s ∈ p.support,
          aeval (fun i : Fin n => esymm (Fin n) ℚ (i.val + 1)) (monomial s (p.coeff s)) := by
    conv_lhs => rw [MvPolynomial.as_sum p]
    rw [map_sum]
  rw [hsum]
  apply IsHomogeneous.sum
  intro s hs
  rw [MvPolynomial.aeval_monomial]
  have hcoeff : p.coeff s ≠ 0 := by simpa using hs
  have hweight : Finsupp.weight (wtN n) s = d := hp hcoeff
  have hprod : s.prod (fun i k => esymm (Fin n) ℚ (i.val + 1) ^ k)
      = ∏ i : Fin n, esymm (Fin n) ℚ (i.val + 1) ^ s i := by
    rw [Finsupp.prod_of_support_subset s (Finset.subset_univ _)
      (fun i k => esymm (Fin n) ℚ (i.val + 1) ^ k) (by intro i _; simp)]
  rw [hprod, ← hweight, Finsupp.weight_eq_sum]
  simp only [nsmul_eq_mul]
  apply IsHomogeneous.C_mul
  apply IsHomogeneous.prod
  intro i _
  simpa [wtN, mul_comm] using (isHomogeneous_esymmN n (i.val + 1)).pow (s i)

theorem wt_le_degree {n : ℕ} (s : Fin n →₀ ℕ) : Finsupp.weight (wtN n) s ≤ n * s.degree := by
  rw [Finsupp.weight_eq_sum, Finsupp.degree_eq_sum]
  simp only [smul_eq_mul]
  calc ∑ i : Fin n, s i * wtN n i ≤ ∑ i : Fin n, n * s i := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h : wtN n i ≤ n := by simp only [wtN]; omega
        rw [mul_comm]; exact Nat.mul_le_mul_right _ h
    _ = n * ∑ i : Fin n, s i := by rw [Finset.mul_sum]

theorem decomp_range {n : ℕ} (p : MvPolynomial (Fin n) ℚ) :
    p = ∑ k ∈ Finset.range (p.totalDegree * n + 1),
        weightedHomogeneousComponent (wtN n) k p := by
  set f : ℕ → MvPolynomial (Fin n) ℚ := fun k => weightedHomogeneousComponent (wtN n) k p
  have hfs : (Function.support f).Finite :=
    weightedHomogeneousComponent_finsupp (w := wtN n) (φ := p)
  have h : (∑ᶠ (k : ℕ), f k) = p := sum_weightedHomogeneousComponent (R := ℚ) (w := wtN n) (φ := p)
  rw [show (∑ᶠ (k : ℕ), f k) = ∑ k ∈ Set.Finite.toFinset hfs, f k from finsum_eq_sum f hfs] at h
  have hsub : Set.Finite.toFinset hfs ⊆ Finset.range (p.totalDegree * n + 1) := by
    intro k hk
    rw [Finset.mem_range]
    have hne : f k ≠ 0 := by
      intro h0
      have hmem := (Set.Finite.mem_toFinset hfs (a := k)).mp hk
      rw [Function.mem_support] at hmem
      exact hmem h0
    obtain ⟨d, hd⟩ := exists_coeff_ne_zero hne
    have hwd : Finsupp.weight (wtN n) d = k :=
      weightedHomogeneousComponent_isWeightedHomogeneous k p hd
    have hdm : d ∈ p.support := by
      rw [mem_support_iff]
      intro h0
      apply hd
      rw [coeff_weightedHomogeneousComponent, if_pos hwd, h0]
    have h1 : Finsupp.weight (wtN n) d ≤ n * p.totalDegree :=
      calc Finsupp.weight (wtN n) d ≤ n * d.degree := wt_le_degree d
        _ ≤ n * p.totalDegree :=
              Nat.mul_le_mul_left n (Finset.le_sup (f := fun s => s.degree) hdm)
    have : n * p.totalDegree = p.totalDegree * n := Nat.mul_comm _ _
    omega
  have hRHS : (∑ k ∈ Set.Finite.toFinset hfs, f k) =
      ∑ k ∈ Finset.range (p.totalDegree * n + 1), f k := by
    refine Finset.sum_subset hsub ?_
    intro x _ hx
    rw [show f x = weightedHomogeneousComponent (wtN n) x p from rfl]
    rw [weightedHomogeneousComponent_eq_zero_of_notMem]
    intro hmem
    apply hx
    refine (Set.Finite.mem_toFinset hfs).mpr ?_
    rw [Function.mem_support]
    show weightedHomogeneousComponent (wtN n) x p ≠ 0
    obtain ⟨d, hd, hwd⟩ := Finset.mem_image.mp hmem
    intro h0
    have := congrArg (fun q => q.coeff d) h0
    simp only [coeff_zero] at this
    rw [coeff_weightedHomogeneousComponent, if_pos hwd] at this
    exact (mem_support_iff.mp hd) this
  rw [hRHS] at h
  exact h.symm

theorem homogeneousComponent_aeval {n : ℕ} (d : ℕ) (p : MvPolynomial (Fin n) ℚ)
    (hd : d ∈ Finset.range (p.totalDegree * n + 1)) :
    homogeneousComponent d (aeval (fun i : Fin n => esymm (Fin n) ℚ (i.val + 1)) p) =
      aeval (fun i : Fin n => esymm (Fin n) ℚ (i.val + 1))
        (weightedHomogeneousComponent (wtN n) d p) := by
  classical
  conv_lhs => rw [decomp_range p, map_sum, map_sum]
  rw [Finset.sum_eq_single_of_mem d hd]
  · exact homogeneousComponent_eq_self (n := d)
      (aeval_esymmN_weightedHomogeneous (weightedHomogeneousComponent_isWeightedHomogeneous d p))
  · intro k _ hkd
    rw [homogeneousComponent_eq_zero' (n := d)]
    intro dm hdm
    have hHom := aeval_esymmN_weightedHomogeneous
      (weightedHomogeneousComponent_isWeightedHomogeneous (w := wtN n) k p)
    exact fun h => hkd ((hHom (Finsupp.mem_support_iff.mp hdm)).symm.trans (by
      rw [Finsupp.degree_eq_weight_one] at h; exact h))

theorem aeval_esymmN_injective (n : ℕ) :
    Function.Injective (aeval (fun i : Fin n => esymm (Fin n) ℚ (i.val + 1)) :
      MvPolynomial (Fin n) ℚ →ₐ[ℚ] MvPolynomial (Fin n) ℚ) := by
  have h0 := esymmAlgHom_injective (σ := Fin n) (R := ℚ) (n := n) (by simp)
  intro a b hab
  refine h0 ?_
  have hab' : ((esymmAlgHom (Fin n) ℚ n) a).val = ((esymmAlgHom (Fin n) ℚ n) b).val := by
    rw [esymmAlgHom_apply, esymmAlgHom_apply]
    exact hab
  exact Subtype.ext hab'

theorem weightedHomogeneous_of_aeval {n d : ℕ} {p : MvPolynomial (Fin n) ℚ}
    (hg : (aeval (fun i : Fin n => esymm (Fin n) ℚ (i.val + 1)) p).IsHomogeneous d) :
    IsWeightedHomogeneous (wtN n) p d := by
  classical
  intro s hs
  by_contra hne
  have hmem : Finsupp.weight (wtN n) s ∈ Finset.range (p.totalDegree * n + 1) := by
    rw [Finset.mem_range]
    have hdm : s ∈ p.support := by rw [mem_support_iff]; exact hs
    have h1 : Finsupp.weight (wtN n) s ≤ n * p.totalDegree :=
      calc Finsupp.weight (wtN n) s ≤ n * s.degree := wt_le_degree s
        _ ≤ n * p.totalDegree :=
              Nat.mul_le_mul_left n (Finset.le_sup (f := fun x => x.degree) hdm)
    have : n * p.totalDegree = p.totalDegree * n := Nat.mul_comm _ _
    omega
  have hzero : homogeneousComponent (Finsupp.weight (wtN n) s)
      (aeval (fun i : Fin n => esymm (Fin n) ℚ (i.val + 1)) p) = 0 := by
    apply homogeneousComponent_eq_zero' (n := Finsupp.weight (wtN n) s)
    intro dm hdm hdeg
    apply hne
    have hdeg' : Finsupp.degree dm = d := by
      have := hg (mem_support_iff.mp hdm)
      rw [Finsupp.degree_eq_weight_one]
      exact this
    exact hdeg.symm.trans hdeg'
  have himg : aeval (fun i : Fin n => esymm (Fin n) ℚ (i.val + 1))
      (weightedHomogeneousComponent (wtN n) (Finsupp.weight (wtN n) s) p) = 0 := by
    rw [← homogeneousComponent_aeval _ p hmem]; exact hzero
  have hcomp : weightedHomogeneousComponent (wtN n) (Finsupp.weight (wtN n) s) p = 0 :=
    aeval_esymmN_injective n (by rw [himg, map_zero])
  have hcoeff : (weightedHomogeneousComponent (wtN n) (Finsupp.weight (wtN n) s) p).coeff s ≠ 0 := by
    rw [coeff_weightedHomogeneousComponent, if_pos rfl]; exact hs
  rw [hcomp] at hcoeff
  exact hcoeff rfl

end LiP

namespace LiP

open MvPolynomial

/-! ### The `N`-colour elementary coordinates involve only `e₁, …, e₃₁` -/

theorem fullECoordsFin_wh {N : ℕ} (hN : 31 ≤ N) :
    IsWeightedHomogeneous (wtN N) (LiFull.fullECoordsFin hN) 31 := by
  apply weightedHomogeneous_of_aeval
  have h := LiFull.fullChromPolyOn_isHomogeneous (σ := Fin N) Li.T
  rw [Fintype.card_fin] at h
  exact (LiFull.aeval_esymmN_fullECoordsFin hN).symm ▸ h

theorem fullECoordsFin_eq_rename {N : ℕ} (hN : 31 ≤ N) :
    LiFull.fullECoordsFin hN = rename (LiFull.iotaMN hN) LiFull.fullECoords := by
  classical
  ext d
  by_cases hd : ∀ i ∈ d.support, i.val < 31
  · have hsub : (d.support : Set (Fin N)) ⊆ Set.range (LiFull.iotaMN hN) := by
      intro i hi
      exact ⟨⟨i.val, hd i hi⟩, Fin.ext rfl⟩
    have hinj : Set.InjOn (LiFull.iotaMN hN) (LiFull.iotaMN hN ⁻¹' ↑d.support) :=
      (LiFull.iotaMN hN).injective.injOn
    set e := Finsupp.comapDomain (LiFull.iotaMN hN) d hinj
    have hde : Finsupp.embDomain (LiFull.iotaMN hN) e = d := Finsupp.embDomain_comapDomain hsub
    rw [← hde, coeff_rename_embDomain, ← LiFull.killMN_coeff hN, LiFull.killMN_fullECoords hN]
  · push_neg at hd
    obtain ⟨i, hi, hi31⟩ := hd
    rw [coeff_rename_eq_zero]
    · by_contra hc
      have hw := fullECoordsFin_wh hN hc
      have hle : d i * wtN N i ≤ Finsupp.weight (wtN N) d := by
        rw [Finsupp.weight_eq_sum]
        exact Finset.single_le_sum (f := fun j => d j * wtN N j) (fun _ _ => Nat.zero_le _)
          (Finset.mem_univ i)
      have hdi : 1 ≤ d i := Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
      try simp only [smul_eq_mul] at hle
      rw [hw] at hle
      have : 32 ≤ wtN N i := by simp only [wtN]; omega
      nlinarith
    · intro u hu
      exfalso
      have : i ∈ (Finsupp.mapDomain (LiFull.iotaMN hN) u).support := by rw [hu]; exact hi
      obtain ⟨j, -, hj⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support this)
      have := congrArg Fin.val hj
      simp [LiFull.iotaMN] at this
      omega

theorem chrom_eq_aeval_fullECoords {N : ℕ} (hN : 31 ≤ N) :
    LiFull.fullChromPolyOn (σ := Fin N) Li.T =
      aeval (fun i : Fin 31 => esymm (Fin N) ℚ (i.val + 1)) LiFull.fullECoords := by
  refine (LiFull.aeval_esymmN_fullECoordsFin hN).symm.trans ?_
  rw [fullECoordsFin_eq_rename hN, aeval_rename]
  congr 1

end LiP

namespace LiP

open MvPolynomial Prove2MeLiChromaticCoefficient

/-! ### The platform's tree is the repository's tree -/

instance edgeDec (u v : ℕ) : Decidable (edge u v) := by unfold edge; infer_instance

theorem witness_adj_iff : ∀ u v : Fin 31, witness.Adj u v ↔ Li.T.Adj u v := by
  unfold witness
  decide +kernel

theorem witness_eq : witness = Li.T := SimpleGraph.ext (funext fun u => funext fun v =>
  propext (witness_adj_iff u v))

/-! ### Integer coordinates -/

theorem map_chromatic (q : ℕ) :
    map (Int.castRingHom ℚ) (chromatic q) = LiFull.fullChromPolyOn (σ := Fin q) Li.T := by
  classical
  unfold chromatic LiFull.fullChromPolyOn
  rw [map_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro c _
  have hp : (∀ u v, witness.Adj u v → c u ≠ c v) ↔ LiFull.fullProperOn Li.T c := by
    rw [witness_eq]; rfl
  by_cases h : ∀ u v, witness.Adj u v → c u ≠ c v
  · rw [if_pos h, if_pos (hp.mp h), map_prod]
    simp
  · rw [if_neg h, if_neg (fun h' => h (hp.mpr h')), map_zero]

theorem map_injZ {σ : Type*} : Function.Injective (map (Int.castRingHom ℚ) : MvPolynomial σ ℤ → _) :=
  map_injective _ Int.cast_injective

theorem chromatic_symmetric (q : ℕ) : (chromatic q).IsSymmetric := by
  intro e
  apply map_injZ
  rw [map_rename, map_chromatic]
  exact LiFull.fullChromPolyOn_isSymmetric Li.T e

/-- Elementary coordinates of the platform's chromatic polynomial in `31` colours, over `ℤ`. -/
noncomputable def pZ : MvPolynomial (Fin 31) ℤ :=
  (esymmAlgEquiv (Fin 31) ℤ (n := 31) (by simp)).symm ⟨chromatic 31, chromatic_symmetric 31⟩

theorem aeval_pZ : aeval (fun i : Fin 31 => esymm (Fin 31) ℤ (i.val + 1)) pZ = chromatic 31 := by
  have h2 := (esymmAlgEquiv (Fin 31) ℤ (n := 31) (by simp)).apply_symm_apply
    ⟨chromatic 31, chromatic_symmetric 31⟩
  have h3 := congrArg Subtype.val h2
  rw [esymmAlgEquiv_apply, esymmAlgHom_apply] at h3
  rw [show pZ = (esymmAlgEquiv (Fin 31) ℤ (n := 31) (by simp)).symm
    ⟨chromatic 31, chromatic_symmetric 31⟩ from rfl]
  rw [h3]

theorem map_aeval_esymm (q : ℕ) (p : MvPolynomial (Fin 31) ℤ) :
    map (Int.castRingHom ℚ) (aeval (fun i : Fin 31 => esymm (Fin q) ℤ (i.val + 1)) p) =
      aeval (fun i : Fin 31 => esymm (Fin q) ℚ (i.val + 1)) (map (Int.castRingHom ℚ) p) := by
  have hring : (map (Int.castRingHom ℚ)).comp
        (aeval (fun i : Fin 31 => esymm (Fin q) ℤ (i.val + 1))).toRingHom =
      (aeval (fun i : Fin 31 => esymm (Fin q) ℚ (i.val + 1))).toRingHom.comp
        (map (Int.castRingHom ℚ)) := by
    apply MvPolynomial.ringHom_ext
    · intro a; simp
    · intro i; simp [map_esymm]
  exact congrArg (fun F => F p) hring

theorem map_pZ : map (Int.castRingHom ℚ) pZ = LiFull.fullECoords := by
  apply aeval_esymmN_injective 31
  rw [← map_aeval_esymm 31 pZ, aeval_pZ, map_chromatic, LiFull.aeval_esymm31_fullECoords]
  rfl

theorem chromatic_eq (q : ℕ) (hq : 31 ≤ q) :
    chromatic q = aeval (fun i : Fin 31 => esymm (Fin q) ℤ (i.val + 1)) pZ := by
  apply map_injZ
  rw [map_chromatic, map_aeval_esymm, map_pZ, chrom_eq_aeval_fullECoords hq]

theorem fullECoords_wh : IsWeightedHomogeneous (wtN 31) LiFull.fullECoords 31 := by
  apply weightedHomogeneous_of_aeval
  have h := LiFull.fullChromPolyOn_isHomogeneous (σ := Fin 31) Li.T
  rw [Fintype.card_fin] at h
  exact LiFull.aeval_esymm31_fullECoords.symm ▸ h

theorem coeff_pZ_cast (d : Fin 31 →₀ ℕ) : ((pZ.coeff d : ℤ) : ℚ) = LiFull.fullECoords.coeff d := by
  rw [← map_pZ, coeff_map]; rfl

/-! ### Shapes -/

/-- The multiset of parts of the elementary monomial `∏ eᵢ₊₁^{d i}`. -/
noncomputable def toShape (d : Fin 31 →₀ ℕ) : Multiset ℕ :=
  (Finsupp.toMultiset d).map (fun i => i.val + 1)

theorem toShape_injective : Function.Injective toShape := by
  intro a b h
  have hinj : Function.Injective (fun i : Fin 31 => i.val + 1) := fun i j h => Fin.ext (by simpa using h)
  classical
  exact Function.LeftInverse.injective (g := Multiset.toFinsupp) (fun f => Finsupp.toMultiset_toFinsupp f)
    (Multiset.map_injective hinj h)

theorem prod_map_toMultiset {M : Type*} [CommMonoid M] (g : Fin 31 → M) (d : Fin 31 →₀ ℕ) :
    ((Finsupp.toMultiset d).map g).prod = ∏ i, g i ^ d i := by
  rw [Finsupp.toMultiset_map, Finsupp.prod_toMultiset,
    Finsupp.prod_mapDomain_index (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _),
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]

theorem sum_toShape (d : Fin 31 →₀ ℕ) : (toShape d).sum = Finsupp.weight (wtN 31) d := by
  unfold toShape
  rw [Finsupp.toMultiset_map, Finsupp.sum_toMultiset,
    Finsupp.sum_mapDomain_index (h := fun (a : ℕ) (n : ℕ) => n • a) (fun _ => zero_smul ℕ _)
      (fun _ _ _ => add_smul _ _ _),
    Finsupp.weight_apply]
  rfl

/-- The coefficient function of the expansion. -/
noncomputable def coeffs : Multiset ℕ →₀ ℤ :=
  Finsupp.mapDomain toShape (AddMonoidAlgebra.coeff pZ)

theorem coeffs_toShape (d : Fin 31 →₀ ℕ) : coeffs (toShape d) = pZ.coeff d :=
  Finsupp.mapDomain_apply toShape_injective (AddMonoidAlgebra.coeff pZ) d

theorem coeffs_support : coeffs.support = pZ.support.image toShape :=
  Finsupp.mapDomain_support_of_injective toShape_injective (AddMonoidAlgebra.coeff pZ)

theorem expansion : Expansion coeffs := by
  classical
  constructor
  · intro shape hs
    rw [coeffs_support] at hs
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hs
    refine ⟨?_, ?_⟩
    · rw [sum_toShape]
      apply fullECoords_wh
      rw [← coeff_pZ_cast]
      exact_mod_cast (mem_support_iff.mp hd)
    · intro k hk
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.mp hk
      omega
  · intro q hq
    rw [chromatic_eq q hq, coeffs_support, Finset.sum_image (fun a _ b _ h => toShape_injective h)]
    rw [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq']
    apply Finset.sum_congr rfl
    intro d _
    rw [coeffs_toShape, toShape, Multiset.map_map, prod_map_toMultiset]
    rfl

theorem toShape_triple : toShape (Finsupp.single (1 : Fin 31) 14 + Finsupp.single (2 : Fin 31) 1) =
    triplePairs := by
  unfold toShape triplePairs
  rw [map_add Finsupp.toMultiset, Finsupp.toMultiset_single, Finsupp.toMultiset_single,
    Multiset.map_add, Multiset.map_nsmul, Multiset.map_nsmul, Multiset.map_singleton,
    Multiset.map_singleton, Multiset.nsmul_singleton, Multiset.nsmul_singleton]
  decide

theorem toShape_eight : toShape (Finsupp.single (1 : Fin 31) 8 + Finsupp.single (2 : Fin 31) 5) =
    eightPairsFiveTriples := by
  unfold toShape eightPairsFiveTriples
  rw [map_add Finsupp.toMultiset, Finsupp.toMultiset_single, Finsupp.toMultiset_single,
    Multiset.map_add, Multiset.map_nsmul, Multiset.map_nsmul, Multiset.map_singleton,
    Multiset.map_singleton, Multiset.nsmul_singleton, Multiset.nsmul_singleton,
    ← Multiset.coe_add, Multiset.coe_replicate, Multiset.coe_replicate]
  first | rfl | decide

theorem coeffs_triple : coeffs triplePairs = 29 := by
  rw [← toShape_triple, coeffs_toShape]
  have h := coeff_pZ_cast (Finsupp.single (1 : Fin 31) 14 + Finsupp.single (2 : Fin 31) 1)
  rw [LiFull.fullECoords_coeff_29] at h
  exact_mod_cast h

theorem coeffs_eight : coeffs eightPairsFiveTriples = -6304 := by
  rw [← toShape_eight, coeffs_toShape]
  have h := coeff_pZ_cast (Finsupp.single (1 : Fin 31) 8 + Finsupp.single (2 : Fin 31) 5)
  have h2 := Li.full_negative_coefficient
  change LiFull.fullECoords.coeff _ = _ at h2
  rw [h2] at h
  exact_mod_cast h

end LiP

namespace LiP

open Prove2MeLiChromaticCoefficient

theorem degree_eq (v : Fin 31) : degree v = Li.T.degree v := by
  unfold degree
  rw [witness_eq, ← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]

theorem walk_lift (S : Set (Fin 31)) {u v : Fin 31} (p : Li.T.Walk u v) :
    ∀ (hu : u ∈ S) (hv : v ∈ S), (∀ x ∈ p.support, x ∈ S) →
      (Li.T.induce S).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  induction p with
  | nil => intro hu hv _; exact SimpleGraph.Reachable.refl _
  | @cons a b c h p ih =>
    intro hu hv hs
    have hb : b ∈ S := hs b (by simp)
    exact (SimpleGraph.Adj.reachable (show (Li.T.induce S).Adj ⟨a, hu⟩ ⟨b, hb⟩ by simpa using h)).trans
      (ih hb hv (fun x hx => hs x (by simp [hx])))

theorem conn_iff (B : Finset (Fin 31)) :
    (B.Nonempty ∧ (witness.induce (B : Set (Fin 31))).Connected) ↔ Li.LiBridge.ConnIn B := by
  rw [witness_eq]
  constructor
  · rintro ⟨hne, hc⟩
    refine ⟨hne, fun u hu v hv => ?_⟩
    obtain ⟨q⟩ := hc.preconnected ⟨u, hu⟩ ⟨v, hv⟩
    refine ⟨q.map (SimpleGraph.Embedding.induce (B : Set (Fin 31))).toHom, ?_⟩
    intro x hx
    have hx' : x ∈ (q.map (SimpleGraph.Embedding.induce (B : Set (Fin 31))).toHom).support := hx
    rw [SimpleGraph.Walk.support_map, List.mem_map] at hx'
    obtain ⟨y, -, rfl⟩ := hx'
    exact y.2
  · rintro ⟨hne, hc⟩
    refine ⟨hne, ?_⟩
    obtain ⟨u0, hu0⟩ := hne
    rw [SimpleGraph.connected_iff]
    refine ⟨?_, ⟨⟨u0, hu0⟩⟩⟩
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    obtain ⟨p, hp⟩ := hc u hu v hv
    exact walk_lift _ p hu hv hp

theorem part_iff (P : Finset (Finset (Fin 31))) :
    ((∀ v : Fin 31, ∃! B : Finset (Fin 31), B ∈ P ∧ v ∈ B) ∧ ∀ B ∈ P, B.Nonempty) ↔
      Li.LiBridge.IsPartition P := by
  constructor
  · rintro ⟨hu, hne⟩
    refine ⟨hne, fun B hB C hC hBC => ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro v hvB hvC
      obtain ⟨D, -, hD⟩ := hu v
      exact hBC ((hD B ⟨hB, hvB⟩).trans (hD C ⟨hC, hvC⟩).symm)
    · apply Finset.eq_univ_of_forall
      intro v
      obtain ⟨D, ⟨hD, hvD⟩, -⟩ := hu v
      exact Finset.mem_biUnion.mpr ⟨D, hD, hvD⟩
  · rintro ⟨hne, hdis, hcov⟩
    refine ⟨fun v => ?_, hne⟩
    have hv : v ∈ P.biUnion id := by rw [hcov]; exact Finset.mem_univ v
    obtain ⟨D, hD, hvD⟩ := Finset.mem_biUnion.mp hv
    refine ⟨D, ⟨hD, hvD⟩, fun C ⟨hC, hvC⟩ => ?_⟩
    by_contra hCD
    exact Finset.disjoint_left.mp (hdis C hC D hD hCD) hvC hvD

theorem connectedPartition_iff (P : Finset (Finset (Fin 31))) :
    ConnectedPartition P ↔ Li.LiBridge.IsPartition P ∧ ∀ B ∈ P, Li.LiBridge.ConnIn B := by
  unfold ConnectedPartition
  rw [← part_iff]
  constructor
  · rintro ⟨hu, hb⟩
    exact ⟨⟨hu, fun B hB => (hb B hB).1⟩, fun B hB => (conn_iff B).mp (hb B hB)⟩
  · rintro ⟨⟨hu, -⟩, hc⟩
    exact ⟨hu, fun B hB => (conn_iff B).mpr (hc B hB)⟩

theorem every_shape (shape : Multiset ℕ) (hs : shape.sum = 31) (hp : ∀ k ∈ shape, 0 < k) :
    ∃ P, ConnectedPartition P ∧ sizes P = shape := by
  set l := shape.sort (fun a b => b ≤ a) with hl
  have hlp : LiFinal.IsPartitionOf 31 l := by
    refine ⟨?_, fun x hx => hp x ((Multiset.mem_sort _).mp hx), ?_⟩
    · rw [← Multiset.sum_coe, Multiset.sort_eq, hs]
    · exact (Multiset.pairwise_sort _ _).imp (fun h => h)
  obtain ⟨P, hP, hC, hsz⟩ := LiCounterexample.all_partition_types l hlp
  refine ⟨P, (connectedPartition_iff P).mpr ⟨hP, hC⟩, ?_⟩
  unfold sizes
  rw [hsz, Multiset.sort_eq]

theorem card_sum (P : Finset (Finset (Fin 31))) (hP : Li.LiBridge.IsPartition P) :
    ∑ B ∈ P, B.card = 31 := by
  obtain ⟨-, hdis, hcov⟩ := hP
  have h := Finset.card_biUnion (s := P) (t := id) (fun B hB C hC hBC => hdis B hB C hC hBC)
  rw [hcov] at h
  simpa using h.symm

theorem count_sizes (P : Finset (Finset (Fin 31))) (a : ℕ) :
    (sizes P).count a = (P.filter (fun B => B.card = a)).card := by
  unfold sizes
  rw [Multiset.count_map, Finset.card_def, Finset.filter_val]
  congr 1
  apply Multiset.filter_congr
  intro B _
  exact eq_comm

theorem sizes_iff (P : Finset (Finset (Fin 31))) (hP : Li.LiBridge.IsPartition P) :
    sizes P = triplePairs ↔ Li.LiBridge.IsType325 P := by
  classical
  constructor
  · intro h
    refine ⟨?_, fun B hB => ?_⟩
    · rw [← count_sizes, h]; decide
    · have hm : B.card ∈ sizes P := Multiset.mem_map_of_mem _ hB
      rw [h] at hm
      simp [triplePairs] at hm
      omega
  · rintro ⟨h3, h32⟩
    have hsum := card_sum P hP
    have hsplit := Finset.sum_filter_add_sum_filter_not P (fun B : Finset (Fin 31) => B.card = 3)
      (fun B => B.card)
    have h1 : ∑ B ∈ P.filter (fun B => B.card = 3), B.card = 3 := by
      rw [Finset.sum_congr rfl (fun B hB => (Finset.mem_filter.mp hB).2), Finset.sum_const, h3]; rfl
    have h2 : ∑ B ∈ P.filter (fun B => ¬ B.card = 3), B.card =
        2 * (P.filter (fun B => ¬ B.card = 3)).card := by
      rw [Finset.sum_congr rfl (fun B hB => ((h32 B (Finset.mem_filter.mp hB).1).resolve_left
        (Finset.mem_filter.mp hB).2)), Finset.sum_const, smul_eq_mul, mul_comm]
    have hn2 : (P.filter (fun B => ¬ B.card = 3)).card = 14 := by omega
    have hf2 : P.filter (fun B => B.card = 2) = P.filter (fun B => ¬ B.card = 3) := by
      apply Finset.filter_congr
      intro B hB
      have := h32 B hB
      omega
    ext a
    rw [count_sizes]
    by_cases ha3 : a = 3
    · subst ha3; rw [h3]; decide
    · by_cases ha2 : a = 2
      · subst ha2; rw [hf2, hn2]; decide
      · have h0 : P.filter (fun B => B.card = a) = ∅ := by
          apply Finset.filter_eq_empty_iff.mpr
          intro B hB hBa
          have := h32 B hB
          omega
        rw [h0, Finset.card_empty]
        unfold triplePairs
        rw [Multiset.coe_count, List.count_cons, List.count_replicate]
        simp [ha2, ha3, Ne.symm ha2, Ne.symm ha3]

theorem ncard_triple :
    Set.ncard {P | ConnectedPartition P ∧ sizes P = triplePairs} = 8 := by
  have hset : {P | ConnectedPartition P ∧ sizes P = triplePairs} =
      {P | Li.LiBridge.Partition325 P} := by
    ext P
    simp only [Set.mem_setOf_eq, Li.LiBridge.Partition325]
    rw [connectedPartition_iff]
    constructor
    · rintro ⟨⟨hP, hC⟩, hs⟩; exact ⟨hP, (sizes_iff P hP).mp hs, hC⟩
    · rintro ⟨hP, ht, hC⟩; exact ⟨⟨hP, hC⟩, (sizes_iff P hP).mpr ht⟩
  rw [hset, ← Nat.card_coe_set_eq]
  classical
  rw [Nat.card_eq_fintype_card]
  exact Li.LiFinal325.b_triple_pairs

theorem ncard_leaf :
    Set.ncard {u : Fin 31 | witness.Adj 0 u ∧ degree u = 1} = 1 := by
  have hset : {u : Fin 31 | witness.Adj 0 u ∧ degree u = 1} =
      ↑(Finset.univ.filter (fun u : Fin 31 => Li.T.Adj 0 u ∧ Li.T.degree u = 1)) := by
    ext u; simp [witness_eq, degree_eq]
  rw [hset, Set.ncard_coe_finset]
  decide +kernel

end LiP

end Prove2MeLiChromaticCoefficient.SC




open Prove2MeLiChromaticCoefficient
open scoped BigOperators

theorem solution :
    witness.IsTree ∧ degree 0=4 ∧ degree 8=3 ∧
    (∀ v : Fin 31, v ≠ 0 → degree v < 4) ∧
    Set.ncard {u : Fin 31 | witness.Adj 0 u ∧ degree u=1}=1 ∧
    (∀ shape : Multiset ℕ, shape.sum=31 → (∀ k ∈ shape, 0 < k) → ∃ P, ConnectedPartition P ∧ sizes P=shape) ∧
    Set.ncard {P | ConnectedPartition P ∧ sizes P=triplePairs}=8 ∧
    ∃ c : Multiset ℕ →₀ ℤ, Expansion c ∧ c triplePairs=29 ∧ c eightPairsFiveTriples = -6304 := by
  refine ⟨?_, ?_, ?_, ?_, SC.LiP.ncard_leaf, SC.LiP.every_shape, SC.LiP.ncard_triple,
    SC.LiP.coeffs, SC.LiP.expansion, SC.LiP.coeffs_triple, SC.LiP.coeffs_eight⟩
  · rw [SC.LiP.witness_eq]; exact SC.Li.T_isTree
  · rw [SC.LiP.degree_eq]; decide +kernel
  · rw [SC.LiP.degree_eq]; decide +kernel
  · intro v hv
    rw [SC.LiP.degree_eq]
    revert v
    decide +kernel

