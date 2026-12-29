import Mathlib
import Definitions.Def_Prove2MeLiChromaticCoefficient_SC_defs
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
-/
-- [fp_sc2] Prove2Me split of the solved-conjectures proof (see the credit and licence comment below).
-- Solution: generated from the source by skeleton subtraction (declarations outside this piece deleted;
-- namespaces, sections, `open`, `variable` lines kept verbatim). The node is renamed `Prove2MeLiChromaticCoefficient.SC.LiNegativeCoefficient.coefficient_eq_fpsol`.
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






















end MultisetEsymm

/-! ## Reindexing sums over function spaces -/

section SumPi

variable {α β γ M : Type*} [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α]
  [DecidableEq β] [AddCommMonoid M]




end SumPi

/-! ## The full chromatic symmetric function -/

section FullChromatic

variable {V : Type*} [Fintype V] [DecidableEq V]






















end FullChromatic

/-! ## The three-variable restriction -/

section Restriction

























end Restriction

/-! ## Coefficient preservation under the three-variable restriction -/

section KillCoeff




























end KillCoeff

/-! ## The bridge theorem -/

section Bridge


































end Bridge

end LiFull

namespace Li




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






















end FullOn







section RestrictFin

variable {N : ℕ}



















end RestrictFin

/-! ## Coefficient preservation for a general restriction `Fin m ↪ Fin n` -/

section KillMN

variable {m n : ℕ} (hmn : m ≤ n)

















































end KillMN

/-! ## The coefficient is independent of `N ≥ 31` -/

section BridgeFin

variable {N : ℕ}




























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






























































/-! ## The union-find representation invariant -/











































































































































































































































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




























/-! ## The eight good triples and the finite classification -/













/-! ## Walks staying inside a vertex set -/



















/-! ## The three-block of a `(3, 2^14)`-partition -/

























/-! ## Building a partition from a connected triple and a matching -/










/-! ## The bijection and the count -/




























section ClassicalDecidable

attribute [local instance] Classical.propDecidable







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





























theorem active_zero : active 0 = Finset.univ := by decide



theorem active_thirty : active 30 = {0} := by decide



set_option maxRecDepth 100000 in
/-- All leaf hypotheses concern the actual graph and the actual remaining vertices. -/
theorem leaf_conditions : ∀ i : Fin 30,
    leaf i.val ∈ active i.val ∧ parent i.val ∈ active i.val ∧
    Li.T.Adj (leaf i.val) (parent i.val) ∧
    (∀ v ∈ active i.val, Li.T.Adj (leaf i.val) v → v = parent i.val) ∧
    active (i.val + 1) = (active i.val).erase (leaf i.val) := by
  decide



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem parent_weights_00 (j : Fin 5) :
    stageWeights 0 j (parent 0) = colorWeights j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leaf_weights_00 (j : Fin 5) :
    stageWeights 0 j (leaf 0) = colorWeights j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem parent_weights_01 (j : Fin 5) :
    stageWeights 1 j (parent 1) = colorWeights j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leaf_weights_01 (j : Fin 5) :
    stageWeights 1 j (leaf 1) = nextWeights 0 j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem parent_weights_02 (j : Fin 5) :
    stageWeights 2 j (parent 2) = colorWeights j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leaf_weights_02 (j : Fin 5) :
    stageWeights 2 j (leaf 2) = nextWeights 1 j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem parent_weights_03 (j : Fin 5) :
    stageWeights 3 j (parent 3) = colorWeights j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leaf_weights_03 (j : Fin 5) :
    stageWeights 3 j (leaf 3) = nextWeights 2 j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem parent_weights_04 (j : Fin 5) :
    stageWeights 4 j (parent 4) = colorWeights j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leaf_weights_04 (j : Fin 5) :
    stageWeights 4 j (leaf 4) = nextWeights 3 j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem parent_weights_05 (j : Fin 5) :
    stageWeights 5 j (parent 5) = colorWeights j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leaf_weights_05 (j : Fin 5) :
    stageWeights 5 j (leaf 5) = nextWeights 4 j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem parent_weights_06 (j : Fin 5) :
    stageWeights 6 j (parent 6) = colorWeights j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leaf_weights_06 (j : Fin 5) :
    stageWeights 6 j (leaf 6) = nextWeights 5 j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem parent_weights_07 (j : Fin 5) :
    stageWeights 7 j (parent 7) = colorWeights j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leaf_weights_07 (j : Fin 5) :
    stageWeights 7 j (leaf 7) = nextWeights 6 j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem parent_weights_08 (j : Fin 5) :
    stageWeights 8 j (parent 8) = colorWeights j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leaf_weights_08 (j : Fin 5) :
    stageWeights 8 j (leaf 8) = nextWeights 7 j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem parent_weights_09 (j : Fin 5) :
    stageWeights 9 j (parent 9) = colorWeights j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leaf_weights_09 (j : Fin 5) :
    stageWeights 9 j (leaf 9) = nextWeights 8 j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem parent_weights_10 (j : Fin 5) :
    stageWeights 10 j (parent 10) = colorWeights j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leaf_weights_10 (j : Fin 5) :
    stageWeights 10 j (leaf 10) = nextWeights 9 j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem parent_weights_11 (j : Fin 5) :
    stageWeights 11 j (parent 11) = colorWeights j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leaf_weights_11 (j : Fin 5) :
    stageWeights 11 j (leaf 11) = nextWeights 10 j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem parent_weights_12 (j : Fin 5) :
    stageWeights 12 j (parent 12) = colorWeights j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leaf_weights_12 (j : Fin 5) :
    stageWeights 12 j (leaf 12) = nextWeights 11 j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem parent_weights_13 (j : Fin 5) :
    stageWeights 13 j (parent 13) = colorWeights j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leaf_weights_13 (j : Fin 5) :
    stageWeights 13 j (leaf 13) = nextWeights 12 j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem parent_weights_14 (j : Fin 5) :
    stageWeights 14 j (parent 14) = colorWeights j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leaf_weights_14 (j : Fin 5) :
    stageWeights 14 j (leaf 14) = nextWeights 13 j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem parent_weights_15 (j : Fin 5) :
    stageWeights 15 j (parent 15) = colorWeights j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leaf_weights_15 (j : Fin 5) :
    stageWeights 15 j (leaf 15) = colorWeights j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem parent_weights_16 (j : Fin 5) :
    stageWeights 16 j (parent 16) = colorWeights j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leaf_weights_16 (j : Fin 5) :
    stageWeights 16 j (leaf 16) = nextWeights 15 j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem parent_weights_17 (j : Fin 5) :
    stageWeights 17 j (parent 17) = colorWeights j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leaf_weights_17 (j : Fin 5) :
    stageWeights 17 j (leaf 17) = nextWeights 16 j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem parent_weights_18 (j : Fin 5) :
    stageWeights 18 j (parent 18) = colorWeights j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leaf_weights_18 (j : Fin 5) :
    stageWeights 18 j (leaf 18) = nextWeights 17 j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem parent_weights_19 (j : Fin 5) :
    stageWeights 19 j (parent 19) = colorWeights j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leaf_weights_19 (j : Fin 5) :
    stageWeights 19 j (leaf 19) = nextWeights 18 j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem parent_weights_20 (j : Fin 5) :
    stageWeights 20 j (parent 20) = colorWeights j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leaf_weights_20 (j : Fin 5) :
    stageWeights 20 j (leaf 20) = nextWeights 19 j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem parent_weights_21 (j : Fin 5) :
    stageWeights 21 j (parent 21) = nextWeights 20 j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leaf_weights_21 (j : Fin 5) :
    stageWeights 21 j (leaf 21) = colorWeights j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem parent_weights_22 (j : Fin 5) :
    stageWeights 22 j (parent 22) = colorWeights j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leaf_weights_22 (j : Fin 5) :
    stageWeights 22 j (leaf 22) = nextWeights 21 j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem parent_weights_23 (j : Fin 5) :
    stageWeights 23 j (parent 23) = colorWeights j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leaf_weights_23 (j : Fin 5) :
    stageWeights 23 j (leaf 23) = nextWeights 22 j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem parent_weights_24 (j : Fin 5) :
    stageWeights 24 j (parent 24) = colorWeights j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leaf_weights_24 (j : Fin 5) :
    stageWeights 24 j (leaf 24) = nextWeights 23 j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem parent_weights_25 (j : Fin 5) :
    stageWeights 25 j (parent 25) = colorWeights j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leaf_weights_25 (j : Fin 5) :
    stageWeights 25 j (leaf 25) = nextWeights 24 j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem parent_weights_26 (j : Fin 5) :
    stageWeights 26 j (parent 26) = nextWeights 14 j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leaf_weights_26 (j : Fin 5) :
    stageWeights 26 j (leaf 26) = nextWeights 25 j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem parent_weights_27 (j : Fin 5) :
    stageWeights 27 j (parent 27) = colorWeights j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leaf_weights_27 (j : Fin 5) :
    stageWeights 27 j (leaf 27) = colorWeights j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem parent_weights_28 (j : Fin 5) :
    stageWeights 28 j (parent 28) = nextWeights 26 j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leaf_weights_28 (j : Fin 5) :
    stageWeights 28 j (leaf 28) = nextWeights 27 j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem parent_weights_29 (j : Fin 5) :
    stageWeights 29 j (parent 29) = nextWeights 28 j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem leaf_weights_29 (j : Fin 5) :
    stageWeights 29 j (leaf 29) = colorWeights j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_correct_step_00 : ∀ (j : Fin 5) (c : Fin 3),
    nextWeights 0 j c =
      stageWeights 0 j (parent 0) c *
        ((∑ d : Fin 3, stageWeights 0 j (leaf 0) d) -
          stageWeights 0 j (leaf 0) c) := by
  intro j c
  simp only [parent_weights_00, leaf_weights_00]
  fin_cases j <;> fin_cases c <;>
    norm_num [nextWeights, updateTable, colorWeights, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_correct_step_01 : ∀ (j : Fin 5) (c : Fin 3),
    nextWeights 1 j c =
      stageWeights 1 j (parent 1) c *
        ((∑ d : Fin 3, stageWeights 1 j (leaf 1) d) -
          stageWeights 1 j (leaf 1) c) := by
  intro j c
  simp only [parent_weights_01, leaf_weights_01]
  fin_cases j <;> fin_cases c <;>
    norm_num [nextWeights, updateTable, colorWeights, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_correct_step_02 : ∀ (j : Fin 5) (c : Fin 3),
    nextWeights 2 j c =
      stageWeights 2 j (parent 2) c *
        ((∑ d : Fin 3, stageWeights 2 j (leaf 2) d) -
          stageWeights 2 j (leaf 2) c) := by
  intro j c
  simp only [parent_weights_02, leaf_weights_02]
  fin_cases j <;> fin_cases c <;>
    norm_num [nextWeights, updateTable, colorWeights, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_correct_step_03 : ∀ (j : Fin 5) (c : Fin 3),
    nextWeights 3 j c =
      stageWeights 3 j (parent 3) c *
        ((∑ d : Fin 3, stageWeights 3 j (leaf 3) d) -
          stageWeights 3 j (leaf 3) c) := by
  intro j c
  simp only [parent_weights_03, leaf_weights_03]
  fin_cases j <;> fin_cases c <;>
    norm_num [nextWeights, updateTable, colorWeights, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_correct_step_04 : ∀ (j : Fin 5) (c : Fin 3),
    nextWeights 4 j c =
      stageWeights 4 j (parent 4) c *
        ((∑ d : Fin 3, stageWeights 4 j (leaf 4) d) -
          stageWeights 4 j (leaf 4) c) := by
  intro j c
  simp only [parent_weights_04, leaf_weights_04]
  fin_cases j <;> fin_cases c <;>
    norm_num [nextWeights, updateTable, colorWeights, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_correct_step_05 : ∀ (j : Fin 5) (c : Fin 3),
    nextWeights 5 j c =
      stageWeights 5 j (parent 5) c *
        ((∑ d : Fin 3, stageWeights 5 j (leaf 5) d) -
          stageWeights 5 j (leaf 5) c) := by
  intro j c
  simp only [parent_weights_05, leaf_weights_05]
  fin_cases j <;> fin_cases c <;>
    norm_num [nextWeights, updateTable, colorWeights, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_correct_step_06 : ∀ (j : Fin 5) (c : Fin 3),
    nextWeights 6 j c =
      stageWeights 6 j (parent 6) c *
        ((∑ d : Fin 3, stageWeights 6 j (leaf 6) d) -
          stageWeights 6 j (leaf 6) c) := by
  intro j c
  simp only [parent_weights_06, leaf_weights_06]
  fin_cases j <;> fin_cases c <;>
    norm_num [nextWeights, updateTable, colorWeights, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_correct_step_07 : ∀ (j : Fin 5) (c : Fin 3),
    nextWeights 7 j c =
      stageWeights 7 j (parent 7) c *
        ((∑ d : Fin 3, stageWeights 7 j (leaf 7) d) -
          stageWeights 7 j (leaf 7) c) := by
  intro j c
  simp only [parent_weights_07, leaf_weights_07]
  fin_cases j <;> fin_cases c <;>
    norm_num [nextWeights, updateTable, colorWeights, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_correct_step_08 : ∀ (j : Fin 5) (c : Fin 3),
    nextWeights 8 j c =
      stageWeights 8 j (parent 8) c *
        ((∑ d : Fin 3, stageWeights 8 j (leaf 8) d) -
          stageWeights 8 j (leaf 8) c) := by
  intro j c
  simp only [parent_weights_08, leaf_weights_08]
  fin_cases j <;> fin_cases c <;>
    norm_num [nextWeights, updateTable, colorWeights, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_correct_step_09 : ∀ (j : Fin 5) (c : Fin 3),
    nextWeights 9 j c =
      stageWeights 9 j (parent 9) c *
        ((∑ d : Fin 3, stageWeights 9 j (leaf 9) d) -
          stageWeights 9 j (leaf 9) c) := by
  intro j c
  simp only [parent_weights_09, leaf_weights_09]
  fin_cases j <;> fin_cases c <;>
    norm_num [nextWeights, updateTable, colorWeights, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_correct_step_10 : ∀ (j : Fin 5) (c : Fin 3),
    nextWeights 10 j c =
      stageWeights 10 j (parent 10) c *
        ((∑ d : Fin 3, stageWeights 10 j (leaf 10) d) -
          stageWeights 10 j (leaf 10) c) := by
  intro j c
  simp only [parent_weights_10, leaf_weights_10]
  fin_cases j <;> fin_cases c <;>
    norm_num [nextWeights, updateTable, colorWeights, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_correct_step_11 : ∀ (j : Fin 5) (c : Fin 3),
    nextWeights 11 j c =
      stageWeights 11 j (parent 11) c *
        ((∑ d : Fin 3, stageWeights 11 j (leaf 11) d) -
          stageWeights 11 j (leaf 11) c) := by
  intro j c
  simp only [parent_weights_11, leaf_weights_11]
  fin_cases j <;> fin_cases c <;>
    norm_num [nextWeights, updateTable, colorWeights, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_correct_step_12 : ∀ (j : Fin 5) (c : Fin 3),
    nextWeights 12 j c =
      stageWeights 12 j (parent 12) c *
        ((∑ d : Fin 3, stageWeights 12 j (leaf 12) d) -
          stageWeights 12 j (leaf 12) c) := by
  intro j c
  simp only [parent_weights_12, leaf_weights_12]
  fin_cases j <;> fin_cases c <;>
    norm_num [nextWeights, updateTable, colorWeights, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_correct_step_13 : ∀ (j : Fin 5) (c : Fin 3),
    nextWeights 13 j c =
      stageWeights 13 j (parent 13) c *
        ((∑ d : Fin 3, stageWeights 13 j (leaf 13) d) -
          stageWeights 13 j (leaf 13) c) := by
  intro j c
  simp only [parent_weights_13, leaf_weights_13]
  fin_cases j <;> fin_cases c <;>
    norm_num [nextWeights, updateTable, colorWeights, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_correct_step_14 : ∀ (j : Fin 5) (c : Fin 3),
    nextWeights 14 j c =
      stageWeights 14 j (parent 14) c *
        ((∑ d : Fin 3, stageWeights 14 j (leaf 14) d) -
          stageWeights 14 j (leaf 14) c) := by
  intro j c
  simp only [parent_weights_14, leaf_weights_14]
  fin_cases j <;> fin_cases c <;>
    norm_num [nextWeights, updateTable, colorWeights, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_correct_step_15 : ∀ (j : Fin 5) (c : Fin 3),
    nextWeights 15 j c =
      stageWeights 15 j (parent 15) c *
        ((∑ d : Fin 3, stageWeights 15 j (leaf 15) d) -
          stageWeights 15 j (leaf 15) c) := by
  intro j c
  simp only [parent_weights_15, leaf_weights_15]
  fin_cases j <;> fin_cases c <;>
    norm_num [nextWeights, updateTable, colorWeights, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_correct_step_16 : ∀ (j : Fin 5) (c : Fin 3),
    nextWeights 16 j c =
      stageWeights 16 j (parent 16) c *
        ((∑ d : Fin 3, stageWeights 16 j (leaf 16) d) -
          stageWeights 16 j (leaf 16) c) := by
  intro j c
  simp only [parent_weights_16, leaf_weights_16]
  fin_cases j <;> fin_cases c <;>
    norm_num [nextWeights, updateTable, colorWeights, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_correct_step_17 : ∀ (j : Fin 5) (c : Fin 3),
    nextWeights 17 j c =
      stageWeights 17 j (parent 17) c *
        ((∑ d : Fin 3, stageWeights 17 j (leaf 17) d) -
          stageWeights 17 j (leaf 17) c) := by
  intro j c
  simp only [parent_weights_17, leaf_weights_17]
  fin_cases j <;> fin_cases c <;>
    norm_num [nextWeights, updateTable, colorWeights, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_correct_step_18 : ∀ (j : Fin 5) (c : Fin 3),
    nextWeights 18 j c =
      stageWeights 18 j (parent 18) c *
        ((∑ d : Fin 3, stageWeights 18 j (leaf 18) d) -
          stageWeights 18 j (leaf 18) c) := by
  intro j c
  simp only [parent_weights_18, leaf_weights_18]
  fin_cases j <;> fin_cases c <;>
    norm_num [nextWeights, updateTable, colorWeights, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_correct_step_19 : ∀ (j : Fin 5) (c : Fin 3),
    nextWeights 19 j c =
      stageWeights 19 j (parent 19) c *
        ((∑ d : Fin 3, stageWeights 19 j (leaf 19) d) -
          stageWeights 19 j (leaf 19) c) := by
  intro j c
  simp only [parent_weights_19, leaf_weights_19]
  fin_cases j <;> fin_cases c <;>
    norm_num [nextWeights, updateTable, colorWeights, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_correct_step_20 : ∀ (j : Fin 5) (c : Fin 3),
    nextWeights 20 j c =
      stageWeights 20 j (parent 20) c *
        ((∑ d : Fin 3, stageWeights 20 j (leaf 20) d) -
          stageWeights 20 j (leaf 20) c) := by
  intro j c
  simp only [parent_weights_20, leaf_weights_20]
  fin_cases j <;> fin_cases c <;>
    norm_num [nextWeights, updateTable, colorWeights, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_correct_step_21 : ∀ (j : Fin 5) (c : Fin 3),
    nextWeights 21 j c =
      stageWeights 21 j (parent 21) c *
        ((∑ d : Fin 3, stageWeights 21 j (leaf 21) d) -
          stageWeights 21 j (leaf 21) c) := by
  intro j c
  simp only [parent_weights_21, leaf_weights_21]
  fin_cases j <;> fin_cases c <;>
    norm_num [nextWeights, updateTable, colorWeights, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_correct_step_22 : ∀ (j : Fin 5) (c : Fin 3),
    nextWeights 22 j c =
      stageWeights 22 j (parent 22) c *
        ((∑ d : Fin 3, stageWeights 22 j (leaf 22) d) -
          stageWeights 22 j (leaf 22) c) := by
  intro j c
  simp only [parent_weights_22, leaf_weights_22]
  fin_cases j <;> fin_cases c <;>
    norm_num [nextWeights, updateTable, colorWeights, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_correct_step_23 : ∀ (j : Fin 5) (c : Fin 3),
    nextWeights 23 j c =
      stageWeights 23 j (parent 23) c *
        ((∑ d : Fin 3, stageWeights 23 j (leaf 23) d) -
          stageWeights 23 j (leaf 23) c) := by
  intro j c
  simp only [parent_weights_23, leaf_weights_23]
  fin_cases j <;> fin_cases c <;>
    norm_num [nextWeights, updateTable, colorWeights, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_correct_step_24 : ∀ (j : Fin 5) (c : Fin 3),
    nextWeights 24 j c =
      stageWeights 24 j (parent 24) c *
        ((∑ d : Fin 3, stageWeights 24 j (leaf 24) d) -
          stageWeights 24 j (leaf 24) c) := by
  intro j c
  simp only [parent_weights_24, leaf_weights_24]
  fin_cases j <;> fin_cases c <;>
    norm_num [nextWeights, updateTable, colorWeights, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_correct_step_25 : ∀ (j : Fin 5) (c : Fin 3),
    nextWeights 25 j c =
      stageWeights 25 j (parent 25) c *
        ((∑ d : Fin 3, stageWeights 25 j (leaf 25) d) -
          stageWeights 25 j (leaf 25) c) := by
  intro j c
  simp only [parent_weights_25, leaf_weights_25]
  fin_cases j <;> fin_cases c <;>
    norm_num [nextWeights, updateTable, colorWeights, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_correct_step_26 : ∀ (j : Fin 5) (c : Fin 3),
    nextWeights 26 j c =
      stageWeights 26 j (parent 26) c *
        ((∑ d : Fin 3, stageWeights 26 j (leaf 26) d) -
          stageWeights 26 j (leaf 26) c) := by
  intro j c
  simp only [parent_weights_26, leaf_weights_26]
  fin_cases j <;> fin_cases c <;>
    norm_num [nextWeights, updateTable, colorWeights, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_correct_step_27 : ∀ (j : Fin 5) (c : Fin 3),
    nextWeights 27 j c =
      stageWeights 27 j (parent 27) c *
        ((∑ d : Fin 3, stageWeights 27 j (leaf 27) d) -
          stageWeights 27 j (leaf 27) c) := by
  intro j c
  simp only [parent_weights_27, leaf_weights_27]
  fin_cases j <;> fin_cases c <;>
    norm_num [nextWeights, updateTable, colorWeights, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_correct_step_28 : ∀ (j : Fin 5) (c : Fin 3),
    nextWeights 28 j c =
      stageWeights 28 j (parent 28) c *
        ((∑ d : Fin 3, stageWeights 28 j (leaf 28) d) -
          stageWeights 28 j (leaf 28) c) := by
  intro j c
  simp only [parent_weights_28, leaf_weights_28]
  fin_cases j <;> fin_cases c <;>
    norm_num [nextWeights, updateTable, colorWeights, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem table_correct_step_29 : ∀ (j : Fin 5) (c : Fin 3),
    nextWeights 29 j c =
      stageWeights 29 j (parent 29) c *
        ((∑ d : Fin 3, stageWeights 29 j (leaf 29) d) -
          stageWeights 29 j (leaf 29) c) := by
  intro j c
  simp only [parent_weights_29, leaf_weights_29]
  fin_cases j <;> fin_cases c <;>
    norm_num [nextWeights, updateTable, colorWeights, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Every numerical update is the exact three-colour leaf recurrence. -/
theorem table_correct : ∀ (i : Fin 30) (j : Fin 5) (c : Fin 3),
    nextWeights i.val j c =
      stageWeights i.val j (parent i.val) c *
        ((∑ d : Fin 3, stageWeights i.val j (leaf i.val) d) -
          stageWeights i.val j (leaf i.val) c) := by
  intro i
  fin_cases i
  · exact table_correct_step_00
  · exact table_correct_step_01
  · exact table_correct_step_02
  · exact table_correct_step_03
  · exact table_correct_step_04
  · exact table_correct_step_05
  · exact table_correct_step_06
  · exact table_correct_step_07
  · exact table_correct_step_08
  · exact table_correct_step_09
  · exact table_correct_step_10
  · exact table_correct_step_11
  · exact table_correct_step_12
  · exact table_correct_step_13
  · exact table_correct_step_14
  · exact table_correct_step_15
  · exact table_correct_step_16
  · exact table_correct_step_17
  · exact table_correct_step_18
  · exact table_correct_step_19
  · exact table_correct_step_20
  · exact table_correct_step_21
  · exact table_correct_step_22
  · exact table_correct_step_23
  · exact table_correct_step_24
  · exact table_correct_step_25
  · exact table_correct_step_26
  · exact table_correct_step_27
  · exact table_correct_step_28
  · exact table_correct_step_29



/-- The checked table gives the actual weight update used by leaf elimination. -/
theorem stageWeights_succ (i : ℕ) (hi : i < 30) (j : Fin 5) :
    Function.update (stageWeights i j) (parent i)
      (fun c => stageWeights i j (parent i) c *
        ((∑ d : Fin 3, stageWeights i j (leaf i) d) - stageWeights i j (leaf i) c)) =
      stageWeights (i + 1) j := by
  change Function.update (stageWeights i j) (parent i) _ =
    Function.update (stageWeights i j) (parent i) (nextWeights i j)
  congr 1
  funext c
  exact (table_correct ⟨i, hi⟩ j c).symm



/-- Joining the thirty genuine leaf eliminations. -/
theorem partFun_reduction (j : Fin 5) (n : ℕ) (hn : n ≤ 30) :
    LiElim.partFunOn Li.T (active 0) (stageWeights 0 j) =
      LiElim.partFunOn Li.T (active n) (stageWeights n j) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hlt : n < 30 := by omega
    rcases leaf_conditions ⟨n, hlt⟩ with ⟨hl, hp, ha, hleaf, hactive⟩
    calc
      _ = LiElim.partFunOn Li.T (active n) (stageWeights n j) := ih (by omega)
      _ = LiElim.partFunOn Li.T ((active n).erase (leaf n))
          (Function.update (stageWeights n j) (parent n)
            (fun c => stageWeights n j (parent n) c *
              ((∑ d : Fin 3, stageWeights n j (leaf n) d) -
                stageWeights n j (leaf n) c))) :=
        LiElim.partFunOn_erase Li.T (active n) (leaf n) (parent n) hl hp ha hleaf
          (stageWeights n j)
      _ = LiElim.partFunOn Li.T (active (n + 1)) (stageWeights (n + 1) j) := by
        rw [stageWeights_succ n hlt j, ← hactive]



/-- Singleton evaluation; the proof follows `LiCompute.partFunOn_zero`
from aadrianvv's PR #35, here over the rationals. -/
lemma partFunOn_zero (w : Fin 31 → Fin 3 → ℚ) :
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



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem root_weights (j : Fin 5) :
    stageWeights 30 j 0 = nextWeights 29 j := by
  rfl



set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- The five final root sums. -/
theorem root_values : ∀ j : Fin 5,
    stageWeights 30 j 0 0 + stageWeights 30 j 0 1 + stageWeights 30 j 0 2 = values j := by
  intro j
  simp only [root_weights]
  fin_cases j <;> norm_num [nextWeights, updateTable, values, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons]



/-- The full partition functions, obtained from the proved elimination chain. -/
theorem partFun_values (j : Fin 5) :
    LiElim.partFunOn Li.T Finset.univ (fun _ => colorWeights j) = values j := by
  have h := partFun_reduction j 30 (by decide)
  rw [active_zero, active_thirty, partFunOn_zero] at h
  change LiElim.partFunOn Li.T Finset.univ (fun _ => colorWeights j) = _ at h
  exact h.trans (root_values j)



/-- Exact evaluation of the actual three-variable chromatic polynomial. -/
theorem eval_chromPoly (j : Fin 5) :
    MvPolynomial.aeval (colorWeights j) (Li.chromPoly Li.T) = values j := by
  have hbridge : MvPolynomial.aeval (colorWeights j) (Li.chromPoly Li.T) =
      LiElim.partFunOn Li.T Finset.univ (fun _ => colorWeights j) := by
    rw [Li.aeval_chromPoly, Finset.sum_filter, ← LiBridge.partFunOn_univ]
  exact hbridge.trans (partFun_values j)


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




















theorem index_injective : Function.Injective index := by
  intro i j h
  have hfirst : (powers i).1 = (powers j).1 := by
    simpa [index] using congrArg (fun d : Fin 3 →₀ ℕ => d 1) h
  fin_cases i <;> fin_cases j <;> simp_all [powers]



theorem index_of_weight (d : Fin 3 →₀ ℕ)
    (hd : Finsupp.weight (fun i : Fin 3 => i.val + 1) d = 31) (h0 : d 0 = 0) :
    ∃ i : Fin 5, d = index i := by
  have hw : d 0 + 2 * d 1 + 3 * d 2 = 31 := by
    simpa [Finsupp.weight_eq_sum, Fin.sum_univ_three, mul_comm, mul_left_comm,
      mul_assoc] using hd
  have hcases :
      (d 1 = 14 ∧ d 2 = 1) ∨ (d 1 = 11 ∧ d 2 = 3) ∨
      (d 1 = 8 ∧ d 2 = 5) ∨ (d 1 = 5 ∧ d 2 = 7) ∨ (d 1 = 2 ∧ d 2 = 9) := by
    omega
  rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨0, ?_⟩
    ext j
    fin_cases j <;> simp [index, exponent, powers, h0, h1, h2]
  · refine ⟨1, ?_⟩
    ext j
    fin_cases j <;> simp [index, exponent, powers, h0, h1, h2]
  · refine ⟨2, ?_⟩
    ext j
    fin_cases j <;> simp [index, exponent, powers, h0, h1, h2]
  · refine ⟨3, ?_⟩
    ext j
    fin_cases j <;> simp [index, exponent, powers, h0, h1, h2]
  · refine ⟨4, ?_⟩
    ext j
    fin_cases j <;> simp [index, exponent, powers, h0, h1, h2]


section Evaluation

variable {R : Type*} [CommRing R] [Algebra ℚ R]


theorem aeval_monomial_zero_first (d : Fin 3 →₀ ℕ) (q : ℚ) (s t : R) :
    MvPolynomial.aeval ![0, s, t] (MvPolynomial.monomial d q) =
      algebraMap ℚ R q * (0 ^ d 0 * s ^ d 1 * t ^ d 2) := by
  rw [MvPolynomial.aeval_monomial]
  have hp : (d.prod fun i k => (![0, s, t] : Fin 3 → R) i ^ k) =
      ∏ i : Fin 3, (![0, s, t] : Fin 3 → R) i ^ d i := by
    rw [Finsupp.prod_of_support_subset d (Finset.subset_univ _)
      (fun i k => (![0, s, t] : Fin 3 → R) i ^ k) (by intro i _; simp)]
  rw [hp, Fin.prod_univ_three]
  rfl



theorem aeval_monomial_index (i : Fin 5) (q : ℚ) (s t : R) :
    MvPolynomial.aeval ![0, s, t] (MvPolynomial.monomial (index i) q) =
      algebraMap ℚ R q * s ^ (powers i).1 * t ^ (powers i).2 := by
  rw [aeval_monomial_zero_first]
  simp [index, mul_assoc]



theorem aeval_monomial_of_weight (d : Fin 3 →₀ ℕ)
    (hd : Finsupp.weight (fun i : Fin 3 => i.val + 1) d = 31)
    (q : ℚ) (s t : R) :
    MvPolynomial.aeval ![0, s, t] (MvPolynomial.monomial d q) =
      ∑ i : Fin 5, if d = index i then
        algebraMap ℚ R q * s ^ (powers i).1 * t ^ (powers i).2 else 0 := by
  classical
  by_cases h0 : d 0 = 0
  · obtain ⟨i, rfl⟩ := index_of_weight d hd h0
    rw [aeval_monomial_index, Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      exact if_neg (fun h => hji (index_injective h.symm))
    · simp
  · rw [aeval_monomial_zero_first, zero_pow h0]
    simp only [zero_mul, mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro i _
    apply if_neg
    intro h
    apply h0
    rw [h]
    simp [index]



/-- The entire weighted-degree31 specialization has only five possible terms. -/
theorem aeval_eq_five_terms (p : MvPolynomial (Fin 3) ℚ)
    (hp : MvPolynomial.IsWeightedHomogeneous (fun i : Fin 3 => i.val + 1) p 31)
    (s t : R) :
    MvPolynomial.aeval ![0, s, t] p =
      ∑ i : Fin 5, algebraMap ℚ R (p.coeff (index i)) *
        s ^ (powers i).1 * t ^ (powers i).2 := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [map_sum]
  have hterms : ∀ d ∈ p.support,
      MvPolynomial.aeval ![0, s, t] (MvPolynomial.monomial d (p.coeff d)) =
        ∑ i : Fin 5, if d = index i then
          algebraMap ℚ R (p.coeff d) * s ^ (powers i).1 * t ^ (powers i).2 else 0 := by
    intro d hd
    exact aeval_monomial_of_weight d (hp (Finsupp.mem_support_iff.mp hd)) (p.coeff d) s t
  rw [Finset.sum_congr rfl hterms, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single (index i)]
  · simp
  · intro d _ hdi
    exact if_neg hdi
  · intro hi
    rw [MvPolynomial.notMem_support_iff.mp hi]
    simp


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


























theorem denominators_pos (i : Fin 5) : 0 < denominators i := by
  fin_cases i <;> norm_num [denominators]



/-- The integer-scaled inverse really inverts the five evaluation columns. -/
theorem matrix_identity (i k : Fin 5) :
    (∑ j : Fin 5, numerators i j *
      (elementaryTwo j ^ powersTwo k * elementaryThree j ^ powersThree k)) =
      if k = i then denominators i else 0 := by
  fin_cases i <;> fin_cases k <;>
    norm_num [numerators, denominators, elementaryTwo, elementaryThree,
      powersTwo, powersThree, Fin.sum_univ_succ]



/-- Exact recovery of any of the five elementary coefficients from the five
evaluations. The exhaustive five-term expansion is supplied by
`LiCoefficientExtraction.aeval_eq_five_terms`. -/
theorem scaled_coefficient (p : MvPolynomial (Fin 3) ℚ)
    (hp : MvPolynomial.IsWeightedHomogeneous LiWeighted.wt p 31) (i : Fin 5) :
    denominators i * p.coeff (exponents i) =
      ∑ j : Fin 5, numerators i j * MvPolynomial.aeval (elementaryWeights j) p := by
  have hindex (k : Fin 5) : LiCoefficientExtraction.index k = exponents k := by
    fin_cases k <;> rfl
  have hpowersTwo (k : Fin 5) : (LiCoefficientExtraction.powers k).1 = powersTwo k := by
    fin_cases k <;> rfl
  have hpowersThree (k : Fin 5) : (LiCoefficientExtraction.powers k).2 = powersThree k := by
    fin_cases k <;> rfl
  have heval (j : Fin 5) :
      MvPolynomial.aeval (elementaryWeights j) p =
        ∑ k : Fin 5, p.coeff (exponents k) *
          (elementaryTwo j ^ powersTwo k * elementaryThree j ^ powersThree k) := by
    simpa [hindex, hpowersTwo, hpowersThree, elementaryWeights, mul_assoc] using
      (LiCoefficientExtraction.aeval_eq_five_terms p hp (elementaryTwo j) (elementaryThree j))
  have hfactor (k : Fin 5) :
      (∑ j : Fin 5, numerators i j * (p.coeff (exponents k) *
        (elementaryTwo j ^ powersTwo k * elementaryThree j ^ powersThree k))) =
      p.coeff (exponents k) * ∑ j : Fin 5, numerators i j *
        (elementaryTwo j ^ powersTwo k * elementaryThree j ^ powersThree k) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  symm
  simp_rw [heval, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [hfactor, matrix_identity]
  simp [mul_comm]



private theorem elementary_eval_three (a b c : ℚ) (i : Fin 3) :
    MvPolynomial.aeval (![a, b, c] : Fin 3 → ℚ)
      (MvPolynomial.esymm (Fin 3) ℚ (i.val + 1)) =
      (![a + b + c, a * b + a * c + b * c, a * b * c] : Fin 3 → ℚ) i := by
  fin_cases i
  · rw [MvPolynomial.esymm_one]
    simp [Fin.sum_univ_three]
  · rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, Finset.esymm_map_val]
    rw [show Finset.powersetCard 2 (Finset.univ : Finset (Fin 3)) =
        ({{0, 1}, {0, 2}, {1, 2}} : Finset (Finset (Fin 3))) by decide]
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    simp [Finset.prod_insert, Finset.prod_singleton, add_assoc]
  · rw [MvPolynomial.aeval_esymm_eq_multiset_esymm, Finset.esymm_map_val]
    rw [show Finset.powersetCard 3 (Finset.univ : Finset (Fin 3)) =
        ({Finset.univ} : Finset (Finset (Fin 3))) by decide]
    simp [Fin.prod_univ_three]



/-- The elementary-coordinate evaluations correspond to the five stated
colour evaluations. -/
theorem elementary_eval (j : Fin 5) (i : Fin 3) :
    MvPolynomial.aeval (![1, (j.val + 1 : ℚ), -(j.val + 2 : ℚ)] : Fin 3 → ℚ)
      (MvPolynomial.esymm (Fin 3) ℚ (i.val + 1)) = elementaryWeights j i := by
  rw [elementary_eval_three]
  fin_cases j <;> fin_cases i <;>
    norm_num [elementaryWeights, elementaryTwo, elementaryThree]



/-- Evaluating elementary coordinates equals evaluating the original symmetric
polynomial at the corresponding colours. -/
theorem eval_elementary_coordinates (g : MvPolynomial (Fin 3) ℚ)
    (hg : g.IsSymmetric) (j : Fin 5) :
    MvPolynomial.aeval (elementaryWeights j)
        ((MvPolynomial.esymmAlgEquiv (Fin 3) ℚ (n := 3) (by decide)).symm ⟨g, hg⟩) =
      MvPolynomial.aeval (![1, (j.val + 1 : ℚ), -(j.val + 2 : ℚ)] : Fin 3 → ℚ) g := by
  let p : MvPolynomial (Fin 3) ℚ :=
    (MvPolynomial.esymmAlgEquiv (Fin 3) ℚ (n := 3) (by decide)).symm ⟨g, hg⟩
  have hgp : MvPolynomial.aeval (fun i : Fin 3 => MvPolynomial.esymm (Fin 3) ℚ (i.val + 1))
      p = g := by
    have h := congrArg Subtype.val
      ((MvPolynomial.esymmAlgEquiv (Fin 3) ℚ (n := 3) (by decide)).apply_symm_apply ⟨g, hg⟩)
    rw [MvPolynomial.esymmAlgEquiv_apply, MvPolynomial.esymmAlgHom_apply] at h
    exact h
  change MvPolynomial.aeval (elementaryWeights j) p = _
  rw [← hgp, MvPolynomial.comp_aeval_apply]
  simp_rw [elementary_eval]



/-- Coefficient extraction directly from ordinary colour evaluations of a
symmetric homogeneous polynomial. In particular row `2` extracts `e₂⁸ e₃⁵`. -/
theorem scaled_chromatic_coefficient (g : MvPolynomial (Fin 3) ℚ)
    (hg : g.IsSymmetric) (hh : g.IsHomogeneous 31) (i : Fin 5) :
    denominators i *
        ((MvPolynomial.esymmAlgEquiv (Fin 3) ℚ (n := 3) (by decide)).symm ⟨g, hg⟩).coeff
          (exponents i) =
      ∑ j : Fin 5, numerators i j *
        MvPolynomial.aeval (![1, (j.val + 1 : ℚ), -(j.val + 2 : ℚ)] : Fin 3 → ℚ) g := by
  rw [scaled_coefficient _ (LiWeighted.weightedHomogeneous_symm g hg hh) i]
  apply Finset.sum_congr rfl
  intro j _
  rw [eval_elementary_coordinates g hg j]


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








/-- Every one of the five `e₂,e₃` coefficients follows from the exact evaluations. -/
theorem coefficient_eq_fpsol (i : Fin 5) : coefficient i = values i := by
  have h := LiInterpolation.scaled_chromatic_coefficient
    (Li.chromPoly Li.T) (Li.chromPoly_isSymmetric Li.T)
    (Li.chromPoly_isHomogeneous Li.T) i
  change LiInterpolation.denominators i * coefficient i =
    ∑ j : Fin 5, LiInterpolation.numerators i j *
      MvPolynomial.aeval (LiEvaluation.colorWeights j) (Li.chromPoly Li.T) at h
  simp_rw [LiEvaluation.eval_chromPoly] at h
  apply mul_left_cancel₀ (ne_of_gt (LiInterpolation.denominators_pos i))
  rw [h]
  fin_cases i <;>
    norm_num [values, LiInterpolation.denominators, LiInterpolation.numerators,
      LiEvaluation.values, Fin.sum_univ_succ]











end LiNegativeCoefficient

namespace Li

















end Li
end


end Prove2MeLiChromaticCoefficient.SC



theorem solution : type_of% @Prove2MeLiChromaticCoefficient.SC.LiNegativeCoefficient.coefficient_eq_fpsol := @Prove2MeLiChromaticCoefficient.SC.LiNegativeCoefficient.coefficient_eq_fpsol
