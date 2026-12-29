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
-- namespaces, sections, `open`, `variable` lines kept verbatim). The node is renamed `Prove2MeLiChromaticCoefficient.SC.LiFinal.certificate_parts_fpsol`.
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






















variable {A : Type*} [CommRing A] [Algebra ℚ A]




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











/-- The partition columns of the certificate are exactly the computable
enumeration of the integer partitions of `31`. -/
theorem certificate_parts_fpsol : certificate.map (fun r => r.1) = partsAux 31 31 := by
  decide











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



















end LiNegativeCoefficient

namespace Li

















end Li
end


end Prove2MeLiChromaticCoefficient.SC



theorem solution : type_of% @Prove2MeLiChromaticCoefficient.SC.LiFinal.certificate_parts_fpsol := @Prove2MeLiChromaticCoefficient.SC.LiFinal.certificate_parts_fpsol
