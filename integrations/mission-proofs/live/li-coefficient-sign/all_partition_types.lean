import Mathlib
import Definitions.Def_Prove2MeLiChromaticCoefficient_SC_defs
import Theorems.Thm_Prove2MeLiChromaticCoefficient_SC_LiFinal_data03_ok
import Theorems.Thm_Prove2MeLiChromaticCoefficient_SC_LiFinal_data04_ok
import Theorems.Thm_Prove2MeLiChromaticCoefficient_SC_LiFinal_data06_ok
import Theorems.Thm_Prove2MeLiChromaticCoefficient_SC_LiFinal_data07_ok
import Theorems.Thm_Prove2MeLiChromaticCoefficient_SC_LiFinal_data08_ok
import Theorems.Thm_Prove2MeLiChromaticCoefficient_SC_LiFinal_data09_ok
import Theorems.Thm_Prove2MeLiChromaticCoefficient_SC_LiFinal_data12_ok
import Theorems.Thm_Prove2MeLiChromaticCoefficient_SC_LiFinal_certificate_parts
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
-- namespaces, sections, `open`, `variable` lines kept verbatim). The node is renamed `Prove2MeLiChromaticCoefficient.SC.LiFinal.all_partition_types_fpsol`.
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











theorem rowOk_eq_true {r : Row} : rowOk r = true ↔ sizes r.2 = r.1 := by
  simp [rowOk]



/-- A checked chunk yields a witness mask for every partition occurring in it. -/
theorem chunkOk_sound {rows : List Row} (h : chunkOk rows = true) :
    ∀ r ∈ rows, sizes r.2 = r.1 := by
  unfold chunkOk at h
  intro r hr
  exact rowOk_eq_true.mp ((List.all_eq_true.mp h) r hr)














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



































theorem prefixGraph_zero (mask : Nat) :
    prefixGraph 0 (by decide) mask = ⊥ := by
  ext u v
  simp [prefixGraph]












theorem inMask_bitOf (v w : Fin 31) : InMask (bitOf v) w ↔ v = w := by
  unfold InMask bitOf
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
  constructor
  · intro h
    exact Fin.ext (of_decide_eq_true h)
  · intro h
    subst h
    simp



theorem maskSet_bitOf (v : Fin 31) : maskSet (bitOf v) = {v} := by
  ext w
  simp [maskSet, inMask_bitOf, eq_comm]



theorem inMask_or (a b : Nat) (v : Fin 31) :
    InMask (a ||| b) v ↔ InMask a v ∨ InMask b v := by
  unfold InMask
  rw [Nat.testBit_or]
  cases a.testBit v.val <;> cases b.testBit v.val <;> simp



theorem maskSet_or (a b : Nat) :
    maskSet (a ||| b) = maskSet a ∪ maskSet b := by
  ext v
  simp [maskSet, inMask_or]






/-! ## The union-find representation invariant -/

















theorem mem_compList (n : Nat) (hn : n ≤ 31) (i : Fin 31) (hi : i.val < n) :
    (bitOf i, 1) ∈ compList n := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h : i.val = n
    · have hi' : i = ⟨n, by omega⟩ := Fin.ext h
      rw [hi']
      simp [compList, bitOf]
    · have hlt : i.val < n := by omega
      have hmem := ih (by omega) hlt
      exact List.mem_cons_of_mem _ hmem



theorem mem_compList_eq {n : Nat} (hn : n ≤ 31) {c : Nat × Nat} (hc : c ∈ compList n) :
    ∃ i : Fin 31, i.val < n ∧ c = (bitOf i, 1) := by
  induction n with
  | zero => simp [compList] at hc
  | succ n ih =>
    simp only [compList, List.mem_cons] at hc
    rcases hc with rfl | hc
    · refine ⟨⟨n, by omega⟩, Nat.lt_succ_self n, ?_⟩
      rfl
    · rcases ih (by omega) hc with ⟨i, hi, rfl⟩
      exact ⟨i, by omega, rfl⟩



theorem compList_covered : Covered (compList 31) := by
  intro v
  refine ⟨(bitOf v, 1), ⟨?_, ?_⟩, ?_⟩
  · exact mem_compList 31 (by omega) v v.isLt
  · simp [maskSet_bitOf]
  · intro c hc
    rcases hc with ⟨hcmem, hv⟩
    rcases mem_compList_eq (n := 31) (by omega) hcmem with ⟨i, hi, rfl⟩
    have hiv : i = v := by
      have : v = i := by simpa [maskSet_bitOf] using hv
      exact this.symm
    subst hiv
    rfl



theorem compList_nonempty : MasksNonempty (compList 31) := by
  intro c hc
  rcases mem_compList_eq (n := 31) (by omega) hc with ⟨i, hi, rfl⟩
  exact ⟨i, by simp [maskSet_bitOf]⟩



theorem compList_sizeCorrect : SizeCorrect (compList 31) := by
  intro c hc
  rcases mem_compList_eq (n := 31) (by omega) hc with ⟨i, hi, rfl⟩
  simp [maskSet_bitOf]



theorem compList_uf (u v : Fin 31) : UF (compList 31) u v ↔ u = v := by
  constructor
  · rintro ⟨c, hc, hu, hv⟩
    rcases mem_compList_eq (n := 31) (by omega) hc with ⟨i, hi, rfl⟩
    have hiu : u = i := by simpa [maskSet_bitOf] using hu
    have hiv : v = i := by simpa [maskSet_bitOf] using hv
    exact hiu.trans hiv.symm
  · intro huv
    subst huv
    exact ⟨(bitOf u, 1), mem_compList 31 (by omega) u u.isLt,
      by simp [maskSet_bitOf], by simp [maskSet_bitOf]⟩







theorem bitOf_eq (v : Fin 31) : bitOf v = 2 ^ v.val := by
  simp [bitOf, Nat.shiftLeft_eq]



theorem land_eq_iff (m b : Nat) :
    (m &&& b) = b ↔ ∀ i, b.testBit i = true → m.testBit i = true := by
  constructor
  · intro h i hi
    have h' : (m &&& b).testBit i = b.testBit i := congrArg (fun x => x.testBit i) h
    rw [Nat.testBit_and] at h'
    rw [hi] at h'
    simpa using h'
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and]
    by_cases hi : b.testBit i = true
    · rw [hi, h i hi]; simp
    · have hif : b.testBit i = false := by simpa using hi
      rw [hif]; simp



theorem land_bitOf_iff (m : Nat) (v : Fin 31) :
    (m &&& bitOf v) = bitOf v ↔ InMask m v := by
  rw [land_eq_iff, bitOf_eq]
  constructor
  · intro h
    exact h v.val (by rw [Nat.testBit_two_pow]; simp)
  · intro h i hi
    rw [Nat.testBit_two_pow] at hi
    have hiv : v.val = i := of_decide_eq_true hi
    rw [← hiv]
    simpa [InMask] using h



theorem bitOf_ne_zero (v : Fin 31) : bitOf v ≠ 0 := by
  rw [bitOf_eq]
  exact pow_ne_zero v (by decide : (2 : Nat) ≠ 0)



theorem extract_mem {b : Nat} {comps : List (Nat × Nat)}
    (h : (extract b comps).1 ≠ (0, 0)) : (extract b comps).1 ∈ comps := by
  induction comps with
  | nil => simp at h
  | cons hd tl ih =>
    obtain ⟨m, s⟩ := hd
    by_cases hc : (m &&& b) = b
    · simp [extract, hc]
    · simp only [extract, hc, reduceIte] at h ⊢
      exact List.mem_cons_of_mem _ (ih h)



theorem extract_contains {b : Nat} {comps : List (Nat × Nat)}
    (h : (extract b comps).1 ≠ (0, 0)) :
    ((extract b comps).1).1 &&& b = b := by
  induction comps with
  | nil => simp at h
  | cons hd tl ih =>
    obtain ⟨m, s⟩ := hd
    by_cases hc : (m &&& b) = b
    · simp only [extract, hc, reduceIte]
    · simp only [extract, hc, reduceIte] at h ⊢
      exact ih h



theorem extract_rest_subset {b : Nat} {comps : List (Nat × Nat)} :
    ∀ c ∈ (extract b comps).2, c ∈ comps := by
  induction comps with
  | nil => simp
  | cons hd tl ih =>
    obtain ⟨m, s⟩ := hd
    intro c hc
    by_cases hcond : (m &&& b) = b
    · simp only [extract, hcond, reduceIte] at hc ⊢
      exact List.mem_cons_of_mem _ hc
    · simp only [extract, hcond, reduceIte] at hc ⊢
      rcases List.mem_cons.mp hc with rfl | hc
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih c hc)



theorem extract_rest_of_ne {b : Nat} {comps : List (Nat × Nat)}
    (hnd : comps.Nodup) {c : Nat × Nat} (hc : c ∈ comps)
    (hne : c ≠ (extract b comps).1) : c ∈ (extract b comps).2 := by
  induction comps with
  | nil => simp at hc
  | cons hd tl ih =>
    obtain ⟨m, s⟩ := hd
    by_cases hcond : (m &&& b) = b
    · simp only [extract, hcond, reduceIte] at hne ⊢
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact absurd rfl hne
      · exact hc
    · simp only [extract, hcond, reduceIte] at hne ⊢
      simp only [List.mem_cons] at hc
      rcases hc with rfl | hc
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih (List.nodup_cons.mp hnd).2 hc hne)




theorem covered_eq_of_common {comps : List (Nat × Nat)} (hcov : Covered comps)
    {c d : Nat × Nat} (hc : c ∈ comps) (hd : d ∈ comps) {v : Fin 31}
    (hvc : v ∈ maskSet c.1) (hvd : v ∈ maskSet d.1) : c = d := by
  obtain ⟨e, he, huniq⟩ := hcov v
  exact (huniq c ⟨hc, hvc⟩).trans (huniq d ⟨hd, hvd⟩).symm



theorem covered_disjoint {comps : List (Nat × Nat)} (hcov : Covered comps)
    {c d : Nat × Nat} (hc : c ∈ comps) (hd : d ∈ comps) (hne : c ≠ d) :
    Disjoint (maskSet c.1) (maskSet d.1) := by
  rw [Finset.disjoint_left]
  intro v hvc hvd
  exact hne (covered_eq_of_common hcov hc hd hvc hvd)




theorem extract_eq_zero_of_forall {b : Nat} {comps : List (Nat × Nat)}
    (h : ∀ c ∈ comps, ¬ ((c.1 &&& b) = b)) :
    extract b comps = ((0, 0), comps) := by
  induction comps with
  | nil => rfl
  | cons hd tl ih =>
    obtain ⟨m, s⟩ := hd
    have hh : ¬((m &&& b) = b) := h (m, s) (by simp)
    simp only [extract, hh, reduceIte]
    have ih' := ih (fun c hc => h c (List.mem_cons_of_mem _ hc))
    rw [ih']



theorem extract_ne_zero_of_mem {b : Nat} (hb : b ≠ 0) {comps : List (Nat × Nat)}
    {c : Nat × Nat} (hc : c ∈ comps) (hbit : (c.1 &&& b) = b) :
    (extract b comps).1 ≠ (0, 0) := by
  induction comps with
  | nil => simp at hc
  | cons hd tl ih =>
    obtain ⟨m, s⟩ := hd
    simp only [List.mem_cons] at hc
    by_cases hcond : (m &&& b) = b
    · simp only [extract, hcond, reduceIte]
      intro hzero
      have hmzero : m = 0 := by simpa using congrArg Prod.fst hzero
      subst hmzero
      simp at hcond
      exact hb hcond.symm
    · simp only [extract, hcond, reduceIte]
      rcases hc with rfl | hc
      · exact absurd hbit hcond
      · exact ih hc




theorem extract_perm {b : Nat} {comps : List (Nat × Nat)} (hnd : comps.Nodup)
    (hfound : (extract b comps).1 ≠ (0, 0)) :
    comps.Perm ((extract b comps).1 :: (extract b comps).2) := by
  induction comps with
  | nil => simp at hfound
  | cons hd tl ih =>
    obtain ⟨m, s⟩ := hd
    by_cases hc : (m &&& b) = b
    · simp [extract, hc]
    · simp only [extract, hc, reduceIte] at hfound ⊢
      have htl := ih (List.nodup_cons.mp hnd).2 hfound
      exact (List.Perm.cons (m, s) htl).trans (List.Perm.swap (extract b tl).1 (m, s) (extract b tl).2)



theorem covered_of_perm {comps comps' : List (Nat × Nat)} (h : comps.Perm comps') :
    Covered comps → Covered comps' := by
  intro hcov v
  obtain ⟨c, hc, huniq⟩ := hcov v
  refine ⟨c, ⟨(h.mem_iff).mp hc.1, hc.2⟩, ?_⟩
  intro d hd
  exact huniq d ⟨(h.mem_iff).mpr hd.1, hd.2⟩



theorem masksNonempty_of_perm {comps comps' : List (Nat × Nat)} (h : comps.Perm comps') :
    MasksNonempty comps → MasksNonempty comps' := by
  intro hne c hc
  exact hne c ((h.mem_iff).mpr hc)



theorem sizeCorrect_of_perm {comps comps' : List (Nat × Nat)} (h : comps.Perm comps') :
    SizeCorrect comps → SizeCorrect comps' := by
  intro hs c hc
  exact hs c ((h.mem_iff).mpr hc)



theorem uf_of_perm {comps comps' : List (Nat × Nat)} (h : comps.Perm comps') (u v : Fin 31) :
    UF comps u v ↔ UF comps' u v := by
  constructor
  · rintro ⟨c, hc, hu, hv⟩
    exact ⟨c, (h.mem_iff).mp hc, hu, hv⟩
  · rintro ⟨c, hc, hu, hv⟩
    exact ⟨c, (h.mem_iff).mpr hc, hu, hv⟩




theorem mem_maskSet_or (a b : Nat) (v : Fin 31) :
    v ∈ maskSet (a ||| b) ↔ v ∈ maskSet a ∨ v ∈ maskSet b := by
  rw [maskSet_or]
  exact Finset.mem_union



theorem card_maskSet_or (a b : Nat) (h : Disjoint (maskSet a) (maskSet b)) :
    (maskSet (a ||| b)).card = (maskSet a).card + (maskSet b).card := by
  rw [maskSet_or, Finset.card_union_of_disjoint h]




theorem merge_state {comps rest' : List (Nat × Nat)} {cu cv : Nat × Nat}
    (hperm : comps.Perm (cu :: cv :: rest'))
    (hnd : comps.Nodup)
    (hcov : Covered comps)
    (hne : MasksNonempty comps)
    (hsize : SizeCorrect comps)
    (hcu_ne : cu ≠ cv) :
    ((cu.1 ||| cv.1, cu.2 + cv.2) :: rest').Nodup ∧
      Covered ((cu.1 ||| cv.1, cu.2 + cv.2) :: rest') ∧
      MasksNonempty ((cu.1 ||| cv.1, cu.2 + cv.2) :: rest') ∧
      SizeCorrect ((cu.1 ||| cv.1, cu.2 + cv.2) :: rest') := by
  have hnd' : (cu :: cv :: rest').Nodup := (hperm.nodup_iff).mp hnd
  have hcu_mem : cu ∈ comps := (hperm.mem_iff).mpr (by simp)
  have hcv_mem : cv ∈ comps := (hperm.mem_iff).mpr (by simp)
  have hcu_not_rest : cu ∉ rest' := by
    intro h
    exact (List.nodup_cons.mp hnd').1 (by simp [h])
  have hcv_not_rest : cv ∉ rest' := by
    intro h
    exact (List.nodup_cons.mp (List.nodup_cons.mp hnd').2).1 (by simp [h])
  constructor
  · rw [List.nodup_cons]
    constructor
    · intro hmem
      have hmem_old : (cu.1 ||| cv.1, cu.2 + cv.2) ∈ comps :=
        (hperm.mem_iff).mpr (by simp [hmem])
      obtain ⟨u, hu⟩ := hne cu hcu_mem
      have hu_merged : u ∈ maskSet (cu.1 ||| cv.1) := by
        rw [mem_maskSet_or]
        exact Or.inl hu
      have heq : cu = (cu.1 ||| cv.1, cu.2 + cv.2) :=
        covered_eq_of_common hcov hcu_mem hmem_old hu hu_merged
      have : cu ∈ rest' := by
        rw [heq]
        exact hmem
      exact hcu_not_rest this
    · exact (List.nodup_cons.mp (List.nodup_cons.mp hnd').2).2
  constructor
  · intro v
    obtain ⟨c, hc, huniq⟩ := hcov v
    by_cases hccu : c = cu
    · refine ⟨(cu.1 ||| cv.1, cu.2 + cv.2), ⟨by simp, ?_⟩, ?_⟩
      · rw [mem_maskSet_or]
        exact Or.inl (by simpa [hccu] using hc.2)
      · intro d hd
        rcases List.mem_cons.mp hd.1 with rfl | hdrest
        · rfl
        · have hd_old : d ∈ comps := (hperm.mem_iff).mpr (by simp [hdrest])
          have hd_ne_cu : d ≠ cu := by
            intro h
            exact hcu_not_rest (h ▸ hdrest)
          have : d = c := huniq d ⟨hd_old, hd.2⟩
          exact absurd (this.trans hccu) hd_ne_cu
    · by_cases hccv : c = cv
      · refine ⟨(cu.1 ||| cv.1, cu.2 + cv.2), ⟨by simp, ?_⟩, ?_⟩
        · rw [mem_maskSet_or]
          exact Or.inr (by simpa [hccv] using hc.2)
        · intro d hd
          rcases List.mem_cons.mp hd.1 with rfl | hdrest
          · rfl
          · have hd_old : d ∈ comps := (hperm.mem_iff).mpr (by simp [hdrest])
            have hd_ne_cv : d ≠ cv := by
              intro h
              exact hcv_not_rest (h ▸ hdrest)
            have : d = c := huniq d ⟨hd_old, hd.2⟩
            exact absurd (this.trans hccv) hd_ne_cv
      · have hc_rest : c ∈ rest' := by
          have hc_perm : c ∈ cu :: cv :: rest' := (hperm.mem_iff).mp hc.1
          rcases List.mem_cons.mp hc_perm with rfl | hc_perm
          · exact absurd rfl hccu
          · rcases List.mem_cons.mp hc_perm with rfl | hc_perm
            · exact absurd rfl hccv
            · exact hc_perm
        refine ⟨c, ⟨by simp [hc_rest], hc.2⟩, ?_⟩
        intro d hd
        rcases List.mem_cons.mp hd.1 with rfl | hdrest
        · rw [mem_maskSet_or] at hd
          rcases hd.2 with hvcu | hvcv
          · have hcu_old : cu ∈ comps := hcu_mem
            have hthis : cu = c := huniq cu ⟨hcu_old, hvcu⟩
            exact absurd hthis.symm hccu
          · have hthis : cv = c := huniq cv ⟨hcv_mem, hvcv⟩
            exact absurd hthis.symm hccv
        · have hd_old : d ∈ comps := (hperm.mem_iff).mpr (by simp [hdrest])
          have : d = c := huniq d ⟨hd_old, hd.2⟩
          exact this
  constructor
  · intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · obtain ⟨u, hu⟩ := hne cu hcu_mem
      exact ⟨u, by rw [mem_maskSet_or]; exact Or.inl hu⟩
    · exact hne d ((hperm.mem_iff).mpr (by simp [hd]))
  · intro d hd
    rcases List.mem_cons.mp hd with rfl | hd
    · have hdisj : Disjoint (maskSet cu.1) (maskSet cv.1) :=
        covered_disjoint hcov hcu_mem hcv_mem hcu_ne
      rw [card_maskSet_or cu.1 cv.1 hdisj]
      have h1 := hsize cu hcu_mem
      have h2 := hsize cv hcv_mem
      simp only
      omega
    · exact hsize d ((hperm.mem_iff).mpr (by simp [hd]))




theorem uf_merge_state {comps rest' : List (Nat × Nat)} {cu cv : Nat × Nat}
    (hperm : comps.Perm (cu :: cv :: rest'))
    (hcov : Covered comps) {u v : Fin 31}
    (hu : u ∈ maskSet cu.1) (hv : v ∈ maskSet cv.1) (_hcu_ne : cu ≠ cv)
    (a b : Fin 31) :
    UF ((cu.1 ||| cv.1, cu.2 + cv.2) :: rest') a b ↔
      UF comps a b ∨ (UF comps a u ∧ UF comps v b) ∨
        (UF comps a v ∧ UF comps u b) := by
  have hcu_mem : cu ∈ comps := (hperm.mem_iff).mpr (by simp)
  have hcv_mem : cv ∈ comps := (hperm.mem_iff).mpr (by simp)
  constructor
  · rintro ⟨c, hc, ha, hb⟩
    rcases List.mem_cons.mp hc with rfl | hcrest
    · rw [mem_maskSet_or] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact Or.inl ⟨cu, hcu_mem, ha, hb⟩
      · exact Or.inr (Or.inl ⟨⟨cu, hcu_mem, ha, hu⟩, ⟨cv, hcv_mem, hv, hb⟩⟩)
      · exact Or.inr (Or.inr ⟨⟨cv, hcv_mem, ha, hv⟩, ⟨cu, hcu_mem, hu, hb⟩⟩)
      · exact Or.inl ⟨cv, hcv_mem, ha, hb⟩
    · have hc_old : c ∈ comps := (hperm.mem_iff).mpr (by simp [hcrest])
      exact Or.inl ⟨c, hc_old, ha, hb⟩
  · rintro (hab | ⟨hau, hvb⟩ | ⟨hav, hub⟩)
    · obtain ⟨c, hc, ha, hb⟩ := hab
      have hc_perm : c ∈ cu :: cv :: rest' := (hperm.mem_iff).mp hc
      rcases List.mem_cons.mp hc_perm with hceq | hc_perm
      · subst c
        exact ⟨(cu.1 ||| cv.1, cu.2 + cv.2), by simp,
          (mem_maskSet_or _ _ _).mpr (Or.inl ha), (mem_maskSet_or _ _ _).mpr (Or.inl hb)⟩
      · rcases List.mem_cons.mp hc_perm with hceq | hc_perm
        · subst c
          exact ⟨(cu.1 ||| cv.1, cu.2 + cv.2), by simp,
            (mem_maskSet_or _ _ _).mpr (Or.inr ha), (mem_maskSet_or _ _ _).mpr (Or.inr hb)⟩
        · exact ⟨c, by simp [hc_perm], ha, hb⟩
    · obtain ⟨c1, hc1, ha, hu'⟩ := hau
      obtain ⟨c2, hc2, hv', hb⟩ := hvb
      have hc1_eq : c1 = cu := covered_eq_of_common hcov hc1 hcu_mem hu' hu
      have hc2_eq : c2 = cv := covered_eq_of_common hcov hc2 hcv_mem hv' hv
      subst c1
      subst c2
      exact ⟨(cu.1 ||| cv.1, cu.2 + cv.2), by simp,
        (mem_maskSet_or _ _ _).mpr (Or.inl ha), (mem_maskSet_or _ _ _).mpr (Or.inr hb)⟩
    · obtain ⟨c1, hc1, ha, hv'⟩ := hav
      obtain ⟨c2, hc2, hu', hb⟩ := hub
      have hc1_eq : c1 = cv := covered_eq_of_common hcov hc1 hcv_mem hv' hv
      have hc2_eq : c2 = cu := covered_eq_of_common hcov hc2 hcu_mem hu' hu
      subst c1
      subst c2
      exact ⟨(cu.1 ||| cv.1, cu.2 + cv.2), by simp,
        (mem_maskSet_or _ _ _).mpr (Or.inr ha), (mem_maskSet_or _ _ _).mpr (Or.inl hb)⟩










theorem rtg_mono_addEdge (H : SimpleGraph (Fin 31)) (u v a b : Fin 31)
    (h : Relation.ReflTransGen H.Adj a b) :
    Relation.ReflTransGen (addEdgeRel H u v) a b := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail hbc hcd ih => exact ih.tail (Or.inl hcd)







theorem reflTransGen_addEdgeRel (H : SimpleGraph (Fin 31)) (u v a b : Fin 31) :
    Relation.ReflTransGen (addEdgeRel H u v) a b ↔
      Relation.ReflTransGen H.Adj a b ∨
        (Relation.ReflTransGen H.Adj a u ∧ Relation.ReflTransGen H.Adj v b) ∨
        (Relation.ReflTransGen H.Adj a v ∧ Relation.ReflTransGen H.Adj u b) := by
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl Relation.ReflTransGen.refl
    | @tail b c hab hbc ih =>
      rcases ih with hbase | ⟨hau, hvb⟩ | ⟨hav, hub⟩
      · rcases hbc with hstep | hstep | hstep
        · exact Or.inl (hbase.trans (Relation.ReflTransGen.single hstep))
        · rcases hstep with ⟨rfl, rfl⟩
          exact Or.inr (Or.inl ⟨hbase, Relation.ReflTransGen.refl⟩)
        · rcases hstep with ⟨rfl, rfl⟩
          exact Or.inr (Or.inr ⟨hbase, Relation.ReflTransGen.refl⟩)
      · rcases hbc with hstep | hstep | hstep
        · exact Or.inr (Or.inl ⟨hau, hvb.trans (Relation.ReflTransGen.single hstep)⟩)
        · rcases hstep with ⟨rfl, rfl⟩
          exact Or.inr (Or.inl ⟨hau, Relation.ReflTransGen.refl⟩)
        · rcases hstep with ⟨rfl, rfl⟩
          exact Or.inl hau
      · rcases hbc with hstep | hstep | hstep
        · exact Or.inr (Or.inr ⟨hav, hub.trans (Relation.ReflTransGen.single hstep)⟩)
        · rcases hstep with ⟨rfl, rfl⟩
          exact Or.inl hav
        · rcases hstep with ⟨rfl, rfl⟩
          exact Or.inr (Or.inr ⟨hav, Relation.ReflTransGen.refl⟩)
  · rintro (hab | ⟨hau, hvb⟩ | ⟨hav, hub⟩)
    · exact rtg_mono_addEdge H u v a b hab
    · have h1 : Relation.ReflTransGen (addEdgeRel H u v) a u := rtg_mono_addEdge H u v a u hau
      have h2 : Relation.ReflTransGen (addEdgeRel H u v) v b := rtg_mono_addEdge H u v v b hvb
      exact h1.trans ((Relation.ReflTransGen.single (r := addEdgeRel H u v)
        (Or.inr (Or.inl ⟨rfl, rfl⟩))).trans h2)
    · have h1 : Relation.ReflTransGen (addEdgeRel H u v) a v := rtg_mono_addEdge H u v a v hav
      have h2 : Relation.ReflTransGen (addEdgeRel H u v) u b := rtg_mono_addEdge H u v u b hub
      exact h1.trans ((Relation.ReflTransGen.single (r := addEdgeRel H u v)
        (Or.inr (Or.inr ⟨rfl, rfl⟩))).trans h2)



theorem reachable_addEdgeGraph (H : SimpleGraph (Fin 31)) (u v : Fin 31) (huv : u ≠ v)
    (a b : Fin 31) :
    (addEdgeGraph H u v huv).Reachable a b ↔
      H.Reachable a b ∨ (H.Reachable a u ∧ H.Reachable v b) ∨
        (H.Reachable a v ∧ H.Reachable u b) := by
  simp only [SimpleGraph.reachable_iff_reflTransGen]
  rw [show (addEdgeGraph H u v huv).Adj = addEdgeRel H u v from rfl]
  rw [reflTransGen_addEdgeRel]










theorem prefixGraph_succ_adj {i : Nat} (hi : i < 30) (hk : i + 1 ≤ 30) (mask : Nat)
    (a b : Fin 31) :
    (prefixGraph (i + 1) hk mask).Adj a b ↔
      (prefixGraph i (by omega) mask).Adj a b ∨
        (¬ mask.testBit i ∧
          (((edgeAt ⟨i, hi⟩).1 = a ∧ (edgeAt ⟨i, hi⟩).2 = b) ∨
           ((edgeAt ⟨i, hi⟩).1 = b ∧ (edgeAt ⟨i, hi⟩).2 = a))) := by
  constructor
  · rintro ⟨j, hbit, hend⟩
    rcases Fin.eq_castSucc_or_eq_last j with ⟨j', rfl⟩ | rfl
    · left
      refine ⟨j', ?_, ?_⟩
      · simpa using hbit
      · simpa using hend
    · right
      refine ⟨by simpa using hbit, ?_⟩
      simpa [edgeAt_castLE_last i hi hk] using hend
  · rintro (h | ⟨hbit, hend⟩)
    · rcases h with ⟨j', hbit, hend⟩
      refine ⟨Fin.castSucc j', ?_, ?_⟩
      · simpa using hbit
      · simpa using hend
    · refine ⟨Fin.last i, ?_, ?_⟩
      · simpa using hbit
      · simpa [edgeAt_castLE_last i hi hk] using hend




theorem represents_of_perm {comps comps' : List (Nat × Nat)} {H : SimpleGraph (Fin 31)}
    (h : comps.Perm comps') (hrep : Represents comps H) : Represents comps' H := by
  rcases hrep with ⟨hnd, hcov, hne, hsize, huf⟩
  refine ⟨(h.nodup_iff).mp hnd, covered_of_perm h hcov,
    masksNonempty_of_perm h hne, sizeCorrect_of_perm h hsize, ?_⟩
  intro u v
  rw [← uf_of_perm h u v]
  exact huf u v



theorem addEdge_same {comps : List (Nat × Nat)} {u v : Fin 31} {cu : Nat × Nat}
    {rest : List (Nat × Nat)}
    (hcu : extract (bitOf u) comps = (cu, rest))
    (hzero : extract (bitOf v) rest = ((0, 0), rest)) :
    addEdge comps u.val v.val = cu :: rest := by
  unfold addEdge
  rw [show extract (1 <<< u.val) comps = (cu, rest) from by simpa [bitOf] using hcu]
  dsimp only
  rw [show extract (1 <<< v.val) rest = ((0, 0), rest) from by simpa [bitOf] using hzero]
  simp



theorem addEdge_diff {comps : List (Nat × Nat)} {u v : Fin 31}
    {cu cv : Nat × Nat} {restList restList' : List (Nat × Nat)}
    (hcu : extract (bitOf u) comps = (cu, restList))
    (hcv : extract (bitOf v) restList = (cv, restList')) :
    addEdge comps u.val v.val = (cu.1 ||| cv.1, cu.2 + cv.2) :: restList' := by
  unfold addEdge
  rw [show extract (1 <<< u.val) comps = (cu, restList) from by simpa [bitOf] using hcu]
  dsimp only
  rw [show extract (1 <<< v.val) restList = (cv, restList') from by simpa [bitOf] using hcv]




theorem represents_congr {comps : List (Nat × Nat)} {H H' : SimpleGraph (Fin 31)}
    (h : ∀ a b, H.Reachable a b ↔ H'.Reachable a b) (hrep : Represents comps H) :
    Represents comps H' := by
  rcases hrep with ⟨hnd, hcov, hne, hsize, huf⟩
  exact ⟨hnd, hcov, hne, hsize, fun a b => (huf a b).trans (h a b)⟩



theorem mem_maskSet_iff (m : Nat) (v : Fin 31) : v ∈ maskSet m ↔ InMask m v := by
  simp [maskSet]



theorem addEdge_represents {comps : List (Nat × Nat)} {H : SimpleGraph (Fin 31)}
    {u v : Fin 31} (huv : u ≠ v) (hrep : Represents comps H) :
    Represents (addEdge comps u.val v.val) (addEdgeGraph H u v huv) := by
  rcases hrep with ⟨hnd, hcov, hne, hsize, huf⟩
  obtain ⟨c, ⟨hc_mem, hc_u⟩, hc_uniq⟩ := hcov u
  have hc_bit : (c.1 &&& bitOf u) = bitOf u :=
    (land_bitOf_iff c.1 u).mpr ((mem_maskSet_iff c.1 u).mp hc_u)
  have hcu_ne0 : (extract (bitOf u) comps).1 ≠ (0, 0) :=
    extract_ne_zero_of_mem (bitOf_ne_zero u) hc_mem hc_bit
  generalize hcu_eq : extract (bitOf u) comps = r
  obtain ⟨cu, rest⟩ := r
  have hcu_mem : cu ∈ comps := by
    simpa [hcu_eq] using extract_mem hcu_ne0
  have hcu_bit : (cu.1 &&& bitOf u) = bitOf u := by
    simpa [hcu_eq] using extract_contains hcu_ne0
  have hu : u ∈ maskSet cu.1 := (mem_maskSet_iff cu.1 u).mpr ((land_bitOf_iff cu.1 u).mp hcu_bit)
  have hperm1 : comps.Perm (cu :: rest) := by
    simpa [hcu_eq] using extract_perm hnd hcu_ne0
  have hrest_nodup : rest.Nodup := (List.nodup_cons.mp ((hperm1.nodup_iff).mp hnd)).2
  by_cases hvcu : v ∈ maskSet cu.1
  · have hnot : ∀ d ∈ rest, ¬ ((d.1 &&& bitOf v) = bitOf v) := by
      intro d hd hbit
      have hd_in : d ∈ (extract (bitOf u) comps).2 := by simpa [hcu_eq] using hd
      have hd_mem : d ∈ comps := extract_rest_subset d hd_in
      have hdv : v ∈ maskSet d.1 :=
        (mem_maskSet_iff d.1 v).mpr ((land_bitOf_iff d.1 v).mp hbit)
      have hd_ne : d ≠ cu := by
        intro h
        have hcu_not_rest : cu ∉ rest := (List.nodup_cons.mp ((hperm1.nodup_iff).mp hnd)).1
        exact hcu_not_rest (h ▸ hd)
      exact hd_ne (covered_eq_of_common hcov hd_mem hcu_mem hdv hvcu)
    have hzero : extract (bitOf v) rest = ((0, 0), rest) := extract_eq_zero_of_forall hnot
    have hadd : addEdge comps u.val v.val = cu :: rest := addEdge_same hcu_eq hzero
    have hrep' : Represents (cu :: rest) H :=
      represents_of_perm hperm1 ⟨hnd, hcov, hne, hsize, huf⟩
    have huv_reach : H.Reachable u v := (huf u v).mp ⟨cu, hcu_mem, hu, hvcu⟩
    have hgraph : Represents (cu :: rest) (addEdgeGraph H u v huv) := by
      refine represents_congr (fun a b => ?_) hrep'
      rw [reachable_addEdgeGraph]
      constructor
      · intro h
        exact Or.inl h
      · rintro (h | ⟨hau, hvb⟩ | ⟨hav, hub⟩)
        · exact h
        · exact hau.trans (huv_reach.trans hvb)
        · exact hav.trans (huv_reach.symm.trans hub)
    rw [hadd]
    exact hgraph
  · obtain ⟨d, ⟨hd_mem, hd_v⟩, hd_uniq⟩ := hcov v
    have hd_bit : (d.1 &&& bitOf v) = bitOf v :=
      (land_bitOf_iff d.1 v).mpr ((mem_maskSet_iff d.1 v).mp hd_v)
    have hd_ne_cu : d ≠ cu := by
      intro h
      exact hvcu (h ▸ hd_v)
    have hd_rest : d ∈ rest := by
      have h := extract_rest_of_ne hnd hd_mem (by rw [hcu_eq]; exact hd_ne_cu)
      simpa [hcu_eq] using h
    have hcv_ne0 : (extract (bitOf v) rest).1 ≠ (0, 0) :=
      extract_ne_zero_of_mem (bitOf_ne_zero v) hd_rest hd_bit
    generalize hcv_eq : extract (bitOf v) rest = r2
    obtain ⟨cv, rest'⟩ := r2
    have hcv_mem_rest : cv ∈ rest := by
      simpa [hcv_eq] using extract_mem hcv_ne0
    have hcv_bit : (cv.1 &&& bitOf v) = bitOf v := by
      simpa [hcv_eq] using extract_contains hcv_ne0
    have hv : v ∈ maskSet cv.1 := (mem_maskSet_iff cv.1 v).mpr ((land_bitOf_iff cv.1 v).mp hcv_bit)
    have hperm2 : rest.Perm (cv :: rest') := by
      simpa [hcv_eq] using extract_perm hrest_nodup hcv_ne0
    have hperm : comps.Perm (cu :: cv :: rest') := hperm1.trans (List.Perm.cons cu hperm2)
    have hnd' : (cu :: cv :: rest').Nodup := (hperm.nodup_iff).mp hnd
    have hcu_ne : cu ≠ cv := by
      intro h
      have hnot : cu ∉ cv :: rest' := (List.nodup_cons.mp hnd').1
      exact hnot (by simp [h])
    have hadd : addEdge comps u.val v.val = (cu.1 ||| cv.1, cu.2 + cv.2) :: rest' :=
      addEdge_diff hcu_eq hcv_eq
    rcases merge_state hperm hnd hcov hne hsize hcu_ne with ⟨hmnodup, hmcov, hmne, hmsize⟩
    have hufm := fun a b => uf_merge_state hperm hcov hu hv hcu_ne a b
    rw [hadd]
    refine ⟨hmnodup, hmcov, hmne, hmsize, fun a b => ?_⟩
    rw [hufm a b, reachable_addEdgeGraph]
    constructor
    · rintro (h | ⟨hau, hvb⟩ | ⟨hav, hub⟩)
      · exact Or.inl ((huf a b).mp h)
      · exact Or.inr (Or.inl ⟨(huf a u).mp hau, (huf v b).mp hvb⟩)
      · exact Or.inr (Or.inr ⟨(huf a v).mp hav, (huf u b).mp hub⟩)
    · rintro (h | ⟨hau, hvb⟩ | ⟨hav, hub⟩)
      · exact Or.inl ((huf a b).mpr h)
      · exact Or.inr (Or.inl ⟨(huf a u).mpr hau, (huf v b).mpr hvb⟩)
      · exact Or.inr (Or.inr ⟨(huf a v).mpr hav, (huf u b).mpr hub⟩)



theorem edgeTable_getD_eq (i : Fin 30) :
    edgeTable.getD i.val (0, 0) = ((edgeAt i).1.val, (edgeAt i).2.val) := by
  revert i
  decide



theorem prefixGraph_succ_of_cut {i : Nat} (hi : i < 30) (hk : i + 1 ≤ 30)
    {mask : Nat} (hcut : mask.testBit i = true) :
    prefixGraph (i + 1) hk mask = prefixGraph i (by omega) mask := by
  ext a b
  rw [prefixGraph_succ_adj hi hk]
  simp [hcut]



theorem prefixGraph_succ_of_kept {i : Nat} (hi : i < 30) (hk : i + 1 ≤ 30)
    {mask : Nat} (hcut : mask.testBit i = false) :
    prefixGraph (i + 1) hk mask =
      addEdgeGraph (prefixGraph i (by omega) mask) (edgeAt ⟨i, hi⟩).1 (edgeAt ⟨i, hi⟩).2
        (edgeAt_ne ⟨i, hi⟩) := by
  ext a b
  rw [prefixGraph_succ_adj hi hk]
  simp [addEdgeGraph, hcut, and_comm, eq_comm]









theorem stepEdge_represents {i : Nat} (hi : i < 30) (mask : Nat) (comps : List (Nat × Nat))
    (hrep : Represents comps (prefixGraph i (by omega) mask)) :
    Represents (stepEdge i mask comps) (prefixGraph (i + 1) (by omega) mask) := by
  by_cases hcut : mask.testBit i
  · simp only [stepEdge, hcut, reduceIte]
    rw [prefixGraph_succ_of_cut hi (by omega) (mask := mask) hcut]
    exact hrep
  · have hcutf : mask.testBit i = false := by simpa using hcut
    simp only [stepEdge, hcut]
    let u : Fin 31 := (edgeAt ⟨i, hi⟩).1
    let v : Fin 31 := (edgeAt ⟨i, hi⟩).2
    have huv : u ≠ v := edgeAt_ne ⟨i, hi⟩
    have hget := edgeTable_getD_eq ⟨i, hi⟩
    have hadd : addEdge comps (edgeTable.getD i (0, 0)).1 (edgeTable.getD i (0, 0)).2 =
        addEdge comps u.val v.val := by
      rw [hget]
    rw [hadd]
    rw [prefixGraph_succ_of_kept hi (by omega) (mask := mask) hcutf]
    exact addEdge_represents huv hrep



theorem processEdgesAux_represents (fuel i : Nat) (mask : Nat) (comps : List (Nat × Nat))
    (hi : i + fuel ≤ 30) :
    Represents comps (prefixGraph i (by omega) mask) →
      Represents (processEdgesAux fuel i mask comps) (prefixGraph (i + fuel) (by omega) mask) := by
  induction fuel generalizing i comps with
  | zero =>
    intro hrep
    simpa using hrep
  | succ fuel ih =>
    intro hrep
    have hi30 : i < 30 := by omega
    have hstep := stepEdge_represents hi30 mask comps hrep
    have hrec := ih (i + 1) (stepEdge i mask comps) (by omega) hstep
    rw [show processEdgesAux (fuel + 1) i mask comps =
        processEdgesAux fuel (i + 1) mask (stepEdge i mask comps) from rfl]
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hrec



theorem compList_represents_mask (mask : Nat) :
    Represents (compList 31) (prefixGraph 0 (by decide) mask) := by
  refine ⟨(by decide : (compList 31).Nodup), compList_covered, compList_nonempty,
    compList_sizeCorrect, ?_⟩
  intro u v
  rw [compList_uf, prefixGraph_zero, SimpleGraph.reachable_bot]



theorem processEdges_represents (mask : Nat) :
    Represents (processEdges mask) (cutGraph mask) := by
  unfold processEdges cutGraph
  exact processEdgesAux_represents 30 0 mask (compList 31) (by omega)
    (compList_represents_mask mask)





















theorem suppFinset_mem {H : SimpleGraph (Fin 31)} (C : H.ConnectedComponent) (v : Fin 31) :
    v ∈ suppFinset H C ↔ v ∈ C.supp := by
  classical
  simp [suppFinset]






theorem compOf_supp_eq {comps : List (Nat × Nat)} {H : SimpleGraph (Fin 31)}
    (hrep : Represents comps H) {c : Nat × Nat} (hc : c ∈ comps) :
    suppFinset H (compOf comps H hrep.2.2.1 c hc) = maskSet c.1 := by
  rcases hrep with ⟨hnd, hcov, hne, hsize, huf⟩
  let r : Fin 31 := Classical.choose (hne c hc)
  have hr : r ∈ maskSet c.1 := Classical.choose_spec (hne c hc)
  ext v
  rw [suppFinset_mem, SimpleGraph.ConnectedComponent.mem_supp_iff]
  change H.connectedComponentMk v = H.connectedComponentMk r ↔ v ∈ maskSet c.1
  rw [SimpleGraph.ConnectedComponent.eq]
  constructor
  · intro hreach
    have hufv : UF comps v r := (huf v r).mpr hreach
    obtain ⟨d, hd, hv_d, hr_d⟩ := hufv
    have hdc : d = c := covered_eq_of_common hcov hd hc hr_d hr
    rw [hdc] at hv_d
    exact hv_d
  · intro hv
    have hufv : UF comps v r := ⟨c, hc, hv, hr⟩
    exact (huf v r).mp hufv



theorem compOf_card {comps : List (Nat × Nat)} {H : SimpleGraph (Fin 31)}
    (hrep : Represents comps H) {c : Nat × Nat} (hc : c ∈ comps) :
    componentCard H (compOf comps H hrep.2.2.1 c hc) = c.2 := by
  rcases hrep with ⟨hnd, hcov, hne, hsize, huf⟩
  unfold componentCard
  rw [compOf_supp_eq ⟨hnd, hcov, hne, hsize, huf⟩ hc]
  exact (hsize c hc).symm



theorem compOf_injective {comps : List (Nat × Nat)} {H : SimpleGraph (Fin 31)}
    (hrep : Represents comps H) {c d : Nat × Nat} (hc : c ∈ comps) (hd : d ∈ comps)
    (hcd : compOf comps H hrep.2.2.1 c hc = compOf comps H hrep.2.2.1 d hd) : c = d := by
  rcases hrep with ⟨hnd, hcov, hne, hsize, huf⟩
  let r : Fin 31 := Classical.choose (hne c hc)
  let s : Fin 31 := Classical.choose (hne d hd)
  have hr : r ∈ maskSet c.1 := Classical.choose_spec (hne c hc)
  have hs : s ∈ maskSet d.1 := Classical.choose_spec (hne d hd)
  have hr_supp : r ∈ (compOf comps H hne c hc).supp := by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff]
    rfl
  have hr_supp_d : r ∈ (compOf comps H hne d hd).supp := by
    rwa [hcd] at hr_supp
  have hreach : H.Reachable r s := by
    rw [SimpleGraph.ConnectedComponent.mem_supp_iff] at hr_supp_d
    have : H.connectedComponentMk r = H.connectedComponentMk s := by
      simpa [compOf] using hr_supp_d
    exact SimpleGraph.ConnectedComponent.eq.mp this
  have hufr : UF comps r s := (huf r s).mpr hreach
  obtain ⟨e, he, hre, hse⟩ := hufr
  have hec : e = c := covered_eq_of_common hcov he hc hre hr
  have hed : e = d := covered_eq_of_common hcov he hd hse hs
  exact hec.symm.trans hed



theorem compOf_surjective {comps : List (Nat × Nat)} {H : SimpleGraph (Fin 31)}
    (hrep : Represents comps H) (C : H.ConnectedComponent) :
    ∃ (c : Nat × Nat) (hc : c ∈ comps), compOf comps H hrep.2.2.1 c hc = C := by
  rcases hrep with ⟨hnd, hcov, hne, hsize, huf⟩
  obtain ⟨v, hv⟩ := C.nonempty_supp
  obtain ⟨c, ⟨hc, hcv⟩, hcuniq⟩ := hcov v
  refine ⟨c, hc, ?_⟩
  apply SimpleGraph.ConnectedComponent.eq_of_common_vertex
  · have : v ∈ suppFinset H (compOf comps H hne c hc) := by
      rw [compOf_supp_eq ⟨hnd, hcov, hne, hsize, huf⟩ hc]
      exact hcv
    exact (suppFinset_mem _ _).mp this
  · exact hv






theorem compListOf_nodup {comps : List (Nat × Nat)} {H : SimpleGraph (Fin 31)}
    (hrep : Represents comps H) :
    (compListOf comps H hrep.2.2.1).Nodup := by
  rcases hrep with ⟨hnd, hcov, hne, hsize, huf⟩
  unfold compListOf
  apply List.Nodup.map_on
  · intro a ha b hb heq
    exact Subtype.ext (compOf_injective ⟨hnd, hcov, hne, hsize, huf⟩ a.2 b.2 heq)
  · exact hnd.attach



theorem compListOf_complete {comps : List (Nat × Nat)} {H : SimpleGraph (Fin 31)}
    (hrep : Represents comps H) (C : H.ConnectedComponent) :
    C ∈ compListOf comps H hrep.2.2.1 := by
  rcases hrep with ⟨hnd, hcov, hne, hsize, huf⟩
  obtain ⟨c, hc, hC⟩ := compOf_surjective ⟨hnd, hcov, hne, hsize, huf⟩ C
  unfold compListOf
  rw [← hC]
  exact List.mem_map.mpr ⟨⟨c, hc⟩, List.mem_attach _ _, rfl⟩



theorem compListOf_card {comps : List (Nat × Nat)} {H : SimpleGraph (Fin 31)}
    (hrep : Represents comps H) :
    (compListOf comps H hrep.2.2.1).map (componentCard H) = comps.map (fun c => c.2) := by
  rcases hrep with ⟨hnd, hcov, hne, hsize, huf⟩
  unfold compListOf
  rw [List.map_map]
  trans (comps.attach.map (fun c => c.1.2))
  · apply List.map_congr_left
    intro c _hc
    exact compOf_card ⟨hnd, hcov, hne, hsize, huf⟩ c.2
  · exact List.attach_map_val



theorem sizes_eq_components (mask : Nat) :
    ∃ (C : List ((cutGraph mask).ConnectedComponent)),
      C.Nodup ∧
      (∀ D : (cutGraph mask).ConnectedComponent, D ∈ C) ∧
      sizes mask = sortDesc (C.map (componentCard (cutGraph mask))) := by
  rcases processEdges_represents mask with ⟨hnd, hcov, hne, hsize, huf⟩
  let comps := processEdges mask
  let H := cutGraph mask
  have hrep : Represents comps H := ⟨hnd, hcov, hne, hsize, huf⟩
  refine ⟨compListOf comps H hne, compListOf_nodup hrep,
    fun C => compListOf_complete hrep C, ?_⟩
  unfold sizes
  change sortDesc (comps.map (fun c => c.2)) =
    sortDesc ((compListOf comps H hne).map (componentCard H))
  rw [compListOf_card hrep]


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





theorem data00_ok : chunkOk data00 = true := by
  decide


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





theorem data01_ok : chunkOk data01 = true := by
  decide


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





theorem data02_ok : chunkOk data02 = true := by
  decide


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





theorem data05_ok : chunkOk data05 = true := by
  decide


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





theorem data10_ok : chunkOk data10 = true := by
  decide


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





theorem data11_ok : chunkOk data11 = true := by
  decide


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





theorem data13_ok : chunkOk data13 = true := by
  decide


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








/-- Every row of the certificate passes the kernel checker. -/
theorem certificate_ok : chunkOk certificate = true := by
  simp [certificate, data00_ok, data01_ok, data02_ok, data03_ok, data04_ok,
    data05_ok, data06_ok, data07_ok, data08_ok, data09_ok, data10_ok, data11_ok,
    data12_ok, data13_ok]












/-- Every partition in the enumeration is realized by a checked row. -/
theorem exists_mask_of_mem_partsAux {p : List Nat} (hp : p ∈ partsAux 31 31) :
    ∃ mask : Nat, sizes mask = p := by
  have hmem : p ∈ certificate.map (fun r => r.1) := by
    rw [certificate_parts]
    exact hp
  rcases List.mem_map.mp hmem with ⟨r, hr, hfirst⟩
  exact ⟨r.2, hfirst ▸ chunkOk_sound certificate_ok r hr⟩


/-! ## The coverage theorem -/





/-- Every integer partition of `31` is a connected partition type of `Li.T`,
in the genuine graph-theoretic sense. -/
theorem all_partition_types_fpsol (p : List Nat) (hp : IsPartitionOf 31 p) :
    ConnectedPartitionType p := by
  rcases exists_mask_of_mem_partsAux (partsAux_complete_31 hp) with ⟨mask, hmask⟩
  rcases sizes_eq_components mask with ⟨C, hnodup, hcomplete, hsizes⟩
  exact ⟨mask, C, hnodup, hcomplete, by rw [← hsizes]; exact hmask.symm⟩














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



theorem solution : type_of% @Prove2MeLiChromaticCoefficient.SC.LiFinal.all_partition_types_fpsol := @Prove2MeLiChromaticCoefficient.SC.LiFinal.all_partition_types_fpsol
