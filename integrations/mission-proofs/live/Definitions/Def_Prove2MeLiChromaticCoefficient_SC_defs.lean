import Mathlib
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
-- Definitions part: generated from the source by skeleton subtraction (declarations outside this piece deleted;
-- namespaces, sections, `open`, `variable` lines kept verbatim). Wrapped in `namespace Prove2MeLiChromaticCoefficient.SC`.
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


abbrev TZ := TrivSqZeroExt ℚ ℚ



instance : DecidableEq TZ := inferInstanceAs (DecidableEq (ℚ × ℚ))



/-- The algebra map `ℚ[t] → ℚ[ε]/(ε²)` sending `t` to `ε`. -/
def truncAlg : Polynomial ℚ →ₐ[ℚ] TZ :=
  Polynomial.eval₂AlgHom (Algebra.ofId ℚ TZ) (TrivSqZeroExt.inr (1 : ℚ))
    (fun _ => Commute.all _ _)



@[simp] lemma truncAlg_C (r : ℚ) : truncAlg (Polynomial.C r) = TrivSqZeroExt.inl r := by
  simp [truncAlg, TrivSqZeroExt.algebraMap_eq_inl]



@[simp] lemma truncAlg_X : truncAlg (Polynomial.X : Polynomial ℚ) = TrivSqZeroExt.inr (1 : ℚ) := by
  simp [truncAlg]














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


@[ext]
structure Dual where
  c0 : ℚ
  c1 : ℚ
  deriving DecidableEq, Repr


namespace Dual


def toTZ (x : Dual) : TrivSqZeroExt ℚ ℚ := ⟨x.c0, x.c1⟩



theorem toTZ_injective : Function.Injective toTZ := by
  intro x y h
  exact Dual.ext (congrArg Prod.fst h) (congrArg Prod.snd h)



instance : Zero Dual := ⟨⟨0, 0⟩⟩


instance : One Dual := ⟨⟨1, 0⟩⟩


instance : Add Dual := ⟨fun x y => ⟨x.c0 + y.c0, x.c1 + y.c1⟩⟩


instance : Mul Dual := ⟨fun x y => ⟨x.c0 * y.c0, x.c0 * y.c1 + x.c1 * y.c0⟩⟩


instance : Neg Dual := ⟨fun x => ⟨-x.c0, -x.c1⟩⟩


instance : Sub Dual := ⟨fun x y => ⟨x.c0 - y.c0, x.c1 - y.c1⟩⟩


instance : SMul ℕ Dual := ⟨fun n x => ⟨n * x.c0, n * x.c1⟩⟩


instance : SMul ℤ Dual := ⟨fun n x => ⟨n * x.c0, n * x.c1⟩⟩


instance : Pow Dual ℕ := ⟨fun x n => Nat.rec (1 : Dual) (fun _ y => x * y) n⟩


instance : NatCast Dual := ⟨fun n => ⟨n, 0⟩⟩


instance : IntCast Dual := ⟨fun z => ⟨z, 0⟩⟩



@[simp] theorem toTZ_zero : toTZ (0 : Dual) = 0 := rfl


@[simp] theorem toTZ_one : toTZ (1 : Dual) = 1 := rfl


@[simp] theorem toTZ_add (x y : Dual) : toTZ (x + y) = toTZ x + toTZ y := rfl


@[simp] theorem toTZ_mul (x y : Dual) : toTZ (x * y) = toTZ x * toTZ y := rfl


@[simp] theorem toTZ_neg (x : Dual) : toTZ (-x) = -toTZ x := rfl


@[simp] theorem toTZ_sub (x y : Dual) : toTZ (x - y) = toTZ x - toTZ y := rfl



@[simp] theorem toTZ_nsmul (n : ℕ) (x : Dual) : toTZ (n • x) = n • toTZ x := rfl


@[simp] theorem toTZ_zsmul (n : ℤ) (x : Dual) : toTZ (n • x) = n • toTZ x := rfl



theorem toTZ_pow (x : Dual) : ∀ n : ℕ, toTZ (x ^ n) = toTZ x ^ n
  | 0 => by rw [pow_zero]; rfl
  | n + 1 => by
      change toTZ (x * (x ^ n)) = toTZ x ^ (n + 1)
      rw [toTZ_mul, toTZ_pow x n, pow_succ]
      ring



@[simp] theorem toTZ_natCast (n : ℕ) : toTZ ((n : Dual)) = n := rfl


@[simp] theorem toTZ_intCast (z : ℤ) : toTZ ((z : Dual)) = z := rfl



instance : CommRing Dual :=
  Function.Injective.commRing toTZ toTZ_injective rfl rfl
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun x n => toTZ_pow x n)
    (fun _ => rfl) (fun _ => rfl)



def ofTZ (x : TrivSqZeroExt ℚ ℚ) : Dual := ⟨x.fst, x.snd⟩



@[simp] theorem ofTZ_toTZ (x : Dual) : ofTZ (toTZ x) = x := by cases x; rfl


@[simp] theorem toTZ_ofTZ (x : TrivSqZeroExt ℚ ℚ) : toTZ (ofTZ x) = x := by
  obtain ⟨r, m⟩ := x; rfl



@[simp] theorem fst_zero : (0 : Dual).c0 = 0 := rfl


@[simp] theorem snd_zero : (0 : Dual).c1 = 0 := rfl


@[simp] theorem fst_one : (1 : Dual).c0 = 1 := rfl


@[simp] theorem snd_one : (1 : Dual).c1 = 0 := rfl


@[simp] theorem fst_add (x y : Dual) : (x + y).c0 = x.c0 + y.c0 := rfl


@[simp] theorem snd_add (x y : Dual) : (x + y).c1 = x.c1 + y.c1 := rfl


@[simp] theorem fst_neg (x : Dual) : (-x).c0 = -x.c0 := rfl


@[simp] theorem snd_neg (x : Dual) : (-x).c1 = -x.c1 := rfl


@[simp] theorem fst_sub (x y : Dual) : (x - y).c0 = x.c0 - y.c0 := rfl


@[simp] theorem snd_sub (x y : Dual) : (x - y).c1 = x.c1 - y.c1 := rfl


@[simp] theorem fst_mul (x y : Dual) : (x * y).c0 = x.c0 * y.c0 := rfl


@[simp] theorem snd_mul (x y : Dual) : (x * y).c1 = x.c0 * y.c1 + x.c1 * y.c0 := rfl


@[simp] theorem fst_natCast (n : ℕ) : ((n : Dual)).c0 = n := rfl


@[simp] theorem snd_natCast (n : ℕ) : ((n : Dual)).c1 = 0 := rfl


@[simp] theorem fst_intCast (z : ℤ) : ((z : Dual)).c0 = z := rfl


@[simp] theorem snd_intCast (z : ℤ) : ((z : Dual)).c1 = 0 := rfl



/-- The rational numbers embed in `Dual` by `r ↦ (r, 0)`. -/
def ofRat : ℚ →+* Dual where
  toFun r := ⟨r, 0⟩
  map_zero' := rfl
  map_one' := rfl
  map_add' := by intro x y; ext <;> simp [Dual.fst_add, Dual.snd_add]
  map_mul' := by intro x y; ext <;> simp [Dual.fst_mul, Dual.snd_mul]



instance : Algebra ℚ Dual := ofRat.toAlgebra



@[simp] theorem algebraMap_eq_mk (r : ℚ) : algebraMap ℚ Dual r = Dual.mk r 0 := rfl


end Dual






end

-- ===== from lean/Conjectures/LiChromatic.lean =====
section
open SimpleGraph MvPolynomial
open scoped BigOperators

namespace Li

variable {V : Type*} [Fintype V] [DecidableEq V]


/-- A proper colouring with three colours. -/
def proper3 (G : SimpleGraph V) [DecidableRel G.Adj] (κ : V → Fin 3) : Prop :=
  ∀ u v, G.Adj u v → κ u ≠ κ v



instance (G : SimpleGraph V) [DecidableRel G.Adj] (κ : V → Fin 3) :
    Decidable (proper3 G κ) := by
  unfold proper3
  infer_instance



/-- Relabelling colours by a permutation of `Fin 3`. -/
def permColor (e : Equiv.Perm (Fin 3)) : (V → Fin 3) ≃ (V → Fin 3) where
  toFun κ v := e (κ v)
  invFun κ v := e.symm (κ v)
  left_inv κ := by funext v; simp
  right_inv κ := by funext v; simp



omit [Fintype V] [DecidableEq V] in
theorem proper3_permColor (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : Equiv.Perm (Fin 3)) (κ : V → Fin 3) :
    proper3 G (permColor e κ) ↔ proper3 G κ := by
  constructor
  · intro h u v huv heq
    exact h u v huv (by simp [permColor, heq])
  · intro h u v huv heq
    exact h u v huv (e.injective heq)



/-- The three-variable chromatic symmetric polynomial of a finite graph:
the sum over proper three-colourings of the corresponding monomial. -/
noncomputable def chromPoly (G : SimpleGraph V) [DecidableRel G.Adj] :
    MvPolynomial (Fin 3) ℚ :=
  ∑ κ ∈ Finset.univ.filter (proper3 G),
    ∏ v : V, (MvPolynomial.X (κ v) : MvPolynomial (Fin 3) ℚ)



theorem chromPoly_isSymmetric (G : SimpleGraph V) [DecidableRel G.Adj] :
    (chromPoly G).IsSymmetric := by
  intro e
  rw [chromPoly, map_sum]
  refine Finset.sum_bij (fun κ _ => permColor e κ) ?_ ?_ ?_ ?_
  · intro κ hκ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hκ ⊢
    exact (proper3_permColor G e κ).mpr hκ
  · intro κ₁ _ κ₂ _ heq
    exact (permColor e).injective heq
  · intro κ hκ
    refine ⟨(permColor e).symm κ, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hκ ⊢
      exact (proper3_permColor G e ((permColor e).symm κ)).mp (by simpa using hκ)
    · exact (permColor e).apply_symm_apply κ
  · intro κ _
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro v _
    simp [permColor]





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


/-- `Dual.ofTZ` as an algebra map over `ℚ`. -/
noncomputable def ofTZAlg : TrivSqZeroExt ℚ ℚ →ₐ[ℚ] Dual where
  toFun := Dual.ofTZ
  map_one' := by rfl
  map_mul' := by intro x y; apply Dual.ext <;> rfl
  map_zero' := rfl
  map_add' := by intro x y; apply Dual.ext <;> rfl
  commutes' := by
    intro r
    apply Dual.ext <;> rfl



/-- The truncation `ℚ[t] → Dual`, sending `t` to `ε`. -/
noncomputable def truncDual : Polynomial ℚ →+* Dual :=
  ofTZAlg.toRingHom.comp LiTrunc.truncAlg.toRingHom






@[simp] lemma truncDual_C (r : ℚ) : truncDual (Polynomial.C r) = Dual.mk r 0 := by
  change Dual.ofTZ (LiTrunc.truncAlg (Polynomial.C r)) = _
  rw [LiTrunc.truncAlg_C]
  rfl



@[simp] lemma truncDual_X : truncDual (Polynomial.X : Polynomial ℚ) = Dual.mk 0 1 := by
  change Dual.ofTZ (LiTrunc.truncAlg (Polynomial.X : Polynomial ℚ)) = _
  rw [LiTrunc.truncAlg_X]
  rfl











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


/-- The weights `1, 2, 3` on the three `e`-variables. -/
def wt : Fin 3 → ℕ := fun i => i.val + 1








end LiWeighted
end

-- ===== from lean/Conjectures/LiMonomial.lean =====
section
open MvPolynomial
open scoped BigOperators

namespace LiMonomial


def eps : Dual := Dual.mk 0 1






lemma pow_succ_custom (x : Dual) (n : ℕ) : x ^ (n + 1) = x * x ^ n := rfl












def v : Fin 3 → Dual := fun i => if i = 0 then 0 else if i = 1 then Dual.mk (-1) 0 else eps





















/-- The `.c1` projection as an additive homomorphism. -/
def sndHom : Dual →+ ℚ where
  toFun := Dual.c1
  map_zero' := rfl
  map_add' := Dual.snd_add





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


/-- The truncated dual weights. -/
noncomputable def wD : Fin 3 → Dual := fun i =>
  if i = 0 then Dual.mk 1 (1/2)
  else if i = 1 then Dual.mk (-1) (1/2)
  else Dual.mk 0 (-1)



@[simp] theorem wD_zero : wD 0 = Dual.mk 1 (1/2) := by simp [wD]


@[simp] theorem wD_one : wD 1 = Dual.mk (-1) (1/2) := by simp [wD]


@[simp] theorem wD_two : wD 2 = Dual.mk 0 (-1) := by simp [wD]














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


/-- The three linear polynomials `1 + t/2`, `-1 + t/2`, `-t`. -/
noncomputable def wPoly : Fin 3 → Polynomial ℚ :=
  ![1 + Polynomial.C (1/2) * Polynomial.X, -1 + Polynomial.C (1/2) * Polynomial.X,
    -Polynomial.X]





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


/-- The chromatic partition function of the graph induced on `S`, with a
vertex-dependent weight in three colours. -/
def partFunOn (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V)
    (w : V → Fin 3 → R) : R :=
  ∑ κ : {v // v ∈ S} → Fin 3,
    if (∀ u v : {v // v ∈ S}, G.Adj u v → κ u ≠ κ v) then
      S.attach.prod (fun v => w v.1 (κ v))
    else 0



/-- Splitting a colouring of `S` into the colour of `ℓ` and a colouring of
`S.erase ℓ`. -/
def colorEquiv (S : Finset V) (ℓ : V) (hℓ : ℓ ∈ S) :
    ({v // v ∈ S} → Fin 3) ≃ (Fin 3 × ({v // v ∈ S.erase ℓ} → Fin 3)) where
  toFun κ := (κ ⟨ℓ, hℓ⟩, fun v => κ ⟨v.1, Finset.mem_of_mem_erase v.2⟩)
  invFun p := fun v => if h : (v : V) = ℓ then p.1 else p.2 ⟨v.1, by
    rw [Finset.mem_erase]
    exact ⟨h, v.2⟩⟩
  left_inv κ := by
    funext v
    by_cases h : (v : V) = ℓ
    · subst h
      simp
    · simp [h]
  right_inv p := by
    rcases p with ⟨i, κ'⟩
    simp only [Prod.mk.injEq]
    constructor
    · simp
    · funext v
      have hv : (v : V) ≠ ℓ := fun hv => (Finset.mem_erase.mp v.2).1 hv
      simp [hv]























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


/-- The five paths of the counterexample, as an oriented edge list. -/
def pathEdges : List (Fin 31 × Fin 31) :=
  [(0,1)] ++
  [(0,2),(2,3)] ++
  [(0,4),(4,5),(5,6),(6,7),(7,8),(8,9),(9,10),(10,11),(11,12),(12,13),(13,14)] ++
  [(8,15)] ++
  [(0,16),(16,17),(17,18),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),
   (24,25),(25,26),(26,27),(27,28),(28,29),(29,30)]



/-- The counterexample tree. -/
def T : SimpleGraph (Fin 31) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ pathEdges ∨ (v, u) ∈ pathEdges)
  symm := ⟨fun {_u _v} h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _u h => h.1 rfl⟩



instance : DecidableRel T.Adj := by
  intro u v
  exact inferInstanceAs (Decidable (u ≠ v ∧ ((u, v) ∈ pathEdges ∨ (v, u) ∈ pathEdges)))



instance (v : Fin 31) : Fintype (T.neighborSet v) := inferInstance



/-- Distance from vertex `0`, tabulated explicitly. -/
def rankList : List ℕ :=
  [0,1,1,2,1,2,3,4,5,6,7,8,9,10,11,6,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]



/-- The distance from vertex `0` in `T`. -/
def rankOf (v : Fin 31) : ℕ := rankList.getD v.val 0



/-- Parent of each vertex in the rooted tree at `0`. -/
def parList : List ℕ :=
  [0,0,0,2,0,4,5,6,7,8,9,10,11,12,13,8,0,16,17,18,19,20,21,22,23,24,25,26,27,28,29]



/-- The parent of a vertex, with `parOf 0 = 0`. -/
def parOf (v : Fin 31) : Fin 31 := ⟨parList.getD v.val 0, by
  have : parList.getD v.val 0 < 31 := by
    revert v
    decide
  omega⟩









/-- Every edge of `T` changes the rank by exactly one. -/
theorem rank_change : ∀ u v : Fin 31, T.Adj u v →
    rankOf u + 1 = rankOf v ∨ rankOf v + 1 = rankOf u := by decide



/-- Each vertex has at most one neighbour of smaller rank. -/
theorem unique_lower_neighbor : ∀ v : Fin 31, ¬ ∃ u w : Fin 31, u ≠ w ∧ T.Adj u v ∧ T.Adj w v ∧
    rankOf u + 1 = rankOf v ∧ rankOf w + 1 = rankOf v := by decide +kernel















































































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





/-- The three truncated weights. -/
def wR : Fin 3 → Dual :=
  ![Dual.mk 1 (1/2), Dual.mk (-1) (1/2), Dual.mk 0 (-1)]



def W0 : Fin 31 → Fin 3 → Dual := fun _ => wR



def T1 : Fin 3 → Dual :=
  ![Dual.mk (-1) (-1), Dual.mk (-1) 1, Dual.mk 0 0]



def W1 : Fin 31 → Fin 3 → Dual := fun v i => if v = 29 then T1 i else W0 v i



def T2 : Fin 3 → Dual :=
  ![Dual.mk (-1) (1/2), Dual.mk 1 (1/2), Dual.mk 0 2]



def W2 : Fin 31 → Fin 3 → Dual := fun v i => if v = 28 then T2 i else W1 v i



def T3 : Fin 3 → Dual :=
  ![Dual.mk 1 3, Dual.mk 1 (-3), Dual.mk 0 0]



def W3 : Fin 31 → Fin 3 → Dual := fun v i => if v = 27 then T3 i else W2 v i



def T4 : Fin 3 → Dual :=
  ![Dual.mk 1 (-5/2), Dual.mk (-1) (-5/2), Dual.mk 0 (-2)]



def W4 : Fin 31 → Fin 3 → Dual := fun v i => if v = 26 then T4 i else W3 v i



def T5 : Fin 3 → Dual :=
  ![Dual.mk (-1) (-5), Dual.mk (-1) 5, Dual.mk 0 0]



def W5 : Fin 31 → Fin 3 → Dual := fun v i => if v = 25 then T5 i else W4 v i



def T6 : Fin 3 → Dual :=
  ![Dual.mk (-1) (9/2), Dual.mk 1 (9/2), Dual.mk 0 2]



def W6 : Fin 31 → Fin 3 → Dual := fun v i => if v = 24 then T6 i else W5 v i



def T7 : Fin 3 → Dual :=
  ![Dual.mk 1 7, Dual.mk 1 (-7), Dual.mk 0 0]



def W7 : Fin 31 → Fin 3 → Dual := fun v i => if v = 23 then T7 i else W6 v i



def T8 : Fin 3 → Dual :=
  ![Dual.mk 1 (-13/2), Dual.mk (-1) (-13/2), Dual.mk 0 (-2)]



def W8 : Fin 31 → Fin 3 → Dual := fun v i => if v = 22 then T8 i else W7 v i



def T9 : Fin 3 → Dual :=
  ![Dual.mk (-1) (-9), Dual.mk (-1) 9, Dual.mk 0 0]



def W9 : Fin 31 → Fin 3 → Dual := fun v i => if v = 21 then T9 i else W8 v i



def T10 : Fin 3 → Dual :=
  ![Dual.mk (-1) (17/2), Dual.mk 1 (17/2), Dual.mk 0 2]



def W10 : Fin 31 → Fin 3 → Dual := fun v i => if v = 20 then T10 i else W9 v i



def T11 : Fin 3 → Dual :=
  ![Dual.mk 1 11, Dual.mk 1 (-11), Dual.mk 0 0]



def W11 : Fin 31 → Fin 3 → Dual := fun v i => if v = 19 then T11 i else W10 v i



def T12 : Fin 3 → Dual :=
  ![Dual.mk 1 (-21/2), Dual.mk (-1) (-21/2), Dual.mk 0 (-2)]



def W12 : Fin 31 → Fin 3 → Dual := fun v i => if v = 18 then T12 i else W11 v i



def T13 : Fin 3 → Dual :=
  ![Dual.mk (-1) (-13), Dual.mk (-1) 13, Dual.mk 0 0]



def W13 : Fin 31 → Fin 3 → Dual := fun v i => if v = 17 then T13 i else W12 v i



def T14 : Fin 3 → Dual :=
  ![Dual.mk (-1) (25/2), Dual.mk 1 (25/2), Dual.mk 0 2]



def W14 : Fin 31 → Fin 3 → Dual := fun v i => if v = 16 then T14 i else W13 v i



def T15 : Fin 3 → Dual :=
  ![Dual.mk 1 15, Dual.mk 1 (-15), Dual.mk 0 0]



def W15 : Fin 31 → Fin 3 → Dual := fun v i => if v = 0 then T15 i else W14 v i



def T16 : Fin 3 → Dual :=
  ![Dual.mk (-1) (-1), Dual.mk (-1) 1, Dual.mk 0 0]



def W16 : Fin 31 → Fin 3 → Dual := fun v i => if v = 13 then T16 i else W15 v i



def T17 : Fin 3 → Dual :=
  ![Dual.mk (-1) (1/2), Dual.mk 1 (1/2), Dual.mk 0 2]



def W17 : Fin 31 → Fin 3 → Dual := fun v i => if v = 12 then T17 i else W16 v i



def T18 : Fin 3 → Dual :=
  ![Dual.mk 1 3, Dual.mk 1 (-3), Dual.mk 0 0]



def W18 : Fin 31 → Fin 3 → Dual := fun v i => if v = 11 then T18 i else W17 v i



def T19 : Fin 3 → Dual :=
  ![Dual.mk 1 (-5/2), Dual.mk (-1) (-5/2), Dual.mk 0 (-2)]



def W19 : Fin 31 → Fin 3 → Dual := fun v i => if v = 10 then T19 i else W18 v i



def T20 : Fin 3 → Dual :=
  ![Dual.mk (-1) (-5), Dual.mk (-1) 5, Dual.mk 0 0]



def W20 : Fin 31 → Fin 3 → Dual := fun v i => if v = 9 then T20 i else W19 v i



def T21 : Fin 3 → Dual :=
  ![Dual.mk (-1) (9/2), Dual.mk 1 (9/2), Dual.mk 0 2]



def W21 : Fin 31 → Fin 3 → Dual := fun v i => if v = 8 then T21 i else W20 v i



def T22 : Fin 3 → Dual :=
  ![Dual.mk 1 (-4), Dual.mk 1 4, Dual.mk 0 0]



def W22 : Fin 31 → Fin 3 → Dual := fun v i => if v = 8 then T22 i else W21 v i



def T23 : Fin 3 → Dual :=
  ![Dual.mk 1 (9/2), Dual.mk (-1) (9/2), Dual.mk 0 (-2)]



def W23 : Fin 31 → Fin 3 → Dual := fun v i => if v = 7 then T23 i else W22 v i



def T24 : Fin 3 → Dual :=
  ![Dual.mk (-1) 2, Dual.mk (-1) (-2), Dual.mk 0 0]



def W24 : Fin 31 → Fin 3 → Dual := fun v i => if v = 6 then T24 i else W23 v i



def T25 : Fin 3 → Dual :=
  ![Dual.mk (-1) (-5/2), Dual.mk 1 (-5/2), Dual.mk 0 2]



def W25 : Fin 31 → Fin 3 → Dual := fun v i => if v = 5 then T25 i else W24 v i



def T26 : Fin 3 → Dual :=
  ![Dual.mk 1 0, Dual.mk 1 0, Dual.mk 0 0]



def W26 : Fin 31 → Fin 3 → Dual := fun v i => if v = 4 then T26 i else W25 v i



def T27 : Fin 3 → Dual :=
  ![Dual.mk 1 15, Dual.mk 1 (-15), Dual.mk 0 0]



def W27 : Fin 31 → Fin 3 → Dual := fun v i => if v = 0 then T27 i else W26 v i



def T28 : Fin 3 → Dual :=
  ![Dual.mk (-1) (-1), Dual.mk (-1) 1, Dual.mk 0 0]



def W28 : Fin 31 → Fin 3 → Dual := fun v i => if v = 2 then T28 i else W27 v i



def T29 : Fin 3 → Dual :=
  ![Dual.mk (-1) (-14), Dual.mk (-1) 14, Dual.mk 0 0]



def W29 : Fin 31 → Fin 3 → Dual := fun v i => if v = 0 then T29 i else W28 v i



def T30 : Fin 3 → Dual :=
  ![Dual.mk 1 (29/2), Dual.mk (-1) (29/2), Dual.mk 0 0]



def W30 : Fin 31 → Fin 3 → Dual := fun v i => if v = 0 then T30 i else W29 v i


































































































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


/-- A proper colouring where the colour set is the vertex set itself. -/
def fullProper (G : SimpleGraph V) [DecidableRel G.Adj] (κ : V → V) : Prop :=
  ∀ u v, G.Adj u v → κ u ≠ κ v



instance (G : SimpleGraph V) [DecidableRel G.Adj] (κ : V → V) :
    Decidable (fullProper G κ) := by
  unfold fullProper
  infer_instance



/-- The full chromatic symmetric function of a finite graph, evaluated with as
many variables as vertices.  Since this polynomial is homogeneous of degree
`Fintype.card V`, this captures every coefficient of the full chromatic
symmetric function. -/
noncomputable def fullChromPoly (G : SimpleGraph V) [DecidableRel G.Adj] :
    MvPolynomial V ℚ :=
  ∑ κ ∈ Finset.univ.filter (fullProper G),
    ∏ v : V, (MvPolynomial.X (κ v) : MvPolynomial V ℚ)



/-- Relabelling colours by a permutation of the colour set. -/
def permColorV (e : Equiv.Perm V) : (V → V) ≃ (V → V) where
  toFun κ v := e (κ v)
  invFun κ v := e.symm (κ v)
  left_inv κ := by funext v; simp
  right_inv κ := by funext v; simp



omit [Fintype V] [DecidableEq V] in
theorem fullProper_permColorV (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : Equiv.Perm V) (κ : V → V) :
    fullProper G (permColorV e κ) ↔ fullProper G κ := by
  constructor
  · intro h u v huv heq
    exact h u v huv (by simp [permColorV, heq])
  · intro h u v huv heq
    exact h u v huv (e.injective heq)



/-- The full chromatic symmetric function is symmetric. -/
theorem fullChromPoly_isSymmetric (G : SimpleGraph V) [DecidableRel G.Adj] :
    (fullChromPoly G).IsSymmetric := by
  intro e
  rw [fullChromPoly, map_sum]
  refine Finset.sum_bij (fun κ _ => permColorV e κ) ?_ ?_ ?_ ?_
  · intro κ hκ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hκ ⊢
    exact (fullProper_permColorV G e κ).mpr hκ
  · intro κ₁ _ κ₂ _ heq
    exact (permColorV e).injective heq
  · intro κ hκ
    refine ⟨(permColorV e).symm κ, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hκ ⊢
      exact (fullProper_permColorV G e ((permColorV e).symm κ)).mp (by simpa using hκ)
    · exact (permColorV e).apply_symm_apply κ
  · intro κ _
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro v _
    simp [permColorV]





end FullChromatic

/-! ## The three-variable restriction -/

section Restriction


/-- The canonical embedding `Fin 3 → Fin 31`. -/
def iota : Fin 3 ↪ Fin 31 := Fin.castLEEmb (by decide : 3 ≤ 31)



/-- The three-variable restriction map: variables `≥ 3` are set to zero. -/
noncomputable def restrict3 : Fin 31 → MvPolynomial (Fin 3) ℚ :=
  fun i => if h : i.val < 3 then MvPolynomial.X (⟨i.val, h⟩ : Fin 3) else 0



/-- The partial substitution as an algebra homomorphism. -/
noncomputable def kill31 : MvPolynomial (Fin 31) ℚ →ₐ[ℚ] MvPolynomial (Fin 3) ℚ :=
  MvPolynomial.aeval restrict3

















end Restriction

/-! ## Coefficient preservation under the three-variable restriction -/

section KillCoeff




























end KillCoeff

/-! ## The bridge theorem -/

section Bridge


/-- The `e`-basis coordinates of the full chromatic symmetric function of `T`. -/
noncomputable def fullECoords : MvPolynomial (Fin 31) ℚ :=
  (MvPolynomial.esymmAlgEquiv (Fin 31) ℚ (n := 31) (by decide)).symm
    ⟨fullChromPoly T, fullChromPoly_isSymmetric T⟩



/-- The `e`-basis coordinates of the three-variable chromatic symmetric
polynomial of `T`. -/
noncomputable def chromECoords : MvPolynomial (Fin 3) ℚ :=
  (MvPolynomial.esymmAlgEquiv (Fin 3) ℚ (n := 3) (by decide)).symm
    ⟨chromPoly T, chromPoly_isSymmetric T⟩





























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


/-- A proper colouring with values in an arbitrary finite colour type. -/
def fullProperOn (G : SimpleGraph V) [DecidableRel G.Adj] (κ : V → σ) : Prop :=
  ∀ u v, G.Adj u v → κ u ≠ κ v



instance (G : SimpleGraph V) [DecidableRel G.Adj] (κ : V → σ) :
    Decidable (fullProperOn G κ) := by
  unfold fullProperOn
  infer_instance



/-- The full chromatic symmetric function of a finite graph over an arbitrary
finite colour type.  The variables are indexed by the colour type. -/
noncomputable def fullChromPolyOn (G : SimpleGraph V) [DecidableRel G.Adj] :
    MvPolynomial σ ℚ :=
  ∑ κ ∈ Finset.univ.filter (fullProperOn G),
    ∏ v : V, (MvPolynomial.X (κ v) : MvPolynomial σ ℚ)



/-- Relabelling colours by a permutation of the colour type. -/
def permColorOn (e : Equiv.Perm σ) : (V → σ) ≃ (V → σ) where
  toFun κ v := e (κ v)
  invFun κ v := e.symm (κ v)
  left_inv κ := by funext v; simp
  right_inv κ := by funext v; simp



omit [Fintype V] [DecidableEq V] [Fintype σ] [DecidableEq σ] in
theorem fullProperOn_permColorOn (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : Equiv.Perm σ) (κ : V → σ) :
    fullProperOn G (permColorOn e κ) ↔ fullProperOn G κ := by
  constructor
  · intro h u v huv heq
    exact h u v huv (by simp [permColorOn, heq])
  · intro h u v huv heq
    exact h u v huv (e.injective heq)



/-- The full chromatic symmetric function over any colour type is symmetric. -/
theorem fullChromPolyOn_isSymmetric (G : SimpleGraph V) [DecidableRel G.Adj] :
    (fullChromPolyOn (σ := σ) G).IsSymmetric := by
  intro e
  rw [fullChromPolyOn, map_sum]
  refine Finset.sum_bij (fun κ _ => permColorOn e κ) ?_ ?_ ?_ ?_
  · intro κ hκ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hκ ⊢
    exact (fullProperOn_permColorOn G e κ).mpr hκ
  · intro κ₁ _ κ₂ _ heq
    exact (permColorOn e).injective heq
  · intro κ hκ
    refine ⟨(permColorOn e).symm κ, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hκ ⊢
      exact (fullProperOn_permColorOn G e ((permColorOn e).symm κ)).mp (by simpa using hκ)
    · exact (permColorOn e).apply_symm_apply κ
  · intro κ _
    rw [map_prod]
    apply Finset.prod_congr rfl
    intro v _
    simp [permColorOn]





end FullOn


/-- The `31`-colour definition is the special case `σ = Fin 31` of the general
definition. -/
theorem fullChromPolyOn_fin31 :
    fullChromPolyOn (V := Fin 31) (σ := Fin 31) T = fullChromPoly T := rfl





section RestrictFin

variable {N : ℕ}


/-- The canonical embedding `Fin 31 → Fin N` for `N ≥ 31`. -/
def iotaN (hN : 31 ≤ N) : Fin 31 ↪ Fin N := Fin.castLEEmb hN



/-- Restriction of an `N`-colour polynomial to the first `31` colours: variables
with index `≥ 31` are set to zero. -/
noncomputable def restrictFin (_hN : 31 ≤ N) : Fin N → MvPolynomial (Fin 31) ℚ :=
  fun i => if h : i.val < 31 then MvPolynomial.X (⟨i.val, h⟩ : Fin 31) else 0














end RestrictFin

/-! ## Coefficient preservation for a general restriction `Fin m ↪ Fin n` -/

section KillMN

variable {m n : ℕ} (hmn : m ≤ n)


/-- The canonical embedding `Fin m → Fin n`. -/
def iotaMN : Fin m ↪ Fin n := Fin.castLEEmb hmn



/-- Restriction of an `n`-variable polynomial to the first `m` variables. -/
noncomputable def restrictMN (m : ℕ) : Fin n → MvPolynomial (Fin m) ℚ :=
  fun i => if h : i.val < m then MvPolynomial.X (⟨i.val, h⟩ : Fin m) else 0



/-- The corresponding algebra homomorphism. -/
noncomputable def killMN (m : ℕ) : MvPolynomial (Fin n) ℚ →ₐ[ℚ] MvPolynomial (Fin m) ℚ :=
  MvPolynomial.aeval (restrictMN (n := n) m)









































end KillMN

/-! ## The coefficient is independent of `N ≥ 31` -/

section BridgeFin

variable {N : ℕ}


/-- The `e`-basis coordinates of the `N`-colour chromatic symmetric function. -/
noncomputable def fullECoordsFin (_hN : 31 ≤ N) : MvPolynomial (Fin N) ℚ :=
  (MvPolynomial.esymmAlgEquiv (Fin N) ℚ (n := N) (Fintype.card_fin N)).symm
    ⟨fullChromPolyOn (σ := Fin N) T, fullChromPolyOn_isSymmetric T⟩


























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


/-- The 30 edges of `Li.T` as `(parent, child)` pairs, in `parOf` order. -/
def rootedEdges : List (Fin 31 × Fin 31) :=
  [(0,1)] ++
  [(0,2),(2,3)] ++
  [(0,4),(4,5),(5,6),(6,7),(7,8),(8,9),(9,10),(10,11),(11,12),(12,13),(13,14)] ++
  [(8,15)] ++
  [(0,16),(16,17),(17,18),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),
   (24,25),(25,26),(26,27),(27,28),(28,29),(29,30)]



/-- Edges of `Li.T` in the `LiBasic` order (for the table comparison). -/
def pathEdges' : List (Nat × Nat) :=
  [(0,1)] ++
  [(0,2),(2,3)] ++
  [(0,4),(4,5),(5,6),(6,7),(7,8),(8,9),(9,10),(10,11),(11,12),(12,13),(13,14)] ++
  [(8,15)] ++
  [(0,16),(16,17),(17,18),(18,19),(19,20),(20,21),(21,22),(22,23),(23,24),
   (24,25),(25,26),(26,27),(27,28),(28,29),(29,30)]



/-- The rooted table is the `LiBasic` table. -/
theorem rootedEdges_map_eq : rootedEdges.map (fun e => (e.1.val, e.2.val)) = pathEdges' := rfl














/-! ## Components as vertex bitmasks -/


/-- The 30 edges of `Li.T` as `(parent, child)` pairs of natural numbers. -/
def edgeTable : List (Nat × Nat) :=
  [(0, 1),
   (0, 2), (2, 3),
   (0, 4), (4, 5), (5, 6), (6, 7), (7, 8), (8, 9), (9, 10), (10, 11), (11, 12), (12, 13), (13, 14),
   (8, 15),
   (0, 16), (16, 17), (17, 18), (18, 19), (19, 20), (20, 21), (21, 22), (22, 23), (23, 24),
   (24, 25), (25, 26), (26, 27), (27, 28), (28, 29), (29, 30)]



/-- `edgeTable` is the rooted table with natural-number vertices. -/
theorem edgeTable_eq : edgeTable = rootedEdges.map (fun e => (e.1.val, e.2.val)) := rfl



/-- The initial list of singleton components, one per vertex, as `(vertex set, size)`. -/
@[reducible] def compList : Nat → List (Nat × Nat)
  | 0 => []
  | n + 1 => (1 <<< n, 1) :: compList n



/-- Remove the first component whose vertex set contains the bit `b`.
Returns `((0, 0), comps)` if no component contains `b`. -/
@[reducible] def extract (b : Nat) : List (Nat × Nat) → (Nat × Nat) × List (Nat × Nat)
  | [] => ((0, 0), [])
  | (m, s) :: rest =>
      if (m &&& b) = b then ((m, s), rest)
      else
        let (r, rest') := extract b rest
        (r, (m, s) :: rest')



/-- Union the components of vertices `u` and `v`. -/
@[reducible] def addEdge (comps : List (Nat × Nat)) (u v : Nat) : List (Nat × Nat) :=
  let (cu, rest) := extract (1 <<< u) comps
  let (cv, rest') := extract (1 <<< v) rest
  (cu.1 ||| cv.1, cu.2 + cv.2) :: rest'



/-- Process edges `i, i + 1, …, i + fuel - 1`; a set bit means the edge is cut. -/
@[reducible] def processEdgesAux : Nat → Nat → Nat → List (Nat × Nat) → List (Nat × Nat)
  | 0, _, _, comps => comps
  | fuel + 1, i, mask, comps =>
      let comps :=
        if mask.testBit i then comps
        else
          let (u, v) := edgeTable.getD i (0, 0)
          addEdge comps u v
      processEdgesAux fuel (i + 1) mask comps



/-- Process all 30 edges in increasing index order. -/
@[reducible] def processEdges (mask : Nat) : List (Nat × Nat) :=
  processEdgesAux 30 0 mask (compList 31)



/-- Insert `x` into a decreasing list. -/
@[reducible] def insertDesc (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys => if x ≥ y then x :: y :: ys else y :: insertDesc x ys



/-- Sort a list of natural numbers in decreasing order. -/
@[reducible] def sortDesc : List Nat → List Nat
  | [] => []
  | x :: xs => insertDesc x (sortDesc xs)



/-- The connected-component sizes of the spanning subgraph of `Li.T` obtained
by deleting the edges whose bits are set in `mask`, in decreasing order. -/
@[reducible] def sizes (mask : Nat) : List Nat :=
  sortDesc ((processEdges mask).map (fun p => p.2))


/-! ## Certificate rows -/


/-- A certificate row: a partition (decreasing, positive parts) and a cut mask. -/
abbrev Row := List Nat × Nat



/-- One row is correct when the checker's component sizes equal its partition. -/
@[reducible] def rowOk (r : Row) : Bool :=
  decide (sizes r.2 = r.1)



/-- All rows of a chunk are correct. -/
@[reducible] def chunkOk (rows : List Row) : Bool :=
  rows.all rowOk




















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


/-- Fueled version of the partition enumeration. -/
@[reducible] def partsAuxF : Nat → Nat → Nat → List (List Nat)
  | 0, n, _ => if n = 0 then [[]] else []
  | _ + 1, 0, _ => [[]]
  | _ + 1, _ + 1, 0 => []
  | fuel + 1, n + 1, k + 1 =>
      partsAuxF fuel (n + 1) k ++
        (if k < n + 1 then (partsAuxF fuel (n - k) (k + 1)).map (fun l => (k + 1) :: l) else [])



/-- Partitions of `n` with all parts at most `k`, in decreasing order. -/
def partsAux (n k : Nat) : List (List Nat) :=
  partsAuxF (n + k) n k



/-- A decreasing list of positive integers summing to `n`. -/
def IsPartitionOf (n : Nat) (p : List Nat) : Prop :=
  p.sum = n ∧ (∀ x ∈ p, 0 < x) ∧ p.Pairwise (· ≥ ·)



/-- If the maximum allowed part `k` occurs in a decreasing bounded list, it is
the head of the list. -/
lemma exists_cons_of_mem_max {k : Nat} {p : List Nat}
    (hdec : p.Pairwise (· ≥ ·)) (hbound : ∀ x ∈ p, x ≤ k)
    (hmem : k ∈ p) : ∃ rest, p = k :: rest := by
  cases p with
  | nil => simp at hmem
  | cons a t =>
    have ha_eq : a = k := by
      have hle : a ≤ k := hbound a (by simp)
      by_contra hne
      have hmem_t : k ∈ t := by
        rcases List.mem_cons.mp hmem with h | h
        · exact absurd h.symm hne
        · exact h
      have hge : a ≥ k := (List.pairwise_cons.mp hdec).1 k hmem_t
      omega
    exact ⟨t, by simp [ha_eq]⟩



/-- Completeness of the fueled enumeration. -/
theorem mem_partsAuxF : ∀ (fuel n k : Nat) (p : List Nat),
    n + k ≤ fuel →
    p.sum = n → (∀ x ∈ p, 0 < x) → p.Pairwise (· ≥ ·) →
    (∀ x ∈ p, x ≤ k) → p ∈ partsAuxF fuel n k := by
  intro fuel
  induction fuel with
  | zero =>
    intro n k p hnk hsum hpos hdec hbound
    have hn : n = 0 := by omega
    have hk : k = 0 := by omega
    subst hn
    subst hk
    cases p with
    | nil => simp [partsAuxF]
    | cons a t =>
      simp only [List.sum_cons] at hsum
      have ha : 0 < a := hpos a (by simp)
      omega
  | succ fuel ih =>
    intro n k p hnk hsum hpos hdec hbound
    cases n with
    | zero =>
      cases p with
      | nil => simp [partsAuxF]
      | cons a t =>
        simp only [List.sum_cons] at hsum
        have ha : 0 < a := hpos a (by simp)
        omega
    | succ n' =>
      cases k with
      | zero =>
        cases p with
        | nil => simp only [List.sum_nil] at hsum; omega
        | cons a t =>
          have ha : 0 < a := hpos a (by simp)
          have hle : a ≤ 0 := hbound a (by simp)
          omega
      | succ k' =>
        by_cases hm : k' + 1 ∈ p
        · rcases exists_cons_of_mem_max hdec hbound hm with ⟨rest, rfl⟩
          simp only [List.sum_cons] at hsum
          have hrest_sum : rest.sum = n' - k' := by omega
          have hrest_pos : ∀ x ∈ rest, 0 < x := by
            intro x hx
            exact hpos x (by simp [hx])
          have hrest_dec : rest.Pairwise (· ≥ ·) := (List.pairwise_cons.mp hdec).2
          have hrest_bound : ∀ x ∈ rest, x ≤ k' + 1 := by
            intro x hx
            exact hbound x (by simp [hx])
          have hmem_rest : rest ∈ partsAuxF fuel (n' - k') (k' + 1) :=
            ih (n' - k') (k' + 1) rest (by omega)
              hrest_sum hrest_pos hrest_dec hrest_bound
          have hk : k' < n' + 1 := by
            have := List.le_sum_of_mem hm
            omega
          simp only [partsAuxF, hk, ↓reduceIte, List.mem_append, List.mem_map]
          exact Or.inr ⟨rest, hmem_rest, rfl⟩
        · have hbound' : ∀ x ∈ p, x ≤ k' := by
            intro x hx
            have hle : x ≤ k' + 1 := hbound x hx
            have hne : x ≠ k' + 1 := by
              intro hxeq
              exact hm (hxeq ▸ hx)
            omega
          have hmem' : p ∈ partsAuxF fuel (n' + 1) k' :=
            ih (n' + 1) k' p (by omega) hsum hpos hdec hbound'
          simp only [partsAuxF, List.mem_append]
          exact Or.inl hmem'



/-- Every integer partition of `31` occurs in `partsAux 31 31`. -/
theorem partsAux_complete_31 {p : List Nat} (hp : IsPartitionOf 31 p) :
    p ∈ partsAux 31 31 := by
  rcases hp with ⟨hsum, hpos, hdec⟩
  unfold partsAux
  exact mem_partsAuxF 62 31 31 p (by decide) hsum hpos hdec (by
    intro x hx
    have := List.le_sum_of_mem hx
    omega)


end LiFinal
end

-- ===== from lean/Conjectures/LiPartitionsGraph.lean =====
section
set_option maxRecDepth 100000
set_option maxHeartbeats 0

open SimpleGraph

namespace LiFinal


/-- The bit belonging to a vertex. -/
def bitOf (v : Fin 31) : Nat := 1 <<< v.val



theorem rootedEdges_length : rootedEdges.length = 30 := rfl



/-- The edge with index `i`. -/
def edgeAt (i : Fin 30) : Fin 31 × Fin 31 :=
  rootedEdges[i.val]'(by rw [rootedEdges_length]; exact i.isLt)



theorem edgeAt_ne (i : Fin 30) : (edgeAt i).1 ≠ (edgeAt i).2 := by
  unfold edgeAt
  have := List.getElem_mem (l := rootedEdges) (n := i.val)
    (by rw [rootedEdges_length]; exact i.isLt)
  revert this
  generalize rootedEdges[i.val]'(by rw [rootedEdges_length]; exact i.isLt) = e
  intro he
  revert e
  decide



/-- The graph of the kept edges with index `< k`. -/
def prefixGraph (k : Nat) (hk : k ≤ 30) (mask : Nat) : SimpleGraph (Fin 31) where
  Adj u v :=
    ∃ i : Fin k,
      ¬ mask.testBit i.val ∧
        (((edgeAt (Fin.castLE hk i)).1 = u ∧ (edgeAt (Fin.castLE hk i)).2 = v) ∨
         ((edgeAt (Fin.castLE hk i)).1 = v ∧ (edgeAt (Fin.castLE hk i)).2 = u))
  symm := ⟨by
    intro u v h
    rcases h with ⟨i, hi, h | h⟩
    · exact ⟨i, hi, Or.inr h⟩
    · exact ⟨i, hi, Or.inl h⟩⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨i, hi, h | h⟩
    · exact edgeAt_ne (Fin.castLE hk i) (h.1.trans h.2.symm)
    · exact edgeAt_ne (Fin.castLE hk i) (h.1.trans h.2.symm)⟩



instance prefixGraphDecidable (k : Nat) (hk : k ≤ 30) (mask : Nat) :
    DecidableRel (prefixGraph k hk mask).Adj := by
  intro u v
  unfold prefixGraph
  infer_instance



/-- The cut graph of all 30 edges. -/
def cutGraph (mask : Nat) : SimpleGraph (Fin 31) :=
  prefixGraph 30 le_rfl mask



instance cutGraphDecidable (mask : Nat) : DecidableRel (cutGraph mask).Adj := by
  intro u v
  unfold cutGraph
  infer_instance















/-- `InMask m v` says that bit `v` is set in the mask `m`. -/
def InMask (m : Nat) (v : Fin 31) : Prop :=
  m.testBit v.val = true



instance (m : Nat) (v : Fin 31) : Decidable (InMask m v) := by
  unfold InMask
  infer_instance



/-- The set of vertices whose bit is set in the mask `m`. -/
def maskSet (m : Nat) : Finset (Fin 31) :=
  Finset.univ.filter (fun v => InMask m v)


















/-! ## The union-find representation invariant -/


/-- Every vertex belongs to a unique component mask. -/
def Covered (comps : List (Nat × Nat)) : Prop :=
  ∀ v : Fin 31, ∃! c : Nat × Nat, c ∈ comps ∧ v ∈ maskSet c.1



/-- Every component mask is nonempty. -/
def MasksNonempty (comps : List (Nat × Nat)) : Prop :=
  ∀ c ∈ comps, (maskSet c.1).Nonempty



/-- The stored size is the cardinality of the component mask. -/
def SizeCorrect (comps : List (Nat × Nat)) : Prop :=
  ∀ c ∈ comps, c.2 = (maskSet c.1).card



/-- Two vertices are in the same stored component. -/
def UF (comps : List (Nat × Nat)) (u v : Fin 31) : Prop :=
  ∃ c ∈ comps, u ∈ maskSet c.1 ∧ v ∈ maskSet c.1



/-- The union-find state comps represents the graph H. -/
def Represents (comps : List (Nat × Nat)) (H : SimpleGraph (Fin 31)) : Prop :=
  comps.Nodup ∧ Covered comps ∧ MasksNonempty comps ∧ SizeCorrect comps ∧
    (∀ u v : Fin 31, UF comps u v ↔ H.Reachable u v)































































































/-- The adjacency relation of ddEdgeGraph. -/
def addEdgeRel (H : SimpleGraph (Fin 31)) (u v : Fin 31) (x y : Fin 31) : Prop :=
  H.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)



/-- Add one undirected edge {u, v} (u ≠ v) to a graph. -/
def addEdgeGraph (H : SimpleGraph (Fin 31)) (u v : Fin 31) (huv : u ≠ v) :
    SimpleGraph (Fin 31) where
  Adj x y := H.Adj x y ∨ (x = u ∧ y = v) ∨ (x = v ∧ y = u)
  symm := ⟨by
    intro x y h
    rcases h with h | h | h
    · exact Or.inl (H.symm.symm x y h)
    · exact Or.inr (Or.inr ⟨h.2, h.1⟩)
    · exact Or.inr (Or.inl ⟨h.2, h.1⟩)⟩
  loopless := ⟨by
    intro x h
    rcases h with h | h | h
    · exact H.loopless.irrefl x h
    · exact huv (h.1.symm.trans h.2)
    · exact huv (h.2.symm.trans h.1)⟩







theorem addEdgeGraph_adj (H : SimpleGraph (Fin 31)) (u v : Fin 31) (huv : u ≠ v)
    (x y : Fin 31) : (addEdgeGraph H u v huv).Adj x y ↔ addEdgeRel H u v x y := Iff.rfl










theorem edgeAt_castLE_last (i : Nat) (hi : i < 30) (hk : i + 1 ≤ 30) :
    edgeAt (Fin.castLE hk (Fin.last i)) = edgeAt ⟨i, hi⟩ := rfl



theorem edgeAt_castLE_castSucc {i : Nat} (hi : i < 30) (hk : i + 1 ≤ 30)
    (j : Fin i) :
    edgeAt (Fin.castLE hk (Fin.castSucc j)) = edgeAt (Fin.castLE (by omega) j) := rfl



































/-- The one-edge step of the checker: cut the edge or union its endpoints. -/
def stepEdge (i : Nat) (mask : Nat) (comps : List (Nat × Nat)) : List (Nat × Nat) :=
  if mask.testBit i then comps
  else
    let (u, v) := edgeTable.getD i (0, 0)
    addEdge comps u v



theorem processEdgesAux_one (i : Nat) (mask : Nat) (comps : List (Nat × Nat)) :
    processEdgesAux 1 i mask comps = stepEdge i mask comps := rfl



























noncomputable def suppFinset (H : SimpleGraph (Fin 31)) (C : H.ConnectedComponent) :
    Finset (Fin 31) := by
  classical
  exact Finset.univ.filter (fun v => v ∈ C.supp)



noncomputable def componentCard (H : SimpleGraph (Fin 31)) (C : H.ConnectedComponent) : Nat :=
  (suppFinset H C).card






noncomputable def compOf (comps : List (Nat × Nat)) (H : SimpleGraph (Fin 31))
    (hne : MasksNonempty comps) (c : Nat × Nat) (hc : c ∈ comps) : H.ConnectedComponent :=
  H.connectedComponentMk (Classical.choose (hne c hc))















noncomputable def compListOf (comps : List (Nat × Nat)) (H : SimpleGraph (Fin 31))
    (hne : MasksNonempty comps) : List H.ConnectedComponent :=
  comps.attach.map (fun c => compOf comps H hne c.1 c.2)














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


/-- Certificate rows 0..499. -/
def data00 : List Row := [
  ([1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1073741823),
  ([2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 536870911),
  ([2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 402653183),
  ([2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 369098751),
  ([2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 360710143),
  ([2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 358612991),
  ([2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 358088703),
  ([2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 357957631),
  ([2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 357924863),
  ([2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 357908479),
  ([2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 357900287),
  ([2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 357898239),
  ([2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 357897727),
  ([2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 357897663),
  ([2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1], 357897647),
  ([2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1], 357897643),
  ([3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 268435455),
  ([3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 201326591),
  ([3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 184549375),
  ([3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 180355071),
  ([3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 179306495),
  ([3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 179044351),
  ([3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 178978815),
  ([3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 178962431),
  ([3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 178954239),
  ([3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 178952191),
  ([3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 178951679),
  ([3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 178951615),
  ([3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1], 178951599),
  ([3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1], 178951595),
  ([3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], 178951594),
  ([3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 167772159),
  ([3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 159383551),
  ([3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 157286399),
  ([3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 156762111),
  ([3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 156631039),
  ([3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 156598271),
  ([3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 156581887),
  ([3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 156573695),
  ([3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 156571647),
  ([3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 156571135),
  ([3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 156571071),
  ([3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1], 156571055),
  ([3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1], 156571051),
  ([3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 155189247),
  ([3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 154140671),
  ([3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 153878527),
  ([3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 153812991),
  ([3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 153796607),
  ([3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 153788415),
  ([3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 153786367),
  ([3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 153785855),
  ([3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 153785791),
  ([3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1], 153785775),
  ([3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1], 153785771),
  ([3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], 153785770),
  ([3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 153616383),
  ([3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 153485311),
  ([3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 153452543),
  ([3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 153436159),
  ([3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 153427967),
  ([3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 153425919),
  ([3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 153425407),
  ([3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 153425343),
  ([3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1], 153425327),
  ([3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1], 153425323),
  ([3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 153419775),
  ([3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 153403391),
  ([3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 153395199),
  ([3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 153393151),
  ([3, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 153392639),
  ([3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 153392575),
  ([3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1], 153392559),
  ([3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1], 153392555),
  ([3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2], 153392554),
  ([3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 153403135),
  ([3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 153391103),
  ([3, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 153390079),
  ([3, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 153390015),
  ([3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1], 153389999),
  ([3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1], 153389995),
  ([3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1], 153389994),
  ([3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 153390847),
  ([3, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 153389567),
  ([3, 3, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1], 153389503),
  ([3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1], 153389487),
  ([3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1], 153389483),
  ([3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2], 153389482),
  ([3, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1], 153389439),
  ([3, 3, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1], 153389407),
  ([3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1], 153389399),
  ([3, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2, 1], 153389395),
  ([3, 3, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1], 153389391),
  ([3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 1, 1], 153389387),
  ([3, 3, 3, 3, 3, 3, 3, 3, 3, 2, 2], 153389386),
  ([3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 1], 153389385),
  ([4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 134217727),
  ([4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 100663295),
  ([4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 92274687),
  ([4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 90177535),
  ([4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 89653247),
  ([4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 89522175),
  ([4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 89489407),
  ([4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 89473023),
  ([4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 89464831),
  ([4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 89462783),
  ([4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 89462271),
  ([4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 89462207),
  ([4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1], 89462191),
  ([4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1], 89462187),
  ([4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 83886079),
  ([4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 79691775),
  ([4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 78643199),
  ([4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 78381055),
  ([4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 78315519),
  ([4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 78299135),
  ([4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 78290943),
  ([4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 78288895),
  ([4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 78288383),
  ([4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 78288319),
  ([4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1], 78288303),
  ([4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1], 78288299),
  ([4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], 78288298),
  ([4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 77594623),
  ([4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 77070335),
  ([4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 76939263),
  ([4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 76906495),
  ([4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 76890111),
  ([4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 76881919),
  ([4, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 76879871),
  ([4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 76879359),
  ([4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 76879295),
  ([4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1], 76879279),
  ([4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1], 76879275),
  ([4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 76808191),
  ([4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 76742655),
  ([4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 76726271),
  ([4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 76718079),
  ([4, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 76716031),
  ([4, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 76715519),
  ([4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 76715455),
  ([4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1], 76715439),
  ([4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1], 76715435),
  ([4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2], 76715434),
  ([4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 76709887),
  ([4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 76693503),
  ([4, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 76685311),
  ([4, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 76683263),
  ([4, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 76682751),
  ([4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 76682687),
  ([4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1], 76682671),
  ([4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1], 76682667),
  ([4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 76693247),
  ([4, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 76681215),
  ([4, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 76680191),
  ([4, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1], 76680127),
  ([4, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1], 76680111),
  ([4, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1], 76680107),
  ([4, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2], 76712362),
  ([4, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1], 76680959),
  ([4, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1], 76679679),
  ([4, 3, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1], 76679615),
  ([4, 3, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1], 76679599),
  ([4, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1], 76679595),
  ([4, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1], 76679551),
  ([4, 3, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1], 76679519),
  ([4, 3, 3, 3, 3, 3, 3, 3, 2, 2, 1, 1], 76679515),
  ([4, 3, 3, 3, 3, 3, 3, 3, 2, 2, 2], 76712266),
  ([4, 3, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1], 76679503),
  ([4, 3, 3, 3, 3, 3, 3, 3, 3, 2, 1], 76679499),
  ([4, 3, 3, 3, 3, 3, 3, 3, 3, 3], 153389384),
  ([4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 75497471),
  ([4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 73400319),
  ([4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 72876031),
  ([4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 72744959),
  ([4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 72712191),
  ([4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 72695807),
  ([4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 72687615),
  ([4, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 72685567),
  ([4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 72685055),
  ([4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 72684991),
  ([4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1], 72684975),
  ([4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1], 72684971),
  ([4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 72351743),
  ([4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 72089599),
  ([4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 72024063),
  ([4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 72007679),
  ([4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 71999487),
  ([4, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 71997439),
  ([4, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 71996927),
  ([4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 71996863),
  ([4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1], 71996847),
  ([4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1], 71996843),
  ([4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], 71996842),
  ([4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 71958527),
  ([4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 71925759),
  ([4, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 71909375),
  ([4, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 71901183),
  ([4, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 71899135),
  ([4, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 71898623),
  ([4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 71898559),
  ([4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1], 71898543),
  ([4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1], 71898539),
  ([4, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 71925751),
  ([4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 71909119),
  ([4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 71897087),
  ([4, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 71896063),
  ([4, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 71895999),
  ([4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1], 71895983),
  ([4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1], 71895979),
  ([4, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2], 71898538),
  ([4, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 71909111),
  ([4, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 71896831),
  ([4, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1], 71895551),
  ([4, 4, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1], 71895487),
  ([4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1], 71895471),
  ([4, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1], 71895467),
  ([4, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 71896823),
  ([4, 4, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1], 71895423),
  ([4, 4, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1], 71895391),
  ([4, 4, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1], 71895387),
  ([4, 4, 3, 3, 3, 3, 3, 2, 2, 2, 2], 71895466),
  ([4, 4, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1], 71895415),
  ([4, 4, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1], 71895375),
  ([4, 4, 3, 3, 3, 3, 3, 3, 2, 2, 1], 71895371),
  ([4, 4, 3, 3, 3, 3, 3, 3, 3, 1, 1], 71895373),
  ([4, 4, 3, 3, 3, 3, 3, 3, 3, 2], 71895370),
  ([4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 71827455),
  ([4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 71696383),
  ([4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 71663615),
  ([4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 71647231),
  ([4, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 71639039),
  ([4, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 71636991),
  ([4, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 71636479),
  ([4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 71636415),
  ([4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1], 71636399),
  ([4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1], 71636395),
  ([4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 71630847),
  ([4, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 71614463),
  ([4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 71606271),
  ([4, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 71604223),
  ([4, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 71603711),
  ([4, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 71603647),
  ([4, 4, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1], 71603631),
  ([4, 4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1], 71603627),
  ([4, 4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2], 71603626),
  ([4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 71614207),
  ([4, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 71602175),
  ([4, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 71601151),
  ([4, 4, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 71601087),
  ([4, 4, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1], 71601071),
  ([4, 4, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1], 71601067),
  ([4, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2, 1], 71601066),
  ([4, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 71601919),
  ([4, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 71600639),
  ([4, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1], 71600575),
  ([4, 4, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1], 71600559),
  ([4, 4, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1], 71600555),
  ([4, 4, 4, 3, 3, 3, 2, 2, 2, 2, 2], 71600554),
  ([4, 4, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1], 71600511),
  ([4, 4, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1], 71600479),
  ([4, 4, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1], 71600471),
  ([4, 4, 4, 3, 3, 3, 3, 2, 2, 2, 1], 71600467),
  ([4, 4, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1], 71600463),
  ([4, 4, 4, 3, 3, 3, 3, 3, 2, 1, 1], 71600459),
  ([4, 4, 4, 3, 3, 3, 3, 3, 2, 2], 71600458),
  ([4, 4, 4, 3, 3, 3, 3, 3, 3, 1], 71600457),
  ([4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 71598079),
  ([4, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 71581695),
  ([4, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 71573503),
  ([4, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 71571455),
  ([4, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 71570943),
  ([4, 4, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 71570879),
  ([4, 4, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1], 71570863),
  ([4, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2, 1], 71570859),
  ([4, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 71581439),
  ([4, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 71569407),
  ([4, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 71568383),
  ([4, 4, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1], 71568319),
  ([4, 4, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1], 71568303),
  ([4, 4, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1], 71568299),
  ([4, 4, 4, 4, 3, 2, 2, 2, 2, 2, 2], 71599530),
  ([4, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1], 71569151),
  ([4, 4, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1], 71567871),
  ([4, 4, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1], 71567807),
  ([4, 4, 4, 4, 3, 3, 2, 2, 2, 1, 1, 1], 71567791),
  ([4, 4, 4, 4, 3, 3, 2, 2, 2, 2, 1], 71567787),
  ([4, 4, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1], 71567743),
  ([4, 4, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1], 71567711),
  ([4, 4, 4, 4, 3, 3, 3, 2, 2, 1, 1], 71567707),
  ([4, 4, 4, 4, 3, 3, 3, 2, 2, 2], 71599434),
  ([4, 4, 4, 4, 3, 3, 3, 3, 1, 1, 1], 71567695),
  ([4, 4, 4, 4, 3, 3, 3, 3, 2, 1], 71567691),
  ([4, 4, 4, 4, 3, 3, 3, 3, 3], 71600456),
  ([4, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 71580927),
  ([4, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 71567359),
  ([4, 4, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1], 71566847),
  ([4, 4, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1], 71566783),
  ([4, 4, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1], 71566767),
  ([4, 4, 4, 4, 4, 2, 2, 2, 2, 2, 1], 71566763),
  ([4, 4, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1], 71567103),
  ([4, 4, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1], 71566719),
  ([4, 4, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1], 71566687),
  ([4, 4, 4, 4, 4, 3, 2, 2, 2, 1, 1], 71566683),
  ([4, 4, 4, 4, 4, 3, 2, 2, 2, 2], 71599274),
  ([4, 4, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1], 71567007),
  ([4, 4, 4, 4, 4, 3, 3, 2, 1, 1, 1], 71566671),
  ([4, 4, 4, 4, 4, 3, 3, 2, 2, 1], 71566667),
  ([4, 4, 4, 4, 4, 3, 3, 3, 1, 1], 71599253),
  ([4, 4, 4, 4, 4, 3, 3, 3, 2], 71599250),
  ([4, 4, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1], 71566591),
  ([4, 4, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1], 71566527),
  ([4, 4, 4, 4, 4, 4, 2, 2, 1, 1, 1], 71566511),
  ([4, 4, 4, 4, 4, 4, 2, 2, 2, 1], 71566507),
  ([4, 4, 4, 4, 4, 4, 3, 1, 1, 1, 1], 71566495),
  ([4, 4, 4, 4, 4, 4, 3, 2, 1, 1], 71566491),
  ([4, 4, 4, 4, 4, 4, 3, 2, 2], 71599242),
  ([4, 4, 4, 4, 4, 4, 3, 3, 1], 71599241),
  ([4, 4, 4, 4, 4, 4, 4, 1, 1, 1], 71566479),
  ([4, 4, 4, 4, 4, 4, 4, 2, 1], 71566475),
  ([4, 4, 4, 4, 4, 4, 4, 3], 71599240),
  ([5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 67108863),
  ([5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 50331647),
  ([5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 46137343),
  ([5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 45088767),
  ([5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 44826623),
  ([5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 44761087),
  ([5, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 44744703),
  ([5, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 44736511),
  ([5, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 44734463),
  ([5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 44733951),
  ([5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 44733887),
  ([5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1], 44733871),
  ([5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1], 44733867),
  ([5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], 44733866),
  ([5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 41943039),
  ([5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 39845887),
  ([5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 39321599),
  ([5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 39190527),
  ([5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 39157759),
  ([5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 39141375),
  ([5, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 39133183),
  ([5, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 39131135),
  ([5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 39130623),
  ([5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 39130559),
  ([5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1], 39130543),
  ([5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1], 39130539),
  ([5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 38797311),
  ([5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 38535167),
  ([5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 38469631),
  ([5, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 38453247),
  ([5, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 38445055),
  ([5, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 38443007),
  ([5, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 38442495),
  ([5, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 38442431),
  ([5, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1], 38442415),
  ([5, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1], 38442411),
  ([5, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], 38442410),
  ([5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 38404095),
  ([5, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 38371327),
  ([5, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 38354943),
  ([5, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 38346751),
  ([5, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 38344703),
  ([5, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 38344191),
  ([5, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 38344127),
  ([5, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1], 38344111),
  ([5, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1], 38344107),
  ([5, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 38371319),
  ([5, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 38354687),
  ([5, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 38342655),
  ([5, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 38341631),
  ([5, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 38341567),
  ([5, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1], 38341551),
  ([5, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1], 38341547),
  ([5, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2], 38344106),
  ([5, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 38354679),
  ([5, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 38342399),
  ([5, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1], 38341119),
  ([5, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1], 38341055),
  ([5, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1], 38341039),
  ([5, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1], 38341035),
  ([5, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 38342391),
  ([5, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1], 38340991),
  ([5, 3, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1], 38340959),
  ([5, 3, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1], 38340955),
  ([5, 3, 3, 3, 3, 3, 3, 2, 2, 2, 2], 38341034),
  ([5, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1], 38340983),
  ([5, 3, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1], 38340943),
  ([5, 3, 3, 3, 3, 3, 3, 3, 2, 2, 1], 38340939),
  ([5, 3, 3, 3, 3, 3, 3, 3, 3, 1, 1], 38340941),
  ([5, 3, 3, 3, 3, 3, 3, 3, 3, 2], 38340938),
  ([5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 37748735),
  ([5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 36700159),
  ([5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 36438015),
  ([5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 36372479),
  ([5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 36356095),
  ([5, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 36347903),
  ([5, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 36345855),
  ([5, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 36345343),
  ([5, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 36345279),
  ([5, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1], 36345263),
  ([5, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1], 36345259),
  ([5, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], 36345258),
  ([5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 36175871),
  ([5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 36044799),
  ([5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 36012031),
  ([5, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 35995647),
  ([5, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 35987455),
  ([5, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 35985407),
  ([5, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 35984895),
  ([5, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 35984831),
  ([5, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1], 35984815),
  ([5, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1], 35984811),
  ([5, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 35979263),
  ([5, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 35962879),
  ([5, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 35954687),
  ([5, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 35952639),
  ([5, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 35952127),
  ([5, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 35952063),
  ([5, 4, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1], 35952047),
  ([5, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1], 35952043),
  ([5, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2], 35952042),
  ([5, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 35962623),
  ([5, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 35950591),
  ([5, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 35949567),
  ([5, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 35949503),
  ([5, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1], 35949487),
  ([5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1], 35949483),
  ([5, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1], 35949482),
  ([5, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 35950335),
  ([5, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 35949055),
  ([5, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1], 35948991),
  ([5, 4, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1], 35948975),
  ([5, 4, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1], 35948971),
  ([5, 4, 3, 3, 3, 3, 2, 2, 2, 2, 2], 35948970),
  ([5, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1], 35948927),
  ([5, 4, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1], 35948895),
  ([5, 4, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1], 35948887),
  ([5, 4, 3, 3, 3, 3, 3, 2, 2, 2, 1], 35948883),
  ([5, 4, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1], 35948879),
  ([5, 4, 3, 3, 3, 3, 3, 3, 2, 1, 1], 35948875),
  ([5, 4, 3, 3, 3, 3, 3, 3, 2, 2], 35948874),
  ([5, 4, 3, 3, 3, 3, 3, 3, 3, 1], 35948873),
  ([5, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 35913727),
  ([5, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 35848191),
  ([5, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 35831807),
  ([5, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 35823615),
  ([5, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 35821567),
  ([5, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 35821055),
  ([5, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 35820991),
  ([5, 4, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1], 35820975),
  ([5, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1], 35820971),
  ([5, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2], 35820970),
  ([5, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 35815423),
  ([5, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 35799039),
  ([5, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 35790847),
  ([5, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 35788799),
  ([5, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 35788287),
  ([5, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 35788223),
  ([5, 4, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1], 35788207),
  ([5, 4, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1], 35788203),
  ([5, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 35798783),
  ([5, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 35786751),
  ([5, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 35785727),
  ([5, 4, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1], 35785663),
  ([5, 4, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1], 35785647),
  ([5, 4, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1], 35785643),
  ([5, 4, 4, 3, 3, 2, 2, 2, 2, 2, 2], 35817898),
  ([5, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1], 35786495),
  ([5, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1], 35785215),
  ([5, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1], 35785151),
  ([5, 4, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1], 35785135),
  ([5, 4, 4, 3, 3, 3, 2, 2, 2, 2, 1], 35785131),
  ([5, 4, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1], 35785087),
  ([5, 4, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1], 35785055),
  ([5, 4, 4, 3, 3, 3, 3, 2, 2, 1, 1], 35785051),
  ([5, 4, 4, 3, 3, 3, 3, 2, 2, 2], 35817802),
  ([5, 4, 4, 3, 3, 3, 3, 3, 1, 1, 1], 35785039),
  ([5, 4, 4, 3, 3, 3, 3, 3, 2, 1], 35785035),
  ([5, 4, 4, 3, 3, 3, 3, 3, 3], 35948872),
  ([5, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 35815415),
  ([5, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 35799031),
  ([5, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 35790839),
  ([5, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 35788791),
  ([5, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 35788279),
  ([5, 4, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1], 35788215),
  ([5, 4, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1], 35788205),
  ([5, 4, 4, 4, 2, 2, 2, 2, 2, 2, 2], 35788202),
  ([5, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 35798271),
  ([5, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 35784703),
  ([5, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1], 35784191),
  ([5, 4, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1], 35784127),
  ([5, 4, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1], 35784111),
  ([5, 4, 4, 4, 3, 2, 2, 2, 2, 2, 1], 35784107),
  ([5, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 35784447),
  ([5, 4, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1], 35784063),
  ([5, 4, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1], 35784031),
  ([5, 4, 4, 4, 3, 3, 2, 2, 2, 1, 1], 35784027),
  ([5, 4, 4, 4, 3, 3, 2, 2, 2, 2], 35785130),
  ([5, 4, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1], 35784351)
]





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


/-- Certificate rows 500..999. -/
def data01 : List Row := [
  ([5, 4, 4, 4, 3, 3, 3, 2, 1, 1, 1], 35784015),
  ([5, 4, 4, 4, 3, 3, 3, 2, 2, 1], 35784011),
  ([5, 4, 4, 4, 3, 3, 3, 3, 1, 1], 35785037),
  ([5, 4, 4, 4, 3, 3, 3, 3, 2], 35785034),
  ([5, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 35798263),
  ([5, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1], 35784695),
  ([5, 4, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1], 35784183),
  ([5, 4, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1], 35784119),
  ([5, 4, 4, 4, 4, 2, 2, 2, 2, 1, 1], 35784109),
  ([5, 4, 4, 4, 4, 2, 2, 2, 2, 2], 35784106),
  ([5, 4, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1], 35783935),
  ([5, 4, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1], 35783871),
  ([5, 4, 4, 4, 4, 3, 2, 2, 1, 1, 1], 35783855),
  ([5, 4, 4, 4, 4, 3, 2, 2, 2, 1], 35783851),
  ([5, 4, 4, 4, 4, 3, 3, 1, 1, 1, 1], 35783839),
  ([5, 4, 4, 4, 4, 3, 3, 2, 1, 1], 35783835),
  ([5, 4, 4, 4, 4, 3, 3, 2, 2], 35784010),
  ([5, 4, 4, 4, 4, 3, 3, 3, 1], 35947657),
  ([5, 4, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1], 35783927),
  ([5, 4, 4, 4, 4, 4, 2, 1, 1, 1, 1], 35783863),
  ([5, 4, 4, 4, 4, 4, 2, 2, 1, 1], 35783853),
  ([5, 4, 4, 4, 4, 4, 2, 2, 2], 35783850),
  ([5, 4, 4, 4, 4, 4, 3, 1, 1, 1], 35783823),
  ([5, 4, 4, 4, 4, 4, 3, 2, 1], 35783819),
  ([5, 4, 4, 4, 4, 4, 3, 3], 35947656),
  ([5, 4, 4, 4, 4, 4, 4, 1, 1], 35783821),
  ([5, 4, 4, 4, 4, 4, 4, 2], 35783818),
  ([5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 35651583),
  ([5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 35127295),
  ([5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 34996223),
  ([5, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 34963455),
  ([5, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 34947071),
  ([5, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 34938879),
  ([5, 5, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 34936831),
  ([5, 5, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 34936319),
  ([5, 5, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 34936255),
  ([5, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1], 34936239),
  ([5, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1], 34936235),
  ([5, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 34865151),
  ([5, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 34799615),
  ([5, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 34783231),
  ([5, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 34775039),
  ([5, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 34772991),
  ([5, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 34772479),
  ([5, 5, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 34772415),
  ([5, 5, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1], 34772399),
  ([5, 5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1], 34772395),
  ([5, 5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2], 34772394),
  ([5, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 34766847),
  ([5, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 34750463),
  ([5, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 34742271),
  ([5, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 34740223),
  ([5, 5, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 34739711),
  ([5, 5, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 34739647),
  ([5, 5, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1], 34739631),
  ([5, 5, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1], 34739627),
  ([5, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 34750207),
  ([5, 5, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 34738175),
  ([5, 5, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 34737151),
  ([5, 5, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1], 34737087),
  ([5, 5, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1], 34737071),
  ([5, 5, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1], 34737067),
  ([5, 5, 3, 3, 3, 2, 2, 2, 2, 2, 2], 34769322),
  ([5, 5, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1], 34737919),
  ([5, 5, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1], 34736639),
  ([5, 5, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1], 34736575),
  ([5, 5, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1], 34736559),
  ([5, 5, 3, 3, 3, 3, 2, 2, 2, 2, 1], 34736555),
  ([5, 5, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1], 34736511),
  ([5, 5, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1], 34736479),
  ([5, 5, 3, 3, 3, 3, 3, 2, 2, 1, 1], 34736475),
  ([5, 5, 3, 3, 3, 3, 3, 2, 2, 2], 34769226),
  ([5, 5, 3, 3, 3, 3, 3, 3, 1, 1, 1], 34736463),
  ([5, 5, 3, 3, 3, 3, 3, 3, 2, 1], 34736459),
  ([5, 5, 3, 3, 3, 3, 3, 3, 3], 38340936),
  ([5, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 34734079),
  ([5, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 34701311),
  ([5, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 34684927),
  ([5, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 34676735),
  ([5, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 34674687),
  ([5, 5, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 34674175),
  ([5, 5, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 34674111),
  ([5, 5, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1], 34674095),
  ([5, 5, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1], 34674091),
  ([5, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 34701303),
  ([5, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 34684671),
  ([5, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 34672639),
  ([5, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 34671615),
  ([5, 5, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 34671551),
  ([5, 5, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1], 34671535),
  ([5, 5, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1], 34671531),
  ([5, 5, 4, 3, 2, 2, 2, 2, 2, 2, 2], 34674090),
  ([5, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 34684663),
  ([5, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 34672383),
  ([5, 5, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1], 34671103),
  ([5, 5, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1], 34671039),
  ([5, 5, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1], 34671023),
  ([5, 5, 4, 3, 3, 2, 2, 2, 2, 2, 1], 34671019),
  ([5, 5, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 34672375),
  ([5, 5, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1], 34670975),
  ([5, 5, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1], 34670943),
  ([5, 5, 4, 3, 3, 3, 2, 2, 2, 1, 1], 34670939),
  ([5, 5, 4, 3, 3, 3, 2, 2, 2, 2], 34671018),
  ([5, 5, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1], 34670967),
  ([5, 5, 4, 3, 3, 3, 3, 2, 1, 1, 1], 34670927),
  ([5, 5, 4, 3, 3, 3, 3, 2, 2, 1], 34670923),
  ([5, 5, 4, 3, 3, 3, 3, 3, 1, 1], 34670925),
  ([5, 5, 4, 3, 3, 3, 3, 3, 2], 34670922),
  ([5, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 34701287),
  ([5, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 34684159),
  ([5, 5, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 34670591),
  ([5, 5, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 34670079),
  ([5, 5, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1], 34670015),
  ([5, 5, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1], 34669999),
  ([5, 5, 4, 4, 2, 2, 2, 2, 2, 2, 1], 34669995),
  ([5, 5, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 34684151),
  ([5, 5, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 34670335),
  ([5, 5, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1], 34669951),
  ([5, 5, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1], 34669919),
  ([5, 5, 4, 4, 3, 2, 2, 2, 2, 1, 1], 34669915),
  ([5, 5, 4, 4, 3, 2, 2, 2, 2, 2], 34669994),
  ([5, 5, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1], 34670327),
  ([5, 5, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1], 34669943),
  ([5, 5, 4, 4, 3, 3, 2, 2, 1, 1, 1], 34669903),
  ([5, 5, 4, 4, 3, 3, 2, 2, 2, 1], 34669899),
  ([5, 5, 4, 4, 3, 3, 3, 1, 1, 1, 1], 34670231),
  ([5, 5, 4, 4, 3, 3, 3, 2, 1, 1], 34669901),
  ([5, 5, 4, 4, 3, 3, 3, 2, 2], 34669898),
  ([5, 5, 4, 4, 3, 3, 3, 3, 1], 34670921),
  ([5, 5, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1], 34684135),
  ([5, 5, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1], 34669823),
  ([5, 5, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1], 34669759),
  ([5, 5, 4, 4, 4, 2, 2, 2, 1, 1, 1], 34669743),
  ([5, 5, 4, 4, 4, 2, 2, 2, 2, 1], 34669739),
  ([5, 5, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1], 34669815),
  ([5, 5, 4, 4, 4, 3, 2, 1, 1, 1, 1], 34669727),
  ([5, 5, 4, 4, 4, 3, 2, 2, 1, 1], 34669723),
  ([5, 5, 4, 4, 4, 3, 2, 2, 2], 34669738),
  ([5, 5, 4, 4, 4, 3, 3, 1, 1, 1], 34669719),
  ([5, 5, 4, 4, 4, 3, 3, 2, 1], 34669715),
  ([5, 5, 4, 4, 4, 3, 3, 3], 35947080),
  ([5, 5, 4, 4, 4, 4, 1, 1, 1, 1, 1], 34669799),
  ([5, 5, 4, 4, 4, 4, 2, 1, 1, 1], 34669711),
  ([5, 5, 4, 4, 4, 4, 2, 2, 1], 34669707),
  ([5, 5, 4, 4, 4, 4, 3, 1, 1], 34669709),
  ([5, 5, 4, 4, 4, 4, 3, 2], 34669706),
  ([5, 5, 4, 4, 4, 4, 4, 1], 34669705),
  ([5, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 34668543),
  ([5, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 34652159),
  ([5, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 34643967),
  ([5, 5, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 34641919),
  ([5, 5, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 34641407),
  ([5, 5, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 34641343),
  ([5, 5, 5, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1], 34641327),
  ([5, 5, 5, 2, 2, 2, 2, 2, 2, 2, 1, 1], 34641323),
  ([5, 5, 5, 2, 2, 2, 2, 2, 2, 2, 2], 34641322),
  ([5, 5, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 34651903),
  ([5, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 34639871),
  ([5, 5, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 34638847),
  ([5, 5, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 34638783),
  ([5, 5, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1], 34638767),
  ([5, 5, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1], 34638763),
  ([5, 5, 5, 3, 2, 2, 2, 2, 2, 2, 1], 34638762),
  ([5, 5, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 34639615),
  ([5, 5, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 34638335),
  ([5, 5, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1], 34638271),
  ([5, 5, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1], 34638255),
  ([5, 5, 5, 3, 3, 2, 2, 2, 2, 1, 1], 34638251),
  ([5, 5, 5, 3, 3, 2, 2, 2, 2, 2], 34638250),
  ([5, 5, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1], 34638207),
  ([5, 5, 5, 3, 3, 3, 2, 1, 1, 1, 1, 1], 34638175),
  ([5, 5, 5, 3, 3, 3, 2, 2, 1, 1, 1], 34638167),
  ([5, 5, 5, 3, 3, 3, 2, 2, 2, 1], 34638163),
  ([5, 5, 5, 3, 3, 3, 3, 1, 1, 1, 1], 34638159),
  ([5, 5, 5, 3, 3, 3, 3, 2, 1, 1], 34638155),
  ([5, 5, 5, 3, 3, 3, 3, 2, 2], 34638154),
  ([5, 5, 5, 3, 3, 3, 3, 3, 1], 34638153),
  ([5, 5, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 34651391),
  ([5, 5, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 34637823),
  ([5, 5, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 34637311),
  ([5, 5, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1], 34637247),
  ([5, 5, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1], 34637231),
  ([5, 5, 5, 4, 2, 2, 2, 2, 2, 1, 1], 34637227),
  ([5, 5, 5, 4, 2, 2, 2, 2, 2, 2], 34637226),
  ([5, 5, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1], 34637567),
  ([5, 5, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1], 34637183),
  ([5, 5, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1], 34637151),
  ([5, 5, 5, 4, 3, 2, 2, 2, 1, 1, 1], 34637143),
  ([5, 5, 5, 4, 3, 2, 2, 2, 2, 1], 34637139),
  ([5, 5, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1], 34637471),
  ([5, 5, 5, 4, 3, 3, 2, 1, 1, 1, 1], 34637135),
  ([5, 5, 5, 4, 3, 3, 2, 2, 1, 1], 34637131),
  ([5, 5, 5, 4, 3, 3, 2, 2, 2], 34637130),
  ([5, 5, 5, 4, 3, 3, 3, 1, 1, 1], 34637461),
  ([5, 5, 5, 4, 3, 3, 3, 2, 1], 34637129),
  ([5, 5, 5, 4, 3, 3, 3, 3], 34638152),
  ([5, 5, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1], 34637055),
  ([5, 5, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1], 34636991),
  ([5, 5, 5, 4, 4, 2, 2, 1, 1, 1, 1], 34636975),
  ([5, 5, 5, 4, 4, 2, 2, 2, 1, 1], 34636971),
  ([5, 5, 5, 4, 4, 2, 2, 2, 2], 34636970),
  ([5, 5, 5, 4, 4, 3, 1, 1, 1, 1, 1], 34636959),
  ([5, 5, 5, 4, 4, 3, 2, 1, 1, 1], 34636951),
  ([5, 5, 5, 4, 4, 3, 2, 2, 1], 34636947),
  ([5, 5, 5, 4, 4, 3, 3, 1, 1], 34636949),
  ([5, 5, 5, 4, 4, 3, 3, 2], 34636946),
  ([5, 5, 5, 4, 4, 4, 1, 1, 1, 1], 34636943),
  ([5, 5, 5, 4, 4, 4, 2, 1, 1], 34636939),
  ([5, 5, 5, 4, 4, 4, 2, 2], 34636938),
  ([5, 5, 5, 4, 4, 4, 3, 1], 34636937),
  ([5, 5, 5, 4, 4, 4, 4], 34636936),
  ([5, 5, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 34650367),
  ([5, 5, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 34636799),
  ([5, 5, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1], 34636735),
  ([5, 5, 5, 5, 2, 2, 2, 1, 1, 1, 1, 1], 34636719),
  ([5, 5, 5, 5, 2, 2, 2, 2, 1, 1, 1], 34636715),
  ([5, 5, 5, 5, 2, 2, 2, 2, 2, 1], 34636714),
  ([5, 5, 5, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1], 34636543),
  ([5, 5, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1], 34636479),
  ([5, 5, 5, 5, 3, 2, 2, 1, 1, 1, 1], 34636463),
  ([5, 5, 5, 5, 3, 2, 2, 2, 1, 1], 34636459),
  ([5, 5, 5, 5, 3, 2, 2, 2, 2], 34636458),
  ([5, 5, 5, 5, 3, 3, 1, 1, 1, 1, 1], 34636447),
  ([5, 5, 5, 5, 3, 3, 2, 1, 1, 1], 34636439),
  ([5, 5, 5, 5, 3, 3, 2, 2, 1], 34636435),
  ([5, 5, 5, 5, 3, 3, 3, 1, 1], 34636437),
  ([5, 5, 5, 5, 3, 3, 3, 2], 34636434),
  ([5, 5, 5, 5, 4, 1, 1, 1, 1, 1, 1, 1], 34636415),
  ([5, 5, 5, 5, 4, 2, 1, 1, 1, 1, 1], 34636383),
  ([5, 5, 5, 5, 4, 2, 2, 1, 1, 1], 34636375),
  ([5, 5, 5, 5, 4, 2, 2, 2, 1], 34636371),
  ([5, 5, 5, 5, 4, 3, 1, 1, 1, 1], 34636367),
  ([5, 5, 5, 5, 4, 3, 2, 1, 1], 34636363),
  ([5, 5, 5, 5, 4, 3, 2, 2], 34636362),
  ([5, 5, 5, 5, 4, 3, 3, 1], 34636361),
  ([5, 5, 5, 5, 4, 4, 1, 1, 1], 34636359),
  ([5, 5, 5, 5, 4, 4, 2, 1], 34636355),
  ([5, 5, 5, 5, 4, 4, 3], 34636360),
  ([5, 5, 5, 5, 5, 1, 1, 1, 1, 1, 1], 34636351),
  ([5, 5, 5, 5, 5, 2, 1, 1, 1, 1], 34636335),
  ([5, 5, 5, 5, 5, 2, 2, 1, 1], 34636331),
  ([5, 5, 5, 5, 5, 2, 2, 2], 34636330),
  ([5, 5, 5, 5, 5, 3, 1, 1, 1], 34636327),
  ([5, 5, 5, 5, 5, 3, 2, 1], 34636323),
  ([5, 5, 5, 5, 5, 3, 3], 34636432),
  ([5, 5, 5, 5, 5, 4, 1, 1], 34636325),
  ([5, 5, 5, 5, 5, 4, 2], 34636322),
  ([5, 5, 5, 5, 5, 5, 1], 34636321),
  ([6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 33554431),
  ([6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 25165823),
  ([6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 23068671),
  ([6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 22544383),
  ([6, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 22413311),
  ([6, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 22380543),
  ([6, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 22364159),
  ([6, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 22355967),
  ([6, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 22353919),
  ([6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 22353407),
  ([6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 22353343),
  ([6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1], 22353327),
  ([6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1], 22353323),
  ([6, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 20971519),
  ([6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 19922943),
  ([6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 19660799),
  ([6, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 19595263),
  ([6, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 19578879),
  ([6, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 19570687),
  ([6, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 19568639),
  ([6, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 19568127),
  ([6, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 19568063),
  ([6, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1], 19568047),
  ([6, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1], 19568043),
  ([6, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], 19568042),
  ([6, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 19398655),
  ([6, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 19267583),
  ([6, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 19234815),
  ([6, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 19218431),
  ([6, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 19210239),
  ([6, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 19208191),
  ([6, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 19207679),
  ([6, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 19207615),
  ([6, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1], 19207599),
  ([6, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1], 19207595),
  ([6, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 19202047),
  ([6, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 19185663),
  ([6, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 19177471),
  ([6, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 19175423),
  ([6, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 19174911),
  ([6, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 19174847),
  ([6, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1], 19174831),
  ([6, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1], 19174827),
  ([6, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2], 19174826),
  ([6, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 19185407),
  ([6, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 19173375),
  ([6, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 19172351),
  ([6, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 19172287),
  ([6, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1], 19172271),
  ([6, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1], 19172267),
  ([6, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1], 19172266),
  ([6, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 19173119),
  ([6, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 19171839),
  ([6, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1], 19171775),
  ([6, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1], 19171759),
  ([6, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1], 19171755),
  ([6, 3, 3, 3, 3, 3, 2, 2, 2, 2, 2], 19171754),
  ([6, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1], 19171711),
  ([6, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1], 19171679),
  ([6, 3, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1], 19171671),
  ([6, 3, 3, 3, 3, 3, 3, 2, 2, 2, 1], 19171667),
  ([6, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1], 19171663),
  ([6, 3, 3, 3, 3, 3, 3, 3, 2, 1, 1], 19171659),
  ([6, 3, 3, 3, 3, 3, 3, 3, 2, 2], 19171658),
  ([6, 3, 3, 3, 3, 3, 3, 3, 3, 1], 19171657),
  ([6, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 18874367),
  ([6, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 18350079),
  ([6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 18219007),
  ([6, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 18186239),
  ([6, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 18169855),
  ([6, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 18161663),
  ([6, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 18159615),
  ([6, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 18159103),
  ([6, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 18159039),
  ([6, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1], 18159023),
  ([6, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1], 18159019),
  ([6, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 18087935),
  ([6, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 18022399),
  ([6, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 18006015),
  ([6, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17997823),
  ([6, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17995775),
  ([6, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 17995263),
  ([6, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 17995199),
  ([6, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1], 17995183),
  ([6, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1], 17995179),
  ([6, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2], 17995178),
  ([6, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17989631),
  ([6, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17973247),
  ([6, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17965055),
  ([6, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17963007),
  ([6, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 17962495),
  ([6, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 17962431),
  ([6, 4, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1], 17962415),
  ([6, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1], 17962411),
  ([6, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17972991),
  ([6, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17960959),
  ([6, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 17959935),
  ([6, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1], 17959871),
  ([6, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1], 17959855),
  ([6, 4, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1], 17959851),
  ([6, 4, 3, 3, 3, 2, 2, 2, 2, 2, 2], 17992106),
  ([6, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17960703),
  ([6, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1], 17959423),
  ([6, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1], 17959359),
  ([6, 4, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1], 17959343),
  ([6, 4, 3, 3, 3, 3, 2, 2, 2, 2, 1], 17959339),
  ([6, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1], 17959295),
  ([6, 4, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1], 17959263),
  ([6, 4, 3, 3, 3, 3, 3, 2, 2, 1, 1], 17959259),
  ([6, 4, 3, 3, 3, 3, 3, 2, 2, 2], 17992010),
  ([6, 4, 3, 3, 3, 3, 3, 3, 1, 1, 1], 17959247),
  ([6, 4, 3, 3, 3, 3, 3, 3, 2, 1], 17959243),
  ([6, 4, 3, 3, 3, 3, 3, 3, 3], 19171656),
  ([6, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17956863),
  ([6, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17924095),
  ([6, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17907711),
  ([6, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17899519),
  ([6, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17897471),
  ([6, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 17896959),
  ([6, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 17896895),
  ([6, 4, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1], 17896879),
  ([6, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1], 17896875),
  ([6, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17924087),
  ([6, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17907455),
  ([6, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17895423),
  ([6, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 17894399),
  ([6, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 17894335),
  ([6, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1], 17894319),
  ([6, 4, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1], 17894315),
  ([6, 4, 4, 3, 2, 2, 2, 2, 2, 2, 2], 17896874),
  ([6, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17907447),
  ([6, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17895167),
  ([6, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1], 17893887),
  ([6, 4, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1], 17893823),
  ([6, 4, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1], 17893807),
  ([6, 4, 4, 3, 3, 2, 2, 2, 2, 2, 1], 17893803),
  ([6, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 17895159),
  ([6, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1], 17893759),
  ([6, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1], 17893727),
  ([6, 4, 4, 3, 3, 3, 2, 2, 2, 1, 1], 17893723),
  ([6, 4, 4, 3, 3, 3, 2, 2, 2, 2], 17893802),
  ([6, 4, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1], 17893751),
  ([6, 4, 4, 3, 3, 3, 3, 2, 1, 1, 1], 17893711),
  ([6, 4, 4, 3, 3, 3, 3, 2, 2, 1], 17893707),
  ([6, 4, 4, 3, 3, 3, 3, 3, 1, 1], 17893709),
  ([6, 4, 4, 3, 3, 3, 3, 3, 2], 17893706),
  ([6, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17924071),
  ([6, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17906943),
  ([6, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17893375),
  ([6, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 17892863),
  ([6, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1], 17892799),
  ([6, 4, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1], 17892783),
  ([6, 4, 4, 4, 2, 2, 2, 2, 2, 2, 1], 17892779),
  ([6, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17906935),
  ([6, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 17893119),
  ([6, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1], 17892735),
  ([6, 4, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1], 17892703),
  ([6, 4, 4, 4, 3, 2, 2, 2, 2, 1, 1], 17892699),
  ([6, 4, 4, 4, 3, 2, 2, 2, 2, 2], 17892778),
  ([6, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1], 17893111),
  ([6, 4, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1], 17892727),
  ([6, 4, 4, 4, 3, 3, 2, 2, 1, 1, 1], 17892687),
  ([6, 4, 4, 4, 3, 3, 2, 2, 2, 1], 17892683),
  ([6, 4, 4, 4, 3, 3, 3, 1, 1, 1, 1], 17893015),
  ([6, 4, 4, 4, 3, 3, 3, 2, 1, 1], 17892685),
  ([6, 4, 4, 4, 3, 3, 3, 2, 2], 17892682),
  ([6, 4, 4, 4, 3, 3, 3, 3, 1], 17893705),
  ([6, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17906919),
  ([6, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1], 17892607),
  ([6, 4, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1], 17892543),
  ([6, 4, 4, 4, 4, 2, 2, 2, 1, 1, 1], 17892527),
  ([6, 4, 4, 4, 4, 2, 2, 2, 2, 1], 17892523),
  ([6, 4, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1], 17892599),
  ([6, 4, 4, 4, 4, 3, 2, 1, 1, 1, 1], 17892511),
  ([6, 4, 4, 4, 4, 3, 2, 2, 1, 1], 17892507),
  ([6, 4, 4, 4, 4, 3, 2, 2, 2], 17892522),
  ([6, 4, 4, 4, 4, 3, 3, 1, 1, 1], 17892503),
  ([6, 4, 4, 4, 4, 3, 3, 2, 1], 17892499),
  ([6, 4, 4, 4, 4, 3, 3, 3], 19170440),
  ([6, 4, 4, 4, 4, 4, 1, 1, 1, 1, 1], 17892583),
  ([6, 4, 4, 4, 4, 4, 2, 1, 1, 1], 17892495),
  ([6, 4, 4, 4, 4, 4, 2, 2, 1], 17892491),
  ([6, 4, 4, 4, 4, 4, 3, 1, 1], 17892493),
  ([6, 4, 4, 4, 4, 4, 3, 2], 17892490),
  ([6, 4, 4, 4, 4, 4, 4, 1], 17892489),
  ([6, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17825791),
  ([6, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17563647),
  ([6, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17498111),
  ([6, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17481727),
  ([6, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17473535),
  ([6, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17471487),
  ([6, 5, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 17470975),
  ([6, 5, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 17470911),
  ([6, 5, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1], 17470895),
  ([6, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1], 17470891),
  ([6, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], 17470890),
  ([6, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17432575),
  ([6, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17399807),
  ([6, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17383423),
  ([6, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17375231),
  ([6, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17373183),
  ([6, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 17372671),
  ([6, 5, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 17372607),
  ([6, 5, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1], 17372591),
  ([6, 5, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1], 17372587),
  ([6, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17399799),
  ([6, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17383167),
  ([6, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17371135),
  ([6, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 17370111),
  ([6, 5, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 17370047),
  ([6, 5, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1], 17370031),
  ([6, 5, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1], 17370027),
  ([6, 5, 3, 3, 2, 2, 2, 2, 2, 2, 2], 17372586),
  ([6, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17383159),
  ([6, 5, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17370879),
  ([6, 5, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1], 17369599),
  ([6, 5, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1], 17369535),
  ([6, 5, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1], 17369519),
  ([6, 5, 3, 3, 3, 2, 2, 2, 2, 2, 1], 17369515),
  ([6, 5, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 17370871),
  ([6, 5, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1], 17369471),
  ([6, 5, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1], 17369439),
  ([6, 5, 3, 3, 3, 3, 2, 2, 2, 1, 1], 17369435),
  ([6, 5, 3, 3, 3, 3, 2, 2, 2, 2], 17369514),
  ([6, 5, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1], 17369463),
  ([6, 5, 3, 3, 3, 3, 3, 2, 1, 1, 1], 17369423),
  ([6, 5, 3, 3, 3, 3, 3, 2, 2, 1], 17369419),
  ([6, 5, 3, 3, 3, 3, 3, 3, 1, 1], 17369421),
  ([6, 5, 3, 3, 3, 3, 3, 3, 2], 17369418),
  ([6, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17367039),
  ([6, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17350655),
  ([6, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17342463),
  ([6, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17340415),
  ([6, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 17339903),
  ([6, 5, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 17339839),
  ([6, 5, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1], 17339823),
  ([6, 5, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1], 17339819),
  ([6, 5, 4, 2, 2, 2, 2, 2, 2, 2, 2], 17339818),
  ([6, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17350399),
  ([6, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17338367),
  ([6, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17337343),
  ([6, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 17337279),
  ([6, 5, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1], 17337263),
  ([6, 5, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1], 17337259),
  ([6, 5, 4, 3, 2, 2, 2, 2, 2, 2, 1], 17337258),
  ([6, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17338111),
  ([6, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 17336831),
  ([6, 5, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1], 17336767),
  ([6, 5, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1], 17336751),
  ([6, 5, 4, 3, 3, 2, 2, 2, 2, 1, 1], 17336747),
  ([6, 5, 4, 3, 3, 2, 2, 2, 2, 2], 17336746),
  ([6, 5, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1], 17336703)
]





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


/-- Certificate rows 1000..1499. -/
def data02 : List Row := [
  ([6, 5, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1], 17336671),
  ([6, 5, 4, 3, 3, 3, 2, 2, 1, 1, 1], 17336663),
  ([6, 5, 4, 3, 3, 3, 2, 2, 2, 1], 17336659),
  ([6, 5, 4, 3, 3, 3, 3, 1, 1, 1, 1], 17336655),
  ([6, 5, 4, 3, 3, 3, 3, 2, 1, 1], 17336651),
  ([6, 5, 4, 3, 3, 3, 3, 2, 2], 17336650),
  ([6, 5, 4, 3, 3, 3, 3, 3, 1], 17336649),
  ([6, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17349887),
  ([6, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17336319),
  ([6, 5, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 17335807),
  ([6, 5, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1], 17335743),
  ([6, 5, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1], 17335727),
  ([6, 5, 4, 4, 2, 2, 2, 2, 2, 1, 1], 17335723),
  ([6, 5, 4, 4, 2, 2, 2, 2, 2, 2], 17335722),
  ([6, 5, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17336063),
  ([6, 5, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1], 17335679),
  ([6, 5, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1], 17335647),
  ([6, 5, 4, 4, 3, 2, 2, 2, 1, 1, 1], 17335639),
  ([6, 5, 4, 4, 3, 2, 2, 2, 2, 1], 17335635),
  ([6, 5, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1], 17335967),
  ([6, 5, 4, 4, 3, 3, 2, 1, 1, 1, 1], 17335631),
  ([6, 5, 4, 4, 3, 3, 2, 2, 1, 1], 17335627),
  ([6, 5, 4, 4, 3, 3, 2, 2, 2], 17335626),
  ([6, 5, 4, 4, 3, 3, 3, 1, 1, 1], 17335957),
  ([6, 5, 4, 4, 3, 3, 3, 2, 1], 17335625),
  ([6, 5, 4, 4, 3, 3, 3, 3], 17336648),
  ([6, 5, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1], 17335551),
  ([6, 5, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1], 17335487),
  ([6, 5, 4, 4, 4, 2, 2, 1, 1, 1, 1], 17335471),
  ([6, 5, 4, 4, 4, 2, 2, 2, 1, 1], 17335467),
  ([6, 5, 4, 4, 4, 2, 2, 2, 2], 17335466),
  ([6, 5, 4, 4, 4, 3, 1, 1, 1, 1, 1], 17335455),
  ([6, 5, 4, 4, 4, 3, 2, 1, 1, 1], 17335447),
  ([6, 5, 4, 4, 4, 3, 2, 2, 1], 17335443),
  ([6, 5, 4, 4, 4, 3, 3, 1, 1], 17335445),
  ([6, 5, 4, 4, 4, 3, 3, 2], 17335442),
  ([6, 5, 4, 4, 4, 4, 1, 1, 1, 1], 17335439),
  ([6, 5, 4, 4, 4, 4, 2, 1, 1], 17335435),
  ([6, 5, 4, 4, 4, 4, 2, 2], 17335434),
  ([6, 5, 4, 4, 4, 4, 3, 1], 17335433),
  ([6, 5, 4, 4, 4, 4, 4], 17335432),
  ([6, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17334271),
  ([6, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17317887),
  ([6, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17309695),
  ([6, 5, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17307647),
  ([6, 5, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 17307135),
  ([6, 5, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 17307071),
  ([6, 5, 5, 2, 2, 2, 2, 2, 2, 1, 1, 1], 17307055),
  ([6, 5, 5, 2, 2, 2, 2, 2, 2, 2, 1], 17307051),
  ([6, 5, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17317631),
  ([6, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17305599),
  ([6, 5, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 17304575),
  ([6, 5, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1], 17304511),
  ([6, 5, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1], 17304495),
  ([6, 5, 5, 3, 2, 2, 2, 2, 2, 1, 1], 17304491),
  ([6, 5, 5, 3, 2, 2, 2, 2, 2, 2], 17372578),
  ([6, 5, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17305343),
  ([6, 5, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1], 17304063),
  ([6, 5, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1], 17303999),
  ([6, 5, 5, 3, 3, 2, 2, 2, 1, 1, 1], 17303983),
  ([6, 5, 5, 3, 3, 2, 2, 2, 2, 1], 17303979),
  ([6, 5, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1], 17303935),
  ([6, 5, 5, 3, 3, 3, 2, 1, 1, 1, 1], 17303903),
  ([6, 5, 5, 3, 3, 3, 2, 2, 1, 1], 17303899),
  ([6, 5, 5, 3, 3, 3, 2, 2, 2], 17367722),
  ([6, 5, 5, 3, 3, 3, 3, 1, 1, 1], 17303887),
  ([6, 5, 5, 3, 3, 3, 3, 2, 1], 17303883),
  ([6, 5, 5, 3, 3, 3, 3, 3], 17369416),
  ([6, 5, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17317119),
  ([6, 5, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17303551),
  ([6, 5, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1], 17303039),
  ([6, 5, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1], 17302975),
  ([6, 5, 5, 4, 2, 2, 2, 2, 1, 1, 1], 17302959),
  ([6, 5, 5, 4, 2, 2, 2, 2, 2, 1], 17302955),
  ([6, 5, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1], 17303295),
  ([6, 5, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1], 17302911),
  ([6, 5, 5, 4, 3, 2, 2, 1, 1, 1, 1], 17302879),
  ([6, 5, 5, 4, 3, 2, 2, 2, 1, 1], 17302875),
  ([6, 5, 5, 4, 3, 2, 2, 2, 2], 17334954),
  ([6, 5, 5, 4, 3, 3, 1, 1, 1, 1, 1], 17303199),
  ([6, 5, 5, 4, 3, 3, 2, 1, 1, 1], 17302863),
  ([6, 5, 5, 4, 3, 3, 2, 2, 1], 17302859),
  ([6, 5, 5, 4, 3, 3, 3, 1, 1], 17334933),
  ([6, 5, 5, 4, 3, 3, 3, 2], 17334930),
  ([6, 5, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1], 17302783),
  ([6, 5, 5, 4, 4, 2, 1, 1, 1, 1, 1], 17302719),
  ([6, 5, 5, 4, 4, 2, 2, 1, 1, 1], 17302703),
  ([6, 5, 5, 4, 4, 2, 2, 2, 1], 17302699),
  ([6, 5, 5, 4, 4, 3, 1, 1, 1, 1], 17302687),
  ([6, 5, 5, 4, 4, 3, 2, 1, 1], 17302683),
  ([6, 5, 5, 4, 4, 3, 2, 2], 17334858),
  ([6, 5, 5, 4, 4, 3, 3, 1], 17334857),
  ([6, 5, 5, 4, 4, 4, 1, 1, 1], 17302671),
  ([6, 5, 5, 4, 4, 4, 2, 1], 17302667),
  ([6, 5, 5, 4, 4, 4, 3], 17334856),
  ([6, 5, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17316095),
  ([6, 5, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1], 17302527),
  ([6, 5, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1], 17302463),
  ([6, 5, 5, 5, 2, 2, 2, 1, 1, 1, 1], 17302447),
  ([6, 5, 5, 5, 2, 2, 2, 2, 1, 1], 17302443),
  ([6, 5, 5, 5, 2, 2, 2, 2, 2], 17437778),
  ([6, 5, 5, 5, 3, 1, 1, 1, 1, 1, 1, 1], 17302271),
  ([6, 5, 5, 5, 3, 2, 1, 1, 1, 1, 1], 17302207),
  ([6, 5, 5, 5, 3, 2, 2, 1, 1, 1], 17302191),
  ([6, 5, 5, 5, 3, 2, 2, 2, 1], 17302187),
  ([6, 5, 5, 5, 3, 3, 1, 1, 1, 1], 17302175),
  ([6, 5, 5, 5, 3, 3, 2, 1, 1], 17302171),
  ([6, 5, 5, 5, 3, 3, 2, 2], 17367594),
  ([6, 5, 5, 5, 3, 3, 3, 1], 17367697),
  ([6, 5, 5, 5, 4, 1, 1, 1, 1, 1, 1], 17302143),
  ([6, 5, 5, 5, 4, 2, 1, 1, 1, 1], 17302111),
  ([6, 5, 5, 5, 4, 2, 2, 1, 1], 17302107),
  ([6, 5, 5, 5, 4, 2, 2, 2], 17334826),
  ([6, 5, 5, 5, 4, 3, 1, 1, 1], 17302095),
  ([6, 5, 5, 5, 4, 3, 2, 1], 17302091),
  ([6, 5, 5, 5, 4, 3, 3], 17334928),
  ([6, 5, 5, 5, 4, 4, 1, 1], 17334821),
  ([6, 5, 5, 5, 4, 4, 2], 17334818),
  ([6, 5, 5, 5, 5, 1, 1, 1, 1, 1], 17302079),
  ([6, 5, 5, 5, 5, 2, 1, 1, 1], 17302063),
  ([6, 5, 5, 5, 5, 2, 2, 1], 17302059),
  ([6, 5, 5, 5, 5, 3, 1, 1], 17367589),
  ([6, 5, 5, 5, 5, 3, 2], 17367586),
  ([6, 5, 5, 5, 5, 4, 1], 17334817),
  ([6, 5, 5, 5, 5, 5], 34636048),
  ([6, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17301503),
  ([6, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17170431),
  ([6, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17137663),
  ([6, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17121279),
  ([6, 6, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17113087),
  ([6, 6, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17111039),
  ([6, 6, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 17110527),
  ([6, 6, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 17110463),
  ([6, 6, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1], 17110447),
  ([6, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1], 17110443),
  ([6, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17104895),
  ([6, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17088511),
  ([6, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17080319),
  ([6, 6, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17078271),
  ([6, 6, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 17077759),
  ([6, 6, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 17077695),
  ([6, 6, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1], 17077679),
  ([6, 6, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1], 17077675),
  ([6, 6, 3, 2, 2, 2, 2, 2, 2, 2, 2], 17077674),
  ([6, 6, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17088255),
  ([6, 6, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17076223),
  ([6, 6, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17075199),
  ([6, 6, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 17075135),
  ([6, 6, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1], 17075119),
  ([6, 6, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1], 17075115),
  ([6, 6, 3, 3, 2, 2, 2, 2, 2, 2, 1], 17075114),
  ([6, 6, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17075967),
  ([6, 6, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 17074687),
  ([6, 6, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1], 17074623),
  ([6, 6, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1], 17074607),
  ([6, 6, 3, 3, 3, 2, 2, 2, 2, 1, 1], 17074603),
  ([6, 6, 3, 3, 3, 2, 2, 2, 2, 2], 17074602),
  ([6, 6, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1], 17074559),
  ([6, 6, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1], 17074527),
  ([6, 6, 3, 3, 3, 3, 2, 2, 1, 1, 1], 17074519),
  ([6, 6, 3, 3, 3, 3, 2, 2, 2, 1], 17074515),
  ([6, 6, 3, 3, 3, 3, 3, 1, 1, 1, 1], 17074511),
  ([6, 6, 3, 3, 3, 3, 3, 2, 1, 1], 17074507),
  ([6, 6, 3, 3, 3, 3, 3, 2, 2], 17074506),
  ([6, 6, 3, 3, 3, 3, 3, 3, 1], 17074505),
  ([6, 6, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17072127),
  ([6, 6, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17055743),
  ([6, 6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17047551),
  ([6, 6, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17045503),
  ([6, 6, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 17044991),
  ([6, 6, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 17044927),
  ([6, 6, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1], 17044911),
  ([6, 6, 4, 2, 2, 2, 2, 2, 2, 2, 1], 17044907),
  ([6, 6, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17055487),
  ([6, 6, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17043455),
  ([6, 6, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 17042431),
  ([6, 6, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1], 17042367),
  ([6, 6, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1], 17042351),
  ([6, 6, 4, 3, 2, 2, 2, 2, 2, 1, 1], 17042347),
  ([6, 6, 4, 3, 2, 2, 2, 2, 2, 2], 17073578),
  ([6, 6, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17043199),
  ([6, 6, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1], 17041919),
  ([6, 6, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1], 17041855),
  ([6, 6, 4, 3, 3, 2, 2, 2, 1, 1, 1], 17041839),
  ([6, 6, 4, 3, 3, 2, 2, 2, 2, 1], 17041835),
  ([6, 6, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1], 17041791),
  ([6, 6, 4, 3, 3, 3, 2, 1, 1, 1, 1], 17041759),
  ([6, 6, 4, 3, 3, 3, 2, 2, 1, 1], 17041755),
  ([6, 6, 4, 3, 3, 3, 2, 2, 2], 17073482),
  ([6, 6, 4, 3, 3, 3, 3, 1, 1, 1], 17041743),
  ([6, 6, 4, 3, 3, 3, 3, 2, 1], 17041739),
  ([6, 6, 4, 3, 3, 3, 3, 3], 17074504),
  ([6, 6, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17054975),
  ([6, 6, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17041407),
  ([6, 6, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1], 17040895),
  ([6, 6, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1], 17040831),
  ([6, 6, 4, 4, 2, 2, 2, 2, 1, 1, 1], 17040815),
  ([6, 6, 4, 4, 2, 2, 2, 2, 2, 1], 17040811),
  ([6, 6, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1], 17041151),
  ([6, 6, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1], 17040767),
  ([6, 6, 4, 4, 3, 2, 2, 1, 1, 1, 1], 17040735),
  ([6, 6, 4, 4, 3, 2, 2, 2, 1, 1], 17040731),
  ([6, 6, 4, 4, 3, 2, 2, 2, 2], 17073322),
  ([6, 6, 4, 4, 3, 3, 1, 1, 1, 1, 1], 17041055),
  ([6, 6, 4, 4, 3, 3, 2, 1, 1, 1], 17040719),
  ([6, 6, 4, 4, 3, 3, 2, 2, 1], 17040715),
  ([6, 6, 4, 4, 3, 3, 3, 1, 1], 17073301),
  ([6, 6, 4, 4, 3, 3, 3, 2], 17073298),
  ([6, 6, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1], 17040639),
  ([6, 6, 4, 4, 4, 2, 1, 1, 1, 1, 1], 17040575),
  ([6, 6, 4, 4, 4, 2, 2, 1, 1, 1], 17040559),
  ([6, 6, 4, 4, 4, 2, 2, 2, 1], 17040555),
  ([6, 6, 4, 4, 4, 3, 1, 1, 1, 1], 17040543),
  ([6, 6, 4, 4, 4, 3, 2, 1, 1], 17040539),
  ([6, 6, 4, 4, 4, 3, 2, 2], 17073290),
  ([6, 6, 4, 4, 4, 3, 3, 1], 17073289),
  ([6, 6, 4, 4, 4, 4, 1, 1, 1], 17040527),
  ([6, 6, 4, 4, 4, 4, 2, 1], 17040523),
  ([6, 6, 4, 4, 4, 4, 3], 17073288),
  ([6, 6, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17072119),
  ([6, 6, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17055735),
  ([6, 6, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17047543),
  ([6, 6, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 17045495),
  ([6, 6, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 17044983),
  ([6, 6, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1], 17044919),
  ([6, 6, 5, 2, 2, 2, 2, 2, 2, 1, 1], 17044909),
  ([6, 6, 5, 2, 2, 2, 2, 2, 2, 2], 17044906),
  ([6, 6, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17055479),
  ([6, 6, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17043447),
  ([6, 6, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1], 17042423),
  ([6, 6, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1], 17042359),
  ([6, 6, 5, 3, 2, 2, 2, 2, 1, 1, 1], 17042349),
  ([6, 6, 5, 3, 2, 2, 2, 2, 2, 1], 17042346),
  ([6, 6, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 17043191),
  ([6, 6, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1], 17041911),
  ([6, 6, 5, 3, 3, 2, 2, 1, 1, 1, 1], 17041847),
  ([6, 6, 5, 3, 3, 2, 2, 2, 1, 1], 17041837),
  ([6, 6, 5, 3, 3, 2, 2, 2, 2], 17041834),
  ([6, 6, 5, 3, 3, 3, 1, 1, 1, 1, 1], 17041783),
  ([6, 6, 5, 3, 3, 3, 2, 1, 1, 1], 17041751),
  ([6, 6, 5, 3, 3, 3, 2, 2, 1], 17041747),
  ([6, 6, 5, 3, 3, 3, 3, 1, 1], 17041741),
  ([6, 6, 5, 3, 3, 3, 3, 2], 17041738),
  ([6, 6, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17053951),
  ([6, 6, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1], 17040383),
  ([6, 6, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1], 17040319),
  ([6, 6, 5, 4, 2, 2, 2, 1, 1, 1, 1], 17040303),
  ([6, 6, 5, 4, 2, 2, 2, 2, 1, 1], 17040299),
  ([6, 6, 5, 4, 2, 2, 2, 2, 2], 17040810),
  ([6, 6, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1], 17040127),
  ([6, 6, 5, 4, 3, 2, 1, 1, 1, 1, 1], 17040063),
  ([6, 6, 5, 4, 3, 2, 2, 1, 1, 1], 17040047),
  ([6, 6, 5, 4, 3, 2, 2, 2, 1], 17040043),
  ([6, 6, 5, 4, 3, 3, 1, 1, 1, 1], 17040031),
  ([6, 6, 5, 4, 3, 3, 2, 1, 1], 17040027),
  ([6, 6, 5, 4, 3, 3, 2, 2], 17040714),
  ([6, 6, 5, 4, 3, 3, 3, 1], 17072713),
  ([6, 6, 5, 4, 4, 1, 1, 1, 1, 1, 1], 17039999),
  ([6, 6, 5, 4, 4, 2, 1, 1, 1, 1], 17039967),
  ([6, 6, 5, 4, 4, 2, 2, 1, 1], 17039963),
  ([6, 6, 5, 4, 4, 2, 2, 2], 17040554),
  ([6, 6, 5, 4, 4, 3, 1, 1, 1], 17039951),
  ([6, 6, 5, 4, 4, 3, 2, 1], 17039947),
  ([6, 6, 5, 4, 4, 3, 3], 17072712),
  ([6, 6, 5, 4, 4, 4, 1, 1], 17040525),
  ([6, 6, 5, 4, 4, 4, 2], 17040522),
  ([6, 6, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17053943),
  ([6, 6, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1], 17040375),
  ([6, 6, 5, 5, 2, 2, 1, 1, 1, 1, 1], 17040311),
  ([6, 6, 5, 5, 2, 2, 2, 1, 1, 1], 17040301),
  ([6, 6, 5, 5, 2, 2, 2, 2, 1], 17040298),
  ([6, 6, 5, 5, 3, 1, 1, 1, 1, 1, 1], 17040119),
  ([6, 6, 5, 5, 3, 2, 1, 1, 1, 1], 17040055),
  ([6, 6, 5, 5, 3, 2, 2, 1, 1], 17040045),
  ([6, 6, 5, 5, 3, 2, 2, 2], 17040042),
  ([6, 6, 5, 5, 3, 3, 1, 1, 1], 17040023),
  ([6, 6, 5, 5, 3, 3, 2, 1], 17040019),
  ([6, 6, 5, 5, 3, 3, 3], 17072784),
  ([6, 6, 5, 5, 4, 1, 1, 1, 1, 1], 17039935),
  ([6, 6, 5, 5, 4, 2, 1, 1, 1], 17039919),
  ([6, 6, 5, 5, 4, 2, 2, 1], 17039915),
  ([6, 6, 5, 5, 4, 3, 1, 1], 17039949),
  ([6, 6, 5, 5, 4, 3, 2], 17039946),
  ([6, 6, 5, 5, 4, 4, 1], 17334545),
  ([6, 6, 5, 5, 5, 1, 1, 1, 1], 17039927),
  ([6, 6, 5, 5, 5, 2, 1, 1], 17039917),
  ([6, 6, 5, 5, 5, 2, 2], 17039914),
  ([6, 6, 5, 5, 5, 3, 1], 17072673),
  ([6, 6, 5, 5, 5, 4], 17334544),
  ([6, 6, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17072103),
  ([6, 6, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17055719),
  ([6, 6, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17047527),
  ([6, 6, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 17045479),
  ([6, 6, 6, 2, 2, 2, 2, 1, 1, 1, 1, 1], 17044967),
  ([6, 6, 6, 2, 2, 2, 2, 2, 1, 1, 1], 17044903),
  ([6, 6, 6, 2, 2, 2, 2, 2, 2, 1], 17044899),
  ([6, 6, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17055463),
  ([6, 6, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 17043431),
  ([6, 6, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1], 17042407),
  ([6, 6, 6, 3, 2, 2, 2, 1, 1, 1, 1], 17042343),
  ([6, 6, 6, 3, 2, 2, 2, 2, 1, 1], 17042339),
  ([6, 6, 6, 3, 2, 2, 2, 2, 2], 17044818),
  ([6, 6, 6, 3, 3, 1, 1, 1, 1, 1, 1, 1], 17043175),
  ([6, 6, 6, 3, 3, 2, 1, 1, 1, 1, 1], 17041895),
  ([6, 6, 6, 3, 3, 2, 2, 1, 1, 1], 17041831),
  ([6, 6, 6, 3, 3, 2, 2, 2, 1], 17041827),
  ([6, 6, 6, 3, 3, 3, 1, 1, 1, 1], 17041767),
  ([6, 6, 6, 3, 3, 3, 2, 1, 1], 17041749),
  ([6, 6, 6, 3, 3, 3, 2, 2], 17041746),
  ([6, 6, 6, 3, 3, 3, 3, 1], 17041737),
  ([6, 6, 6, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1], 17051903),
  ([6, 6, 6, 4, 2, 1, 1, 1, 1, 1, 1, 1], 17039871),
  ([6, 6, 6, 4, 2, 2, 1, 1, 1, 1, 1], 17039807),
  ([6, 6, 6, 4, 2, 2, 2, 1, 1, 1], 17039791),
  ([6, 6, 6, 4, 2, 2, 2, 2, 1], 17039787),
  ([6, 6, 6, 4, 3, 1, 1, 1, 1, 1, 1], 17039743),
  ([6, 6, 6, 4, 3, 2, 1, 1, 1, 1], 17039711),
  ([6, 6, 6, 4, 3, 2, 2, 1, 1], 17039707),
  ([6, 6, 6, 4, 3, 2, 2, 2], 17040722),
  ([6, 6, 6, 4, 3, 3, 1, 1, 1], 17039695),
  ([6, 6, 6, 4, 3, 3, 2, 1], 17039691),
  ([6, 6, 6, 4, 3, 3, 3], 17072456),
  ([6, 6, 6, 4, 4, 1, 1, 1, 1, 1], 17039679),
  ([6, 6, 6, 4, 4, 2, 1, 1, 1], 17039663),
  ([6, 6, 6, 4, 4, 2, 2, 1], 17039659),
  ([6, 6, 6, 4, 4, 3, 1, 1], 17040533),
  ([6, 6, 6, 4, 4, 3, 2], 17040530),
  ([6, 6, 6, 4, 4, 4, 1], 17040521),
  ([6, 6, 6, 5, 1, 1, 1, 1, 1, 1, 1, 1], 17051895),
  ([6, 6, 6, 5, 2, 1, 1, 1, 1, 1, 1], 17039863),
  ([6, 6, 6, 5, 2, 2, 1, 1, 1, 1], 17039799),
  ([6, 6, 6, 5, 2, 2, 2, 1, 1], 17039789),
  ([6, 6, 6, 5, 2, 2, 2, 2], 17039786),
  ([6, 6, 6, 5, 3, 1, 1, 1, 1, 1], 17039735),
  ([6, 6, 6, 5, 3, 2, 1, 1, 1], 17039703),
  ([6, 6, 6, 5, 3, 2, 2, 1], 17039699),
  ([6, 6, 6, 5, 3, 3, 1, 1], 17039693),
  ([6, 6, 6, 5, 3, 3, 2], 17039690),
  ([6, 6, 6, 5, 4, 1, 1, 1, 1], 17039647),
  ([6, 6, 6, 5, 4, 2, 1, 1], 17039643),
  ([6, 6, 6, 5, 4, 2, 2], 17039658),
  ([6, 6, 6, 5, 4, 3, 1], 17039945),
  ([6, 6, 6, 5, 4, 4], 17334536),
  ([6, 6, 6, 5, 5, 1, 1, 1], 17039639),
  ([6, 6, 6, 5, 5, 2, 1], 17039635),
  ([6, 6, 6, 5, 5, 3], 17072400),
  ([6, 6, 6, 6, 1, 1, 1, 1, 1, 1, 1], 17051879),
  ([6, 6, 6, 6, 2, 1, 1, 1, 1, 1], 17039847),
  ([6, 6, 6, 6, 2, 2, 1, 1, 1], 17039783),
  ([6, 6, 6, 6, 2, 2, 2, 1], 17039779),
  ([6, 6, 6, 6, 3, 1, 1, 1, 1], 17039719),
  ([6, 6, 6, 6, 3, 2, 1, 1], 17039701),
  ([6, 6, 6, 6, 3, 2, 2], 17039698),
  ([6, 6, 6, 6, 3, 3, 1], 17039689),
  ([6, 6, 6, 6, 4, 1, 1, 1], 17039631),
  ([6, 6, 6, 6, 4, 2, 1], 17039627),
  ([6, 6, 6, 6, 4, 3], 17072392),
  ([6, 6, 6, 6, 5, 1, 1], 17039629),
  ([6, 6, 6, 6, 5, 2], 17039626),
  ([6, 6, 6, 6, 6, 1], 17039625),
  ([7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 16777215),
  ([7, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 12582911),
  ([7, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 11534335),
  ([7, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 11272191),
  ([7, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 11206655),
  ([7, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 11190271),
  ([7, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 11182079),
  ([7, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 11180031),
  ([7, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 11179519),
  ([7, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 11179455),
  ([7, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1], 11179439),
  ([7, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1], 11179435),
  ([7, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], 11179434),
  ([7, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 10485759),
  ([7, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 9961471),
  ([7, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 9830399),
  ([7, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 9797631),
  ([7, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 9781247),
  ([7, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 9773055),
  ([7, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 9771007),
  ([7, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 9770495),
  ([7, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 9770431),
  ([7, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1], 9770415),
  ([7, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1], 9770411),
  ([7, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 9699327),
  ([7, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 9633791),
  ([7, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 9617407),
  ([7, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 9609215),
  ([7, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 9607167),
  ([7, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 9606655),
  ([7, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 9606591),
  ([7, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1], 9606575),
  ([7, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1], 9606571),
  ([7, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2], 9606570),
  ([7, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 9601023),
  ([7, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 9584639),
  ([7, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 9576447),
  ([7, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 9574399),
  ([7, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 9573887),
  ([7, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 9573823),
  ([7, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1], 9573807),
  ([7, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1], 9573803),
  ([7, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 9584383),
  ([7, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 9572351),
  ([7, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 9571327),
  ([7, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1], 9571263),
  ([7, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1], 9571247),
  ([7, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1], 9571243),
  ([7, 3, 3, 3, 3, 2, 2, 2, 2, 2, 2], 9603498),
  ([7, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1], 9572095),
  ([7, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1], 9570815),
  ([7, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1], 9570751),
  ([7, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1], 9570735),
  ([7, 3, 3, 3, 3, 3, 2, 2, 2, 2, 1], 9570731),
  ([7, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1], 9570687),
  ([7, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1], 9570655),
  ([7, 3, 3, 3, 3, 3, 3, 2, 2, 1, 1], 9570651),
  ([7, 3, 3, 3, 3, 3, 3, 2, 2, 2], 9603402),
  ([7, 3, 3, 3, 3, 3, 3, 3, 1, 1, 1], 9570639),
  ([7, 3, 3, 3, 3, 3, 3, 3, 2, 1], 9570635),
  ([7, 3, 3, 3, 3, 3, 3, 3, 3], 153356616),
  ([7, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 9437183),
  ([7, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 9175039),
  ([7, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 9109503),
  ([7, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 9093119),
  ([7, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 9084927),
  ([7, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 9082879),
  ([7, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 9082367),
  ([7, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 9082303),
  ([7, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1], 9082287),
  ([7, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1], 9082283),
  ([7, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], 9082282),
  ([7, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 9043967),
  ([7, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 9011199),
  ([7, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8994815),
  ([7, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8986623),
  ([7, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8984575),
  ([7, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 8984063),
  ([7, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 8983999),
  ([7, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1], 8983983),
  ([7, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1], 8983979),
  ([7, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 9011191),
  ([7, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8994559),
  ([7, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8982527),
  ([7, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 8981503),
  ([7, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 8981439),
  ([7, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1], 8981423),
  ([7, 4, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1], 8981419),
  ([7, 4, 3, 3, 2, 2, 2, 2, 2, 2, 2], 8983978),
  ([7, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8994551),
  ([7, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8982271),
  ([7, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1], 8980991),
  ([7, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1], 8980927),
  ([7, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1], 8980911),
  ([7, 4, 3, 3, 3, 2, 2, 2, 2, 2, 1], 8980907),
  ([7, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 8982263),
  ([7, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1], 8980863),
  ([7, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1], 8980831),
  ([7, 4, 3, 3, 3, 3, 2, 2, 2, 1, 1], 8980827),
  ([7, 4, 3, 3, 3, 3, 2, 2, 2, 2], 8980906),
  ([7, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1], 8980855),
  ([7, 4, 3, 3, 3, 3, 3, 2, 1, 1, 1], 8980815),
  ([7, 4, 3, 3, 3, 3, 3, 2, 2, 1], 8980811),
  ([7, 4, 3, 3, 3, 3, 3, 3, 1, 1], 8980813),
  ([7, 4, 3, 3, 3, 3, 3, 3, 2], 8980810),
  ([7, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8978431),
  ([7, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8962047),
  ([7, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8953855),
  ([7, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8951807),
  ([7, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 8951295),
  ([7, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 8951231),
  ([7, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1], 8951215),
  ([7, 4, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1], 8951211),
  ([7, 4, 4, 2, 2, 2, 2, 2, 2, 2, 2], 8951210),
  ([7, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8961791),
  ([7, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8949759),
  ([7, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8948735),
  ([7, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 8948671),
  ([7, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1], 8948655),
  ([7, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1], 8948651),
  ([7, 4, 4, 3, 2, 2, 2, 2, 2, 2, 1], 8948650),
  ([7, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8949503),
  ([7, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 8948223),
  ([7, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1], 8948159),
  ([7, 4, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1], 8948143),
  ([7, 4, 4, 3, 3, 2, 2, 2, 2, 1, 1], 8948139),
  ([7, 4, 4, 3, 3, 2, 2, 2, 2, 2], 8948138),
  ([7, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1], 8948095),
  ([7, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1], 8948063),
  ([7, 4, 4, 3, 3, 3, 2, 2, 1, 1, 1], 8948055),
  ([7, 4, 4, 3, 3, 3, 2, 2, 2, 1], 8948051),
  ([7, 4, 4, 3, 3, 3, 3, 1, 1, 1, 1], 8948047),
  ([7, 4, 4, 3, 3, 3, 3, 2, 1, 1], 8948043),
  ([7, 4, 4, 3, 3, 3, 3, 2, 2], 8948042),
  ([7, 4, 4, 3, 3, 3, 3, 3, 1], 8948041),
  ([7, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8961279),
  ([7, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8947711),
  ([7, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 8947199),
  ([7, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1], 8947135),
  ([7, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1], 8947119)
]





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


/-- Certificate rows 1500..1999. -/
def data03 : List Row := [
  ([7, 4, 4, 4, 2, 2, 2, 2, 2, 1, 1], 8947115),
  ([7, 4, 4, 4, 2, 2, 2, 2, 2, 2], 8947114),
  ([7, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8947455),
  ([7, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1], 8947071),
  ([7, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1], 8947039),
  ([7, 4, 4, 4, 3, 2, 2, 2, 1, 1, 1], 8947031),
  ([7, 4, 4, 4, 3, 2, 2, 2, 2, 1], 8947027),
  ([7, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1], 8947359),
  ([7, 4, 4, 4, 3, 3, 2, 1, 1, 1, 1], 8947023),
  ([7, 4, 4, 4, 3, 3, 2, 2, 1, 1], 8947019),
  ([7, 4, 4, 4, 3, 3, 2, 2, 2], 8947018),
  ([7, 4, 4, 4, 3, 3, 3, 1, 1, 1], 8947349),
  ([7, 4, 4, 4, 3, 3, 3, 2, 1], 8947017),
  ([7, 4, 4, 4, 3, 3, 3, 3], 8948040),
  ([7, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1], 8946943),
  ([7, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1], 8946879),
  ([7, 4, 4, 4, 4, 2, 2, 1, 1, 1, 1], 8946863),
  ([7, 4, 4, 4, 4, 2, 2, 2, 1, 1], 8946859),
  ([7, 4, 4, 4, 4, 2, 2, 2, 2], 8946858),
  ([7, 4, 4, 4, 4, 3, 1, 1, 1, 1, 1], 8946847),
  ([7, 4, 4, 4, 4, 3, 2, 1, 1, 1], 8946839),
  ([7, 4, 4, 4, 4, 3, 2, 2, 1], 8946835),
  ([7, 4, 4, 4, 4, 3, 3, 1, 1], 8946837),
  ([7, 4, 4, 4, 4, 3, 3, 2], 8946834),
  ([7, 4, 4, 4, 4, 4, 1, 1, 1, 1], 8946831),
  ([7, 4, 4, 4, 4, 4, 2, 1, 1], 8946827),
  ([7, 4, 4, 4, 4, 4, 2, 2], 8946826),
  ([7, 4, 4, 4, 4, 4, 3, 1], 8946825),
  ([7, 4, 4, 4, 4, 4, 4], 8946824),
  ([7, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8912895),
  ([7, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8781823),
  ([7, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8749055),
  ([7, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8732671),
  ([7, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8724479),
  ([7, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8722431),
  ([7, 5, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 8721919),
  ([7, 5, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 8721855),
  ([7, 5, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1], 8721839),
  ([7, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1], 8721835),
  ([7, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8716287),
  ([7, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8699903),
  ([7, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8691711),
  ([7, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8689663),
  ([7, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 8689151),
  ([7, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 8689087),
  ([7, 5, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1], 8689071),
  ([7, 5, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1], 8689067),
  ([7, 5, 3, 2, 2, 2, 2, 2, 2, 2, 2], 8689066),
  ([7, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8699647),
  ([7, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8687615),
  ([7, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8686591),
  ([7, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 8686527),
  ([7, 5, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1], 8686511),
  ([7, 5, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1], 8686507),
  ([7, 5, 3, 3, 2, 2, 2, 2, 2, 2, 1], 8686506),
  ([7, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8687359),
  ([7, 5, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 8686079),
  ([7, 5, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1], 8686015),
  ([7, 5, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1], 8685999),
  ([7, 5, 3, 3, 3, 2, 2, 2, 2, 1, 1], 8685995),
  ([7, 5, 3, 3, 3, 2, 2, 2, 2, 2], 8685994),
  ([7, 5, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1], 8685951),
  ([7, 5, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1], 8685919),
  ([7, 5, 3, 3, 3, 3, 2, 2, 1, 1, 1], 8685911),
  ([7, 5, 3, 3, 3, 3, 2, 2, 2, 1], 8685907),
  ([7, 5, 3, 3, 3, 3, 3, 1, 1, 1, 1], 8685903),
  ([7, 5, 3, 3, 3, 3, 3, 2, 1, 1], 8685899),
  ([7, 5, 3, 3, 3, 3, 3, 2, 2], 8685898),
  ([7, 5, 3, 3, 3, 3, 3, 3, 1], 8685897),
  ([7, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8683519),
  ([7, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8667135),
  ([7, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8658943),
  ([7, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8656895),
  ([7, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 8656383),
  ([7, 5, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 8656319),
  ([7, 5, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1], 8656303),
  ([7, 5, 4, 2, 2, 2, 2, 2, 2, 2, 1], 8656299),
  ([7, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8666879),
  ([7, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8654847),
  ([7, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 8653823),
  ([7, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1], 8653759),
  ([7, 5, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1], 8653743),
  ([7, 5, 4, 3, 2, 2, 2, 2, 2, 1, 1], 8653739),
  ([7, 5, 4, 3, 2, 2, 2, 2, 2, 2], 8684970),
  ([7, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8654591),
  ([7, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1], 8653311),
  ([7, 5, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1], 8653247),
  ([7, 5, 4, 3, 3, 2, 2, 2, 1, 1, 1], 8653231),
  ([7, 5, 4, 3, 3, 2, 2, 2, 2, 1], 8653227),
  ([7, 5, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1], 8653183),
  ([7, 5, 4, 3, 3, 3, 2, 1, 1, 1, 1], 8653151),
  ([7, 5, 4, 3, 3, 3, 2, 2, 1, 1], 8653147),
  ([7, 5, 4, 3, 3, 3, 2, 2, 2], 8684874),
  ([7, 5, 4, 3, 3, 3, 3, 1, 1, 1], 8653135),
  ([7, 5, 4, 3, 3, 3, 3, 2, 1], 8653131),
  ([7, 5, 4, 3, 3, 3, 3, 3], 8685896),
  ([7, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8666367),
  ([7, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8652799),
  ([7, 5, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1], 8652287),
  ([7, 5, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1], 8652223),
  ([7, 5, 4, 4, 2, 2, 2, 2, 1, 1, 1], 8652207),
  ([7, 5, 4, 4, 2, 2, 2, 2, 2, 1], 8652203),
  ([7, 5, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1], 8652543),
  ([7, 5, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1], 8652159),
  ([7, 5, 4, 4, 3, 2, 2, 1, 1, 1, 1], 8652127),
  ([7, 5, 4, 4, 3, 2, 2, 2, 1, 1], 8652123),
  ([7, 5, 4, 4, 3, 2, 2, 2, 2], 8684714),
  ([7, 5, 4, 4, 3, 3, 1, 1, 1, 1, 1], 8652447),
  ([7, 5, 4, 4, 3, 3, 2, 1, 1, 1], 8652111),
  ([7, 5, 4, 4, 3, 3, 2, 2, 1], 8652107),
  ([7, 5, 4, 4, 3, 3, 3, 1, 1], 8684693),
  ([7, 5, 4, 4, 3, 3, 3, 2], 8684690),
  ([7, 5, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1], 8652031),
  ([7, 5, 4, 4, 4, 2, 1, 1, 1, 1, 1], 8651967),
  ([7, 5, 4, 4, 4, 2, 2, 1, 1, 1], 8651951),
  ([7, 5, 4, 4, 4, 2, 2, 2, 1], 8651947),
  ([7, 5, 4, 4, 4, 3, 1, 1, 1, 1], 8651935),
  ([7, 5, 4, 4, 4, 3, 2, 1, 1], 8651931),
  ([7, 5, 4, 4, 4, 3, 2, 2], 8684682),
  ([7, 5, 4, 4, 4, 3, 3, 1], 8684681),
  ([7, 5, 4, 4, 4, 4, 1, 1, 1], 8651919),
  ([7, 5, 4, 4, 4, 4, 2, 1], 8651915),
  ([7, 5, 4, 4, 4, 4, 3], 8684680),
  ([7, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8683511),
  ([7, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8667127),
  ([7, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8658935),
  ([7, 5, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 8656887),
  ([7, 5, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 8656375),
  ([7, 5, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1], 8656311),
  ([7, 5, 5, 2, 2, 2, 2, 2, 2, 1, 1], 8656301),
  ([7, 5, 5, 2, 2, 2, 2, 2, 2, 2], 8656298),
  ([7, 5, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8666871),
  ([7, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8654839),
  ([7, 5, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1], 8653815),
  ([7, 5, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1], 8653751),
  ([7, 5, 5, 3, 2, 2, 2, 2, 1, 1, 1], 8653741),
  ([7, 5, 5, 3, 2, 2, 2, 2, 2, 1], 8653738),
  ([7, 5, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 8654583),
  ([7, 5, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1], 8653303),
  ([7, 5, 5, 3, 3, 2, 2, 1, 1, 1, 1], 8653239),
  ([7, 5, 5, 3, 3, 2, 2, 2, 1, 1], 8653229),
  ([7, 5, 5, 3, 3, 2, 2, 2, 2], 8653226),
  ([7, 5, 5, 3, 3, 3, 1, 1, 1, 1, 1], 8653175),
  ([7, 5, 5, 3, 3, 3, 2, 1, 1, 1], 8653143),
  ([7, 5, 5, 3, 3, 3, 2, 2, 1], 8653139),
  ([7, 5, 5, 3, 3, 3, 3, 1, 1], 8653133),
  ([7, 5, 5, 3, 3, 3, 3, 2], 8653130),
  ([7, 5, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8665343),
  ([7, 5, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1], 8651775),
  ([7, 5, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1], 8651711),
  ([7, 5, 5, 4, 2, 2, 2, 1, 1, 1, 1], 8651695),
  ([7, 5, 5, 4, 2, 2, 2, 2, 1, 1], 8651691),
  ([7, 5, 5, 4, 2, 2, 2, 2, 2], 8652202),
  ([7, 5, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1], 8651519),
  ([7, 5, 5, 4, 3, 2, 1, 1, 1, 1, 1], 8651455),
  ([7, 5, 5, 4, 3, 2, 2, 1, 1, 1], 8651439),
  ([7, 5, 5, 4, 3, 2, 2, 2, 1], 8651435),
  ([7, 5, 5, 4, 3, 3, 1, 1, 1, 1], 8651423),
  ([7, 5, 5, 4, 3, 3, 2, 1, 1], 8651419),
  ([7, 5, 5, 4, 3, 3, 2, 2], 8652106),
  ([7, 5, 5, 4, 3, 3, 3, 1], 8684105),
  ([7, 5, 5, 4, 4, 1, 1, 1, 1, 1, 1], 8651391),
  ([7, 5, 5, 4, 4, 2, 1, 1, 1, 1], 8651359),
  ([7, 5, 5, 4, 4, 2, 2, 1, 1], 8651355),
  ([7, 5, 5, 4, 4, 2, 2, 2], 8651946),
  ([7, 5, 5, 4, 4, 3, 1, 1, 1], 8651343),
  ([7, 5, 5, 4, 4, 3, 2, 1], 8651339),
  ([7, 5, 5, 4, 4, 3, 3], 8684104),
  ([7, 5, 5, 4, 4, 4, 1, 1], 8651917),
  ([7, 5, 5, 4, 4, 4, 2], 8651914),
  ([7, 5, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8665335),
  ([7, 5, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1], 8651767),
  ([7, 5, 5, 5, 2, 2, 1, 1, 1, 1, 1], 8651703),
  ([7, 5, 5, 5, 2, 2, 2, 1, 1, 1], 8651693),
  ([7, 5, 5, 5, 2, 2, 2, 2, 1], 8651690),
  ([7, 5, 5, 5, 3, 1, 1, 1, 1, 1, 1], 8651511),
  ([7, 5, 5, 5, 3, 2, 1, 1, 1, 1], 8651447),
  ([7, 5, 5, 5, 3, 2, 2, 1, 1], 8651437),
  ([7, 5, 5, 5, 3, 2, 2, 2], 8651434),
  ([7, 5, 5, 5, 3, 3, 1, 1, 1], 8651415),
  ([7, 5, 5, 5, 3, 3, 2, 1], 8651411),
  ([7, 5, 5, 5, 3, 3, 3], 8684176),
  ([7, 5, 5, 5, 4, 1, 1, 1, 1, 1], 8651327),
  ([7, 5, 5, 5, 4, 2, 1, 1, 1], 8651311),
  ([7, 5, 5, 5, 4, 2, 2, 1], 8651307),
  ([7, 5, 5, 5, 4, 3, 1, 1], 8651341),
  ([7, 5, 5, 5, 4, 3, 2], 8651338),
  ([7, 5, 5, 5, 4, 4, 1], 8946209),
  ([7, 5, 5, 5, 5, 1, 1, 1, 1], 8651319),
  ([7, 5, 5, 5, 5, 2, 1, 1], 8651309),
  ([7, 5, 5, 5, 5, 2, 2], 8651306),
  ([7, 5, 5, 5, 5, 3, 1], 8684065),
  ([7, 5, 5, 5, 5, 4], 34636296),
  ([7, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8650751),
  ([7, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8585215),
  ([7, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8568831),
  ([7, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8560639),
  ([7, 6, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8558591),
  ([7, 6, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 8558079),
  ([7, 6, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 8558015),
  ([7, 6, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1], 8557999),
  ([7, 6, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1], 8557995),
  ([7, 6, 2, 2, 2, 2, 2, 2, 2, 2, 2], 8557994),
  ([7, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8552447),
  ([7, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8536063),
  ([7, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8527871),
  ([7, 6, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8525823),
  ([7, 6, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 8525311),
  ([7, 6, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 8525247),
  ([7, 6, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1], 8525231),
  ([7, 6, 3, 2, 2, 2, 2, 2, 2, 2, 1], 8525227),
  ([7, 6, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8535807),
  ([7, 6, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8523775),
  ([7, 6, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 8522751),
  ([7, 6, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1], 8522687),
  ([7, 6, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1], 8522671),
  ([7, 6, 3, 3, 2, 2, 2, 2, 2, 1, 1], 8522667),
  ([7, 6, 3, 3, 2, 2, 2, 2, 2, 2], 8554922),
  ([7, 6, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8523519),
  ([7, 6, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1], 8522239),
  ([7, 6, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1], 8522175),
  ([7, 6, 3, 3, 3, 2, 2, 2, 1, 1, 1], 8522159),
  ([7, 6, 3, 3, 3, 2, 2, 2, 2, 1], 8522155),
  ([7, 6, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1], 8522111),
  ([7, 6, 3, 3, 3, 3, 2, 1, 1, 1, 1], 8522079),
  ([7, 6, 3, 3, 3, 3, 2, 2, 1, 1], 8522075),
  ([7, 6, 3, 3, 3, 3, 2, 2, 2], 8554826),
  ([7, 6, 3, 3, 3, 3, 3, 1, 1, 1], 8522063),
  ([7, 6, 3, 3, 3, 3, 3, 2, 1], 8522059),
  ([7, 6, 3, 3, 3, 3, 3, 3], 9570632),
  ([7, 6, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8552439),
  ([7, 6, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8536055),
  ([7, 6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8527863),
  ([7, 6, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 8525815),
  ([7, 6, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 8525303),
  ([7, 6, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1], 8525239),
  ([7, 6, 4, 2, 2, 2, 2, 2, 2, 1, 1], 8525229),
  ([7, 6, 4, 2, 2, 2, 2, 2, 2, 2], 8525226),
  ([7, 6, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8535295),
  ([7, 6, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8521727),
  ([7, 6, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1], 8521215),
  ([7, 6, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1], 8521151),
  ([7, 6, 4, 3, 2, 2, 2, 2, 1, 1, 1], 8521135),
  ([7, 6, 4, 3, 2, 2, 2, 2, 2, 1], 8521131),
  ([7, 6, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 8521471),
  ([7, 6, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1], 8521087),
  ([7, 6, 4, 3, 3, 2, 2, 1, 1, 1, 1], 8521055),
  ([7, 6, 4, 3, 3, 2, 2, 2, 1, 1], 8521051),
  ([7, 6, 4, 3, 3, 2, 2, 2, 2], 8522154),
  ([7, 6, 4, 3, 3, 3, 1, 1, 1, 1, 1], 8521375),
  ([7, 6, 4, 3, 3, 3, 2, 1, 1, 1], 8521039),
  ([7, 6, 4, 3, 3, 3, 2, 2, 1], 8521035),
  ([7, 6, 4, 3, 3, 3, 3, 1, 1], 8522061),
  ([7, 6, 4, 3, 3, 3, 3, 2], 8522058),
  ([7, 6, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8535287),
  ([7, 6, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1], 8521719),
  ([7, 6, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1], 8521207),
  ([7, 6, 4, 4, 2, 2, 2, 1, 1, 1, 1], 8521143),
  ([7, 6, 4, 4, 2, 2, 2, 2, 1, 1], 8521133),
  ([7, 6, 4, 4, 2, 2, 2, 2, 2], 8521130),
  ([7, 6, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1], 8520959),
  ([7, 6, 4, 4, 3, 2, 1, 1, 1, 1, 1], 8520895),
  ([7, 6, 4, 4, 3, 2, 2, 1, 1, 1], 8520879),
  ([7, 6, 4, 4, 3, 2, 2, 2, 1], 8520875),
  ([7, 6, 4, 4, 3, 3, 1, 1, 1, 1], 8520863),
  ([7, 6, 4, 4, 3, 3, 2, 1, 1], 8520859),
  ([7, 6, 4, 4, 3, 3, 2, 2], 8521034),
  ([7, 6, 4, 4, 3, 3, 3, 1], 8945993),
  ([7, 6, 4, 4, 4, 1, 1, 1, 1, 1, 1], 8520951),
  ([7, 6, 4, 4, 4, 2, 1, 1, 1, 1], 8520887),
  ([7, 6, 4, 4, 4, 2, 2, 1, 1], 8520877),
  ([7, 6, 4, 4, 4, 2, 2, 2], 8520874),
  ([7, 6, 4, 4, 4, 3, 1, 1, 1], 8520847),
  ([7, 6, 4, 4, 4, 3, 2, 1], 8520843),
  ([7, 6, 4, 4, 4, 3, 3], 8945992),
  ([7, 6, 4, 4, 4, 4, 1, 1], 8520845),
  ([7, 6, 4, 4, 4, 4, 2], 8520842),
  ([7, 6, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8552423),
  ([7, 6, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8536039),
  ([7, 6, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8527847),
  ([7, 6, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 8525799),
  ([7, 6, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1], 8525287),
  ([7, 6, 5, 2, 2, 2, 2, 2, 1, 1, 1], 8525223),
  ([7, 6, 5, 2, 2, 2, 2, 2, 2, 1], 8525219),
  ([7, 6, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8534271),
  ([7, 6, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 8520703),
  ([7, 6, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1], 8520639),
  ([7, 6, 5, 3, 2, 2, 2, 1, 1, 1, 1], 8520623),
  ([7, 6, 5, 3, 2, 2, 2, 2, 1, 1], 8520619),
  ([7, 6, 5, 3, 2, 2, 2, 2, 2], 8525138),
  ([7, 6, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1], 8520447),
  ([7, 6, 5, 3, 3, 2, 1, 1, 1, 1, 1], 8520383),
  ([7, 6, 5, 3, 3, 2, 2, 1, 1, 1], 8520367),
  ([7, 6, 5, 3, 3, 2, 2, 2, 1], 8520363),
  ([7, 6, 5, 3, 3, 3, 1, 1, 1, 1], 8520351),
  ([7, 6, 5, 3, 3, 3, 2, 1, 1], 8520347),
  ([7, 6, 5, 3, 3, 3, 2, 2], 8522066),
  ([7, 6, 5, 3, 3, 3, 3, 1], 8522057),
  ([7, 6, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8534263),
  ([7, 6, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1], 8520695),
  ([7, 6, 5, 4, 2, 2, 1, 1, 1, 1, 1], 8520631),
  ([7, 6, 5, 4, 2, 2, 2, 1, 1, 1], 8520621),
  ([7, 6, 5, 4, 2, 2, 2, 2, 1], 8520618),
  ([7, 6, 5, 4, 3, 1, 1, 1, 1, 1, 1], 8520319),
  ([7, 6, 5, 4, 3, 2, 1, 1, 1, 1], 8520287),
  ([7, 6, 5, 4, 3, 2, 2, 1, 1], 8520283),
  ([7, 6, 5, 4, 3, 2, 2, 2], 8520362),
  ([7, 6, 5, 4, 3, 3, 1, 1, 1], 8520271),
  ([7, 6, 5, 4, 3, 3, 2, 1], 8520267),
  ([7, 6, 5, 4, 3, 3, 3], 8683848),
  ([7, 6, 5, 4, 4, 1, 1, 1, 1, 1], 8520311),
  ([7, 6, 5, 4, 4, 2, 1, 1, 1], 8520279),
  ([7, 6, 5, 4, 4, 2, 2, 1], 8520275),
  ([7, 6, 5, 4, 4, 3, 1, 1], 8520269),
  ([7, 6, 5, 4, 4, 3, 2], 8520266),
  ([7, 6, 5, 4, 4, 4, 1], 8520841),
  ([7, 6, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1], 8534247),
  ([7, 6, 5, 5, 2, 1, 1, 1, 1, 1, 1], 8520679),
  ([7, 6, 5, 5, 2, 2, 1, 1, 1, 1], 8520615),
  ([7, 6, 5, 5, 2, 2, 2, 1, 1], 8520611),
  ([7, 6, 5, 5, 2, 2, 2, 2], 8524882),
  ([7, 6, 5, 5, 3, 1, 1, 1, 1, 1], 8520255),
  ([7, 6, 5, 5, 3, 2, 1, 1, 1], 8520239),
  ([7, 6, 5, 5, 3, 2, 2, 1], 8520235),
  ([7, 6, 5, 5, 3, 3, 1, 1], 8520341),
  ([7, 6, 5, 5, 3, 3, 2], 8520338),
  ([7, 6, 5, 5, 4, 1, 1, 1, 1], 8520247),
  ([7, 6, 5, 5, 4, 2, 1, 1], 8520237),
  ([7, 6, 5, 5, 4, 2, 2], 8520234),
  ([7, 6, 5, 5, 4, 3, 1], 8520265),
  ([7, 6, 5, 5, 4, 4], 8945936),
  ([7, 6, 5, 5, 5, 1, 1, 1], 8520231),
  ([7, 6, 5, 5, 5, 2, 1], 8520227),
  ([7, 6, 5, 5, 5, 3], 8683792),
  ([7, 6, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8552391),
  ([7, 6, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8536007),
  ([7, 6, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 8527815),
  ([7, 6, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1], 8525767),
  ([7, 6, 6, 2, 2, 2, 2, 1, 1, 1, 1], 8525255),
  ([7, 6, 6, 2, 2, 2, 2, 2, 1, 1], 8525221),
  ([7, 6, 6, 2, 2, 2, 2, 2, 2], 8525218),
  ([7, 6, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8532223),
  ([7, 6, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1], 8520191),
  ([7, 6, 6, 3, 2, 2, 1, 1, 1, 1, 1], 8520127),
  ([7, 6, 6, 3, 2, 2, 2, 1, 1, 1], 8520111),
  ([7, 6, 6, 3, 2, 2, 2, 2, 1], 8520107),
  ([7, 6, 6, 3, 3, 1, 1, 1, 1, 1, 1], 8520063),
  ([7, 6, 6, 3, 3, 2, 1, 1, 1, 1], 8520031),
  ([7, 6, 6, 3, 3, 2, 2, 1, 1], 8520027),
  ([7, 6, 6, 3, 3, 2, 2, 2], 8522146),
  ([7, 6, 6, 3, 3, 3, 1, 1, 1], 8520015),
  ([7, 6, 6, 3, 3, 3, 2, 1], 8520011),
  ([7, 6, 6, 3, 3, 3, 3], 8522056),
  ([7, 6, 6, 4, 1, 1, 1, 1, 1, 1, 1, 1], 8532215),
  ([7, 6, 6, 4, 2, 1, 1, 1, 1, 1, 1], 8520183),
  ([7, 6, 6, 4, 2, 2, 1, 1, 1, 1], 8520119),
  ([7, 6, 6, 4, 2, 2, 2, 1, 1], 8520109),
  ([7, 6, 6, 4, 2, 2, 2, 2], 8520106),
  ([7, 6, 6, 4, 3, 1, 1, 1, 1, 1], 8519999),
  ([7, 6, 6, 4, 3, 2, 1, 1, 1], 8519983),
  ([7, 6, 6, 4, 3, 2, 2, 1], 8519979),
  ([7, 6, 6, 4, 3, 3, 1, 1], 8520013),
  ([7, 6, 6, 4, 3, 3, 2], 8520010),
  ([7, 6, 6, 4, 4, 1, 1, 1, 1], 8519991),
  ([7, 6, 6, 4, 4, 2, 1, 1], 8519981),
  ([7, 6, 6, 4, 4, 2, 2], 8519978),
  ([7, 6, 6, 4, 4, 3, 1], 8520849),
  ([7, 6, 6, 4, 4, 4], 8520840),
  ([7, 6, 6, 5, 1, 1, 1, 1, 1, 1, 1], 8532199),
  ([7, 6, 6, 5, 2, 1, 1, 1, 1, 1], 8520167),
  ([7, 6, 6, 5, 2, 2, 1, 1, 1], 8520103),
  ([7, 6, 6, 5, 2, 2, 2, 1], 8520099),
  ([7, 6, 6, 5, 3, 1, 1, 1, 1], 8519967),
  ([7, 6, 6, 5, 3, 2, 1, 1], 8519963),
  ([7, 6, 6, 5, 3, 2, 2], 8520018),
  ([7, 6, 6, 5, 3, 3, 1], 8520009),
  ([7, 6, 6, 5, 4, 1, 1, 1], 8519959),
  ([7, 6, 6, 5, 4, 2, 1], 8519955),
  ([7, 6, 6, 5, 4, 3], 8520264),
  ([7, 6, 6, 5, 5, 1, 1], 8519957),
  ([7, 6, 6, 5, 5, 2], 8519954),
  ([7, 6, 6, 6, 1, 1, 1, 1, 1, 1], 8532167),
  ([7, 6, 6, 6, 2, 1, 1, 1, 1], 8520135),
  ([7, 6, 6, 6, 2, 2, 1, 1], 8520101),
  ([7, 6, 6, 6, 2, 2, 2], 8520098),
  ([7, 6, 6, 6, 3, 1, 1, 1], 8519951),
  ([7, 6, 6, 6, 3, 2, 1], 8519947),
  ([7, 6, 6, 6, 3, 3], 8520008),
  ([7, 6, 6, 6, 4, 1, 1], 8519949),
  ([7, 6, 6, 6, 4, 2], 8519946),
  ([7, 6, 6, 6, 5, 1], 8519945),
  ([7, 6, 6, 6, 6], 8519944),
  ([7, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8519679),
  ([7, 7, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8486911),
  ([7, 7, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8470527),
  ([7, 7, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8462335),
  ([7, 7, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8460287),
  ([7, 7, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 8459775),
  ([7, 7, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 8459711),
  ([7, 7, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1], 8459695),
  ([7, 7, 2, 2, 2, 2, 2, 2, 2, 2, 1], 8459691),
  ([7, 7, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8486903),
  ([7, 7, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8470271),
  ([7, 7, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8458239),
  ([7, 7, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 8457215),
  ([7, 7, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 8457151),
  ([7, 7, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1], 8457135),
  ([7, 7, 3, 2, 2, 2, 2, 2, 2, 1, 1], 8457131),
  ([7, 7, 3, 2, 2, 2, 2, 2, 2, 2], 8459690),
  ([7, 7, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8470263),
  ([7, 7, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8457983),
  ([7, 7, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1], 8456703),
  ([7, 7, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1], 8456639),
  ([7, 7, 3, 3, 2, 2, 2, 2, 1, 1, 1], 8456623),
  ([7, 7, 3, 3, 2, 2, 2, 2, 2, 1], 8456619),
  ([7, 7, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 8457975),
  ([7, 7, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1], 8456575),
  ([7, 7, 3, 3, 3, 2, 2, 1, 1, 1, 1], 8456543),
  ([7, 7, 3, 3, 3, 2, 2, 2, 1, 1], 8456539),
  ([7, 7, 3, 3, 3, 2, 2, 2, 2], 8456618),
  ([7, 7, 3, 3, 3, 3, 1, 1, 1, 1, 1], 8456567),
  ([7, 7, 3, 3, 3, 3, 2, 1, 1, 1], 8456527),
  ([7, 7, 3, 3, 3, 3, 2, 2, 1], 8456523),
  ([7, 7, 3, 3, 3, 3, 3, 1, 1], 8456525),
  ([7, 7, 3, 3, 3, 3, 3, 2], 8456522),
  ([7, 7, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8486887),
  ([7, 7, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8469759),
  ([7, 7, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8456191),
  ([7, 7, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 8455679),
  ([7, 7, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1], 8455615),
  ([7, 7, 4, 2, 2, 2, 2, 2, 1, 1, 1], 8455599),
  ([7, 7, 4, 2, 2, 2, 2, 2, 2, 1], 8455595),
  ([7, 7, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8469751),
  ([7, 7, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 8455935),
  ([7, 7, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1], 8455551),
  ([7, 7, 4, 3, 2, 2, 2, 1, 1, 1, 1], 8455519),
  ([7, 7, 4, 3, 2, 2, 2, 2, 1, 1], 8455515),
  ([7, 7, 4, 3, 2, 2, 2, 2, 2], 8455594),
  ([7, 7, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1], 8455927),
  ([7, 7, 4, 3, 3, 2, 1, 1, 1, 1, 1], 8455543),
  ([7, 7, 4, 3, 3, 2, 2, 1, 1, 1], 8455503),
  ([7, 7, 4, 3, 3, 2, 2, 2, 1], 8455499),
  ([7, 7, 4, 3, 3, 3, 1, 1, 1, 1], 8455831),
  ([7, 7, 4, 3, 3, 3, 2, 1, 1], 8455501),
  ([7, 7, 4, 3, 3, 3, 2, 2], 8455498),
  ([7, 7, 4, 3, 3, 3, 3, 1], 8456521),
  ([7, 7, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8469735),
  ([7, 7, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1], 8455423),
  ([7, 7, 4, 4, 2, 2, 1, 1, 1, 1, 1], 8455359),
  ([7, 7, 4, 4, 2, 2, 2, 1, 1, 1], 8455343),
  ([7, 7, 4, 4, 2, 2, 2, 2, 1], 8455339),
  ([7, 7, 4, 4, 3, 1, 1, 1, 1, 1, 1], 8455415),
  ([7, 7, 4, 4, 3, 2, 1, 1, 1, 1], 8455327),
  ([7, 7, 4, 4, 3, 2, 2, 1, 1], 8455323),
  ([7, 7, 4, 4, 3, 2, 2, 2], 8455338),
  ([7, 7, 4, 4, 3, 3, 1, 1, 1], 8455319),
  ([7, 7, 4, 4, 3, 3, 2, 1], 8455315),
  ([7, 7, 4, 4, 3, 3, 3], 8948032),
  ([7, 7, 4, 4, 4, 1, 1, 1, 1, 1], 8455399),
  ([7, 7, 4, 4, 4, 2, 1, 1, 1], 8455311),
  ([7, 7, 4, 4, 4, 2, 2, 1], 8455307),
  ([7, 7, 4, 4, 4, 3, 1, 1], 8455309),
  ([7, 7, 4, 4, 4, 3, 2], 8455306),
  ([7, 7, 4, 4, 4, 4, 1], 8455305),
  ([7, 7, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8486855),
  ([7, 7, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8468735),
  ([7, 7, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 8455167),
  ([7, 7, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1], 8455103),
  ([7, 7, 5, 2, 2, 2, 2, 1, 1, 1, 1], 8455087),
  ([7, 7, 5, 2, 2, 2, 2, 2, 1, 1], 8455083),
  ([7, 7, 5, 2, 2, 2, 2, 2, 2], 8459682),
  ([7, 7, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8468727),
  ([7, 7, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1], 8454911),
  ([7, 7, 5, 3, 2, 2, 1, 1, 1, 1, 1], 8454847),
  ([7, 7, 5, 3, 2, 2, 2, 1, 1, 1], 8454831),
  ([7, 7, 5, 3, 2, 2, 2, 2, 1], 8454827),
  ([7, 7, 5, 3, 3, 1, 1, 1, 1, 1, 1], 8454903),
  ([7, 7, 5, 3, 3, 2, 1, 1, 1, 1], 8454815),
  ([7, 7, 5, 3, 3, 2, 2, 1, 1], 8454811),
  ([7, 7, 5, 3, 3, 2, 2, 2], 8454826),
  ([7, 7, 5, 3, 3, 3, 1, 1, 1], 8454807),
  ([7, 7, 5, 3, 3, 3, 2, 1], 8454803),
  ([7, 7, 5, 3, 3, 3, 3], 8456520),
  ([7, 7, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1], 8468711),
  ([7, 7, 5, 4, 2, 1, 1, 1, 1, 1, 1], 8454783),
  ([7, 7, 5, 4, 2, 2, 1, 1, 1, 1], 8454751),
  ([7, 7, 5, 4, 2, 2, 2, 1, 1], 8454747),
  ([7, 7, 5, 4, 2, 2, 2, 2], 8455586),
  ([7, 7, 5, 4, 3, 1, 1, 1, 1, 1], 8454775),
  ([7, 7, 5, 4, 3, 2, 1, 1, 1], 8454735),
  ([7, 7, 5, 4, 3, 2, 2, 1], 8454731),
  ([7, 7, 5, 4, 3, 3, 1, 1], 8454733),
  ([7, 7, 5, 4, 3, 3, 2], 8454730),
  ([7, 7, 5, 4, 4, 1, 1, 1, 1], 8454759),
  ([7, 7, 5, 4, 4, 2, 1, 1], 8454741),
  ([7, 7, 5, 4, 4, 2, 2], 8454738),
  ([7, 7, 5, 4, 4, 3, 1], 8454729),
  ([7, 7, 5, 4, 4, 4], 8455304),
  ([7, 7, 5, 5, 1, 1, 1, 1, 1, 1, 1], 8468679),
  ([7, 7, 5, 5, 2, 1, 1, 1, 1, 1], 8454719)
]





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


/-- Certificate rows 2000..2499. -/
def data04 : List Row := [
  ([7, 7, 5, 5, 2, 2, 1, 1, 1], 8454703),
  ([7, 7, 5, 5, 2, 2, 2, 1], 8454699),
  ([7, 7, 5, 5, 3, 1, 1, 1, 1], 8454711),
  ([7, 7, 5, 5, 3, 2, 1, 1], 8454701),
  ([7, 7, 5, 5, 3, 2, 2], 8454698),
  ([7, 7, 5, 5, 3, 3, 1], 8454801),
  ([7, 7, 5, 5, 4, 1, 1, 1], 8454695),
  ([7, 7, 5, 5, 4, 2, 1], 8454691),
  ([7, 7, 5, 5, 4, 3], 8454728),
  ([7, 7, 5, 5, 5, 1, 1], 8454693),
  ([7, 7, 5, 5, 5, 2], 8454690),
  ([7, 7, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8486791),
  ([7, 7, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8466687),
  ([7, 7, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1], 8454655),
  ([7, 7, 6, 2, 2, 2, 1, 1, 1, 1, 1], 8454591),
  ([7, 7, 6, 2, 2, 2, 2, 1, 1, 1], 8454575),
  ([7, 7, 6, 2, 2, 2, 2, 2, 1], 8454571),
  ([7, 7, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1], 8466679),
  ([7, 7, 6, 3, 2, 1, 1, 1, 1, 1, 1], 8454527),
  ([7, 7, 6, 3, 2, 2, 1, 1, 1, 1], 8454495),
  ([7, 7, 6, 3, 2, 2, 2, 1, 1], 8454491),
  ([7, 7, 6, 3, 2, 2, 2, 2], 8454570),
  ([7, 7, 6, 3, 3, 1, 1, 1, 1, 1], 8454519),
  ([7, 7, 6, 3, 3, 2, 1, 1, 1], 8454479),
  ([7, 7, 6, 3, 3, 2, 2, 1], 8454475),
  ([7, 7, 6, 3, 3, 3, 1, 1], 8454477),
  ([7, 7, 6, 3, 3, 3, 2], 8454474),
  ([7, 7, 6, 4, 1, 1, 1, 1, 1, 1, 1], 8466663),
  ([7, 7, 6, 4, 2, 1, 1, 1, 1, 1], 8454463),
  ([7, 7, 6, 4, 2, 2, 1, 1, 1], 8454447),
  ([7, 7, 6, 4, 2, 2, 2, 1], 8454443),
  ([7, 7, 6, 4, 3, 1, 1, 1, 1], 8454455),
  ([7, 7, 6, 4, 3, 2, 1, 1], 8454445),
  ([7, 7, 6, 4, 3, 2, 2], 8454442),
  ([7, 7, 6, 4, 3, 3, 1], 8454473),
  ([7, 7, 6, 4, 4, 1, 1, 1], 8454439),
  ([7, 7, 6, 4, 4, 2, 1], 8454435),
  ([7, 7, 6, 4, 4, 3], 8455312),
  ([7, 7, 6, 5, 1, 1, 1, 1, 1, 1], 8466631),
  ([7, 7, 6, 5, 2, 1, 1, 1, 1], 8454431),
  ([7, 7, 6, 5, 2, 2, 1, 1], 8454427),
  ([7, 7, 6, 5, 2, 2, 2], 8454562),
  ([7, 7, 6, 5, 3, 1, 1, 1], 8454423),
  ([7, 7, 6, 5, 3, 2, 1], 8454419),
  ([7, 7, 6, 5, 3, 3], 8454472),
  ([7, 7, 6, 5, 4, 1, 1], 8454421),
  ([7, 7, 6, 5, 4, 2], 8454418),
  ([7, 7, 6, 5, 5, 1], 8454417),
  ([7, 7, 6, 6, 1, 1, 1, 1, 1], 8466567),
  ([7, 7, 6, 6, 2, 1, 1, 1], 8454415),
  ([7, 7, 6, 6, 2, 2, 1], 8454411),
  ([7, 7, 6, 6, 3, 1, 1], 8454413),
  ([7, 7, 6, 6, 3, 2], 8454410),
  ([7, 7, 6, 6, 4, 1], 8454409),
  ([7, 7, 6, 6, 5], 8454408),
  ([7, 7, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8486663),
  ([7, 7, 7, 2, 1, 1, 1, 1, 1, 1, 1, 1], 8462591),
  ([7, 7, 7, 2, 2, 1, 1, 1, 1, 1, 1], 8458367),
  ([7, 7, 7, 2, 2, 2, 1, 1, 1, 1], 8458335),
  ([7, 7, 7, 2, 2, 2, 2, 1, 1], 8458331),
  ([7, 7, 7, 2, 2, 2, 2, 2], 8459650),
  ([7, 7, 7, 3, 1, 1, 1, 1, 1, 1, 1], 8462583),
  ([7, 7, 7, 3, 2, 1, 1, 1, 1, 1], 8456255),
  ([7, 7, 7, 3, 2, 2, 1, 1, 1], 8456239),
  ([7, 7, 7, 3, 2, 2, 2, 1], 8456235),
  ([7, 7, 7, 3, 3, 1, 1, 1, 1], 8456247),
  ([7, 7, 7, 3, 3, 2, 1, 1], 8456237),
  ([7, 7, 7, 3, 3, 2, 2], 8456234),
  ([7, 7, 7, 3, 3, 3, 1], 8456513),
  ([7, 7, 7, 4, 1, 1, 1, 1, 1, 1], 8462567),
  ([7, 7, 7, 4, 2, 1, 1, 1, 1], 8455199),
  ([7, 7, 7, 4, 2, 2, 1, 1], 8455195),
  ([7, 7, 7, 4, 2, 2, 2], 8455554),
  ([7, 7, 7, 4, 3, 1, 1, 1], 8455191),
  ([7, 7, 7, 4, 3, 2, 1], 8455187),
  ([7, 7, 7, 4, 3, 3], 8456480),
  ([7, 7, 7, 4, 4, 1, 1], 8455189),
  ([7, 7, 7, 4, 4, 2], 8455186),
  ([7, 7, 7, 5, 1, 1, 1, 1, 1], 8462535),
  ([7, 7, 7, 5, 2, 1, 1, 1], 8454671),
  ([7, 7, 7, 5, 2, 2, 1], 8454667),
  ([7, 7, 7, 5, 3, 1, 1], 8454669),
  ([7, 7, 7, 5, 3, 2], 8454666),
  ([7, 7, 7, 5, 4, 1], 8454665),
  ([7, 7, 7, 5, 5], 8454664),
  ([7, 7, 7, 6, 1, 1, 1, 1], 8462471),
  ([7, 7, 7, 6, 2, 1, 1], 8454533),
  ([7, 7, 7, 6, 2, 2], 8454530),
  ([7, 7, 7, 6, 3, 1], 8454465),
  ([7, 7, 7, 6, 4], 8454432),
  ([7, 7, 7, 7, 1, 1, 1], 8462469),
  ([7, 7, 7, 7, 2, 1], 8458305),
  ([7, 7, 7, 7, 3], 8456224),
  ([8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8388607),
  ([8, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 6291455),
  ([8, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 5767167),
  ([8, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 5636095),
  ([8, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 5603327),
  ([8, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 5586943),
  ([8, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 5578751),
  ([8, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 5576703),
  ([8, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 5576191),
  ([8, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 5576127),
  ([8, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1], 5576111),
  ([8, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1], 5576107),
  ([8, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 5242879),
  ([8, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4980735),
  ([8, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4915199),
  ([8, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4898815),
  ([8, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4890623),
  ([8, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4888575),
  ([8, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 4888063),
  ([8, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 4887999),
  ([8, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1], 4887983),
  ([8, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1], 4887979),
  ([8, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], 4887978),
  ([8, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4849663),
  ([8, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4816895),
  ([8, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4800511),
  ([8, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4792319),
  ([8, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4790271),
  ([8, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 4789759),
  ([8, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 4789695),
  ([8, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1], 4789679),
  ([8, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1], 4789675),
  ([8, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4816887),
  ([8, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4800255),
  ([8, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4788223),
  ([8, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 4787199),
  ([8, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 4787135),
  ([8, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1], 4787119),
  ([8, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1], 4787115),
  ([8, 3, 3, 3, 2, 2, 2, 2, 2, 2, 2], 4789674),
  ([8, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4800247),
  ([8, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4787967),
  ([8, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1], 4786687),
  ([8, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1], 4786623),
  ([8, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1], 4786607),
  ([8, 3, 3, 3, 3, 2, 2, 2, 2, 2, 1], 4786603),
  ([8, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 4787959),
  ([8, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1], 4786559),
  ([8, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1], 4786527),
  ([8, 3, 3, 3, 3, 3, 2, 2, 2, 1, 1], 4786523),
  ([8, 3, 3, 3, 3, 3, 2, 2, 2, 2], 4786602),
  ([8, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1], 4786551),
  ([8, 3, 3, 3, 3, 3, 3, 2, 1, 1, 1], 4786511),
  ([8, 3, 3, 3, 3, 3, 3, 2, 2, 1], 4786507),
  ([8, 3, 3, 3, 3, 3, 3, 3, 1, 1], 4786509),
  ([8, 3, 3, 3, 3, 3, 3, 3, 2], 4786506),
  ([8, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4718591),
  ([8, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4587519),
  ([8, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4554751),
  ([8, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4538367),
  ([8, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4530175),
  ([8, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4528127),
  ([8, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 4527615),
  ([8, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 4527551),
  ([8, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1], 4527535),
  ([8, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1], 4527531),
  ([8, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4521983),
  ([8, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4505599),
  ([8, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4497407),
  ([8, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4495359),
  ([8, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 4494847),
  ([8, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 4494783),
  ([8, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1], 4494767),
  ([8, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1], 4494763),
  ([8, 4, 3, 2, 2, 2, 2, 2, 2, 2, 2], 4494762),
  ([8, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4505343),
  ([8, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4493311),
  ([8, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4492287),
  ([8, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 4492223),
  ([8, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1], 4492207),
  ([8, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1], 4492203),
  ([8, 4, 3, 3, 2, 2, 2, 2, 2, 2, 1], 4492202),
  ([8, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4493055),
  ([8, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 4491775),
  ([8, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1], 4491711),
  ([8, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1], 4491695),
  ([8, 4, 3, 3, 3, 2, 2, 2, 2, 1, 1], 4491691),
  ([8, 4, 3, 3, 3, 2, 2, 2, 2, 2], 4491690),
  ([8, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1], 4491647),
  ([8, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1], 4491615),
  ([8, 4, 3, 3, 3, 3, 2, 2, 1, 1, 1], 4491607),
  ([8, 4, 3, 3, 3, 3, 2, 2, 2, 1], 4491603),
  ([8, 4, 3, 3, 3, 3, 3, 1, 1, 1, 1], 4491599),
  ([8, 4, 3, 3, 3, 3, 3, 2, 1, 1], 4491595),
  ([8, 4, 3, 3, 3, 3, 3, 2, 2], 4491594),
  ([8, 4, 3, 3, 3, 3, 3, 3, 1], 4491593),
  ([8, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4489215),
  ([8, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4472831),
  ([8, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4464639),
  ([8, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4462591),
  ([8, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 4462079),
  ([8, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 4462015),
  ([8, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1], 4461999),
  ([8, 4, 4, 2, 2, 2, 2, 2, 2, 2, 1], 4461995),
  ([8, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4472575),
  ([8, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4460543),
  ([8, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 4459519),
  ([8, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1], 4459455),
  ([8, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1], 4459439),
  ([8, 4, 4, 3, 2, 2, 2, 2, 2, 1, 1], 4459435),
  ([8, 4, 4, 3, 2, 2, 2, 2, 2, 2], 4490666),
  ([8, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4460287),
  ([8, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1], 4459007),
  ([8, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1], 4458943),
  ([8, 4, 4, 3, 3, 2, 2, 2, 1, 1, 1], 4458927),
  ([8, 4, 4, 3, 3, 2, 2, 2, 2, 1], 4458923),
  ([8, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1], 4458879),
  ([8, 4, 4, 3, 3, 3, 2, 1, 1, 1, 1], 4458847),
  ([8, 4, 4, 3, 3, 3, 2, 2, 1, 1], 4458843),
  ([8, 4, 4, 3, 3, 3, 2, 2, 2], 4490570),
  ([8, 4, 4, 3, 3, 3, 3, 1, 1, 1], 4458831),
  ([8, 4, 4, 3, 3, 3, 3, 2, 1], 4458827),
  ([8, 4, 4, 3, 3, 3, 3, 3], 4491592),
  ([8, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4472063),
  ([8, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4458495),
  ([8, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1], 4457983),
  ([8, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1], 4457919),
  ([8, 4, 4, 4, 2, 2, 2, 2, 1, 1, 1], 4457903),
  ([8, 4, 4, 4, 2, 2, 2, 2, 2, 1], 4457899),
  ([8, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1], 4458239),
  ([8, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1], 4457855),
  ([8, 4, 4, 4, 3, 2, 2, 1, 1, 1, 1], 4457823),
  ([8, 4, 4, 4, 3, 2, 2, 2, 1, 1], 4457819),
  ([8, 4, 4, 4, 3, 2, 2, 2, 2], 4490410),
  ([8, 4, 4, 4, 3, 3, 1, 1, 1, 1, 1], 4458143),
  ([8, 4, 4, 4, 3, 3, 2, 1, 1, 1], 4457807),
  ([8, 4, 4, 4, 3, 3, 2, 2, 1], 4457803),
  ([8, 4, 4, 4, 3, 3, 3, 1, 1], 4490389),
  ([8, 4, 4, 4, 3, 3, 3, 2], 4490386),
  ([8, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1], 4457727),
  ([8, 4, 4, 4, 4, 2, 1, 1, 1, 1, 1], 4457663),
  ([8, 4, 4, 4, 4, 2, 2, 1, 1, 1], 4457647),
  ([8, 4, 4, 4, 4, 2, 2, 2, 1], 4457643),
  ([8, 4, 4, 4, 4, 3, 1, 1, 1, 1], 4457631),
  ([8, 4, 4, 4, 4, 3, 2, 1, 1], 4457627),
  ([8, 4, 4, 4, 4, 3, 2, 2], 4490378),
  ([8, 4, 4, 4, 4, 3, 3, 1], 4490377),
  ([8, 4, 4, 4, 4, 4, 1, 1, 1], 4457615),
  ([8, 4, 4, 4, 4, 4, 2, 1], 4457611),
  ([8, 4, 4, 4, 4, 4, 3], 4490376),
  ([8, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4456447),
  ([8, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4390911),
  ([8, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4374527),
  ([8, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4366335),
  ([8, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4364287),
  ([8, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 4363775),
  ([8, 5, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 4363711),
  ([8, 5, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1], 4363695),
  ([8, 5, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1], 4363691),
  ([8, 5, 2, 2, 2, 2, 2, 2, 2, 2, 2], 4363690),
  ([8, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4358143),
  ([8, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4341759),
  ([8, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4333567),
  ([8, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4331519),
  ([8, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 4331007),
  ([8, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 4330943),
  ([8, 5, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1], 4330927),
  ([8, 5, 3, 2, 2, 2, 2, 2, 2, 2, 1], 4330923),
  ([8, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4341503),
  ([8, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4329471),
  ([8, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 4328447),
  ([8, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1], 4328383),
  ([8, 5, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1], 4328367),
  ([8, 5, 3, 3, 2, 2, 2, 2, 2, 1, 1], 4328363),
  ([8, 5, 3, 3, 2, 2, 2, 2, 2, 2], 4360618),
  ([8, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4329215),
  ([8, 5, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1], 4327935),
  ([8, 5, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1], 4327871),
  ([8, 5, 3, 3, 3, 2, 2, 2, 1, 1, 1], 4327855),
  ([8, 5, 3, 3, 3, 2, 2, 2, 2, 1], 4327851),
  ([8, 5, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1], 4327807),
  ([8, 5, 3, 3, 3, 3, 2, 1, 1, 1, 1], 4327775),
  ([8, 5, 3, 3, 3, 3, 2, 2, 1, 1], 4327771),
  ([8, 5, 3, 3, 3, 3, 2, 2, 2], 4360522),
  ([8, 5, 3, 3, 3, 3, 3, 1, 1, 1], 4327759),
  ([8, 5, 3, 3, 3, 3, 3, 2, 1], 4327755),
  ([8, 5, 3, 3, 3, 3, 3, 3], 4786504),
  ([8, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4358135),
  ([8, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4341751),
  ([8, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4333559),
  ([8, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 4331511),
  ([8, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 4330999),
  ([8, 5, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1], 4330935),
  ([8, 5, 4, 2, 2, 2, 2, 2, 2, 1, 1], 4330925),
  ([8, 5, 4, 2, 2, 2, 2, 2, 2, 2], 4330922),
  ([8, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4340991),
  ([8, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4327423),
  ([8, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1], 4326911),
  ([8, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1], 4326847),
  ([8, 5, 4, 3, 2, 2, 2, 2, 1, 1, 1], 4326831),
  ([8, 5, 4, 3, 2, 2, 2, 2, 2, 1], 4326827),
  ([8, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 4327167),
  ([8, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1], 4326783),
  ([8, 5, 4, 3, 3, 2, 2, 1, 1, 1, 1], 4326751),
  ([8, 5, 4, 3, 3, 2, 2, 2, 1, 1], 4326747),
  ([8, 5, 4, 3, 3, 2, 2, 2, 2], 4327850),
  ([8, 5, 4, 3, 3, 3, 1, 1, 1, 1, 1], 4327071),
  ([8, 5, 4, 3, 3, 3, 2, 1, 1, 1], 4326735),
  ([8, 5, 4, 3, 3, 3, 2, 2, 1], 4326731),
  ([8, 5, 4, 3, 3, 3, 3, 1, 1], 4327757),
  ([8, 5, 4, 3, 3, 3, 3, 2], 4327754),
  ([8, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4340983),
  ([8, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1], 4327415),
  ([8, 5, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1], 4326903),
  ([8, 5, 4, 4, 2, 2, 2, 1, 1, 1, 1], 4326839),
  ([8, 5, 4, 4, 2, 2, 2, 2, 1, 1], 4326829),
  ([8, 5, 4, 4, 2, 2, 2, 2, 2], 4326826),
  ([8, 5, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1], 4326655),
  ([8, 5, 4, 4, 3, 2, 1, 1, 1, 1, 1], 4326591),
  ([8, 5, 4, 4, 3, 2, 2, 1, 1, 1], 4326575),
  ([8, 5, 4, 4, 3, 2, 2, 2, 1], 4326571),
  ([8, 5, 4, 4, 3, 3, 1, 1, 1, 1], 4326559),
  ([8, 5, 4, 4, 3, 3, 2, 1, 1], 4326555),
  ([8, 5, 4, 4, 3, 3, 2, 2], 4326730),
  ([8, 5, 4, 4, 3, 3, 3, 1], 4489801),
  ([8, 5, 4, 4, 4, 1, 1, 1, 1, 1, 1], 4326647),
  ([8, 5, 4, 4, 4, 2, 1, 1, 1, 1], 4326583),
  ([8, 5, 4, 4, 4, 2, 2, 1, 1], 4326573),
  ([8, 5, 4, 4, 4, 2, 2, 2], 4326570),
  ([8, 5, 4, 4, 4, 3, 1, 1, 1], 4326543),
  ([8, 5, 4, 4, 4, 3, 2, 1], 4326539),
  ([8, 5, 4, 4, 4, 3, 3], 4489800),
  ([8, 5, 4, 4, 4, 4, 1, 1], 4326541),
  ([8, 5, 4, 4, 4, 4, 2], 4326538),
  ([8, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4358119),
  ([8, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4341735),
  ([8, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4333543),
  ([8, 5, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 4331495),
  ([8, 5, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1], 4330983),
  ([8, 5, 5, 2, 2, 2, 2, 2, 1, 1, 1], 4330919),
  ([8, 5, 5, 2, 2, 2, 2, 2, 2, 1], 4330915),
  ([8, 5, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4339967),
  ([8, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 4326399),
  ([8, 5, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1], 4326335),
  ([8, 5, 5, 3, 2, 2, 2, 1, 1, 1, 1], 4326319),
  ([8, 5, 5, 3, 2, 2, 2, 2, 1, 1], 4326315),
  ([8, 5, 5, 3, 2, 2, 2, 2, 2], 4330834),
  ([8, 5, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1], 4326143),
  ([8, 5, 5, 3, 3, 2, 1, 1, 1, 1, 1], 4326079),
  ([8, 5, 5, 3, 3, 2, 2, 1, 1, 1], 4326063),
  ([8, 5, 5, 3, 3, 2, 2, 2, 1], 4326059),
  ([8, 5, 5, 3, 3, 3, 1, 1, 1, 1], 4326047),
  ([8, 5, 5, 3, 3, 3, 2, 1, 1], 4326043),
  ([8, 5, 5, 3, 3, 3, 2, 2], 4327762),
  ([8, 5, 5, 3, 3, 3, 3, 1], 4327753),
  ([8, 5, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4339959),
  ([8, 5, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1], 4326391),
  ([8, 5, 5, 4, 2, 2, 1, 1, 1, 1, 1], 4326327),
  ([8, 5, 5, 4, 2, 2, 2, 1, 1, 1], 4326317),
  ([8, 5, 5, 4, 2, 2, 2, 2, 1], 4326314),
  ([8, 5, 5, 4, 3, 1, 1, 1, 1, 1, 1], 4326015),
  ([8, 5, 5, 4, 3, 2, 1, 1, 1, 1], 4325983),
  ([8, 5, 5, 4, 3, 2, 2, 1, 1], 4325979),
  ([8, 5, 5, 4, 3, 2, 2, 2], 4326058),
  ([8, 5, 5, 4, 3, 3, 1, 1, 1], 4325967),
  ([8, 5, 5, 4, 3, 3, 2, 1], 4325963),
  ([8, 5, 5, 4, 3, 3, 3], 4489872),
  ([8, 5, 5, 4, 4, 1, 1, 1, 1, 1], 4326007),
  ([8, 5, 5, 4, 4, 2, 1, 1, 1], 4325975),
  ([8, 5, 5, 4, 4, 2, 2, 1], 4325971),
  ([8, 5, 5, 4, 4, 3, 1, 1], 4325965),
  ([8, 5, 5, 4, 4, 3, 2], 4325962),
  ([8, 5, 5, 4, 4, 4, 1], 4326537),
  ([8, 5, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1], 4339943),
  ([8, 5, 5, 5, 2, 1, 1, 1, 1, 1, 1], 4326375),
  ([8, 5, 5, 5, 2, 2, 1, 1, 1, 1], 4326311),
  ([8, 5, 5, 5, 2, 2, 2, 1, 1], 4326307),
  ([8, 5, 5, 5, 2, 2, 2, 2], 4330578),
  ([8, 5, 5, 5, 3, 1, 1, 1, 1, 1], 4325951),
  ([8, 5, 5, 5, 3, 2, 1, 1, 1], 4325935),
  ([8, 5, 5, 5, 3, 2, 2, 1], 4325931),
  ([8, 5, 5, 5, 3, 3, 1, 1], 4326037),
  ([8, 5, 5, 5, 3, 3, 2], 4326034),
  ([8, 5, 5, 5, 4, 1, 1, 1, 1], 4325943),
  ([8, 5, 5, 5, 4, 2, 1, 1], 4325933),
  ([8, 5, 5, 5, 4, 2, 2], 4325930),
  ([8, 5, 5, 5, 4, 3, 1], 4325961),
  ([8, 5, 5, 5, 4, 4], 34635912),
  ([8, 5, 5, 5, 5, 1, 1, 1], 4325927),
  ([8, 5, 5, 5, 5, 2, 1], 4325923),
  ([8, 5, 5, 5, 5, 3], 34635920),
  ([8, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4325375),
  ([8, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4292607),
  ([8, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4276223),
  ([8, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4268031),
  ([8, 6, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4265983),
  ([8, 6, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 4265471),
  ([8, 6, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 4265407),
  ([8, 6, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1], 4265391),
  ([8, 6, 2, 2, 2, 2, 2, 2, 2, 2, 1], 4265387),
  ([8, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4292599),
  ([8, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4275967),
  ([8, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4263935),
  ([8, 6, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 4262911),
  ([8, 6, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 4262847),
  ([8, 6, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1], 4262831),
  ([8, 6, 3, 2, 2, 2, 2, 2, 2, 1, 1], 4262827),
  ([8, 6, 3, 2, 2, 2, 2, 2, 2, 2], 4265386),
  ([8, 6, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4275959),
  ([8, 6, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4263679),
  ([8, 6, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1], 4262399),
  ([8, 6, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1], 4262335),
  ([8, 6, 3, 3, 2, 2, 2, 2, 1, 1, 1], 4262319),
  ([8, 6, 3, 3, 2, 2, 2, 2, 2, 1], 4262315),
  ([8, 6, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 4263671),
  ([8, 6, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1], 4262271),
  ([8, 6, 3, 3, 3, 2, 2, 1, 1, 1, 1], 4262239),
  ([8, 6, 3, 3, 3, 2, 2, 2, 1, 1], 4262235),
  ([8, 6, 3, 3, 3, 2, 2, 2, 2], 4262314),
  ([8, 6, 3, 3, 3, 3, 1, 1, 1, 1, 1], 4262263),
  ([8, 6, 3, 3, 3, 3, 2, 1, 1, 1], 4262223),
  ([8, 6, 3, 3, 3, 3, 2, 2, 1], 4262219),
  ([8, 6, 3, 3, 3, 3, 3, 1, 1], 4262221),
  ([8, 6, 3, 3, 3, 3, 3, 2], 4262218),
  ([8, 6, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4292583),
  ([8, 6, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4275455),
  ([8, 6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4261887),
  ([8, 6, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 4261375),
  ([8, 6, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1], 4261311),
  ([8, 6, 4, 2, 2, 2, 2, 2, 1, 1, 1], 4261295),
  ([8, 6, 4, 2, 2, 2, 2, 2, 2, 1], 4261291),
  ([8, 6, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4275447),
  ([8, 6, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 4261631),
  ([8, 6, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1], 4261247),
  ([8, 6, 4, 3, 2, 2, 2, 1, 1, 1, 1], 4261215),
  ([8, 6, 4, 3, 2, 2, 2, 2, 1, 1], 4261211),
  ([8, 6, 4, 3, 2, 2, 2, 2, 2], 4261290),
  ([8, 6, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1], 4261623),
  ([8, 6, 4, 3, 3, 2, 1, 1, 1, 1, 1], 4261239),
  ([8, 6, 4, 3, 3, 2, 2, 1, 1, 1], 4261199),
  ([8, 6, 4, 3, 3, 2, 2, 2, 1], 4261195),
  ([8, 6, 4, 3, 3, 3, 1, 1, 1, 1], 4261527),
  ([8, 6, 4, 3, 3, 3, 2, 1, 1], 4261197),
  ([8, 6, 4, 3, 3, 3, 2, 2], 4261194),
  ([8, 6, 4, 3, 3, 3, 3, 1], 4262217),
  ([8, 6, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4275431),
  ([8, 6, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1], 4261119),
  ([8, 6, 4, 4, 2, 2, 1, 1, 1, 1, 1], 4261055),
  ([8, 6, 4, 4, 2, 2, 2, 1, 1, 1], 4261039),
  ([8, 6, 4, 4, 2, 2, 2, 2, 1], 4261035),
  ([8, 6, 4, 4, 3, 1, 1, 1, 1, 1, 1], 4261111),
  ([8, 6, 4, 4, 3, 2, 1, 1, 1, 1], 4261023),
  ([8, 6, 4, 4, 3, 2, 2, 1, 1], 4261019),
  ([8, 6, 4, 4, 3, 2, 2, 2], 4261034),
  ([8, 6, 4, 4, 3, 3, 1, 1, 1], 4261015),
  ([8, 6, 4, 4, 3, 3, 2, 1], 4261011),
  ([8, 6, 4, 4, 3, 3, 3], 4489544),
  ([8, 6, 4, 4, 4, 1, 1, 1, 1, 1], 4261095),
  ([8, 6, 4, 4, 4, 2, 1, 1, 1], 4261007),
  ([8, 6, 4, 4, 4, 2, 2, 1], 4261003),
  ([8, 6, 4, 4, 4, 3, 1, 1], 4261005),
  ([8, 6, 4, 4, 4, 3, 2], 4261002),
  ([8, 6, 4, 4, 4, 4, 1], 4261001),
  ([8, 6, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4292551),
  ([8, 6, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4274431),
  ([8, 6, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 4260863),
  ([8, 6, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1], 4260799),
  ([8, 6, 5, 2, 2, 2, 2, 1, 1, 1, 1], 4260783),
  ([8, 6, 5, 2, 2, 2, 2, 2, 1, 1], 4260779),
  ([8, 6, 5, 2, 2, 2, 2, 2, 2], 4265378),
  ([8, 6, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4274423),
  ([8, 6, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1], 4260607),
  ([8, 6, 5, 3, 2, 2, 1, 1, 1, 1, 1], 4260543),
  ([8, 6, 5, 3, 2, 2, 2, 1, 1, 1], 4260527),
  ([8, 6, 5, 3, 2, 2, 2, 2, 1], 4260523),
  ([8, 6, 5, 3, 3, 1, 1, 1, 1, 1, 1], 4260599),
  ([8, 6, 5, 3, 3, 2, 1, 1, 1, 1], 4260511),
  ([8, 6, 5, 3, 3, 2, 2, 1, 1], 4260507),
  ([8, 6, 5, 3, 3, 2, 2, 2], 4260522),
  ([8, 6, 5, 3, 3, 3, 1, 1, 1], 4260503),
  ([8, 6, 5, 3, 3, 3, 2, 1], 4260499),
  ([8, 6, 5, 3, 3, 3, 3], 4262216),
  ([8, 6, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1], 4274407),
  ([8, 6, 5, 4, 2, 1, 1, 1, 1, 1, 1], 4260479),
  ([8, 6, 5, 4, 2, 2, 1, 1, 1, 1], 4260447),
  ([8, 6, 5, 4, 2, 2, 2, 1, 1], 4260443),
  ([8, 6, 5, 4, 2, 2, 2, 2], 4261282),
  ([8, 6, 5, 4, 3, 1, 1, 1, 1, 1], 4260471),
  ([8, 6, 5, 4, 3, 2, 1, 1, 1], 4260431),
  ([8, 6, 5, 4, 3, 2, 2, 1], 4260427),
  ([8, 6, 5, 4, 3, 3, 1, 1], 4260429),
  ([8, 6, 5, 4, 3, 3, 2], 4260426),
  ([8, 6, 5, 4, 4, 1, 1, 1, 1], 4260455),
  ([8, 6, 5, 4, 4, 2, 1, 1], 4260437),
  ([8, 6, 5, 4, 4, 2, 2], 4260434),
  ([8, 6, 5, 4, 4, 3, 1], 4260425),
  ([8, 6, 5, 4, 4, 4], 4261000),
  ([8, 6, 5, 5, 1, 1, 1, 1, 1, 1, 1], 4274375),
  ([8, 6, 5, 5, 2, 1, 1, 1, 1, 1], 4260415),
  ([8, 6, 5, 5, 2, 2, 1, 1, 1], 4260399),
  ([8, 6, 5, 5, 2, 2, 2, 1], 4260395),
  ([8, 6, 5, 5, 3, 1, 1, 1, 1], 4260407),
  ([8, 6, 5, 5, 3, 2, 1, 1], 4260397),
  ([8, 6, 5, 5, 3, 2, 2], 4260394),
  ([8, 6, 5, 5, 3, 3, 1], 4260497),
  ([8, 6, 5, 5, 4, 1, 1, 1], 4260391),
  ([8, 6, 5, 5, 4, 2, 1], 4260387)
]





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


/-- Certificate rows 2500..2999. -/
def data05 : List Row := [
  ([8, 6, 5, 5, 4, 3], 4260424),
  ([8, 6, 5, 5, 5, 1, 1], 4260389),
  ([8, 6, 5, 5, 5, 2], 4260386),
  ([8, 6, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4292487),
  ([8, 6, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4272383),
  ([8, 6, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1], 4260351),
  ([8, 6, 6, 2, 2, 2, 1, 1, 1, 1, 1], 4260287),
  ([8, 6, 6, 2, 2, 2, 2, 1, 1, 1], 4260271),
  ([8, 6, 6, 2, 2, 2, 2, 2, 1], 4260267),
  ([8, 6, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1], 4272375),
  ([8, 6, 6, 3, 2, 1, 1, 1, 1, 1, 1], 4260223),
  ([8, 6, 6, 3, 2, 2, 1, 1, 1, 1], 4260191),
  ([8, 6, 6, 3, 2, 2, 2, 1, 1], 4260187),
  ([8, 6, 6, 3, 2, 2, 2, 2], 4260266),
  ([8, 6, 6, 3, 3, 1, 1, 1, 1, 1], 4260215),
  ([8, 6, 6, 3, 3, 2, 1, 1, 1], 4260175),
  ([8, 6, 6, 3, 3, 2, 2, 1], 4260171),
  ([8, 6, 6, 3, 3, 3, 1, 1], 4260173),
  ([8, 6, 6, 3, 3, 3, 2], 4260170),
  ([8, 6, 6, 4, 1, 1, 1, 1, 1, 1, 1], 4272359),
  ([8, 6, 6, 4, 2, 1, 1, 1, 1, 1], 4260159),
  ([8, 6, 6, 4, 2, 2, 1, 1, 1], 4260143),
  ([8, 6, 6, 4, 2, 2, 2, 1], 4260139),
  ([8, 6, 6, 4, 3, 1, 1, 1, 1], 4260151),
  ([8, 6, 6, 4, 3, 2, 1, 1], 4260141),
  ([8, 6, 6, 4, 3, 2, 2], 4260138),
  ([8, 6, 6, 4, 3, 3, 1], 4260169),
  ([8, 6, 6, 4, 4, 1, 1, 1], 4260135),
  ([8, 6, 6, 4, 4, 2, 1], 4260131),
  ([8, 6, 6, 4, 4, 3], 4261008),
  ([8, 6, 6, 5, 1, 1, 1, 1, 1, 1], 4272327),
  ([8, 6, 6, 5, 2, 1, 1, 1, 1], 4260127),
  ([8, 6, 6, 5, 2, 2, 1, 1], 4260123),
  ([8, 6, 6, 5, 2, 2, 2], 4260258),
  ([8, 6, 6, 5, 3, 1, 1, 1], 4260119),
  ([8, 6, 6, 5, 3, 2, 1], 4260115),
  ([8, 6, 6, 5, 3, 3], 4260168),
  ([8, 6, 6, 5, 4, 1, 1], 4260117),
  ([8, 6, 6, 5, 4, 2], 4260114),
  ([8, 6, 6, 5, 5, 1], 4260113),
  ([8, 6, 6, 6, 1, 1, 1, 1, 1], 4272263),
  ([8, 6, 6, 6, 2, 1, 1, 1], 4260111),
  ([8, 6, 6, 6, 2, 2, 1], 4260107),
  ([8, 6, 6, 6, 3, 1, 1], 4260109),
  ([8, 6, 6, 6, 3, 2], 4260106),
  ([8, 6, 6, 6, 4, 1], 4260105),
  ([8, 6, 6, 6, 5], 4260104),
  ([8, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4259839),
  ([8, 7, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4243455),
  ([8, 7, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4235263),
  ([8, 7, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4233215),
  ([8, 7, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 4232703),
  ([8, 7, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 4232639),
  ([8, 7, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1], 4232623),
  ([8, 7, 2, 2, 2, 2, 2, 2, 2, 1, 1], 4232619),
  ([8, 7, 2, 2, 2, 2, 2, 2, 2, 2], 4232618),
  ([8, 7, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4243199),
  ([8, 7, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4231167),
  ([8, 7, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4230143),
  ([8, 7, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 4230079),
  ([8, 7, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1], 4230063),
  ([8, 7, 3, 2, 2, 2, 2, 2, 1, 1, 1], 4230059),
  ([8, 7, 3, 2, 2, 2, 2, 2, 2, 1], 4230058),
  ([8, 7, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4230911),
  ([8, 7, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 4229631),
  ([8, 7, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1], 4229567),
  ([8, 7, 3, 3, 2, 2, 2, 1, 1, 1, 1], 4229551),
  ([8, 7, 3, 3, 2, 2, 2, 2, 1, 1], 4229547),
  ([8, 7, 3, 3, 2, 2, 2, 2, 2], 4229546),
  ([8, 7, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1], 4229503),
  ([8, 7, 3, 3, 3, 2, 1, 1, 1, 1, 1], 4229471),
  ([8, 7, 3, 3, 3, 2, 2, 1, 1, 1], 4229463),
  ([8, 7, 3, 3, 3, 2, 2, 2, 1], 4229459),
  ([8, 7, 3, 3, 3, 3, 1, 1, 1, 1], 4229455),
  ([8, 7, 3, 3, 3, 3, 2, 1, 1], 4229451),
  ([8, 7, 3, 3, 3, 3, 2, 2], 4229450),
  ([8, 7, 3, 3, 3, 3, 3, 1], 4229449),
  ([8, 7, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4242687),
  ([8, 7, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4229119),
  ([8, 7, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 4228607),
  ([8, 7, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1], 4228543),
  ([8, 7, 4, 2, 2, 2, 2, 1, 1, 1, 1], 4228527),
  ([8, 7, 4, 2, 2, 2, 2, 2, 1, 1], 4228523),
  ([8, 7, 4, 2, 2, 2, 2, 2, 2], 4228522),
  ([8, 7, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4228863),
  ([8, 7, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1], 4228479),
  ([8, 7, 4, 3, 2, 2, 1, 1, 1, 1, 1], 4228447),
  ([8, 7, 4, 3, 2, 2, 2, 1, 1, 1], 4228439),
  ([8, 7, 4, 3, 2, 2, 2, 2, 1], 4228435),
  ([8, 7, 4, 3, 3, 1, 1, 1, 1, 1, 1], 4228767),
  ([8, 7, 4, 3, 3, 2, 1, 1, 1, 1], 4228431),
  ([8, 7, 4, 3, 3, 2, 2, 1, 1], 4228427),
  ([8, 7, 4, 3, 3, 2, 2, 2], 4228426),
  ([8, 7, 4, 3, 3, 3, 1, 1, 1], 4228757),
  ([8, 7, 4, 3, 3, 3, 2, 1], 4228425),
  ([8, 7, 4, 3, 3, 3, 3], 4229448),
  ([8, 7, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1], 4228351),
  ([8, 7, 4, 4, 2, 1, 1, 1, 1, 1, 1], 4228287),
  ([8, 7, 4, 4, 2, 2, 1, 1, 1, 1], 4228271),
  ([8, 7, 4, 4, 2, 2, 2, 1, 1], 4228267),
  ([8, 7, 4, 4, 2, 2, 2, 2], 4228266),
  ([8, 7, 4, 4, 3, 1, 1, 1, 1, 1], 4228255),
  ([8, 7, 4, 4, 3, 2, 1, 1, 1], 4228247),
  ([8, 7, 4, 4, 3, 2, 2, 1], 4228243),
  ([8, 7, 4, 4, 3, 3, 1, 1], 4228245),
  ([8, 7, 4, 4, 3, 3, 2], 4228242),
  ([8, 7, 4, 4, 4, 1, 1, 1, 1], 4228239),
  ([8, 7, 4, 4, 4, 2, 1, 1], 4228235),
  ([8, 7, 4, 4, 4, 2, 2], 4228234),
  ([8, 7, 4, 4, 4, 3, 1], 4228233),
  ([8, 7, 4, 4, 4, 4], 4228232),
  ([8, 7, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4241663),
  ([8, 7, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4228095),
  ([8, 7, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1], 4228031),
  ([8, 7, 5, 2, 2, 2, 1, 1, 1, 1, 1], 4228015),
  ([8, 7, 5, 2, 2, 2, 2, 1, 1, 1], 4228011),
  ([8, 7, 5, 2, 2, 2, 2, 2, 1], 4228010),
  ([8, 7, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1], 4227839),
  ([8, 7, 5, 3, 2, 1, 1, 1, 1, 1, 1], 4227775),
  ([8, 7, 5, 3, 2, 2, 1, 1, 1, 1], 4227759),
  ([8, 7, 5, 3, 2, 2, 2, 1, 1], 4227755),
  ([8, 7, 5, 3, 2, 2, 2, 2], 4227754),
  ([8, 7, 5, 3, 3, 1, 1, 1, 1, 1], 4227743),
  ([8, 7, 5, 3, 3, 2, 1, 1, 1], 4227735),
  ([8, 7, 5, 3, 3, 2, 2, 1], 4227731),
  ([8, 7, 5, 3, 3, 3, 1, 1], 4227733),
  ([8, 7, 5, 3, 3, 3, 2], 4227730),
  ([8, 7, 5, 4, 1, 1, 1, 1, 1, 1, 1], 4227711),
  ([8, 7, 5, 4, 2, 1, 1, 1, 1, 1], 4227679),
  ([8, 7, 5, 4, 2, 2, 1, 1, 1], 4227671),
  ([8, 7, 5, 4, 2, 2, 2, 1], 4227667),
  ([8, 7, 5, 4, 3, 1, 1, 1, 1], 4227663),
  ([8, 7, 5, 4, 3, 2, 1, 1], 4227659),
  ([8, 7, 5, 4, 3, 2, 2], 4227658),
  ([8, 7, 5, 4, 3, 3, 1], 4227657),
  ([8, 7, 5, 4, 4, 1, 1, 1], 4227655),
  ([8, 7, 5, 4, 4, 2, 1], 4227651),
  ([8, 7, 5, 4, 4, 3], 4227656),
  ([8, 7, 5, 5, 1, 1, 1, 1, 1, 1], 4227647),
  ([8, 7, 5, 5, 2, 1, 1, 1, 1], 4227631),
  ([8, 7, 5, 5, 2, 2, 1, 1], 4227627),
  ([8, 7, 5, 5, 2, 2, 2], 4227626),
  ([8, 7, 5, 5, 3, 1, 1, 1], 4227623),
  ([8, 7, 5, 5, 3, 2, 1], 4227619),
  ([8, 7, 5, 5, 3, 3], 4227728),
  ([8, 7, 5, 5, 4, 1, 1], 4227621),
  ([8, 7, 5, 5, 4, 2], 4227618),
  ([8, 7, 5, 5, 5, 1], 4227617),
  ([8, 7, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4239615),
  ([8, 7, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1], 4227583),
  ([8, 7, 6, 2, 2, 1, 1, 1, 1, 1, 1], 4227519),
  ([8, 7, 6, 2, 2, 2, 1, 1, 1, 1], 4227503),
  ([8, 7, 6, 2, 2, 2, 2, 1, 1], 4227499),
  ([8, 7, 6, 2, 2, 2, 2, 2], 4227498),
  ([8, 7, 6, 3, 1, 1, 1, 1, 1, 1, 1], 4227455),
  ([8, 7, 6, 3, 2, 1, 1, 1, 1, 1], 4227423),
  ([8, 7, 6, 3, 2, 2, 1, 1, 1], 4227415),
  ([8, 7, 6, 3, 2, 2, 2, 1], 4227411),
  ([8, 7, 6, 3, 3, 1, 1, 1, 1], 4227407),
  ([8, 7, 6, 3, 3, 2, 1, 1], 4227403),
  ([8, 7, 6, 3, 3, 2, 2], 4227402),
  ([8, 7, 6, 3, 3, 3, 1], 4227401),
  ([8, 7, 6, 4, 1, 1, 1, 1, 1, 1], 4227391),
  ([8, 7, 6, 4, 2, 1, 1, 1, 1], 4227375),
  ([8, 7, 6, 4, 2, 2, 1, 1], 4227371),
  ([8, 7, 6, 4, 2, 2, 2], 4227370),
  ([8, 7, 6, 4, 3, 1, 1, 1], 4227367),
  ([8, 7, 6, 4, 3, 2, 1], 4227363),
  ([8, 7, 6, 4, 3, 3], 4227400),
  ([8, 7, 6, 4, 4, 1, 1], 4227365),
  ([8, 7, 6, 4, 4, 2], 4227362),
  ([8, 7, 6, 5, 1, 1, 1, 1, 1], 4227359),
  ([8, 7, 6, 5, 2, 1, 1, 1], 4227351),
  ([8, 7, 6, 5, 2, 2, 1], 4227347),
  ([8, 7, 6, 5, 3, 1, 1], 4227349),
  ([8, 7, 6, 5, 3, 2], 4227346),
  ([8, 7, 6, 5, 4, 1], 4227345),
  ([8, 7, 6, 5, 5], 4227344),
  ([8, 7, 6, 6, 1, 1, 1, 1], 4227343),
  ([8, 7, 6, 6, 2, 1, 1], 4227339),
  ([8, 7, 6, 6, 2, 2], 4227338),
  ([8, 7, 6, 6, 3, 1], 4227337),
  ([8, 7, 6, 6, 4], 4227336),
  ([8, 7, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4235519),
  ([8, 7, 7, 2, 1, 1, 1, 1, 1, 1, 1], 4231295),
  ([8, 7, 7, 2, 2, 1, 1, 1, 1, 1], 4231263),
  ([8, 7, 7, 2, 2, 2, 1, 1, 1], 4231255),
  ([8, 7, 7, 2, 2, 2, 2, 1], 4231251),
  ([8, 7, 7, 3, 1, 1, 1, 1, 1, 1], 4229183),
  ([8, 7, 7, 3, 2, 1, 1, 1, 1], 4229167),
  ([8, 7, 7, 3, 2, 2, 1, 1], 4229163),
  ([8, 7, 7, 3, 2, 2, 2], 4229162),
  ([8, 7, 7, 3, 3, 1, 1, 1], 4229159),
  ([8, 7, 7, 3, 3, 2, 1], 4229155),
  ([8, 7, 7, 3, 3, 3], 4229440),
  ([8, 7, 7, 4, 1, 1, 1, 1, 1], 4228127),
  ([8, 7, 7, 4, 2, 1, 1, 1], 4228119),
  ([8, 7, 7, 4, 2, 2, 1], 4228115),
  ([8, 7, 7, 4, 3, 1, 1], 4228117),
  ([8, 7, 7, 4, 3, 2], 4228114),
  ([8, 7, 7, 4, 4, 1], 4228113),
  ([8, 7, 7, 5, 1, 1, 1, 1], 4227599),
  ([8, 7, 7, 5, 2, 1, 1], 4227595),
  ([8, 7, 7, 5, 2, 2], 4227594),
  ([8, 7, 7, 5, 3, 1], 4227593),
  ([8, 7, 7, 5, 4], 4227592),
  ([8, 7, 7, 6, 1, 1, 1], 4227335),
  ([8, 7, 7, 6, 2, 1], 4227331),
  ([8, 7, 7, 6, 3], 4227392),
  ([8, 7, 7, 7, 1, 1], 4235393),
  ([8, 7, 7, 7, 2], 4231232),
  ([8, 8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4227071),
  ([8, 8, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4210687),
  ([8, 8, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4202495),
  ([8, 8, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4200447),
  ([8, 8, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 4199935),
  ([8, 8, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 4199871),
  ([8, 8, 2, 2, 2, 2, 2, 2, 1, 1, 1], 4199855),
  ([8, 8, 2, 2, 2, 2, 2, 2, 2, 1], 4199851),
  ([8, 8, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4210431),
  ([8, 8, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4198399),
  ([8, 8, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 4197375),
  ([8, 8, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1], 4197311),
  ([8, 8, 3, 2, 2, 2, 2, 1, 1, 1, 1], 4197295),
  ([8, 8, 3, 2, 2, 2, 2, 2, 1, 1], 4197291),
  ([8, 8, 3, 2, 2, 2, 2, 2, 2], 4724130),
  ([8, 8, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4198143),
  ([8, 8, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1], 4196863),
  ([8, 8, 3, 3, 2, 2, 1, 1, 1, 1, 1], 4196799),
  ([8, 8, 3, 3, 2, 2, 2, 1, 1, 1], 4196783),
  ([8, 8, 3, 3, 2, 2, 2, 2, 1], 4196779),
  ([8, 8, 3, 3, 3, 1, 1, 1, 1, 1, 1], 4196735),
  ([8, 8, 3, 3, 3, 2, 1, 1, 1, 1], 4196703),
  ([8, 8, 3, 3, 3, 2, 2, 1, 1], 4196699),
  ([8, 8, 3, 3, 3, 2, 2, 2], 4721058),
  ([8, 8, 3, 3, 3, 3, 1, 1, 1], 4196687),
  ([8, 8, 3, 3, 3, 3, 2, 1], 4196683),
  ([8, 8, 3, 3, 3, 3, 3], 4720968),
  ([8, 8, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4209919),
  ([8, 8, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4196351),
  ([8, 8, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1], 4195839),
  ([8, 8, 4, 2, 2, 2, 1, 1, 1, 1, 1], 4195775),
  ([8, 8, 4, 2, 2, 2, 2, 1, 1, 1], 4195759),
  ([8, 8, 4, 2, 2, 2, 2, 2, 1], 4195755),
  ([8, 8, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1], 4196095),
  ([8, 8, 4, 3, 2, 1, 1, 1, 1, 1, 1], 4195711),
  ([8, 8, 4, 3, 2, 2, 1, 1, 1, 1], 4195679),
  ([8, 8, 4, 3, 2, 2, 2, 1, 1], 4195675),
  ([8, 8, 4, 3, 2, 2, 2, 2], 4461890),
  ([8, 8, 4, 3, 3, 1, 1, 1, 1, 1], 4195999),
  ([8, 8, 4, 3, 3, 2, 1, 1, 1], 4195663),
  ([8, 8, 4, 3, 3, 2, 2, 1], 4195659),
  ([8, 8, 4, 3, 3, 3, 1, 1], 4458821),
  ([8, 8, 4, 3, 3, 3, 2], 4458818),
  ([8, 8, 4, 4, 1, 1, 1, 1, 1, 1, 1], 4195583),
  ([8, 8, 4, 4, 2, 1, 1, 1, 1, 1], 4195519),
  ([8, 8, 4, 4, 2, 2, 1, 1, 1], 4195503),
  ([8, 8, 4, 4, 2, 2, 2, 1], 4195499),
  ([8, 8, 4, 4, 3, 1, 1, 1, 1], 4195487),
  ([8, 8, 4, 4, 3, 2, 1, 1], 4195483),
  ([8, 8, 4, 4, 3, 2, 2], 4457794),
  ([8, 8, 4, 4, 3, 3, 1], 4458128),
  ([8, 8, 4, 4, 4, 1, 1, 1], 4195471),
  ([8, 8, 4, 4, 4, 2, 1], 4195467),
  ([8, 8, 4, 4, 4, 3], 4457616),
  ([8, 8, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4208895),
  ([8, 8, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1], 4195327),
  ([8, 8, 5, 2, 2, 1, 1, 1, 1, 1, 1], 4195263),
  ([8, 8, 5, 2, 2, 2, 1, 1, 1, 1], 4195247),
  ([8, 8, 5, 2, 2, 2, 2, 1, 1], 4195243),
  ([8, 8, 5, 2, 2, 2, 2, 2], 4330882),
  ([8, 8, 5, 3, 1, 1, 1, 1, 1, 1, 1], 4195071),
  ([8, 8, 5, 3, 2, 1, 1, 1, 1, 1], 4195007),
  ([8, 8, 5, 3, 2, 2, 1, 1, 1], 4194991),
  ([8, 8, 5, 3, 2, 2, 2, 1], 4194987),
  ([8, 8, 5, 3, 3, 1, 1, 1, 1], 4194975),
  ([8, 8, 5, 3, 3, 2, 1, 1], 4194971),
  ([8, 8, 5, 3, 3, 2, 2], 4327810),
  ([8, 8, 5, 3, 3, 3, 1], 4327745),
  ([8, 8, 5, 4, 1, 1, 1, 1, 1, 1], 4194943),
  ([8, 8, 5, 4, 2, 1, 1, 1, 1], 4194911),
  ([8, 8, 5, 4, 2, 2, 1, 1], 4194907),
  ([8, 8, 5, 4, 2, 2, 2], 4325546),
  ([8, 8, 5, 4, 3, 1, 1, 1], 4194895),
  ([8, 8, 5, 4, 3, 2, 1], 4194891),
  ([8, 8, 5, 4, 3, 3], 4327712),
  ([8, 8, 5, 4, 4, 1, 1], 4325517),
  ([8, 8, 5, 4, 4, 2], 4325514),
  ([8, 8, 5, 5, 1, 1, 1, 1, 1], 4194879),
  ([8, 8, 5, 5, 2, 1, 1, 1], 4194863),
  ([8, 8, 5, 5, 2, 2, 1], 4194859),
  ([8, 8, 5, 5, 3, 1, 1], 4325525),
  ([8, 8, 5, 5, 3, 2], 4325522),
  ([8, 8, 5, 5, 4, 1], 4325513),
  ([8, 8, 5, 5, 5], 4325920),
  ([8, 8, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4206847),
  ([8, 8, 6, 2, 1, 1, 1, 1, 1, 1, 1], 4194815),
  ([8, 8, 6, 2, 2, 1, 1, 1, 1, 1], 4194751),
  ([8, 8, 6, 2, 2, 2, 1, 1, 1], 4194735),
  ([8, 8, 6, 2, 2, 2, 2, 1], 4194731),
  ([8, 8, 6, 3, 1, 1, 1, 1, 1, 1], 4194687),
  ([8, 8, 6, 3, 2, 1, 1, 1, 1], 4194655),
  ([8, 8, 6, 3, 2, 2, 1, 1], 4194651),
  ([8, 8, 6, 3, 2, 2, 2], 4260010),
  ([8, 8, 6, 3, 3, 1, 1, 1], 4194639),
  ([8, 8, 6, 3, 3, 2, 1], 4194635),
  ([8, 8, 6, 3, 3, 3], 4262208),
  ([8, 8, 6, 4, 1, 1, 1, 1, 1], 4194623),
  ([8, 8, 6, 4, 2, 1, 1, 1], 4194607),
  ([8, 8, 6, 4, 2, 2, 1], 4194603),
  ([8, 8, 6, 4, 3, 1, 1], 4259981),
  ([8, 8, 6, 4, 3, 2], 4259978),
  ([8, 8, 6, 4, 4, 1], 4259977),
  ([8, 8, 6, 5, 1, 1, 1, 1], 4194591),
  ([8, 8, 6, 5, 2, 1, 1], 4194587),
  ([8, 8, 6, 5, 2, 2], 4260002),
  ([8, 8, 6, 5, 3, 1], 4259985),
  ([8, 8, 6, 5, 4], 4259976),
  ([8, 8, 6, 6, 1, 1, 1], 4194575),
  ([8, 8, 6, 6, 2, 1], 4194571),
  ([8, 8, 6, 6, 3], 4259984),
  ([8, 8, 7, 1, 1, 1, 1, 1, 1, 1, 1], 4202751),
  ([8, 8, 7, 2, 1, 1, 1, 1, 1, 1], 4198527),
  ([8, 8, 7, 2, 2, 1, 1, 1, 1], 4198495),
  ([8, 8, 7, 2, 2, 2, 1, 1], 4198491),
  ([8, 8, 7, 2, 2, 2, 2], 4227242),
  ([8, 8, 7, 3, 1, 1, 1, 1, 1], 4196415),
  ([8, 8, 7, 3, 2, 1, 1, 1], 4196399),
  ([8, 8, 7, 3, 2, 2, 1], 4196395),
  ([8, 8, 7, 3, 3, 1, 1], 4227221),
  ([8, 8, 7, 3, 3, 2], 4227218),
  ([8, 8, 7, 4, 1, 1, 1, 1], 4195359),
  ([8, 8, 7, 4, 2, 1, 1], 4195355),
  ([8, 8, 7, 4, 2, 2], 4227210),
  ([8, 8, 7, 4, 3, 1], 4227209),
  ([8, 8, 7, 4, 4], 4227208),
  ([8, 8, 7, 5, 1, 1, 1], 4194831),
  ([8, 8, 7, 5, 2, 1], 4194827),
  ([8, 8, 7, 5, 3], 4227216),
  ([8, 8, 7, 6, 1, 1], 4227205),
  ([8, 8, 7, 6, 2], 4227202),
  ([8, 8, 7, 7, 1], 4227201),
  ([8, 8, 8, 1, 1, 1, 1, 1, 1, 1], 4194559),
  ([8, 8, 8, 2, 1, 1, 1, 1, 1], 4194495),
  ([8, 8, 8, 2, 2, 1, 1, 1], 4194479),
  ([8, 8, 8, 2, 2, 2, 1], 4194475),
  ([8, 8, 8, 3, 1, 1, 1, 1], 4194463),
  ([8, 8, 8, 3, 2, 1, 1], 4194459),
  ([8, 8, 8, 3, 2, 2], 4718754),
  ([8, 8, 8, 3, 3, 1], 4718737),
  ([8, 8, 8, 4, 1, 1, 1], 4194447),
  ([8, 8, 8, 4, 2, 1], 4194443),
  ([8, 8, 8, 4, 3], 4456592),
  ([8, 8, 8, 5, 1, 1], 4325509),
  ([8, 8, 8, 5, 2], 4325506),
  ([8, 8, 8, 6, 1], 4259969),
  ([8, 8, 8, 7], 4227200),
  ([9, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4194303),
  ([9, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 3145727),
  ([9, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2883583),
  ([9, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2818047),
  ([9, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2801663),
  ([9, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2793471),
  ([9, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2791423),
  ([9, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 2790911),
  ([9, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 2790847),
  ([9, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1], 2790831),
  ([9, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1], 2790827),
  ([9, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], 2790826),
  ([9, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2621439),
  ([9, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2490367),
  ([9, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2457599),
  ([9, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2441215),
  ([9, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2433023),
  ([9, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2430975),
  ([9, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 2430463),
  ([9, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 2430399),
  ([9, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1], 2430383),
  ([9, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1], 2430379),
  ([9, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2424831),
  ([9, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2408447),
  ([9, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2400255),
  ([9, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2398207),
  ([9, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 2397695),
  ([9, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 2397631),
  ([9, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1], 2397615),
  ([9, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1], 2397611),
  ([9, 3, 3, 2, 2, 2, 2, 2, 2, 2, 2], 2397610),
  ([9, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2408191),
  ([9, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2396159),
  ([9, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2395135),
  ([9, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 2395071),
  ([9, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1], 2395055),
  ([9, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1], 2395051),
  ([9, 3, 3, 3, 2, 2, 2, 2, 2, 2, 1], 2395050),
  ([9, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2395903),
  ([9, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 2394623),
  ([9, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1], 2394559),
  ([9, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1], 2394543),
  ([9, 3, 3, 3, 3, 2, 2, 2, 2, 1, 1], 2394539),
  ([9, 3, 3, 3, 3, 2, 2, 2, 2, 2], 2394538),
  ([9, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1], 2394495),
  ([9, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1], 2394463),
  ([9, 3, 3, 3, 3, 3, 2, 2, 1, 1, 1], 2394455),
  ([9, 3, 3, 3, 3, 3, 2, 2, 2, 1], 2394451),
  ([9, 3, 3, 3, 3, 3, 3, 1, 1, 1, 1], 2394447),
  ([9, 3, 3, 3, 3, 3, 3, 2, 1, 1], 2394443),
  ([9, 3, 3, 3, 3, 3, 3, 2, 2], 2394442),
  ([9, 3, 3, 3, 3, 3, 3, 3, 1], 2394441),
  ([9, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2359295),
  ([9, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2293759),
  ([9, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2277375),
  ([9, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2269183),
  ([9, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2267135),
  ([9, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 2266623),
  ([9, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 2266559),
  ([9, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1], 2266543),
  ([9, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1], 2266539),
  ([9, 4, 2, 2, 2, 2, 2, 2, 2, 2, 2], 2266538),
  ([9, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2260991),
  ([9, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2244607),
  ([9, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2236415),
  ([9, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2234367),
  ([9, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 2233855),
  ([9, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 2233791),
  ([9, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1], 2233775),
  ([9, 4, 3, 2, 2, 2, 2, 2, 2, 2, 1], 2233771),
  ([9, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2244351),
  ([9, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2232319),
  ([9, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 2231295),
  ([9, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1], 2231231),
  ([9, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1], 2231215),
  ([9, 4, 3, 3, 2, 2, 2, 2, 2, 1, 1], 2231211),
  ([9, 4, 3, 3, 2, 2, 2, 2, 2, 2], 2263466),
  ([9, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2232063),
  ([9, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1], 2230783),
  ([9, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1], 2230719),
  ([9, 4, 3, 3, 3, 2, 2, 2, 1, 1, 1], 2230703),
  ([9, 4, 3, 3, 3, 2, 2, 2, 2, 1], 2230699),
  ([9, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1], 2230655),
  ([9, 4, 3, 3, 3, 3, 2, 1, 1, 1, 1], 2230623),
  ([9, 4, 3, 3, 3, 3, 2, 2, 1, 1], 2230619),
  ([9, 4, 3, 3, 3, 3, 2, 2, 2], 2263370),
  ([9, 4, 3, 3, 3, 3, 3, 1, 1, 1], 2230607),
  ([9, 4, 3, 3, 3, 3, 3, 2, 1], 2230603),
  ([9, 4, 3, 3, 3, 3, 3, 3], 2394440),
  ([9, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2260983),
  ([9, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2244599),
  ([9, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2236407),
  ([9, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 2234359),
  ([9, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 2233847),
  ([9, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1], 2233783),
  ([9, 4, 4, 2, 2, 2, 2, 2, 2, 1, 1], 2233773),
  ([9, 4, 4, 2, 2, 2, 2, 2, 2, 2], 2233770),
  ([9, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2243839),
  ([9, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2230271),
  ([9, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1], 2229759),
  ([9, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1], 2229695),
  ([9, 4, 4, 3, 2, 2, 2, 2, 1, 1, 1], 2229679),
  ([9, 4, 4, 3, 2, 2, 2, 2, 2, 1], 2229675),
  ([9, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 2230015),
  ([9, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1], 2229631),
  ([9, 4, 4, 3, 3, 2, 2, 1, 1, 1, 1], 2229599),
  ([9, 4, 4, 3, 3, 2, 2, 2, 1, 1], 2229595),
  ([9, 4, 4, 3, 3, 2, 2, 2, 2], 2230698),
  ([9, 4, 4, 3, 3, 3, 1, 1, 1, 1, 1], 2229919),
  ([9, 4, 4, 3, 3, 3, 2, 1, 1, 1], 2229583),
  ([9, 4, 4, 3, 3, 3, 2, 2, 1], 2229579),
  ([9, 4, 4, 3, 3, 3, 3, 1, 1], 2230605),
  ([9, 4, 4, 3, 3, 3, 3, 2], 2230602),
  ([9, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2243831),
  ([9, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1], 2230263),
  ([9, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1], 2229751),
  ([9, 4, 4, 4, 2, 2, 2, 1, 1, 1, 1], 2229687),
  ([9, 4, 4, 4, 2, 2, 2, 2, 1, 1], 2229677),
  ([9, 4, 4, 4, 2, 2, 2, 2, 2], 2229674),
  ([9, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1], 2229503),
  ([9, 4, 4, 4, 3, 2, 1, 1, 1, 1, 1], 2229439),
  ([9, 4, 4, 4, 3, 2, 2, 1, 1, 1], 2229423),
  ([9, 4, 4, 4, 3, 2, 2, 2, 1], 2229419),
  ([9, 4, 4, 4, 3, 3, 1, 1, 1, 1], 2229407),
  ([9, 4, 4, 4, 3, 3, 2, 1, 1], 2229403),
  ([9, 4, 4, 4, 3, 3, 2, 2], 2229578),
  ([9, 4, 4, 4, 3, 3, 3, 1], 2393225),
  ([9, 4, 4, 4, 4, 1, 1, 1, 1, 1, 1], 2229495),
  ([9, 4, 4, 4, 4, 2, 1, 1, 1, 1], 2229431),
  ([9, 4, 4, 4, 4, 2, 2, 1, 1], 2229421),
  ([9, 4, 4, 4, 4, 2, 2, 2], 2229418),
  ([9, 4, 4, 4, 4, 3, 1, 1, 1], 2229391),
  ([9, 4, 4, 4, 4, 3, 2, 1], 2229387),
  ([9, 4, 4, 4, 4, 3, 3], 2393224),
  ([9, 4, 4, 4, 4, 4, 1, 1], 2229389),
  ([9, 4, 4, 4, 4, 4, 2], 2229386),
  ([9, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2228223),
  ([9, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2195455),
  ([9, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2179071),
  ([9, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2170879),
  ([9, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2168831),
  ([9, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 2168319),
  ([9, 5, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 2168255)
]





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


/-- Certificate rows 3000..3499. -/
def data06 : List Row := [
  ([9, 5, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1], 2168239),
  ([9, 5, 2, 2, 2, 2, 2, 2, 2, 2, 1], 2168235),
  ([9, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2195447),
  ([9, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2178815),
  ([9, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2166783),
  ([9, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 2165759),
  ([9, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 2165695),
  ([9, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1], 2165679),
  ([9, 5, 3, 2, 2, 2, 2, 2, 2, 1, 1], 2165675),
  ([9, 5, 3, 2, 2, 2, 2, 2, 2, 2], 2168234),
  ([9, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2178807),
  ([9, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2166527),
  ([9, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1], 2165247),
  ([9, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1], 2165183),
  ([9, 5, 3, 3, 2, 2, 2, 2, 1, 1, 1], 2165167),
  ([9, 5, 3, 3, 2, 2, 2, 2, 2, 1], 2165163),
  ([9, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 2166519),
  ([9, 5, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1], 2165119),
  ([9, 5, 3, 3, 3, 2, 2, 1, 1, 1, 1], 2165087),
  ([9, 5, 3, 3, 3, 2, 2, 2, 1, 1], 2165083),
  ([9, 5, 3, 3, 3, 2, 2, 2, 2], 2165162),
  ([9, 5, 3, 3, 3, 3, 1, 1, 1, 1, 1], 2165111),
  ([9, 5, 3, 3, 3, 3, 2, 1, 1, 1], 2165071),
  ([9, 5, 3, 3, 3, 3, 2, 2, 1], 2165067),
  ([9, 5, 3, 3, 3, 3, 3, 1, 1], 2165069),
  ([9, 5, 3, 3, 3, 3, 3, 2], 2165066),
  ([9, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2195431),
  ([9, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2178303),
  ([9, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2164735),
  ([9, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 2164223),
  ([9, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1], 2164159),
  ([9, 5, 4, 2, 2, 2, 2, 2, 1, 1, 1], 2164143),
  ([9, 5, 4, 2, 2, 2, 2, 2, 2, 1], 2164139),
  ([9, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2178295),
  ([9, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 2164479),
  ([9, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1], 2164095),
  ([9, 5, 4, 3, 2, 2, 2, 1, 1, 1, 1], 2164063),
  ([9, 5, 4, 3, 2, 2, 2, 2, 1, 1], 2164059),
  ([9, 5, 4, 3, 2, 2, 2, 2, 2], 2164138),
  ([9, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1], 2164471),
  ([9, 5, 4, 3, 3, 2, 1, 1, 1, 1, 1], 2164087),
  ([9, 5, 4, 3, 3, 2, 2, 1, 1, 1], 2164047),
  ([9, 5, 4, 3, 3, 2, 2, 2, 1], 2164043),
  ([9, 5, 4, 3, 3, 3, 1, 1, 1, 1], 2164375),
  ([9, 5, 4, 3, 3, 3, 2, 1, 1], 2164045),
  ([9, 5, 4, 3, 3, 3, 2, 2], 2164042),
  ([9, 5, 4, 3, 3, 3, 3, 1], 2165065),
  ([9, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2178279),
  ([9, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1], 2163967),
  ([9, 5, 4, 4, 2, 2, 1, 1, 1, 1, 1], 2163903),
  ([9, 5, 4, 4, 2, 2, 2, 1, 1, 1], 2163887),
  ([9, 5, 4, 4, 2, 2, 2, 2, 1], 2163883),
  ([9, 5, 4, 4, 3, 1, 1, 1, 1, 1, 1], 2163959),
  ([9, 5, 4, 4, 3, 2, 1, 1, 1, 1], 2163871),
  ([9, 5, 4, 4, 3, 2, 2, 1, 1], 2163867),
  ([9, 5, 4, 4, 3, 2, 2, 2], 2163882),
  ([9, 5, 4, 4, 3, 3, 1, 1, 1], 2163863),
  ([9, 5, 4, 4, 3, 3, 2, 1], 2163859),
  ([9, 5, 4, 4, 3, 3, 3], 2392648),
  ([9, 5, 4, 4, 4, 1, 1, 1, 1, 1], 2163943),
  ([9, 5, 4, 4, 4, 2, 1, 1, 1], 2163855),
  ([9, 5, 4, 4, 4, 2, 2, 1], 2163851),
  ([9, 5, 4, 4, 4, 3, 1, 1], 2163853),
  ([9, 5, 4, 4, 4, 3, 2], 2163850),
  ([9, 5, 4, 4, 4, 4, 1], 2163849),
  ([9, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2195399),
  ([9, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2177279),
  ([9, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 2163711),
  ([9, 5, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1], 2163647),
  ([9, 5, 5, 2, 2, 2, 2, 1, 1, 1, 1], 2163631),
  ([9, 5, 5, 2, 2, 2, 2, 2, 1, 1], 2163627),
  ([9, 5, 5, 2, 2, 2, 2, 2, 2], 2168226),
  ([9, 5, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2177271),
  ([9, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1], 2163455),
  ([9, 5, 5, 3, 2, 2, 1, 1, 1, 1, 1], 2163391),
  ([9, 5, 5, 3, 2, 2, 2, 1, 1, 1], 2163375),
  ([9, 5, 5, 3, 2, 2, 2, 2, 1], 2163371),
  ([9, 5, 5, 3, 3, 1, 1, 1, 1, 1, 1], 2163447),
  ([9, 5, 5, 3, 3, 2, 1, 1, 1, 1], 2163359),
  ([9, 5, 5, 3, 3, 2, 2, 1, 1], 2163355),
  ([9, 5, 5, 3, 3, 2, 2, 2], 2163370),
  ([9, 5, 5, 3, 3, 3, 1, 1, 1], 2163351),
  ([9, 5, 5, 3, 3, 3, 2, 1], 2163347),
  ([9, 5, 5, 3, 3, 3, 3], 2165064),
  ([9, 5, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1], 2177255),
  ([9, 5, 5, 4, 2, 1, 1, 1, 1, 1, 1], 2163327),
  ([9, 5, 5, 4, 2, 2, 1, 1, 1, 1], 2163295),
  ([9, 5, 5, 4, 2, 2, 2, 1, 1], 2163291),
  ([9, 5, 5, 4, 2, 2, 2, 2], 2164130),
  ([9, 5, 5, 4, 3, 1, 1, 1, 1, 1], 2163319),
  ([9, 5, 5, 4, 3, 2, 1, 1, 1], 2163279),
  ([9, 5, 5, 4, 3, 2, 2, 1], 2163275),
  ([9, 5, 5, 4, 3, 3, 1, 1], 2163277),
  ([9, 5, 5, 4, 3, 3, 2], 2163274),
  ([9, 5, 5, 4, 4, 1, 1, 1, 1], 2163303),
  ([9, 5, 5, 4, 4, 2, 1, 1], 2163285),
  ([9, 5, 5, 4, 4, 2, 2], 2163282),
  ([9, 5, 5, 4, 4, 3, 1], 2163273),
  ([9, 5, 5, 4, 4, 4], 2163848),
  ([9, 5, 5, 5, 1, 1, 1, 1, 1, 1, 1], 2177223),
  ([9, 5, 5, 5, 2, 1, 1, 1, 1, 1], 2163263),
  ([9, 5, 5, 5, 2, 2, 1, 1, 1], 2163247),
  ([9, 5, 5, 5, 2, 2, 2, 1], 2163243),
  ([9, 5, 5, 5, 3, 1, 1, 1, 1], 2163255),
  ([9, 5, 5, 5, 3, 2, 1, 1], 2163245),
  ([9, 5, 5, 5, 3, 2, 2], 2163242),
  ([9, 5, 5, 5, 3, 3, 1], 2163345),
  ([9, 5, 5, 5, 4, 1, 1, 1], 2163239),
  ([9, 5, 5, 5, 4, 2, 1], 2163235),
  ([9, 5, 5, 5, 4, 3], 2163272),
  ([9, 5, 5, 5, 5, 1, 1], 2163237),
  ([9, 5, 5, 5, 5, 2], 2163234),
  ([9, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2162687),
  ([9, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2146303),
  ([9, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2138111),
  ([9, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2136063),
  ([9, 6, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 2135551),
  ([9, 6, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 2135487),
  ([9, 6, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1], 2135471),
  ([9, 6, 2, 2, 2, 2, 2, 2, 2, 1, 1], 2135467),
  ([9, 6, 2, 2, 2, 2, 2, 2, 2, 2], 2135466),
  ([9, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2146047),
  ([9, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2134015),
  ([9, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2132991),
  ([9, 6, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 2132927),
  ([9, 6, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1], 2132911),
  ([9, 6, 3, 2, 2, 2, 2, 2, 1, 1, 1], 2132907),
  ([9, 6, 3, 2, 2, 2, 2, 2, 2, 1], 2132906),
  ([9, 6, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2133759),
  ([9, 6, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 2132479),
  ([9, 6, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1], 2132415),
  ([9, 6, 3, 3, 2, 2, 2, 1, 1, 1, 1], 2132399),
  ([9, 6, 3, 3, 2, 2, 2, 2, 1, 1], 2132395),
  ([9, 6, 3, 3, 2, 2, 2, 2, 2], 2132394),
  ([9, 6, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1], 2132351),
  ([9, 6, 3, 3, 3, 2, 1, 1, 1, 1, 1], 2132319),
  ([9, 6, 3, 3, 3, 2, 2, 1, 1, 1], 2132311),
  ([9, 6, 3, 3, 3, 2, 2, 2, 1], 2132307),
  ([9, 6, 3, 3, 3, 3, 1, 1, 1, 1], 2132303),
  ([9, 6, 3, 3, 3, 3, 2, 1, 1], 2132299),
  ([9, 6, 3, 3, 3, 3, 2, 2], 2132298),
  ([9, 6, 3, 3, 3, 3, 3, 1], 2132297),
  ([9, 6, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2145535),
  ([9, 6, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2131967),
  ([9, 6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 2131455),
  ([9, 6, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1], 2131391),
  ([9, 6, 4, 2, 2, 2, 2, 1, 1, 1, 1], 2131375),
  ([9, 6, 4, 2, 2, 2, 2, 2, 1, 1], 2131371),
  ([9, 6, 4, 2, 2, 2, 2, 2, 2], 2131370),
  ([9, 6, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2131711),
  ([9, 6, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1], 2131327),
  ([9, 6, 4, 3, 2, 2, 1, 1, 1, 1, 1], 2131295),
  ([9, 6, 4, 3, 2, 2, 2, 1, 1, 1], 2131287),
  ([9, 6, 4, 3, 2, 2, 2, 2, 1], 2131283),
  ([9, 6, 4, 3, 3, 1, 1, 1, 1, 1, 1], 2131615),
  ([9, 6, 4, 3, 3, 2, 1, 1, 1, 1], 2131279),
  ([9, 6, 4, 3, 3, 2, 2, 1, 1], 2131275),
  ([9, 6, 4, 3, 3, 2, 2, 2], 2131274),
  ([9, 6, 4, 3, 3, 3, 1, 1, 1], 2131605),
  ([9, 6, 4, 3, 3, 3, 2, 1], 2131273),
  ([9, 6, 4, 3, 3, 3, 3], 2132296),
  ([9, 6, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1], 2131199),
  ([9, 6, 4, 4, 2, 1, 1, 1, 1, 1, 1], 2131135),
  ([9, 6, 4, 4, 2, 2, 1, 1, 1, 1], 2131119),
  ([9, 6, 4, 4, 2, 2, 2, 1, 1], 2131115),
  ([9, 6, 4, 4, 2, 2, 2, 2], 2131114),
  ([9, 6, 4, 4, 3, 1, 1, 1, 1, 1], 2131103),
  ([9, 6, 4, 4, 3, 2, 1, 1, 1], 2131095),
  ([9, 6, 4, 4, 3, 2, 2, 1], 2131091),
  ([9, 6, 4, 4, 3, 3, 1, 1], 2131093),
  ([9, 6, 4, 4, 3, 3, 2], 2131090),
  ([9, 6, 4, 4, 4, 1, 1, 1, 1], 2131087),
  ([9, 6, 4, 4, 4, 2, 1, 1], 2131083),
  ([9, 6, 4, 4, 4, 2, 2], 2131082),
  ([9, 6, 4, 4, 4, 3, 1], 2131081),
  ([9, 6, 4, 4, 4, 4], 2131080),
  ([9, 6, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2144511),
  ([9, 6, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2130943),
  ([9, 6, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1], 2130879),
  ([9, 6, 5, 2, 2, 2, 1, 1, 1, 1, 1], 2130863),
  ([9, 6, 5, 2, 2, 2, 2, 1, 1, 1], 2130859),
  ([9, 6, 5, 2, 2, 2, 2, 2, 1], 2130858),
  ([9, 6, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1], 2130687),
  ([9, 6, 5, 3, 2, 1, 1, 1, 1, 1, 1], 2130623),
  ([9, 6, 5, 3, 2, 2, 1, 1, 1, 1], 2130607),
  ([9, 6, 5, 3, 2, 2, 2, 1, 1], 2130603),
  ([9, 6, 5, 3, 2, 2, 2, 2], 2130602),
  ([9, 6, 5, 3, 3, 1, 1, 1, 1, 1], 2130591),
  ([9, 6, 5, 3, 3, 2, 1, 1, 1], 2130583),
  ([9, 6, 5, 3, 3, 2, 2, 1], 2130579),
  ([9, 6, 5, 3, 3, 3, 1, 1], 2130581),
  ([9, 6, 5, 3, 3, 3, 2], 2130578),
  ([9, 6, 5, 4, 1, 1, 1, 1, 1, 1, 1], 2130559),
  ([9, 6, 5, 4, 2, 1, 1, 1, 1, 1], 2130527),
  ([9, 6, 5, 4, 2, 2, 1, 1, 1], 2130519),
  ([9, 6, 5, 4, 2, 2, 2, 1], 2130515),
  ([9, 6, 5, 4, 3, 1, 1, 1, 1], 2130511),
  ([9, 6, 5, 4, 3, 2, 1, 1], 2130507),
  ([9, 6, 5, 4, 3, 2, 2], 2130506),
  ([9, 6, 5, 4, 3, 3, 1], 2130505),
  ([9, 6, 5, 4, 4, 1, 1, 1], 2130503),
  ([9, 6, 5, 4, 4, 2, 1], 2130499),
  ([9, 6, 5, 4, 4, 3], 2130504),
  ([9, 6, 5, 5, 1, 1, 1, 1, 1, 1], 2130495),
  ([9, 6, 5, 5, 2, 1, 1, 1, 1], 2130479),
  ([9, 6, 5, 5, 2, 2, 1, 1], 2130475),
  ([9, 6, 5, 5, 2, 2, 2], 2130474),
  ([9, 6, 5, 5, 3, 1, 1, 1], 2130471),
  ([9, 6, 5, 5, 3, 2, 1], 2130467),
  ([9, 6, 5, 5, 3, 3], 2130576),
  ([9, 6, 5, 5, 4, 1, 1], 2130469),
  ([9, 6, 5, 5, 4, 2], 2130466),
  ([9, 6, 5, 5, 5, 1], 2130465),
  ([9, 6, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2142463),
  ([9, 6, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1], 2130431),
  ([9, 6, 6, 2, 2, 1, 1, 1, 1, 1, 1], 2130367),
  ([9, 6, 6, 2, 2, 2, 1, 1, 1, 1], 2130351),
  ([9, 6, 6, 2, 2, 2, 2, 1, 1], 2130347),
  ([9, 6, 6, 2, 2, 2, 2, 2], 2130346),
  ([9, 6, 6, 3, 1, 1, 1, 1, 1, 1, 1], 2130303),
  ([9, 6, 6, 3, 2, 1, 1, 1, 1, 1], 2130271),
  ([9, 6, 6, 3, 2, 2, 1, 1, 1], 2130263),
  ([9, 6, 6, 3, 2, 2, 2, 1], 2130259),
  ([9, 6, 6, 3, 3, 1, 1, 1, 1], 2130255),
  ([9, 6, 6, 3, 3, 2, 1, 1], 2130251),
  ([9, 6, 6, 3, 3, 2, 2], 2130250),
  ([9, 6, 6, 3, 3, 3, 1], 2130249),
  ([9, 6, 6, 4, 1, 1, 1, 1, 1, 1], 2130239),
  ([9, 6, 6, 4, 2, 1, 1, 1, 1], 2130223),
  ([9, 6, 6, 4, 2, 2, 1, 1], 2130219),
  ([9, 6, 6, 4, 2, 2, 2], 2130218),
  ([9, 6, 6, 4, 3, 1, 1, 1], 2130215),
  ([9, 6, 6, 4, 3, 2, 1], 2130211),
  ([9, 6, 6, 4, 3, 3], 2130248),
  ([9, 6, 6, 4, 4, 1, 1], 2130213),
  ([9, 6, 6, 4, 4, 2], 2130210),
  ([9, 6, 6, 5, 1, 1, 1, 1, 1], 2130207),
  ([9, 6, 6, 5, 2, 1, 1, 1], 2130199),
  ([9, 6, 6, 5, 2, 2, 1], 2130195),
  ([9, 6, 6, 5, 3, 1, 1], 2130197),
  ([9, 6, 6, 5, 3, 2], 2130194),
  ([9, 6, 6, 5, 4, 1], 2130193),
  ([9, 6, 6, 5, 5], 2130192),
  ([9, 6, 6, 6, 1, 1, 1, 1], 2130191),
  ([9, 6, 6, 6, 2, 1, 1], 2130187),
  ([9, 6, 6, 6, 2, 2], 2130186),
  ([9, 6, 6, 6, 3, 1], 2130185),
  ([9, 6, 6, 6, 4], 2130184),
  ([9, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2129919),
  ([9, 7, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2113535),
  ([9, 7, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2105343),
  ([9, 7, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2103295),
  ([9, 7, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 2102783),
  ([9, 7, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 2102719),
  ([9, 7, 2, 2, 2, 2, 2, 2, 1, 1, 1], 2102703),
  ([9, 7, 2, 2, 2, 2, 2, 2, 2, 1], 2102699),
  ([9, 7, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2113279),
  ([9, 7, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2101247),
  ([9, 7, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 2100223),
  ([9, 7, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1], 2100159),
  ([9, 7, 3, 2, 2, 2, 2, 1, 1, 1, 1], 2100143),
  ([9, 7, 3, 2, 2, 2, 2, 2, 1, 1], 2100139),
  ([9, 7, 3, 2, 2, 2, 2, 2, 2], 2364834),
  ([9, 7, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2100991),
  ([9, 7, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1], 2099711),
  ([9, 7, 3, 3, 2, 2, 1, 1, 1, 1, 1], 2099647),
  ([9, 7, 3, 3, 2, 2, 2, 1, 1, 1], 2099631),
  ([9, 7, 3, 3, 2, 2, 2, 2, 1], 2099627),
  ([9, 7, 3, 3, 3, 1, 1, 1, 1, 1, 1], 2099583),
  ([9, 7, 3, 3, 3, 2, 1, 1, 1, 1], 2099551),
  ([9, 7, 3, 3, 3, 2, 2, 1, 1], 2099547),
  ([9, 7, 3, 3, 3, 2, 2, 2], 2361762),
  ([9, 7, 3, 3, 3, 3, 1, 1, 1], 2099535),
  ([9, 7, 3, 3, 3, 3, 2, 1], 2099531),
  ([9, 7, 3, 3, 3, 3, 3], 2361672),
  ([9, 7, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2112767),
  ([9, 7, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2099199),
  ([9, 7, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1], 2098687),
  ([9, 7, 4, 2, 2, 2, 1, 1, 1, 1, 1], 2098623),
  ([9, 7, 4, 2, 2, 2, 2, 1, 1, 1], 2098607),
  ([9, 7, 4, 2, 2, 2, 2, 2, 1], 2098603),
  ([9, 7, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1], 2098943),
  ([9, 7, 4, 3, 2, 1, 1, 1, 1, 1, 1], 2098559),
  ([9, 7, 4, 3, 2, 2, 1, 1, 1, 1], 2098527),
  ([9, 7, 4, 3, 2, 2, 2, 1, 1], 2098523),
  ([9, 7, 4, 3, 2, 2, 2, 2], 2233666),
  ([9, 7, 4, 3, 3, 1, 1, 1, 1, 1], 2098847),
  ([9, 7, 4, 3, 3, 2, 1, 1, 1], 2098511),
  ([9, 7, 4, 3, 3, 2, 2, 1], 2098507),
  ([9, 7, 4, 3, 3, 3, 1, 1], 2230597),
  ([9, 7, 4, 3, 3, 3, 2], 2230594),
  ([9, 7, 4, 4, 1, 1, 1, 1, 1, 1, 1], 2098431),
  ([9, 7, 4, 4, 2, 1, 1, 1, 1, 1], 2098367),
  ([9, 7, 4, 4, 2, 2, 1, 1, 1], 2098351),
  ([9, 7, 4, 4, 2, 2, 2, 1], 2098347),
  ([9, 7, 4, 4, 3, 1, 1, 1, 1], 2098335),
  ([9, 7, 4, 4, 3, 2, 1, 1], 2098331),
  ([9, 7, 4, 4, 3, 2, 2], 2229570),
  ([9, 7, 4, 4, 3, 3, 1], 2229904),
  ([9, 7, 4, 4, 4, 1, 1, 1], 2098319),
  ([9, 7, 4, 4, 4, 2, 1], 2098315),
  ([9, 7, 4, 4, 4, 3], 2229392),
  ([9, 7, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2111743),
  ([9, 7, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1], 2098175),
  ([9, 7, 5, 2, 2, 1, 1, 1, 1, 1, 1], 2098111),
  ([9, 7, 5, 2, 2, 2, 1, 1, 1, 1], 2098095),
  ([9, 7, 5, 2, 2, 2, 2, 1, 1], 2098091),
  ([9, 7, 5, 2, 2, 2, 2, 2], 2168194),
  ([9, 7, 5, 3, 1, 1, 1, 1, 1, 1, 1], 2097919),
  ([9, 7, 5, 3, 2, 1, 1, 1, 1, 1], 2097855),
  ([9, 7, 5, 3, 2, 2, 1, 1, 1], 2097839),
  ([9, 7, 5, 3, 2, 2, 2, 1], 2097835),
  ([9, 7, 5, 3, 3, 1, 1, 1, 1], 2097823),
  ([9, 7, 5, 3, 3, 2, 1, 1], 2097819),
  ([9, 7, 5, 3, 3, 2, 2], 2164778),
  ([9, 7, 5, 3, 3, 3, 1], 2165057),
  ([9, 7, 5, 4, 1, 1, 1, 1, 1, 1], 2097791),
  ([9, 7, 5, 4, 2, 1, 1, 1, 1], 2097759),
  ([9, 7, 5, 4, 2, 2, 1, 1], 2097755),
  ([9, 7, 5, 4, 2, 2, 2], 2164098),
  ([9, 7, 5, 4, 3, 1, 1, 1], 2097743),
  ([9, 7, 5, 4, 3, 2, 1], 2097739),
  ([9, 7, 5, 4, 3, 3], 2165024),
  ([9, 7, 5, 4, 4, 1, 1], 2163733),
  ([9, 7, 5, 4, 4, 2], 2163730),
  ([9, 7, 5, 5, 1, 1, 1, 1, 1], 2097727),
  ([9, 7, 5, 5, 2, 1, 1, 1], 2097711),
  ([9, 7, 5, 5, 2, 2, 1], 2097707),
  ([9, 7, 5, 5, 3, 1, 1], 2163213),
  ([9, 7, 5, 5, 3, 2], 2163210),
  ([9, 7, 5, 5, 4, 1], 2163209),
  ([9, 7, 5, 5, 5], 2163208),
  ([9, 7, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2109695),
  ([9, 7, 6, 2, 1, 1, 1, 1, 1, 1, 1], 2097663),
  ([9, 7, 6, 2, 2, 1, 1, 1, 1, 1], 2097599),
  ([9, 7, 6, 2, 2, 2, 1, 1, 1], 2097583),
  ([9, 7, 6, 2, 2, 2, 2, 1], 2097579),
  ([9, 7, 6, 3, 1, 1, 1, 1, 1, 1], 2097535),
  ([9, 7, 6, 3, 2, 1, 1, 1, 1], 2097503),
  ([9, 7, 6, 3, 2, 2, 1, 1], 2097499),
  ([9, 7, 6, 3, 2, 2, 2], 2132010),
  ([9, 7, 6, 3, 3, 1, 1, 1], 2097487),
  ([9, 7, 6, 3, 3, 2, 1], 2097483),
  ([9, 7, 6, 3, 3, 3], 2132288),
  ([9, 7, 6, 4, 1, 1, 1, 1, 1], 2097471),
  ([9, 7, 6, 4, 2, 1, 1, 1], 2097455),
  ([9, 7, 6, 4, 2, 2, 1], 2097451),
  ([9, 7, 6, 4, 3, 1, 1], 2130965),
  ([9, 7, 6, 4, 3, 2], 2130962),
  ([9, 7, 6, 4, 4, 1], 2130961),
  ([9, 7, 6, 5, 1, 1, 1, 1], 2097439),
  ([9, 7, 6, 5, 2, 1, 1], 2097435),
  ([9, 7, 6, 5, 2, 2], 2130442),
  ([9, 7, 6, 5, 3, 1], 2130441),
  ([9, 7, 6, 5, 4], 2130440),
  ([9, 7, 6, 6, 1, 1, 1], 2097423),
  ([9, 7, 6, 6, 2, 1], 2097419),
  ([9, 7, 6, 6, 3], 2130240),
  ([9, 7, 7, 1, 1, 1, 1, 1, 1, 1, 1], 2105599),
  ([9, 7, 7, 2, 1, 1, 1, 1, 1, 1], 2101375),
  ([9, 7, 7, 2, 2, 1, 1, 1, 1], 2101343),
  ([9, 7, 7, 2, 2, 2, 1, 1], 2101339),
  ([9, 7, 7, 2, 2, 2, 2], 2625618),
  ([9, 7, 7, 3, 1, 1, 1, 1, 1], 2099263),
  ([9, 7, 7, 3, 2, 1, 1, 1], 2099247),
  ([9, 7, 7, 3, 2, 2, 1], 2099243),
  ([9, 7, 7, 3, 3, 1, 1], 2361381),
  ([9, 7, 7, 3, 3, 2], 2361378),
  ([9, 7, 7, 4, 1, 1, 1, 1], 2098207),
  ([9, 7, 7, 4, 2, 1, 1], 2098203),
  ([9, 7, 7, 4, 2, 2], 2232386),
  ([9, 7, 7, 4, 3, 1], 2230305),
  ([9, 7, 7, 4, 4], 2229264),
  ([9, 7, 7, 5, 1, 1, 1], 2097679),
  ([9, 7, 7, 5, 2, 1], 2097675),
  ([9, 7, 7, 5, 3], 2164768),
  ([9, 7, 7, 6, 1, 1], 2138241),
  ([9, 7, 7, 6, 2], 2134080),
  ([9, 7, 7, 7, 1], 8454209),
  ([9, 8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2129911),
  ([9, 8, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2113527),
  ([9, 8, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2105335),
  ([9, 8, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 2103287),
  ([9, 8, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 2102775),
  ([9, 8, 2, 2, 2, 2, 2, 1, 1, 1, 1], 2102711),
  ([9, 8, 2, 2, 2, 2, 2, 2, 1, 1], 2102701),
  ([9, 8, 2, 2, 2, 2, 2, 2, 2], 2102698),
  ([9, 8, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2113271),
  ([9, 8, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2101239),
  ([9, 8, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1], 2100215),
  ([9, 8, 3, 2, 2, 2, 1, 1, 1, 1, 1], 2100151),
  ([9, 8, 3, 2, 2, 2, 2, 1, 1, 1], 2100141),
  ([9, 8, 3, 2, 2, 2, 2, 2, 1], 2100138),
  ([9, 8, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 2100983),
  ([9, 8, 3, 3, 2, 1, 1, 1, 1, 1, 1], 2099703),
  ([9, 8, 3, 3, 2, 2, 1, 1, 1, 1], 2099639),
  ([9, 8, 3, 3, 2, 2, 2, 1, 1], 2099629),
  ([9, 8, 3, 3, 2, 2, 2, 2], 2099626),
  ([9, 8, 3, 3, 3, 1, 1, 1, 1, 1], 2099575),
  ([9, 8, 3, 3, 3, 2, 1, 1, 1], 2099543),
  ([9, 8, 3, 3, 3, 2, 2, 1], 2099539),
  ([9, 8, 3, 3, 3, 3, 1, 1], 2099533),
  ([9, 8, 3, 3, 3, 3, 2], 2099530),
  ([9, 8, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2112759),
  ([9, 8, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1], 2099191),
  ([9, 8, 4, 2, 2, 1, 1, 1, 1, 1, 1], 2098679),
  ([9, 8, 4, 2, 2, 2, 1, 1, 1, 1], 2098615),
  ([9, 8, 4, 2, 2, 2, 2, 1, 1], 2098605),
  ([9, 8, 4, 2, 2, 2, 2, 2], 2098602),
  ([9, 8, 4, 3, 1, 1, 1, 1, 1, 1, 1], 2098935),
  ([9, 8, 4, 3, 2, 1, 1, 1, 1, 1], 2098551),
  ([9, 8, 4, 3, 2, 2, 1, 1, 1], 2098519),
  ([9, 8, 4, 3, 2, 2, 2, 1], 2098515),
  ([9, 8, 4, 3, 3, 1, 1, 1, 1], 2098839),
  ([9, 8, 4, 3, 3, 2, 1, 1], 2098509),
  ([9, 8, 4, 3, 3, 2, 2], 2098506),
  ([9, 8, 4, 3, 3, 3, 1], 2230593),
  ([9, 8, 4, 4, 1, 1, 1, 1, 1, 1], 2098423),
  ([9, 8, 4, 4, 2, 1, 1, 1, 1], 2098359),
  ([9, 8, 4, 4, 2, 2, 1, 1], 2098349),
  ([9, 8, 4, 4, 2, 2, 2], 2098346),
  ([9, 8, 4, 4, 3, 1, 1, 1], 2098327),
  ([9, 8, 4, 4, 3, 2, 1], 2098323),
  ([9, 8, 4, 4, 3, 3], 2230560),
  ([9, 8, 4, 4, 4, 1, 1], 2098317),
  ([9, 8, 4, 4, 4, 2], 2098314),
  ([9, 8, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2111735),
  ([9, 8, 5, 2, 1, 1, 1, 1, 1, 1, 1], 2098167),
  ([9, 8, 5, 2, 2, 1, 1, 1, 1, 1], 2098103),
  ([9, 8, 5, 2, 2, 2, 1, 1, 1], 2098093),
  ([9, 8, 5, 2, 2, 2, 2, 1], 2098090),
  ([9, 8, 5, 3, 1, 1, 1, 1, 1, 1], 2097911),
  ([9, 8, 5, 3, 2, 1, 1, 1, 1], 2097847),
  ([9, 8, 5, 3, 2, 2, 1, 1], 2097837),
  ([9, 8, 5, 3, 2, 2, 2], 2097834),
  ([9, 8, 5, 3, 3, 1, 1, 1], 2097815),
  ([9, 8, 5, 3, 3, 2, 1], 2097811),
  ([9, 8, 5, 3, 3, 3], 2165056),
  ([9, 8, 5, 4, 1, 1, 1, 1, 1], 2097783),
  ([9, 8, 5, 4, 2, 1, 1, 1], 2097751),
  ([9, 8, 5, 4, 2, 2, 1], 2097747),
  ([9, 8, 5, 4, 3, 1, 1], 2097741),
  ([9, 8, 5, 4, 3, 2], 2097738),
  ([9, 8, 5, 4, 4, 1], 2162825),
  ([9, 8, 5, 5, 1, 1, 1, 1], 2097719),
  ([9, 8, 5, 5, 2, 1, 1], 2097709),
  ([9, 8, 5, 5, 2, 2], 2097706),
  ([9, 8, 5, 5, 3, 1], 2162833),
  ([9, 8, 5, 5, 4], 2162824),
  ([9, 8, 6, 1, 1, 1, 1, 1, 1, 1, 1], 2109687),
  ([9, 8, 6, 2, 1, 1, 1, 1, 1, 1], 2097655),
  ([9, 8, 6, 2, 2, 1, 1, 1, 1], 2097591),
  ([9, 8, 6, 2, 2, 2, 1, 1], 2097581),
  ([9, 8, 6, 2, 2, 2, 2], 2097578),
  ([9, 8, 6, 3, 1, 1, 1, 1, 1], 2097527),
  ([9, 8, 6, 3, 2, 1, 1, 1], 2097495),
  ([9, 8, 6, 3, 2, 2, 1], 2097491),
  ([9, 8, 6, 3, 3, 1, 1], 2097485),
  ([9, 8, 6, 3, 3, 2], 2097482),
  ([9, 8, 6, 4, 1, 1, 1, 1], 2097463),
  ([9, 8, 6, 4, 2, 1, 1], 2097453),
  ([9, 8, 6, 4, 2, 2], 2097450),
  ([9, 8, 6, 4, 3, 1], 2130057),
  ([9, 8, 6, 4, 4], 2130056),
  ([9, 8, 6, 5, 1, 1, 1], 2097431),
  ([9, 8, 6, 5, 2, 1], 2097427),
  ([9, 8, 6, 5, 3], 2130064),
  ([9, 8, 6, 6, 1, 1], 2097421),
  ([9, 8, 6, 6, 2], 2097418),
  ([9, 8, 7, 1, 1, 1, 1, 1, 1, 1], 2097407),
  ([9, 8, 7, 2, 1, 1, 1, 1, 1], 2097343),
  ([9, 8, 7, 2, 2, 1, 1, 1], 2097327),
  ([9, 8, 7, 2, 2, 2, 1], 2097323),
  ([9, 8, 7, 3, 1, 1, 1, 1], 2097311),
  ([9, 8, 7, 3, 2, 1, 1], 2097307),
  ([9, 8, 7, 3, 2, 2], 2099242),
  ([9, 8, 7, 3, 3, 1], 2359441),
  ([9, 8, 7, 4, 1, 1, 1], 2097295),
  ([9, 8, 7, 4, 2, 1], 2097291),
  ([9, 8, 7, 4, 3], 2228368),
  ([9, 8, 7, 5, 1, 1], 2097677),
  ([9, 8, 7, 5, 2], 2097674),
  ([9, 8, 7, 6, 1], 2130049),
  ([9, 8, 7, 7], 4227136),
  ([9, 8, 8, 1, 1, 1, 1, 1, 1], 2097399),
  ([9, 8, 8, 2, 1, 1, 1, 1], 2097335),
  ([9, 8, 8, 2, 2, 1, 1], 2097325),
  ([9, 8, 8, 2, 2, 2], 2097322),
  ([9, 8, 8, 3, 1, 1, 1], 2097303),
  ([9, 8, 8, 3, 2, 1], 2097299),
  ([9, 8, 8, 3, 3], 2359440),
  ([9, 8, 8, 4, 1, 1], 2097293),
  ([9, 8, 8, 4, 2], 2097290),
  ([9, 8, 8, 5, 1], 2162817),
  ([9, 8, 8, 6], 2130048),
  ([9, 9, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2129895),
  ([9, 9, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2113511),
  ([9, 9, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2105319),
  ([9, 9, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 2103271),
  ([9, 9, 2, 2, 2, 2, 1, 1, 1, 1, 1], 2102759)
]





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


/-- Certificate rows 3500..3999. -/
def data07 : List Row := [
  ([9, 9, 2, 2, 2, 2, 2, 1, 1, 1], 2102695),
  ([9, 9, 2, 2, 2, 2, 2, 2, 1], 2102691),
  ([9, 9, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2113255),
  ([9, 9, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 2101223),
  ([9, 9, 3, 2, 2, 1, 1, 1, 1, 1, 1], 2100199),
  ([9, 9, 3, 2, 2, 2, 1, 1, 1, 1], 2100135),
  ([9, 9, 3, 2, 2, 2, 2, 1, 1], 2100131),
  ([9, 9, 3, 2, 2, 2, 2, 2], 2102610),
  ([9, 9, 3, 3, 1, 1, 1, 1, 1, 1, 1], 2100967),
  ([9, 9, 3, 3, 2, 1, 1, 1, 1, 1], 2099687),
  ([9, 9, 3, 3, 2, 2, 1, 1, 1], 2099623),
  ([9, 9, 3, 3, 2, 2, 2, 1], 2099619),
  ([9, 9, 3, 3, 3, 1, 1, 1, 1], 2099559),
  ([9, 9, 3, 3, 3, 2, 1, 1], 2099541),
  ([9, 9, 3, 3, 3, 2, 2], 2099538),
  ([9, 9, 3, 3, 3, 3, 1], 2099529),
  ([9, 9, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2112743),
  ([9, 9, 4, 2, 1, 1, 1, 1, 1, 1, 1], 2099175),
  ([9, 9, 4, 2, 2, 1, 1, 1, 1, 1], 2098663),
  ([9, 9, 4, 2, 2, 2, 1, 1, 1], 2098599),
  ([9, 9, 4, 2, 2, 2, 2, 1], 2098595),
  ([9, 9, 4, 3, 1, 1, 1, 1, 1, 1], 2098919),
  ([9, 9, 4, 3, 2, 1, 1, 1, 1], 2098535),
  ([9, 9, 4, 3, 2, 2, 1, 1], 2098517),
  ([9, 9, 4, 3, 2, 2, 2], 2098514),
  ([9, 9, 4, 3, 3, 1, 1, 1], 2098837),
  ([9, 9, 4, 3, 3, 2, 1], 2098505),
  ([9, 9, 4, 3, 3, 3], 2230592),
  ([9, 9, 4, 4, 1, 1, 1, 1, 1], 2098407),
  ([9, 9, 4, 4, 2, 1, 1, 1], 2098343),
  ([9, 9, 4, 4, 2, 2, 1], 2098339),
  ([9, 9, 4, 4, 3, 1, 1], 2098325),
  ([9, 9, 4, 4, 3, 2], 2098322),
  ([9, 9, 4, 4, 4, 1], 2098313),
  ([9, 9, 5, 1, 1, 1, 1, 1, 1, 1, 1], 2111719),
  ([9, 9, 5, 2, 1, 1, 1, 1, 1, 1], 2098151),
  ([9, 9, 5, 2, 2, 1, 1, 1, 1], 2098087),
  ([9, 9, 5, 2, 2, 2, 1, 1], 2098083),
  ([9, 9, 5, 2, 2, 2, 2], 2102354),
  ([9, 9, 5, 3, 1, 1, 1, 1, 1], 2097895),
  ([9, 9, 5, 3, 2, 1, 1, 1], 2097831),
  ([9, 9, 5, 3, 2, 2, 1], 2097827),
  ([9, 9, 5, 3, 3, 1, 1], 2097813),
  ([9, 9, 5, 3, 3, 2], 2097810),
  ([9, 9, 5, 4, 1, 1, 1, 1], 2097767),
  ([9, 9, 5, 4, 2, 1, 1], 2097749),
  ([9, 9, 5, 4, 2, 2], 2097746),
  ([9, 9, 5, 4, 3, 1], 2097737),
  ([9, 9, 5, 4, 4], 2163840),
  ([9, 9, 5, 5, 1, 1, 1], 2097703),
  ([9, 9, 5, 5, 2, 1], 2097699),
  ([9, 9, 5, 5, 3], 2162760),
  ([9, 9, 6, 1, 1, 1, 1, 1, 1, 1], 2109671),
  ([9, 9, 6, 2, 1, 1, 1, 1, 1], 2097639),
  ([9, 9, 6, 2, 2, 1, 1, 1], 2097575),
  ([9, 9, 6, 2, 2, 2, 1], 2097571),
  ([9, 9, 6, 3, 1, 1, 1, 1], 2097511),
  ([9, 9, 6, 3, 2, 1, 1], 2097493),
  ([9, 9, 6, 3, 2, 2], 2097490),
  ([9, 9, 6, 3, 3, 1], 2097481),
  ([9, 9, 6, 4, 1, 1, 1], 2097447),
  ([9, 9, 6, 4, 2, 1], 2097443),
  ([9, 9, 6, 4, 3], 2129992),
  ([9, 9, 6, 5, 1, 1], 2097429),
  ([9, 9, 6, 5, 2], 2097426),
  ([9, 9, 6, 6, 1], 2097417),
  ([9, 9, 7, 1, 1, 1, 1, 1, 1], 2097279),
  ([9, 9, 7, 2, 1, 1, 1, 1], 2097247),
  ([9, 9, 7, 2, 2, 1, 1], 2097243),
  ([9, 9, 7, 2, 2, 2], 2101330),
  ([9, 9, 7, 3, 1, 1, 1], 2097231),
  ([9, 9, 7, 3, 2, 1], 2097227),
  ([9, 9, 7, 3, 3], 2359368),
  ([9, 9, 7, 4, 1, 1], 2098197),
  ([9, 9, 7, 4, 2], 2098194),
  ([9, 9, 7, 5, 1], 2097673),
  ([9, 9, 7, 6], 2129984),
  ([9, 9, 8, 1, 1, 1, 1, 1], 2097271),
  ([9, 9, 8, 2, 1, 1, 1], 2097239),
  ([9, 9, 8, 2, 2, 1], 2097235),
  ([9, 9, 8, 3, 1, 1], 2097229),
  ([9, 9, 8, 3, 2], 2097226),
  ([9, 9, 8, 4, 1], 2097289),
  ([9, 9, 8, 5], 2162752),
  ([9, 9, 9, 1, 1, 1, 1], 2097255),
  ([9, 9, 9, 2, 1, 1], 2097237),
  ([9, 9, 9, 2, 2], 2097234),
  ([9, 9, 9, 3, 1], 2097225),
  ([9, 9, 9, 4], 2228288),
  ([10, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2097151),
  ([10, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1572863),
  ([10, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1441791),
  ([10, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1409023),
  ([10, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1392639),
  ([10, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1384447),
  ([10, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1382399),
  ([10, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 1381887),
  ([10, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 1381823),
  ([10, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1], 1381807),
  ([10, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1], 1381803),
  ([10, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1310719),
  ([10, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1245183),
  ([10, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1228799),
  ([10, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1220607),
  ([10, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1218559),
  ([10, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 1218047),
  ([10, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 1217983),
  ([10, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1], 1217967),
  ([10, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1], 1217963),
  ([10, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2], 1217962),
  ([10, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1212415),
  ([10, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1196031),
  ([10, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1187839),
  ([10, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1185791),
  ([10, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 1185279),
  ([10, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 1185215),
  ([10, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1], 1185199),
  ([10, 3, 3, 2, 2, 2, 2, 2, 2, 2, 1], 1185195),
  ([10, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1195775),
  ([10, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1183743),
  ([10, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 1182719),
  ([10, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1], 1182655),
  ([10, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1], 1182639),
  ([10, 3, 3, 3, 2, 2, 2, 2, 2, 1, 1], 1182635),
  ([10, 3, 3, 3, 2, 2, 2, 2, 2, 2], 1214890),
  ([10, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1183487),
  ([10, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1], 1182207),
  ([10, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1], 1182143),
  ([10, 3, 3, 3, 3, 2, 2, 2, 1, 1, 1], 1182127),
  ([10, 3, 3, 3, 3, 2, 2, 2, 2, 1], 1182123),
  ([10, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1], 1182079),
  ([10, 3, 3, 3, 3, 3, 2, 1, 1, 1, 1], 1182047),
  ([10, 3, 3, 3, 3, 3, 2, 2, 1, 1], 1182043),
  ([10, 3, 3, 3, 3, 3, 2, 2, 2], 1214794),
  ([10, 3, 3, 3, 3, 3, 3, 1, 1, 1], 1182031),
  ([10, 3, 3, 3, 3, 3, 3, 2, 1], 1182027),
  ([10, 3, 3, 3, 3, 3, 3, 3], 153094472),
  ([10, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1179647),
  ([10, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1146879),
  ([10, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1130495),
  ([10, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1122303),
  ([10, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1120255),
  ([10, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 1119743),
  ([10, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 1119679),
  ([10, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1], 1119663),
  ([10, 4, 2, 2, 2, 2, 2, 2, 2, 2, 1], 1119659),
  ([10, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1146871),
  ([10, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1130239),
  ([10, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1118207),
  ([10, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 1117183),
  ([10, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 1117119),
  ([10, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1], 1117103),
  ([10, 4, 3, 2, 2, 2, 2, 2, 2, 1, 1], 1117099),
  ([10, 4, 3, 2, 2, 2, 2, 2, 2, 2], 1119658),
  ([10, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1130231),
  ([10, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1117951),
  ([10, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1], 1116671),
  ([10, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1], 1116607),
  ([10, 4, 3, 3, 2, 2, 2, 2, 1, 1, 1], 1116591),
  ([10, 4, 3, 3, 2, 2, 2, 2, 2, 1], 1116587),
  ([10, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 1117943),
  ([10, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1], 1116543),
  ([10, 4, 3, 3, 3, 2, 2, 1, 1, 1, 1], 1116511),
  ([10, 4, 3, 3, 3, 2, 2, 2, 1, 1], 1116507),
  ([10, 4, 3, 3, 3, 2, 2, 2, 2], 1116586),
  ([10, 4, 3, 3, 3, 3, 1, 1, 1, 1, 1], 1116535),
  ([10, 4, 3, 3, 3, 3, 2, 1, 1, 1], 1116495),
  ([10, 4, 3, 3, 3, 3, 2, 2, 1], 1116491),
  ([10, 4, 3, 3, 3, 3, 3, 1, 1], 1116493),
  ([10, 4, 3, 3, 3, 3, 3, 2], 1116490),
  ([10, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1146855),
  ([10, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1129727),
  ([10, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1116159),
  ([10, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 1115647),
  ([10, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1], 1115583),
  ([10, 4, 4, 2, 2, 2, 2, 2, 1, 1, 1], 1115567),
  ([10, 4, 4, 2, 2, 2, 2, 2, 2, 1], 1115563),
  ([10, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1129719),
  ([10, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 1115903),
  ([10, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1], 1115519),
  ([10, 4, 4, 3, 2, 2, 2, 1, 1, 1, 1], 1115487),
  ([10, 4, 4, 3, 2, 2, 2, 2, 1, 1], 1115483),
  ([10, 4, 4, 3, 2, 2, 2, 2, 2], 1115562),
  ([10, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1], 1115895),
  ([10, 4, 4, 3, 3, 2, 1, 1, 1, 1, 1], 1115511),
  ([10, 4, 4, 3, 3, 2, 2, 1, 1, 1], 1115471),
  ([10, 4, 4, 3, 3, 2, 2, 2, 1], 1115467),
  ([10, 4, 4, 3, 3, 3, 1, 1, 1, 1], 1115799),
  ([10, 4, 4, 3, 3, 3, 2, 1, 1], 1115469),
  ([10, 4, 4, 3, 3, 3, 2, 2], 1115466),
  ([10, 4, 4, 3, 3, 3, 3, 1], 1116489),
  ([10, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1129703),
  ([10, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1], 1115391),
  ([10, 4, 4, 4, 2, 2, 1, 1, 1, 1, 1], 1115327),
  ([10, 4, 4, 4, 2, 2, 2, 1, 1, 1], 1115311),
  ([10, 4, 4, 4, 2, 2, 2, 2, 1], 1115307),
  ([10, 4, 4, 4, 3, 1, 1, 1, 1, 1, 1], 1115383),
  ([10, 4, 4, 4, 3, 2, 1, 1, 1, 1], 1115295),
  ([10, 4, 4, 4, 3, 2, 2, 1, 1], 1115291),
  ([10, 4, 4, 4, 3, 2, 2, 2], 1115306),
  ([10, 4, 4, 4, 3, 3, 1, 1, 1], 1115287),
  ([10, 4, 4, 4, 3, 3, 2, 1], 1115283),
  ([10, 4, 4, 4, 3, 3, 3], 71567680),
  ([10, 4, 4, 4, 4, 1, 1, 1, 1, 1], 1115367),
  ([10, 4, 4, 4, 4, 2, 1, 1, 1], 1115279),
  ([10, 4, 4, 4, 4, 2, 2, 1], 1115275),
  ([10, 4, 4, 4, 4, 3, 1, 1], 1115277),
  ([10, 4, 4, 4, 4, 3, 2], 1115274),
  ([10, 4, 4, 4, 4, 4, 1], 1115273),
  ([10, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1114111),
  ([10, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1097727),
  ([10, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1089535),
  ([10, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1087487),
  ([10, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 1086975),
  ([10, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 1086911),
  ([10, 5, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1], 1086895),
  ([10, 5, 2, 2, 2, 2, 2, 2, 2, 1, 1], 1086891),
  ([10, 5, 2, 2, 2, 2, 2, 2, 2, 2], 1086890),
  ([10, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1097471),
  ([10, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1085439),
  ([10, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1084415),
  ([10, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 1084351),
  ([10, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1], 1084335),
  ([10, 5, 3, 2, 2, 2, 2, 2, 1, 1, 1], 1084331),
  ([10, 5, 3, 2, 2, 2, 2, 2, 2, 1], 1084330),
  ([10, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1085183),
  ([10, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 1083903),
  ([10, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1], 1083839),
  ([10, 5, 3, 3, 2, 2, 2, 1, 1, 1, 1], 1083823),
  ([10, 5, 3, 3, 2, 2, 2, 2, 1, 1], 1083819),
  ([10, 5, 3, 3, 2, 2, 2, 2, 2], 1083818),
  ([10, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1], 1083775),
  ([10, 5, 3, 3, 3, 2, 1, 1, 1, 1, 1], 1083743),
  ([10, 5, 3, 3, 3, 2, 2, 1, 1, 1], 1083735),
  ([10, 5, 3, 3, 3, 2, 2, 2, 1], 1083731),
  ([10, 5, 3, 3, 3, 3, 1, 1, 1, 1], 1083727),
  ([10, 5, 3, 3, 3, 3, 2, 1, 1], 1083723),
  ([10, 5, 3, 3, 3, 3, 2, 2], 1083722),
  ([10, 5, 3, 3, 3, 3, 3, 1], 1083721),
  ([10, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1096959),
  ([10, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1083391),
  ([10, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 1082879),
  ([10, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1], 1082815),
  ([10, 5, 4, 2, 2, 2, 2, 1, 1, 1, 1], 1082799),
  ([10, 5, 4, 2, 2, 2, 2, 2, 1, 1], 1082795),
  ([10, 5, 4, 2, 2, 2, 2, 2, 2], 1082794),
  ([10, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1083135),
  ([10, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1], 1082751),
  ([10, 5, 4, 3, 2, 2, 1, 1, 1, 1, 1], 1082719),
  ([10, 5, 4, 3, 2, 2, 2, 1, 1, 1], 1082711),
  ([10, 5, 4, 3, 2, 2, 2, 2, 1], 1082707),
  ([10, 5, 4, 3, 3, 1, 1, 1, 1, 1, 1], 1083039),
  ([10, 5, 4, 3, 3, 2, 1, 1, 1, 1], 1082703),
  ([10, 5, 4, 3, 3, 2, 2, 1, 1], 1082699),
  ([10, 5, 4, 3, 3, 2, 2, 2], 1082698),
  ([10, 5, 4, 3, 3, 3, 1, 1, 1], 1083029),
  ([10, 5, 4, 3, 3, 3, 2, 1], 1082697),
  ([10, 5, 4, 3, 3, 3, 3], 1083720),
  ([10, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1], 1082623),
  ([10, 5, 4, 4, 2, 1, 1, 1, 1, 1, 1], 1082559),
  ([10, 5, 4, 4, 2, 2, 1, 1, 1, 1], 1082543),
  ([10, 5, 4, 4, 2, 2, 2, 1, 1], 1082539),
  ([10, 5, 4, 4, 2, 2, 2, 2], 1082538),
  ([10, 5, 4, 4, 3, 1, 1, 1, 1, 1], 1082527),
  ([10, 5, 4, 4, 3, 2, 1, 1, 1], 1082519),
  ([10, 5, 4, 4, 3, 2, 2, 1], 1082515),
  ([10, 5, 4, 4, 3, 3, 1, 1], 1082517),
  ([10, 5, 4, 4, 3, 3, 2], 1082514),
  ([10, 5, 4, 4, 4, 1, 1, 1, 1], 1082511),
  ([10, 5, 4, 4, 4, 2, 1, 1], 1082507),
  ([10, 5, 4, 4, 4, 2, 2], 1082506),
  ([10, 5, 4, 4, 4, 3, 1], 1082505),
  ([10, 5, 4, 4, 4, 4], 1082504),
  ([10, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1095935),
  ([10, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1082367),
  ([10, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1], 1082303),
  ([10, 5, 5, 2, 2, 2, 1, 1, 1, 1, 1], 1082287),
  ([10, 5, 5, 2, 2, 2, 2, 1, 1, 1], 1082283),
  ([10, 5, 5, 2, 2, 2, 2, 2, 1], 1082282),
  ([10, 5, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1], 1082111),
  ([10, 5, 5, 3, 2, 1, 1, 1, 1, 1, 1], 1082047),
  ([10, 5, 5, 3, 2, 2, 1, 1, 1, 1], 1082031),
  ([10, 5, 5, 3, 2, 2, 2, 1, 1], 1082027),
  ([10, 5, 5, 3, 2, 2, 2, 2], 1082026),
  ([10, 5, 5, 3, 3, 1, 1, 1, 1, 1], 1082015),
  ([10, 5, 5, 3, 3, 2, 1, 1, 1], 1082007),
  ([10, 5, 5, 3, 3, 2, 2, 1], 1082003),
  ([10, 5, 5, 3, 3, 3, 1, 1], 1082005),
  ([10, 5, 5, 3, 3, 3, 2], 1082002),
  ([10, 5, 5, 4, 1, 1, 1, 1, 1, 1, 1], 1081983),
  ([10, 5, 5, 4, 2, 1, 1, 1, 1, 1], 1081951),
  ([10, 5, 5, 4, 2, 2, 1, 1, 1], 1081943),
  ([10, 5, 5, 4, 2, 2, 2, 1], 1081939),
  ([10, 5, 5, 4, 3, 1, 1, 1, 1], 1081935),
  ([10, 5, 5, 4, 3, 2, 1, 1], 1081931),
  ([10, 5, 5, 4, 3, 2, 2], 1081930),
  ([10, 5, 5, 4, 3, 3, 1], 1081929),
  ([10, 5, 5, 4, 4, 1, 1, 1], 1081927),
  ([10, 5, 5, 4, 4, 2, 1], 1081923),
  ([10, 5, 5, 4, 4, 3], 1081928),
  ([10, 5, 5, 5, 1, 1, 1, 1, 1, 1], 1081919),
  ([10, 5, 5, 5, 2, 1, 1, 1, 1], 1081903),
  ([10, 5, 5, 5, 2, 2, 1, 1], 1081899),
  ([10, 5, 5, 5, 2, 2, 2], 1081898),
  ([10, 5, 5, 5, 3, 1, 1, 1], 1081895),
  ([10, 5, 5, 5, 3, 2, 1], 1081891),
  ([10, 5, 5, 5, 3, 3], 1082000),
  ([10, 5, 5, 5, 4, 1, 1], 1081893),
  ([10, 5, 5, 5, 4, 2], 1081890),
  ([10, 5, 5, 5, 5, 1], 1081889),
  ([10, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1081343),
  ([10, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1064959),
  ([10, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1056767),
  ([10, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1054719),
  ([10, 6, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 1054207),
  ([10, 6, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 1054143),
  ([10, 6, 2, 2, 2, 2, 2, 2, 1, 1, 1], 1054127),
  ([10, 6, 2, 2, 2, 2, 2, 2, 2, 1], 1054123),
  ([10, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1064703),
  ([10, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1052671),
  ([10, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 1051647),
  ([10, 6, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1], 1051583),
  ([10, 6, 3, 2, 2, 2, 2, 1, 1, 1, 1], 1051567),
  ([10, 6, 3, 2, 2, 2, 2, 2, 1, 1], 1051563),
  ([10, 6, 3, 2, 2, 2, 2, 2, 2], 1185186),
  ([10, 6, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1052415),
  ([10, 6, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1], 1051135),
  ([10, 6, 3, 3, 2, 2, 1, 1, 1, 1, 1], 1051071),
  ([10, 6, 3, 3, 2, 2, 2, 1, 1, 1], 1051055),
  ([10, 6, 3, 3, 2, 2, 2, 2, 1], 1051051),
  ([10, 6, 3, 3, 3, 1, 1, 1, 1, 1, 1], 1051007),
  ([10, 6, 3, 3, 3, 2, 1, 1, 1, 1], 1050975),
  ([10, 6, 3, 3, 3, 2, 2, 1, 1], 1050971),
  ([10, 6, 3, 3, 3, 2, 2, 2], 1182114),
  ([10, 6, 3, 3, 3, 3, 1, 1, 1], 1050959),
  ([10, 6, 3, 3, 3, 3, 2, 1], 1050955),
  ([10, 6, 3, 3, 3, 3, 3], 1182024),
  ([10, 6, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1064191),
  ([10, 6, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1050623),
  ([10, 6, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1], 1050111),
  ([10, 6, 4, 2, 2, 2, 1, 1, 1, 1, 1], 1050047),
  ([10, 6, 4, 2, 2, 2, 2, 1, 1, 1], 1050031),
  ([10, 6, 4, 2, 2, 2, 2, 2, 1], 1050027),
  ([10, 6, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1], 1050367),
  ([10, 6, 4, 3, 2, 1, 1, 1, 1, 1, 1], 1049983),
  ([10, 6, 4, 3, 2, 2, 1, 1, 1, 1], 1049951),
  ([10, 6, 4, 3, 2, 2, 2, 1, 1], 1049947),
  ([10, 6, 4, 3, 2, 2, 2, 2], 1114538),
  ([10, 6, 4, 3, 3, 1, 1, 1, 1, 1], 1050271),
  ([10, 6, 4, 3, 3, 2, 1, 1, 1], 1049935),
  ([10, 6, 4, 3, 3, 2, 2, 1], 1049931),
  ([10, 6, 4, 3, 3, 3, 1, 1], 1114445),
  ([10, 6, 4, 3, 3, 3, 2], 1114442),
  ([10, 6, 4, 4, 1, 1, 1, 1, 1, 1, 1], 1049855),
  ([10, 6, 4, 4, 2, 1, 1, 1, 1, 1], 1049791),
  ([10, 6, 4, 4, 2, 2, 1, 1, 1], 1049775),
  ([10, 6, 4, 4, 2, 2, 2, 1], 1049771),
  ([10, 6, 4, 4, 3, 1, 1, 1, 1], 1049759),
  ([10, 6, 4, 4, 3, 2, 1, 1], 1049755),
  ([10, 6, 4, 4, 3, 2, 2], 1114410),
  ([10, 6, 4, 4, 3, 3, 1], 1114441),
  ([10, 6, 4, 4, 4, 1, 1, 1], 1049743),
  ([10, 6, 4, 4, 4, 2, 1], 1049739),
  ([10, 6, 4, 4, 4, 3], 1115280),
  ([10, 6, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1063167),
  ([10, 6, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1], 1049599),
  ([10, 6, 5, 2, 2, 1, 1, 1, 1, 1, 1], 1049535),
  ([10, 6, 5, 2, 2, 2, 1, 1, 1, 1], 1049519),
  ([10, 6, 5, 2, 2, 2, 2, 1, 1], 1049515),
  ([10, 6, 5, 2, 2, 2, 2, 2], 1081770),
  ([10, 6, 5, 3, 1, 1, 1, 1, 1, 1, 1], 1049343),
  ([10, 6, 5, 3, 2, 1, 1, 1, 1, 1], 1049279),
  ([10, 6, 5, 3, 2, 2, 1, 1, 1], 1049263),
  ([10, 6, 5, 3, 2, 2, 2, 1], 1049259),
  ([10, 6, 5, 3, 3, 1, 1, 1, 1], 1049247),
  ([10, 6, 5, 3, 3, 2, 1, 1], 1049243),
  ([10, 6, 5, 3, 3, 2, 2], 1081674),
  ([10, 6, 5, 3, 3, 3, 1], 1081673),
  ([10, 6, 5, 4, 1, 1, 1, 1, 1, 1], 1049215),
  ([10, 6, 5, 4, 2, 1, 1, 1, 1], 1049183),
  ([10, 6, 5, 4, 2, 2, 1, 1], 1049179),
  ([10, 6, 5, 4, 2, 2, 2], 1081642),
  ([10, 6, 5, 4, 3, 1, 1, 1], 1049167),
  ([10, 6, 5, 4, 3, 2, 1], 1049163),
  ([10, 6, 5, 4, 3, 3], 1081672),
  ([10, 6, 5, 4, 4, 1, 1], 1081637),
  ([10, 6, 5, 4, 4, 2], 1081634),
  ([10, 6, 5, 5, 1, 1, 1, 1, 1], 1049151),
  ([10, 6, 5, 5, 2, 1, 1, 1], 1049135),
  ([10, 6, 5, 5, 2, 2, 1], 1049131),
  ([10, 6, 5, 5, 3, 1, 1], 1081621),
  ([10, 6, 5, 5, 3, 2], 1081618),
  ([10, 6, 5, 5, 4, 1], 1081617),
  ([10, 6, 5, 5, 5], 1081616),
  ([10, 6, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1061119),
  ([10, 6, 6, 2, 1, 1, 1, 1, 1, 1, 1], 1049087),
  ([10, 6, 6, 2, 2, 1, 1, 1, 1, 1], 1049023),
  ([10, 6, 6, 2, 2, 2, 1, 1, 1], 1049007),
  ([10, 6, 6, 2, 2, 2, 2, 1], 1049003),
  ([10, 6, 6, 3, 1, 1, 1, 1, 1, 1], 1048959),
  ([10, 6, 6, 3, 2, 1, 1, 1, 1], 1048927),
  ([10, 6, 6, 3, 2, 2, 1, 1], 1048923),
  ([10, 6, 6, 3, 2, 2, 2], 1180066),
  ([10, 6, 6, 3, 3, 1, 1, 1], 1048911),
  ([10, 6, 6, 3, 3, 2, 1], 1048907),
  ([10, 6, 6, 3, 3, 3], 1179976),
  ([10, 6, 6, 4, 1, 1, 1, 1, 1], 1048895),
  ([10, 6, 6, 4, 2, 1, 1, 1], 1048879),
  ([10, 6, 6, 4, 2, 2, 1], 1048875),
  ([10, 6, 6, 4, 3, 1, 1], 1114381),
  ([10, 6, 6, 4, 3, 2], 1114378),
  ([10, 6, 6, 4, 4, 1], 1114377),
  ([10, 6, 6, 5, 1, 1, 1, 1], 1048863),
  ([10, 6, 6, 5, 2, 1, 1], 1048859),
  ([10, 6, 6, 5, 2, 2], 1081610),
  ([10, 6, 6, 5, 3, 1], 1081609),
  ([10, 6, 6, 5, 4], 1081608),
  ([10, 6, 6, 6, 1, 1, 1], 1048847),
  ([10, 6, 6, 6, 2, 1], 1048843),
  ([10, 6, 6, 6, 3], 1179912),
  ([10, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1081335),
  ([10, 7, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1064951),
  ([10, 7, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1056759),
  ([10, 7, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 1054711),
  ([10, 7, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 1054199),
  ([10, 7, 2, 2, 2, 2, 2, 1, 1, 1, 1], 1054135),
  ([10, 7, 2, 2, 2, 2, 2, 2, 1, 1], 1054125),
  ([10, 7, 2, 2, 2, 2, 2, 2, 2], 1054122),
  ([10, 7, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1064695),
  ([10, 7, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1052663),
  ([10, 7, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1], 1051639),
  ([10, 7, 3, 2, 2, 2, 1, 1, 1, 1, 1], 1051575),
  ([10, 7, 3, 2, 2, 2, 2, 1, 1, 1], 1051565),
  ([10, 7, 3, 2, 2, 2, 2, 2, 1], 1051562),
  ([10, 7, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 1052407),
  ([10, 7, 3, 3, 2, 1, 1, 1, 1, 1, 1], 1051127),
  ([10, 7, 3, 3, 2, 2, 1, 1, 1, 1], 1051063),
  ([10, 7, 3, 3, 2, 2, 2, 1, 1], 1051053),
  ([10, 7, 3, 3, 2, 2, 2, 2], 1051050),
  ([10, 7, 3, 3, 3, 1, 1, 1, 1, 1], 1050999),
  ([10, 7, 3, 3, 3, 2, 1, 1, 1], 1050967),
  ([10, 7, 3, 3, 3, 2, 2, 1], 1050963),
  ([10, 7, 3, 3, 3, 3, 1, 1], 1050957),
  ([10, 7, 3, 3, 3, 3, 2], 1050954),
  ([10, 7, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1064183),
  ([10, 7, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1], 1050615),
  ([10, 7, 4, 2, 2, 1, 1, 1, 1, 1, 1], 1050103),
  ([10, 7, 4, 2, 2, 2, 1, 1, 1, 1], 1050039),
  ([10, 7, 4, 2, 2, 2, 2, 1, 1], 1050029),
  ([10, 7, 4, 2, 2, 2, 2, 2], 1050026),
  ([10, 7, 4, 3, 1, 1, 1, 1, 1, 1, 1], 1050359),
  ([10, 7, 4, 3, 2, 1, 1, 1, 1, 1], 1049975),
  ([10, 7, 4, 3, 2, 2, 1, 1, 1], 1049943),
  ([10, 7, 4, 3, 2, 2, 2, 1], 1049939),
  ([10, 7, 4, 3, 3, 1, 1, 1, 1], 1050263),
  ([10, 7, 4, 3, 3, 2, 1, 1], 1049933),
  ([10, 7, 4, 3, 3, 2, 2], 1049930),
  ([10, 7, 4, 3, 3, 3, 1], 1116481),
  ([10, 7, 4, 4, 1, 1, 1, 1, 1, 1], 1049847),
  ([10, 7, 4, 4, 2, 1, 1, 1, 1], 1049783),
  ([10, 7, 4, 4, 2, 2, 1, 1], 1049773),
  ([10, 7, 4, 4, 2, 2, 2], 1049770),
  ([10, 7, 4, 4, 3, 1, 1, 1], 1049751),
  ([10, 7, 4, 4, 3, 2, 1], 1049747),
  ([10, 7, 4, 4, 3, 3], 1116448),
  ([10, 7, 4, 4, 4, 1, 1], 1049741),
  ([10, 7, 4, 4, 4, 2], 1049738),
  ([10, 7, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1063159),
  ([10, 7, 5, 2, 1, 1, 1, 1, 1, 1, 1], 1049591),
  ([10, 7, 5, 2, 2, 1, 1, 1, 1, 1], 1049527),
  ([10, 7, 5, 2, 2, 2, 1, 1, 1], 1049517),
  ([10, 7, 5, 2, 2, 2, 2, 1], 1049514),
  ([10, 7, 5, 3, 1, 1, 1, 1, 1, 1], 1049335),
  ([10, 7, 5, 3, 2, 1, 1, 1, 1], 1049271),
  ([10, 7, 5, 3, 2, 2, 1, 1], 1049261),
  ([10, 7, 5, 3, 2, 2, 2], 1049258),
  ([10, 7, 5, 3, 3, 1, 1, 1], 1049239),
  ([10, 7, 5, 3, 3, 2, 1], 1049235),
  ([10, 7, 5, 3, 3, 3], 1083712),
  ([10, 7, 5, 4, 1, 1, 1, 1, 1], 1049207),
  ([10, 7, 5, 4, 2, 1, 1, 1], 1049175),
  ([10, 7, 5, 4, 2, 2, 1], 1049171),
  ([10, 7, 5, 4, 3, 1, 1], 1049165),
  ([10, 7, 5, 4, 3, 2], 1049162),
  ([10, 7, 5, 4, 4, 1], 1082385),
  ([10, 7, 5, 5, 1, 1, 1, 1], 1049143),
  ([10, 7, 5, 5, 2, 1, 1], 1049133),
  ([10, 7, 5, 5, 2, 2], 1049130),
  ([10, 7, 5, 5, 3, 1], 1081865),
  ([10, 7, 5, 5, 4], 1081864),
  ([10, 7, 6, 1, 1, 1, 1, 1, 1, 1, 1], 1057023),
  ([10, 7, 6, 2, 1, 1, 1, 1, 1, 1], 1049079),
  ([10, 7, 6, 2, 2, 1, 1, 1, 1], 1049015),
  ([10, 7, 6, 2, 2, 2, 1, 1], 1049005),
  ([10, 7, 6, 2, 2, 2, 2], 1049002),
  ([10, 7, 6, 3, 1, 1, 1, 1, 1], 1048951),
  ([10, 7, 6, 3, 2, 1, 1, 1], 1048919),
  ([10, 7, 6, 3, 2, 2, 1], 1048915),
  ([10, 7, 6, 3, 3, 1, 1], 1048909),
  ([10, 7, 6, 3, 3, 2], 1048906)
]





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


/-- Certificate rows 4000..4499. -/
def data08 : List Row := [
  ([10, 7, 6, 4, 1, 1, 1, 1], 1048887),
  ([10, 7, 6, 4, 2, 1, 1], 1048877),
  ([10, 7, 6, 4, 2, 2], 1048874),
  ([10, 7, 6, 4, 3, 1], 1114433),
  ([10, 7, 6, 4, 4], 1114400),
  ([10, 7, 6, 5, 1, 1, 1], 1048855),
  ([10, 7, 6, 5, 2, 1], 1048851),
  ([10, 7, 6, 5, 3], 1081664),
  ([10, 7, 6, 6, 1, 1], 1048845),
  ([10, 7, 6, 6, 2], 1048842),
  ([10, 7, 7, 1, 1, 1, 1, 1, 1, 1], 1057015),
  ([10, 7, 7, 2, 1, 1, 1, 1, 1], 1052791),
  ([10, 7, 7, 2, 2, 1, 1, 1], 1052759),
  ([10, 7, 7, 2, 2, 2, 1], 1052755),
  ([10, 7, 7, 3, 1, 1, 1, 1], 1050679),
  ([10, 7, 7, 3, 2, 1, 1], 1050669),
  ([10, 7, 7, 3, 2, 2], 1050666),
  ([10, 7, 7, 3, 3, 1], 1181729),
  ([10, 7, 7, 4, 1, 1, 1], 1049623),
  ([10, 7, 7, 4, 2, 1], 1049619),
  ([10, 7, 7, 4, 3], 1116192),
  ([10, 7, 7, 5, 1, 1], 1049101),
  ([10, 7, 7, 5, 2], 1049098),
  ([10, 7, 7, 6, 1], 8454177),
  ([10, 7, 7, 7], 8454176),
  ([10, 8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1081319),
  ([10, 8, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1064935),
  ([10, 8, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1056743),
  ([10, 8, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 1054695),
  ([10, 8, 2, 2, 2, 2, 1, 1, 1, 1, 1], 1054183),
  ([10, 8, 2, 2, 2, 2, 2, 1, 1, 1], 1054119),
  ([10, 8, 2, 2, 2, 2, 2, 2, 1], 1054115),
  ([10, 8, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1064679),
  ([10, 8, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 1052647),
  ([10, 8, 3, 2, 2, 1, 1, 1, 1, 1, 1], 1051623),
  ([10, 8, 3, 2, 2, 2, 1, 1, 1, 1], 1051559),
  ([10, 8, 3, 2, 2, 2, 2, 1, 1], 1051555),
  ([10, 8, 3, 2, 2, 2, 2, 2], 1054034),
  ([10, 8, 3, 3, 1, 1, 1, 1, 1, 1, 1], 1052391),
  ([10, 8, 3, 3, 2, 1, 1, 1, 1, 1], 1051111),
  ([10, 8, 3, 3, 2, 2, 1, 1, 1], 1051047),
  ([10, 8, 3, 3, 2, 2, 2, 1], 1051043),
  ([10, 8, 3, 3, 3, 1, 1, 1, 1], 1050983),
  ([10, 8, 3, 3, 3, 2, 1, 1], 1050965),
  ([10, 8, 3, 3, 3, 2, 2], 1050962),
  ([10, 8, 3, 3, 3, 3, 1], 1050953),
  ([10, 8, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1064167),
  ([10, 8, 4, 2, 1, 1, 1, 1, 1, 1, 1], 1050599),
  ([10, 8, 4, 2, 2, 1, 1, 1, 1, 1], 1050087),
  ([10, 8, 4, 2, 2, 2, 1, 1, 1], 1050023),
  ([10, 8, 4, 2, 2, 2, 2, 1], 1050019),
  ([10, 8, 4, 3, 1, 1, 1, 1, 1, 1], 1050343),
  ([10, 8, 4, 3, 2, 1, 1, 1, 1], 1049959),
  ([10, 8, 4, 3, 2, 2, 1, 1], 1049941),
  ([10, 8, 4, 3, 2, 2, 2], 1049938),
  ([10, 8, 4, 3, 3, 1, 1, 1], 1050261),
  ([10, 8, 4, 3, 3, 2, 1], 1049929),
  ([10, 8, 4, 3, 3, 3], 1116480),
  ([10, 8, 4, 4, 1, 1, 1, 1, 1], 1049831),
  ([10, 8, 4, 4, 2, 1, 1, 1], 1049767),
  ([10, 8, 4, 4, 2, 2, 1], 1049763),
  ([10, 8, 4, 4, 3, 1, 1], 1049749),
  ([10, 8, 4, 4, 3, 2], 1049746),
  ([10, 8, 4, 4, 4, 1], 1049737),
  ([10, 8, 5, 1, 1, 1, 1, 1, 1, 1, 1], 1063143),
  ([10, 8, 5, 2, 1, 1, 1, 1, 1, 1], 1049575),
  ([10, 8, 5, 2, 2, 1, 1, 1, 1], 1049511),
  ([10, 8, 5, 2, 2, 2, 1, 1], 1049507),
  ([10, 8, 5, 2, 2, 2, 2], 1053778),
  ([10, 8, 5, 3, 1, 1, 1, 1, 1], 1049319),
  ([10, 8, 5, 3, 2, 1, 1, 1], 1049255),
  ([10, 8, 5, 3, 2, 2, 1], 1049251),
  ([10, 8, 5, 3, 3, 1, 1], 1049237),
  ([10, 8, 5, 3, 3, 2], 1049234),
  ([10, 8, 5, 4, 1, 1, 1, 1], 1049191),
  ([10, 8, 5, 4, 2, 1, 1], 1049173),
  ([10, 8, 5, 4, 2, 2], 1049170),
  ([10, 8, 5, 4, 3, 1], 1049161),
  ([10, 8, 5, 4, 4], 1081480),
  ([10, 8, 5, 5, 1, 1, 1], 1049127),
  ([10, 8, 5, 5, 2, 1], 1049123),
  ([10, 8, 5, 5, 3], 1081488),
  ([10, 8, 6, 1, 1, 1, 1, 1, 1, 1], 1048831),
  ([10, 8, 6, 2, 1, 1, 1, 1, 1], 1048767),
  ([10, 8, 6, 2, 2, 1, 1, 1], 1048751),
  ([10, 8, 6, 2, 2, 2, 1], 1048747),
  ([10, 8, 6, 3, 1, 1, 1, 1], 1048735),
  ([10, 8, 6, 3, 2, 1, 1], 1048731),
  ([10, 8, 6, 3, 2, 2], 1048914),
  ([10, 8, 6, 3, 3, 1], 1048905),
  ([10, 8, 6, 4, 1, 1, 1], 1048719),
  ([10, 8, 6, 4, 2, 1], 1048715),
  ([10, 8, 6, 4, 3], 1114256),
  ([10, 8, 6, 5, 1, 1], 1048853),
  ([10, 8, 6, 5, 2], 1048850),
  ([10, 8, 6, 6, 1], 1048841),
  ([10, 8, 7, 1, 1, 1, 1, 1, 1], 1048823),
  ([10, 8, 7, 2, 1, 1, 1, 1], 1048759),
  ([10, 8, 7, 2, 2, 1, 1], 1048749),
  ([10, 8, 7, 2, 2, 2], 1048746),
  ([10, 8, 7, 3, 1, 1, 1], 1048727),
  ([10, 8, 7, 3, 2, 1], 1048723),
  ([10, 8, 7, 3, 3], 1179792),
  ([10, 8, 7, 4, 1, 1], 1048717),
  ([10, 8, 7, 4, 2], 1048714),
  ([10, 8, 7, 5, 1], 1049097),
  ([10, 8, 7, 6], 4227104),
  ([10, 8, 8, 1, 1, 1, 1, 1], 1048807),
  ([10, 8, 8, 2, 1, 1, 1], 1048743),
  ([10, 8, 8, 2, 2, 1], 1048739),
  ([10, 8, 8, 3, 1, 1], 1048725),
  ([10, 8, 8, 3, 2], 1048722),
  ([10, 8, 8, 4, 1], 1048713),
  ([10, 8, 8, 5], 1081472),
  ([10, 9, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1081287),
  ([10, 9, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1064903),
  ([10, 9, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 1056711),
  ([10, 9, 2, 2, 2, 1, 1, 1, 1, 1, 1], 1054663),
  ([10, 9, 2, 2, 2, 2, 1, 1, 1, 1], 1054151),
  ([10, 9, 2, 2, 2, 2, 2, 1, 1], 1054117),
  ([10, 9, 2, 2, 2, 2, 2, 2], 1054114),
  ([10, 9, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1064647),
  ([10, 9, 3, 2, 1, 1, 1, 1, 1, 1, 1], 1052615),
  ([10, 9, 3, 2, 2, 1, 1, 1, 1, 1], 1051591),
  ([10, 9, 3, 2, 2, 2, 1, 1, 1], 1051557),
  ([10, 9, 3, 2, 2, 2, 2, 1], 1051554),
  ([10, 9, 3, 3, 1, 1, 1, 1, 1, 1], 1052359),
  ([10, 9, 3, 3, 2, 1, 1, 1, 1], 1051079),
  ([10, 9, 3, 3, 2, 2, 1, 1], 1051045),
  ([10, 9, 3, 3, 2, 2, 2], 1051042),
  ([10, 9, 3, 3, 3, 1, 1, 1], 1050951),
  ([10, 9, 3, 3, 3, 2, 1], 1050947),
  ([10, 9, 3, 3, 3, 3], 1050952),
  ([10, 9, 4, 1, 1, 1, 1, 1, 1, 1, 1], 1064135),
  ([10, 9, 4, 2, 1, 1, 1, 1, 1, 1], 1050567),
  ([10, 9, 4, 2, 2, 1, 1, 1, 1], 1050055),
  ([10, 9, 4, 2, 2, 2, 1, 1], 1050021),
  ([10, 9, 4, 2, 2, 2, 2], 1050018),
  ([10, 9, 4, 3, 1, 1, 1, 1, 1], 1050311),
  ([10, 9, 4, 3, 2, 1, 1, 1], 1049927),
  ([10, 9, 4, 3, 2, 2, 1], 1049923),
  ([10, 9, 4, 3, 3, 1, 1], 1050257),
  ([10, 9, 4, 3, 3, 2], 1049928),
  ([10, 9, 4, 4, 1, 1, 1, 1], 1049799),
  ([10, 9, 4, 4, 2, 1, 1], 1049765),
  ([10, 9, 4, 4, 2, 2], 1049762),
  ([10, 9, 4, 4, 3, 1], 1049745),
  ([10, 9, 4, 4, 4], 1049736),
  ([10, 9, 5, 1, 1, 1, 1, 1, 1, 1], 1063111),
  ([10, 9, 5, 2, 1, 1, 1, 1, 1], 1049543),
  ([10, 9, 5, 2, 2, 1, 1, 1], 1049509),
  ([10, 9, 5, 2, 2, 2, 1], 1049506),
  ([10, 9, 5, 3, 1, 1, 1, 1], 1049287),
  ([10, 9, 5, 3, 2, 1, 1], 1049253),
  ([10, 9, 5, 3, 2, 2], 1049250),
  ([10, 9, 5, 3, 3, 1], 1049233),
  ([10, 9, 5, 4, 1, 1, 1], 1049159),
  ([10, 9, 5, 4, 2, 1], 1049155),
  ([10, 9, 5, 4, 3], 1049160),
  ([10, 9, 5, 5, 1, 1], 1049125),
  ([10, 9, 5, 5, 2], 1049122),
  ([10, 9, 6, 1, 1, 1, 1, 1, 1], 1048703),
  ([10, 9, 6, 2, 1, 1, 1, 1], 1048671),
  ([10, 9, 6, 2, 2, 1, 1], 1048667),
  ([10, 9, 6, 2, 2, 2], 1048994),
  ([10, 9, 6, 3, 1, 1, 1], 1048655),
  ([10, 9, 6, 3, 2, 1], 1048651),
  ([10, 9, 6, 3, 3], 1048904),
  ([10, 9, 6, 4, 1, 1], 1048869),
  ([10, 9, 6, 4, 2], 1048866),
  ([10, 9, 6, 5, 1], 1048849),
  ([10, 9, 6, 6], 1048840),
  ([10, 9, 7, 1, 1, 1, 1, 1], 1048695),
  ([10, 9, 7, 2, 1, 1, 1], 1048663),
  ([10, 9, 7, 2, 2, 1], 1048659),
  ([10, 9, 7, 3, 1, 1], 1048653),
  ([10, 9, 7, 3, 2], 1048650),
  ([10, 9, 7, 4, 1], 1049617),
  ([10, 9, 7, 5], 1049096),
  ([10, 9, 8, 1, 1, 1, 1], 1048679),
  ([10, 9, 8, 2, 1, 1], 1048661),
  ([10, 9, 8, 2, 2], 1048658),
  ([10, 9, 8, 3, 1], 1048649),
  ([10, 9, 8, 4], 1048712),
  ([10, 9, 9, 1, 1, 1], 1048647),
  ([10, 9, 9, 2, 1], 1048643),
  ([10, 9, 9, 3], 1048648),
  ([10, 10, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1081223),
  ([10, 10, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1064839),
  ([10, 10, 2, 2, 1, 1, 1, 1, 1, 1, 1], 1056647),
  ([10, 10, 2, 2, 2, 1, 1, 1, 1, 1], 1054599),
  ([10, 10, 2, 2, 2, 2, 1, 1, 1], 1054087),
  ([10, 10, 2, 2, 2, 2, 2, 1], 1054083),
  ([10, 10, 3, 1, 1, 1, 1, 1, 1, 1, 1], 1064583),
  ([10, 10, 3, 2, 1, 1, 1, 1, 1, 1], 1052551),
  ([10, 10, 3, 2, 2, 1, 1, 1, 1], 1051527),
  ([10, 10, 3, 2, 2, 2, 1, 1], 1051523),
  ([10, 10, 3, 2, 2, 2, 2], 1054018),
  ([10, 10, 3, 3, 1, 1, 1, 1, 1], 1052295),
  ([10, 10, 3, 3, 2, 1, 1, 1], 1051015),
  ([10, 10, 3, 3, 2, 2, 1], 1051011),
  ([10, 10, 3, 3, 3, 1, 1], 1050949),
  ([10, 10, 3, 3, 3, 2], 1050946),
  ([10, 10, 4, 1, 1, 1, 1, 1, 1, 1], 1064071),
  ([10, 10, 4, 2, 1, 1, 1, 1, 1], 1050503),
  ([10, 10, 4, 2, 2, 1, 1, 1], 1049991),
  ([10, 10, 4, 2, 2, 2, 1], 1049987),
  ([10, 10, 4, 3, 1, 1, 1, 1], 1050247),
  ([10, 10, 4, 3, 2, 1, 1], 1049925),
  ([10, 10, 4, 3, 2, 2], 1049922),
  ([10, 10, 4, 3, 3, 1], 1050256),
  ([10, 10, 4, 4, 1, 1, 1], 1049735),
  ([10, 10, 4, 4, 2, 1], 1049731),
  ([10, 10, 4, 4, 3], 1049744),
  ([10, 10, 5, 1, 1, 1, 1, 1, 1], 1063047),
  ([10, 10, 5, 2, 1, 1, 1, 1], 1049479),
  ([10, 10, 5, 2, 2, 1, 1], 1049475),
  ([10, 10, 5, 2, 2, 2], 1053762),
  ([10, 10, 5, 3, 1, 1, 1], 1049223),
  ([10, 10, 5, 3, 2, 1], 1049219),
  ([10, 10, 5, 3, 3], 1049232),
  ([10, 10, 5, 4, 1, 1], 1049157),
  ([10, 10, 5, 4, 2], 1049154),
  ([10, 10, 5, 5, 1], 1049121),
  ([10, 10, 6, 1, 1, 1, 1, 1], 1048639),
  ([10, 10, 6, 2, 1, 1, 1], 1048623),
  ([10, 10, 6, 2, 2, 1], 1048619),
  ([10, 10, 6, 3, 1, 1], 1048901),
  ([10, 10, 6, 3, 2], 1048898),
  ([10, 10, 6, 4, 1], 1048865),
  ([10, 10, 6, 5], 1048848),
  ([10, 10, 7, 1, 1, 1, 1], 1048631),
  ([10, 10, 7, 2, 1, 1], 1048621),
  ([10, 10, 7, 2, 2], 1048618),
  ([10, 10, 7, 3, 1], 1050657),
  ([10, 10, 7, 4], 1049616),
  ([10, 10, 8, 1, 1, 1], 1048615),
  ([10, 10, 8, 2, 1], 1048611),
  ([10, 10, 8, 3], 1048720),
  ([10, 10, 9, 1, 1], 1048613),
  ([10, 10, 9, 2], 1048610),
  ([10, 10, 10, 1], 1048609),
  ([11, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 1048575),
  ([11, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 786431),
  ([11, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 720895),
  ([11, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 704511),
  ([11, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 696319),
  ([11, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 694271),
  ([11, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 693759),
  ([11, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 693695),
  ([11, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1], 693679),
  ([11, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1], 693675),
  ([11, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], 693674),
  ([11, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 655359),
  ([11, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 622591),
  ([11, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 606207),
  ([11, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 598015),
  ([11, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 595967),
  ([11, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 595455),
  ([11, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 595391),
  ([11, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1], 595375),
  ([11, 3, 2, 2, 2, 2, 2, 2, 2, 2, 1], 595371),
  ([11, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 622583),
  ([11, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 605951),
  ([11, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 593919),
  ([11, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 592895),
  ([11, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 592831),
  ([11, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1], 592815),
  ([11, 3, 3, 2, 2, 2, 2, 2, 2, 1, 1], 592811),
  ([11, 3, 3, 2, 2, 2, 2, 2, 2, 2], 595370),
  ([11, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 605943),
  ([11, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 593663),
  ([11, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1], 592383),
  ([11, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1], 592319),
  ([11, 3, 3, 3, 2, 2, 2, 2, 1, 1, 1], 592303),
  ([11, 3, 3, 3, 2, 2, 2, 2, 2, 1], 592299),
  ([11, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 593655),
  ([11, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1], 592255),
  ([11, 3, 3, 3, 3, 2, 2, 1, 1, 1, 1], 592223),
  ([11, 3, 3, 3, 3, 2, 2, 2, 1, 1], 592219),
  ([11, 3, 3, 3, 3, 2, 2, 2, 2], 592298),
  ([11, 3, 3, 3, 3, 3, 1, 1, 1, 1, 1], 592247),
  ([11, 3, 3, 3, 3, 3, 2, 1, 1, 1], 592207),
  ([11, 3, 3, 3, 3, 3, 2, 2, 1], 592203),
  ([11, 3, 3, 3, 3, 3, 3, 1, 1], 592205),
  ([11, 3, 3, 3, 3, 3, 3, 2], 592202),
  ([11, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 589823),
  ([11, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 573439),
  ([11, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 565247),
  ([11, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 563199),
  ([11, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 562687),
  ([11, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 562623),
  ([11, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1], 562607),
  ([11, 4, 2, 2, 2, 2, 2, 2, 2, 1, 1], 562603),
  ([11, 4, 2, 2, 2, 2, 2, 2, 2, 2], 562602),
  ([11, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 573183),
  ([11, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 561151),
  ([11, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 560127),
  ([11, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 560063),
  ([11, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1], 560047),
  ([11, 4, 3, 2, 2, 2, 2, 2, 1, 1, 1], 560043),
  ([11, 4, 3, 2, 2, 2, 2, 2, 2, 1], 560042),
  ([11, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 560895),
  ([11, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 559615),
  ([11, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1], 559551),
  ([11, 4, 3, 3, 2, 2, 2, 1, 1, 1, 1], 559535),
  ([11, 4, 3, 3, 2, 2, 2, 2, 1, 1], 559531),
  ([11, 4, 3, 3, 2, 2, 2, 2, 2], 559530),
  ([11, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1], 559487),
  ([11, 4, 3, 3, 3, 2, 1, 1, 1, 1, 1], 559455),
  ([11, 4, 3, 3, 3, 2, 2, 1, 1, 1], 559447),
  ([11, 4, 3, 3, 3, 2, 2, 2, 1], 559443),
  ([11, 4, 3, 3, 3, 3, 1, 1, 1, 1], 559439),
  ([11, 4, 3, 3, 3, 3, 2, 1, 1], 559435),
  ([11, 4, 3, 3, 3, 3, 2, 2], 559434),
  ([11, 4, 3, 3, 3, 3, 3, 1], 559433),
  ([11, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 572671),
  ([11, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 559103),
  ([11, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 558591),
  ([11, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1], 558527),
  ([11, 4, 4, 2, 2, 2, 2, 1, 1, 1, 1], 558511),
  ([11, 4, 4, 2, 2, 2, 2, 2, 1, 1], 558507),
  ([11, 4, 4, 2, 2, 2, 2, 2, 2], 558506),
  ([11, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1], 558847),
  ([11, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1], 558463),
  ([11, 4, 4, 3, 2, 2, 1, 1, 1, 1, 1], 558431),
  ([11, 4, 4, 3, 2, 2, 2, 1, 1, 1], 558423),
  ([11, 4, 4, 3, 2, 2, 2, 2, 1], 558419),
  ([11, 4, 4, 3, 3, 1, 1, 1, 1, 1, 1], 558751),
  ([11, 4, 4, 3, 3, 2, 1, 1, 1, 1], 558415),
  ([11, 4, 4, 3, 3, 2, 2, 1, 1], 558411),
  ([11, 4, 4, 3, 3, 2, 2, 2], 558410),
  ([11, 4, 4, 3, 3, 3, 1, 1, 1], 558741),
  ([11, 4, 4, 3, 3, 3, 2, 1], 558409),
  ([11, 4, 4, 3, 3, 3, 3], 559432),
  ([11, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1], 558335),
  ([11, 4, 4, 4, 2, 1, 1, 1, 1, 1, 1], 558271),
  ([11, 4, 4, 4, 2, 2, 1, 1, 1, 1], 558255),
  ([11, 4, 4, 4, 2, 2, 2, 1, 1], 558251),
  ([11, 4, 4, 4, 2, 2, 2, 2], 558250),
  ([11, 4, 4, 4, 3, 1, 1, 1, 1, 1], 558239),
  ([11, 4, 4, 4, 3, 2, 1, 1, 1], 558231),
  ([11, 4, 4, 4, 3, 2, 2, 1], 558227),
  ([11, 4, 4, 4, 3, 3, 1, 1], 558229),
  ([11, 4, 4, 4, 3, 3, 2], 558226),
  ([11, 4, 4, 4, 4, 1, 1, 1, 1], 558223),
  ([11, 4, 4, 4, 4, 2, 1, 1], 558219),
  ([11, 4, 4, 4, 4, 2, 2], 558218),
  ([11, 4, 4, 4, 4, 3, 1], 558217),
  ([11, 4, 4, 4, 4, 4], 558216),
  ([11, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 557055),
  ([11, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 540671),
  ([11, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 532479),
  ([11, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 530431),
  ([11, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 529919),
  ([11, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 529855),
  ([11, 5, 2, 2, 2, 2, 2, 2, 1, 1, 1], 529839),
  ([11, 5, 2, 2, 2, 2, 2, 2, 2, 1], 529835),
  ([11, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 540415),
  ([11, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 528383),
  ([11, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 527359),
  ([11, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1], 527295),
  ([11, 5, 3, 2, 2, 2, 2, 1, 1, 1, 1], 527279),
  ([11, 5, 3, 2, 2, 2, 2, 2, 1, 1], 527275),
  ([11, 5, 3, 2, 2, 2, 2, 2, 2], 595362),
  ([11, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1], 528127),
  ([11, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1], 526847),
  ([11, 5, 3, 3, 2, 2, 1, 1, 1, 1, 1], 526783),
  ([11, 5, 3, 3, 2, 2, 2, 1, 1, 1], 526767),
  ([11, 5, 3, 3, 2, 2, 2, 2, 1], 526763),
  ([11, 5, 3, 3, 3, 1, 1, 1, 1, 1, 1], 526719),
  ([11, 5, 3, 3, 3, 2, 1, 1, 1, 1], 526687),
  ([11, 5, 3, 3, 3, 2, 2, 1, 1], 526683),
  ([11, 5, 3, 3, 3, 2, 2, 2], 590506),
  ([11, 5, 3, 3, 3, 3, 1, 1, 1], 526671),
  ([11, 5, 3, 3, 3, 3, 2, 1], 526667),
  ([11, 5, 3, 3, 3, 3, 3], 592200),
  ([11, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 539903),
  ([11, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 526335),
  ([11, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1], 525823),
  ([11, 5, 4, 2, 2, 2, 1, 1, 1, 1, 1], 525759),
  ([11, 5, 4, 2, 2, 2, 2, 1, 1, 1], 525743),
  ([11, 5, 4, 2, 2, 2, 2, 2, 1], 525739),
  ([11, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1], 526079),
  ([11, 5, 4, 3, 2, 1, 1, 1, 1, 1, 1], 525695),
  ([11, 5, 4, 3, 2, 2, 1, 1, 1, 1], 525663),
  ([11, 5, 4, 3, 2, 2, 2, 1, 1], 525659),
  ([11, 5, 4, 3, 2, 2, 2, 2], 557738),
  ([11, 5, 4, 3, 3, 1, 1, 1, 1, 1], 525983),
  ([11, 5, 4, 3, 3, 2, 1, 1, 1], 525647),
  ([11, 5, 4, 3, 3, 2, 2, 1], 525643),
  ([11, 5, 4, 3, 3, 3, 1, 1], 557717),
  ([11, 5, 4, 3, 3, 3, 2], 557714),
  ([11, 5, 4, 4, 1, 1, 1, 1, 1, 1, 1], 525567),
  ([11, 5, 4, 4, 2, 1, 1, 1, 1, 1], 525503),
  ([11, 5, 4, 4, 2, 2, 1, 1, 1], 525487),
  ([11, 5, 4, 4, 2, 2, 2, 1], 525483),
  ([11, 5, 4, 4, 3, 1, 1, 1, 1], 525471),
  ([11, 5, 4, 4, 3, 2, 1, 1], 525467),
  ([11, 5, 4, 4, 3, 2, 2], 557642),
  ([11, 5, 4, 4, 3, 3, 1], 557641),
  ([11, 5, 4, 4, 4, 1, 1, 1], 525455),
  ([11, 5, 4, 4, 4, 2, 1], 525451),
  ([11, 5, 4, 4, 4, 3], 557640),
  ([11, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 538879),
  ([11, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1], 525311),
  ([11, 5, 5, 2, 2, 1, 1, 1, 1, 1, 1], 525247),
  ([11, 5, 5, 2, 2, 2, 1, 1, 1, 1], 525231),
  ([11, 5, 5, 2, 2, 2, 2, 1, 1], 525227),
  ([11, 5, 5, 2, 2, 2, 2, 2], 660562),
  ([11, 5, 5, 3, 1, 1, 1, 1, 1, 1, 1], 525055),
  ([11, 5, 5, 3, 2, 1, 1, 1, 1, 1], 524991),
  ([11, 5, 5, 3, 2, 2, 1, 1, 1], 524975),
  ([11, 5, 5, 3, 2, 2, 2, 1], 524971),
  ([11, 5, 5, 3, 3, 1, 1, 1, 1], 524959),
  ([11, 5, 5, 3, 3, 2, 1, 1], 524955),
  ([11, 5, 5, 3, 3, 2, 2], 590378),
  ([11, 5, 5, 3, 3, 3, 1], 590481),
  ([11, 5, 5, 4, 1, 1, 1, 1, 1, 1], 524927),
  ([11, 5, 5, 4, 2, 1, 1, 1, 1], 524895),
  ([11, 5, 5, 4, 2, 2, 1, 1], 524891),
  ([11, 5, 5, 4, 2, 2, 2], 557610),
  ([11, 5, 5, 4, 3, 1, 1, 1], 524879),
  ([11, 5, 5, 4, 3, 2, 1], 524875),
  ([11, 5, 5, 4, 3, 3], 557712),
  ([11, 5, 5, 4, 4, 1, 1], 557605),
  ([11, 5, 5, 4, 4, 2], 557602),
  ([11, 5, 5, 5, 1, 1, 1, 1, 1], 524863),
  ([11, 5, 5, 5, 2, 1, 1, 1], 524847),
  ([11, 5, 5, 5, 2, 2, 1], 524843),
  ([11, 5, 5, 5, 3, 1, 1], 590373),
  ([11, 5, 5, 5, 3, 2], 590370),
  ([11, 5, 5, 5, 4, 1], 557601),
  ([11, 5, 5, 5, 5], 34603552),
  ([11, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 557047),
  ([11, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 540663),
  ([11, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 532471),
  ([11, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 530423),
  ([11, 6, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 529911),
  ([11, 6, 2, 2, 2, 2, 2, 1, 1, 1, 1], 529847),
  ([11, 6, 2, 2, 2, 2, 2, 2, 1, 1], 529837),
  ([11, 6, 2, 2, 2, 2, 2, 2, 2], 529834),
  ([11, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 540407),
  ([11, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 528375),
  ([11, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1], 527351),
  ([11, 6, 3, 2, 2, 2, 1, 1, 1, 1, 1], 527287),
  ([11, 6, 3, 2, 2, 2, 2, 1, 1, 1], 527277),
  ([11, 6, 3, 2, 2, 2, 2, 2, 1], 527274),
  ([11, 6, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 528119),
  ([11, 6, 3, 3, 2, 1, 1, 1, 1, 1, 1], 526839),
  ([11, 6, 3, 3, 2, 2, 1, 1, 1, 1], 526775),
  ([11, 6, 3, 3, 2, 2, 2, 1, 1], 526765),
  ([11, 6, 3, 3, 2, 2, 2, 2], 526762),
  ([11, 6, 3, 3, 3, 1, 1, 1, 1, 1], 526711),
  ([11, 6, 3, 3, 3, 2, 1, 1, 1], 526679),
  ([11, 6, 3, 3, 3, 2, 2, 1], 526675),
  ([11, 6, 3, 3, 3, 3, 1, 1], 526669),
  ([11, 6, 3, 3, 3, 3, 2], 526666),
  ([11, 6, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 539895),
  ([11, 6, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1], 526327),
  ([11, 6, 4, 2, 2, 1, 1, 1, 1, 1, 1], 525815),
  ([11, 6, 4, 2, 2, 2, 1, 1, 1, 1], 525751),
  ([11, 6, 4, 2, 2, 2, 2, 1, 1], 525741),
  ([11, 6, 4, 2, 2, 2, 2, 2], 525738),
  ([11, 6, 4, 3, 1, 1, 1, 1, 1, 1, 1], 526071),
  ([11, 6, 4, 3, 2, 1, 1, 1, 1, 1], 525687),
  ([11, 6, 4, 3, 2, 2, 1, 1, 1], 525655),
  ([11, 6, 4, 3, 2, 2, 2, 1], 525651),
  ([11, 6, 4, 3, 3, 1, 1, 1, 1], 525975),
  ([11, 6, 4, 3, 3, 2, 1, 1], 525645),
  ([11, 6, 4, 3, 3, 2, 2], 525642),
  ([11, 6, 4, 3, 3, 3, 1], 557385),
  ([11, 6, 4, 4, 1, 1, 1, 1, 1, 1], 525559),
  ([11, 6, 4, 4, 2, 1, 1, 1, 1], 525495),
  ([11, 6, 4, 4, 2, 2, 1, 1], 525485),
  ([11, 6, 4, 4, 2, 2, 2], 525482),
  ([11, 6, 4, 4, 3, 1, 1, 1], 525463),
  ([11, 6, 4, 4, 3, 2, 1], 525459),
  ([11, 6, 4, 4, 3, 3], 557384),
  ([11, 6, 4, 4, 4, 1, 1], 525453),
  ([11, 6, 4, 4, 4, 2], 525450),
  ([11, 6, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1], 536831),
  ([11, 6, 5, 2, 1, 1, 1, 1, 1, 1, 1], 524799),
  ([11, 6, 5, 2, 2, 1, 1, 1, 1, 1], 524735),
  ([11, 6, 5, 2, 2, 2, 1, 1, 1], 524719),
  ([11, 6, 5, 2, 2, 2, 2, 1], 524715),
  ([11, 6, 5, 3, 1, 1, 1, 1, 1, 1], 524671),
  ([11, 6, 5, 3, 2, 1, 1, 1, 1], 524639),
  ([11, 6, 5, 3, 2, 2, 1, 1], 524635),
  ([11, 6, 5, 3, 2, 2, 2], 524970),
  ([11, 6, 5, 3, 3, 1, 1, 1], 524623),
  ([11, 6, 5, 3, 3, 2, 1], 524619),
  ([11, 6, 5, 3, 3, 3], 590152),
  ([11, 6, 5, 4, 1, 1, 1, 1, 1], 524607),
  ([11, 6, 5, 4, 2, 1, 1, 1], 524591),
  ([11, 6, 5, 4, 2, 2, 1], 524587),
  ([11, 6, 5, 4, 3, 1, 1], 524877),
  ([11, 6, 5, 4, 3, 2], 524874),
  ([11, 6, 5, 4, 4, 1], 557329),
  ([11, 6, 5, 5, 1, 1, 1, 1], 524575)
]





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


/-- Certificate rows 4500..4999. -/
def data09 : List Row := [
  ([11, 6, 5, 5, 2, 1, 1], 524571),
  ([11, 6, 5, 5, 2, 2], 524842),
  ([11, 6, 5, 5, 3, 1], 590097),
  ([11, 6, 5, 5, 4], 557328),
  ([11, 6, 6, 1, 1, 1, 1, 1, 1, 1, 1], 536823),
  ([11, 6, 6, 2, 1, 1, 1, 1, 1, 1], 524791),
  ([11, 6, 6, 2, 2, 1, 1, 1, 1], 524727),
  ([11, 6, 6, 2, 2, 2, 1, 1], 524717),
  ([11, 6, 6, 2, 2, 2, 2], 524714),
  ([11, 6, 6, 3, 1, 1, 1, 1, 1], 524663),
  ([11, 6, 6, 3, 2, 1, 1, 1], 524631),
  ([11, 6, 6, 3, 2, 2, 1], 524627),
  ([11, 6, 6, 3, 3, 1, 1], 524621),
  ([11, 6, 6, 3, 3, 2], 524618),
  ([11, 6, 6, 4, 1, 1, 1, 1], 524599),
  ([11, 6, 6, 4, 2, 1, 1], 524589),
  ([11, 6, 6, 4, 2, 2], 524586),
  ([11, 6, 6, 4, 3, 1], 557321),
  ([11, 6, 6, 4, 4], 557320),
  ([11, 6, 6, 5, 1, 1, 1], 524559),
  ([11, 6, 6, 5, 2, 1], 524555),
  ([11, 6, 6, 5, 3], 590088),
  ([11, 6, 6, 6, 1, 1], 524557),
  ([11, 6, 6, 6, 2], 524554),
  ([11, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 557031),
  ([11, 7, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 540647),
  ([11, 7, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 532455),
  ([11, 7, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 530407),
  ([11, 7, 2, 2, 2, 2, 1, 1, 1, 1, 1], 529895),
  ([11, 7, 2, 2, 2, 2, 2, 1, 1, 1], 529831),
  ([11, 7, 2, 2, 2, 2, 2, 2, 1], 529827),
  ([11, 7, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 540391),
  ([11, 7, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 528359),
  ([11, 7, 3, 2, 2, 1, 1, 1, 1, 1, 1], 527335),
  ([11, 7, 3, 2, 2, 2, 1, 1, 1, 1], 527271),
  ([11, 7, 3, 2, 2, 2, 2, 1, 1], 527267),
  ([11, 7, 3, 2, 2, 2, 2, 2], 529746),
  ([11, 7, 3, 3, 1, 1, 1, 1, 1, 1, 1], 528103),
  ([11, 7, 3, 3, 2, 1, 1, 1, 1, 1], 526823),
  ([11, 7, 3, 3, 2, 2, 1, 1, 1], 526759),
  ([11, 7, 3, 3, 2, 2, 2, 1], 526755),
  ([11, 7, 3, 3, 3, 1, 1, 1, 1], 526695),
  ([11, 7, 3, 3, 3, 2, 1, 1], 526677),
  ([11, 7, 3, 3, 3, 2, 2], 526674),
  ([11, 7, 3, 3, 3, 3, 1], 526665),
  ([11, 7, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1], 539879),
  ([11, 7, 4, 2, 1, 1, 1, 1, 1, 1, 1], 526311),
  ([11, 7, 4, 2, 2, 1, 1, 1, 1, 1], 525799),
  ([11, 7, 4, 2, 2, 2, 1, 1, 1], 525735),
  ([11, 7, 4, 2, 2, 2, 2, 1], 525731),
  ([11, 7, 4, 3, 1, 1, 1, 1, 1, 1], 526055),
  ([11, 7, 4, 3, 2, 1, 1, 1, 1], 525671),
  ([11, 7, 4, 3, 2, 2, 1, 1], 525653),
  ([11, 7, 4, 3, 2, 2, 2], 525650),
  ([11, 7, 4, 3, 3, 1, 1, 1], 525973),
  ([11, 7, 4, 3, 3, 2, 1], 525641),
  ([11, 7, 4, 3, 3, 3], 559424),
  ([11, 7, 4, 4, 1, 1, 1, 1, 1], 525543),
  ([11, 7, 4, 4, 2, 1, 1, 1], 525479),
  ([11, 7, 4, 4, 2, 2, 1], 525475),
  ([11, 7, 4, 4, 3, 1, 1], 525461),
  ([11, 7, 4, 4, 3, 2], 525458),
  ([11, 7, 4, 4, 4, 1], 525449),
  ([11, 7, 5, 1, 1, 1, 1, 1, 1, 1, 1], 532735),
  ([11, 7, 5, 2, 1, 1, 1, 1, 1, 1], 525287),
  ([11, 7, 5, 2, 2, 1, 1, 1, 1], 525223),
  ([11, 7, 5, 2, 2, 2, 1, 1], 525219),
  ([11, 7, 5, 2, 2, 2, 2], 529490),
  ([11, 7, 5, 3, 1, 1, 1, 1, 1], 525031),
  ([11, 7, 5, 3, 2, 1, 1, 1], 524967),
  ([11, 7, 5, 3, 2, 2, 1], 524963),
  ([11, 7, 5, 3, 3, 1, 1], 524949),
  ([11, 7, 5, 3, 3, 2], 524946),
  ([11, 7, 5, 4, 1, 1, 1, 1], 524903),
  ([11, 7, 5, 4, 2, 1, 1], 524885),
  ([11, 7, 5, 4, 2, 2], 524882),
  ([11, 7, 5, 4, 3, 1], 524873),
  ([11, 7, 5, 4, 4], 557576),
  ([11, 7, 5, 5, 1, 1, 1], 524815),
  ([11, 7, 5, 5, 2, 1], 524811),
  ([11, 7, 5, 5, 3], 590344),
  ([11, 7, 6, 1, 1, 1, 1, 1, 1, 1], 532727),
  ([11, 7, 6, 2, 1, 1, 1, 1, 1], 524775),
  ([11, 7, 6, 2, 2, 1, 1, 1], 524711),
  ([11, 7, 6, 2, 2, 2, 1], 524707),
  ([11, 7, 6, 3, 1, 1, 1, 1], 524647),
  ([11, 7, 6, 3, 2, 1, 1], 524629),
  ([11, 7, 6, 3, 2, 2], 524626),
  ([11, 7, 6, 3, 3, 1], 524617),
  ([11, 7, 6, 4, 1, 1, 1], 524583),
  ([11, 7, 6, 4, 2, 1], 524579),
  ([11, 7, 6, 4, 3], 557376),
  ([11, 7, 6, 5, 1, 1], 524565),
  ([11, 7, 6, 5, 2], 524562),
  ([11, 7, 6, 6, 1], 524553),
  ([11, 7, 7, 1, 1, 1, 1, 1, 1], 532711),
  ([11, 7, 7, 2, 1, 1, 1, 1], 528487),
  ([11, 7, 7, 2, 2, 1, 1], 528469),
  ([11, 7, 7, 2, 2, 2], 528466),
  ([11, 7, 7, 3, 1, 1, 1], 526375),
  ([11, 7, 7, 3, 2, 1], 526371),
  ([11, 7, 7, 3, 3], 591904),
  ([11, 7, 7, 4, 1, 1], 525333),
  ([11, 7, 7, 4, 2], 525330),
  ([11, 7, 7, 5, 1], 524809),
  ([11, 7, 7, 6], 8454160),
  ([11, 8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 556999),
  ([11, 8, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 540615),
  ([11, 8, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 532423),
  ([11, 8, 2, 2, 2, 1, 1, 1, 1, 1, 1], 530375),
  ([11, 8, 2, 2, 2, 2, 1, 1, 1, 1], 529863),
  ([11, 8, 2, 2, 2, 2, 2, 1, 1], 529829),
  ([11, 8, 2, 2, 2, 2, 2, 2], 529826),
  ([11, 8, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1], 540359),
  ([11, 8, 3, 2, 1, 1, 1, 1, 1, 1, 1], 528327),
  ([11, 8, 3, 2, 2, 1, 1, 1, 1, 1], 527303),
  ([11, 8, 3, 2, 2, 2, 1, 1, 1], 527269),
  ([11, 8, 3, 2, 2, 2, 2, 1], 527266),
  ([11, 8, 3, 3, 1, 1, 1, 1, 1, 1], 528071),
  ([11, 8, 3, 3, 2, 1, 1, 1, 1], 526791),
  ([11, 8, 3, 3, 2, 2, 1, 1], 526757),
  ([11, 8, 3, 3, 2, 2, 2], 526754),
  ([11, 8, 3, 3, 3, 1, 1, 1], 526663),
  ([11, 8, 3, 3, 3, 2, 1], 526659),
  ([11, 8, 3, 3, 3, 3], 526664),
  ([11, 8, 4, 1, 1, 1, 1, 1, 1, 1, 1], 539847),
  ([11, 8, 4, 2, 1, 1, 1, 1, 1, 1], 526279),
  ([11, 8, 4, 2, 2, 1, 1, 1, 1], 525767),
  ([11, 8, 4, 2, 2, 2, 1, 1], 525733),
  ([11, 8, 4, 2, 2, 2, 2], 525730),
  ([11, 8, 4, 3, 1, 1, 1, 1, 1], 526023),
  ([11, 8, 4, 3, 2, 1, 1, 1], 525639),
  ([11, 8, 4, 3, 2, 2, 1], 525635),
  ([11, 8, 4, 3, 3, 1, 1], 525969),
  ([11, 8, 4, 3, 3, 2], 525640),
  ([11, 8, 4, 4, 1, 1, 1, 1], 525511),
  ([11, 8, 4, 4, 2, 1, 1], 525477),
  ([11, 8, 4, 4, 2, 2], 525474),
  ([11, 8, 4, 4, 3, 1], 525457),
  ([11, 8, 4, 4, 4], 525448),
  ([11, 8, 5, 1, 1, 1, 1, 1, 1, 1], 524543),
  ([11, 8, 5, 2, 1, 1, 1, 1, 1], 524479),
  ([11, 8, 5, 2, 2, 1, 1, 1], 524463),
  ([11, 8, 5, 2, 2, 2, 1], 524459),
  ([11, 8, 5, 3, 1, 1, 1, 1], 524447),
  ([11, 8, 5, 3, 2, 1, 1], 524443),
  ([11, 8, 5, 3, 2, 2], 524962),
  ([11, 8, 5, 3, 3, 1], 524945),
  ([11, 8, 5, 4, 1, 1, 1], 524431),
  ([11, 8, 5, 4, 2, 1], 524427),
  ([11, 8, 5, 4, 3], 524872),
  ([11, 8, 5, 5, 1, 1], 524837),
  ([11, 8, 5, 5, 2], 524834),
  ([11, 8, 6, 1, 1, 1, 1, 1, 1], 524535),
  ([11, 8, 6, 2, 1, 1, 1, 1], 524471),
  ([11, 8, 6, 2, 2, 1, 1], 524461),
  ([11, 8, 6, 2, 2, 2], 524458),
  ([11, 8, 6, 3, 1, 1, 1], 524439),
  ([11, 8, 6, 3, 2, 1], 524435),
  ([11, 8, 6, 3, 3], 524616),
  ([11, 8, 6, 4, 1, 1], 524429),
  ([11, 8, 6, 4, 2], 524426),
  ([11, 8, 6, 5, 1], 524561),
  ([11, 8, 6, 6], 524552),
  ([11, 8, 7, 1, 1, 1, 1, 1], 524519),
  ([11, 8, 7, 2, 1, 1, 1], 524455),
  ([11, 8, 7, 2, 2, 1], 524451),
  ([11, 8, 7, 3, 1, 1], 524437),
  ([11, 8, 7, 3, 2], 524434),
  ([11, 8, 7, 4, 1], 524425),
  ([11, 8, 7, 5], 524808),
  ([11, 8, 8, 1, 1, 1, 1], 524487),
  ([11, 8, 8, 2, 1, 1], 524453),
  ([11, 8, 8, 2, 2], 524450),
  ([11, 8, 8, 3, 1], 524433),
  ([11, 8, 8, 4], 524424),
  ([11, 9, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 556935),
  ([11, 9, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 540551),
  ([11, 9, 2, 2, 1, 1, 1, 1, 1, 1, 1], 532359),
  ([11, 9, 2, 2, 2, 1, 1, 1, 1, 1], 530311),
  ([11, 9, 2, 2, 2, 2, 1, 1, 1], 529799),
  ([11, 9, 2, 2, 2, 2, 2, 1], 529795),
  ([11, 9, 3, 1, 1, 1, 1, 1, 1, 1, 1], 540295),
  ([11, 9, 3, 2, 1, 1, 1, 1, 1, 1], 528263),
  ([11, 9, 3, 2, 2, 1, 1, 1, 1], 527239),
  ([11, 9, 3, 2, 2, 2, 1, 1], 527235),
  ([11, 9, 3, 2, 2, 2, 2], 529730),
  ([11, 9, 3, 3, 1, 1, 1, 1, 1], 528007),
  ([11, 9, 3, 3, 2, 1, 1, 1], 526727),
  ([11, 9, 3, 3, 2, 2, 1], 526723),
  ([11, 9, 3, 3, 3, 1, 1], 526661),
  ([11, 9, 3, 3, 3, 2], 526658),
  ([11, 9, 4, 1, 1, 1, 1, 1, 1, 1], 539783),
  ([11, 9, 4, 2, 1, 1, 1, 1, 1], 526215),
  ([11, 9, 4, 2, 2, 1, 1, 1], 525703),
  ([11, 9, 4, 2, 2, 2, 1], 525699),
  ([11, 9, 4, 3, 1, 1, 1, 1], 525959),
  ([11, 9, 4, 3, 2, 1, 1], 525637),
  ([11, 9, 4, 3, 2, 2], 525634),
  ([11, 9, 4, 3, 3, 1], 525968),
  ([11, 9, 4, 4, 1, 1, 1], 525447),
  ([11, 9, 4, 4, 2, 1], 525443),
  ([11, 9, 4, 4, 3], 525456),
  ([11, 9, 5, 1, 1, 1, 1, 1, 1], 524415),
  ([11, 9, 5, 2, 1, 1, 1, 1], 524383),
  ([11, 9, 5, 2, 2, 1, 1], 524379),
  ([11, 9, 5, 2, 2, 2], 529474),
  ([11, 9, 5, 3, 1, 1, 1], 524367),
  ([11, 9, 5, 3, 2, 1], 524363),
  ([11, 9, 5, 3, 3], 524944),
  ([11, 9, 5, 4, 1, 1], 524869),
  ([11, 9, 5, 4, 2], 524866),
  ([11, 9, 5, 5, 1], 524833),
  ([11, 9, 6, 1, 1, 1, 1, 1], 524407),
  ([11, 9, 6, 2, 1, 1, 1], 524375),
  ([11, 9, 6, 2, 2, 1], 524371),
  ([11, 9, 6, 3, 1, 1], 524365),
  ([11, 9, 6, 3, 2], 524362),
  ([11, 9, 6, 4, 1], 524577),
  ([11, 9, 6, 5], 524560),
  ([11, 9, 7, 1, 1, 1, 1], 524391),
  ([11, 9, 7, 2, 1, 1], 524373),
  ([11, 9, 7, 2, 2], 524370),
  ([11, 9, 7, 3, 1], 524361),
  ([11, 9, 7, 4], 525328),
  ([11, 9, 8, 1, 1, 1], 524359),
  ([11, 9, 8, 2, 1], 524355),
  ([11, 9, 8, 3], 524360),
  ([11, 9, 9, 1, 1], 524357),
  ([11, 9, 9, 2], 524354),
  ([11, 10, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 556807),
  ([11, 10, 2, 1, 1, 1, 1, 1, 1, 1, 1], 540549),
  ([11, 10, 2, 2, 1, 1, 1, 1, 1, 1], 532357),
  ([11, 10, 2, 2, 2, 1, 1, 1, 1], 530309),
  ([11, 10, 2, 2, 2, 2, 1, 1], 529797),
  ([11, 10, 2, 2, 2, 2, 2], 529794),
  ([11, 10, 3, 1, 1, 1, 1, 1, 1, 1], 540293),
  ([11, 10, 3, 2, 1, 1, 1, 1, 1], 528261),
  ([11, 10, 3, 2, 2, 1, 1, 1], 527237),
  ([11, 10, 3, 2, 2, 2, 1], 527234),
  ([11, 10, 3, 3, 1, 1, 1, 1], 528005),
  ([11, 10, 3, 3, 2, 1, 1], 526725),
  ([11, 10, 3, 3, 2, 2], 526722),
  ([11, 10, 3, 3, 3, 1], 526657),
  ([11, 10, 4, 1, 1, 1, 1, 1, 1], 539781),
  ([11, 10, 4, 2, 1, 1, 1, 1], 526213),
  ([11, 10, 4, 2, 2, 1, 1], 525701),
  ([11, 10, 4, 2, 2, 2], 525698),
  ([11, 10, 4, 3, 1, 1, 1], 525957),
  ([11, 10, 4, 3, 2, 1], 525633),
  ([11, 10, 4, 3, 3], 526624),
  ([11, 10, 4, 4, 1, 1], 525445),
  ([11, 10, 4, 4, 2], 525442),
  ([11, 10, 5, 1, 1, 1, 1, 1], 524351),
  ([11, 10, 5, 2, 1, 1, 1], 524335),
  ([11, 10, 5, 2, 2, 1], 524331),
  ([11, 10, 5, 3, 1, 1], 524933),
  ([11, 10, 5, 3, 2], 524930),
  ([11, 10, 5, 4, 1], 524865),
  ([11, 10, 5, 5], 524832),
  ([11, 10, 6, 1, 1, 1, 1], 524343),
  ([11, 10, 6, 2, 1, 1], 524333),
  ([11, 10, 6, 2, 2], 524330),
  ([11, 10, 6, 3, 1], 524609),
  ([11, 10, 6, 4], 524576),
  ([11, 10, 7, 1, 1, 1], 524327),
  ([11, 10, 7, 2, 1], 524323),
  ([11, 10, 7, 3], 526368),
  ([11, 10, 8, 1, 1], 524325),
  ([11, 10, 8, 2], 524322),
  ([11, 10, 9, 1], 524321),
  ([11, 10, 10], 524320),
  ([11, 11, 1, 1, 1, 1, 1, 1, 1, 1, 1], 540423),
  ([11, 11, 2, 1, 1, 1, 1, 1, 1, 1], 532231),
  ([11, 11, 2, 2, 1, 1, 1, 1, 1], 530183),
  ([11, 11, 2, 2, 2, 1, 1, 1], 529671),
  ([11, 11, 2, 2, 2, 2, 1], 529667),
  ([11, 11, 3, 1, 1, 1, 1, 1, 1], 528135),
  ([11, 11, 3, 2, 1, 1, 1, 1], 527111),
  ([11, 11, 3, 2, 2, 1, 1], 527107),
  ([11, 11, 3, 2, 2, 2], 529728),
  ([11, 11, 3, 3, 1, 1, 1], 526599),
  ([11, 11, 3, 3, 2, 1], 526595),
  ([11, 11, 3, 3, 3], 526656),
  ([11, 11, 4, 1, 1, 1, 1, 1], 526087),
  ([11, 11, 4, 2, 1, 1, 1], 525575),
  ([11, 11, 4, 2, 2, 1], 525571),
  ([11, 11, 4, 3, 1, 1], 525953),
  ([11, 11, 4, 3, 2], 525632),
  ([11, 11, 4, 4, 1], 525441),
  ([11, 11, 5, 1, 1, 1, 1], 524319),
  ([11, 11, 5, 2, 1, 1], 524315),
  ([11, 11, 5, 2, 2], 529472),
  ([11, 11, 5, 3, 1], 524929),
  ([11, 11, 5, 4], 524864),
  ([11, 11, 6, 1, 1, 1], 524311),
  ([11, 11, 6, 2, 1], 524307),
  ([11, 11, 6, 3], 524608),
  ([11, 11, 7, 1, 1], 524309),
  ([11, 11, 7, 2], 524306),
  ([11, 11, 8, 1], 524305),
  ([11, 11, 9], 524304),
  ([12, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 524287),
  ([12, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 393215),
  ([12, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 360447),
  ([12, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 344063),
  ([12, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 335871),
  ([12, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 333823),
  ([12, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 333311),
  ([12, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 333247),
  ([12, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1], 333231),
  ([12, 2, 2, 2, 2, 2, 2, 2, 2, 2, 1], 333227),
  ([12, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 327679),
  ([12, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 311295),
  ([12, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 303103),
  ([12, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 301055),
  ([12, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 300543),
  ([12, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 300479),
  ([12, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1], 300463),
  ([12, 3, 2, 2, 2, 2, 2, 2, 2, 1, 1], 300459),
  ([12, 3, 2, 2, 2, 2, 2, 2, 2, 2], 300458),
  ([12, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 311039),
  ([12, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 299007),
  ([12, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 297983),
  ([12, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 297919),
  ([12, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1], 297903),
  ([12, 3, 3, 2, 2, 2, 2, 2, 1, 1, 1], 297899),
  ([12, 3, 3, 2, 2, 2, 2, 2, 2, 1], 297898),
  ([12, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 298751),
  ([12, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 297471),
  ([12, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1], 297407),
  ([12, 3, 3, 3, 2, 2, 2, 1, 1, 1, 1], 297391),
  ([12, 3, 3, 3, 2, 2, 2, 2, 1, 1], 297387),
  ([12, 3, 3, 3, 2, 2, 2, 2, 2], 297386),
  ([12, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1], 297343),
  ([12, 3, 3, 3, 3, 2, 1, 1, 1, 1, 1], 297311),
  ([12, 3, 3, 3, 3, 2, 2, 1, 1, 1], 297303),
  ([12, 3, 3, 3, 3, 2, 2, 2, 1], 297299),
  ([12, 3, 3, 3, 3, 3, 1, 1, 1, 1], 297295),
  ([12, 3, 3, 3, 3, 3, 2, 1, 1], 297291),
  ([12, 3, 3, 3, 3, 3, 2, 2], 297290),
  ([12, 3, 3, 3, 3, 3, 3, 1], 297289),
  ([12, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 294911),
  ([12, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 278527),
  ([12, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 270335),
  ([12, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 268287),
  ([12, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 267775),
  ([12, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 267711),
  ([12, 4, 2, 2, 2, 2, 2, 2, 1, 1, 1], 267695),
  ([12, 4, 2, 2, 2, 2, 2, 2, 2, 1], 267691),
  ([12, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 278271),
  ([12, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 266239),
  ([12, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 265215),
  ([12, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1], 265151),
  ([12, 4, 3, 2, 2, 2, 2, 1, 1, 1, 1], 265135),
  ([12, 4, 3, 2, 2, 2, 2, 2, 1, 1], 265131),
  ([12, 4, 3, 2, 2, 2, 2, 2, 2], 296362),
  ([12, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1], 265983),
  ([12, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1], 264703),
  ([12, 4, 3, 3, 2, 2, 1, 1, 1, 1, 1], 264639),
  ([12, 4, 3, 3, 2, 2, 2, 1, 1, 1], 264623),
  ([12, 4, 3, 3, 2, 2, 2, 2, 1], 264619),
  ([12, 4, 3, 3, 3, 1, 1, 1, 1, 1, 1], 264575),
  ([12, 4, 3, 3, 3, 2, 1, 1, 1, 1], 264543),
  ([12, 4, 3, 3, 3, 2, 2, 1, 1], 264539),
  ([12, 4, 3, 3, 3, 2, 2, 2], 296266),
  ([12, 4, 3, 3, 3, 3, 1, 1, 1], 264527),
  ([12, 4, 3, 3, 3, 3, 2, 1], 264523),
  ([12, 4, 3, 3, 3, 3, 3], 297288),
  ([12, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 277759),
  ([12, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 264191),
  ([12, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1], 263679),
  ([12, 4, 4, 2, 2, 2, 1, 1, 1, 1, 1], 263615),
  ([12, 4, 4, 2, 2, 2, 2, 1, 1, 1], 263599),
  ([12, 4, 4, 2, 2, 2, 2, 2, 1], 263595),
  ([12, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1], 263935),
  ([12, 4, 4, 3, 2, 1, 1, 1, 1, 1, 1], 263551),
  ([12, 4, 4, 3, 2, 2, 1, 1, 1, 1], 263519),
  ([12, 4, 4, 3, 2, 2, 2, 1, 1], 263515),
  ([12, 4, 4, 3, 2, 2, 2, 2], 296106),
  ([12, 4, 4, 3, 3, 1, 1, 1, 1, 1], 263839),
  ([12, 4, 4, 3, 3, 2, 1, 1, 1], 263503),
  ([12, 4, 4, 3, 3, 2, 2, 1], 263499),
  ([12, 4, 4, 3, 3, 3, 1, 1], 296085),
  ([12, 4, 4, 3, 3, 3, 2], 296082),
  ([12, 4, 4, 4, 1, 1, 1, 1, 1, 1, 1], 263423),
  ([12, 4, 4, 4, 2, 1, 1, 1, 1, 1], 263359),
  ([12, 4, 4, 4, 2, 2, 1, 1, 1], 263343),
  ([12, 4, 4, 4, 2, 2, 2, 1], 263339),
  ([12, 4, 4, 4, 3, 1, 1, 1, 1], 263327),
  ([12, 4, 4, 4, 3, 2, 1, 1], 263323),
  ([12, 4, 4, 4, 3, 2, 2], 296074),
  ([12, 4, 4, 4, 3, 3, 1], 296073),
  ([12, 4, 4, 4, 4, 1, 1, 1], 263311),
  ([12, 4, 4, 4, 4, 2, 1], 263307),
  ([12, 4, 4, 4, 4, 3], 296072),
  ([12, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 294903),
  ([12, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 278519),
  ([12, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 270327),
  ([12, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 268279),
  ([12, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 267767),
  ([12, 5, 2, 2, 2, 2, 2, 1, 1, 1, 1], 267703),
  ([12, 5, 2, 2, 2, 2, 2, 2, 1, 1], 267693),
  ([12, 5, 2, 2, 2, 2, 2, 2, 2], 267690),
  ([12, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 278263),
  ([12, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 266231),
  ([12, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1], 265207),
  ([12, 5, 3, 2, 2, 2, 1, 1, 1, 1, 1], 265143),
  ([12, 5, 3, 2, 2, 2, 2, 1, 1, 1], 265133),
  ([12, 5, 3, 2, 2, 2, 2, 2, 1], 265130),
  ([12, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 265975),
  ([12, 5, 3, 3, 2, 1, 1, 1, 1, 1, 1], 264695),
  ([12, 5, 3, 3, 2, 2, 1, 1, 1, 1], 264631),
  ([12, 5, 3, 3, 2, 2, 2, 1, 1], 264621),
  ([12, 5, 3, 3, 2, 2, 2, 2], 264618),
  ([12, 5, 3, 3, 3, 1, 1, 1, 1, 1], 264567),
  ([12, 5, 3, 3, 3, 2, 1, 1, 1], 264535),
  ([12, 5, 3, 3, 3, 2, 2, 1], 264531),
  ([12, 5, 3, 3, 3, 3, 1, 1], 264525),
  ([12, 5, 3, 3, 3, 3, 2], 264522),
  ([12, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 276735),
  ([12, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1], 263167),
  ([12, 5, 4, 2, 2, 1, 1, 1, 1, 1, 1], 263103),
  ([12, 5, 4, 2, 2, 2, 1, 1, 1, 1], 263087),
  ([12, 5, 4, 2, 2, 2, 2, 1, 1], 263083),
  ([12, 5, 4, 2, 2, 2, 2, 2], 263594),
  ([12, 5, 4, 3, 1, 1, 1, 1, 1, 1, 1], 262911),
  ([12, 5, 4, 3, 2, 1, 1, 1, 1, 1], 262847),
  ([12, 5, 4, 3, 2, 2, 1, 1, 1], 262831),
  ([12, 5, 4, 3, 2, 2, 2, 1], 262827),
  ([12, 5, 4, 3, 3, 1, 1, 1, 1], 262815),
  ([12, 5, 4, 3, 3, 2, 1, 1], 262811),
  ([12, 5, 4, 3, 3, 2, 2], 263498),
  ([12, 5, 4, 3, 3, 3, 1], 295497),
  ([12, 5, 4, 4, 1, 1, 1, 1, 1, 1], 262783),
  ([12, 5, 4, 4, 2, 1, 1, 1, 1], 262751),
  ([12, 5, 4, 4, 2, 2, 1, 1], 262747),
  ([12, 5, 4, 4, 2, 2, 2], 263338),
  ([12, 5, 4, 4, 3, 1, 1, 1], 262735),
  ([12, 5, 4, 4, 3, 2, 1], 262731),
  ([12, 5, 4, 4, 3, 3], 295496),
  ([12, 5, 4, 4, 4, 1, 1], 263309),
  ([12, 5, 4, 4, 4, 2], 263306),
  ([12, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1], 276727),
  ([12, 5, 5, 2, 1, 1, 1, 1, 1, 1, 1], 263159),
  ([12, 5, 5, 2, 2, 1, 1, 1, 1, 1], 263095),
  ([12, 5, 5, 2, 2, 2, 1, 1, 1], 263085),
  ([12, 5, 5, 2, 2, 2, 2, 1], 263082),
  ([12, 5, 5, 3, 1, 1, 1, 1, 1, 1], 262903),
  ([12, 5, 5, 3, 2, 1, 1, 1, 1], 262839),
  ([12, 5, 5, 3, 2, 2, 1, 1], 262829),
  ([12, 5, 5, 3, 2, 2, 2], 262826),
  ([12, 5, 5, 3, 3, 1, 1, 1], 262807),
  ([12, 5, 5, 3, 3, 2, 1], 262803),
  ([12, 5, 5, 3, 3, 3], 295568),
  ([12, 5, 5, 4, 1, 1, 1, 1, 1], 262719),
  ([12, 5, 5, 4, 2, 1, 1, 1], 262703),
  ([12, 5, 5, 4, 2, 2, 1], 262699),
  ([12, 5, 5, 4, 3, 1, 1], 262733),
  ([12, 5, 5, 4, 3, 2], 262730),
  ([12, 5, 5, 4, 4, 1], 34604161),
  ([12, 5, 5, 5, 1, 1, 1, 1], 262711),
  ([12, 5, 5, 5, 2, 1, 1], 262701),
  ([12, 5, 5, 5, 2, 2], 262698),
  ([12, 5, 5, 5, 3, 1], 295457),
  ([12, 5, 5, 5, 4], 34603584),
  ([12, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 294887),
  ([12, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 278503),
  ([12, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 270311),
  ([12, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 268263),
  ([12, 6, 2, 2, 2, 2, 1, 1, 1, 1, 1], 267751),
  ([12, 6, 2, 2, 2, 2, 2, 1, 1, 1], 267687),
  ([12, 6, 2, 2, 2, 2, 2, 2, 1], 267683),
  ([12, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 278247),
  ([12, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 266215),
  ([12, 6, 3, 2, 2, 1, 1, 1, 1, 1, 1], 265191),
  ([12, 6, 3, 2, 2, 2, 1, 1, 1, 1], 265127),
  ([12, 6, 3, 2, 2, 2, 2, 1, 1], 265123),
  ([12, 6, 3, 2, 2, 2, 2, 2], 267602),
  ([12, 6, 3, 3, 1, 1, 1, 1, 1, 1, 1], 265959),
  ([12, 6, 3, 3, 2, 1, 1, 1, 1, 1], 264679),
  ([12, 6, 3, 3, 2, 2, 1, 1, 1], 264615),
  ([12, 6, 3, 3, 2, 2, 2, 1], 264611),
  ([12, 6, 3, 3, 3, 1, 1, 1, 1], 264551),
  ([12, 6, 3, 3, 3, 2, 1, 1], 264533),
  ([12, 6, 3, 3, 3, 2, 2], 264530),
  ([12, 6, 3, 3, 3, 3, 1], 264521),
  ([12, 6, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1], 274687),
  ([12, 6, 4, 2, 1, 1, 1, 1, 1, 1, 1], 262655),
  ([12, 6, 4, 2, 2, 1, 1, 1, 1, 1], 262591),
  ([12, 6, 4, 2, 2, 2, 1, 1, 1], 262575),
  ([12, 6, 4, 2, 2, 2, 2, 1], 262571),
  ([12, 6, 4, 3, 1, 1, 1, 1, 1, 1], 262527),
  ([12, 6, 4, 3, 2, 1, 1, 1, 1], 262495),
  ([12, 6, 4, 3, 2, 2, 1, 1], 262491),
  ([12, 6, 4, 3, 2, 2, 2], 263506),
  ([12, 6, 4, 3, 3, 1, 1, 1], 262479),
  ([12, 6, 4, 3, 3, 2, 1], 262475),
  ([12, 6, 4, 3, 3, 3], 295240),
  ([12, 6, 4, 4, 1, 1, 1, 1, 1], 262463)
]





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


/-- Certificate rows 5000..5499. -/
def data10 : List Row := [
  ([12, 6, 4, 4, 2, 1, 1, 1], 262447),
  ([12, 6, 4, 4, 2, 2, 1], 262443),
  ([12, 6, 4, 4, 3, 1, 1], 263317),
  ([12, 6, 4, 4, 3, 2], 263314),
  ([12, 6, 4, 4, 4, 1], 263305),
  ([12, 6, 5, 1, 1, 1, 1, 1, 1, 1, 1], 274679),
  ([12, 6, 5, 2, 1, 1, 1, 1, 1, 1], 262647),
  ([12, 6, 5, 2, 2, 1, 1, 1, 1], 262583),
  ([12, 6, 5, 2, 2, 2, 1, 1], 262573),
  ([12, 6, 5, 2, 2, 2, 2], 262570),
  ([12, 6, 5, 3, 1, 1, 1, 1, 1], 262519),
  ([12, 6, 5, 3, 2, 1, 1, 1], 262487),
  ([12, 6, 5, 3, 2, 2, 1], 262483),
  ([12, 6, 5, 3, 3, 1, 1], 262477),
  ([12, 6, 5, 3, 3, 2], 262474),
  ([12, 6, 5, 4, 1, 1, 1, 1], 262431),
  ([12, 6, 5, 4, 2, 1, 1], 262427),
  ([12, 6, 5, 4, 2, 2], 262442),
  ([12, 6, 5, 4, 3, 1], 262729),
  ([12, 6, 5, 4, 4], 17302656),
  ([12, 6, 5, 5, 1, 1, 1], 262423),
  ([12, 6, 5, 5, 2, 1], 262419),
  ([12, 6, 5, 5, 3], 295184),
  ([12, 6, 6, 1, 1, 1, 1, 1, 1, 1], 274663),
  ([12, 6, 6, 2, 1, 1, 1, 1, 1], 262631),
  ([12, 6, 6, 2, 2, 1, 1, 1], 262567),
  ([12, 6, 6, 2, 2, 2, 1], 262563),
  ([12, 6, 6, 3, 1, 1, 1, 1], 262503),
  ([12, 6, 6, 3, 2, 1, 1], 262485),
  ([12, 6, 6, 3, 2, 2], 262482),
  ([12, 6, 6, 3, 3, 1], 262473),
  ([12, 6, 6, 4, 1, 1, 1], 262415),
  ([12, 6, 6, 4, 2, 1], 262411),
  ([12, 6, 6, 4, 3], 295176),
  ([12, 6, 6, 5, 1, 1], 262413),
  ([12, 6, 6, 5, 2], 262410),
  ([12, 6, 6, 6, 1], 262409),
  ([12, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 294855),
  ([12, 7, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 278471),
  ([12, 7, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 270279),
  ([12, 7, 2, 2, 2, 1, 1, 1, 1, 1, 1], 268231),
  ([12, 7, 2, 2, 2, 2, 1, 1, 1, 1], 267719),
  ([12, 7, 2, 2, 2, 2, 2, 1, 1], 267685),
  ([12, 7, 2, 2, 2, 2, 2, 2], 267682),
  ([12, 7, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1], 278215),
  ([12, 7, 3, 2, 1, 1, 1, 1, 1, 1, 1], 266183),
  ([12, 7, 3, 2, 2, 1, 1, 1, 1, 1], 265159),
  ([12, 7, 3, 2, 2, 2, 1, 1, 1], 265125),
  ([12, 7, 3, 2, 2, 2, 2, 1], 265122),
  ([12, 7, 3, 3, 1, 1, 1, 1, 1, 1], 265927),
  ([12, 7, 3, 3, 2, 1, 1, 1, 1], 264647),
  ([12, 7, 3, 3, 2, 2, 1, 1], 264613),
  ([12, 7, 3, 3, 2, 2, 2], 264610),
  ([12, 7, 3, 3, 3, 1, 1, 1], 264519),
  ([12, 7, 3, 3, 3, 2, 1], 264515),
  ([12, 7, 3, 3, 3, 3], 264520),
  ([12, 7, 4, 1, 1, 1, 1, 1, 1, 1, 1], 270591),
  ([12, 7, 4, 2, 1, 1, 1, 1, 1, 1], 264135),
  ([12, 7, 4, 2, 2, 1, 1, 1, 1], 263623),
  ([12, 7, 4, 2, 2, 2, 1, 1], 263589),
  ([12, 7, 4, 2, 2, 2, 2], 263586),
  ([12, 7, 4, 3, 1, 1, 1, 1, 1], 263879),
  ([12, 7, 4, 3, 2, 1, 1, 1], 263495),
  ([12, 7, 4, 3, 2, 2, 1], 263491),
  ([12, 7, 4, 3, 3, 1, 1], 263825),
  ([12, 7, 4, 3, 3, 2], 263496),
  ([12, 7, 4, 4, 1, 1, 1, 1], 263199),
  ([12, 7, 4, 4, 2, 1, 1], 263195),
  ([12, 7, 4, 4, 2, 2], 263330),
  ([12, 7, 4, 4, 3, 1], 263313),
  ([12, 7, 4, 4, 4], 263304),
  ([12, 7, 5, 1, 1, 1, 1, 1, 1, 1], 270583),
  ([12, 7, 5, 2, 1, 1, 1, 1, 1], 263111),
  ([12, 7, 5, 2, 2, 1, 1, 1], 263077),
  ([12, 7, 5, 2, 2, 2, 1], 263074),
  ([12, 7, 5, 3, 1, 1, 1, 1], 262855),
  ([12, 7, 5, 3, 2, 1, 1], 262821),
  ([12, 7, 5, 3, 2, 2], 262818),
  ([12, 7, 5, 3, 3, 1], 262801),
  ([12, 7, 5, 4, 1, 1, 1], 262671),
  ([12, 7, 5, 4, 2, 1], 262667),
  ([12, 7, 5, 4, 3], 262728),
  ([12, 7, 5, 5, 1, 1], 262669),
  ([12, 7, 5, 5, 2], 262666),
  ([12, 7, 6, 1, 1, 1, 1, 1, 1], 270567),
  ([12, 7, 6, 2, 1, 1, 1, 1], 262599),
  ([12, 7, 6, 2, 2, 1, 1], 262565),
  ([12, 7, 6, 2, 2, 2], 262562),
  ([12, 7, 6, 3, 1, 1, 1], 262471),
  ([12, 7, 6, 3, 2, 1], 262467),
  ([12, 7, 6, 3, 3], 262472),
  ([12, 7, 6, 4, 1, 1], 262437),
  ([12, 7, 6, 4, 2], 262434),
  ([12, 7, 6, 5, 1], 262417),
  ([12, 7, 6, 6], 262408),
  ([12, 7, 7, 1, 1, 1, 1, 1], 270535),
  ([12, 7, 7, 2, 1, 1, 1], 266311),
  ([12, 7, 7, 2, 2, 1], 266307),
  ([12, 7, 7, 3, 1, 1], 264229),
  ([12, 7, 7, 3, 2], 264226),
  ([12, 7, 7, 4, 1], 263185),
  ([12, 7, 7, 5], 262664),
  ([12, 8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 294791),
  ([12, 8, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 278407),
  ([12, 8, 2, 2, 1, 1, 1, 1, 1, 1, 1], 270215),
  ([12, 8, 2, 2, 2, 1, 1, 1, 1, 1], 268167),
  ([12, 8, 2, 2, 2, 2, 1, 1, 1], 267655),
  ([12, 8, 2, 2, 2, 2, 2, 1], 267651),
  ([12, 8, 3, 1, 1, 1, 1, 1, 1, 1, 1], 278151),
  ([12, 8, 3, 2, 1, 1, 1, 1, 1, 1], 266119),
  ([12, 8, 3, 2, 2, 1, 1, 1, 1], 265095),
  ([12, 8, 3, 2, 2, 2, 1, 1], 265091),
  ([12, 8, 3, 2, 2, 2, 2], 267586),
  ([12, 8, 3, 3, 1, 1, 1, 1, 1], 265863),
  ([12, 8, 3, 3, 2, 1, 1, 1], 264583),
  ([12, 8, 3, 3, 2, 2, 1], 264579),
  ([12, 8, 3, 3, 3, 1, 1], 264517),
  ([12, 8, 3, 3, 3, 2], 264514),
  ([12, 8, 4, 1, 1, 1, 1, 1, 1, 1], 262399),
  ([12, 8, 4, 2, 1, 1, 1, 1, 1], 262335),
  ([12, 8, 4, 2, 2, 1, 1, 1], 262319),
  ([12, 8, 4, 2, 2, 2, 1], 262315),
  ([12, 8, 4, 3, 1, 1, 1, 1], 262303),
  ([12, 8, 4, 3, 2, 1, 1], 262299),
  ([12, 8, 4, 3, 2, 2], 263490),
  ([12, 8, 4, 3, 3, 1], 263824),
  ([12, 8, 4, 4, 1, 1, 1], 262287),
  ([12, 8, 4, 4, 2, 1], 262283),
  ([12, 8, 4, 4, 3], 263312),
  ([12, 8, 5, 1, 1, 1, 1, 1, 1], 262391),
  ([12, 8, 5, 2, 1, 1, 1, 1], 262327),
  ([12, 8, 5, 2, 2, 1, 1], 262317),
  ([12, 8, 5, 2, 2, 2], 262314),
  ([12, 8, 5, 3, 1, 1, 1], 262295),
  ([12, 8, 5, 3, 2, 1], 262291),
  ([12, 8, 5, 3, 3], 262800),
  ([12, 8, 5, 4, 1, 1], 262285),
  ([12, 8, 5, 4, 2], 262282),
  ([12, 8, 5, 5, 1], 262689),
  ([12, 8, 6, 1, 1, 1, 1, 1], 262375),
  ([12, 8, 6, 2, 1, 1, 1], 262311),
  ([12, 8, 6, 2, 2, 1], 262307),
  ([12, 8, 6, 3, 1, 1], 262293),
  ([12, 8, 6, 3, 2], 262290),
  ([12, 8, 6, 4, 1], 262281),
  ([12, 8, 6, 5], 262416),
  ([12, 8, 7, 1, 1, 1, 1], 262343),
  ([12, 8, 7, 2, 1, 1], 262309),
  ([12, 8, 7, 2, 2], 262306),
  ([12, 8, 7, 3, 1], 262289),
  ([12, 8, 7, 4], 262280),
  ([12, 8, 8, 1, 1, 1], 262279),
  ([12, 8, 8, 2, 1], 262275),
  ([12, 8, 8, 3], 262288),
  ([12, 9, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 294663),
  ([12, 9, 2, 1, 1, 1, 1, 1, 1, 1, 1], 278405),
  ([12, 9, 2, 2, 1, 1, 1, 1, 1, 1], 270213),
  ([12, 9, 2, 2, 2, 1, 1, 1, 1], 268165),
  ([12, 9, 2, 2, 2, 2, 1, 1], 267653),
  ([12, 9, 2, 2, 2, 2, 2], 267650),
  ([12, 9, 3, 1, 1, 1, 1, 1, 1, 1], 278149),
  ([12, 9, 3, 2, 1, 1, 1, 1, 1], 266117),
  ([12, 9, 3, 2, 2, 1, 1, 1], 265093),
  ([12, 9, 3, 2, 2, 2, 1], 265090),
  ([12, 9, 3, 3, 1, 1, 1, 1], 265861),
  ([12, 9, 3, 3, 2, 1, 1], 264581),
  ([12, 9, 3, 3, 2, 2], 264578),
  ([12, 9, 3, 3, 3, 1], 264513),
  ([12, 9, 4, 1, 1, 1, 1, 1, 1], 262271),
  ([12, 9, 4, 2, 1, 1, 1, 1], 262239),
  ([12, 9, 4, 2, 2, 1, 1], 262235),
  ([12, 9, 4, 2, 2, 2], 263554),
  ([12, 9, 4, 3, 1, 1, 1], 262223),
  ([12, 9, 4, 3, 2, 1], 262219),
  ([12, 9, 4, 3, 3], 264480),
  ([12, 9, 4, 4, 1, 1], 263301),
  ([12, 9, 4, 4, 2], 263298),
  ([12, 9, 5, 1, 1, 1, 1, 1], 262263),
  ([12, 9, 5, 2, 1, 1, 1], 262231),
  ([12, 9, 5, 2, 2, 1], 262227),
  ([12, 9, 5, 3, 1, 1], 262221),
  ([12, 9, 5, 3, 2], 262218),
  ([12, 9, 5, 4, 1], 262721),
  ([12, 9, 5, 5], 262688),
  ([12, 9, 6, 1, 1, 1, 1], 262247),
  ([12, 9, 6, 2, 1, 1], 262229),
  ([12, 9, 6, 2, 2], 262226),
  ([12, 9, 6, 3, 1], 262217),
  ([12, 9, 6, 4], 262432),
  ([12, 9, 7, 1, 1, 1], 262215),
  ([12, 9, 7, 2, 1], 262211),
  ([12, 9, 7, 3], 262216),
  ([12, 9, 8, 1, 1], 262213),
  ([12, 9, 8, 2], 262210),
  ([12, 9, 9, 1], 262209),
  ([12, 10, 1, 1, 1, 1, 1, 1, 1, 1, 1], 278279),
  ([12, 10, 2, 1, 1, 1, 1, 1, 1, 1], 270087),
  ([12, 10, 2, 2, 1, 1, 1, 1, 1], 268039),
  ([12, 10, 2, 2, 2, 1, 1, 1], 267527),
  ([12, 10, 2, 2, 2, 2, 1], 267523),
  ([12, 10, 3, 1, 1, 1, 1, 1, 1], 265991),
  ([12, 10, 3, 2, 1, 1, 1, 1], 264967),
  ([12, 10, 3, 2, 2, 1, 1], 264963),
  ([12, 10, 3, 2, 2, 2], 267584),
  ([12, 10, 3, 3, 1, 1, 1], 264455),
  ([12, 10, 3, 3, 2, 1], 264451),
  ([12, 10, 3, 3, 3], 264512),
  ([12, 10, 4, 1, 1, 1, 1, 1], 262207),
  ([12, 10, 4, 2, 1, 1, 1], 262191),
  ([12, 10, 4, 2, 2, 1], 262187),
  ([12, 10, 4, 3, 1, 1], 263809),
  ([12, 10, 4, 3, 2], 263488),
  ([12, 10, 4, 4, 1], 263297),
  ([12, 10, 5, 1, 1, 1, 1], 262199),
  ([12, 10, 5, 2, 1, 1], 262189),
  ([12, 10, 5, 2, 2], 262186),
  ([12, 10, 5, 3, 1], 262785),
  ([12, 10, 5, 4], 262720),
  ([12, 10, 6, 1, 1, 1], 262183),
  ([12, 10, 6, 2, 1], 262179),
  ([12, 10, 6, 3], 262464),
  ([12, 10, 7, 1, 1], 262181),
  ([12, 10, 7, 2], 262178),
  ([12, 10, 8, 1], 262177),
  ([12, 10, 9], 262176),
  ([12, 11, 1, 1, 1, 1, 1, 1, 1, 1], 278023),
  ([12, 11, 2, 1, 1, 1, 1, 1, 1], 269831),
  ([12, 11, 2, 2, 1, 1, 1, 1], 267783),
  ([12, 11, 2, 2, 2, 1, 1], 267525),
  ([12, 11, 2, 2, 2, 2], 267522),
  ([12, 11, 3, 1, 1, 1, 1, 1], 265735),
  ([12, 11, 3, 2, 1, 1, 1], 264711),
  ([12, 11, 3, 2, 2, 1], 264707),
  ([12, 11, 3, 3, 1, 1], 264453),
  ([12, 11, 3, 3, 2], 264450),
  ([12, 11, 4, 1, 1, 1, 1], 262175),
  ([12, 11, 4, 2, 1, 1], 262171),
  ([12, 11, 4, 2, 2], 263426),
  ([12, 11, 4, 3, 1], 263808),
  ([12, 11, 4, 4], 263296),
  ([12, 11, 5, 1, 1, 1], 262167),
  ([12, 11, 5, 2, 1], 262163),
  ([12, 11, 5, 3], 262784),
  ([12, 11, 6, 1, 1], 262165),
  ([12, 11, 6, 2], 262162),
  ([12, 11, 7, 1], 262161),
  ([12, 11, 8], 262160),
  ([12, 12, 1, 1, 1, 1, 1, 1, 1], 277511),
  ([12, 12, 2, 1, 1, 1, 1, 1], 269319),
  ([12, 12, 2, 2, 1, 1, 1], 267271),
  ([12, 12, 2, 2, 2, 1], 267267),
  ([12, 12, 3, 1, 1, 1, 1], 265223),
  ([12, 12, 3, 2, 1, 1], 264709),
  ([12, 12, 3, 2, 2], 264706),
  ([12, 12, 3, 3, 1], 264449),
  ([12, 12, 4, 1, 1, 1], 262159),
  ([12, 12, 4, 2, 1], 262155),
  ([12, 12, 4, 3], 294920),
  ([12, 12, 5, 1, 1], 262157),
  ([12, 12, 5, 2], 262154),
  ([12, 12, 6, 1], 262153),
  ([12, 12, 7], 262152),
  ([13, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 262143),
  ([13, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 196607),
  ([13, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 180223),
  ([13, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 172031),
  ([13, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 169983),
  ([13, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 169471),
  ([13, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 169407),
  ([13, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1], 169391),
  ([13, 2, 2, 2, 2, 2, 2, 2, 2, 1, 1], 169387),
  ([13, 2, 2, 2, 2, 2, 2, 2, 2, 2], 169386),
  ([13, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 163839),
  ([13, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 147455),
  ([13, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 139263),
  ([13, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 137215),
  ([13, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 136703),
  ([13, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 136639),
  ([13, 3, 2, 2, 2, 2, 2, 2, 1, 1, 1], 136623),
  ([13, 3, 2, 2, 2, 2, 2, 2, 2, 1], 136619),
  ([13, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 147199),
  ([13, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 135167),
  ([13, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 134143),
  ([13, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1], 134079),
  ([13, 3, 3, 2, 2, 2, 2, 1, 1, 1, 1], 134063),
  ([13, 3, 3, 2, 2, 2, 2, 2, 1, 1], 134059),
  ([13, 3, 3, 2, 2, 2, 2, 2, 2], 166314),
  ([13, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1], 134911),
  ([13, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1], 133631),
  ([13, 3, 3, 3, 2, 2, 1, 1, 1, 1, 1], 133567),
  ([13, 3, 3, 3, 2, 2, 2, 1, 1, 1], 133551),
  ([13, 3, 3, 3, 2, 2, 2, 2, 1], 133547),
  ([13, 3, 3, 3, 3, 1, 1, 1, 1, 1, 1], 133503),
  ([13, 3, 3, 3, 3, 2, 1, 1, 1, 1], 133471),
  ([13, 3, 3, 3, 3, 2, 2, 1, 1], 133467),
  ([13, 3, 3, 3, 3, 2, 2, 2], 166218),
  ([13, 3, 3, 3, 3, 3, 1, 1, 1], 133455),
  ([13, 3, 3, 3, 3, 3, 2, 1], 133451),
  ([13, 3, 3, 3, 3, 3, 3], 150997320),
  ([13, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 163831),
  ([13, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 147447),
  ([13, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 139255),
  ([13, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 137207),
  ([13, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 136695),
  ([13, 4, 2, 2, 2, 2, 2, 1, 1, 1, 1], 136631),
  ([13, 4, 2, 2, 2, 2, 2, 2, 1, 1], 136621),
  ([13, 4, 2, 2, 2, 2, 2, 2, 2], 136618),
  ([13, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 146687),
  ([13, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 133119),
  ([13, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1], 132607),
  ([13, 4, 3, 2, 2, 2, 1, 1, 1, 1, 1], 132543),
  ([13, 4, 3, 2, 2, 2, 2, 1, 1, 1], 132527),
  ([13, 4, 3, 2, 2, 2, 2, 2, 1], 132523),
  ([13, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 132863),
  ([13, 4, 3, 3, 2, 1, 1, 1, 1, 1, 1], 132479),
  ([13, 4, 3, 3, 2, 2, 1, 1, 1, 1], 132447),
  ([13, 4, 3, 3, 2, 2, 2, 1, 1], 132443),
  ([13, 4, 3, 3, 2, 2, 2, 2], 133546),
  ([13, 4, 3, 3, 3, 1, 1, 1, 1, 1], 132767),
  ([13, 4, 3, 3, 3, 2, 1, 1, 1], 132431),
  ([13, 4, 3, 3, 3, 2, 2, 1], 132427),
  ([13, 4, 3, 3, 3, 3, 1, 1], 133453),
  ([13, 4, 3, 3, 3, 3, 2], 133450),
  ([13, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 146679),
  ([13, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1], 133111),
  ([13, 4, 4, 2, 2, 1, 1, 1, 1, 1, 1], 132599),
  ([13, 4, 4, 2, 2, 2, 1, 1, 1, 1], 132535),
  ([13, 4, 4, 2, 2, 2, 2, 1, 1], 132525),
  ([13, 4, 4, 2, 2, 2, 2, 2], 132522),
  ([13, 4, 4, 3, 1, 1, 1, 1, 1, 1, 1], 132351),
  ([13, 4, 4, 3, 2, 1, 1, 1, 1, 1], 132287),
  ([13, 4, 4, 3, 2, 2, 1, 1, 1], 132271),
  ([13, 4, 4, 3, 2, 2, 2, 1], 132267),
  ([13, 4, 4, 3, 3, 1, 1, 1, 1], 132255),
  ([13, 4, 4, 3, 3, 2, 1, 1], 132251),
  ([13, 4, 4, 3, 3, 2, 2], 132426),
  ([13, 4, 4, 3, 3, 3, 1], 71305537),
  ([13, 4, 4, 4, 1, 1, 1, 1, 1, 1], 132343),
  ([13, 4, 4, 4, 2, 1, 1, 1, 1], 132279),
  ([13, 4, 4, 4, 2, 2, 1, 1], 132269),
  ([13, 4, 4, 4, 2, 2, 2], 132266),
  ([13, 4, 4, 4, 3, 1, 1, 1], 132239),
  ([13, 4, 4, 4, 3, 2, 1], 132235),
  ([13, 4, 4, 4, 3, 3], 71305504),
  ([13, 4, 4, 4, 4, 1, 1], 132237),
  ([13, 4, 4, 4, 4, 2], 132234),
  ([13, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 163815),
  ([13, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 147431),
  ([13, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 139239),
  ([13, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 137191),
  ([13, 5, 2, 2, 2, 2, 1, 1, 1, 1, 1], 136679),
  ([13, 5, 2, 2, 2, 2, 2, 1, 1, 1], 136615),
  ([13, 5, 2, 2, 2, 2, 2, 2, 1], 136611),
  ([13, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 145663),
  ([13, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 132095),
  ([13, 5, 3, 2, 2, 1, 1, 1, 1, 1, 1], 132031),
  ([13, 5, 3, 2, 2, 2, 1, 1, 1, 1], 132015),
  ([13, 5, 3, 2, 2, 2, 2, 1, 1], 132011),
  ([13, 5, 3, 2, 2, 2, 2, 2], 136530),
  ([13, 5, 3, 3, 1, 1, 1, 1, 1, 1, 1], 131839),
  ([13, 5, 3, 3, 2, 1, 1, 1, 1, 1], 131775),
  ([13, 5, 3, 3, 2, 2, 1, 1, 1], 131759),
  ([13, 5, 3, 3, 2, 2, 2, 1], 131755),
  ([13, 5, 3, 3, 3, 1, 1, 1, 1], 131743),
  ([13, 5, 3, 3, 3, 2, 1, 1], 131739),
  ([13, 5, 3, 3, 3, 2, 2], 133458),
  ([13, 5, 3, 3, 3, 3, 1], 133449),
  ([13, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1], 145655),
  ([13, 5, 4, 2, 1, 1, 1, 1, 1, 1, 1], 132087),
  ([13, 5, 4, 2, 2, 1, 1, 1, 1, 1], 132023),
  ([13, 5, 4, 2, 2, 2, 1, 1, 1], 132013),
  ([13, 5, 4, 2, 2, 2, 2, 1], 132010),
  ([13, 5, 4, 3, 1, 1, 1, 1, 1, 1], 131711),
  ([13, 5, 4, 3, 2, 1, 1, 1, 1], 131679),
  ([13, 5, 4, 3, 2, 2, 1, 1], 131675),
  ([13, 5, 4, 3, 2, 2, 2], 131754),
  ([13, 5, 4, 3, 3, 1, 1, 1], 131663),
  ([13, 5, 4, 3, 3, 2, 1], 131659),
  ([13, 5, 4, 3, 3, 3], 35653952),
  ([13, 5, 4, 4, 1, 1, 1, 1, 1], 131703),
  ([13, 5, 4, 4, 2, 1, 1, 1], 131671),
  ([13, 5, 4, 4, 2, 2, 1], 131667),
  ([13, 5, 4, 4, 3, 1, 1], 131661),
  ([13, 5, 4, 4, 3, 2], 131658),
  ([13, 5, 4, 4, 4, 1], 132233),
  ([13, 5, 5, 1, 1, 1, 1, 1, 1, 1, 1], 145639),
  ([13, 5, 5, 2, 1, 1, 1, 1, 1, 1], 132071),
  ([13, 5, 5, 2, 2, 1, 1, 1, 1], 132007),
  ([13, 5, 5, 2, 2, 2, 1, 1], 132003),
  ([13, 5, 5, 2, 2, 2, 2], 136274),
  ([13, 5, 5, 3, 1, 1, 1, 1, 1], 131647),
  ([13, 5, 5, 3, 2, 1, 1, 1], 131631),
  ([13, 5, 5, 3, 2, 2, 1], 131627),
  ([13, 5, 5, 3, 3, 1, 1], 131733),
  ([13, 5, 5, 3, 3, 2], 131730),
  ([13, 5, 5, 4, 1, 1, 1, 1], 131639),
  ([13, 5, 5, 4, 2, 1, 1], 131629),
  ([13, 5, 5, 4, 2, 2], 131626),
  ([13, 5, 5, 4, 3, 1], 131657),
  ([13, 5, 5, 4, 4], 34604160),
  ([13, 5, 5, 5, 1, 1, 1], 131623),
  ([13, 5, 5, 5, 2, 1], 131619),
  ([13, 5, 5, 5, 3], 34603648),
  ([13, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 163783),
  ([13, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 147399),
  ([13, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 139207),
  ([13, 6, 2, 2, 2, 1, 1, 1, 1, 1, 1], 137159),
  ([13, 6, 2, 2, 2, 2, 1, 1, 1, 1], 136647),
  ([13, 6, 2, 2, 2, 2, 2, 1, 1], 136613),
  ([13, 6, 2, 2, 2, 2, 2, 2], 136610),
  ([13, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1], 143615),
  ([13, 6, 3, 2, 1, 1, 1, 1, 1, 1, 1], 131583),
  ([13, 6, 3, 2, 2, 1, 1, 1, 1, 1], 131519),
  ([13, 6, 3, 2, 2, 2, 1, 1, 1], 131503),
  ([13, 6, 3, 2, 2, 2, 2, 1], 131499),
  ([13, 6, 3, 3, 1, 1, 1, 1, 1, 1], 131455),
  ([13, 6, 3, 3, 2, 1, 1, 1, 1], 131423),
  ([13, 6, 3, 3, 2, 2, 1, 1], 131419),
  ([13, 6, 3, 3, 2, 2, 2], 133538),
  ([13, 6, 3, 3, 3, 1, 1, 1], 131407),
  ([13, 6, 3, 3, 3, 2, 1], 131403),
  ([13, 6, 3, 3, 3, 3], 133448),
  ([13, 6, 4, 1, 1, 1, 1, 1, 1, 1, 1], 143607),
  ([13, 6, 4, 2, 1, 1, 1, 1, 1, 1], 131575),
  ([13, 6, 4, 2, 2, 1, 1, 1, 1], 131511),
  ([13, 6, 4, 2, 2, 2, 1, 1], 131501),
  ([13, 6, 4, 2, 2, 2, 2], 131498),
  ([13, 6, 4, 3, 1, 1, 1, 1, 1], 131391),
  ([13, 6, 4, 3, 2, 1, 1, 1], 131375),
  ([13, 6, 4, 3, 2, 2, 1], 131371),
  ([13, 6, 4, 3, 3, 1, 1], 131405),
  ([13, 6, 4, 3, 3, 2], 131402),
  ([13, 6, 4, 4, 1, 1, 1, 1], 131383),
  ([13, 6, 4, 4, 2, 1, 1], 131373),
  ([13, 6, 4, 4, 2, 2], 131370),
  ([13, 6, 4, 4, 3, 1], 132241),
  ([13, 6, 4, 4, 4], 132232),
  ([13, 6, 5, 1, 1, 1, 1, 1, 1, 1], 143591),
  ([13, 6, 5, 2, 1, 1, 1, 1, 1], 131559),
  ([13, 6, 5, 2, 2, 1, 1, 1], 131495),
  ([13, 6, 5, 2, 2, 2, 1], 131491),
  ([13, 6, 5, 3, 1, 1, 1, 1], 131359),
  ([13, 6, 5, 3, 2, 1, 1], 131355),
  ([13, 6, 5, 3, 2, 2], 131410),
  ([13, 6, 5, 3, 3, 1], 131401),
  ([13, 6, 5, 4, 1, 1, 1], 131351),
  ([13, 6, 5, 4, 2, 1], 131347),
  ([13, 6, 5, 4, 3], 131656),
  ([13, 6, 5, 5, 1, 1], 131349),
  ([13, 6, 5, 5, 2], 131346),
  ([13, 6, 6, 1, 1, 1, 1, 1, 1], 143559),
  ([13, 6, 6, 2, 1, 1, 1, 1], 131527),
  ([13, 6, 6, 2, 2, 1, 1], 131493),
  ([13, 6, 6, 2, 2, 2], 131490),
  ([13, 6, 6, 3, 1, 1, 1], 131343),
  ([13, 6, 6, 3, 2, 1], 131339),
  ([13, 6, 6, 3, 3], 131400),
  ([13, 6, 6, 4, 1, 1], 131341),
  ([13, 6, 6, 4, 2], 131338),
  ([13, 6, 6, 5, 1], 131337),
  ([13, 6, 6, 6], 131336),
  ([13, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 163719),
  ([13, 7, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 147335),
  ([13, 7, 2, 2, 1, 1, 1, 1, 1, 1, 1], 139143),
  ([13, 7, 2, 2, 2, 1, 1, 1, 1, 1], 137095),
  ([13, 7, 2, 2, 2, 2, 1, 1, 1], 136583),
  ([13, 7, 2, 2, 2, 2, 2, 1], 136579),
  ([13, 7, 3, 1, 1, 1, 1, 1, 1, 1, 1], 139519),
  ([13, 7, 3, 2, 1, 1, 1, 1, 1, 1], 135047),
  ([13, 7, 3, 2, 2, 1, 1, 1, 1], 134023),
  ([13, 7, 3, 2, 2, 2, 1, 1], 134019),
  ([13, 7, 3, 2, 2, 2, 2], 136514),
  ([13, 7, 3, 3, 1, 1, 1, 1, 1], 133183),
  ([13, 7, 3, 3, 2, 1, 1, 1], 133167),
  ([13, 7, 3, 3, 2, 2, 1], 133163),
  ([13, 7, 3, 3, 3, 1, 1], 133445),
  ([13, 7, 3, 3, 3, 2], 133442),
  ([13, 7, 4, 1, 1, 1, 1, 1, 1, 1], 139511),
  ([13, 7, 4, 2, 1, 1, 1, 1, 1], 132999),
  ([13, 7, 4, 2, 2, 1, 1, 1], 132487),
  ([13, 7, 4, 2, 2, 2, 1], 132483),
  ([13, 7, 4, 3, 1, 1, 1, 1], 132127),
  ([13, 7, 4, 3, 2, 1, 1], 132123),
  ([13, 7, 4, 3, 2, 2], 132418),
  ([13, 7, 4, 3, 3, 1], 132752),
  ([13, 7, 4, 4, 1, 1, 1], 132119),
  ([13, 7, 4, 4, 2, 1], 132115),
  ([13, 7, 4, 4, 3], 132240),
  ([13, 7, 5, 1, 1, 1, 1, 1, 1], 139495),
  ([13, 7, 5, 2, 1, 1, 1, 1], 131975),
  ([13, 7, 5, 2, 2, 1, 1], 131971),
  ([13, 7, 5, 2, 2, 2], 135250),
  ([13, 7, 5, 3, 1, 1, 1], 131599),
  ([13, 7, 5, 3, 2, 1], 131595),
  ([13, 7, 5, 3, 3], 131728),
  ([13, 7, 5, 4, 1, 1], 131597),
  ([13, 7, 5, 4, 2], 131594),
  ([13, 7, 5, 5, 1], 131593),
  ([13, 7, 6, 1, 1, 1, 1, 1], 139463),
  ([13, 7, 6, 2, 1, 1, 1], 131463)
]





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


/-- Certificate rows 5500..5999. -/
def data11 : List Row := [
  ([13, 7, 6, 2, 2, 1], 131459),
  ([13, 7, 6, 3, 1, 1], 131397),
  ([13, 7, 6, 3, 2], 131394),
  ([13, 7, 6, 4, 1], 131361),
  ([13, 7, 6, 5], 131344),
  ([13, 7, 7, 1, 1, 1, 1], 139399),
  ([13, 7, 7, 2, 1, 1], 135237),
  ([13, 7, 7, 2, 2], 135234),
  ([13, 7, 7, 3, 1], 133153),
  ([13, 7, 7, 4], 132112),
  ([13, 8, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 163591),
  ([13, 8, 2, 1, 1, 1, 1, 1, 1, 1, 1], 147333),
  ([13, 8, 2, 2, 1, 1, 1, 1, 1, 1], 139141),
  ([13, 8, 2, 2, 2, 1, 1, 1, 1], 137093),
  ([13, 8, 2, 2, 2, 2, 1, 1], 136581),
  ([13, 8, 2, 2, 2, 2, 2], 136578),
  ([13, 8, 3, 1, 1, 1, 1, 1, 1, 1], 131327),
  ([13, 8, 3, 2, 1, 1, 1, 1, 1], 131263),
  ([13, 8, 3, 2, 2, 1, 1, 1], 131247),
  ([13, 8, 3, 2, 2, 2, 1], 131243),
  ([13, 8, 3, 3, 1, 1, 1, 1], 131231),
  ([13, 8, 3, 3, 2, 1, 1], 131227),
  ([13, 8, 3, 3, 2, 2], 133506),
  ([13, 8, 3, 3, 3, 1], 133441),
  ([13, 8, 4, 1, 1, 1, 1, 1, 1], 131319),
  ([13, 8, 4, 2, 1, 1, 1, 1], 131255),
  ([13, 8, 4, 2, 2, 1, 1], 131245),
  ([13, 8, 4, 2, 2, 2], 131242),
  ([13, 8, 4, 3, 1, 1, 1], 131215),
  ([13, 8, 4, 3, 2, 1], 131211),
  ([13, 8, 4, 3, 3], 133408),
  ([13, 8, 4, 4, 1, 1], 131213),
  ([13, 8, 4, 4, 2], 131210),
  ([13, 8, 5, 1, 1, 1, 1, 1], 131303),
  ([13, 8, 5, 2, 1, 1, 1], 131239),
  ([13, 8, 5, 2, 2, 1], 131235),
  ([13, 8, 5, 3, 1, 1], 131221),
  ([13, 8, 5, 3, 2], 131218),
  ([13, 8, 5, 4, 1], 131209),
  ([13, 8, 5, 5], 131616),
  ([13, 8, 6, 1, 1, 1, 1], 131271),
  ([13, 8, 6, 2, 1, 1], 131237),
  ([13, 8, 6, 2, 2], 131234),
  ([13, 8, 6, 3, 1], 131217),
  ([13, 8, 6, 4], 131208),
  ([13, 8, 7, 1, 1, 1], 131207),
  ([13, 8, 7, 2, 1], 131203),
  ([13, 8, 7, 3], 131216),
  ([13, 8, 8, 1, 1], 131205),
  ([13, 8, 8, 2], 131202),
  ([13, 9, 1, 1, 1, 1, 1, 1, 1, 1, 1], 147207),
  ([13, 9, 2, 1, 1, 1, 1, 1, 1, 1], 139015),
  ([13, 9, 2, 2, 1, 1, 1, 1, 1], 136967),
  ([13, 9, 2, 2, 2, 1, 1, 1], 136455),
  ([13, 9, 2, 2, 2, 2, 1], 136451),
  ([13, 9, 3, 1, 1, 1, 1, 1, 1], 131199),
  ([13, 9, 3, 2, 1, 1, 1, 1], 131167),
  ([13, 9, 3, 2, 2, 1, 1], 131163),
  ([13, 9, 3, 2, 2, 2], 136512),
  ([13, 9, 3, 3, 1, 1, 1], 131151),
  ([13, 9, 3, 3, 2, 1], 131147),
  ([13, 9, 3, 3, 3], 133440),
  ([13, 9, 4, 1, 1, 1, 1, 1], 131191),
  ([13, 9, 4, 2, 1, 1, 1], 131159),
  ([13, 9, 4, 2, 2, 1], 131155),
  ([13, 9, 4, 3, 1, 1], 131149),
  ([13, 9, 4, 3, 2], 131146),
  ([13, 9, 4, 4, 1], 132225),
  ([13, 9, 5, 1, 1, 1, 1], 131175),
  ([13, 9, 5, 2, 1, 1], 131157),
  ([13, 9, 5, 2, 2], 131154),
  ([13, 9, 5, 3, 1], 131145),
  ([13, 9, 5, 4], 131648),
  ([13, 9, 6, 1, 1, 1], 131143),
  ([13, 9, 6, 2, 1], 131139),
  ([13, 9, 6, 3], 131144),
  ([13, 9, 7, 1, 1], 131141),
  ([13, 9, 7, 2], 131138),
  ([13, 9, 8, 1], 131137),
  ([13, 9, 9], 131136),
  ([13, 10, 1, 1, 1, 1, 1, 1, 1, 1], 146951),
  ([13, 10, 2, 1, 1, 1, 1, 1, 1], 138759),
  ([13, 10, 2, 2, 1, 1, 1, 1], 136711),
  ([13, 10, 2, 2, 2, 1, 1], 136453),
  ([13, 10, 2, 2, 2, 2], 136450),
  ([13, 10, 3, 1, 1, 1, 1, 1], 131135),
  ([13, 10, 3, 2, 1, 1, 1], 131119),
  ([13, 10, 3, 2, 2, 1], 131115),
  ([13, 10, 3, 3, 1, 1], 133381),
  ([13, 10, 3, 3, 2], 133378),
  ([13, 10, 4, 1, 1, 1, 1], 131127),
  ([13, 10, 4, 2, 1, 1], 131117),
  ([13, 10, 4, 2, 2], 131114),
  ([13, 10, 4, 3, 1], 132736),
  ([13, 10, 4, 4], 132224),
  ([13, 10, 5, 1, 1, 1], 131111),
  ([13, 10, 5, 2, 1], 131107),
  ([13, 10, 5, 3], 131712),
  ([13, 10, 6, 1, 1], 131109),
  ([13, 10, 6, 2], 131106),
  ([13, 10, 7, 1], 131105),
  ([13, 10, 8], 131104),
  ([13, 11, 1, 1, 1, 1, 1, 1, 1], 146439),
  ([13, 11, 2, 1, 1, 1, 1, 1], 138247),
  ([13, 11, 2, 2, 1, 1, 1], 136199),
  ([13, 11, 2, 2, 2, 1], 136195),
  ([13, 11, 3, 1, 1, 1, 1], 131103),
  ([13, 11, 3, 2, 1, 1], 131099),
  ([13, 11, 3, 2, 2], 133634),
  ([13, 11, 3, 3, 1], 133377),
  ([13, 11, 4, 1, 1, 1], 131095),
  ([13, 11, 4, 2, 1], 131091),
  ([13, 11, 4, 3], 559104),
  ([13, 11, 5, 1, 1], 131093),
  ([13, 11, 5, 2], 131090),
  ([13, 11, 6, 1], 131089),
  ([13, 11, 7], 131088),
  ([13, 12, 1, 1, 1, 1, 1, 1], 145415),
  ([13, 12, 2, 1, 1, 1, 1], 137223),
  ([13, 12, 2, 2, 1, 1], 136197),
  ([13, 12, 2, 2, 2], 136194),
  ([13, 12, 3, 1, 1, 1], 131087),
  ([13, 12, 3, 2, 1], 131083),
  ([13, 12, 3, 3], 133376),
  ([13, 12, 4, 1, 1], 131085),
  ([13, 12, 4, 2], 131082),
  ([13, 12, 5, 1], 131081),
  ([13, 12, 6], 131080),
  ([13, 13, 1, 1, 1, 1, 1], 143367),
  ([13, 13, 2, 1, 1, 1], 135175),
  ([13, 13, 2, 2, 1], 135171),
  ([13, 13, 3, 1, 1], 133125),
  ([13, 13, 3, 2], 133122),
  ([13, 13, 4, 1], 132097),
  ([13, 13, 5], 131584),
  ([14, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 131071),
  ([14, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 98303),
  ([14, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 81919),
  ([14, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 73727),
  ([14, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 71679),
  ([14, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 71167),
  ([14, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 71103),
  ([14, 2, 2, 2, 2, 2, 2, 2, 1, 1, 1], 71087),
  ([14, 2, 2, 2, 2, 2, 2, 2, 2, 1], 71083),
  ([14, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 98295),
  ([14, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 81663),
  ([14, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 69631),
  ([14, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 68607),
  ([14, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 68543),
  ([14, 3, 2, 2, 2, 2, 2, 1, 1, 1, 1], 68527),
  ([14, 3, 2, 2, 2, 2, 2, 2, 1, 1], 68523),
  ([14, 3, 2, 2, 2, 2, 2, 2, 2], 71082),
  ([14, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 81655),
  ([14, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 69375),
  ([14, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1], 68095),
  ([14, 3, 3, 2, 2, 2, 1, 1, 1, 1, 1], 68031),
  ([14, 3, 3, 2, 2, 2, 2, 1, 1, 1], 68015),
  ([14, 3, 3, 2, 2, 2, 2, 2, 1], 68011),
  ([14, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 69367),
  ([14, 3, 3, 3, 2, 1, 1, 1, 1, 1, 1], 67967),
  ([14, 3, 3, 3, 2, 2, 1, 1, 1, 1], 67935),
  ([14, 3, 3, 3, 2, 2, 2, 1, 1], 67931),
  ([14, 3, 3, 3, 2, 2, 2, 2], 68010),
  ([14, 3, 3, 3, 3, 1, 1, 1, 1, 1], 67959),
  ([14, 3, 3, 3, 3, 2, 1, 1, 1], 67919),
  ([14, 3, 3, 3, 3, 2, 2, 1], 67915),
  ([14, 3, 3, 3, 3, 3, 1, 1], 67917),
  ([14, 3, 3, 3, 3, 3, 2], 67914),
  ([14, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 98279),
  ([14, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 81151),
  ([14, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 67583),
  ([14, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 67071),
  ([14, 4, 2, 2, 2, 2, 1, 1, 1, 1, 1], 67007),
  ([14, 4, 2, 2, 2, 2, 2, 1, 1, 1], 66991),
  ([14, 4, 2, 2, 2, 2, 2, 2, 1], 66987),
  ([14, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 81143),
  ([14, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 67327),
  ([14, 4, 3, 2, 2, 1, 1, 1, 1, 1, 1], 66943),
  ([14, 4, 3, 2, 2, 2, 1, 1, 1, 1], 66911),
  ([14, 4, 3, 2, 2, 2, 2, 1, 1], 66907),
  ([14, 4, 3, 2, 2, 2, 2, 2], 66986),
  ([14, 4, 3, 3, 1, 1, 1, 1, 1, 1, 1], 67319),
  ([14, 4, 3, 3, 2, 1, 1, 1, 1, 1], 66935),
  ([14, 4, 3, 3, 2, 2, 1, 1, 1], 66895),
  ([14, 4, 3, 3, 2, 2, 2, 1], 66891),
  ([14, 4, 3, 3, 3, 1, 1, 1, 1], 67223),
  ([14, 4, 3, 3, 3, 2, 1, 1], 66893),
  ([14, 4, 3, 3, 3, 2, 2], 66890),
  ([14, 4, 3, 3, 3, 3, 1], 67913),
  ([14, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1], 81127),
  ([14, 4, 4, 2, 1, 1, 1, 1, 1, 1, 1], 66815),
  ([14, 4, 4, 2, 2, 1, 1, 1, 1, 1], 66751),
  ([14, 4, 4, 2, 2, 2, 1, 1, 1], 66735),
  ([14, 4, 4, 2, 2, 2, 2, 1], 66731),
  ([14, 4, 4, 3, 1, 1, 1, 1, 1, 1], 66807),
  ([14, 4, 4, 3, 2, 1, 1, 1, 1], 66719),
  ([14, 4, 4, 3, 2, 2, 1, 1], 66715),
  ([14, 4, 4, 3, 2, 2, 2], 66730),
  ([14, 4, 4, 3, 3, 1, 1, 1], 66711),
  ([14, 4, 4, 3, 3, 2, 1], 66707),
  ([14, 4, 4, 3, 3, 3], 71305536),
  ([14, 4, 4, 4, 1, 1, 1, 1, 1], 66791),
  ([14, 4, 4, 4, 2, 1, 1, 1], 66703),
  ([14, 4, 4, 4, 2, 2, 1], 66699),
  ([14, 4, 4, 4, 3, 1, 1], 66701),
  ([14, 4, 4, 4, 3, 2], 66698),
  ([14, 4, 4, 4, 4, 1], 66697),
  ([14, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 98247),
  ([14, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 80127),
  ([14, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 66559),
  ([14, 5, 2, 2, 2, 1, 1, 1, 1, 1, 1], 66495),
  ([14, 5, 2, 2, 2, 2, 1, 1, 1, 1], 66479),
  ([14, 5, 2, 2, 2, 2, 2, 1, 1], 66475),
  ([14, 5, 2, 2, 2, 2, 2, 2], 71074),
  ([14, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1], 80119),
  ([14, 5, 3, 2, 1, 1, 1, 1, 1, 1, 1], 66303),
  ([14, 5, 3, 2, 2, 1, 1, 1, 1, 1], 66239),
  ([14, 5, 3, 2, 2, 2, 1, 1, 1], 66223),
  ([14, 5, 3, 2, 2, 2, 2, 1], 66219),
  ([14, 5, 3, 3, 1, 1, 1, 1, 1, 1], 66295),
  ([14, 5, 3, 3, 2, 1, 1, 1, 1], 66207),
  ([14, 5, 3, 3, 2, 2, 1, 1], 66203),
  ([14, 5, 3, 3, 2, 2, 2], 66218),
  ([14, 5, 3, 3, 3, 1, 1, 1], 66199),
  ([14, 5, 3, 3, 3, 2, 1], 66195),
  ([14, 5, 3, 3, 3, 3], 67912),
  ([14, 5, 4, 1, 1, 1, 1, 1, 1, 1, 1], 80103),
  ([14, 5, 4, 2, 1, 1, 1, 1, 1, 1], 66175),
  ([14, 5, 4, 2, 2, 1, 1, 1, 1], 66143),
  ([14, 5, 4, 2, 2, 2, 1, 1], 66139),
  ([14, 5, 4, 2, 2, 2, 2], 66978),
  ([14, 5, 4, 3, 1, 1, 1, 1, 1], 66167),
  ([14, 5, 4, 3, 2, 1, 1, 1], 66127),
  ([14, 5, 4, 3, 2, 2, 1], 66123),
  ([14, 5, 4, 3, 3, 1, 1], 66125),
  ([14, 5, 4, 3, 3, 2], 66122),
  ([14, 5, 4, 4, 1, 1, 1, 1], 66151),
  ([14, 5, 4, 4, 2, 1, 1], 66133),
  ([14, 5, 4, 4, 2, 2], 66130),
  ([14, 5, 4, 4, 3, 1], 66121),
  ([14, 5, 4, 4, 4], 66696),
  ([14, 5, 5, 1, 1, 1, 1, 1, 1, 1], 80071),
  ([14, 5, 5, 2, 1, 1, 1, 1, 1], 66111),
  ([14, 5, 5, 2, 2, 1, 1, 1], 66095),
  ([14, 5, 5, 2, 2, 2, 1], 66091),
  ([14, 5, 5, 3, 1, 1, 1, 1], 66103),
  ([14, 5, 5, 3, 2, 1, 1], 66093),
  ([14, 5, 5, 3, 2, 2], 66090),
  ([14, 5, 5, 3, 3, 1], 66193),
  ([14, 5, 5, 4, 1, 1, 1], 66087),
  ([14, 5, 5, 4, 2, 1], 66083),
  ([14, 5, 5, 4, 3], 66120),
  ([14, 5, 5, 5, 1, 1], 66085),
  ([14, 5, 5, 5, 2], 66082),
  ([14, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 98183),
  ([14, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 78079),
  ([14, 6, 2, 2, 1, 1, 1, 1, 1, 1, 1], 66047),
  ([14, 6, 2, 2, 2, 1, 1, 1, 1, 1], 65983),
  ([14, 6, 2, 2, 2, 2, 1, 1, 1], 65967),
  ([14, 6, 2, 2, 2, 2, 2, 1], 65963),
  ([14, 6, 3, 1, 1, 1, 1, 1, 1, 1, 1], 78071),
  ([14, 6, 3, 2, 1, 1, 1, 1, 1, 1], 65919),
  ([14, 6, 3, 2, 2, 1, 1, 1, 1], 65887),
  ([14, 6, 3, 2, 2, 2, 1, 1], 65883),
  ([14, 6, 3, 2, 2, 2, 2], 65962),
  ([14, 6, 3, 3, 1, 1, 1, 1, 1], 65911),
  ([14, 6, 3, 3, 2, 1, 1, 1], 65871),
  ([14, 6, 3, 3, 2, 2, 1], 65867),
  ([14, 6, 3, 3, 3, 1, 1], 65869),
  ([14, 6, 3, 3, 3, 2], 65866),
  ([14, 6, 4, 1, 1, 1, 1, 1, 1, 1], 78055),
  ([14, 6, 4, 2, 1, 1, 1, 1, 1], 65855),
  ([14, 6, 4, 2, 2, 1, 1, 1], 65839),
  ([14, 6, 4, 2, 2, 2, 1], 65835),
  ([14, 6, 4, 3, 1, 1, 1, 1], 65847),
  ([14, 6, 4, 3, 2, 1, 1], 65837),
  ([14, 6, 4, 3, 2, 2], 65834),
  ([14, 6, 4, 3, 3, 1], 65865),
  ([14, 6, 4, 4, 1, 1, 1], 65831),
  ([14, 6, 4, 4, 2, 1], 65827),
  ([14, 6, 4, 4, 3], 66704),
  ([14, 6, 5, 1, 1, 1, 1, 1, 1], 78023),
  ([14, 6, 5, 2, 1, 1, 1, 1], 65823),
  ([14, 6, 5, 2, 2, 1, 1], 65819),
  ([14, 6, 5, 2, 2, 2], 65954),
  ([14, 6, 5, 3, 1, 1, 1], 65815),
  ([14, 6, 5, 3, 2, 1], 65811),
  ([14, 6, 5, 3, 3], 65864),
  ([14, 6, 5, 4, 1, 1], 65813),
  ([14, 6, 5, 4, 2], 65810),
  ([14, 6, 5, 5, 1], 65809),
  ([14, 6, 6, 1, 1, 1, 1, 1], 77959),
  ([14, 6, 6, 2, 1, 1, 1], 65807),
  ([14, 6, 6, 2, 2, 1], 65803),
  ([14, 6, 6, 3, 1, 1], 65805),
  ([14, 6, 6, 3, 2], 65802),
  ([14, 6, 6, 4, 1], 65801),
  ([14, 6, 6, 5], 65800),
  ([14, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 98055),
  ([14, 7, 2, 1, 1, 1, 1, 1, 1, 1, 1], 73983),
  ([14, 7, 2, 2, 1, 1, 1, 1, 1, 1], 69759),
  ([14, 7, 2, 2, 2, 1, 1, 1, 1], 69727),
  ([14, 7, 2, 2, 2, 2, 1, 1], 69723),
  ([14, 7, 2, 2, 2, 2, 2], 71042),
  ([14, 7, 3, 1, 1, 1, 1, 1, 1, 1], 73975),
  ([14, 7, 3, 2, 1, 1, 1, 1, 1], 67647),
  ([14, 7, 3, 2, 2, 1, 1, 1], 67631),
  ([14, 7, 3, 2, 2, 2, 1], 67627),
  ([14, 7, 3, 3, 1, 1, 1, 1], 67639),
  ([14, 7, 3, 3, 2, 1, 1], 67629),
  ([14, 7, 3, 3, 2, 2], 67626),
  ([14, 7, 3, 3, 3, 1], 67905),
  ([14, 7, 4, 1, 1, 1, 1, 1, 1], 73959),
  ([14, 7, 4, 2, 1, 1, 1, 1], 66591),
  ([14, 7, 4, 2, 2, 1, 1], 66587),
  ([14, 7, 4, 2, 2, 2], 66946),
  ([14, 7, 4, 3, 1, 1, 1], 66583),
  ([14, 7, 4, 3, 2, 1], 66579),
  ([14, 7, 4, 3, 3], 67872),
  ([14, 7, 4, 4, 1, 1], 66581),
  ([14, 7, 4, 4, 2], 66578),
  ([14, 7, 5, 1, 1, 1, 1, 1], 73927),
  ([14, 7, 5, 2, 1, 1, 1], 66063),
  ([14, 7, 5, 2, 2, 1], 66059),
  ([14, 7, 5, 3, 1, 1], 66061),
  ([14, 7, 5, 3, 2], 66058),
  ([14, 7, 5, 4, 1], 66057),
  ([14, 7, 5, 5], 66056),
  ([14, 7, 6, 1, 1, 1, 1], 73863),
  ([14, 7, 6, 2, 1, 1], 65925),
  ([14, 7, 6, 2, 2], 65922),
  ([14, 7, 6, 3, 1], 65857),
  ([14, 7, 6, 4], 65824),
  ([14, 7, 7, 1, 1, 1], 73861),
  ([14, 7, 7, 2, 1], 69697),
  ([14, 7, 7, 3], 67616),
  ([14, 8, 1, 1, 1, 1, 1, 1, 1, 1, 1], 81671),
  ([14, 8, 2, 1, 1, 1, 1, 1, 1, 1], 65791),
  ([14, 8, 2, 2, 1, 1, 1, 1, 1], 65727),
  ([14, 8, 2, 2, 2, 1, 1, 1], 65711),
  ([14, 8, 2, 2, 2, 2, 1], 65707),
  ([14, 8, 3, 1, 1, 1, 1, 1, 1], 65783),
  ([14, 8, 3, 2, 1, 1, 1, 1], 65695),
  ([14, 8, 3, 2, 2, 1, 1], 65691),
  ([14, 8, 3, 2, 2, 2], 65706),
  ([14, 8, 3, 3, 1, 1, 1], 65687),
  ([14, 8, 3, 3, 2, 1], 65683),
  ([14, 8, 3, 3, 3], 67904),
  ([14, 8, 4, 1, 1, 1, 1, 1], 65767),
  ([14, 8, 4, 2, 1, 1, 1], 65679),
  ([14, 8, 4, 2, 2, 1], 65675),
  ([14, 8, 4, 3, 1, 1], 65677),
  ([14, 8, 4, 3, 2], 65674),
  ([14, 8, 4, 4, 1], 65673),
  ([14, 8, 5, 1, 1, 1, 1], 65735),
  ([14, 8, 5, 2, 1, 1], 65701),
  ([14, 8, 5, 2, 2], 65698),
  ([14, 8, 5, 3, 1], 65681),
  ([14, 8, 5, 4], 65672),
  ([14, 8, 6, 1, 1, 1], 65671),
  ([14, 8, 6, 2, 1], 65667),
  ([14, 8, 6, 3], 65680),
  ([14, 8, 7, 1, 1], 65669),
  ([14, 8, 7, 2], 65666),
  ([14, 8, 8, 1], 65665),
  ([14, 9, 1, 1, 1, 1, 1, 1, 1, 1], 81415),
  ([14, 9, 2, 1, 1, 1, 1, 1, 1], 65663),
  ([14, 9, 2, 2, 1, 1, 1, 1], 65631),
  ([14, 9, 2, 2, 2, 1, 1], 65627),
  ([14, 9, 2, 2, 2, 2], 70914),
  ([14, 9, 3, 1, 1, 1, 1, 1], 65655),
  ([14, 9, 3, 2, 1, 1, 1], 65615),
  ([14, 9, 3, 2, 2, 1], 65611),
  ([14, 9, 3, 3, 1, 1], 65613),
  ([14, 9, 3, 3, 2], 65610),
  ([14, 9, 4, 1, 1, 1, 1], 65639),
  ([14, 9, 4, 2, 1, 1], 65621),
  ([14, 9, 4, 2, 2], 65618),
  ([14, 9, 4, 3, 1], 65609),
  ([14, 9, 4, 4], 66688),
  ([14, 9, 5, 1, 1, 1], 65607),
  ([14, 9, 5, 2, 1], 65603),
  ([14, 9, 5, 3], 65608),
  ([14, 9, 6, 1, 1], 65605),
  ([14, 9, 6, 2], 65602),
  ([14, 9, 7, 1], 65601),
  ([14, 9, 8], 65600),
  ([14, 10, 1, 1, 1, 1, 1, 1, 1], 80903),
  ([14, 10, 2, 1, 1, 1, 1, 1], 65599),
  ([14, 10, 2, 2, 1, 1, 1], 65583),
  ([14, 10, 2, 2, 2, 1], 65579),
  ([14, 10, 3, 1, 1, 1, 1], 65591),
  ([14, 10, 3, 2, 1, 1], 65581),
  ([14, 10, 3, 2, 2], 65578),
  ([14, 10, 3, 3, 1], 67841),
  ([14, 10, 4, 1, 1, 1], 65575),
  ([14, 10, 4, 2, 1], 65571),
  ([14, 10, 4, 3], 1116160),
  ([14, 10, 5, 1, 1], 65573),
  ([14, 10, 5, 2], 65570),
  ([14, 10, 6, 1], 65569),
  ([14, 10, 7], 65568),
  ([14, 11, 1, 1, 1, 1, 1, 1], 79879),
  ([14, 11, 2, 1, 1, 1, 1], 65567),
  ([14, 11, 2, 2, 1, 1], 65563),
  ([14, 11, 2, 2, 2], 70658),
  ([14, 11, 3, 1, 1, 1], 65559),
  ([14, 11, 3, 2, 1], 65555),
  ([14, 11, 3, 3], 67840),
  ([14, 11, 4, 1, 1], 65557),
  ([14, 11, 4, 2], 65554),
  ([14, 11, 5, 1], 65553),
  ([14, 11, 6], 65552),
  ([14, 12, 1, 1, 1, 1, 1], 77831),
  ([14, 12, 2, 1, 1, 1], 65551),
  ([14, 12, 2, 2, 1], 65547),
  ([14, 12, 3, 1, 1], 65549),
  ([14, 12, 3, 2], 65546),
  ([14, 12, 4, 1], 65545),
  ([14, 12, 5], 65544),
  ([14, 13, 1, 1, 1, 1], 73735),
  ([14, 13, 2, 1, 1], 69637),
  ([14, 13, 2, 2], 69634),
  ([14, 13, 3, 1], 67585),
  ([14, 13, 4], 66560),
  ([14, 14, 1, 1, 1], 65543),
  ([14, 14, 2, 1], 65539),
  ([14, 14, 3], 67584),
  ([15, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 65535),
  ([15, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 49151),
  ([15, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 40959),
  ([15, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 38911),
  ([15, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 38399),
  ([15, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 38335),
  ([15, 2, 2, 2, 2, 2, 2, 1, 1, 1, 1], 38319),
  ([15, 2, 2, 2, 2, 2, 2, 2, 1, 1], 38315),
  ([15, 2, 2, 2, 2, 2, 2, 2, 2], 38314),
  ([15, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 48895),
  ([15, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 36863),
  ([15, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 35839),
  ([15, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 35775),
  ([15, 3, 2, 2, 2, 2, 1, 1, 1, 1, 1], 35759),
  ([15, 3, 2, 2, 2, 2, 2, 1, 1, 1], 35755),
  ([15, 3, 2, 2, 2, 2, 2, 2, 1], 35754),
  ([15, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 36607),
  ([15, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 35327),
  ([15, 3, 3, 2, 2, 1, 1, 1, 1, 1, 1], 35263),
  ([15, 3, 3, 2, 2, 2, 1, 1, 1, 1], 35247),
  ([15, 3, 3, 2, 2, 2, 2, 1, 1], 35243),
  ([15, 3, 3, 2, 2, 2, 2, 2], 35242),
  ([15, 3, 3, 3, 1, 1, 1, 1, 1, 1, 1], 35199),
  ([15, 3, 3, 3, 2, 1, 1, 1, 1, 1], 35167),
  ([15, 3, 3, 3, 2, 2, 1, 1, 1], 35159),
  ([15, 3, 3, 3, 2, 2, 2, 1], 35155),
  ([15, 3, 3, 3, 3, 1, 1, 1, 1], 35151),
  ([15, 3, 3, 3, 3, 2, 1, 1], 35147),
  ([15, 3, 3, 3, 3, 2, 2], 35146),
  ([15, 3, 3, 3, 3, 3, 1], 35145),
  ([15, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 48383),
  ([15, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 34815),
  ([15, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 34303),
  ([15, 4, 2, 2, 2, 1, 1, 1, 1, 1, 1], 34239),
  ([15, 4, 2, 2, 2, 2, 1, 1, 1, 1], 34223),
  ([15, 4, 2, 2, 2, 2, 2, 1, 1], 34219),
  ([15, 4, 2, 2, 2, 2, 2, 2], 34218),
  ([15, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1], 34559),
  ([15, 4, 3, 2, 1, 1, 1, 1, 1, 1, 1], 34175),
  ([15, 4, 3, 2, 2, 1, 1, 1, 1, 1], 34143),
  ([15, 4, 3, 2, 2, 2, 1, 1, 1], 34135),
  ([15, 4, 3, 2, 2, 2, 2, 1], 34131),
  ([15, 4, 3, 3, 1, 1, 1, 1, 1, 1], 34463),
  ([15, 4, 3, 3, 2, 1, 1, 1, 1], 34127),
  ([15, 4, 3, 3, 2, 2, 1, 1], 34123),
  ([15, 4, 3, 3, 2, 2, 2], 34122),
  ([15, 4, 3, 3, 3, 1, 1, 1], 34453),
  ([15, 4, 3, 3, 3, 2, 1], 34121),
  ([15, 4, 3, 3, 3, 3], 35144),
  ([15, 4, 4, 1, 1, 1, 1, 1, 1, 1, 1], 34047),
  ([15, 4, 4, 2, 1, 1, 1, 1, 1, 1], 33983),
  ([15, 4, 4, 2, 2, 1, 1, 1, 1], 33967),
  ([15, 4, 4, 2, 2, 2, 1, 1], 33963),
  ([15, 4, 4, 2, 2, 2, 2], 33962),
  ([15, 4, 4, 3, 1, 1, 1, 1, 1], 33951),
  ([15, 4, 4, 3, 2, 1, 1, 1], 33943),
  ([15, 4, 4, 3, 2, 2, 1], 33939),
  ([15, 4, 4, 3, 3, 1, 1], 33941),
  ([15, 4, 4, 3, 3, 2], 33938),
  ([15, 4, 4, 4, 1, 1, 1, 1], 33935),
  ([15, 4, 4, 4, 2, 1, 1], 33931),
  ([15, 4, 4, 4, 2, 2], 33930),
  ([15, 4, 4, 4, 3, 1], 33929),
  ([15, 4, 4, 4, 4], 33928),
  ([15, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 47359),
  ([15, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 33791),
  ([15, 5, 2, 2, 1, 1, 1, 1, 1, 1, 1], 33727),
  ([15, 5, 2, 2, 2, 1, 1, 1, 1, 1], 33711),
  ([15, 5, 2, 2, 2, 2, 1, 1, 1], 33707),
  ([15, 5, 2, 2, 2, 2, 2, 1], 33706),
  ([15, 5, 3, 1, 1, 1, 1, 1, 1, 1, 1], 33535),
  ([15, 5, 3, 2, 1, 1, 1, 1, 1, 1], 33471)
]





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


/-- Certificate rows 6000..6499. -/
def data12 : List Row := [
  ([15, 5, 3, 2, 2, 1, 1, 1, 1], 33455),
  ([15, 5, 3, 2, 2, 2, 1, 1], 33451),
  ([15, 5, 3, 2, 2, 2, 2], 33450),
  ([15, 5, 3, 3, 1, 1, 1, 1, 1], 33439),
  ([15, 5, 3, 3, 2, 1, 1, 1], 33431),
  ([15, 5, 3, 3, 2, 2, 1], 33427),
  ([15, 5, 3, 3, 3, 1, 1], 33429),
  ([15, 5, 3, 3, 3, 2], 33426),
  ([15, 5, 4, 1, 1, 1, 1, 1, 1, 1], 33407),
  ([15, 5, 4, 2, 1, 1, 1, 1, 1], 33375),
  ([15, 5, 4, 2, 2, 1, 1, 1], 33367),
  ([15, 5, 4, 2, 2, 2, 1], 33363),
  ([15, 5, 4, 3, 1, 1, 1, 1], 33359),
  ([15, 5, 4, 3, 2, 1, 1], 33355),
  ([15, 5, 4, 3, 2, 2], 33354),
  ([15, 5, 4, 3, 3, 1], 33353),
  ([15, 5, 4, 4, 1, 1, 1], 33351),
  ([15, 5, 4, 4, 2, 1], 33347),
  ([15, 5, 4, 4, 3], 33352),
  ([15, 5, 5, 1, 1, 1, 1, 1, 1], 33343),
  ([15, 5, 5, 2, 1, 1, 1, 1], 33327),
  ([15, 5, 5, 2, 2, 1, 1], 33323),
  ([15, 5, 5, 2, 2, 2], 33322),
  ([15, 5, 5, 3, 1, 1, 1], 33319),
  ([15, 5, 5, 3, 2, 1], 33315),
  ([15, 5, 5, 3, 3], 33424),
  ([15, 5, 5, 4, 1, 1], 33317),
  ([15, 5, 5, 4, 2], 33314),
  ([15, 5, 5, 5, 1], 33313),
  ([15, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 45311),
  ([15, 6, 2, 1, 1, 1, 1, 1, 1, 1, 1], 33279),
  ([15, 6, 2, 2, 1, 1, 1, 1, 1, 1], 33215),
  ([15, 6, 2, 2, 2, 1, 1, 1, 1], 33199),
  ([15, 6, 2, 2, 2, 2, 1, 1], 33195),
  ([15, 6, 2, 2, 2, 2, 2], 33194),
  ([15, 6, 3, 1, 1, 1, 1, 1, 1, 1], 33151),
  ([15, 6, 3, 2, 1, 1, 1, 1, 1], 33119),
  ([15, 6, 3, 2, 2, 1, 1, 1], 33111),
  ([15, 6, 3, 2, 2, 2, 1], 33107),
  ([15, 6, 3, 3, 1, 1, 1, 1], 33103),
  ([15, 6, 3, 3, 2, 1, 1], 33099),
  ([15, 6, 3, 3, 2, 2], 33098),
  ([15, 6, 3, 3, 3, 1], 33097),
  ([15, 6, 4, 1, 1, 1, 1, 1, 1], 33087),
  ([15, 6, 4, 2, 1, 1, 1, 1], 33071),
  ([15, 6, 4, 2, 2, 1, 1], 33067),
  ([15, 6, 4, 2, 2, 2], 33066),
  ([15, 6, 4, 3, 1, 1, 1], 33063),
  ([15, 6, 4, 3, 2, 1], 33059),
  ([15, 6, 4, 3, 3], 33096),
  ([15, 6, 4, 4, 1, 1], 33061),
  ([15, 6, 4, 4, 2], 33058),
  ([15, 6, 5, 1, 1, 1, 1, 1], 33055),
  ([15, 6, 5, 2, 1, 1, 1], 33047),
  ([15, 6, 5, 2, 2, 1], 33043),
  ([15, 6, 5, 3, 1, 1], 33045),
  ([15, 6, 5, 3, 2], 33042),
  ([15, 6, 5, 4, 1], 33041),
  ([15, 6, 5, 5], 33040),
  ([15, 6, 6, 1, 1, 1, 1], 33039),
  ([15, 6, 6, 2, 1, 1], 33035),
  ([15, 6, 6, 2, 2], 33034),
  ([15, 6, 6, 3, 1], 33033),
  ([15, 6, 6, 4], 33032),
  ([15, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1], 41215),
  ([15, 7, 2, 1, 1, 1, 1, 1, 1, 1], 36991),
  ([15, 7, 2, 2, 1, 1, 1, 1, 1], 36959),
  ([15, 7, 2, 2, 2, 1, 1, 1], 36951),
  ([15, 7, 2, 2, 2, 2, 1], 36947),
  ([15, 7, 3, 1, 1, 1, 1, 1, 1], 34879),
  ([15, 7, 3, 2, 1, 1, 1, 1], 34863),
  ([15, 7, 3, 2, 2, 1, 1], 34859),
  ([15, 7, 3, 2, 2, 2], 34858),
  ([15, 7, 3, 3, 1, 1, 1], 34855),
  ([15, 7, 3, 3, 2, 1], 34851),
  ([15, 7, 3, 3, 3], 35136),
  ([15, 7, 4, 1, 1, 1, 1, 1], 33823),
  ([15, 7, 4, 2, 1, 1, 1], 33815),
  ([15, 7, 4, 2, 2, 1], 33811),
  ([15, 7, 4, 3, 1, 1], 33813),
  ([15, 7, 4, 3, 2], 33810),
  ([15, 7, 4, 4, 1], 33809),
  ([15, 7, 5, 1, 1, 1, 1], 33295),
  ([15, 7, 5, 2, 1, 1], 33291),
  ([15, 7, 5, 2, 2], 33290),
  ([15, 7, 5, 3, 1], 33289),
  ([15, 7, 5, 4], 33288),
  ([15, 7, 6, 1, 1, 1], 33031),
  ([15, 7, 6, 2, 1], 33027),
  ([15, 7, 6, 3], 33088),
  ([15, 7, 7, 1, 1], 41089),
  ([15, 7, 7, 2], 36928),
  ([15, 8, 1, 1, 1, 1, 1, 1, 1, 1], 33023),
  ([15, 8, 2, 1, 1, 1, 1, 1, 1], 32959),
  ([15, 8, 2, 2, 1, 1, 1, 1], 32943),
  ([15, 8, 2, 2, 2, 1, 1], 32939),
  ([15, 8, 2, 2, 2, 2], 32938),
  ([15, 8, 3, 1, 1, 1, 1, 1], 32927),
  ([15, 8, 3, 2, 1, 1, 1], 32919),
  ([15, 8, 3, 2, 2, 1], 32915),
  ([15, 8, 3, 3, 1, 1], 32917),
  ([15, 8, 3, 3, 2], 32914),
  ([15, 8, 4, 1, 1, 1, 1], 32911),
  ([15, 8, 4, 2, 1, 1], 32907),
  ([15, 8, 4, 2, 2], 32906),
  ([15, 8, 4, 3, 1], 32905),
  ([15, 8, 4, 4], 32904),
  ([15, 8, 5, 1, 1, 1], 32903),
  ([15, 8, 5, 2, 1], 32899),
  ([15, 8, 5, 3], 32912),
  ([15, 8, 6, 1, 1], 32901),
  ([15, 8, 6, 2], 32898),
  ([15, 8, 7, 1], 32897),
  ([15, 8, 8], 32896),
  ([15, 9, 1, 1, 1, 1, 1, 1, 1], 32895),
  ([15, 9, 2, 1, 1, 1, 1, 1], 32863),
  ([15, 9, 2, 2, 1, 1, 1], 32855),
  ([15, 9, 2, 2, 2, 1], 32851),
  ([15, 9, 3, 1, 1, 1, 1], 32847),
  ([15, 9, 3, 2, 1, 1], 32843),
  ([15, 9, 3, 2, 2], 32842),
  ([15, 9, 3, 3, 1], 32841),
  ([15, 9, 4, 1, 1, 1], 32839),
  ([15, 9, 4, 2, 1], 32835),
  ([15, 9, 4, 3], 32840),
  ([15, 9, 5, 1, 1], 32837),
  ([15, 9, 5, 2], 32834),
  ([15, 9, 6, 1], 32833),
  ([15, 9, 7], 32832),
  ([15, 10, 1, 1, 1, 1, 1, 1], 32831),
  ([15, 10, 2, 1, 1, 1, 1], 32815),
  ([15, 10, 2, 2, 1, 1], 32811),
  ([15, 10, 2, 2, 2], 32810),
  ([15, 10, 3, 1, 1, 1], 32807),
  ([15, 10, 3, 2, 1], 32803),
  ([15, 10, 3, 3], 35072),
  ([15, 10, 4, 1, 1], 32805),
  ([15, 10, 4, 2], 32802),
  ([15, 10, 5, 1], 32801),
  ([15, 10, 6], 32800),
  ([15, 11, 1, 1, 1, 1, 1], 32799),
  ([15, 11, 2, 1, 1, 1], 32791),
  ([15, 11, 2, 2, 1], 32787),
  ([15, 11, 3, 1, 1], 32789),
  ([15, 11, 3, 2], 32786),
  ([15, 11, 4, 1], 32785),
  ([15, 11, 5], 32784),
  ([15, 12, 1, 1, 1, 1], 32783),
  ([15, 12, 2, 1, 1], 32779),
  ([15, 12, 2, 2], 32778),
  ([15, 12, 3, 1], 32777),
  ([15, 12, 4], 32776),
  ([15, 13, 1, 1, 1], 32775),
  ([15, 13, 2, 1], 32771),
  ([15, 13, 3], 34816),
  ([15, 14, 1, 1], 32773),
  ([15, 14, 2], 32770),
  ([15, 15, 1], 32769),
  ([16, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 32767),
  ([16, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 16383),
  ([16, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8191),
  ([16, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 6143),
  ([16, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 5631),
  ([16, 2, 2, 2, 2, 2, 1, 1, 1, 1, 1], 5567),
  ([16, 2, 2, 2, 2, 2, 2, 1, 1, 1], 5551),
  ([16, 2, 2, 2, 2, 2, 2, 2, 1], 5547),
  ([16, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 16127),
  ([16, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4095),
  ([16, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 3071),
  ([16, 3, 2, 2, 2, 1, 1, 1, 1, 1, 1], 3007),
  ([16, 3, 2, 2, 2, 2, 1, 1, 1, 1], 2991),
  ([16, 3, 2, 2, 2, 2, 2, 1, 1], 2987),
  ([16, 3, 2, 2, 2, 2, 2, 2], 134223266),
  ([16, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1], 3839),
  ([16, 3, 3, 2, 1, 1, 1, 1, 1, 1, 1], 2559),
  ([16, 3, 3, 2, 2, 1, 1, 1, 1, 1], 2495),
  ([16, 3, 3, 2, 2, 2, 1, 1, 1], 2479),
  ([16, 3, 3, 2, 2, 2, 2, 1], 2475),
  ([16, 3, 3, 3, 1, 1, 1, 1, 1, 1], 2431),
  ([16, 3, 3, 3, 2, 1, 1, 1, 1], 2399),
  ([16, 3, 3, 3, 2, 2, 1, 1], 2395),
  ([16, 3, 3, 3, 2, 2, 2], 134220194),
  ([16, 3, 3, 3, 3, 1, 1, 1], 2383),
  ([16, 3, 3, 3, 3, 2, 1], 2379),
  ([16, 3, 3, 3, 3, 3], 134220104),
  ([16, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 15615),
  ([16, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 2047),
  ([16, 4, 2, 2, 1, 1, 1, 1, 1, 1, 1], 1535),
  ([16, 4, 2, 2, 2, 1, 1, 1, 1, 1], 1471),
  ([16, 4, 2, 2, 2, 2, 1, 1, 1], 1455),
  ([16, 4, 2, 2, 2, 2, 2, 1], 1451),
  ([16, 4, 3, 1, 1, 1, 1, 1, 1, 1, 1], 1791),
  ([16, 4, 3, 2, 1, 1, 1, 1, 1, 1], 1407),
  ([16, 4, 3, 2, 2, 1, 1, 1, 1], 1375),
  ([16, 4, 3, 2, 2, 2, 1, 1], 1371),
  ([16, 4, 3, 2, 2, 2, 2], 67114306),
  ([16, 4, 3, 3, 1, 1, 1, 1, 1], 1695),
  ([16, 4, 3, 3, 2, 1, 1, 1], 1359),
  ([16, 4, 3, 3, 2, 2, 1], 1355),
  ([16, 4, 3, 3, 3, 1, 1], 67111237),
  ([16, 4, 3, 3, 3, 2], 67111234),
  ([16, 4, 4, 1, 1, 1, 1, 1, 1, 1], 1279),
  ([16, 4, 4, 2, 1, 1, 1, 1, 1], 1215),
  ([16, 4, 4, 2, 2, 1, 1, 1], 1199),
  ([16, 4, 4, 2, 2, 2, 1], 1195),
  ([16, 4, 4, 3, 1, 1, 1, 1], 1183),
  ([16, 4, 4, 3, 2, 1, 1], 1179),
  ([16, 4, 4, 3, 2, 2], 67110210),
  ([16, 4, 4, 3, 3, 1], 67110544),
  ([16, 4, 4, 4, 1, 1, 1], 1167),
  ([16, 4, 4, 4, 2, 1], 1163),
  ([16, 4, 4, 4, 3], 67110032),
  ([16, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 14591),
  ([16, 5, 2, 1, 1, 1, 1, 1, 1, 1, 1], 1023),
  ([16, 5, 2, 2, 1, 1, 1, 1, 1, 1], 959),
  ([16, 5, 2, 2, 2, 1, 1, 1, 1], 943),
  ([16, 5, 2, 2, 2, 2, 1, 1], 939),
  ([16, 5, 2, 2, 2, 2, 2], 33559938),
  ([16, 5, 3, 1, 1, 1, 1, 1, 1, 1], 767),
  ([16, 5, 3, 2, 1, 1, 1, 1, 1], 703),
  ([16, 5, 3, 2, 2, 1, 1, 1], 687),
  ([16, 5, 3, 2, 2, 2, 1], 683),
  ([16, 5, 3, 3, 1, 1, 1, 1], 671),
  ([16, 5, 3, 3, 2, 1, 1], 667),
  ([16, 5, 3, 3, 2, 2], 33556866),
  ([16, 5, 3, 3, 3, 1], 33556801),
  ([16, 5, 4, 1, 1, 1, 1, 1, 1], 639),
  ([16, 5, 4, 2, 1, 1, 1, 1], 607),
  ([16, 5, 4, 2, 2, 1, 1], 603),
  ([16, 5, 4, 2, 2, 2], 33555842),
  ([16, 5, 4, 3, 1, 1, 1], 591),
  ([16, 5, 4, 3, 2, 1], 587),
  ([16, 5, 4, 3, 3], 33556768),
  ([16, 5, 4, 4, 1, 1], 33555589),
  ([16, 5, 4, 4, 2], 33555586),
  ([16, 5, 5, 1, 1, 1, 1, 1], 575),
  ([16, 5, 5, 2, 1, 1, 1], 559),
  ([16, 5, 5, 2, 2, 1], 555),
  ([16, 5, 5, 3, 1, 1], 33555077),
  ([16, 5, 5, 3, 2], 33555074),
  ([16, 5, 5, 4, 1], 33555009),
  ([16, 5, 5, 5], 33554976),
  ([16, 6, 1, 1, 1, 1, 1, 1, 1, 1, 1], 12543),
  ([16, 6, 2, 1, 1, 1, 1, 1, 1, 1], 511),
  ([16, 6, 2, 2, 1, 1, 1, 1, 1], 447),
  ([16, 6, 2, 2, 2, 1, 1, 1], 431),
  ([16, 6, 2, 2, 2, 2, 1], 427),
  ([16, 6, 3, 1, 1, 1, 1, 1, 1], 383),
  ([16, 6, 3, 2, 1, 1, 1, 1], 351),
  ([16, 6, 3, 2, 2, 1, 1], 347),
  ([16, 6, 3, 2, 2, 2], 16782656),
  ([16, 6, 3, 3, 1, 1, 1], 335),
  ([16, 6, 3, 3, 2, 1], 331),
  ([16, 6, 3, 3, 3], 16779584),
  ([16, 6, 4, 1, 1, 1, 1, 1], 319),
  ([16, 6, 4, 2, 1, 1, 1], 303),
  ([16, 6, 4, 2, 2, 1], 299),
  ([16, 6, 4, 3, 1, 1], 16778881),
  ([16, 6, 4, 3, 2], 16778560),
  ([16, 6, 4, 4, 1], 16778369),
  ([16, 6, 5, 1, 1, 1, 1], 287),
  ([16, 6, 5, 2, 1, 1], 283),
  ([16, 6, 5, 2, 2], 16782400),
  ([16, 6, 5, 3, 1], 16777857),
  ([16, 6, 5, 4], 16777792),
  ([16, 6, 6, 1, 1, 1], 271),
  ([16, 6, 6, 2, 1], 267),
  ([16, 6, 6, 3], 16777536),
  ([16, 7, 1, 1, 1, 1, 1, 1, 1, 1], 8447),
  ([16, 7, 2, 1, 1, 1, 1, 1, 1], 4223),
  ([16, 7, 2, 2, 1, 1, 1, 1], 4191),
  ([16, 7, 2, 2, 2, 1, 1], 4187),
  ([16, 7, 2, 2, 2, 2], 8393986),
  ([16, 7, 3, 1, 1, 1, 1, 1], 2111),
  ([16, 7, 3, 2, 1, 1, 1], 2095),
  ([16, 7, 3, 2, 2, 1], 2091),
  ([16, 7, 3, 3, 1, 1], 8390917),
  ([16, 7, 3, 3, 2], 8390914),
  ([16, 7, 4, 1, 1, 1, 1], 1055),
  ([16, 7, 4, 2, 1, 1], 1051),
  ([16, 7, 4, 2, 2], 8389890),
  ([16, 7, 4, 3, 1], 8390272),
  ([16, 7, 4, 4], 8389760),
  ([16, 7, 5, 1, 1, 1], 527),
  ([16, 7, 5, 2, 1], 523),
  ([16, 7, 5, 3], 8389248),
  ([16, 7, 6, 1, 1], 8388869),
  ([16, 7, 6, 2], 8388866),
  ([16, 7, 7, 1], 8396928),
  ([16, 8, 1, 1, 1, 1, 1, 1, 1], 255),
  ([16, 8, 2, 1, 1, 1, 1, 1], 191),
  ([16, 8, 2, 2, 1, 1, 1], 175),
  ([16, 8, 2, 2, 2, 1], 171),
  ([16, 8, 3, 1, 1, 1, 1], 159),
  ([16, 8, 3, 2, 1, 1], 155),
  ([16, 8, 3, 2, 2], 4196866),
  ([16, 8, 3, 3, 1], 4196609),
  ([16, 8, 4, 1, 1, 1], 143),
  ([16, 8, 4, 2, 1], 139),
  ([16, 8, 4, 3], 4458496),
  ([16, 8, 5, 1, 1], 4194821),
  ([16, 8, 5, 2], 4194818),
  ([16, 8, 6, 1], 4194561),
  ([16, 8, 7], 4227072),
  ([16, 9, 1, 1, 1, 1, 1, 1], 127),
  ([16, 9, 2, 1, 1, 1, 1], 95),
  ([16, 9, 2, 2, 1, 1], 91),
  ([16, 9, 2, 2, 2], 2102274),
  ([16, 9, 3, 1, 1, 1], 79),
  ([16, 9, 3, 2, 1], 75),
  ([16, 9, 3, 3], 2099456),
  ([16, 9, 4, 1, 1], 2098181),
  ([16, 9, 4, 2], 2098178),
  ([16, 9, 5, 1], 2097665),
  ([16, 9, 6], 2097408),
  ([16, 10, 1, 1, 1, 1, 1], 63),
  ([16, 10, 2, 1, 1, 1], 47),
  ([16, 10, 2, 2, 1], 43),
  ([16, 10, 3, 1, 1], 1050629),
  ([16, 10, 3, 2], 1050626),
  ([16, 10, 4, 1], 1049601),
  ([16, 10, 5], 1049088),
  ([16, 11, 1, 1, 1, 1], 31),
  ([16, 11, 2, 1, 1], 27),
  ([16, 11, 2, 2], 528386),
  ([16, 11, 3, 1], 526337),
  ([16, 11, 4], 525312),
  ([16, 12, 1, 1, 1], 15),
  ([16, 12, 2, 1], 11),
  ([16, 12, 3], 264192),
  ([16, 13, 1, 1], 131077),
  ([16, 13, 2], 131074),
  ([16, 14, 1], 65537),
  ([16, 15], 32768),
  ([17, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 32759),
  ([17, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 16375),
  ([17, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8183),
  ([17, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 6135),
  ([17, 2, 2, 2, 2, 1, 1, 1, 1, 1, 1], 5623),
  ([17, 2, 2, 2, 2, 2, 1, 1, 1, 1], 5559),
  ([17, 2, 2, 2, 2, 2, 2, 1, 1], 5549),
  ([17, 2, 2, 2, 2, 2, 2, 2], 5546),
  ([17, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 16119),
  ([17, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 4087),
  ([17, 3, 2, 2, 1, 1, 1, 1, 1, 1, 1], 3063),
  ([17, 3, 2, 2, 2, 1, 1, 1, 1, 1], 2999),
  ([17, 3, 2, 2, 2, 2, 1, 1, 1], 2989),
  ([17, 3, 2, 2, 2, 2, 2, 1], 2986),
  ([17, 3, 3, 1, 1, 1, 1, 1, 1, 1, 1], 3831),
  ([17, 3, 3, 2, 1, 1, 1, 1, 1, 1], 2551),
  ([17, 3, 3, 2, 2, 1, 1, 1, 1], 2487),
  ([17, 3, 3, 2, 2, 2, 1, 1], 2477),
  ([17, 3, 3, 2, 2, 2, 2], 2474),
  ([17, 3, 3, 3, 1, 1, 1, 1, 1], 2423),
  ([17, 3, 3, 3, 2, 1, 1, 1], 2391),
  ([17, 3, 3, 3, 2, 2, 1], 2387),
  ([17, 3, 3, 3, 3, 1, 1], 2381),
  ([17, 3, 3, 3, 3, 2], 2378),
  ([17, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 15607),
  ([17, 4, 2, 1, 1, 1, 1, 1, 1, 1, 1], 2039),
  ([17, 4, 2, 2, 1, 1, 1, 1, 1, 1], 1527),
  ([17, 4, 2, 2, 2, 1, 1, 1, 1], 1463),
  ([17, 4, 2, 2, 2, 2, 1, 1], 1453),
  ([17, 4, 2, 2, 2, 2, 2], 1450),
  ([17, 4, 3, 1, 1, 1, 1, 1, 1, 1], 1783),
  ([17, 4, 3, 2, 1, 1, 1, 1, 1], 1399),
  ([17, 4, 3, 2, 2, 1, 1, 1], 1367),
  ([17, 4, 3, 2, 2, 2, 1], 1363),
  ([17, 4, 3, 3, 1, 1, 1, 1], 1687),
  ([17, 4, 3, 3, 2, 1, 1], 1357),
  ([17, 4, 3, 3, 2, 2], 1354),
  ([17, 4, 3, 3, 3, 1], 67111233),
  ([17, 4, 4, 1, 1, 1, 1, 1, 1], 1271),
  ([17, 4, 4, 2, 1, 1, 1, 1], 1207),
  ([17, 4, 4, 2, 2, 1, 1], 1197),
  ([17, 4, 4, 2, 2, 2], 1194),
  ([17, 4, 4, 3, 1, 1, 1], 1175),
  ([17, 4, 4, 3, 2, 1], 1171),
  ([17, 4, 4, 3, 3], 67111200),
  ([17, 4, 4, 4, 1, 1], 1165),
  ([17, 4, 4, 4, 2], 1162),
  ([17, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1], 14583),
  ([17, 5, 2, 1, 1, 1, 1, 1, 1, 1], 1015),
  ([17, 5, 2, 2, 1, 1, 1, 1, 1], 951),
  ([17, 5, 2, 2, 2, 1, 1, 1], 941),
  ([17, 5, 2, 2, 2, 2, 1], 938),
  ([17, 5, 3, 1, 1, 1, 1, 1, 1], 759),
  ([17, 5, 3, 2, 1, 1, 1, 1], 695),
  ([17, 5, 3, 2, 2, 1, 1], 685),
  ([17, 5, 3, 2, 2, 2], 682),
  ([17, 5, 3, 3, 1, 1, 1], 663),
  ([17, 5, 3, 3, 2, 1], 659),
  ([17, 5, 3, 3, 3], 33556800),
  ([17, 5, 4, 1, 1, 1, 1, 1], 631),
  ([17, 5, 4, 2, 1, 1, 1], 599),
  ([17, 5, 4, 2, 2, 1], 595),
  ([17, 5, 4, 3, 1, 1], 589),
  ([17, 5, 4, 3, 2], 586),
  ([17, 5, 4, 4, 1], 33555585),
  ([17, 5, 5, 1, 1, 1, 1], 567),
  ([17, 5, 5, 2, 1, 1], 557),
  ([17, 5, 5, 2, 2], 554),
  ([17, 5, 5, 3, 1], 33555073),
  ([17, 5, 5, 4], 33555008),
  ([17, 6, 1, 1, 1, 1, 1, 1, 1, 1], 12535),
  ([17, 6, 2, 1, 1, 1, 1, 1, 1], 503),
  ([17, 6, 2, 2, 1, 1, 1, 1], 439),
  ([17, 6, 2, 2, 2, 1, 1], 429),
  ([17, 6, 2, 2, 2, 2], 426),
  ([17, 6, 3, 1, 1, 1, 1, 1], 375),
  ([17, 6, 3, 2, 1, 1, 1], 343),
  ([17, 6, 3, 2, 2, 1], 339),
  ([17, 6, 3, 3, 1, 1], 333),
  ([17, 6, 3, 3, 2], 330),
  ([17, 6, 4, 1, 1, 1, 1], 311),
  ([17, 6, 4, 2, 1, 1], 301),
  ([17, 6, 4, 2, 2], 298),
  ([17, 6, 4, 3, 1], 16778880),
  ([17, 6, 4, 4], 16778368),
  ([17, 6, 5, 1, 1, 1], 279),
  ([17, 6, 5, 2, 1], 275),
  ([17, 6, 5, 3], 16777856),
  ([17, 6, 6, 1, 1], 269),
  ([17, 6, 6, 2], 266),
  ([17, 7, 1, 1, 1, 1, 1, 1, 1], 8439),
  ([17, 7, 2, 1, 1, 1, 1, 1], 4215),
  ([17, 7, 2, 2, 1, 1, 1], 4183),
  ([17, 7, 2, 2, 2, 1], 4179),
  ([17, 7, 3, 1, 1, 1, 1], 2103),
  ([17, 7, 3, 2, 1, 1], 2093),
  ([17, 7, 3, 2, 2], 2090),
  ([17, 7, 3, 3, 1], 8390913),
  ([17, 7, 4, 1, 1, 1], 1047),
  ([17, 7, 4, 2, 1], 1043),
  ([17, 7, 4, 3], 8914944),
  ([17, 7, 5, 1, 1], 525),
  ([17, 7, 5, 2], 522),
  ([17, 7, 6, 1], 8388865),
  ([17, 7, 7], 8454144),
  ([17, 8, 1, 1, 1, 1, 1, 1], 247),
  ([17, 8, 2, 1, 1, 1, 1], 183),
  ([17, 8, 2, 2, 1, 1], 173),
  ([17, 8, 2, 2, 2], 170),
  ([17, 8, 3, 1, 1, 1], 151),
  ([17, 8, 3, 2, 1], 147),
  ([17, 8, 3, 3], 4196608),
  ([17, 8, 4, 1, 1], 141),
  ([17, 8, 4, 2], 138),
  ([17, 8, 5, 1], 4194817),
  ([17, 8, 6], 4194560),
  ([17, 9, 1, 1, 1, 1, 1], 119),
  ([17, 9, 2, 1, 1, 1], 87),
  ([17, 9, 2, 2, 1], 83),
  ([17, 9, 3, 1, 1], 77),
  ([17, 9, 3, 2], 74),
  ([17, 9, 4, 1], 2098177),
  ([17, 9, 5], 2097664),
  ([17, 10, 1, 1, 1, 1], 55),
  ([17, 10, 2, 1, 1], 45),
  ([17, 10, 2, 2], 42),
  ([17, 10, 3, 1], 1050625),
  ([17, 10, 4], 1049600),
  ([17, 11, 1, 1, 1], 23),
  ([17, 11, 2, 1], 19),
  ([17, 11, 3], 526336),
  ([17, 12, 1, 1], 13),
  ([17, 12, 2], 10),
  ([17, 13, 1], 131073),
  ([17, 14], 65536),
  ([18, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 32743),
  ([18, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 16359),
  ([18, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 8167),
  ([18, 2, 2, 2, 1, 1, 1, 1, 1, 1, 1], 6119),
  ([18, 2, 2, 2, 2, 1, 1, 1, 1, 1], 5607),
  ([18, 2, 2, 2, 2, 2, 1, 1, 1], 5543),
  ([18, 2, 2, 2, 2, 2, 2, 1], 5539),
  ([18, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 16103),
  ([18, 3, 2, 1, 1, 1, 1, 1, 1, 1, 1], 4071),
  ([18, 3, 2, 2, 1, 1, 1, 1, 1, 1], 3047),
  ([18, 3, 2, 2, 2, 1, 1, 1, 1], 2983),
  ([18, 3, 2, 2, 2, 2, 1, 1], 2979),
  ([18, 3, 2, 2, 2, 2, 2], 5458),
  ([18, 3, 3, 1, 1, 1, 1, 1, 1, 1], 3815),
  ([18, 3, 3, 2, 1, 1, 1, 1, 1], 2535),
  ([18, 3, 3, 2, 2, 1, 1, 1], 2471),
  ([18, 3, 3, 2, 2, 2, 1], 2467),
  ([18, 3, 3, 3, 1, 1, 1, 1], 2407),
  ([18, 3, 3, 3, 2, 1, 1], 2389),
  ([18, 3, 3, 3, 2, 2], 2386),
  ([18, 3, 3, 3, 3, 1], 2377),
  ([18, 4, 1, 1, 1, 1, 1, 1, 1, 1, 1], 15591),
  ([18, 4, 2, 1, 1, 1, 1, 1, 1, 1], 2023),
  ([18, 4, 2, 2, 1, 1, 1, 1, 1], 1511),
  ([18, 4, 2, 2, 2, 1, 1, 1], 1447),
  ([18, 4, 2, 2, 2, 2, 1], 1443),
  ([18, 4, 3, 1, 1, 1, 1, 1, 1], 1767),
  ([18, 4, 3, 2, 1, 1, 1, 1], 1383),
  ([18, 4, 3, 2, 2, 1, 1], 1365),
  ([18, 4, 3, 2, 2, 2], 1362),
  ([18, 4, 3, 3, 1, 1, 1], 1685)
]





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


/-- Certificate rows 6500..6841. -/
def data13 : List Row := [
  ([18, 4, 3, 3, 2, 1], 1353),
  ([18, 4, 3, 3, 3], 67111232),
  ([18, 4, 4, 1, 1, 1, 1, 1], 1255),
  ([18, 4, 4, 2, 1, 1, 1], 1191),
  ([18, 4, 4, 2, 2, 1], 1187),
  ([18, 4, 4, 3, 1, 1], 1173),
  ([18, 4, 4, 3, 2], 1170),
  ([18, 4, 4, 4, 1], 1161),
  ([18, 5, 1, 1, 1, 1, 1, 1, 1, 1], 14567),
  ([18, 5, 2, 1, 1, 1, 1, 1, 1], 999),
  ([18, 5, 2, 2, 1, 1, 1, 1], 935),
  ([18, 5, 2, 2, 2, 1, 1], 931),
  ([18, 5, 2, 2, 2, 2], 5202),
  ([18, 5, 3, 1, 1, 1, 1, 1], 743),
  ([18, 5, 3, 2, 1, 1, 1], 679),
  ([18, 5, 3, 2, 2, 1], 675),
  ([18, 5, 3, 3, 1, 1], 661),
  ([18, 5, 3, 3, 2], 658),
  ([18, 5, 4, 1, 1, 1, 1], 615),
  ([18, 5, 4, 2, 1, 1], 597),
  ([18, 5, 4, 2, 2], 594),
  ([18, 5, 4, 3, 1], 585),
  ([18, 5, 4, 4], 33555584),
  ([18, 5, 5, 1, 1, 1], 551),
  ([18, 5, 5, 2, 1], 547),
  ([18, 5, 5, 3], 33555072),
  ([18, 6, 1, 1, 1, 1, 1, 1, 1], 12519),
  ([18, 6, 2, 1, 1, 1, 1, 1], 487),
  ([18, 6, 2, 2, 1, 1, 1], 423),
  ([18, 6, 2, 2, 2, 1], 419),
  ([18, 6, 3, 1, 1, 1, 1], 359),
  ([18, 6, 3, 2, 1, 1], 341),
  ([18, 6, 3, 2, 2], 338),
  ([18, 6, 3, 3, 1], 329),
  ([18, 6, 4, 1, 1, 1], 295),
  ([18, 6, 4, 2, 1], 291),
  ([18, 6, 4, 3], 17827840),
  ([18, 6, 5, 1, 1], 277),
  ([18, 6, 5, 2], 274),
  ([18, 6, 6, 1], 265),
  ([18, 7, 1, 1, 1, 1, 1, 1], 8423),
  ([18, 7, 2, 1, 1, 1, 1], 4199),
  ([18, 7, 2, 2, 1, 1], 4181),
  ([18, 7, 2, 2, 2], 4178),
  ([18, 7, 3, 1, 1, 1], 2087),
  ([18, 7, 3, 2, 1], 2083),
  ([18, 7, 3, 3], 8390912),
  ([18, 7, 4, 1, 1], 1045),
  ([18, 7, 4, 2], 1042),
  ([18, 7, 5, 1], 521),
  ([18, 7, 6], 8388864),
  ([18, 8, 1, 1, 1, 1, 1], 231),
  ([18, 8, 2, 1, 1, 1], 167),
  ([18, 8, 2, 2, 1], 163),
  ([18, 8, 3, 1, 1], 149),
  ([18, 8, 3, 2], 146),
  ([18, 8, 4, 1], 137),
  ([18, 8, 5], 4194816),
  ([18, 9, 1, 1, 1, 1], 103),
  ([18, 9, 2, 1, 1], 85),
  ([18, 9, 2, 2], 82),
  ([18, 9, 3, 1], 73),
  ([18, 9, 4], 2098176),
  ([18, 10, 1, 1, 1], 39),
  ([18, 10, 2, 1], 35),
  ([18, 10, 3], 1050624),
  ([18, 11, 1, 1], 21),
  ([18, 11, 2], 18),
  ([18, 12, 1], 9),
  ([18, 13], 131072),
  ([19, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 32711),
  ([19, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 16327),
  ([19, 2, 2, 1, 1, 1, 1, 1, 1, 1, 1], 8135),
  ([19, 2, 2, 2, 1, 1, 1, 1, 1, 1], 6087),
  ([19, 2, 2, 2, 2, 1, 1, 1, 1], 5575),
  ([19, 2, 2, 2, 2, 2, 1, 1], 5541),
  ([19, 2, 2, 2, 2, 2, 2], 5538),
  ([19, 3, 1, 1, 1, 1, 1, 1, 1, 1, 1], 16071),
  ([19, 3, 2, 1, 1, 1, 1, 1, 1, 1], 4039),
  ([19, 3, 2, 2, 1, 1, 1, 1, 1], 3015),
  ([19, 3, 2, 2, 2, 1, 1, 1], 2981),
  ([19, 3, 2, 2, 2, 2, 1], 2978),
  ([19, 3, 3, 1, 1, 1, 1, 1, 1], 3783),
  ([19, 3, 3, 2, 1, 1, 1, 1], 2503),
  ([19, 3, 3, 2, 2, 1, 1], 2469),
  ([19, 3, 3, 2, 2, 2], 2466),
  ([19, 3, 3, 3, 1, 1, 1], 2375),
  ([19, 3, 3, 3, 2, 1], 2371),
  ([19, 3, 3, 3, 3], 2376),
  ([19, 4, 1, 1, 1, 1, 1, 1, 1, 1], 15559),
  ([19, 4, 2, 1, 1, 1, 1, 1, 1], 1991),
  ([19, 4, 2, 2, 1, 1, 1, 1], 1479),
  ([19, 4, 2, 2, 2, 1, 1], 1445),
  ([19, 4, 2, 2, 2, 2], 1442),
  ([19, 4, 3, 1, 1, 1, 1, 1], 1735),
  ([19, 4, 3, 2, 1, 1, 1], 1351),
  ([19, 4, 3, 2, 2, 1], 1347),
  ([19, 4, 3, 3, 1, 1], 1681),
  ([19, 4, 3, 3, 2], 1352),
  ([19, 4, 4, 1, 1, 1, 1], 1223),
  ([19, 4, 4, 2, 1, 1], 1189),
  ([19, 4, 4, 2, 2], 1186),
  ([19, 4, 4, 3, 1], 1169),
  ([19, 4, 4, 4], 1160),
  ([19, 5, 1, 1, 1, 1, 1, 1, 1], 14535),
  ([19, 5, 2, 1, 1, 1, 1, 1], 967),
  ([19, 5, 2, 2, 1, 1, 1], 933),
  ([19, 5, 2, 2, 2, 1], 930),
  ([19, 5, 3, 1, 1, 1, 1], 711),
  ([19, 5, 3, 2, 1, 1], 677),
  ([19, 5, 3, 2, 2], 674),
  ([19, 5, 3, 3, 1], 657),
  ([19, 5, 4, 1, 1, 1], 583),
  ([19, 5, 4, 2, 1], 579),
  ([19, 5, 4, 3], 584),
  ([19, 5, 5, 1, 1], 549),
  ([19, 5, 5, 2], 546),
  ([19, 6, 1, 1, 1, 1, 1, 1], 12487),
  ([19, 6, 2, 1, 1, 1, 1], 455),
  ([19, 6, 2, 2, 1, 1], 421),
  ([19, 6, 2, 2, 2], 418),
  ([19, 6, 3, 1, 1, 1], 327),
  ([19, 6, 3, 2, 1], 323),
  ([19, 6, 3, 3], 328),
  ([19, 6, 4, 1, 1], 293),
  ([19, 6, 4, 2], 290),
  ([19, 6, 5, 1], 273),
  ([19, 6, 6], 264),
  ([19, 7, 1, 1, 1, 1, 1], 8391),
  ([19, 7, 2, 1, 1, 1], 4167),
  ([19, 7, 2, 2, 1], 4163),
  ([19, 7, 3, 1, 1], 2085),
  ([19, 7, 3, 2], 2082),
  ([19, 7, 4, 1], 1041),
  ([19, 7, 5], 520),
  ([19, 8, 1, 1, 1, 1], 199),
  ([19, 8, 2, 1, 1], 165),
  ([19, 8, 2, 2], 162),
  ([19, 8, 3, 1], 145),
  ([19, 8, 4], 136),
  ([19, 9, 1, 1, 1], 71),
  ([19, 9, 2, 1], 67),
  ([19, 9, 3], 72),
  ([19, 10, 1, 1], 37),
  ([19, 10, 2], 34),
  ([19, 11, 1], 17),
  ([19, 12], 8),
  ([20, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 32647),
  ([20, 2, 1, 1, 1, 1, 1, 1, 1, 1, 1], 16263),
  ([20, 2, 2, 1, 1, 1, 1, 1, 1, 1], 8071),
  ([20, 2, 2, 2, 1, 1, 1, 1, 1], 6023),
  ([20, 2, 2, 2, 2, 1, 1, 1], 5511),
  ([20, 2, 2, 2, 2, 2, 1], 5507),
  ([20, 3, 1, 1, 1, 1, 1, 1, 1, 1], 16007),
  ([20, 3, 2, 1, 1, 1, 1, 1, 1], 3975),
  ([20, 3, 2, 2, 1, 1, 1, 1], 2951),
  ([20, 3, 2, 2, 2, 1, 1], 2947),
  ([20, 3, 2, 2, 2, 2], 5442),
  ([20, 3, 3, 1, 1, 1, 1, 1], 3719),
  ([20, 3, 3, 2, 1, 1, 1], 2439),
  ([20, 3, 3, 2, 2, 1], 2435),
  ([20, 3, 3, 3, 1, 1], 2373),
  ([20, 3, 3, 3, 2], 2370),
  ([20, 4, 1, 1, 1, 1, 1, 1, 1], 15495),
  ([20, 4, 2, 1, 1, 1, 1, 1], 1927),
  ([20, 4, 2, 2, 1, 1, 1], 1415),
  ([20, 4, 2, 2, 2, 1], 1411),
  ([20, 4, 3, 1, 1, 1, 1], 1671),
  ([20, 4, 3, 2, 1, 1], 1349),
  ([20, 4, 3, 2, 2], 1346),
  ([20, 4, 3, 3, 1], 1680),
  ([20, 4, 4, 1, 1, 1], 1159),
  ([20, 4, 4, 2, 1], 1155),
  ([20, 4, 4, 3], 1168),
  ([20, 5, 1, 1, 1, 1, 1, 1], 14471),
  ([20, 5, 2, 1, 1, 1, 1], 903),
  ([20, 5, 2, 2, 1, 1], 899),
  ([20, 5, 2, 2, 2], 5186),
  ([20, 5, 3, 1, 1, 1], 647),
  ([20, 5, 3, 2, 1], 643),
  ([20, 5, 3, 3], 656),
  ([20, 5, 4, 1, 1], 581),
  ([20, 5, 4, 2], 578),
  ([20, 5, 5, 1], 545),
  ([20, 6, 1, 1, 1, 1, 1], 12423),
  ([20, 6, 2, 1, 1, 1], 391),
  ([20, 6, 2, 2, 1], 387),
  ([20, 6, 3, 1, 1], 325),
  ([20, 6, 3, 2], 322),
  ([20, 6, 4, 1], 289),
  ([20, 6, 5], 272),
  ([20, 7, 1, 1, 1, 1], 8327),
  ([20, 7, 2, 1, 1], 4165),
  ([20, 7, 2, 2], 4162),
  ([20, 7, 3, 1], 2081),
  ([20, 7, 4], 1040),
  ([20, 8, 1, 1, 1], 135),
  ([20, 8, 2, 1], 131),
  ([20, 8, 3], 144),
  ([20, 9, 1, 1], 69),
  ([20, 9, 2], 66),
  ([20, 10, 1], 33),
  ([20, 11], 16),
  ([21, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], 32519),
  ([21, 2, 1, 1, 1, 1, 1, 1, 1, 1], 16261),
  ([21, 2, 2, 1, 1, 1, 1, 1, 1], 8069),
  ([21, 2, 2, 2, 1, 1, 1, 1], 6021),
  ([21, 2, 2, 2, 2, 1, 1], 5509),
  ([21, 2, 2, 2, 2, 2], 5506),
  ([21, 3, 1, 1, 1, 1, 1, 1, 1], 16005),
  ([21, 3, 2, 1, 1, 1, 1, 1], 3973),
  ([21, 3, 2, 2, 1, 1, 1], 2949),
  ([21, 3, 2, 2, 2, 1], 2946),
  ([21, 3, 3, 1, 1, 1, 1], 3717),
  ([21, 3, 3, 2, 1, 1], 2437),
  ([21, 3, 3, 2, 2], 2434),
  ([21, 3, 3, 3, 1], 2369),
  ([21, 4, 1, 1, 1, 1, 1, 1], 15493),
  ([21, 4, 2, 1, 1, 1, 1], 1925),
  ([21, 4, 2, 2, 1, 1], 1413),
  ([21, 4, 2, 2, 2], 1410),
  ([21, 4, 3, 1, 1, 1], 1669),
  ([21, 4, 3, 2, 1], 1345),
  ([21, 4, 3, 3], 2336),
  ([21, 4, 4, 1, 1], 1157),
  ([21, 4, 4, 2], 1154),
  ([21, 5, 1, 1, 1, 1, 1], 14469),
  ([21, 5, 2, 1, 1, 1], 901),
  ([21, 5, 2, 2, 1], 898),
  ([21, 5, 3, 1, 1], 645),
  ([21, 5, 3, 2], 642),
  ([21, 5, 4, 1], 577),
  ([21, 5, 5], 544),
  ([21, 6, 1, 1, 1, 1], 12421),
  ([21, 6, 2, 1, 1], 389),
  ([21, 6, 2, 2], 386),
  ([21, 6, 3, 1], 321),
  ([21, 6, 4], 288),
  ([21, 7, 1, 1, 1], 8325),
  ([21, 7, 2, 1], 4161),
  ([21, 7, 3], 2080),
  ([21, 8, 1, 1], 133),
  ([21, 8, 2], 130),
  ([21, 9, 1], 65),
  ([21, 10], 32),
  ([22, 1, 1, 1, 1, 1, 1, 1, 1, 1], 16135),
  ([22, 2, 1, 1, 1, 1, 1, 1, 1], 7943),
  ([22, 2, 2, 1, 1, 1, 1, 1], 5895),
  ([22, 2, 2, 2, 1, 1, 1], 5383),
  ([22, 2, 2, 2, 2, 1], 5379),
  ([22, 3, 1, 1, 1, 1, 1, 1], 3847),
  ([22, 3, 2, 1, 1, 1, 1], 2823),
  ([22, 3, 2, 2, 1, 1], 2819),
  ([22, 3, 2, 2, 2], 5440),
  ([22, 3, 3, 1, 1, 1], 2311),
  ([22, 3, 3, 2, 1], 2307),
  ([22, 3, 3, 3], 2368),
  ([22, 4, 1, 1, 1, 1, 1], 1799),
  ([22, 4, 2, 1, 1, 1], 1287),
  ([22, 4, 2, 2, 1], 1283),
  ([22, 4, 3, 1, 1], 1665),
  ([22, 4, 3, 2], 1344),
  ([22, 4, 4, 1], 1153),
  ([22, 5, 1, 1, 1, 1], 775),
  ([22, 5, 2, 1, 1], 771),
  ([22, 5, 2, 2], 5184),
  ([22, 5, 3, 1], 641),
  ([22, 5, 4], 576),
  ([22, 6, 1, 1, 1], 263),
  ([22, 6, 2, 1], 259),
  ([22, 6, 3], 320),
  ([22, 7, 1, 1], 8321),
  ([22, 7, 2], 4160),
  ([22, 8, 1], 129),
  ([22, 9], 64),
  ([23, 1, 1, 1, 1, 1, 1, 1, 1], 15879),
  ([23, 2, 1, 1, 1, 1, 1, 1], 7687),
  ([23, 2, 2, 1, 1, 1, 1], 5639),
  ([23, 2, 2, 2, 1, 1], 5381),
  ([23, 2, 2, 2, 2], 5378),
  ([23, 3, 1, 1, 1, 1, 1], 3591),
  ([23, 3, 2, 1, 1, 1], 2567),
  ([23, 3, 2, 2, 1], 2563),
  ([23, 3, 3, 1, 1], 2309),
  ([23, 3, 3, 2], 2306),
  ([23, 4, 1, 1, 1, 1], 1543),
  ([23, 4, 2, 1, 1], 1285),
  ([23, 4, 2, 2], 1282),
  ([23, 4, 3, 1], 1664),
  ([23, 4, 4], 1152),
  ([23, 5, 1, 1, 1], 519),
  ([23, 5, 2, 1], 515),
  ([23, 5, 3], 640),
  ([23, 6, 1, 1], 261),
  ([23, 6, 2], 258),
  ([23, 7, 1], 8320),
  ([23, 8], 128),
  ([24, 1, 1, 1, 1, 1, 1, 1], 15367),
  ([24, 2, 1, 1, 1, 1, 1], 7175),
  ([24, 2, 2, 1, 1, 1], 5127),
  ([24, 2, 2, 2, 1], 5123),
  ([24, 3, 1, 1, 1, 1], 3079),
  ([24, 3, 2, 1, 1], 2565),
  ([24, 3, 2, 2], 2562),
  ([24, 3, 3, 1], 2305),
  ([24, 4, 1, 1, 1], 1031),
  ([24, 4, 2, 1], 1027),
  ([24, 4, 3], 67110912),
  ([24, 5, 1, 1], 517),
  ([24, 5, 2], 514),
  ([24, 6, 1], 257),
  ([24, 7], 8388608),
  ([25, 1, 1, 1, 1, 1, 1], 14343),
  ([25, 2, 1, 1, 1, 1], 6151),
  ([25, 2, 2, 1, 1], 5125),
  ([25, 2, 2, 2], 5122),
  ([25, 3, 1, 1, 1], 2055),
  ([25, 3, 2, 1], 2051),
  ([25, 3, 3], 2304),
  ([25, 4, 1, 1], 1029),
  ([25, 4, 2], 1026),
  ([25, 5, 1], 513),
  ([25, 6], 256),
  ([26, 1, 1, 1, 1, 1], 12295),
  ([26, 2, 1, 1, 1], 4103),
  ([26, 2, 2, 1], 4099),
  ([26, 3, 1, 1], 2053),
  ([26, 3, 2], 2050),
  ([26, 4, 1], 1025),
  ([26, 5], 512),
  ([27, 1, 1, 1, 1], 8199),
  ([27, 2, 1, 1], 4101),
  ([27, 2, 2], 4098),
  ([27, 3, 1], 2049),
  ([27, 4], 1024),
  ([28, 1, 1, 1], 7),
  ([28, 2, 1], 3),
  ([28, 3], 2048),
  ([29, 1, 1], 5),
  ([29, 2], 2),
  ([30, 1], 1),
  ([31], 0)
]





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


/-- The certificate as one list: 6,842 `(partition, cut mask)` rows. -/
def certificate : List Row :=
  data00 ++ data01 ++ data02 ++ data03 ++ data04 ++ data05 ++ data06 ++
  data07 ++ data08 ++ data09 ++ data10 ++ data11 ++ data12 ++ data13




















/-! ## The coverage theorem -/


/-- A list of natural numbers is a connected partition type of `Li.T` if it is
the decreasing list of connected-component sizes of the spanning subgraph of
`Li.T` obtained by deleting some set of cut edges.  `cutGraph mask` is that
subgraph, and `componentCard` counts the vertices in a connected component. -/
def ConnectedPartitionType (p : List Nat) : Prop :=
  ∃ (mask : Nat) (C : List ((cutGraph mask).ConnectedComponent)),
    C.Nodup ∧
    (∀ D : (cutGraph mask).ConnectedComponent, D ∈ C) ∧
    p = sortDesc (C.map (componentCard (cutGraph mask)))

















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


/-- Every element of `partsAuxF fuel n k` sums to `n`. -/
theorem partsAuxF_sum : ∀ (fuel n k : Nat) (p : List Nat),
    p ∈ partsAuxF fuel n k → p.sum = n := by
  intro fuel
  induction fuel with
  | zero =>
    intro n k p hp
    by_cases hn : n = 0
    · subst hn
      simp [partsAuxF] at hp
      subst hp
      rfl
    · simp [partsAuxF, hn] at hp
  | succ fuel ih =>
    intro n k p hp
    cases n with
    | zero =>
      simp [partsAuxF] at hp
      subst hp
      rfl
    | succ n =>
      cases k with
      | zero =>
        simp [partsAuxF] at hp
      | succ k =>
        simp only [partsAuxF, List.mem_append] at hp
        rcases hp with hp | hp
        · have h := ih (n + 1) k p hp
          omega
        · by_cases hk : k < n + 1
          · rw [if_pos hk] at hp
            rcases List.mem_map.mp hp with ⟨l, hl, rfl⟩
            have h := ih (n - k) (k + 1) l hl
            simp only [List.sum_cons]
            omega
          · rw [if_neg hk] at hp
            simp at hp



/-- Every entry of every element of `partsAuxF fuel n k` is positive. -/
theorem partsAuxF_pos : ∀ (fuel n k : Nat) (p : List Nat),
    p ∈ partsAuxF fuel n k → ∀ x ∈ p, 0 < x := by
  intro fuel
  induction fuel with
  | zero =>
    intro n k p hp x hx
    by_cases hn : n = 0
    · subst hn
      simp [partsAuxF] at hp
      subst hp
      simp at hx
    · simp [partsAuxF, hn] at hp
  | succ fuel ih =>
    intro n k p hp x hx
    cases n with
    | zero =>
      simp [partsAuxF] at hp
      subst hp
      simp at hx
    | succ n =>
      cases k with
      | zero =>
        simp [partsAuxF] at hp
      | succ k =>
        simp only [partsAuxF, List.mem_append] at hp
        rcases hp with hp | hp
        · exact ih (n + 1) k p hp x hx
        · by_cases hk : k < n + 1
          · rw [if_pos hk] at hp
            rcases List.mem_map.mp hp with ⟨l, hl, rfl⟩
            rcases List.mem_cons.mp hx with rfl | hx
            · omega
            · exact ih (n - k) (k + 1) l hl x hx
          · rw [if_neg hk] at hp
            simp at hp



/-- Every entry of every element of `partsAuxF fuel n k` is at most `k`. -/
theorem partsAuxF_bound : ∀ (fuel n k : Nat) (p : List Nat),
    p ∈ partsAuxF fuel n k → ∀ x ∈ p, x ≤ k := by
  intro fuel
  induction fuel with
  | zero =>
    intro n k p hp x hx
    by_cases hn : n = 0
    · subst hn
      simp [partsAuxF] at hp
      subst hp
      simp at hx
    · simp [partsAuxF, hn] at hp
  | succ fuel ih =>
    intro n k p hp x hx
    cases n with
    | zero =>
      simp [partsAuxF] at hp
      subst hp
      simp at hx
    | succ n =>
      cases k with
      | zero =>
        simp [partsAuxF] at hp
      | succ k =>
        simp only [partsAuxF, List.mem_append] at hp
        rcases hp with hp | hp
        · have h := ih (n + 1) k p hp x hx
          omega
        · by_cases hk : k < n + 1
          · rw [if_pos hk] at hp
            rcases List.mem_map.mp hp with ⟨l, hl, rfl⟩
            rcases List.mem_cons.mp hx with rfl | hx
            · omega
            · have h := ih (n - k) (k + 1) l hl x hx
              omega
          · rw [if_neg hk] at hp
            simp at hp



/-- Every element of `partsAuxF fuel n k` is a decreasing list. -/
theorem partsAuxF_pairwise : ∀ (fuel n k : Nat) (p : List Nat),
    p ∈ partsAuxF fuel n k → p.Pairwise (· ≥ ·) := by
  intro fuel
  induction fuel with
  | zero =>
    intro n k p hp
    by_cases hn : n = 0
    · subst hn
      simp [partsAuxF] at hp
      subst hp
      simp
    · simp [partsAuxF, hn] at hp
  | succ fuel ih =>
    intro n k p hp
    cases n with
    | zero =>
      simp [partsAuxF] at hp
      subst hp
      simp
    | succ n =>
      cases k with
      | zero =>
        simp [partsAuxF] at hp
      | succ k =>
        simp only [partsAuxF, List.mem_append] at hp
        rcases hp with hp | hp
        · exact ih (n + 1) k p hp
        · by_cases hk : k < n + 1
          · rw [if_pos hk] at hp
            rcases List.mem_map.mp hp with ⟨l, hl, rfl⟩
            rw [List.pairwise_cons]
            refine ⟨?_, ih (n - k) (k + 1) l hl⟩
            intro y hy
            have h := partsAuxF_bound fuel (n - k) (k + 1) l hl y hy
            omega
          · rw [if_neg hk] at hp
            simp at hp



/-- Soundness of the enumeration: every element of `partsAuxF fuel n k` is an
integer partition of `n`. -/
theorem partsAuxF_isPartitionOf {fuel n k : Nat} {p : List Nat}
    (hp : p ∈ partsAuxF fuel n k) : IsPartitionOf n p :=
  ⟨partsAuxF_sum fuel n k p hp, partsAuxF_pos fuel n k p hp,
    partsAuxF_pairwise fuel n k p hp⟩


/-! ## Duplicate-freeness -/




/-! ## The partition count for `31` -/








/-- Every row of the enumeration is an integer partition of `31`. -/
theorem partsAux_sound_31 {p : List Nat} (hp : p ∈ partsAux 31 31) :
    IsPartitionOf 31 p :=
  partsAuxF_isPartitionOf hp



/-- The rows of `partsAux 31 31` are exactly the integer partitions of `31`:
the enumeration is both sound and complete. -/
theorem mem_partsAux_31_iff {p : List Nat} :
    p ∈ partsAux 31 31 ↔ IsPartitionOf 31 p :=
  ⟨partsAux_sound_31, partsAux_complete_31⟩






/-- The type of integer partitions of `31` is finite, with underlying finset
the duplicate-free enumeration `partsAux 31 31`. -/
instance partitionsFintype : Fintype {p : List Nat // IsPartitionOf 31 p} :=
  Fintype.subtype (partsAux 31 31).toFinset (fun p => by
    rw [List.mem_toFinset]
    exact mem_partsAux_31_iff)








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


/-- The 33 connected triples of `Li.T` as `List ℕ`s, ordered `a < b < c`. -/
def allTriples : List (List ℕ) :=
  [ [0, 1, 2], [0, 1, 4], [0, 1, 16], [0, 2, 3], [0, 2, 4], [0, 2, 16],
    [0, 4, 5], [0, 4, 16], [0, 16, 17],
    [4, 5, 6], [5, 6, 7], [6, 7, 8], [7, 8, 9], [7, 8, 15],
    [8, 9, 10], [8, 9, 15], [9, 10, 11], [10, 11, 12], [11, 12, 13], [12, 13, 14],
    [16, 17, 18], [17, 18, 19], [18, 19, 20], [19, 20, 21], [20, 21, 22],
    [21, 22, 23], [22, 23, 24], [23, 24, 25], [24, 25, 26], [25, 26, 27],
    [26, 27, 28], [27, 28, 29], [28, 29, 30] ]



theorem allTriples_card : allTriples.length = 33 := rfl



/-- The 8 good connected triples of `Li.T`. -/
def goodTriples : List (List ℕ) :=
  [ [0, 1, 16], [16, 17, 18], [18, 19, 20], [20, 21, 22],
    [22, 23, 24], [24, 25, 26], [26, 27, 28], [28, 29, 30] ]



theorem goodTriples_card : goodTriples.length = 8 := rfl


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


/-- All vertices of a walk `p` lie in `S`. -/
def WalkIn (S : Finset (Fin 31)) {u v : Fin 31} (p : Li.T.Walk u v) : Prop :=
  ∀ x ∈ p.support, x ∈ S



/-- `S` spans a connected subgraph of `Li.T`. -/
def ConnIn (S : Finset (Fin 31)) : Prop :=
  S.Nonempty ∧ ∀ u ∈ S, ∀ v ∈ S, ∃ p : Li.T.Walk u v, WalkIn S p



/-- A two-element vertex set that spans a connected subgraph of `Li.T` is an edge. -/
theorem conn2_adj {S : Finset (Fin 31)} (hS : S.card = 2) (hC : ConnIn S) :
    ∃ u v, S = {u, v} ∧ Li.T.Adj u v := by
  obtain ⟨hne, hconn⟩ := hC
  obtain ⟨u, hu⟩ := hne
  have hrest : (S.erase u).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro he
    have : S.card = 1 := by
      rw [← Finset.card_erase_add_one hu, he, Finset.card_empty]
    omega
  obtain ⟨v, hv⟩ := hrest
  have hvu : v ≠ u := Finset.ne_of_mem_erase hv
  have hvS : v ∈ S := Finset.mem_of_mem_erase hv
  obtain ⟨p, hp⟩ := hconn u hu v hvS
  have hnil : ¬ p.Nil := by
    intro h0
    have hlen : p.length = 0 := by
      rw [SimpleGraph.Walk.length_eq_zero_iff]; exact h0
    have h1 : p.getVert 0 = p.getVert p.length := by rw [hlen]
    rw [SimpleGraph.Walk.getVert_zero, SimpleGraph.Walk.getVert_length] at h1
    exact hvu h1.symm
  obtain ⟨w, huw, q, hpq⟩ := SimpleGraph.Walk.not_nil_iff.mp hnil
  have hwS : w ∈ S := by rw [hpq] at hp; exact hp w (by simp)
  have hwu : w ≠ u := huw.1.symm
  have hsub : ({u, v} : Finset (Fin 31)) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hu
    · exact hvS
  have hne' : u ≠ v := fun h => hvu h.symm
  have hcard2 : ({u, v} : Finset (Fin 31)).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simp [hne']), Finset.card_singleton]
  have heq : ({u, v} : Finset (Fin 31)) = S := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [hcard2, hS]
  have hwuv : w ∈ ({u, v} : Finset (Fin 31)) := by rw [heq]; exact hwS
  simp only [Finset.mem_insert, Finset.mem_singleton] at hwuv
  have hwv : w = v := by
    rcases hwuv with h | h
    · exact absurd h hwu
    · exact h
  exact ⟨u, v, heq.symm, hwv ▸ huw⟩














/-! ## Perfect matchings as edge lists -/






















/-! ## Connected partitions of type (3, 2^14) -/


/-- A set of vertex sets partitions `Fin 31`: blocks are nonempty, pairwise disjoint, and cover. -/
def IsPartition (P : Finset (Finset (Fin 31))) : Prop :=
  (∀ B ∈ P, B.Nonempty) ∧
  (∀ B ∈ P, ∀ C ∈ P, B ≠ C → Disjoint B C) ∧
  P.biUnion id = Finset.univ



/-- `P` has exactly one block of size 3 and all other blocks have size 2. -/
def IsType325 (P : Finset (Finset (Fin 31))) : Prop :=
  (P.filter (fun B => B.card = 3)).card = 1 ∧
  (∀ B ∈ P, B.card = 3 ∨ B.card = 2)



/-- A connected partition of type `(3, 2^14)` of `Li.T`. -/
def Partition325 (P : Finset (Finset (Fin 31))) : Prop :=
  IsPartition P ∧ IsType325 P ∧ (∀ B ∈ P, ConnIn B)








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


/-- A two-element vertex set that is an edge of `Li.T`. -/
def IsBlock2 (B : Finset (Fin 31)) : Prop :=
  B.card = 2 ∧ ∃ u v, B = {u, v} ∧ Li.T.Adj u v



/-- `M` is a perfect matching of `H` inside `Li.T`: its members are two-element
edges, they are pairwise disjoint and their union is `H`. -/
def IsMatchingOf (M : Finset (Finset (Fin 31))) (H : Finset (Fin 31)) : Prop :=
  (∀ B ∈ M, IsBlock2 B) ∧
  (∀ B ∈ M, B ⊆ H) ∧
  (∀ B ∈ M, ∀ C ∈ M, B ≠ C → Disjoint B C) ∧
  M.biUnion id = H



/-- Every block of a two-element block containing `v` gives a partner of `v`. -/
theorem IsBlock2.exists_partner {B : Finset (Fin 31)} (hB : IsBlock2 B) {v : Fin 31}
    (hv : v ∈ B) : ∃ w, B = {v, w} ∧ Li.T.Adj v w := by
  obtain ⟨-, u, w, rfl, hadj⟩ := hB
  simp only [Finset.mem_insert, Finset.mem_singleton] at hv
  rcases hv with h | h
  · subst h
    exact ⟨w, rfl, hadj⟩
  · subst h
    exact ⟨u, Finset.pair_comm u v, hadj.symm⟩



/-- Erasing a block of a perfect matching leaves a perfect matching of the
complementary vertex set. -/
theorem IsMatchingOf.erase {H : Finset (Fin 31)} {M : Finset (Finset (Fin 31))}
    (hM : IsMatchingOf M H) {B : Finset (Fin 31)} (hB : B ∈ M) :
    IsMatchingOf (M.erase B) (H \ B) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro C hC; exact hM.1 C (Finset.mem_of_mem_erase hC)
  · intro C hC x hx
    have hC' : C ∈ M := Finset.mem_of_mem_erase hC
    have hCH : C ⊆ H := hM.2.1 C hC'
    have hCB : C ≠ B := fun h => Finset.notMem_erase B M (h ▸ hC)
    have hdisj : Disjoint C B := hM.2.2.1 C hC' B hB hCB
    exact Finset.mem_sdiff.mpr ⟨hCH hx, fun hxB => Finset.disjoint_left.mp hdisj hx hxB⟩
  · intro C hC D hD hne
    exact hM.2.2.1 C (Finset.mem_of_mem_erase hC) D (Finset.mem_of_mem_erase hD) hne
  · have hins : insert B (M.erase B) = M := Finset.insert_erase hB
    have hU : B ∪ (M.erase B).biUnion id = H := by
      have hins' : (insert B (M.erase B)).biUnion id = B ∪ (M.erase B).biUnion id := by
        rw [Finset.biUnion_insert]
        simp
      rw [← hins', hins]
      exact hM.2.2.2
    ext x
    constructor
    · intro hx
      obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.mp hx
      have hC' : C ∈ M := Finset.mem_of_mem_erase hC
      have hCB : C ≠ B := fun h => Finset.notMem_erase B M (h ▸ hC)
      have hdisj : Disjoint C B := hM.2.2.1 C hC' B hB hCB
      exact Finset.mem_sdiff.mpr ⟨hM.2.1 C hC' hxC,
        fun hxB => Finset.disjoint_left.mp hdisj hxC hxB⟩
    · intro hx
      have hx' := Finset.mem_sdiff.mp hx
      have hxU : x ∈ B ∪ (M.erase B).biUnion id := by rw [hU]; exact hx'.1
      rcases Finset.mem_union.mp hxU with h | h
      · exact absurd h hx'.2
      · exact h


/-! ## Uniqueness of perfect matchings in a tree -/


/-- A vertex of maximal rank in a nonempty set has at most one neighbour in the set. -/
theorem exists_unique_nbhd {H : Finset (Fin 31)} (hH : H.Nonempty) :
    ∃ v ∈ H, ∀ w₁ ∈ H, ∀ w₂ ∈ H, Li.T.Adj v w₁ → Li.T.Adj v w₂ → w₁ = w₂ := by
  obtain ⟨v, hvH, hvmax⟩ := Finset.exists_max_image H rankOf hH
  refine ⟨v, hvH, ?_⟩
  intro w₁ h₁ w₂ h₂ ha₁ ha₂
  have hr₁ := rank_change v w₁ ha₁
  have hr₂ := rank_change v w₂ ha₂
  have hm₁ := hvmax w₁ h₁
  have hm₂ := hvmax w₂ h₂
  have hl₁ : rankOf w₁ + 1 = rankOf v := by
    rcases hr₁ with h | h
    · omega
    · exact h
  have hl₂ : rankOf w₂ + 1 = rankOf v := by
    rcases hr₂ with h | h
    · omega
    · exact h
  by_contra hne
  exact unique_lower_neighbor v ⟨w₁, w₂, hne, ha₁.symm, ha₂.symm, hl₁, hl₂⟩



/-- A perfect matching of a subset of a tree is unique. -/
theorem IsMatchingOf.unique {H : Finset (Fin 31)} :
    ∀ {M M' : Finset (Finset (Fin 31))}, IsMatchingOf M H → IsMatchingOf M' H → M = M' := by
  classical
  induction H using Finset.strongInductionOn with
  | _ H ih =>
    intro M M' hM hM'
    by_cases hH : H.Nonempty
    · obtain ⟨v, hvH, hvuniq⟩ := exists_unique_nbhd hH
      have hvM : v ∈ M.biUnion id := by rw [hM.2.2.2]; exact hvH
      have hvM' : v ∈ M'.biUnion id := by rw [hM'.2.2.2]; exact hvH
      obtain ⟨B, hBM, hvB⟩ := Finset.mem_biUnion.mp hvM
      obtain ⟨B', hB'M, hvB'⟩ := Finset.mem_biUnion.mp hvM'
      obtain ⟨w, hBw, hvw⟩ := (hM.1 B hBM).exists_partner hvB
      obtain ⟨w', hB'w', hvw'⟩ := (hM'.1 B' hB'M).exists_partner hvB'
      have hwH : w ∈ H := hM.2.1 B hBM (by rw [hBw]; simp)
      have hw'H : w' ∈ H := hM'.2.1 B' hB'M (by rw [hB'w']; simp)
      have hww' : w = w' := hvuniq w hwH w' hw'H hvw hvw'
      have hBB' : B = B' := by rw [hBw, hB'w', hww']
      have hBsub : B ⊆ H := hM.2.1 B hBM
      have hcardB : B.card = 2 := (hM.1 B hBM).1
      have hcardH : 2 ≤ H.card := hcardB ▸ Finset.card_le_card hBsub
      have hlt : (H \ B).card < H.card := by
        rw [Finset.card_sdiff]
        have hinter : B ∩ H = B := Finset.inter_eq_left.mpr hBsub
        rw [hinter, hcardB]
        omega
      have hssub : (H \ B) ⊂ H := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.sdiff_subset, ?_⟩
        intro heq
        rw [heq] at hlt
        exact Nat.lt_irrefl _ hlt
      have hErase : IsMatchingOf (M.erase B) (H \ B) := hM.erase hBM
      have hErase' : IsMatchingOf (M'.erase B) (H \ B) := by
        rw [hBB']
        exact hM'.erase hB'M
      have huniq := ih (H \ B) hssub hErase hErase'
      have h1 : insert B (M.erase B) = M := Finset.insert_erase hBM
      have h2 : insert B (M'.erase B) = M' := by
        rw [hBB']
        exact Finset.insert_erase hB'M
      calc M = insert B (M.erase B) := h1.symm
        _ = insert B (M'.erase B) := by rw [huniq]
        _ = M' := h2
    · have hH0 : H = ∅ := Finset.not_nonempty_iff_eq_empty.mp hH
      have hMe : M = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro B hB
        have hBsub : B ⊆ H := hM.2.1 B hB
        have hB2 : B.card = 2 := (hM.1 B hB).1
        have hB0 : B = ∅ := by
          rw [hH0] at hBsub
          exact Finset.subset_empty.mp hBsub
        rw [hB0] at hB2
        exact absurd hB2 (by simp)
      have hMe' : M' = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro B hB
        have hBsub : B ⊆ H := hM'.2.1 B hB
        have hB2 : B.card = 2 := (hM'.1 B hB).1
        have hB0 : B = ∅ := by
          rw [hH0] at hBsub
          exact Finset.subset_empty.mp hBsub
        rw [hB0] at hB2
        exact absurd hB2 (by simp)
      rw [hMe, hMe']


/-! ## An exhaustive, kernel-reducible matching search -/




























/-! ## The eight good triples and the finite classification -/


/-- The eight connected triples whose complement has a perfect matching. -/
def goodTripleSets : Finset (Finset (Fin 31)) :=
  [ ({0, 1, 16} : Finset (Fin 31)), {16, 17, 18}, {18, 19, 20}, {20, 21, 22},
    {22, 23, 24}, {24, 25, 26}, {26, 27, 28}, {28, 29, 30} ].toFinset











/-! ## Walks staying inside a vertex set -/


theorem walkIn_nil {S : Finset (Fin 31)} {u : Fin 31} (hu : u ∈ S) :
    LiBridge.WalkIn S (SimpleGraph.Walk.nil (G := Li.T) (u := u)) := by
  intro x hx
  rw [SimpleGraph.Walk.support_nil] at hx
  rw [List.mem_singleton.mp hx]
  exact hu



theorem walkIn_pair {S : Finset (Fin 31)} {u v : Fin 31} (hu : u ∈ S) (hv : v ∈ S)
    (h : Li.T.Adj u v) :
    LiBridge.WalkIn S (SimpleGraph.Walk.cons h (SimpleGraph.Walk.nil (G := Li.T) (u := v))) := by
  intro x hx
  rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil] at hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact hu
  · rw [List.mem_singleton.mp hx']
    exact hv






theorem walkIn_pair_flip {S : Finset (Fin 31)} {u v : Fin 31} (hu : u ∈ S) (hv : v ∈ S)
    (h : Li.T.Adj u v) :
    LiBridge.WalkIn S (SimpleGraph.Walk.cons h.symm (SimpleGraph.Walk.nil (G := Li.T) (u := u))) := by
  intro z hz
  rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil] at hz
  rcases List.mem_cons.mp hz with rfl | hz'
  · exact hv
  · rw [List.mem_singleton.mp hz']
    exact hu



/-- A two-element edge spans a connected subgraph. -/
theorem connIn_pair {u v : Fin 31} (h : Li.T.Adj u v) :
    LiBridge.ConnIn ({u, v} : Finset (Fin 31)) := by
  constructor
  · exact ⟨u, Finset.mem_insert_self u {v}⟩
  · intro x hx y hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl
    · rcases hy with rfl | rfl
      · exact ⟨SimpleGraph.Walk.nil, walkIn_nil (by simp)⟩
      · exact ⟨SimpleGraph.Walk.cons h SimpleGraph.Walk.nil,
          walkIn_pair (by simp) (by simp) h⟩
    · rcases hy with rfl | rfl
      · exact ⟨SimpleGraph.Walk.cons h.symm SimpleGraph.Walk.nil,
          walkIn_pair_flip (by simp) (by simp) h⟩
      · exact ⟨SimpleGraph.Walk.nil, walkIn_nil (by simp)⟩





/-! ## The three-block of a `(3, 2^14)`-partition -/


/-- The union of the size-three blocks (a single block under `Partition325`). -/
noncomputable def threeBlock (P : Finset (Finset (Fin 31))) : Finset (Fin 31) :=
  (P.filter (fun B => B.card = 3)).sup id



theorem threeBlock_eq_of_filter {P : Finset (Finset (Fin 31))} {B : Finset (Fin 31)}
    (h : P.filter (fun B => B.card = 3) = {B}) : threeBlock P = B := by
  unfold threeBlock
  rw [h, Finset.sup_singleton]
  rfl



theorem exists_threeBlock {P : Finset (Finset (Fin 31))} (hP : LiBridge.Partition325 P) :
    ∃ B, P.filter (fun B => B.card = 3) = {B} :=
  Finset.card_eq_one.mp hP.2.1.1



theorem threeBlock_mem {P : Finset (Finset (Fin 31))} (hP : LiBridge.Partition325 P) :
    threeBlock P ∈ P := by
  obtain ⟨B, hB⟩ := exists_threeBlock hP
  have hBmem : B ∈ P.filter (fun B => B.card = 3) := by
    rw [hB]; exact Finset.mem_singleton_self B
  rw [threeBlock_eq_of_filter hB]
  exact (Finset.mem_filter.mp hBmem).1



theorem threeBlock_card {P : Finset (Finset (Fin 31))} (hP : LiBridge.Partition325 P) :
    (threeBlock P).card = 3 := by
  obtain ⟨B, hB⟩ := exists_threeBlock hP
  have hBmem : B ∈ P.filter (fun B => B.card = 3) := by
    rw [hB]; exact Finset.mem_singleton_self B
  rw [threeBlock_eq_of_filter hB]
  exact (Finset.mem_filter.mp hBmem).2



theorem eq_threeBlock_of_partition {P : Finset (Finset (Fin 31))} (hP : LiBridge.Partition325 P)
    {C : Finset (Fin 31)} (hC : C ∈ P) (hcard : C.card = 3) : C = threeBlock P := by
  obtain ⟨B, hB⟩ := exists_threeBlock hP
  have hCmem : C ∈ P.filter (fun B => B.card = 3) := Finset.mem_filter.mpr ⟨hC, hcard⟩
  rw [hB] at hCmem
  have hCB : C = B := by simpa using hCmem
  rw [hCB, threeBlock_eq_of_filter hB]



theorem threeBlock_conn {P : Finset (Finset (Fin 31))} (hP : LiBridge.Partition325 P) :
    LiBridge.ConnIn (threeBlock P) :=
  hP.2.2 (threeBlock P) (threeBlock_mem hP)



/-- The size-two blocks of a `(3, 2^14)`-partition form a perfect matching of the
complement of the three-block. -/
theorem isMatchingOf_erase_threeBlock {P : Finset (Finset (Fin 31))}
    (hP : LiBridge.Partition325 P) :
    IsMatchingOf (P.erase (threeBlock P)) (Finset.univ \ threeBlock P) := by
  classical
  set S := threeBlock P with hSdef
  have hS : S ∈ P := threeBlock_mem hP
  have hS3 : S.card = 3 := threeBlock_card hP
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro B hB
    have hB' : B ∈ P := Finset.mem_of_mem_erase hB
    have hBne : B ≠ S := Finset.ne_of_mem_erase hB
    rcases hP.2.1.2 B hB' with h3 | h2
    · exact absurd (eq_threeBlock_of_partition hP hB' h3) hBne
    · exact ⟨h2, LiBridge.conn2_adj h2 (hP.2.2 B hB')⟩
  · intro B hB x hx
    have hB' : B ∈ P := Finset.mem_of_mem_erase hB
    have hBne : B ≠ S := Finset.ne_of_mem_erase hB
    have hdisj : Disjoint B S := hP.1.2.1 B hB' S hS hBne
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, fun hxS => Finset.disjoint_left.mp hdisj hx hxS⟩
  · intro B hB C hC hne
    exact hP.1.2.1 B (Finset.mem_of_mem_erase hB) C (Finset.mem_of_mem_erase hC) hne
  · have hins : insert S (P.erase S) = P := Finset.insert_erase hS
    have hU : S ∪ (P.erase S).biUnion id = Finset.univ := by
      have hins' : (insert S (P.erase S)).biUnion id = S ∪ (P.erase S).biUnion id := by
        rw [Finset.biUnion_insert]
        simp
      rw [← hins', hins]
      exact hP.1.2.2
    ext x
    constructor
    · intro hx
      obtain ⟨C, hC, hxC⟩ := Finset.mem_biUnion.mp hx
      have hC' : C ∈ P := Finset.mem_of_mem_erase hC
      have hCne : C ≠ S := Finset.ne_of_mem_erase hC
      have hdisj : Disjoint C S := hP.1.2.1 C hC' S hS hCne
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _,
        fun hxS => Finset.disjoint_left.mp hdisj hxC hxS⟩
    · intro hx
      have hx' := Finset.mem_sdiff.mp hx
      have hxU : x ∈ S ∪ (P.erase S).biUnion id := by rw [hU]; exact hx'.1
      rcases Finset.mem_union.mp hxU with h | h
      · exact absurd h hx'.2
      · exact h


/-! ## Building a partition from a connected triple and a matching -/


theorem filter_insert_three {S : Finset (Fin 31)} {M : Finset (Finset (Fin 31))}
    (hS3 : S.card = 3) (hM : IsMatchingOf M (Finset.univ \ S)) :
    (insert S M).filter (fun B => B.card = 3) = {S} := by
  classical
  ext B
  simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hBmem, hBcard⟩
    rcases hBmem with hBS | hBM
    · exact hBS
    · exact absurd hBcard (by have := (hM.1 B hBM).1; omega)
  · rintro rfl
    exact ⟨Or.inl rfl, hS3⟩



theorem threeBlock_insert {S : Finset (Fin 31)} {M : Finset (Finset (Fin 31))}
    (hS3 : S.card = 3) (hM : IsMatchingOf M (Finset.univ \ S)) :
    threeBlock (insert S M) = S :=
  threeBlock_eq_of_filter (filter_insert_three hS3 hM)



/-- A connected triple together with a perfect matching of its complement is a
connected partition of type `(3, 2^14)`. -/
theorem partition_insert_of_matching {S : Finset (Fin 31)} {M : Finset (Finset (Fin 31))}
    (hS3 : S.card = 3) (hSC : LiBridge.ConnIn S)
    (hM : IsMatchingOf M (Finset.univ \ S)) :
    LiBridge.Partition325 (insert S M) := by
  classical
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · intro B hB
    rcases Finset.mem_insert.mp hB with hBS | hBM
    · rw [hBS]; exact Finset.card_pos.mp (by omega)
    · exact Finset.card_pos.mp (by have := (hM.1 B hBM).1; omega)
  · intro B hB C hC hne
    rcases Finset.mem_insert.mp hB with hBS | hBM
    · rcases Finset.mem_insert.mp hC with hCS | hCM
      · exact absurd (hBS.trans hCS.symm) hne
      · rw [hBS, Finset.disjoint_left]
        intro x hx hxC
        exact (Finset.mem_sdiff.mp (hM.2.1 C hCM hxC)).2 hx
    · rcases Finset.mem_insert.mp hC with hCS | hCM
      · rw [hCS, Finset.disjoint_left]
        intro x hxB hx
        exact (Finset.mem_sdiff.mp (hM.2.1 B hBM hxB)).2 hx
      · exact hM.2.2.1 B hBM C hCM hne
  · rw [Finset.biUnion_insert]
    simp only [id]
    rw [hM.2.2.2]
    ext x
    constructor
    · intro hx
      rcases Finset.mem_union.mp hx with h | h
      · exact Finset.mem_univ x
      · exact (Finset.mem_sdiff.mp h).1
    · intro hx
      by_cases hxS : x ∈ S
      · exact Finset.mem_union.mpr (Or.inl hxS)
      · exact Finset.mem_union.mpr (Or.inr (Finset.mem_sdiff.mpr ⟨hx, hxS⟩))
  · rw [filter_insert_three hS3 hM]
    simp
  · intro B hB
    rcases Finset.mem_insert.mp hB with hBS | hBM
    · exact Or.inl (hBS ▸ hS3)
    · exact Or.inr (hM.1 B hBM).1
  · intro B hB
    rcases Finset.mem_insert.mp hB with hBS | hBM
    · rw [hBS]; exact hSC
    · obtain ⟨-, u, v, hBuv, huv⟩ := hM.1 B hBM
      rw [hBuv]
      exact connIn_pair huv


/-! ## The bijection and the count -/


/-- A connected triple whose complement has a perfect matching. -/
def GoodTripleData (S : Finset (Fin 31)) : Prop :=
  S.card = 3 ∧ LiBridge.ConnIn S ∧ ∃ M, IsMatchingOf M (Finset.univ \ S)












noncomputable def partToGood
    (P : {P : Finset (Finset (Fin 31)) // LiBridge.Partition325 P}) :
    {S : Finset (Fin 31) // GoodTripleData S} :=
  ⟨threeBlock P.1, threeBlock_card P.2, threeBlock_conn P.2,
    ⟨P.1.erase (threeBlock P.1), isMatchingOf_erase_threeBlock P.2⟩⟩



noncomputable def goodToPart (S : {S : Finset (Fin 31) // GoodTripleData S}) :
    {P : Finset (Finset (Fin 31)) // LiBridge.Partition325 P} :=
  ⟨insert S.1 (Classical.choose S.2.2.2),
    partition_insert_of_matching S.2.1 S.2.2.1 (Classical.choose_spec S.2.2.2)⟩



theorem partToGood_goodToPart (S : {S : Finset (Fin 31) // GoodTripleData S}) :
    partToGood (goodToPart S) = S := by
  apply Subtype.ext
  exact threeBlock_insert S.2.1 (Classical.choose_spec S.2.2.2)



theorem goodToPart_partToGood
    (P : {P : Finset (Finset (Fin 31)) // LiBridge.Partition325 P}) :
    goodToPart (partToGood P) = P := by
  apply Subtype.ext
  have hM2 : IsMatchingOf (Classical.choose (partToGood P).2.2.2)
      (Finset.univ \ threeBlock P.1) := Classical.choose_spec (partToGood P).2.2.2
  have hM1 : IsMatchingOf (P.1.erase (threeBlock P.1)) (Finset.univ \ threeBlock P.1) :=
    isMatchingOf_erase_threeBlock P.2
  have huniq : Classical.choose (partToGood P).2.2.2 = P.1.erase (threeBlock P.1) :=
    IsMatchingOf.unique hM2 hM1
  show insert (threeBlock P.1) (Classical.choose (partToGood P).2.2.2) = P.1
  rw [huniq]
  exact Finset.insert_erase (threeBlock_mem P.2)



noncomputable def partEquiv :
    {P : Finset (Finset (Fin 31)) // LiBridge.Partition325 P} ≃
      {S : Finset (Fin 31) // GoodTripleData S} where
  toFun := partToGood
  invFun := goodToPart
  left_inv := goodToPart_partToGood
  right_inv := partToGood_goodToPart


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











/-- A connected partition into genuine vertex blocks, with the specified size
multiset. The blocks are nonempty, pairwise disjoint, and cover all 31 vertices. -/
def ConnectedPartitionOfType (p : List Nat) : Prop :=
  ∃ P : Finset (Finset (Fin 31)),
    Li.LiBridge.IsPartition P ∧
    (∀ B ∈ P, Li.LiBridge.ConnIn B) ∧
    P.val.map Finset.card = (p : Multiset Nat)





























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


/-- The five triples `(1,r,-1-r)`, with `r = j + 1`. -/
def colorWeights (j : Fin 5) : Fin 3 → ℚ :=
  ![1, (j.val : ℚ) + 1, -((j.val : ℚ) + 2)]



/-- The exact values, in increasing order of `r`. -/
def values : Fin 5 → ℚ :=
  ![990877086, 172175555938218, 83260158020643396,
    -919551298160859490980, -475047863403291617208270]



/-- The thirty leaf removals, leaving vertex zero. -/
def leafOrder : List (Fin 31) :=
  [30,29,28,27,26,25,24,23,22,21,20,19,18,17,16,
   14,13,12,11,10,9,15,8,7,6,5,4,3,2,1]



/-- The leaf at a numbered step. Only indices below thirty are used. -/
def leaf (i : ℕ) : Fin 31 := leafOrder.getD i 0



/-- Its parent in the actual rooted tree. -/
def parent (i : ℕ) : Fin 31 := Li.parOf (leaf i)



/-- Vertices remaining before step `i`. -/
def active (i : ℕ) : Finset (Fin 31) :=
  Finset.univ \ (leafOrder.take i).toFinset



/-- Each row is the updated parent's three weights for each of five inputs. -/
def updateTable : List (Fin 5 → Fin 3 → ℚ) := [
  ![![-1, -1, -4],
    ![-1, -4, -9],
    ![-1, -9, -16],
    ![-1, -16, -25],
    ![-1, -25, -36]],
  ![![-5, -5, 4],
    ![-13, -20, 15],
    ![-25, -51, 40],
    ![-41, -104, 85],
    ![-61, -185, 156]],
  ![![-1, -1, 20],
    ![-5, 4, 99],
    ![-11, 45, 304],
    ![-19, 176, 725],
    ![-29, 475, 1476]],
  ![![19, 19, 4],
    ![103, 188, 3],
    ![349, 879, -136],
    ![901, 2824, -785],
    ![1951, 7235, -2676]],
  ![![23, 23, -76],
    ![191, 212, -873],
    ![743, 639, -4912],
    ![2039, 464, -18625],
    ![4559, -3625, -55116]],
  ![![-53, -53, -92],
    ![-661, -1364, -1209],
    ![-4273, -12507, -5528],
    ![-18161, -66344, -12515],
    ![-58741, -252785, -5604]],
  ![![-145, -145, 212],
    ![-2573, -3740, 6075],
    ![-18035, -29403, 67120],
    ![-78859, -122704, 422525],
    ![-258389, -321725, 1869156]],
  ![![67, 67, 580],
    ![2335, 7004, 18939],
    ![37717, 147255, 189752],
    ![299821, 1374664, 1007815],
    ![1547431, 8053835, 3480684]],
  ![![647, 647, -268],
    ![25943, 42548, -28017],
    ![337007, 682407, -739888],
    ![2382479, 5230544, -8372425],
    ![11534519, 25140575, -57607596]],
  ![![379, 379, -2588],
    ![14531, -4148, -205473],
    ![-57481, -1208643, -4077656],
    ![-3141881, -23959784, -38065115],
    ![-32467021, -230365385, -220050564]],
  ![![-2209, -2209, -1516],
    ![-209621, -381884, -31149],
    ![-5286299, -12405411, 5064496],
    ![-62024899, -164827984, 135508325],
    ![-450415949, -1262587925, 1576994436]],
  ![![-3725, -3725, 8836],
    ![-413033, -481540, 1774515],
    ![-7340915, -665409, 70766840],
    ![-29319659, 293933704, 1134264415],
    ![314406511, 5632892435, 10278023244]],
  ![![5111, 5111, 14900],
    ![1292975, 2722964, 2683719],
    ![70101431, 190277775, 32025296],
    ![1428198119, 4419779024, -1323070225],
    ![15910915679, 52962148775, -35683793676]],
  ![![20011, 20011, -20444],
    ![5406683, 7953388, -12047817],
    ![222303071, 306380181, -1041516824],
    ![3096708799, 420511576, -29239885715],
    ![17278355099, -98864389985, -413238386724]],
  ![![-433, -433, -80044],
    ![-4094429, -13282268, -40080213],
    ![-735136643, -2457641259, -2114733008],
    ![-28819374139, -104572707664, -17586101875],
    ![-512102776709, -1979800158125, 489516209316]],
  ![![-1, -1, -4],
    ![-1, -4, -9],
    ![-1, -9, -16],
    ![-1, -16, -25],
    ![-1, -25, -36]],
  ![![-5, -5, 4],
    ![-13, -20, 15],
    ![-25, -51, 40],
    ![-41, -104, 85],
    ![-61, -185, 156]],
  ![![-1, -1, 20],
    ![-5, 4, 99],
    ![-11, 45, 304],
    ![-19, 176, 725],
    ![-29, 475, 1476]],
  ![![19, 19, 4],
    ![103, 188, 3],
    ![349, 879, -136],
    ![901, 2824, -785],
    ![1951, 7235, -2676]],
  ![![23, 23, -76],
    ![191, 212, -873],
    ![743, 639, -4912],
    ![2039, 464, -18625],
    ![4559, -3625, -55116]],
  ![![-53, -53, -92],
    ![-661, -1364, -1209],
    ![-4273, -12507, -5528],
    ![-18161, -66344, -12515],
    ![-58741, -252785, -5604]],
  ![![53, 53, -184],
    ![661, 2728, -3627],
    ![4273, 37521, -22112],
    ![18161, 265376, -62575],
    ![58741, 1263925, -33624]],
  ![![-131, -131, -212],
    ![-899, -5932, -10167],
    ![15409, -53517, -167176],
    ![202801, -177656, -1417685],
    ![1230301, 125585, -7935996]],
  ![![-343, -343, 524],
    ![-16099, -22132, 20493],
    ![-220693, -455301, 152432],
    ![-1595341, -4859536, -125725],
    ![-7810411, -33528475, -8135316]],
  ![![181, 181, 1372],
    ![-1639, 8788, 114693],
    ![-302869, -204783, 2703976],
    ![-4985261, -6884264, 32274385],
    ![-41663791, -79728635, 248033316]],
  ![![1553, 1553, -724],
    ![123481, 226108, -21447],
    ![2499193, 7203321, 2030608],
    ![25390121, 109156496, 59347625],
    ![168304681, 1031847625, 728354556]],
  ![![-358957, -358957, -248616664],
    ![-837969933569, -1355242933112, -14011601582457],
    ![-6788199566760347, -11132625832659459, -20518226616382112],
    ![-4856183307062326819, -8861255540564285344, -2366150513498606875],
    ![-901404424459337802329, -1775206099196841850625, 587494007434976082696]],
  ![![-1, -1, -4],
    ![-1, -4, -9],
    ![-1, -9, -16],
    ![-1, -16, -25],
    ![-1, -25, -36]],
  ![![1794785, 1794785, 497233328],
    ![10893609136397, 13552429331120, 70058007912285],
    ![169704989169008675, 189254639155210803, 205182266163821120],
    ![199103515589555399579, 230392644054671418944, 40224558729476316875],
    ![54985669892019605942069, 65682625670283148473125, -15274844193309378150096]],
  ![![-1794785, -1794785, 994466656],
    ![-10893609136397, -27104858662240, 210174023736855],
    ![-169704989169008675, -567763917465632409, 820729064655284480],
    ![-199103515589555399579, -921570576218685675776, 201122793647381584375],
    ![-54985669892019605942069, -328413128351415742365625, -91649065159856268900576]]
]



/-- One numerical parent-weight row. -/
def nextWeights (i : ℕ) : Fin 5 → Fin 3 → ℚ := updateTable.getD i 0



/-- The complete vertex weights after the indicated number of eliminations. -/
def stageWeights : ℕ → Fin 5 → Fin 31 → Fin 3 → ℚ
  | 0, j => fun _ => colorWeights j
  | i + 1, j => Function.update (stageWeights i j) (parent i) (nextWeights i j)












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
private theorem root_weights (j : Fin 5) :
    stageWeights 30 j 0 = nextWeights 29 j := by
  rfl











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


noncomputable def exponent (a b : ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 1 a + Finsupp.single 2 b



def powers : Fin 5 → ℕ × ℕ := ![(14, 1), (11, 3), (8, 5), (5, 7), (2, 9)]



noncomputable def index (i : Fin 5) : Fin 3 →₀ ℕ := exponent (powers i).1 (powers i).2



@[simp] theorem exponent_zero (a b : ℕ) : exponent a b 0 = 0 := by
  simp [exponent]



@[simp] theorem exponent_one (a b : ℕ) : exponent a b 1 = a := by
  simp [exponent]



@[simp] theorem exponent_two (a b : ℕ) : exponent a b 2 = b := by
  simp [exponent]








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


/-- The powers of `e₂` in the five surviving monomials. -/
def powersTwo : Fin 5 → ℕ := ![14, 11, 8, 5, 2]



/-- The powers of `e₃` in the five surviving monomials. -/
def powersThree : Fin 5 → ℕ := ![1, 3, 5, 7, 9]



/-- Exponents of the five monomials, in elementary coordinates. -/
noncomputable def exponents (i : Fin 5) : Fin 3 →₀ ℕ :=
  Finsupp.single 1 (powersTwo i) + Finsupp.single 2 (powersThree i)



/-- `e₂` at the five colour evaluations. -/
def elementaryTwo : Fin 5 → ℚ := ![-3, -7, -13, -21, -31]



/-- `e₃` at the five colour evaluations. -/
def elementaryThree : Fin 5 → ℚ := ![-2, -6, -12, -20, -30]



/-- The elementary coordinates of `(1, r, -1-r)` for `r = 1, ..., 5`. -/
def elementaryWeights (j : Fin 5) : Fin 3 → ℚ :=
  ![0, elementaryTwo j, elementaryThree j]



/-- Positive integer denominators of the five inverse-matrix rows. -/
def denominators : Fin 5 → ℚ :=
  ![87607769991047287581600,
    105129323989256745097920000,
    7569311327226485647050240000,
    408742811670230224940712960000,
    353087408850215073914880000]



/-- Integer numerators of the inverse-matrix rows. Their exactness is proved by
`matrix_identity`; these literals carry no unproved certificate assumption. -/
def numerators : Fin 5 → Fin 5 → ℚ :=
  ![![-1861444452030800, 34709446050, -14631225, 22103, -42],
    ![-181018027182187176800, 3259656637078300, -1273467684475,
      1714374989, -2756236],
    ![-370866128361274837046392, 6319657635842595427, -2207652091019494,
      2590499317162, -3784001263],
    ![-235979106037956016077582968, 3669371941924359836433,
      -1098540895402054251, 1168460256880349, -1610773518501],
    ![-835774920567846949775176, 11040763070606103081, -2906405127959382,
      2893319258362, -3845472813]]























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


/-- The five values to be proved, in increasing order of the exponent of `e₃`. -/
def values : Fin 5 → ℚ := ![29, 83, -6304, -6800, -8384]



/-- These are genuine coefficients in the elementary-symmetric basis. -/
noncomputable def coefficient (i : Fin 5) : ℚ :=
  LiFull.chromECoords.coeff (LiInterpolation.exponents i)














end LiNegativeCoefficient

namespace Li

















end Li
end


end Prove2MeLiChromaticCoefficient.SC


