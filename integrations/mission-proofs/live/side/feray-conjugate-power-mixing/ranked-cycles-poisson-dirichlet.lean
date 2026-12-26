import Definitions.Def_Prove2MeConjugatePower
import Mathlib

/-!
Ported from the solved-conjectures repository,
https://github.com/1337isnot1337/solved-conjectures, commit 63769c62
(directory `lean/Conjectures/`, the 74 modules in the import closure of
`FerayWordConclusions`: FerayConjugatePowerWordFibers, FerayConjugatePowerWordCounting, FerayWordClassMixture, FerayWordParityMixture, FerayWordMixtureVariation, FerayWordCycleFixedSubsets, FerayWordSubsetOrbits, FerayWordCycleTail, FerayWordFactorCycles, FerayWordInputTail, FerayWordMixingReduction, FerayWordMixingLimit, FerayWordMarkedCycle, FerayWordCycleProfile, FerayWordProfileMoments, FerayWordShortMoments, FerayWordParityCharacter, FerayWordCharacterClass, FerayWordCharacterMoment, FerayWordSpectralEstimate, FerayWordCharacterTransfer, FerayWordCharacterBasis, FerayWordParityEnergy, FerayWordStandardCharacter, FerayWordSignedMoments, FerayWordQuadraticModes, FerayWordPairMoments, FerayWordPairStabilizers, FerayWordSignedCharacters, FerayWordQuadraticCharacters, FerayWordMarkedLimit, FerayWordRankedTransfer, FerayWordRankedSticks, FerayWordGridLimit, FerayWordDiscreteCuts, FerayWordSampleLaw, FerayWordHistogram, FerayWordRankedCycles, FerayWordDerangementTerm, FerayWordSharpLeading, FerayWordTruncatedLaw, FerayWordTruncatedSpectrum, FerayWordLowModes, FerayWordHigherModes, FerayWordResidualBound, FerayWordSharpEstimates, FerayWordPairMultiplicity, FerayWordCharacterReality, FerayWordColumnEnergy, FerayWordLargeDegrees, FerayWordMiddleDegrees, FerayWordMarkedSupport, FerayWordStabilizerCoefficient, FerayWordMarkedTrace, FerayWordMarkedExchange, FerayWordMarkedOverlap, FerayWordOverlapBound, FerayWordSupportBounds, FerayWordSupportOrbit, FerayWordSupportSwaps, FerayWordSwapSplitting, FerayWordSupportRestriction, FerayWordSupportCount, FerayWordMiddleSupport, FerayWordSupportWeight, FerayWordMiddleSum, FerayWordSupportUpper, FerayWordConjugateOverlap, FerayWordMarkedRuns, FerayWordRunCount, FerayWordExitWeights, FerayWordSupportCharacter, FerayWordSupportSixth, FerayWordConclusions).
Lean formalization committed by Cinna Davis; written proofs in
`results/feray-conjugate-power-word/` (PROOF.md, SHARP-RATE.md, MIXING-REDUCTION.md).
This file uses only the imports `Definitions.Def_Prove2MeConjugatePower` and `Mathlib`.

Modified for Prove2Me: the modules are concatenated in dependency order
(imports removed), under Lean 4.33.1 / Mathlib 0df444a3. Source edits, all forced by the older Mathlib:
(1) the lemma names `ite_eq_left`, `ite_eq_right`, `dite_eq_left`, `dite_eq_right`, used
    with a condition argument (20 uses, in FerayWordCharacterBasis, PairStabilizers, GridLimit,
    Histogram, RankedCycles, DerangementTerm, TruncatedSpectrum, ResidualBound,
    SupportRestriction, SupportUpper), are replaced by `if_pos`, `if_neg`, `dif_pos`, `dif_neg`;
(2) `Measurable.of_eval` (FerayWordGridLimit) is replaced by `measurable_pi_iff.mpr`;
(3) in FerayWordClassMixture, an `obtain` inside the `invFun` of an equivalence is replaced
    by the projections `.1`/`.2`, so that the `rfl` in `left_inv` still reduces;
(4) in FerayWordCharacterReality, the last step of `class_left_trace` (a `simpa`) is replaced
    by `Fintype.card_eq_nat_card`, `convert` and `Finset.sum_congr`, because the two sides
    carry different (propositionally equal) `Fintype` instances in this Mathlib;
(5) `MeasureTheory.Measure.uniformOfFinset` and `uniformOfFinset_apply` (used in
    FerayWordCycleTail, InputTail, ClassMixture, MixingReduction) do not exist in Mathlib
    0df444a3; a local definition with the same apply formula is added at the top of the code.
The bridge (in `solution`, at the end) is new: the platform's `wordMass`, `rankedCycles`,
`rankedSticks` and `unitUniform` are definitionally the source's, so `solution` is the source
theorem `FerayConjugatePowerWord.Mixture.ranked_cycles_poisson_dirichlet` itself.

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

-- ===== compatibility shim (new, written for this port) =====
-- `MeasureTheory.Measure.uniformOfFinset` and its `_apply` lemma exist in newer Mathlib
-- but not in Mathlib 0df444a3; this is a local definition with the same apply formula.
namespace MeasureTheory.Measure

/-- The uniform probability measure on a finite set (for `s` nonempty). -/
noncomputable def uniformOfFinset {α : Type*} [MeasurableSpace α] (s : Finset α) : Measure α :=
  ((s.card : ENNReal)⁻¹) • ∑ x ∈ s, dirac x

open Classical in
theorem uniformOfFinset_apply {α : Type*} [MeasurableSpace α] [MeasurableSingletonClass α]
    {s : Finset α} (t : Set α) :
    uniformOfFinset s t = ((s.filter (fun x => x ∈ t)).card : ENNReal) / (s.card : ENNReal) := by
  simp only [uniformOfFinset, Measure.smul_apply, Measure.coe_finsetSum, Finset.sum_apply,
    Measure.dirac_apply, Set.indicator, Pi.one_apply, smul_eq_mul]
  rw [Finset.sum_boole, ENNReal.div_eq_inv_mul]

end MeasureTheory.Measure

-- ===== from lean/Conjectures/FerayConjugatePowerWordFibers.lean =====
section
/-!
# Féray's conjugate-power word: exact fiber bijections

This is the finite algebraic reduction in §1 of the existing
results/feray-conjugate-power-word/PROOF.md. It works on permutations of
any type, hence on the finite set used in the conjecture. Probability,
cardinality transfer, character estimates and the limits are not yet proved.
-/
namespace FerayConjugatePowerWord

universe u v

structure Permutation (α : Type u) where
  forward : α → α
  backward : α → α
  left_inv : ∀ x, backward (forward x) = x
  right_inv : ∀ x, forward (backward x) = x

namespace Permutation

attribute [simp] left_inv right_inv

theorem ext {α : Type u} {p q : Permutation α}
    (h : ∀ x, p.forward x = q.forward x) : p = q := by
  cases p with
  | mk f g hl hr =>
    cases q with
    | mk f' g' hl' hr' =>
      have hf : f = f' := funext h
      subst f'
      have hg : g = g' := by
        funext x
        calc
          g x = g (f (g' x)) := by rw [hr' x]
          _ = g' x := hl (g' x)
      subst g'
      rfl

def one (α : Type u) : Permutation α :=
  ⟨id, id, fun _ => rfl, fun _ => rfl⟩

def mul {α : Type u} (p q : Permutation α) : Permutation α :=
  ⟨fun x => p.forward (q.forward x),
   fun x => q.backward (p.backward x),
   fun x => by simp, fun x => by simp⟩

def inv {α : Type u} (p : Permutation α) : Permutation α :=
  ⟨p.backward, p.forward, p.right_inv, p.left_inv⟩

@[simp] theorem one_forward {α : Type u} (x : α) :
    (one α).forward x = x := rfl
@[simp] theorem one_backward {α : Type u} (x : α) :
    (one α).backward x = x := rfl
@[simp] theorem mul_forward {α : Type u} (p q : Permutation α) (x : α) :
    (mul p q).forward x = p.forward (q.forward x) := rfl
@[simp] theorem mul_backward {α : Type u} (p q : Permutation α) (x : α) :
    (mul p q).backward x = q.backward (p.backward x) := rfl
@[simp] theorem inv_forward {α : Type u} (p : Permutation α) (x : α) :
    (inv p).forward x = p.backward x := rfl
@[simp] theorem inv_backward {α : Type u} (p : Permutation α) (x : α) :
    (inv p).backward x = p.forward x := rfl

def square {α : Type u} (p : Permutation α) : Permutation α := mul p p

/-- The convention here is conjugation by the inverse on the left. -/
def conj {α : Type u} (y x : Permutation α) : Permutation α :=
  mul (mul (inv y) x) y

@[simp] theorem conj_one {α : Type u} (x : Permutation α) :
    conj (one α) x = x := by
  apply ext
  intro a
  simp [conj]

theorem conj_comp {α : Type u} (y z x : Permutation α) :
    conj z (conj y x) = conj (mul y z) x := by
  apply ext
  intro a
  simp [conj]

@[simp] theorem conj_inverse {α : Type u} (y x : Permutation α) :
    conj (inv y) (conj y x) = x := by
  apply ext
  intro a
  simp [conj]

@[simp] theorem conj_inverse' {α : Type u} (y x : Permutation α) :
    conj y (conj (inv y) x) = x := by
  apply ext
  intro a
  simp [conj]

theorem square_conj {α : Type u} (y x : Permutation α) :
    square (conj y x) = conj y (square x) := by
  apply ext
  intro a
  simp [square, conj]

/-- Change the base permutation by h and the conjugated target by k. -/
theorem conj_two_changes {α : Type u} (h y k x : Permutation α) :
    conj (mul (mul (inv h) y) k) (conj h x) = conj k (conj y x) := by
  apply ext
  intro a
  simp [conj]

def word {α : Type u} (σ τ : Permutation α) : Permutation α :=
  mul (mul (mul σ τ) (square σ)) (square τ)

/-- Exact identity for the word in Féray's Problem 5. -/
theorem word_change {α : Type u} (σ τ : Permutation α) :
    word σ τ = mul (square (mul σ τ)) (conj τ (mul σ τ)) := by
  apply ext
  intro a
  simp [word, square, conj]

end Permutation

open Permutation

structure Bijection (A : Type u) (B : Type v) where
  toFun : A → B
  invFun : B → A
  left_inv : ∀ x, invFun (toFun x) = x
  right_inv : ∀ y, toFun (invFun y) = y

/-- (σ, τ) ↔ (στ, τ), so the change of generators is a bijection. -/
def changeGenerators (α : Type u) :
    Bijection (Permutation α × Permutation α) (Permutation α × Permutation α) where
  toFun p := (mul p.1 p.2, p.2)
  invFun p := (mul p.1 (inv p.2), p.2)
  left_inv p := by
    apply Prod.ext
    · apply Permutation.ext
      intro a
      simp
    · rfl
  right_inv p := by
    apply Prod.ext
    · apply Permutation.ext
      intro a
      simp
    · rfl

def InClass {α : Type u} (x c : Permutation α) : Prop :=
  ∃ y, x = conj y c

theorem class_preserved {α : Type u} {x c : Permutation α} (h : Permutation α)
    (hc : InClass x c) : InClass (conj h x) c := by
  rcases hc with ⟨y, rfl⟩
  exact ⟨mul y h, conj_comp y h c⟩

/-- Fiber of (X,Y) ↦ (X²,Y⁻¹XY), conditioned on X's conjugacy class. -/
def Fiber {α : Type u} (c a b : Permutation α) :=
  {p : Permutation α × Permutation α //
    InClass p.1 c ∧ square p.1 = a ∧ conj p.2 p.1 = b}

def fiberForward {α : Type u} {c a b : Permutation α}
    (h k : Permutation α) (p : Fiber c a b) :
    Fiber c (conj h a) (conj k b) := by
  refine ⟨(conj h p.val.1, mul (mul (inv h) p.val.2) k), ?_⟩
  exact ⟨class_preserved h p.property.1,
    by rw [square_conj, p.property.2.1],
    by rw [conj_two_changes, p.property.2.2]⟩

def fiberBackward {α : Type u} {c a b : Permutation α}
    (h k : Permutation α) (p : Fiber c (conj h a) (conj k b)) :
    Fiber c a b := by
  let r := fiberForward (inv h) (inv k) p
  exact ⟨r.val, by simpa only [conj_inverse] using r.property⟩

/-- All output pairs in a product of conjugacy classes have bijective
conditional fibers. No probabilistic independence premise is assumed. -/
def fiberBijection {α : Type u} {c a b : Permutation α}
    (h k : Permutation α) :
    Bijection (Fiber c a b) (Fiber c (conj h a) (conj k b)) where
  toFun := fiberForward h k
  invFun := fiberBackward h k
  left_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · change conj (inv h) (conj h p.val.1) = p.val.1
      exact conj_inverse h p.val.1
    · change mul (mul (inv (inv h)) (mul (mul (inv h) p.val.2) k)) (inv k) = p.val.2
      apply Permutation.ext
      intro a
      simp
  right_inv p := by
    apply Subtype.ext
    apply Prod.ext
    · change conj h (conj (inv h) p.val.1) = p.val.1
      exact conj_inverse' h p.val.1
    · change mul (mul (inv h) (mul (mul (inv (inv h)) p.val.2) (inv k))) k = p.val.2
      apply Permutation.ext
      intro a
      simp

theorem fibers_equinumerous {α : Type u} {c a b a' b' : Permutation α}
    (ha : InClass a' a) (hb : InClass b' b) :
    Nonempty (Bijection (Fiber c a b) (Fiber c a' b')) := by
  rcases ha with ⟨h, rfl⟩
  rcases hb with ⟨k, rfl⟩
  exact ⟨fiberBijection h k⟩

/-- Every pair of elements of the two target conjugacy classes occurs. -/
theorem fiber_nonempty {α : Type u} {c a b : Permutation α}
    (ha : InClass a (square c)) (hb : InClass b c) :
    Nonempty (Fiber c a b) := by
  rcases ha with ⟨h, rfl⟩
  rcases hb with ⟨k, rfl⟩
  have base : Fiber c (square c) c :=
    ⟨(c, one α), ⟨⟨one α, (conj_one c).symm⟩, rfl, conj_one c⟩⟩
  exact ⟨fiberForward h k base⟩

/-- Conversely every occupied fiber lies in exactly the claimed product of classes. -/
theorem fiber_support {α : Type u} {c a b : Permutation α}
    (p : Fiber c a b) : InClass a (square c) ∧ InClass b c := by
  rcases p.property with ⟨⟨h, hh⟩, ha, hb⟩
  constructor
  · refine ⟨h, ?_⟩
    rw [← ha, hh, square_conj]
  · refine ⟨mul h p.val.2, ?_⟩
    calc
      b = conj p.val.2 p.val.1 := hb.symm
      _ = conj p.val.2 (conj h c) := congrArg (conj p.val.2) hh
      _ = conj (mul h p.val.2) c := conj_comp h p.val.2 c

end FerayConjugatePowerWord
end

-- ===== from lean/Conjectures/FerayConjugatePowerWordCounting.lean =====
section
/-! Finite counting for the conditional conjugacy-class product in Féray's word. -/

namespace FerayConjugatePowerWord.Counting

variable {α : Type*}

/-- Identify Mathlib permutations with the representation used in the fiber proof. -/
def toCore : Equiv.Perm α ≃ Permutation α where
  toFun p := ⟨p, p.symm, p.left_inv, p.right_inv⟩
  invFun p := ⟨p.forward, p.backward, p.left_inv, p.right_inv⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem toCore_mul (x y : Equiv.Perm α) :
    toCore (x * y) = Permutation.mul (toCore x) (toCore y) :=
  Permutation.ext fun _ => rfl

private theorem toCore_square (x : Equiv.Perm α) :
    toCore (x ^ 2) = Permutation.square (toCore x) := by
  simpa only [pow_two, Permutation.square] using toCore_mul x x

private theorem toCore_conj (y x : Equiv.Perm α) :
    toCore (y⁻¹ * x * y) = Permutation.conj (toCore y) (toCore x) :=
  Permutation.ext fun _ => rfl

def InConjugacyClass (x c : Equiv.Perm α) : Prop := ∃ y : Equiv.Perm α, x = y⁻¹ * c * y

private theorem class_iff (x c : Equiv.Perm α) :
    InConjugacyClass x c ↔ InClass (toCore x) (toCore c) := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨toCore y, toCore_conj y c⟩
  · rintro ⟨y, h⟩
    refine ⟨toCore.symm y, toCore.injective ?_⟩
    simpa only [toCore_conj, Equiv.apply_symm_apply] using h

abbrev Class (c : Equiv.Perm α) := {x : Equiv.Perm α // InConjugacyClass x c}

abbrev Outputs (c : Equiv.Perm α) := Class (c ^ 2) × Class c

/-- In (X,Y) coordinates the two factors are X² and Y⁻¹XY. -/
abbrev JointFiber (c a b : Equiv.Perm α) :=
  {xy : Equiv.Perm α × Equiv.Perm α //
    InConjugacyClass xy.1 c ∧ xy.1 ^ 2 = a ∧ xy.2⁻¹ * xy.1 * xy.2 = b}

private def coreFiber (c a b : Equiv.Perm α) :
    JointFiber c a b ≃ Fiber (toCore c) (toCore a) (toCore b) where
  toFun p := ⟨(toCore p.val.1, toCore p.val.2),
    (class_iff _ _).mp p.property.1,
    (toCore_square _).symm.trans (congrArg toCore p.property.2.1),
    (toCore_conj _ _).symm.trans (congrArg toCore p.property.2.2)⟩
  invFun p := by
    refine ⟨(toCore.symm p.val.1, toCore.symm p.val.2), (class_iff _ _).mpr ?_,
      toCore.injective ?_, toCore.injective ?_⟩
    · simpa only [Equiv.apply_symm_apply] using p.property.1
    · simpa only [toCore_square, Equiv.apply_symm_apply] using p.property.2.1
    · simpa only [toCore_conj, Equiv.apply_symm_apply] using p.property.2.2
  left_inv _ := rfl
  right_inv _ := rfl

private theorem joint_support {c a b : Equiv.Perm α} (p : JointFiber c a b) :
    InConjugacyClass a (c ^ 2) ∧ InConjugacyClass b c := by
  obtain ⟨ha, hb⟩ := fiber_support (coreFiber c a b p)
  exact ⟨(class_iff _ _).mpr (by simpa only [toCore_square] using ha),
    (class_iff _ _).mpr hb⟩

private noncomputable def baseFiber (c : Equiv.Perm α) (t : Outputs c) :
    JointFiber c (c ^ 2) c ≃ JointFiber c t.1.val t.2.val := by
  have ha := (class_iff _ _).mp t.1.property
  have hb := (class_iff _ _).mp t.2.property
  let e := (fibers_equinumerous (c := toCore c) ha hb).some
  let e' : Fiber (toCore c) (toCore (c ^ 2)) (toCore c) ≃
      Fiber (toCore c) (toCore t.1.val) (toCore t.2.val) :=
    ⟨e.toFun, e.invFun, e.left_inv, e.right_inv⟩
  exact ((coreFiber c (c ^ 2) c).trans e').trans (coreFiber c t.1.val t.2.val).symm

/-- Partition the conditioned inputs by the values of their two factors. -/
private def splitDomain (c : Equiv.Perm α) :
    (Class c × Equiv.Perm α) ≃ Σ t : Outputs c, JointFiber c t.1.val t.2.val where
  toFun p := by
    let f : JointFiber c (p.1.val ^ 2) (p.2⁻¹ * p.1.val * p.2) :=
      ⟨(p.1.val,p.2), p.1.property, rfl, rfl⟩
    exact ⟨(⟨_,(joint_support f).1⟩, ⟨_,(joint_support f).2⟩), f⟩
  invFun p := (⟨p.2.val.1, p.2.property.1⟩, p.2.val.2)
  left_inv _ := rfl
  right_inv := by
    rintro ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, ⟨⟨x,y⟩, hx, hxa, hyb⟩⟩
    change x ^ 2 = a at hxa
    change y⁻¹ * x * y = b at hyb
    subst a
    subst b
    rfl

private def constantSigma (A B : Type*) : (Σ _ : A, B) ≃ A × B where
  toFun p := (p.1,p.2)
  invFun p := ⟨p.1,p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Ordered pairs of the original permutations, conditioned on στ being in the class of c. -/
abbrev ConditionedInputs (c : Equiv.Perm α) :=
  {st : Equiv.Perm α × Equiv.Perm α // InConjugacyClass (st.1 * st.2) c}

/-- The event (στ)² = a and τ⁻¹(στ)τ = b within the conditioned sample. -/
abbrev WordFiber (c a b : Equiv.Perm α) :=
  {st : ConditionedInputs c // (st.val.1 * st.val.2) ^ 2 = a ∧
    st.val.2⁻¹ * (st.val.1 * st.val.2) * st.val.2 = b}

private def changeInputs (c : Equiv.Perm α) :
    ConditionedInputs c ≃ Class c × Equiv.Perm α where
  toFun st := (⟨st.val.1 * st.val.2, st.property⟩, st.val.2)
  invFun xy := ⟨(xy.1.val * xy.2⁻¹, xy.2), by simpa using xy.1.property⟩
  left_inv st := by apply Subtype.ext; exact Prod.ext (by simp) rfl
  right_inv xy := by exact Prod.ext (Subtype.ext (by simp)) rfl

private def changeFiber (c a b : Equiv.Perm α) : WordFiber c a b ≃ JointFiber c a b where
  toFun st := ⟨(st.val.val.1 * st.val.val.2, st.val.val.2), st.val.property, st.property⟩
  invFun xy := ⟨⟨(xy.val.1 * xy.val.2⁻¹, xy.val.2), by simpa using xy.property.1⟩,
    by simpa using xy.property.2⟩
  left_inv st := by apply Subtype.ext; apply Subtype.ext; exact Prod.ext (by simp) rfl
  right_inv xy := by apply Subtype.ext; exact Prod.ext (by simp) rfl

/-- A pair occurs exactly when both of its coordinates belong to their specified classes. -/
theorem wordFiber_nonempty_iff (c a b : Equiv.Perm α) :
    Nonempty (WordFiber c a b) ↔ InConjugacyClass a (c ^ 2) ∧ InConjugacyClass b c := by
  constructor
  · rintro ⟨st⟩
    exact joint_support (changeFiber c a b st)
  · rintro ⟨ha, hb⟩
    have ha' : InClass (toCore a) (Permutation.square (toCore c)) := by
      simpa only [toCore_square] using (class_iff _ _).mp ha
    obtain ⟨p⟩ := fiber_nonempty ha' ((class_iff _ _).mp hb)
    exact ⟨(changeFiber c a b).symm ((coreFiber c a b).symm p)⟩

/-- The product of the counted factors is the specified word in its original generators. -/
theorem word_eq_factor_product (σ τ : Equiv.Perm α) :
    σ * τ * σ ^ 2 * τ ^ 2 = (σ * τ) ^ 2 * (τ⁻¹ * (σ * τ) * τ) := by
  simp [pow_two, mul_assoc]

/-- Under uniform ordered inputs conditioned on the class of στ, every supported pair
has probability exactly the reciprocal of the product of the two class sizes.
This counts the event and its sample space before division. -/
theorem conditional_joint_count {n : ℕ} (c a b : Equiv.Perm (Fin n))
    (ha : InConjugacyClass a (c ^ 2)) (hb : InConjugacyClass b c) :
    Nat.card (Class (c ^ 2)) * Nat.card (Class c) * Nat.card (WordFiber c a b) =
      Nat.card (ConditionedInputs c) := by
  let t : Outputs c := (⟨a,ha⟩, ⟨b,hb⟩)
  let uniformFibers : (Σ u : Outputs c, JointFiber c u.1.val u.2.val) ≃
      (Σ _ : Outputs c, WordFiber c a b) :=
    Equiv.sigmaCongrRight fun u =>
      ((baseFiber c u).symm.trans (baseFiber c t)).trans (changeFiber c a b).symm
  let e := (changeInputs c).trans ((splitDomain c).trans
    (uniformFibers.trans (constantSigma (Outputs c) (WordFiber c a b))))
  simpa only [Outputs, Nat.card_prod] using (Nat.card_congr e).symm

end FerayConjugatePowerWord.Counting
end

-- ===== from lean/Conjectures/FerayWordClassMixture.lean =====
section
/-! The exact unconditional law of the original word as a mixture of class products. -/

namespace FerayConjugatePowerWord.Mixture

open Counting

local notation "S" n:arg => Equiv.Perm (Fin n)

variable {n : ℕ}

/-- The permutations in a single Mathlib conjugacy class. -/
abbrev ClassMembers {G : Type*} [Group G] (q : ConjClasses G) :=
  {g : G // ConjClasses.mk g = q}

/-- Ordered pairs from the two classes whose product is the specified output. -/
abbrev ClassProducts {G : Type*} [Group G] (q r : ConjClasses G) (z : G) :=
  {ab : G × G // ConjClasses.mk ab.1 = q ∧ ConjClasses.mk ab.2 = r ∧ ab.1 * ab.2 = z}

/-- Atom of the product of independent uniform draws on `q` and `r`, in that order. -/
noncomputable def classProductAtom {G : Type*} [Group G] [Finite G]
    (q r : ConjClasses G) (z : G) : ℝ :=
  Nat.card (ClassProducts q r z) / ((Nat.card (ClassMembers q) : ℝ) * Nat.card (ClassMembers r))

/-- Conjugation commutes with squaring, so squaring determines a class on the quotient. -/
def squareClass {G : Type*} [Group G] : ConjClasses G → ConjClasses G :=
  Quotient.map (fun g : G => g ^ 2) (fun _ _ h => IsConj.pow 2 h)

/-- Original ordered inputs giving the literal word value `z`. -/
abbrev WordInputs (z : S n) :=
  {st : S n × S n // st.1 * st.2 * st.1 ^ 2 * st.2 ^ 2 = z}

private theorem class_iff_mk (x c : S n) : InConjugacyClass x c ↔ ConjClasses.mk x = ConjClasses.mk c := by
  rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, by simp [mul_assoc]⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, by simp [← hy, mul_assoc]⟩

private theorem class_card (c : S n) : Nat.card (Class c) = Nat.card (ClassMembers (ConjClasses.mk c)) :=
  Nat.card_congr (Equiv.subtypeEquivRight fun x => class_iff_mk x c)

private theorem conditioned_card (c : S n) : Nat.card (ConditionedInputs c) =
    Nat.card (ClassMembers (ConjClasses.mk c)) * Nat.card (S n) := by
  let e : ConditionedInputs c ≃ Class c × S n :=
    { toFun := fun st => (⟨st.val.1 * st.val.2, st.property⟩, st.val.2)
      invFun := fun xy => ⟨(xy.1.val * xy.2⁻¹, xy.2), by simpa using xy.1.property⟩
      left_inv := fun st => Subtype.ext (Prod.ext (by simp) rfl)
      right_inv := fun xy => Prod.ext (Subtype.ext (by simp)) rfl }
  rw [Nat.card_congr e, Nat.card_prod, class_card]

private abbrev InputClass (z : S n) (q : ConjClasses (S n)) :=
  {st : WordInputs z // ConjClasses.mk (st.val.1 * st.val.2) = q}

private def partitionOutputs (c z : S n) :
    (Σ ab : ClassProducts (ConjClasses.mk (c ^ 2)) (ConjClasses.mk c) z,
      WordFiber c ab.val.1 ab.val.2) ≃ InputClass z (ConjClasses.mk c) where
  toFun u := by
    let st := u.2.val.val
    have hw := word_eq_factor_product st.1 st.2
    exact ⟨⟨st, hw.trans ((congrArg₂ (· * ·) u.2.property.1 u.2.property.2).trans u.1.property.2.2)⟩,
      (class_iff_mk _ c).mp u.2.val.property⟩
  invFun u := by
    let st := u.val.val
    let x := st.1 * st.2
    have hx := (class_iff_mk x c).mpr u.property
    let f : WordFiber c (x ^ 2) (st.2⁻¹ * x * st.2) := ⟨⟨st, hx⟩, rfl, rfl⟩
    have hab := (wordFiber_nonempty_iff c _ _).mp ⟨f⟩
    exact ⟨⟨(_, _), (class_iff_mk _ _).mp hab.1, (class_iff_mk _ _).mp hab.2,
      (word_eq_factor_product st.1 st.2).symm.trans u.val.property⟩, f⟩
  left_inv := by
    rintro ⟨⟨⟨a, b⟩, hab⟩, ⟨⟨⟨σ, τ⟩, hx⟩, ha, hb⟩⟩
    change (σ * τ) ^ 2 = a at ha
    change τ⁻¹ * (σ * τ) * τ = b at hb
    subst a b
    rfl
  right_inv _ := rfl

private theorem classMembers_pos {G : Type*} [Group G] [Finite G] (q : ConjClasses G) :
    (0 : ℝ) < Nat.card (ClassMembers q) := by
  obtain ⟨c, rfl⟩ := q.exists_rep
  let : Nonempty (ClassMembers (ConjClasses.mk c)) := ⟨⟨c, rfl⟩⟩
  exact_mod_cast (Nat.card_pos (α := ClassMembers (ConjClasses.mk c)))

/-- Count each product fiber after conditioning only on the conjugacy class of στ. -/
private theorem count_in_class (c z : S n) :
    (Nat.card (InputClass z (ConjClasses.mk c)) : ℝ) =
      (Nat.card (ClassMembers (ConjClasses.mk c)) * Nat.card (S n) : ℝ) *
        classProductAtom (ConjClasses.mk (c ^ 2)) (ConjClasses.mk c) z := by
  classical
  let A := ClassProducts (ConjClasses.mk (c ^ 2)) (ConjClasses.mk c) z
  let := Fintype.ofFinite A
  let F := fun ab : A => WordFiber c ab.val.1 ab.val.2
  have count (ab : A) : (Nat.card (F ab) : ℝ) =
      (Nat.card (ClassMembers (ConjClasses.mk c)) * Nat.card (S n) : ℝ) /
      ((Nat.card (ClassMembers (ConjClasses.mk (c ^ 2))) : ℝ) * Nat.card (ClassMembers (ConjClasses.mk c))) := by
    apply (eq_div_iff (mul_ne_zero (ne_of_gt (classMembers_pos (ConjClasses.mk (c ^ 2)))) (ne_of_gt (classMembers_pos (ConjClasses.mk c))))).mpr
    rw [mul_comm]
    have h := conditional_joint_count c ab.val.1 ab.val.2
      ((class_iff_mk _ _).mpr ab.property.1) ((class_iff_mk _ _).mpr ab.property.2.1)
    rw [class_card, class_card, conditioned_card] at h
    exact_mod_cast h
  rw [← Nat.card_congr (partitionOutputs c z)]
  change (Nat.card (Σ ab : A, F ab) : ℝ) = _
  rw [Nat.card_sigma, Nat.cast_sum]
  simp_rw [count]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card]
  unfold classProductAtom
  ring

/-- Class-product atom masses are nonnegative. -/
theorem classProductAtom_nonneg {G : Type*} [Group G] [Finite G] (q r : ConjClasses G) (z : G) :
    0 ≤ classProductAtom q r z := by
  unfold classProductAtom
  positivity

/-- Summing the atoms of a class product counts each ordered pair once. -/
theorem sum_classProductAtom {G : Type*} [Group G] [Fintype G] (q r : ConjClasses G) :
    ∑ z : G, classProductAtom q r z = 1 := by
  classical
  let e : (Σ z : G, ClassProducts q r z) ≃ ClassMembers q × ClassMembers r :=
    { toFun := fun p => (⟨p.2.val.1, p.2.property.1⟩, ⟨p.2.val.2, p.2.property.2.1⟩)
      invFun := fun ab => ⟨ab.1.val * ab.2.val, ⟨(ab.1.val, ab.2.val), ab.1.property, ab.2.property, rfl⟩⟩
      left_inv := by rintro ⟨z, ⟨⟨a, b⟩, ha, hb, rfl⟩⟩; rfl
      right_inv := fun _ => rfl }
  have h := Nat.card_congr e
  rw [Nat.card_sigma, Nat.card_prod] at h
  simp only [classProductAtom, div_eq_mul_inv, ← Finset.sum_mul, ← Nat.cast_sum, h, Nat.cast_mul]
  exact mul_inv_cancel₀ (mul_ne_zero (ne_of_gt (classMembers_pos q)) (ne_of_gt (classMembers_pos r)))

/-- The word mass is the uniform average, over representatives, of class-product masses.
Each conjugacy class receives its size divided by the group order. -/
theorem word_representative_mixture (z : S n) :
    (Nat.card (WordInputs z) : ℝ) / (Nat.card (S n) : ℝ) ^ 2 =
      (∑ c : S n, classProductAtom (ConjClasses.mk (c ^ 2)) (ConjClasses.mk c) z) /
        (Nat.card (S n) : ℝ) := by
  classical
  let := Fintype.ofSurjective (ConjClasses.mk : S n → _) ConjClasses.mk_surjective
  let Q := ConjClasses (S n)
  let w : Q → ℝ := fun q => classProductAtom (squareClass q) q z
  have card_inputs : (Nat.card (WordInputs z) : ℝ) = ∑ q : Q, (Nat.card (InputClass z q) : ℝ) := by
    have h := Nat.card_congr (Equiv.sigmaFiberEquiv (fun st : WordInputs z => ConjClasses.mk (st.val.1 * st.val.2)))
    rw [Nat.card_sigma] at h
    exact_mod_cast h.symm
  have block (q : Q) : (Nat.card (InputClass z q) : ℝ) =
      (Nat.card (S n) : ℝ) * ((Nat.card (ClassMembers q) : ℝ) * w q) := by
    obtain ⟨c, rfl⟩ := q.exists_rep
    rw [count_in_class]
    change _ = _ * (_ * classProductAtom (ConjClasses.mk (c ^ 2)) (ConjClasses.mk c) z)
    ring
  have regroup : (∑ q : Q, (Nat.card (ClassMembers q) : ℝ) * w q) = ∑ c : S n, w (ConjClasses.mk c) := by
    simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Nat.card_eq_fintype_card] using
      (Fintype.sum_fiberwise' (ConjClasses.mk : S n → Q) w)
  rw [card_inputs]
  simp_rw [block]
  rw [← Finset.mul_sum, regroup]
  change _ = (∑ c : S n, w (ConjClasses.mk c)) / _
  have h : (Nat.card (S n) : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt (Nat.card_pos (α := S n)))
  field_simp

end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordParityMixture.lean =====
section
/-! Recover the uniform permutation law by averaging uniform laws on sign fibers. -/

namespace FerayConjugatePowerWord.Mixture

local notation "S" n => Equiv.Perm (Fin n)

variable {n : ℕ}

/-- The probability of `z` under the uniform law on the permutations with the sign of `c`. -/
noncomputable def parityAtom (c z : S n) : ℝ :=
  if z.sign = c.sign then 1 / ((Equiv.Perm.ofSign c.sign : Finset (S n)).card : ℝ) else 0

theorem parityAtom_nonneg (c z : S n) : 0 ≤ parityAtom c z := by
  unfold parityAtom
  split
  · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
  · exact le_rfl

/-- Each sign fiber used here contains its representative, even for degrees zero and one. -/
theorem sum_parityAtom (c : S n) : (∑ z : S n, parityAtom c z) = 1 := by
  have hc : (Equiv.Perm.ofSign c.sign : Finset (S n)).Nonempty :=
    ⟨c, Equiv.Perm.mem_ofSign.mpr rfl⟩
  have hcard : ((Equiv.Perm.ofSign c.sign : Finset (S n)).card : ℝ) ≠ 0 := by
    exact_mod_cast hc.card_pos.ne'
  simp only [parityAtom, ← Finset.sum_filter]
  change (∑ _ ∈ (Equiv.Perm.ofSign c.sign : Finset (S n)),
    1 / ((Equiv.Perm.ofSign c.sign : Finset (S n)).card : ℝ)) = 1
  simp [nsmul_eq_mul, hcard]

/-- All representatives contributing to an atom have exactly the same sign fiber. -/
private theorem parityAtom_symm (c z : S n) : parityAtom c z = parityAtom z c := by
  by_cases h : c.sign = z.sign
  · simp [parityAtom, h]
  · simp [parityAtom, h, Ne.symm h]

/-- The representative-weighted mixture is uniform on the entire symmetric group. -/
theorem parity_representative_mixture (z : S n) :
    (∑ c : S n, parityAtom c z) / (Nat.card (S n) : ℝ) = 1 / (Nat.card (S n) : ℝ) := by
  simp_rw [fun c => parityAtom_symm c z]
  rw [sum_parityAtom]

end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordMixtureVariation.lean =====
section
/-! Convexity and the exceptional-set bound for finite mixtures in Féray's word proof. -/

namespace FerayConjugatePowerWord.Mixture

variable {ι α : Type*} [Fintype ι] [Fintype α]

/-- A finite real atom law is nonnegative and has total mass one. -/
def IsAtomLaw (p : α → ℝ) : Prop := (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

/-- Total variation in the probability convention of the written proof. -/
noncomputable def atomTV (p q : α → ℝ) : ℝ := (∑ x, |p x - q x|) / 2

/-- Atom masses obtained by choosing an index uniformly and then drawing from its law. -/
noncomputable def averageAtom (p : ι → α → ℝ) (x : α) : ℝ := (∑ i, p i x) / Fintype.card ι

theorem averageAtom_isAtomLaw [Nonempty ι] {p : ι → α → ℝ} (hp : ∀ i, IsAtomLaw (p i)) :
    IsAtomLaw (averageAtom p) := by
  constructor
  · intro x
    exact div_nonneg (Finset.sum_nonneg fun i _ => (hp i).1 x) (Nat.cast_nonneg _)
  · simp only [averageAtom, ← Finset.sum_div]
    rw [Finset.sum_comm]
    simp [fun i => (hp i).2, Fintype.card_ne_zero]

/-- Nonnegativity and normalization imply the universal unit bound for two atom laws. -/
theorem atomTV_le_one {p q : α → ℝ} (hp : IsAtomLaw p) (hq : IsAtomLaw q) :
    atomTV p q ≤ 1 := by
  have hsum : (∑ x, |p x - q x|) ≤ ∑ x, (p x + q x) := by
    apply Finset.sum_le_sum
    intro x _
    exact abs_le.mpr ⟨by linarith [(hp.1 x)], by linarith [(hq.1 x)]⟩
  rw [Finset.sum_add_distrib, hp.2, hq.2] at hsum
  dsimp [atomTV]
  linarith

/-- The distance of the uniformly averaged atom masses is at most the mean distance. -/
theorem atomTV_average_le (p q : ι → α → ℝ) :
    atomTV (averageAtom p) (averageAtom q) ≤ (∑ i, atomTV (p i) (q i)) / Fintype.card ι := by
  have hterm (x : α) : |averageAtom p x - averageAtom q x| ≤
      (∑ i, |p i x - q i x|) / Fintype.card ι := by
    rw [averageAtom, averageAtom, ← sub_div, ← Finset.sum_sub_distrib, abs_div,
      abs_of_nonneg (Nat.cast_nonneg (Fintype.card ι) : (0 : ℝ) ≤ Fintype.card ι)]
    exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
  calc
    atomTV (averageAtom p) (averageAtom q)
        ≤ (∑ x, (∑ i, |p i x - q i x|) / Fintype.card ι) / 2 :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => hterm x) (by norm_num)
    _ = (∑ i, atomTV (p i) (q i)) / Fintype.card ι := by
      simp only [atomTV, ← Finset.sum_div]
      rw [Finset.sum_comm]
      ring

/-- With error at most ε off the exceptional set, uniform mixing costs at most
ε plus the fraction of exceptional indices. -/
theorem uniform_mixture_tv_le [Nonempty ι] (p q : ι → α → ℝ) (bad : Finset ι) {ε : ℝ}
    (hε : 0 ≤ ε) (hp : ∀ i, IsAtomLaw (p i)) (hq : ∀ i, IsAtomLaw (q i))
    (hgood : ∀ i ∉ bad, atomTV (p i) (q i) ≤ ε) :
    atomTV (averageAtom p) (averageAtom q) ≤ ε + bad.card / (Fintype.card ι : ℝ) := by
  classical
  have hpoint (i : ι) : atomTV (p i) (q i) ≤ ε + (if i ∈ bad then 1 else 0) := by
    by_cases hi : i ∈ bad
    · simp only [hi, ↓reduceIte]
      linarith [atomTV_le_one (hp i) (hq i)]
    · simpa [hi] using hgood i hi
  have hbad : (∑ i, if i ∈ bad then (1 : ℝ) else 0) = bad.card := by
    simp
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  refine (atomTV_average_le p q).trans ?_
  calc
    (∑ i, atomTV (p i) (q i)) / Fintype.card ι
        ≤ (∑ i, (ε + if i ∈ bad then 1 else 0)) / Fintype.card ι :=
      div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ => hpoint i) (Nat.cast_nonneg _)
    _ = ε + bad.card / (Fintype.card ι : ℝ) := by
      rw [Finset.sum_add_distrib, hbad, add_div]
      simp [hcard]

end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordCycleFixedSubsets.lean =====
section
/-! Fixed subsets are exactly the unions of cycles, including cycles of length one. -/

namespace FerayConjugatePowerWord.Cycles

open scoped Pointwise

/-- The number of cycles in a permutation, counting each fixed point as one cycle. -/
noncomputable def cycleCount {n : ℕ} (g : Equiv.Perm (Fin n)) : ℕ :=
  Nat.card (Quotient (Equiv.Perm.SameCycle.setoid g))

private theorem fixed_iff_constant_on_cycles {n : ℕ} (g : Equiv.Perm (Fin n))
    (s : Set (Fin n)) :
    s ∈ MulAction.fixedBy (Set (Fin n)) g ↔ Equiv.Perm.SameCycle.setoid g ≤ Setoid.ker s := by
  constructor
  · intro hs x y hxy
    obtain ⟨k, rfl⟩ := hxy
    have hk := MulAction.mem_fixedBy_zpow hs k
    exact propext (((MulAction.set_mem_fixedBy_iff s (g ^ k)).mp hk x).symm)
  · intro hs
    apply (MulAction.set_mem_fixedBy_iff s g).mpr
    intro x
    have hsame : g.SameCycle x (g x) := ⟨1, by simp⟩
    have hmem : s x = s (g x) := hs hsame
    exact (iff_of_eq hmem).symm

/-- Choosing an invariant subset amounts to choosing any subset of the cycle quotient. -/
theorem card_fixedSubsets {n : ℕ} (g : Equiv.Perm (Fin n)) :
    Nat.card (MulAction.fixedBy (Set (Fin n)) g) = 2 ^ cycleCount g := by
  classical
  let r := Equiv.Perm.SameCycle.setoid g
  let e : MulAction.fixedBy (Set (Fin n)) g ≃ Set (Quotient r) :=
    (Equiv.subtypeEquivRight (fixed_iff_constant_on_cycles g)).trans (Setoid.liftEquiv r)
  let _ := Fintype.ofFinite (Quotient r)
  rw [Nat.card_congr e]
  change Nat.card (Set (Quotient r)) = 2 ^ Nat.card (Quotient r)
  simp only [Nat.card_eq_fintype_card, Fintype.card_set]

end FerayConjugatePowerWord.Cycles
end

-- ===== from lean/Conjectures/FerayWordSubsetOrbits.lean =====
section
/-! The orbits of the symmetric group on subsets, for the cycle moment in Féray's word. -/

namespace FerayConjugatePowerWord.Cycles

open scoped Pointwise

/-- Two subsets of `Fin n` lie in the same permutation orbit exactly when their sizes agree. -/
theorem subsetOrbit_iff_ncard_eq {n : ℕ} (s t : Set (Fin n)) :
    MulAction.orbitRel (Equiv.Perm (Fin n)) (Set (Fin n)) s t ↔ s.ncard = t.ncard := by
  classical
  constructor
  · rintro ⟨g, rfl⟩
    exact Set.ncard_smul_set g t
  · intro h
    let e : t ≃ s := Fintype.equivOfCardEq
      ((Set.fintypeCard_eq_ncard t).trans (h.symm.trans (Set.fintypeCard_eq_ncard s).symm))
    refine ⟨e.extendSubtype, ?_⟩
    change e.extendSubtype '' t = s
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact e.extendSubtype_mem y hy
    · intro hx
      let y := e.symm ⟨x, hx⟩
      refine ⟨y, y.property, (e.extendSubtype_apply_of_mem y y.property).trans ?_⟩
      exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)

/-- Subset size identifies the permutation-orbit quotient with all sizes from zero to `n`. -/
noncomputable def subsetOrbitsEquiv (n : ℕ) :
    MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (Set (Fin n)) ≃ Fin (n + 1) := by
  let size (s : Set (Fin n)) : Fin (n + 1) :=
    ⟨s.ncard, Nat.lt_succ_of_le (by simpa using s.ncard_le_card)⟩
  let f := Quotient.lift size fun s t h => Fin.ext ((subsetOrbit_iff_ncard_eq s t).mp h)
  apply Equiv.ofBijective f
  constructor
  · intro q r
    refine Quotient.inductionOn₂ q r ?_
    intro s t h
    exact Quotient.sound ((subsetOrbit_iff_ncard_eq s t).mpr (congrArg Fin.val h))
  · intro k
    have hk : k.val ≤ (Set.univ : Set (Fin n)).ncard := by
      simpa using Nat.le_of_lt_succ k.isLt
    obtain ⟨s, _, hs⟩ := Set.exists_subset_card_eq hk
    exact ⟨Quotient.mk _ s, Fin.ext hs⟩

/-- The permutation action on all subsets of `Fin n` has `n + 1` orbits, also for `n = 0`. -/
theorem card_subsetOrbits (n : ℕ) :
    Nat.card (MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (Set (Fin n))) = n + 1 := by
  rw [Nat.card_congr (subsetOrbitsEquiv n), Nat.card_fin]

end FerayConjugatePowerWord.Cycles
end

-- ===== from lean/Conjectures/FerayWordCycleTail.lean =====
section
/-! The exponential cycle moment and exceptional-set estimate used in §3 of the proof of Féray's word conjecture. -/

namespace FerayConjugatePowerWord.Cycles

open scoped Pointwise

/-- Permutations weighted by two to the number of cycles have total weight (n + 1) n!. -/
theorem cycleMoment (n : ℕ) :
    ∑ g : Equiv.Perm (Fin n), 2 ^ cycleCount g = (n + 1) * n.factorial := by
  classical
  let _ (g : Equiv.Perm (Fin n)) : Fintype (MulAction.fixedBy (Set (Fin n)) g) := Fintype.ofFinite _
  let _ : Fintype (MulAction.orbitRel.Quotient (Equiv.Perm (Fin n)) (Set (Fin n))) := Fintype.ofFinite _
  calc
    _ = ∑ g : Equiv.Perm (Fin n), Fintype.card (MulAction.fixedBy (Set (Fin n)) g) := by
      apply Finset.sum_congr rfl
      intro g _
      rw [← Nat.card_eq_fintype_card, card_fixedSubsets]
    _ = _ := by
      rw [MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group, ← Nat.card_eq_fintype_card,
        card_subsetOrbits, Fintype.card_perm, Fintype.card_fin]

/-- Finite Markov bound, before dividing by the size of the symmetric group. -/
theorem exceptional_count_le (n : ℕ) :
    n ^ 4 * (Finset.univ.filter fun g : Equiv.Perm (Fin n) => n ^ 4 < 2 ^ cycleCount g).card ≤
      (n + 1) * n.factorial := by
  classical
  let s := Finset.univ.filter fun g : Equiv.Perm (Fin n) => n ^ 4 < 2 ^ cycleCount g
  calc
    n ^ 4 * s.card = ∑ _g ∈ s, n ^ 4 := by simp [Nat.mul_comm]
    _ ≤ ∑ g ∈ s, 2 ^ cycleCount g := Finset.sum_le_sum fun g hg => (Finset.mem_filter.mp hg).2.le
    _ ≤ ∑ g : Equiv.Perm (Fin n), 2 ^ cycleCount g := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ = _ := cycleMoment n

theorem logCutoff_iff {n : ℕ} (hn : 0 < n) (c : ℕ) :
    4 * Real.logb 2 n < (c : ℝ) ↔ n ^ 4 < 2 ^ c := by
  have h := Real.logb_lt_logb_iff (b := 2) (x := (n : ℝ) ^ 4) (y := (2 : ℝ) ^ c)
    (by norm_num) (by positivity) (by positivity)
  rw [Real.logb_pow, Real.logb_pow] at h
  norm_num at h
  exact_mod_cast h

open MeasureTheory in
/-- A uniform permutation has more than 4 log₂ n cycles with probability at most (n + 1)/n⁴. -/
theorem uniform_cycle_tail {n : ℕ} (hn : 0 < n)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))] :
    (Measure.uniformOfFinset (Finset.univ : Finset (Equiv.Perm (Fin n)))).real
      {g | 4 * Real.logb 2 n < (cycleCount g : ℝ)} ≤ ((n : ℝ) + 1) / (n : ℝ) ^ 4 := by
  classical
  have hfilter : (Finset.univ.filter fun g : Equiv.Perm (Fin n) =>
      4 * Real.logb 2 n < (cycleCount g : ℝ)) =
      (Finset.univ.filter fun g : Equiv.Perm (Fin n) => n ^ 4 < 2 ^ cycleCount g) :=
    Finset.filter_congr fun g _ => logCutoff_iff hn (cycleCount g)
  rw [measureReal_def, Measure.uniformOfFinset_apply]
  simp only [Set.mem_ofPred_eq, hfilter, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ENNReal.toReal_div, ENNReal.toReal_natCast]
  apply (div_le_div_iff₀ (by exact_mod_cast Nat.factorial_pos n) (by positivity)).mpr
  rw [mul_comm _ ((n : ℝ) ^ 4)]
  exact_mod_cast exceptional_count_le n

end FerayConjugatePowerWord.Cycles
end

-- ===== from lean/Conjectures/FerayWordFactorCycles.lean =====
section
/-! Cycle counts of the two factors in Féray’s original permutation word. -/

namespace FerayConjugatePowerWord.Cycles

/-- In a cycle of `g`, the even and odd powers of any member cover the cycle. -/
private theorem square_cycle_cases {n : ℕ} {g : Equiv.Perm (Fin n)} {x y : Fin n}
    (h : g.SameCycle x y) :
    (g ^ 2).SameCycle x y ∨ (g ^ 2).SameCycle (g x) y := by
  obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
  by_cases he : k % 2 = 0
  · left
    refine ⟨(k / 2 : ℕ), ?_⟩
    rw [zpow_natCast, ← pow_mul, show 2 * (k / 2) = k by omega, hk]
  · right
    refine ⟨(k / 2 : ℕ), ?_⟩
    rw [zpow_natCast, ← pow_mul, ← Equiv.Perm.mul_apply, ← pow_succ,
      show 2 * (k / 2) + 1 = k by omega, hk]

/-- Each cycle has at most two cycles after squaring, including cycles of length one. -/
theorem cycleCount_square_le {n : ℕ} (g : Equiv.Perm (Fin n)) :
    cycleCount (g ^ 2) ≤ 2 * cycleCount g := by
  classical
  let C := Quotient (Equiv.Perm.SameCycle.setoid g)
  let D := Quotient (Equiv.Perm.SameCycle.setoid (g ^ 2))
  let cover : Bool × C → D := fun (b, c) =>
    Quotient.mk _ (if b then g c.out else c.out)
  have onto : Function.Surjective cover := by
    intro d
    induction d using Quotient.inductionOn with
    | h x =>
      let c : C := Quotient.mk _ x
      have hx : g.SameCycle c.out x := Quotient.exact (Quotient.out_eq c)
      obtain hs | hs := square_cycle_cases hx
      · exact ⟨(false, c), Quotient.sound hs⟩
      · exact ⟨(true, c), Quotient.sound hs⟩
  have hbool : Nat.card Bool = 2 := Nat.card_eq_fintype_card.trans Fintype.card_bool
  simpa only [Nat.card_prod, hbool, cycleCount, C, D] using Nat.card_le_card_of_surjective cover onto

/-- Conjugation carries each cycle bijectively to a cycle of the conjugate. -/
theorem cycleCount_conjugate {n : ℕ} (g h : Equiv.Perm (Fin n)) :
    cycleCount (h⁻¹ * g * h) = cycleCount g := by
  apply Nat.card_congr
  refine Quotient.congr h fun x y => ?_
  change (h⁻¹ * g * h).SameCycle x y ↔ g.SameCycle (h x) (h y)
  simpa only [inv_inv] using
    (Equiv.Perm.sameCycle_conj (g := h⁻¹) (f := g) (x := x) (y := y))

/-- The two ordered factors have at most twice, and exactly, the cycle count of `σ * τ`. -/
theorem word_factor_cycleCounts {n : ℕ} (σ τ : Equiv.Perm (Fin n)) :
    cycleCount ((σ * τ) ^ 2) ≤ 2 * cycleCount (σ * τ) ∧
      cycleCount (τ⁻¹ * (σ * τ) * τ) = cycleCount (σ * τ) :=
  ⟨cycleCount_square_le (σ * τ), cycleCount_conjugate (σ * τ) τ⟩

end FerayConjugatePowerWord.Cycles
end

-- ===== from lean/Conjectures/FerayWordInputTail.lean =====
section
/-! Transport the uniform cycle bound to the two factors of Féray's word on its original inputs. -/

namespace FerayConjugatePowerWord.Cycles

open MeasureTheory

/-- For uniform ordered pairs in a finite group, the product is uniform on the group. -/
theorem uniform_product_inputs {G : Type*} [Group G] [Fintype G]
    [MeasurableSpace G] [MeasurableSingletonClass G] (s : Set G) :
    (Measure.uniformOfFinset (Finset.univ : Finset (G × G))).real {p | p.1 * p.2 ∈ s} =
      (Measure.uniformOfFinset (Finset.univ : Finset G)).real s := by
  classical
  let u := Finset.univ.filter (fun x : G => x ∈ s)
  have hcard : (Finset.univ.filter (fun p : G × G => p.1 * p.2 ∈ s)).card =
      u.card * Fintype.card G := by
    rw [← Finset.card_univ, ← Finset.card_product]
    apply Finset.card_nbij' (fun p : G × G => (p.1 * p.2, p.2))
      (fun p : G × G => (p.1 * p.2⁻¹, p.2))
    · intro p hp
      simpa [u] using hp
    · intro p hp
      simpa [u] using hp
    · intro p _
      simp
    · intro p _
      simp
  simp only [measureReal_def, Measure.uniformOfFinset_apply, Set.mem_ofPred_eq,
    ENNReal.toReal_div, ENNReal.toReal_natCast, hcard, Finset.card_univ,
    Fintype.card_prod, Nat.cast_mul]
  apply mul_div_mul_right
  simp

/-- For the original uniform ordered inputs, the square or conjugate exceeds its cycle cutoff
with probability at most (n + 1)/n⁴. -/
theorem uniform_word_factor_tail {n : ℕ} (hn : 0 < n)
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))] :
    (Measure.uniformOfFinset
      (Finset.univ : Finset (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)))).real
      {p | 8 * Real.logb 2 n < (cycleCount ((p.1 * p.2) ^ 2) : ℝ) ∨
        4 * Real.logb 2 n < (cycleCount (p.2⁻¹ * (p.1 * p.2) * p.2) : ℝ)} ≤
      ((n : ℝ) + 1) / (n : ℝ) ^ 4 := by
  let s := {g : Equiv.Perm (Fin n) | 4 * Real.logb 2 n < (cycleCount g : ℝ)}
  have hEvent : {p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) |
      8 * Real.logb 2 n < (cycleCount ((p.1 * p.2) ^ 2) : ℝ) ∨
      4 * Real.logb 2 n < (cycleCount (p.2⁻¹ * (p.1 * p.2) * p.2) : ℝ)} =
      {p | p.1 * p.2 ∈ s} := by
    ext ⟨σ, τ⟩
    obtain ⟨hsq, hconj⟩ := word_factor_cycleCounts σ τ
    have hsq' : (cycleCount ((σ * τ) ^ 2) : ℝ) ≤ 2 * (cycleCount (σ * τ) : ℝ) := by
      exact_mod_cast hsq
    simp only [Set.mem_ofPred_eq, hconj, s]
    constructor
    · rintro (h | h)
      · linarith
      · exact h
    · exact Or.inr
  rw [hEvent, uniform_product_inputs s]
  exact uniform_cycle_tail hn

end FerayConjugatePowerWord.Cycles
end

-- ===== from lean/Conjectures/FerayWordMixingReduction.lean =====
section
/-! The original word’s total variation reduced to class-product mixing on typical classes. -/

namespace FerayConjugatePowerWord.Mixture

open FerayConjugatePowerWord.Cycles MeasureTheory
local notation "S" n:arg => Equiv.Perm (Fin n)

/-- The probability mass of the word from the original uniform input pair. -/
noncomputable def wordMass (n : ℕ) (z : S n) : ℝ := by
  classical
  exact (((Finset.univ : Finset (S n × S n)).filter
    (fun p => p.1 * p.2 * p.1 ^ 2 * p.2 ^ 2 = z)).card : ℝ) / (Fintype.card (S n) : ℝ) ^ 2

/-- Probability total variation, with the half-sum normalization. -/
noncomputable def wordTV (n : ℕ) : ℝ :=
  (∑ z : S n, |wordMass n z - 1 / (Fintype.card (S n) : ℝ)|) / 2

theorem mass_eq_average (n : ℕ) (z : S n) :
    wordMass n z = averageAtom
      (fun c : S n => classProductAtom (ConjClasses.mk (c ^ 2)) (ConjClasses.mk c)) z := by
  classical
  simpa only [wordMass, averageAtom, WordInputs, Nat.card_eq_fintype_card, Fintype.card_subtype]
    using word_representative_mixture z

/-- A uniform class-product estimate on the two typical cycle ranges implies a
word-law estimate at the same size. The class-product bound is an explicit hypothesis. -/
theorem wordTV_le_of_class_mixing {n : ℕ} (hn : 0 < n) {ε : ℝ} (hε : 0 ≤ ε)
    (hmix : ∀ c : S n, (cycleCount (c ^ 2) : ℝ) ≤ 8 * Real.logb 2 n →
      (cycleCount c : ℝ) ≤ 4 * Real.logb 2 n →
      atomTV (classProductAtom (ConjClasses.mk (c ^ 2)) (ConjClasses.mk c)) (parityAtom c) ≤ ε) :
    wordTV n ≤ ε + ((n : ℝ) + 1) / (n : ℝ) ^ 4 := by
  classical
  let p := fun c : S n => classProductAtom (ConjClasses.mk (c ^ 2)) (ConjClasses.mk c)
  let bad := Finset.univ.filter fun c : S n => 4 * Real.logb 2 n < (cycleCount c : ℝ)
  have hp (c : S n) : IsAtomLaw (p c) := ⟨classProductAtom_nonneg _ _, sum_classProductAtom _ _⟩
  have hq (c : S n) : IsAtomLaw (parityAtom c) := ⟨parityAtom_nonneg c, sum_parityAtom c⟩
  have hgood (c : S n) (hc : c ∉ bad) : atomTV (p c) (parityAtom c) ≤ ε := by
    have hc' : (cycleCount c : ℝ) ≤ 4 * Real.logb 2 n := by simpa [bad] using hc
    have hs : (cycleCount (c ^ 2) : ℝ) ≤ 2 * (cycleCount c : ℝ) := by
      exact_mod_cast cycleCount_square_le c
    exact hmix c (by linarith) hc'
  have hpar : averageAtom (@parityAtom n) = fun _ => (1 : ℝ) / Fintype.card (S n) := by
    funext z
    simpa only [averageAtom, Nat.card_eq_fintype_card] using parity_representative_mixture z
  have hav := uniform_mixture_tv_le p (@parityAtom n) bad hε hp hq hgood
  have hmass : wordMass n = averageAtom p := funext (mass_eq_average n)
  change atomTV (wordMass n) (fun _ => (1 : ℝ) / Fintype.card (S n)) ≤ _
  rw [hmass, ← hpar]
  refine hav.trans (add_le_add_right ?_ _)
  let : MeasurableSpace (S n) := ⊤
  let : MeasurableSingletonClass (S n) := ⟨fun _ => trivial⟩
  have htail := uniform_cycle_tail hn
  simpa only [measureReal_def, Measure.uniformOfFinset_apply, Set.mem_ofPred_eq,
    ENNReal.toReal_div, ENNReal.toReal_natCast, Finset.card_univ, bad] using htail

end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordMixingLimit.lean =====
section
/-! Transfer the uniform typical-class mixing estimate in §2 to the original word's rate and limit. -/

namespace FerayConjugatePowerWord.Mixture

open Filter Asymptotics FerayConjugatePowerWord.Cycles
open scoped Topology

/-- The §2 class-product estimate, restricted to the two classes needed for the word.
One constant works for every sufficiently large `n` and every representative satisfying
both cycle cutoffs. The rate uses natural logarithms and the cutoffs use base two. -/
def TypicalClassMixing : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop, ∀ c : Equiv.Perm (Fin n),
    (cycleCount (c ^ 2) : ℝ) ≤ 8 * Real.logb 2 n →
    (cycleCount c : ℝ) ≤ 4 * Real.logb 2 n →
    atomTV (classProductAtom (ConjClasses.mk (c ^ 2)) (ConjClasses.mk c)) (parityAtom c) ≤
      C * (Real.log n ^ 2 / (n : ℝ))

private theorem exceptional_le_rate {x : ℝ} (hx : 2 ≤ x) (hl : 1 ≤ Real.log x) :
    (x + 1) / x ^ 4 ≤ Real.log x ^ 2 / x := by
  have hx' : 0 < x := by linarith
  rw [div_le_div_iff₀ (by positivity) hx']
  have hs : x + 1 ≤ x ^ 2 := by nlinarith [sq_nonneg (x - 2)]
  have hc : x ^ 2 ≤ x ^ 3 := pow_le_pow_right₀ (by linarith) (by decide)
  calc
    (x + 1) * x ≤ x ^ 3 * x := mul_le_mul_of_nonneg_right (hs.trans hc) hx'.le
    _ = 1 * x ^ 4 := by ring
    _ ≤ Real.log x ^ 2 * x ^ 4 := mul_le_mul_of_nonneg_right (one_le_pow₀ hl) (by positivity)

/-- With the uniform class-product estimate, the original word's total variation has the
written `O((log n)^2/n)` rate. -/
theorem wordTV_isBigO_of_class_mixing (h : TypicalClassMixing) :
    wordTV =O[atTop] fun n : ℕ => Real.log n ^ 2 / (n : ℝ) := by
  obtain ⟨C, hC, hmix⟩ := h
  apply IsBigO.of_bound (C + 1)
  have hlog : ∀ᶠ n : ℕ in atTop, 1 ≤ Real.log n :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hmix, eventually_ge_atTop 2, hlog] with n hm hn hl
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : 0 ≤ Real.log n ^ 2 / (n : ℝ) := by positivity
  have hv : 0 ≤ wordTV n := by unfold wordTV; positivity
  rw [Real.norm_of_nonneg hv, Real.norm_of_nonneg hr]
  have he := wordTV_le_of_class_mixing (n := n) (by omega) (mul_nonneg hC hr) hm
  calc
    wordTV n ≤ _ := he
    _ ≤ C * (Real.log n ^ 2 / (n : ℝ)) + Real.log n ^ 2 / (n : ℝ) :=
      add_le_add_right (exceptional_le_rate hn' hl) _
    _ = _ := by ring

/-- Under the same class-product estimate, the original word law tends in total variation
to the uniform law on the full symmetric group. -/
theorem tendsto_wordTV_of_class_mixing (h : TypicalClassMixing) :
    Tendsto wordTV atTop (𝓝 0) := by
  apply (wordTV_isBigO_of_class_mixing h).trans_tendsto
  have ht := (isLittleO_log_rpow_rpow_atTop (2 : ℝ) (s := 1) (by norm_num)).tendsto_div_nhds_zero
  simpa only [Function.comp_def, Real.rpow_two, Real.rpow_one] using ht.comp (tendsto_natCast_atTop_atTop (R := ℝ))

end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordMarkedCycle.lean =====
section
/-! The finite comparison law for the cycle containing the marked point of
Féray's word. The mark is zero in the indexing of the posted statement. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)

/-- Number of letters in the cycle of a specified point, including a fixed point. -/
def cycleLength {n : ℕ} (π : S n) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun j => π.SameCycle i j).card

private theorem sameCycle_map {α β : Type} [Finite α] (p : Perm α) (q : Perm β) (u : α → β)
    (h : ∀ a, q.SameCycle (u a) (u (p a))) {a b : α} (hab : p.SameCycle a b) :
    q.SameCycle (u a) (u b) := by
  obtain ⟨k, rfl⟩ := hab.exists_nat_pow_eq
  clear hab
  induction k with
  | zero => simp [SameCycle.refl]
  | succ k ih =>
    rw [pow_succ', Perm.mul_apply]
    exact ih.trans (h _)

variable {n : ℕ}

/-- Adding a new letter never changes whether two old letters share a cycle. -/
theorem inserted_succ_sameCycle (π : S n) (p : Fin (n+1)) (a b : Fin n) :
    (decomposeFin.symm (p, π)).SameCycle a.succ b.succ ↔ π.SameCycle a b := by
  let q := decomposeFin.symm (p, π)
  have h0 : q 0 = p := decomposeFin_symm_apply_zero _ _
  constructor
  · refine Fin.cases ?_ (fun j => ?_) p
    · let r := decomposeFin.symm (0, π)
      intro h
      obtain ⟨k, hk⟩ := h.exists_nat_pow_eq
      have he (m : ℕ) : (r ^ m) a.succ = ((π ^ m) a).succ := by
        induction m with
        | zero => rfl
        | succ m ih =>
          rw [pow_succ', pow_succ', Perm.mul_apply, Perm.mul_apply, ih]
          simp [r]
      have hh : (π ^ k) a = b := Fin.succ_injective _ ((he k).symm.trans hk)
      rw [← hh]
      exact sameCycle_pow_right.mpr .rfl
    · let r := decomposeFin.symm (j.succ, π)
      let u : Fin (n+1) → Fin n := Fin.cases j id
      have hs (c : Fin (n+1)) : π.SameCycle (u c) (u (r c)) := by
        refine Fin.cases ?_ (fun x => ?_) c
        · have hz : r 0 = j.succ := decomposeFin_symm_apply_zero _ _
          rw [hz]
          exact SameCycle.rfl
        · have he : u (r x.succ) = π x := by
            by_cases hx : π x = j <;> simp [r, swap_apply_def, hx, u]
          rw [he]
          exact sameCycle_apply_right.mpr .rfl
      exact fun h => sameCycle_map r π u hs h
  · have h (x : Fin n) : q.SameCycle x.succ (π x).succ := by
      have he : q x.succ = swap 0 p (π x).succ := decomposeFin_symm_apply_succ _ _ _
      rw [← sameCycle_apply_left, he]
      by_cases hx : (π x).succ = p
      · rw [hx, swap_apply_right, ← h0]
        exact sameCycle_apply_right.mpr .rfl
      · simp [swap_apply_def, hx, SameCycle.refl]
    exact fun h' => sameCycle_map π q Fin.succ h h'

/-- Inserting zero before letter `j` adds it to exactly the cycle of `j`.
Collapsing zero to its successor proves the reverse inclusion. -/
theorem inserted_sameCycle (π : S n) (j i : Fin n) :
    (decomposeFin.symm (j.succ, π)).SameCycle 0 i.succ ↔ π.SameCycle j i := by
  let q := decomposeFin.symm (j.succ, π)
  have h0 : q 0 = j.succ := decomposeFin_symm_apply_zero _ _
  have h : q.SameCycle (q 0) i.succ ↔ q.SameCycle 0 i.succ := sameCycle_apply_left
  rw [h0] at h
  exact h.symm.trans (inserted_succ_sameCycle π j.succ j i)

theorem inserted_length (π : S n) (j : Fin n) :
    cycleLength (decomposeFin.symm (j.succ, π)) 0 = cycleLength π j + 1 := by
  simp only [cycleLength, Finset.card_filter]
  rw [Fin.sum_univ_succ]
  simp [inserted_sameCycle, SameCycle.refl, add_comm]

theorem fixed_length (π : S n) :
    cycleLength (decomposeFin.symm (0, π)) 0 = 1 := by
  let q := decomposeFin.symm (0, π)
  have hh : q 0 = 0 := decomposeFin_symm_apply_zero _ _
  have he : Finset.univ.filter (fun j => q.SameCycle 0 j) = {0} := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h => (h.eq_of_left hh).symm, fun h => h ▸ SameCycle.rfl⟩
  exact (congrArg Finset.card he).trans (Finset.card_singleton _)

theorem cycleLength_conjugate (π g : S n) (i : Fin n) :
    cycleLength (g * π * g⁻¹) (g i) = cycleLength π i := by
  simp only [cycleLength, Finset.card_filter]
  symm
  apply Fintype.sum_equiv g
  intro j
  simp [sameCycle_conj]

private theorem sum_cycleLength_mark (f : ℕ → ℝ) (i : Fin (n + 1)) :
    (∑ π : S (n+1), f (cycleLength π i)) =
      ∑ π : S (n+1), f (cycleLength π 0) := by
  let g := swap i 0
  apply Fintype.sum_equiv (MulAut.conj g).toEquiv
  intro π
  have h : g i = 0 := swap_apply_left _ _
  change _ = f (cycleLength (g * π * g⁻¹) 0)
  rw [← h, cycleLength_conjugate]

/-- For a uniform permutation of `n + 1` points each possible length has
exactly `n!` preimages. The test function form also handles thresholds. -/
theorem sum_marked_cycleLength (n : ℕ) (f : ℕ → ℝ) :
    (∑ π : S (n+1), f (cycleLength π 0)) =
      (Nat.factorial n : ℝ) * ∑ k : Fin (n+1), f (k.val + 1) := by
  induction n generalizing f with
  | zero =>
    rw [← decomposeFin.symm.sum_comp (fun π : S 1 => f (cycleLength π 0)),
      Fintype.sum_prod_type, Fin.sum_univ_succ]
    simp [fixed_length]
  | succ n ih =>
    rw [← decomposeFin.symm.sum_comp (fun π : S (n+2) => f (cycleLength π 0)),
      Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_succ (fun k : Fin (n+2) => f (k.val + 1))]
    have hs (j : Fin (n+1)) :
        (∑ π : S (n+1), f (cycleLength (decomposeFin.symm (j.succ, π)) 0)) =
          (Nat.factorial n : ℝ) * ∑ k : Fin (n+1), f (k.val + 1 + 1) := by
      simp only [inserted_length]
      exact (sum_cycleLength_mark (fun a => f (a + 1)) j).trans (ih (fun a => f (a + 1)))
    simp only [fixed_length, hs, Finset.sum_const, Finset.card_univ,
      Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul, Nat.factorial_succ,
      Nat.cast_mul, Fin.val_zero, Nat.zero_add, Fin.val_succ]
    ring

end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordCycleProfile.lean =====
section
/-! The joint law of a marked cycle and the lengths of all other cycles.
A histogram counts letters, so a cycle of length `a` contributes `a` in bin
`a`. This avoids any choice of labels when deleting the marked cycle. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}

def cycleProfile (π : S n) (t : ℕ) : ℕ :=
  ∑ i, if cycleLength π i = t then 1 else 0

def oneCycle (a t : ℕ) : ℕ := if a = t then a else 0

def otherCycles (π : S n) (i : Fin n) (t : ℕ) : ℕ :=
  ∑ j, if π.SameCycle i j then 0 else if cycleLength π j = t then 1 else 0

theorem cycleProfile_split (π : S n) (i : Fin n) :
    cycleProfile π = oneCycle (cycleLength π i) + otherCycles π i := by
  funext t
  have he (j : Fin n) (h : π.SameCycle i j) : cycleLength π i = cycleLength π j := by
    unfold cycleLength
    congr 1
    apply Finset.filter_congr
    exact fun k _ => ⟨h.symm.trans, h.trans⟩
  have hsum : oneCycle (cycleLength π i) t =
      ∑ j, if π.SameCycle i j then (if cycleLength π i = t then 1 else 0) else 0 := by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
    change oneCycle (cycleLength π i) t = cycleLength π i * _
    by_cases h : cycleLength π i = t <;> simp [oneCycle, h]
  rw [Pi.add_apply, hsum, otherCycles, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : π.SameCycle i j
  · simp [h, he j h]
  · simp [h]

private theorem conj_other (π g : S n) (i : Fin n) :
    otherCycles (g * π * g⁻¹) (g i) = otherCycles π i := by
  funext t
  symm
  apply Fintype.sum_equiv g
  intro j
  simp [sameCycle_conj, cycleLength_conjugate]

private theorem succ_length {π : S n} {p : Fin (n+1)} {j : Fin n}
    (h : ¬(decomposeFin.symm (p, π)).SameCycle 0 j.succ) :
    cycleLength (decomposeFin.symm (p, π)) j.succ = cycleLength π j := by
  have hn := mt SameCycle.symm h
  simp only [cycleLength, Finset.card_filter]
  rw [Fin.sum_univ_succ]
  simp [hn, inserted_succ_sameCycle]

private theorem fixed_other (π : S n) :
    otherCycles (decomposeFin.symm (0, π)) 0 = cycleProfile π := by
  funext t
  rw [otherCycles, Fin.sum_univ_succ]
  simp only [SameCycle.refl, ite_true, zero_add]
  apply Finset.sum_congr rfl
  intro j _
  have hn : ¬(decomposeFin.symm (0, π)).SameCycle 0 j.succ := fun h =>
    j.succ_ne_zero (h.eq_of_left (decomposeFin_symm_apply_zero _ _)).symm
  simp [hn, succ_length hn]

private theorem inserted_other (π : S n) (j : Fin n) :
    otherCycles (decomposeFin.symm (j.succ, π)) 0 = otherCycles π j := by
  funext t
  rw [otherCycles, Fin.sum_univ_succ]
  simp only [SameCycle.refl, ite_true, zero_add]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : π.SameCycle j i
  · simp [inserted_sameCycle, h]
  · have hn := mt (inserted_sameCycle π j i).mp h
    simp [inserted_sameCycle, h, succ_length hn]

/-- Mean of any statistic of the size histogram of a uniform permutation. -/
def profileMean (n : ℕ) (f : (ℕ → ℕ) → ℝ) :=
  (∑ π : S n, f (cycleProfile π)) / (Nat.factorial n : ℝ)

private theorem mark_zero (i : Fin (n+1)) (G : ℕ → (ℕ → ℕ) → ℝ) :
    (∑ π : S (n+1), G (cycleLength π i) (otherCycles π i)) =
      ∑ π : S (n+1), G (cycleLength π 0) (otherCycles π 0) := by
  let g := swap i 0
  apply Fintype.sum_equiv (MulAut.conj g).toEquiv
  intro π
  have h : g i = 0 := swap_apply_left _ _
  change _ = G (cycleLength (g * π * g⁻¹) 0) (otherCycles (g * π * g⁻¹) 0)
  rw [← h, cycleLength_conjugate, conj_other]

/-- Conditional on the length of the marked cycle, the other cycles have
the size histogram of a uniform permutation of the remaining letters.
The sum form is valid all the way down to the empty remainder. -/
theorem sum_marked_with_remainder (n : ℕ) (i : Fin (n+1)) (G : ℕ → (ℕ → ℕ) → ℝ) :
    (∑ π : S (n+1), G (cycleLength π i) (otherCycles π i)) =
      (Nat.factorial n : ℝ) * ∑ k : Fin (n+1), profileMean (n-k.val) (G (k.val+1)) := by
  induction n generalizing G with
  | zero =>
    rw [mark_zero, ← decomposeFin.symm.sum_comp
      (fun π : S 1 => G (cycleLength π 0) (otherCycles π 0)), Fintype.sum_prod_type,
      Fin.sum_univ_succ]
    simp [fixed_length, fixed_other, profileMean]
  | succ n ih =>
    rw [mark_zero, ← decomposeFin.symm.sum_comp
      (fun π : S (n+2) => G (cycleLength π 0) (otherCycles π 0)), Fintype.sum_prod_type,
      Fin.sum_univ_succ, Fin.sum_univ_succ
        (fun k : Fin (n+2) => profileMean (n+1-k.val) (G (k.val+1)))]
    have hs (j : Fin (n+1)) :
        (∑ π : S (n+1), G (cycleLength (decomposeFin.symm (j.succ, π)) 0)
          (otherCycles (decomposeFin.symm (j.succ, π)) 0)) =
        (Nat.factorial n : ℝ) * ∑ k : Fin (n+1), profileMean (n-k.val) (G (k.val+1+1)) := by
      simp only [inserted_length, inserted_other]
      exact ih j (fun a => G (a+1))
    have hz : (∑ π : S (n+1), G 1 (cycleProfile π)) =
        ((n+1).factorial : ℝ) * profileMean (n+1) (G 1) := by
      unfold profileMean
      exact (mul_div_cancel₀ _ (by exact_mod_cast (Nat.factorial_pos (n+1)).ne' :
        ((n+1).factorial : ℝ) ≠ 0)).symm
    simp only [fixed_length, fixed_other, hz, hs, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Fin.val_zero, Nat.zero_add, Fin.val_succ,
      Nat.sub_zero, Nat.succ_sub_succ_eq_sub, Nat.factorial_succ, Nat.cast_mul]
    ring

/-- The finite recursion obtained by deleting the cycle containing zero. -/
theorem profileMean_succ (n : ℕ) (f : (ℕ → ℕ) → ℝ) :
    profileMean (n+1) f =
      (∑ k : Fin (n+1), profileMean (n-k.val) (fun w => f (oneCycle (k.val+1) + w))) /
        ((n : ℝ)+1) := by
  have h := sum_marked_with_remainder n 0 (fun a w => f (oneCycle a + w))
  simp only [← cycleProfile_split] at h
  unfold profileMean
  rw [h, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  have hf : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  field_simp
  rfl

end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordProfileMoments.lean =====
section
/-! Size biasing a cycle bin and the two moments needed for the leading
character in the sharp total-variation estimate for Féray's word. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}

theorem profileMean_const (n : ℕ) (c : ℝ) : profileMean n (fun _ => c) = c := by
  simp only [profileMean, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by exact_mod_cast (Nat.factorial_pos n).ne')

/-- Weight by the number of letters in cycles of length `k+1`. The result
is the law of a forced cycle of that length plus a uniform remainder. -/
theorem profileMean_weighted (n : ℕ) (k : Fin (n+1)) (f : (ℕ → ℕ) → ℝ) :
    profileMean (n+1) (fun w => (w (k.val+1) : ℝ) * f w) =
      profileMean (n-k.val) (fun w => f (oneCycle (k.val+1) + w)) := by
  let G := fun (a : ℕ) (w : ℕ → ℕ) => if a = k.val+1 then f (oneCycle a + w) else 0
  have h (i : Fin (n+1)) :
      (∑ π : S (n+1), G (cycleLength π i) (otherCycles π i)) =
        (Nat.factorial n : ℝ) * profileMean (n-k.val) (fun w => f (oneCycle (k.val+1) + w)) := by
    rw [sum_marked_with_remainder, Finset.sum_eq_single k]
    · simp only [G, ↓reduceIte]
    · intro j _ hj
      have hne : j.val ≠ k.val := fun e => hj (Fin.ext e)
      simp [G, hne, profileMean]
    · simp
  have hπ (π : S (n+1)) : (cycleProfile π (k.val+1) : ℝ) * f (cycleProfile π) =
      ∑ i, G (cycleLength π i) (otherCycles π i) := by
    conv_lhs => lhs; arg 1; unfold cycleProfile
    rw [Nat.cast_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [G, ← cycleProfile_split, Nat.cast_ite, Nat.cast_zero, Nat.cast_one,
      ite_mul, one_mul, zero_mul]
  rw [profileMean]
  simp_rw [hπ]
  rw [Finset.sum_comm]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    Nat.factorial_succ, Nat.cast_mul]
  rw [← mul_assoc, mul_div_cancel_left₀]
  positivity

theorem profileMean_bin {t : ℕ} (ht : 0 < t) (h : t ≤ n) :
    profileMean n (fun w => (w t : ℝ)) = 1 := by
  cases n with
  | zero => omega
  | succ n =>
    cases t with
    | zero => omega
    | succ t =>
      simpa only [mul_one, profileMean_const] using
        profileMean_weighted n ⟨t, by omega⟩ (fun _ => 1)

theorem cycleLength_one_iff (π : S n) (i : Fin n) : cycleLength π i = 1 ↔ π i = i := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp h
    have key (x : Fin n) (hx : π.SameCycle i x) : x = j := by
      have hmem : x ∈ Finset.univ.filter (π.SameCycle i) := by simp [hx]
      rwa [hj, Finset.mem_singleton] at hmem
    exact (key _ (by simp [SameCycle.refl])).trans (key i .rfl).symm
  · intro h
    apply Finset.card_eq_one.mpr
    refine ⟨i, ?_⟩
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun h' => (h'.eq_of_left h).symm, fun e => e ▸ SameCycle.rfl⟩

/-- A nonfixed point is fixed by the square exactly on a two-cycle. -/
theorem cycleLength_two_iff (π : S n) (i : Fin n) :
    cycleLength π i = 2 ↔ π i ≠ i ∧ (π ^ 2) i = i := by
  let s := Finset.univ.filter (π.SameCycle i)
  have hi : i ∈ s := by simp [s, SameCycle.refl]
  have hp : π i ∈ s := by simp [s, SameCycle.refl]
  constructor
  · intro h
    have hn : π i ≠ i := fun he => by rw [(cycleLength_one_iff π i).mpr he] at h; contradiction
    have hsub : ({π i, i} : Finset (Fin n)) ⊆ s := by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl <;> assumption
    have he := Finset.eq_of_subset_of_card_le hsub (show s.card ≤ _ from
      by rw [show s.card = 2 from h]; simp [hn])
    have hm : π (π i) ∈ s := by simp [s, SameCycle.refl]
    rw [← he, Finset.mem_insert, Finset.mem_singleton] at hm
    exact ⟨hn, by rw [sq, Perm.mul_apply]; exact hm.resolve_left (fun e => hn (π.injective e))⟩
  · rintro ⟨hn, hsq⟩
    rw [sq, Perm.mul_apply] at hsq
    have hs : s = {π i, i} := by
      apply Finset.Subset.antisymm _ (by
        intro a ha
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha
        rcases ha with rfl | rfl <;> assumption)
      intro j hj
      obtain ⟨k, rfl⟩ := (Finset.mem_filter.mp hj).2.exists_nat_pow_eq
      clear hj
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Perm.mul_apply]
        rw [Finset.mem_insert, Finset.mem_singleton] at ih
        rcases ih with h | h <;> simp [h, hsq]
    change s.card = 2
    simp [hs, hn]

/-- The standard character in real coordinates. -/
def fixedExcess (π : S n) : ℝ := (cycleProfile π 1 : ℝ) - 1

theorem fixedExcess_conj (g π : S n) : fixedExcess (g * π * g⁻¹) = fixedExcess π := by
  unfold fixedExcess cycleProfile
  congr 2
  apply Fintype.sum_equiv g.symm
  intro i
  simpa only [Equiv.apply_symm_apply] using
    congrArg (fun a : ℕ => if a = 1 then 1 else 0 : ℕ → ℕ)
      (cycleLength_conjugate π g (g.symm i))

theorem fixedExcess_inv (π : S n) : fixedExcess π⁻¹ = fixedExcess π := by
  unfold fixedExcess cycleProfile
  have he (i : Fin n) : π⁻¹ i = i ↔ π i = i := by rw [Perm.inv_eq_iff_eq, eq_comm]
  simp only [cycleLength_one_iff, he]

theorem fixedExcess_one (n : ℕ) : fixedExcess (1 : S n) = (n : ℝ) - 1 := by
  simp [fixedExcess, cycleProfile, cycleLength_one_iff]

theorem fixedExcess_square (π : S n) :
    fixedExcess (π ^ 2) = fixedExcess π + cycleProfile π 2 := by
  have h : cycleProfile (π ^ 2) 1 = cycleProfile π 1 + cycleProfile π 2 := by
    unfold cycleProfile
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    by_cases he : π i = i
    · simp [cycleLength_one_iff, cycleLength_two_iff, sq, Perm.mul_apply, he]
    · simp [cycleLength_one_iff, cycleLength_two_iff, he]
  rw [fixedExcess, fixedExcess, h, Nat.cast_add]
  ring

theorem sum_fixedExcess (hn : 1 ≤ n) : (∑ π : S n, fixedExcess π) = 0 := by
  have h := profileMean_bin (t := 1) (by decide) hn
  rw [profileMean, div_eq_iff (by positivity), one_mul] at h
  simp [fixedExcess, Finset.sum_sub_distrib, h, Fintype.card_perm]

private theorem fixed_mixed (hn : 2 ≤ n) :
    (∑ π : S n, (cycleProfile π 1 : ℝ) * fixedExcess π) = (n.factorial : ℝ) := by
  cases n with
  | zero => omega
  | succ n =>
    have e : profileMean (n+1) (fun w => (w 1 : ℝ) * (w 1 - (1 : ℝ))) = 1 := by
      have h := profileMean_weighted n 0 (fun w => w 1 - (1 : ℝ))
      simpa [oneCycle, add_comm, profileMean_bin (n := n) (t := 1) (by decide) (by omega)] using h
    rw [profileMean, div_eq_iff (by positivity), one_mul] at e
    exact e

private theorem twoCycle_mixed (hn : 3 ≤ n) :
    (∑ π : S n, (cycleProfile π 2 : ℝ) * fixedExcess π) = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    have e := profileMean_weighted n ⟨1,by omega⟩ (fun w => w 1 - (1 : ℝ))
    have hz : profileMean (n-1) (fun w => w 1 - (1 : ℝ)) = 0 := by
      rw [profileMean, show (∑ π : S (n-1), ((cycleProfile π 1 : ℝ) - 1)) = 0 from
        sum_fixedExcess (by omega), zero_div]
    have h : profileMean (n+1) (fun w => (w 2 : ℝ) * (w 1 - (1 : ℝ))) = 0 := by
      simpa [oneCycle, hz] using e
    rwa [profileMean, div_eq_iff (by positivity), zero_mul] at h

theorem sum_fixedExcess_sq (hn : 2 ≤ n) :
    (∑ π : S n, fixedExcess π ^ 2) = (n.factorial : ℝ) := by
  have h (π : S n) : fixedExcess π ^ 2 = (cycleProfile π 1 : ℝ) * fixedExcess π -
      fixedExcess π := by unfold fixedExcess; ring
  simp_rw [h]
  rw [Finset.sum_sub_distrib, fixed_mixed hn, sum_fixedExcess (by omega), sub_zero]

/-- The numerator of the standard-character coefficient of the actual word. -/
theorem sum_fixedExcess_power (hn : 3 ≤ n) :
    (∑ π : S n, fixedExcess (π ^ 2) * fixedExcess π) = (n.factorial : ℝ) := by
  simp_rw [fixedExcess_square, add_mul, ← sq]
  rw [Finset.sum_add_distrib, sum_fixedExcess_sq (by omega), twoCycle_mixed hn, add_zero]

end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordShortMoments.lean =====
section
/-! Uniform short-cycle moment bounds for the two quadratic characters in
Féray's word. The histogram counts letters rather than cycles. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}

def shortLetters (w : ℕ → ℕ) : ℝ :=
  ∑ i : Fin 4, (w (i.val+1) : ℝ)

theorem shortLetters_nonneg (w : ℕ → ℕ) : 0 ≤ shortLetters w :=
  Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

private theorem shortLetters_add (k : Fin 4) (w : ℕ → ℕ) :
    shortLetters (oneCycle (k.val+1) + w) = (k.val+1 : ℕ) + shortLetters w := by
  simp only [shortLetters, Pi.add_apply, Nat.cast_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.sum_eq_single k]
  · simp [oneCycle]
  · intro j _ h
    simp [oneCycle, show k.val ≠ j.val from fun e => h (Fin.ext e.symm)]
  · simp

private theorem cycleLength_le (π : S n) (i : Fin n) : cycleLength π i ≤ n :=
  (Finset.card_filter_le _ _).trans (by simp)

private theorem profileMean_mono {f g : (ℕ → ℕ) → ℝ} (n : ℕ) (h : ∀ w, f w ≤ g w) :
    profileMean n f ≤ profileMean n g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun _ _ => h _) (Nat.cast_nonneg _)

private theorem shortLetters_step (p : ℕ) (k : Fin 4) (a : ℝ) (ha : 0 ≤ a)
    (ih : ∀ (m : ℕ) (b : ℝ), 0 ≤ b → profileMean m (fun w => (b + shortLetters w)^p) ≤
      (b + 4 * p)^p) (n : ℕ) :
    profileMean n (fun w => (w (k.val+1) : ℝ) * (a + shortLetters w)^p) ≤
      (a + 4 + 4 * p)^p := by
  by_cases hk : k.val+1 ≤ n
  · cases n with
    | zero => omega
    | succ n =>
      let j : Fin (n+1) := ⟨k.val, by omega⟩
      rw [profileMean_weighted n j (fun w => (a + shortLetters w)^p)]
      apply le_trans _ (ih (n-k.val) (a+4) (by positivity))
      apply profileMean_mono
      intro w
      change (a + shortLetters (oneCycle (k.val+1) + w)) ^ p ≤ _
      rw [shortLetters_add, ← add_assoc]
      have he : ((k.val+1 : ℕ) : ℝ) ≤ 4 := by exact_mod_cast k.isLt
      have := shortLetters_nonneg w
      gcongr
  · have h (π : S n) : cycleProfile π (k.val+1) = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      simp [show cycleLength π i ≠ k.val + 1 from fun e => hk (e ▸ cycleLength_le π i)]
    simp only [profileMean, h, Nat.cast_zero, zero_mul, Finset.sum_const_zero, zero_div]
    positivity

/-- A uniform bound for every fixed moment. Weighting by one of the four
bins deletes its marked cycle and shifts the scalar offset by at most four. -/
theorem shortLetters_moment (p n : ℕ) (a : ℝ) (ha : 0 ≤ a) :
    profileMean n (fun w => (a + shortLetters w)^p) ≤ (a + 4 * p)^p := by
  induction p generalizing n a with
  | zero => simp [profileMean_const]
  | succ p ih =>
    let H := fun w => (a + shortLetters w)^p
    have hH : profileMean n H ≤ (a + 4 + 4 * p)^p := by
      apply (ih n a ha).trans
      gcongr
      linarith
    have he : profileMean n (fun w => (a + shortLetters w)^(p+1)) =
        a * profileMean n H +
        ∑ k : Fin 4, profileMean n (fun w => (w (k.val+1) : ℝ) * H w) := by
      simp only [pow_succ', add_mul, profileMean, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← mul_div_assoc, ← Finset.sum_div]
      simp only [shortLetters, Finset.sum_mul, H]
      rw [Finset.sum_comm, add_div]
    rw [he]
    calc
      _ ≤ a * (a+4+4*p)^p + ∑ _ : Fin 4, (a+4+4*p)^p :=
        add_le_add (mul_le_mul_of_nonneg_left hH ha)
          (Finset.sum_le_sum fun k _ => shortLetters_step p k a ha ih n)
      _ = (a+4) * (a+4+4*p)^p := by simp; ring
      _ ≤ (a+4+4*p) * (a+4+4*p)^p := by
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
      _ = _ := by rw [← pow_succ']; push_cast; congr 1; ring

private theorem cycleLength_pos (π : S n) (i : Fin n) : 0 < cycleLength π i :=
  Finset.card_pos.mpr ⟨i, by simp [SameCycle.refl]⟩

private theorem cycleLength_le_pow {d : ℕ} (hd : 0 < d) (π : S n) (i : Fin n)
    (hi : (π^d) i = i) : cycleLength π i ≤ d := by
  let s := (Finset.range d).image (fun k => (π^k) i)
  have h : Finset.univ.filter (π.SameCycle i) ⊆ s := by
    intro x hx
    obtain ⟨k, rfl⟩ := (Finset.mem_filter.mp hx).2.exists_nat_pow_eq
    refine Finset.mem_image.mpr ⟨k % d, Finset.mem_range.mpr (Nat.mod_lt _ hd), ?_⟩
    have he (m : ℕ) : ((π ^ d) ^ m) i = i := by
      induction m with
      | zero => simp
      | succ m hm => rw [pow_succ', Perm.mul_apply, hm, hi]
    conv_rhs => rw [← Nat.mod_add_div k d, pow_add, pow_mul, Perm.mul_apply, he]
  exact (Finset.card_le_card h).trans
    (Finset.card_image_le.trans (Finset.card_range d).le)

theorem fixed_power_le_short {d : ℕ} (hd : 0 < d) (hd' : d ≤ 4) (π : S n) :
    (cycleProfile (π^d) 1 : ℝ) ≤ shortLetters (cycleProfile π) := by
  simp only [cycleProfile, shortLetters, Nat.cast_sum, cycleLength_one_iff]
  rw [Finset.sum_comm (f := fun (k : Fin 4) i =>
    ((if cycleLength π i = k.val+1 then 1 else 0 : ℕ) : ℝ))]
  refine Finset.sum_le_sum fun i _ => ?_
  by_cases he : (π^d) i = i
  · have h₁ := cycleLength_le_pow hd π i he
    have h₂ := cycleLength_pos π i
    let k : Fin 4 := ⟨cycleLength π i - 1, by omega⟩
    have hk : cycleLength π i = k.val+1 := by dsimp [k]; omega
    refine le_trans ?_ (Finset.single_le_sum (f := fun j : Fin 4 =>
      ((if cycleLength π i = j.val+1 then 1 else 0 : ℕ) : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_univ k))
    simp [he, hk]
  · simp only [he, ↓reduceIte, Nat.cast_zero]
    exact Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _

end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordParityCharacter.lean =====
section
namespace FerayConjugatePowerWord.Mixture

open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The sign fiber is stable under left multiplication by any even permutation. -/
private def translateSignFiber (c : S n) (a : alternatingGroup (Fin n)) :
    (Equiv.Perm.ofSign c.sign : Finset (S n)) ≃ (Equiv.Perm.ofSign c.sign : Finset (S n)) where
  toFun z := ⟨a.val * z.val, Equiv.Perm.mem_ofSign.mpr (by
    rw [map_mul, Equiv.Perm.mem_alternatingGroup.mp a.property, one_mul]
    exact Equiv.Perm.mem_ofSign.mp z.property)⟩
  invFun z := ⟨a.val⁻¹ * z.val, Equiv.Perm.mem_ofSign.mpr (by
    rw [map_mul, map_inv, Equiv.Perm.mem_alternatingGroup.mp a.property, inv_one, one_mul]
    exact Equiv.Perm.mem_ofSign.mp z.property)⟩
  left_inv z := Subtype.ext (inv_mul_cancel_left _ _)
  right_inv z := Subtype.ext (mul_inv_cancel_left _ _)

/-- The ordinary character coefficient of the actual uniform sign-fiber law vanishes
if the restricted representation has no nonzero alternating-group invariant. -/
theorem parityAtom_character_zero_of_invariants_bot (ρ : Representation ℂ (S n) V) (c : S n)
    (hinv : Representation.invariants (ρ.comp (alternatingGroup (Fin n)).subtype) = ⊥) :
    (∑ z : S n, (parityAtom c z : ℂ) * ρ.character z) = 0 := by
  let s := (Equiv.Perm.ofSign c.sign : Finset (S n))
  let T : Module.End ℂ V := ∑ z : s, ρ z.val
  have hT (a : alternatingGroup (Fin n)) : ρ a.val * T = T := by
    simp only [T, Finset.mul_sum, ← map_mul]
    exact (translateSignFiber c a).sum_comp (fun z => ρ z.val)
  have hzero : T = 0 := by
    ext v
    have hv : T v ∈ Representation.invariants (ρ.comp (alternatingGroup (Fin n)).subtype) := by
      intro a
      exact LinearMap.congr_fun (hT a) v
    rwa [hinv] at hv
  have hchars : ∑ z ∈ s, ρ.character z = 0 := by
    have h := congrArg (LinearMap.trace ℂ V) hzero
    simpa only [T, map_sum, map_zero, Representation.character, Finset.sum_coe_sort] using h
  calc
    _ = ∑ z ∈ s, (1 / (s.card : ℂ)) * ρ.character z := by
      change _ = ∑ z ∈ Finset.univ.filter (fun z : S n => z.sign = c.sign), _
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro z _
      by_cases h : z.sign = c.sign <;> simp [parityAtom, s, h]
    _ = 0 := by rw [← Finset.mul_sum, hchars, mul_zero]

/-- For an irreducible representation it suffices that one even permutation acts nontrivially. -/
theorem parityAtom_character_zero_of_nontrivial_even (ρ : Representation ℂ (S n) V)
    [Representation.IsIrreducible ρ] (c : S n)
    (hnon : ∃ a : alternatingGroup (Fin n), ρ a.val ≠ 1) :
    (∑ z : S n, (parityAtom c z : ℂ) * ρ.character z) = 0 := by
  apply parityAtom_character_zero_of_invariants_bot
  let H := alternatingGroup (Fin n)
  let W : Subrepresentation ρ :=
    ⟨Representation.invariants (ρ.comp H.subtype), fun g _ hv => ρ.le_comap_invariants H g hv⟩
  rcases eq_bot_or_eq_top W with h | h
  · exact congrArg Subrepresentation.toSubmodule h
  · exfalso
    obtain ⟨a, ha⟩ := hnon
    apply ha
    ext v
    have hw : v ∈ W := h.symm ▸ (show v ∈ (⊤ : Subrepresentation ρ) from trivial)
    exact (show v ∈ Representation.invariants (ρ.comp H.subtype) from hw) a

variable [FiniteDimensional ℂ V]

/-- An irreducible of dimension greater than one cannot factor through the sign quotient. -/
theorem exists_nontrivial_even_of_one_lt_finrank (ρ : Representation ℂ (S n) V)
    [Representation.IsIrreducible ρ] (hd : 1 < Module.finrank ℂ V) :
    ∃ a : alternatingGroup (Fin n), ρ a.val ≠ 1 := by
  by_contra! heven
  let H := (Equiv.Perm.sign : S n →* ℤˣ).ker
  let _ : Representation.IsTrivial (ρ.comp H.subtype) := ⟨heven⟩
  let π := ρ.ofQuotient H
  let e : (S n ⧸ H) ≃* (Equiv.Perm.sign : S n →* ℤˣ).range := QuotientGroup.quotientKerEquivRange (Equiv.Perm.sign : S n →* ℤˣ)
  let _ : IsMulCommutative ((S n) ⧸ H) := IsMulCommutative.of_comm (by
    intro x y
    apply e.injective
    rw [map_mul, map_mul, mul_comm])
  let pull (W : Subrepresentation π) : Subrepresentation ρ :=
    ⟨W.toSubmodule, fun g _ hv => W.apply_mem_toSubmodule (g : (S n) ⧸ H) hv⟩
  let lift (W : Subrepresentation ρ) : Subrepresentation π :=
    ⟨W.toSubmodule, fun g _ hv => QuotientGroup.induction_on g (fun a => W.apply_mem_toSubmodule a hv)⟩
  let E : Subrepresentation π ≃o Subrepresentation ρ :=
    { toFun := pull
      invFun := lift
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  let _ : Representation.IsIrreducible π :=
    E.isSimpleOrder_iff.mpr inferInstance
  have hr := Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative π
  omega


/-- Every irreducible character of degree greater than one has zero coefficient
on either represented parity coset, including in the low permutation degrees. -/
theorem parityAtom_character_zero_of_one_lt_finrank (ρ : Representation ℂ (S n) V)
    [Representation.IsIrreducible ρ] (c : S n) (hd : 1 < Module.finrank ℂ V) :
    (∑ z : S n, (parityAtom c z : ℂ) * ρ.character z) = 0 :=
  parityAtom_character_zero_of_nontrivial_even ρ c (exists_nontrivial_even_of_one_lt_finrank ρ hd)

end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordCharacterClass.lean =====
section
/-! Fourier coefficient of the concrete uniform class measures used by Féray’s word. -/
namespace FerayConjugatePowerWord.Mixture

open scoped Classical
noncomputable section

variable {G k V : Type*} [Group G] [Fintype G] [Field k] [IsAlgClosed k] [CharZero k]
  [AddCommGroup V] [Module k V] [FiniteDimensional k V]

private def conjugateMember (q : ConjClasses G) (t : G) (a : ClassMembers q) : ClassMembers q :=
  ⟨t * a.val * t⁻¹,
    (ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨t, rfl⟩).symm).trans a.property⟩

private def conjugateMembersEquiv (q : ConjClasses G) (t : G) : ClassMembers q ≃ ClassMembers q where
  toFun := conjugateMember q t
  invFun := conjugateMember q t⁻¹
  left_inv x := Subtype.ext (by simp [conjugateMember, mul_assoc])
  right_inv x := Subtype.ext (by simp [conjugateMember, mul_assoc])

private def classSumIntertwiner (ρ : Representation k G V) (q : ConjClasses G) :
    ρ.IntertwiningMap ρ where
  toLinearMap := ∑ a : ClassMembers q, ρ a.val
  isIntertwining' t := by
    change (∑ a : ClassMembers q, ρ a.val) * ρ t = ρ t * (∑ a : ClassMembers q, ρ a.val)
    rw [Finset.sum_mul, Finset.mul_sum]
    let e := conjugateMembersEquiv q t
    calc
      (∑ a : ClassMembers q, ρ a.val * ρ t) =
          ∑ a : ClassMembers q, ρ (e a).val * ρ t :=
        (e.sum_comp (fun a : ClassMembers q => ρ a.val * ρ t)).symm
      _ = _ := by
        apply Finset.sum_congr rfl
        intro a _
        simp [e, conjugateMembersEquiv, conjugateMember, ← map_mul, mul_assoc]

/-- The Fourier transform of the uniform law on an actual conjugacy class is the
character ratio times the identity, for each irreducible representation. -/
theorem uniformClass_fourier_scalar (ρ : Representation k G V) [Representation.IsIrreducible ρ]
    (c : G) :
    (Fintype.card (ClassMembers (ConjClasses.mk c)) : k)⁻¹ •
      (∑ a : ClassMembers (ConjClasses.mk c), ρ a.val) =
      (ρ.character c / (Module.finrank k V : k)) • (1 : Module.End k V) := by
  let q := ConjClasses.mk c
  let a := classSumIntertwiner ρ q
  obtain ⟨s, hs⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := ρ)).surjective a
  have hscalar : (∑ u : ClassMembers q, ρ u.val) = s • (1 : Module.End k V) := by
    exact (congrArg Representation.IntertwiningMap.toLinearMap hs).symm
  have hchar (u : ClassMembers q) : ρ.character u.val = ρ.character c := by
    obtain ⟨t, ht⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp u.property)
    rw [← ht, ρ.char_conj]
  change ∀ u : ClassMembers q, LinearMap.trace k V (ρ u.val) = ρ.character c at hchar
  have ht := congrArg (LinearMap.trace k V) hscalar
  simp only [map_sum, hchar, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, map_smul, LinearMap.trace_one, smul_eq_mul] at ht
  let _ : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra k G) ρ.asModule
  have hd : (Module.finrank k V : k) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  have hq : (Fintype.card (ClassMembers q) : k) ≠ 0 := by
    have hp := Fintype.card_pos_iff.mpr (show Nonempty (ClassMembers q) from ⟨⟨c, rfl⟩⟩)
    exact_mod_cast hp.ne'
  change (Fintype.card (ClassMembers q) : k)⁻¹ • (∑ u : ClassMembers q, ρ u.val) = _
  rw [hscalar, smul_smul]
  congr 1
  field_simp
  linear_combination -ht

end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordCharacterMoment.lean =====
section
/-! Character moments of the ordered class-product atoms used for Féray’s word. -/

namespace FerayConjugatePowerWord.Mixture

open scoped Classical
noncomputable section

variable {G V : Type*} [Group G] [Fintype G] [AddCommGroup V] [Module ℂ V]
  [FiniteDimensional ℂ V]

private theorem sum_product_character_counts (q r : ConjClasses G) (f : G → ℂ) :
    (∑ z : G, (Nat.card (ClassProducts q r z) : ℂ) * f z) =
      ∑ a : ClassMembers q, ∑ b : ClassMembers r, f (a.val * b.val) := by
  let e : (Σ z : G, ClassProducts q r z) ≃ ClassMembers q × ClassMembers r :=
    { toFun := fun p => (⟨p.2.val.1, p.2.property.1⟩, ⟨p.2.val.2, p.2.property.2.1⟩)
      invFun := fun ab => ⟨ab.1.val * ab.2.val, ⟨(ab.1.val, ab.2.val), ab.1.property, ab.2.property, rfl⟩⟩
      left_inv := by rintro ⟨z, ⟨⟨a, b⟩, ha, hb, rfl⟩⟩; rfl
      right_inv := fun _ => rfl }
  calc
    _ = ∑ z : G, ∑ _p : ClassProducts q r z, f z := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
    _ = ∑ p : (Σ z : G, ClassProducts q r z), f p.1 := (Fintype.sum_sigma (fun p : (Σ z : G, ClassProducts q r z) => f p.1)).symm
    _ = ∑ ab : ClassMembers q × ClassMembers r, f (ab.1.val * ab.2.val) :=
      Fintype.sum_equiv e _ _ fun p => congrArg f p.2.property.2.2.symm
    _ = _ := Fintype.sum_prod_type _

/-- The Fourier character moment of the repository's actual class-product atom. -/
theorem classProductAtom_character (ρ : Representation ℂ G V) [Representation.IsIrreducible ρ]
    (g h : G) :
    (∑ z : G, (classProductAtom (ConjClasses.mk g) (ConjClasses.mk h) z : ℂ) * ρ.character z) =
      ρ.character g * ρ.character h / (Module.finrank ℂ V : ℂ) := by
  let q := ConjClasses.mk g
  let r := ConjClasses.mk h
  let A := ClassMembers q
  let B := ClassMembers r
  have hexp : (∑ z : G, (classProductAtom q r z : ℂ) * ρ.character z) =
      (Fintype.card A : ℂ)⁻¹ * (Fintype.card B : ℂ)⁻¹ *
        (∑ a : A, ∑ b : B, ρ.character (a.val * b.val)) := by
    rw [← sum_product_character_counts q r ρ.character, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    simp only [classProductAtom, Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_natCast,
      Nat.card_eq_fintype_card, div_eq_mul_inv, mul_inv_rev, A, B]
    ring
  rw [hexp]
  calc
    _ = LinearMap.trace ℂ V (((Fintype.card A : ℂ)⁻¹ • (∑ u : A, ρ u.val)) *
          ((Fintype.card B : ℂ)⁻¹ • (∑ v : B, ρ v.val))) := by
      have htrace : LinearMap.trace ℂ V ((∑ u : A, ρ u.val) * (∑ v : B, ρ v.val)) =
          ∑ u : A, ∑ v : B, ρ.character (u.val * v.val) := by
        rw [Finset.sum_mul]
        simp only [Finset.mul_sum, map_sum, Representation.character, map_mul]
      simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, map_smul, smul_eq_mul, htrace]
      ring
    _ = _ := by
      rw [uniformClass_fourier_scalar ρ g, uniformClass_fourier_scalar ρ h]
      let _ : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) ρ.asModule
      have hd : (Module.finrank ℂ V : ℂ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
      simp only [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, one_mul, map_smul,
        LinearMap.trace_one, smul_eq_mul]
      field_simp

end

noncomputable section
local notation "S" n:arg => Equiv.Perm (Fin n)

variable {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The character coefficient of the original word from its actual ordered-input mass. -/
theorem wordMass_character (ρ : Representation ℂ (S n) V) [Representation.IsIrreducible ρ] :
    (∑ z : S n, (wordMass n z : ℂ) * ρ.character z) =
      (∑ c : S n, ρ.character (c ^ 2) * ρ.character c / (Module.finrank ℂ V : ℂ)) /
        (Fintype.card (S n) : ℂ) := by
  let p := fun (c z : S n) => classProductAtom (ConjClasses.mk (c ^ 2)) (ConjClasses.mk c) z
  have hm (z : S n) : wordMass n z = (∑ c : S n, p c z) / (Fintype.card (S n) : ℝ) := by
    simpa only [p, wordMass, WordInputs, Nat.card_eq_fintype_card, Fintype.card_subtype]
      using word_representative_mixture z
  have hc (c : S n) : (∑ z : S n, (p c z : ℂ) * ρ.character z) =
      ρ.character (c ^ 2) * ρ.character c / (Module.finrank ℂ V : ℂ) :=
    classProductAtom_character ρ (c ^ 2) c
  calc
    _ = (∑ z : S n, ∑ c : S n, (p c z : ℂ) * ρ.character z) / (Fintype.card (S n) : ℂ) := by
      rw [Finset.sum_div]
      apply Finset.sum_congr rfl
      intro z _
      rw [hm, Complex.ofReal_div, Complex.ofReal_sum, Complex.ofReal_natCast, ← Finset.sum_mul]
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [hc]


end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordSpectralEstimate.lean =====
section
/-! Quantitative use of the character and zeta estimates in §2 of the Féray proof. -/

namespace FerayConjugatePowerWord.Mixture

open Filter FerayConjugatePowerWord.Cycles
open scoped Topology

private theorem sum_rpow_bound {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i, 0 ≤ f i) {p : ℝ} (hp : 1 ≤ p) :
    ∑ i ∈ s, (f i) ^ p ≤ (∑ i ∈ s, f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Real.zero_rpow (by linarith : p ≠ 0)]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (add_le_add_right ih _).trans
      (Real.add_rpow_le_rpow_add (hf a) (Finset.sum_nonneg fun i _ => hf i) hp)

private theorem spectral_sum_bound {ι : Type*} [Fintype ι] (d a b : ι → ℝ)
    (hd : ∀ i, 0 < d i) (ha₀ : ∀ i, 0 ≤ a i) (hb₀ : ∀ i, 0 ≤ b i)
    {q : ℝ} (hq : q ≤ 1 / 4) (ha : ∀ i, a i ≤ d i ^ q) (hb : ∀ i, b i ≤ d i ^ q) :
    ∑ i, ((a i * b i) ^ 2 / (d i) ^ 2) ≤ (∑ i, (d i)⁻¹) ^ (2 - 4 * q : ℝ) := by
  refine (Finset.sum_le_sum fun i _ => ?_).trans
    (sum_rpow_bound Finset.univ (fun i => (d i)⁻¹) (fun i => inv_nonneg.mpr (hd i).le) (by linarith))
  have h := mul_le_mul (ha i) (hb i) (hb₀ i) (Real.rpow_nonneg (hd i).le q)
  calc
    (a i * b i) ^ 2 / (d i) ^ 2
        ≤ (d i ^ q * d i ^ q) ^ 2 / (d i) ^ 2 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀ (mul_nonneg (ha₀ i) (hb₀ i)) h 2) (sq_nonneg _)
    _ = ((d i)⁻¹) ^ (2 - 4 * q : ℝ) := by
      rw [← Real.rpow_add (hd i), ← Real.rpow_two (d i ^ (q + q)),
        ← Real.rpow_mul (hd i).le, ← Real.rpow_two (d i),
        ← Real.rpow_sub (hd i), ← Real.rpow_neg_eq_inv_rpow]
      congr 1
      ring

theorem eventually_loglog_ratio_le (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, (Real.log (Real.log n) + a) / Real.log n ≤ b := by
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have h₁ := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hlog
  have h₂ := (tendsto_const_nhds (x := a)).mul (tendsto_inv_atTop_zero.comp hlog)
  have h := (h₁.add h₂).eventually_le_const (show 0 + a * 0 < b by simpa)
  simpa only [Function.comp_apply, id_eq, zero_add, mul_zero, add_div, div_eq_mul_inv, add_mul] using h

private theorem scale_bound {x a B : ℝ} (hx : 1 < x) (hB : 1 ≤ B)
    (q : ℝ) (hq : q = (Real.log (Real.log x) + a) / Real.log x)
    (hn : 0 ≤ q) :
    (B / x) ^ (2 - 4 * q : ℝ) ≤ (B * Real.exp (2 * a) * (Real.log x ^ 2 / x)) ^ 2 := by
  have hx' := (zero_lt_one.trans hx)
  have hl := Real.log_pos hx
  have hp : x ^ q = Real.log x * Real.exp a := by
    rw [Real.rpow_def_of_pos hx', hq, show Real.log x * ((Real.log (Real.log x) + a) / Real.log x) = Real.log (Real.log x) + a by field_simp, Real.exp_add, Real.exp_log hl]
  have hfour : x ^ (4 * q : ℝ) = (Real.log x * Real.exp a) ^ 4 := by
    rw [mul_comm, Real.rpow_mul hx'.le, hp]
    norm_cast
  have hb' : B ^ (2 - 4 * q : ℝ) ≤ B ^ (2 : ℕ) := by
    rw [← Real.rpow_two]
    exact Real.rpow_le_rpow_of_exponent_le hB (by linarith)
  rw [Real.div_rpow (by linarith) hx'.le, Real.rpow_sub hx', Real.rpow_two, hfour, div_div_eq_mul_div]
  calc
    _ ≤ B ^ 2 * (Real.log x * Real.exp a) ^ 4 / x ^ 2 := by
      gcongr
    _ = _ := by rw [show 2 * a = a + a by ring, Real.exp_add]; ring

/-- The three inequalities used in §2 suffice for the two classes in Féray's word.
The finite index at each size represents the ordinary irreducible characters other than
trivial and sign. Its instantiation, the parity-coset Fourier bound, the uniform
character estimate and the fixed-exponent zeta bound are inputs. -/
theorem typicalClassMixing_of_character_estimates
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (dim : ∀ n, ι n → ℕ) (char : ∀ n, ι n → Equiv.Perm (Fin n) → ℂ)
    (hd : ∀ n i, 0 < dim n i) (A B : ℝ)
    (hFourier : ∀ᶠ n : ℕ in atTop, ∀ c : Equiv.Perm (Fin n),
      4 * atomTV (classProductAtom (ConjClasses.mk (c ^ 2)) (ConjClasses.mk c)) (parityAtom c) ^ 2 ≤
        ∑ i, (‖char n i (c ^ 2)‖ * ‖char n i c‖) ^ 2 / (dim n i : ℝ) ^ 2)
    (hchar : ∀ᶠ n : ℕ in atTop, ∀ (i : ι n) (g : Equiv.Perm (Fin n)),
      ‖char n i g‖ ≤ (dim n i : ℝ) ^ ((Real.log (cycleCount g) + A) / Real.log n))
    (hzeta : ∀ᶠ n : ℕ in atTop, (∑ i : ι n, (dim n i : ℝ)⁻¹) ≤ B / n) :
    TypicalClassMixing := by
  let K : ℝ := 8 / Real.log 2
  have hK : 0 < K := by dsimp [K]; positivity
  let a := Real.log K + A
  let b := max 1 B
  have hb : 1 ≤ b := le_max_left _ _
  refine ⟨b * Real.exp (2 * a), mul_nonneg (by linarith) (Real.exp_pos _).le, ?_⟩
  have hlog := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  have hloglog := Real.tendsto_log_atTop.comp hlog
  filter_upwards [hFourier, hchar, hzeta, eventually_loglog_ratio_le a (b := 1/4) (by norm_num),
    hloglog.eventually_ge_atTop (-a), eventually_ge_atTop 2] with n fourier chars zeta hquarter hlarge hn
  intro c hs hc
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hl := Real.log_pos hn'
  let q := (Real.log (Real.log n) + a) / Real.log n
  have hq₀ : 0 ≤ q := div_nonneg (by change -a ≤ Real.log (Real.log n) at hlarge; linarith) hl.le
  have hds (i : ι n) : (1 : ℝ) ≤ dim n i := by exact_mod_cast hd n i
  have hp (g : Equiv.Perm (Fin n)) (hg : (cycleCount g : ℝ) ≤ K * Real.log n) (i : ι n) :
      ‖char n i g‖ ≤ (dim n i : ℝ) ^ q := by
    have : Nonempty (Quotient (Equiv.Perm.SameCycle.setoid g)) := ⟨Quotient.mk _ ⟨0, by omega⟩⟩
    have hcnt : 0 < cycleCount g := Nat.card_pos
    have hlg := Real.log_le_log (by exact_mod_cast hcnt : (0 : ℝ) < cycleCount g) hg
    rw [Real.log_mul hK.ne' hl.ne'] at hlg
    apply (chars i g).trans
    apply Real.rpow_le_rpow_of_exponent_le (hds i)
    apply div_le_div_of_nonneg_right _ hl.le
    dsimp [a]
    linarith
  have hbase : 8 * Real.logb 2 n = K * Real.log n := by
    rw [Real.logb]; dsimp [K]; ring
  have hg := hp (c ^ 2) (hs.trans_eq hbase)
  have hlogb : 0 ≤ Real.logb 2 n := by rw [Real.logb]; positivity
  have hh := hp c ((hc.trans (by linarith : 4 * Real.logb 2 n ≤ 8 * Real.logb 2 n)).trans_eq hbase)
  have hr := spectral_sum_bound (fun i => (dim n i : ℝ)) (fun i => ‖char n i (c ^ 2)‖) (fun i => ‖char n i c‖)
    (fun i => zero_lt_one.trans_le (hds i)) (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hquarter hg hh
  have hzb : (∑ i : ι n, (dim n i : ℝ)⁻¹) ≤ b / n :=
    zeta.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))
  have hpower := Real.rpow_le_rpow (by positivity) hzb (show 0 ≤ 2 - 4 * q by change q ≤ 1/4 at hquarter; linarith)
  have hfinal := (((fourier c).trans hr).trans hpower).trans (scale_bound hn' hb q rfl hq₀)
  let δ := atomTV (classProductAtom (ConjClasses.mk (c ^ 2)) (ConjClasses.mk c)) (parityAtom c)
  have hδ : 0 ≤ δ := by dsimp [δ, atomTV]; positivity
  have hC : 0 ≤ b * Real.exp (2 * a) * (Real.log n ^ 2 / n) := by
    have : 0 ≤ b := by linarith
    positivity
  apply (sq_le_sq₀ hδ hC).mp
  exact (show δ ^ 2 ≤ 4 * δ ^ 2 by nlinarith [sq_nonneg δ]).trans hfinal

end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordCharacterTransfer.lean =====
section
/-! Connect the quantitative class-mixing calculation to actual irreducible
characters and the ordered class-product probability of Féray's word. -/

namespace FerayConjugatePowerWord.Mixture

open Filter FerayConjugatePowerWord.Cycles
open scoped Topology

private theorem atomTV_sq_le_energy {G : Type*} [Fintype G] (p q : G → ℝ) :
    4 * atomTV p q ^ 2 ≤ Fintype.card G * ∑ z, (p z - q z) ^ 2 := by
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset G) (fun _ => (1 : ℝ)) (fun z => |p z - q z|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, sq_abs] at h
  unfold atomTV
  linarith

/-- The ordinary character of each higher-dimensional irreducible has the same
moment under the centered class-product law as under the class product itself. -/
theorem centeredClassProduct_character {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℂ V]
    [FiniteDimensional ℂ V] (ρ : Representation ℂ (Equiv.Perm (Fin n)) V)
    [Representation.IsIrreducible ρ] (c : Equiv.Perm (Fin n)) (hd : 1 < Module.finrank ℂ V) :
    (∑ z, ((classProductAtom (ConjClasses.mk (c ^ 2)) (ConjClasses.mk c) z : ℂ) -
      (parityAtom c z : ℂ)) * ρ.character z) =
      ρ.character (c ^ 2) * ρ.character c / (Module.finrank ℂ V : ℂ) := by
  simp only [sub_mul, Finset.sum_sub_distrib, parityAtom_character_zero_of_one_lt_finrank ρ c hd,
    sub_zero, classProductAtom_character]

/-- The squared discrepancy of the two atom laws in §2 can be estimated in a finite
irreducible family. Character completeness and cancellation of the parity modes enter
through the energy bound. The uniform character and zeta estimates are explicit inputs. -/
theorem typicalClassMixing_of_class_spectrum
    {ι : ℕ → Type*} [∀ n, Fintype (ι n)]
    (rep : ∀ n, ι n → FDRep ℂ (Equiv.Perm (Fin n)))
    [∀ n i, Representation.IsIrreducible (rep n i).ρ] (A B : ℝ)
    (henergy : ∀ᶠ n : ℕ in atTop, ∀ c : Equiv.Perm (Fin n),
      let p := classProductAtom (ConjClasses.mk (c ^ 2)) (ConjClasses.mk c)
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) * ∑ z, (p z - parityAtom c z) ^ 2 ≤
        ∑ i : ι n, ‖∑ z, (p z : ℂ) * (rep n i).character z‖ ^ 2)
    (hchar : ∀ᶠ n : ℕ in atTop, ∀ (i : ι n) (g : Equiv.Perm (Fin n)),
      ‖(rep n i).character g‖ ≤ (Module.finrank ℂ (rep n i) : ℝ) ^
        ((Real.log (cycleCount g) + A) / Real.log n))
    (hzeta : ∀ᶠ n : ℕ in atTop, (∑ i : ι n, (Module.finrank ℂ (rep n i) : ℝ)⁻¹) ≤ B / n) :
    TypicalClassMixing := by
  apply typicalClassMixing_of_character_estimates
    (fun n i => Module.finrank ℂ (rep n i)) (fun n i => (rep n i).character) _ A B _ hchar hzeta
  · intro n i
    let V := rep n i
    let _ : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (Equiv.Perm (Fin n))) (Representation.asModule V.ρ)
    exact Module.finrank_pos
  · filter_upwards [henergy] with n en
    intro c
    refine ((atomTV_sq_le_energy _ _).trans (en c)).trans_eq ?_
    apply Finset.sum_congr rfl
    intro i _
    let V := rep n i
    have h := classProductAtom_character V.ρ (c ^ 2) c
    change (∑ z, (classProductAtom (ConjClasses.mk (c ^ 2)) (ConjClasses.mk c) z : ℂ) * V.character z) =
      V.character (c ^ 2) * V.character c / (Module.finrank ℂ V : ℂ) at h
    rw [h, norm_div, norm_mul, div_pow, Complex.norm_natCast]

end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordCharacterBasis.lean =====
section
/-! Finite character inversion for the central measures in Féray's word problem. -/

namespace FerayConjugatePowerWord.Mixture

open scoped Classical MonoidAlgebra
noncomputable section

/-- One index for each distinct ordinary irreducible character, avoiding multiplicities
from the regular representation. -/
abbrev IrredChar (G : Type) [Group G] :=
  {χ : G → ℂ // ∃ V : FDRep ℂ G, Representation.IsIrreducible V.ρ ∧ V.character = χ}

variable {G : Type} [Group G]

def IrredChar.rep (i : IrredChar G) : FDRep ℂ G := i.property.choose

instance IrredChar.irreducible (i : IrredChar G) :
    Representation.IsIrreducible i.rep.ρ := i.property.choose_spec.1

theorem IrredChar.character (i : IrredChar G) : i.rep.character = i.val :=
  i.property.choose_spec.2

variable [Fintype G]

theorem char_pairing (i j : IrredChar G) :
    (Nat.card G : ℂ)⁻¹ * ∑ g : G, i.val g * j.val g⁻¹ = if i = j then 1 else 0 := by
  let := invertibleOfNonzero (show (Nat.card G : ℂ) ≠ 0 by exact_mod_cast Nat.card_pos.ne')
  rw [← i.character, ← j.character]
  have h := Representation.char_orthonormal i.rep.ρ j.rep.ρ
  change (Nat.card G : ℂ)⁻¹ * ∑ g : G, (Representation.character i.rep.ρ) g * (Representation.character j.rep.ρ) g⁻¹ = _
  rw [h]
  by_cases he : i = j
  · subst j
    simp [show Nonempty (Representation.Equiv i.rep.ρ i.rep.ρ) from
      ⟨Representation.Equiv.refl _⟩]
  · have hn : ¬ Nonempty (Representation.Equiv j.rep.ρ i.rep.ρ) := by
      rintro ⟨e⟩
      apply he
      apply Subtype.ext
      exact i.character.symm.trans ((Representation.char_iso e).symm.trans j.character)
    simp [he, hn]

private def coefficient (i : IrredChar G) : Module.Dual ℂ (G → ℂ) where
  toFun f := (Nat.card G : ℂ)⁻¹ * ∑ g : G, f g * i.val g⁻¹
  map_add' f h := by simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' a f := by
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
    exact mul_left_comm _ _ _

instance : Finite (IrredChar G) := by
  have h : LinearIndependent ℂ (fun i : IrredChar G => i.val) := by
    apply LinearIndependent.of_pairwise_dual_eq_zero_one _ coefficient
    · intro i j hij
      exact (char_pairing j i).trans (if_neg (Ne.symm hij))
    · intro i
      exact (char_pairing i i).trans (if_pos rfl)
  exact h.finite

instance : Fintype (IrredChar G) := Fintype.ofFinite _

private def centralSum (f : G → ℂ) (hf : ∀ t g, f (t * g * t⁻¹) = f g)
    (V : FDRep ℂ G) : Representation.IntertwiningMap V.ρ V.ρ where
  toLinearMap := ∑ g, f g • V.ρ g
  isIntertwining' t := by
    change (∑ g, f g • V.ρ g) * V.ρ t = V.ρ t * ∑ g, f g • V.ρ g
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Fintype.sum_equiv (MulAut.conj t).symm.toEquiv _ _ ?_
    intro g
    change (f g • V.ρ g) * V.ρ t = V.ρ t * (f (t⁻¹ * g * t) • V.ρ (t⁻¹ * g * t))
    have e := hf t⁻¹ g
    rw [inv_inv] at e
    simp only [e, smul_mul_assoc, mul_smul_comm, ← map_mul, ← mul_assoc,
      mul_inv_cancel, one_mul]

private theorem centralSum_zero (f : G → ℂ) (hf : ∀ t g, f (t * g * t⁻¹) = f g)
    (V : FDRep ℂ G) [Representation.IsIrreducible V.ρ]
    (hz : ∑ g, f g * V.character g = 0) :
    (∑ g, f g • V.ρ g) = 0 := by
  obtain ⟨s, hs⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := V.ρ)).surjective (centralSum f hf V)
  have h : (∑ g, f g • V.ρ g) = s • (1 : Module.End ℂ V) :=
    (congrArg Representation.IntertwiningMap.toLinearMap hs).symm
  have ht := congrArg (LinearMap.trace ℂ V) h
  simp only [map_sum, map_smul, LinearMap.trace_one, smul_eq_mul] at ht
  change (∑ g, f g * V.character g) = s * (Module.finrank ℂ V : ℂ) at ht
  let _ : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ G) (Representation.asModule V.ρ)
  have hd : (Module.finrank ℂ V : ℂ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  have hs0 := (mul_eq_zero.mp (ht.symm.trans hz)).resolve_right hd
  rw [h, hs0, zero_smul]

private theorem simple_action_zero (f : G → ℂ) (hf : ∀ t g, f (t * g * t⁻¹) = f g)
    (hz : ∀ i : IrredChar G, ∑ g, f g * i.val g = 0)
    (M : Type) [AddCommGroup M] [Module ℂ[G] M] [Module.Finite ℂ[G] M]
    (hs : IsSimpleModule ℂ[G] M) (x : M) :
    (∑ g : G, MonoidAlgebra.single g (f g) : ℂ[G]) • x = 0 := by
  let a : ℂ[G] := ∑ g : G, MonoidAlgebra.single g (f g)
  change a • x = 0
  let _ : Module ℂ[G] (RestrictScalars ℂ ℂ[G] M) := RestrictScalars.moduleOrig ℂ ℂ[G] M
  let ρ := Representation.ofModule (k := ℂ) (G := G) M
  have hirr := (Representation.isSimpleModule_iff_irreducible_ofModule (k := ℂ) (G := G) M).mp hs
  let _ : Module.Finite ℂ[G] (RestrictScalars ℂ ℂ[G] M) :=
    inferInstanceAs (Module.Finite ℂ[G] M)
  have hfin : Module.Finite ℂ (RestrictScalars ℂ ℂ[G] M) := Module.Finite.trans ℂ[G] _
  let V : FDRep ℂ G := @FDRep.of _ _ _ _ _ _ (RestrictScalars.module ℂ ℂ[G] M) hfin ρ
  have aux (W : FDRep ℂ G) [Representation.IsIrreducible W.ρ] : (∑ g, f g • W.ρ g) = 0 :=
    centralSum_zero f hf W (hz ⟨W.character, W, inferInstance, rfl⟩)
  have h : ρ.asAlgebraHom a = 0 := by
    simp only [a, map_sum, Representation.asAlgebraHom_single]
    exact @aux V hirr
  let e := RestrictScalars.addEquiv ℂ ℂ[G] M
  have hv := LinearMap.congr_fun h (e.symm x)
  change ((Representation.ofModule M).asAlgebraHom a) (e.symm x) = 0 at hv
  rw [Representation.ofModule_asAlgebraHom_apply_apply] at hv
  apply e.symm.injective
  simpa only [e, AddEquiv.apply_symm_apply, map_zero] using hv

/-- A class function is determined by its sums against irreducible characters.
On each simple left ideal the central element is a scalar of trace zero.
Maschke's theorem then shows that it annihilates the regular representation. -/
theorem central_zero_of_moments (f : G → ℂ) (hf : ∀ t g, f (t * g * t⁻¹) = f g)
    (hz : ∀ i : IrredChar G, ∑ g, f g * i.val g = 0) (g : G) : f g = 0 := by
  let : NeZero (Nat.card G : ℂ) := ⟨by exact_mod_cast Nat.card_pos.ne'⟩
  let a : ℂ[G] := ∑ x : G, MonoidAlgebra.single x (f x)
  let ideals := {I : Submodule ℂ[G] ℂ[G] | IsSimpleModule ℂ[G] I}
  have hsimple (I : ideals) (x : ℂ[G]) (hx : x ∈ I.val) : a * x = 0 := by
    have hzero := simple_action_zero f hf hz I.val I.property ⟨x, hx⟩
    exact congrArg Subtype.val hzero
  have hone : (1 : ℂ[G]) ∈ ⨆ I : ideals, I.val := by
    have ht : sSup ideals = ⊤ := IsSemisimpleModule.sSup_simples_eq_top _ _
    rw [sSup_eq_iSup'] at ht
    rw [ht]
    exact Submodule.mem_top
  have ha : a * 1 = 0 := by
    refine Submodule.iSup_induction (fun I : ideals => I.val) (motive := fun x => a * x = 0)
      hone hsimple (mul_zero _) ?_
    intro x y h k
    rw [mul_add, h, k, add_zero]
  rw [mul_one] at ha
  have h := congrArg (fun b : ℂ[G] => b.coeff g) ha
  simpa [a, MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Finsupp.single_apply] using h

private theorem inverse_pairing (i j : IrredChar G) :
    (∑ g : G, i.val g⁻¹ * j.val g) = if i = j then (Nat.card G : ℂ) else 0 := by
  have hc : (Nat.card G : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have h := (inv_mul_eq_iff_eq_mul₀ hc).mp (char_pairing j i)
  simp only [mul_comm (i.val _)]
  rw [h]
  by_cases hij : i = j
  · simp [hij]
  · simp [hij, Ne.symm hij]

/-- Finite Fourier inversion on class functions with ordinary, unnormalized characters. -/
theorem central_character_inversion (f : G → ℂ) (hf : ∀ t g, f (t * g * t⁻¹) = f g) (g : G) :
    (Nat.card G : ℂ) * f g =
      ∑ i : IrredChar G, (∑ x, f x * i.val x) * i.val g⁻¹ := by
  apply sub_eq_zero.mp
  refine central_zero_of_moments
    (fun y => (Nat.card G : ℂ) * f y - ∑ i : IrredChar G, (∑ x, f x * i.val x) * i.val y⁻¹)
    ?_ ?_ g
  · intro t y
    rw [hf]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [← i.character, mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc]
    exact congrArg (fun c => (∑ x, f x * i.rep.character x) * c)
      (i.rep.char_conj y⁻¹ t)
  · intro j
    let a (i : IrredChar G) := ∑ y, f y * i.val y
    change ∑ x, ((Nat.card G : ℂ) * f x - ∑ i, a i * i.val x⁻¹) * j.val x = 0
    simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun (x : G) (i : IrredChar G) =>
      a i * (i.val x⁻¹ * j.val x))]
    simp_rw [← Finset.mul_sum, inverse_pairing]
    simp [a, mul_comm]

/-- For central, inversion-invariant real functions the bilinear Parseval identity
already yields the required inequality, without a choice of unitary structure. -/
theorem central_energy_le (f : G → ℝ) (hf : ∀ t g, f (t * g * t⁻¹) = f g)
    (hi : ∀ g, f g⁻¹ = f g) :
    (Fintype.card G : ℝ) * ∑ x, f x ^ 2 ≤
      ∑ i : IrredChar G, ‖∑ x, (f x : ℂ) * i.val x‖ ^ 2 := by
  let a (i : IrredChar G) := ∑ y, (f y : ℂ) * i.val y
  have h : (((Fintype.card G : ℝ) * ∑ x, f x ^ 2 : ℝ) : ℂ) = ∑ i, a i ^ 2 := by
    push_cast
    rw [← Nat.card_eq_fintype_card, Finset.mul_sum]
    calc
      _ = ∑ x : G, ∑ i : IrredChar G, a i * ((f x : ℂ) * i.val x⁻¹) := by
        apply Finset.sum_congr rfl
        intro x _
        rw [sq, ← mul_assoc,
          central_character_inversion (fun g => (f g : ℂ)) (by intro t g; rw [hf]) x,
          Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        change a i * i.val x⁻¹ * (f x : ℂ) = _
        ring
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.mul_sum, sq]
        congr 1
        apply Fintype.sum_equiv (Equiv.inv G)
        intro x
        simp only [Equiv.inv_apply, hi]
  have hp : 0 ≤ (Fintype.card G : ℝ) * ∑ x, f x ^ 2 := by positivity
  have hnorm := congrArg norm h
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hp] at hnorm
  rw [hnorm]
  refine (norm_sum_le _ (fun i => a i ^ 2)).trans_eq ?_
  exact Finset.sum_congr rfl (fun i _ => Complex.norm_pow (a i) 2)

end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordParityEnergy.lean =====
section
/-! Remove the parity-coset energy hypothesis in the mixing reduction for
Féray's word. The family is indexed by distinct irreducible characters. -/

namespace FerayConjugatePowerWord.Mixture

open scoped Classical
open Filter FerayConjugatePowerWord.Cycles
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)

variable {n : ℕ}

theorem classProduct_conj {G : Type} [Group G] [Fintype G] (q r : ConjClasses G)
    (t z : G) : classProductAtom q r (t * z * t⁻¹) = classProductAtom q r z := by
  let e := MulAut.conj t
  have he (x : G) : ConjClasses.mk (e x) = ConjClasses.mk x :=
    ConjClasses.mk_eq_mk_iff_isConj.mpr (isConj_iff.mpr ⟨t, rfl⟩).symm
  let F : ClassProducts q r z ≃ ClassProducts q r (e z) :=
    Equiv.subtypeEquiv (e.toEquiv.prodCongr e.toEquiv) (by
      intro ab
      change _ ↔ ConjClasses.mk (e ab.1) = q ∧ ConjClasses.mk (e ab.2) = r ∧
        e ab.1 * e ab.2 = e z
      rw [he, he, ← map_mul, e.injective.eq_iff])
  unfold classProductAtom
  rw [Nat.card_congr F]
  rfl

theorem same_inverse {A : Type*} (f : S n → A)
    (hf : ∀ t g, f (t * g * t⁻¹) = f g) (g : S n) : f g⁻¹ = f g := by
  have hg : IsConj g g⁻¹ := Equiv.Perm.isConj_iff_cycleType_eq.mpr (Equiv.Perm.cycleType_inv g).symm
  obtain ⟨t, ht⟩ := isConj_iff.mp hg
  exact (congrArg f ht).symm.trans (hf t g)

/-- A one-dimensional character is multiplicative. -/
private def linearCharacter (V : FDRep ℂ (S n)) (hd : Module.finrank ℂ V = 1) :
    S n →* ℂ where
  toFun := V.character
  map_one' := by simp [hd]
  map_mul' g h := by
    obtain ⟨a, ha, _⟩ := LinearMap.existsUnique_eq_smul_id_of_finrank_eq_one hd (V.ρ g)
    change (Representation.character V.ρ) (g * h) = (Representation.character V.ρ) g * (Representation.character V.ρ) h
    simp only [Representation.character, map_mul, ha, show LinearMap.id = (1 : Module.End ℂ V)
      from rfl, Algebra.smul_mul_assoc, one_mul, map_smul, LinearMap.trace_one, hd,
      Nat.cast_one, smul_eq_mul, mul_one]

private theorem linearCharacter_square (V : FDRep ℂ (S n)) (hd : Module.finrank ℂ V = 1)
    (x : S n) : linearCharacter V hd (x ^ 2) = 1 := by
  let χ := linearCharacter V hd
  have hinv : χ x⁻¹ = χ x := same_inverse χ (fun t g => V.char_conj g t) x
  change χ (x ^ 2) = 1
  rw [sq, map_mul]
  exact (congrArg (χ x * ·) hinv).symm.trans (by rw [← map_mul, mul_inv_cancel, map_one])

/-- Every three-cycle has order three, while its image under a linear character
has square one. Thus the character is constant on each sign fiber. -/
private theorem linearCharacter_sign (V : FDRep ℂ (S n)) (hd : Module.finrank ℂ V = 1)
    (z c : S n) (h : z.sign = c.sign) : V.character z = V.character c := by
  let χ := linearCharacter V hd
  have hker : alternatingGroup (Fin n) ≤ χ.ker := by
    rw [← Equiv.Perm.closure_three_cycles_eq_alternating, Subgroup.closure_le]
    intro x hx
    change Equiv.Perm.IsThreeCycle x at hx
    have hcube : x ^ 3 = 1 := hx.orderOf ▸ pow_orderOf_eq_one x
    have he : χ (x ^ 2) = 1 := linearCharacter_square V hd x
    have hc : χ (x ^ 2 * x) = 1 := by rw [← pow_succ, hcube, map_one]
    rwa [map_mul, he, one_mul] at hc
  have hz : z * c⁻¹ ∈ alternatingGroup (Fin n) := by
    rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_inv, h, mul_inv_cancel]
  have he : χ (z * c⁻¹) = 1 := hker hz
  change χ z = χ c
  calc
    _ = χ (z * c⁻¹ * c) := by rw [inv_mul_cancel_right]
    _ = _ := by rw [map_mul, he, one_mul]

/-- Identify either linear mode on the nose, to compare it with the
low-degree exceptions in the Féray sum. -/
theorem linearCharacter_formula (V : FDRep ℂ (S n)) (hd : Module.finrank ℂ V = 1)
    {x y : Fin n} (h : x ≠ y) :
    ∃ b : Bool, ∀ g : S n, V.character g = if b then ((g.sign : ℤ) : ℂ) else 1 := by
  have hs : V.character (Equiv.swap x y) ^ 2 = 1 := by
    have he := linearCharacter_square V hd (Equiv.swap x y)
    rw [map_pow] at he
    exact he
  have hp (g : S n) (hg : g.sign = 1) : V.character g = 1 := by
    rw [linearCharacter_sign V hd g 1 (by simp [hg]), FDRep.char_one, hd, Nat.cast_one]
  have hm (g : S n) (hg : g.sign = -1) : V.character g = V.character (Equiv.swap x y) :=
    linearCharacter_sign V hd _ _ (hg.trans (Equiv.Perm.sign_swap h).symm)
  rcases sq_eq_one_iff.mp hs with hs | hs
  · refine ⟨false, fun g => ?_⟩
    rcases Int.units_eq_one_or g.sign with hg | hg
    · exact hp g hg
    · exact (hm g hg).trans hs
  · refine ⟨true, fun g => ?_⟩
    rcases Int.units_eq_one_or g.sign with hg | hg
    · simp [hp g hg, hg]
    · simp [hm g hg, hg, hs]

local notation "P" c:arg z:arg => classProductAtom (ConjClasses.mk (c ^ 2)) (ConjClasses.mk c) z

theorem linearCharacter_centered (V : FDRep ℂ (S n))
    [Representation.IsIrreducible V.ρ] (hd : Module.finrank ℂ V = 1) (c : S n) :
    (∑ z, ((P c z : ℂ) - (parityAtom c z : ℂ)) * V.character z) = 0 := by
  have hq : (∑ z, (parityAtom c z : ℂ) * V.character z) = V.character c := by
    calc
      _ = ∑ z, (parityAtom c z : ℂ) * V.character c := by
        apply Finset.sum_congr rfl
        intro z _
        by_cases h : z.sign = c.sign
        · rw [linearCharacter_sign V hd z c h]
        · simp [parityAtom, h]
      _ = _ := by rw [← Finset.sum_mul, ← Complex.ofReal_sum, sum_parityAtom, Complex.ofReal_one, one_mul]
  have hp := classProductAtom_character V.ρ (c ^ 2) c
  have hs : (Representation.character V.ρ) (c ^ 2) = 1 := linearCharacter_square V hd c
  simp only [hs, hd, Nat.cast_one, one_mul, div_one] at hp
  simp only [sub_mul, Finset.sum_sub_distrib, hq]
  exact sub_eq_zero.mpr hp

/-- Exactly one representative per character of degree larger than one. -/
abbrev NonlinearChar (n : ℕ) :=
  {i : IrredChar (S n) // 1 < Module.finrank ℂ i.rep}

def nonlinearRep (n : ℕ) (i : NonlinearChar n) : FDRep ℂ (S n) := i.val.rep

instance (n : ℕ) (i : NonlinearChar n) :
    Representation.IsIrreducible (nonlinearRep n i).ρ := i.val.irreducible

/-- The parity-coset energy bound for the actual ordered factors of Féray's word.
It holds at every degree, including the singleton groups. -/
theorem parity_coset_energy (c : S n) :
    (Fintype.card (S n) : ℝ) * ∑ z, (P c z - parityAtom c z) ^ 2 ≤
      ∑ i : NonlinearChar n, ‖∑ z, (P c z : ℂ) * (nonlinearRep n i).character z‖ ^ 2 := by
  let f := fun z => P c z - parityAtom c z
  have hf (t g : S n) : f (t * g * t⁻¹) = f g := by
    have hsg : (t * g * t⁻¹).sign = g.sign := by
      rw [map_mul, map_mul, map_inv, mul_comm t.sign, mul_inv_cancel_right]
    simp only [f, classProduct_conj, parityAtom, hsg]
  refine (central_energy_le f hf (same_inverse f hf)).trans_eq ?_
  let b (i : IrredChar (S n)) := ‖∑ z, (f z : ℂ) * i.val z‖ ^ 2
  have hlo (i : IrredChar (S n)) (h : ¬ 1 < Module.finrank ℂ i.rep) : b i = 0 := by
    let _ : Nontrivial i.rep := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (S n)) (Representation.asModule i.rep.ρ)
    have hd : Module.finrank ℂ i.rep = 1 := Nat.le_antisymm (not_lt.mp h) Module.finrank_pos
    simp only [b, f, Complex.ofReal_sub, ← i.character, linearCharacter_centered i.rep hd c,
      norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
  change ∑ i, b i = _
  rw [← Finset.sum_filter_of_ne (p := fun i : IrredChar (S n) => 1 < Module.finrank ℂ i.rep)
    (by intro i _ h; exact of_not_not fun hn => h (hlo i hn))]
  rw [Finset.sum_subtype _ (fun i => by simp : ∀ i, i ∈ Finset.univ.filter
      (fun j : IrredChar (S n) => 1 < Module.finrank ℂ j.rep) ↔ 1 < Module.finrank ℂ i.rep)]
  apply Finset.sum_congr rfl
  intro i _
  change b i.val = ‖∑ z, (P c z : ℂ) * i.val.rep.character z‖ ^ 2
  simp only [b, f, Complex.ofReal_sub, ← i.val.character, sub_mul, Finset.sum_sub_distrib]
  have hz := parityAtom_character_zero_of_one_lt_finrank i.val.rep.ρ c i.property
  change (∑ z, (parityAtom c z : ℂ) * i.val.rep.character z) = 0 at hz
  rw [hz, sub_zero]

/-- The remaining asymptotic inputs for the full nonlinear character family are
the uniform character estimate and the reciprocal-dimension bound. -/
theorem typicalClassMixing_of_character_growth_and_zeta (A B : ℝ)
    (hchar : ∀ᶠ n : ℕ in atTop, ∀ (i : NonlinearChar n) (g : S n),
      ‖(nonlinearRep n i).character g‖ ≤ (Module.finrank ℂ (nonlinearRep n i) : ℝ) ^
        ((Real.log (cycleCount g) + A) / Real.log n))
    (hzeta : ∀ᶠ n : ℕ in atTop,
      (∑ i : NonlinearChar n, (Module.finrank ℂ (nonlinearRep n i) : ℝ)⁻¹) ≤ B / n) :
    TypicalClassMixing :=
  typicalClassMixing_of_class_spectrum nonlinearRep A B
    (Filter.Eventually.of_forall fun _ => parity_coset_energy) hchar hzeta

end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordStandardCharacter.lean =====
section
/-! Identify the leading character in Féray's word without assuming a
classification of symmetric-group representations. Averages over a point
stabilizer give integer coefficients. Norm one forces a single character. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}

private def fixZero (n : ℕ) : S n →* S (n+1) where
  toFun π := decomposeFin.symm (0, π)
  map_one' := by simp; rfl
  map_mul' π σ := by
    ext i
    cases i using Fin.cases <;> simp [Perm.mul_apply]

theorem integral_trace {G : Type} [Group G] [Fintype G] (V : FDRep ℂ G) :
    ∃ k : ℤ, (∑ g, V.character g) = (Fintype.card G : ℂ) * k := by
  let := invertibleOfNonzero (show (Nat.card G : ℂ) ≠ 0 by exact_mod_cast Nat.card_pos.ne')
  refine ⟨(Module.finrank ℂ (Representation.invariants V.ρ) : ℤ), ?_⟩
  rw [← Nat.card_eq_fintype_card, Int.cast_natCast]
  exact (inv_mul_eq_iff_eq_mul₀ (by exact_mod_cast Nat.card_pos.ne' :
    (Nat.card G : ℂ) ≠ 0)).mp V.average_char_eq_finrank_invariants

private theorem sum_at_point (V : FDRep ℂ (S (n+1))) (i : Fin (n+1)) :
    (∑ π : S (n+1), if π i = i then V.character π else 0) =
      ∑ π : S n, V.character (fixZero n π) := by
  have h : (∑ π : S (n+1), if π i = i then V.character π else 0) =
      ∑ π : S (n+1), if π 0 = 0 then V.character π else 0 := by
    let g := swap i 0
    apply Fintype.sum_equiv (MulAut.conj g).toEquiv
    intro π
    change _ = if (g * π * g⁻¹) 0 = 0 then V.character (g * π * g⁻¹) else 0
    have he : g i = 0 := swap_apply_left _ _
    rw [V.char_conj, ← he]
    simp [Perm.mul_apply]
  rw [h, ← decomposeFin.symm.sum_comp
    (fun π : S (n+1) => if π 0 = 0 then V.character π else 0), Fintype.sum_prod_type_right]
  simp [fixZero]

/-- Pairing the centered fixed-point count with a character gives the
difference of the dimensions fixed by a point stabilizer and by the group. -/
theorem fixedExcess_integral (hn : 1 ≤ n) (V : FDRep ℂ (S n)) :
    ∃ k : ℤ, (∑ π : S n, (fixedExcess π : ℂ) * V.character π) =
      (Fintype.card (S n) : ℂ) * k := by
  cases n with
  | zero => omega
  | succ n =>
    let W := FDRep.of (MonoidHom.comp V.ρ (fixZero n))
    obtain ⟨a, ha⟩ := integral_trace W
    obtain ⟨b, hb⟩ := integral_trace V
    change (∑ π : S n, V.character (fixZero n π)) = _ at ha
    refine ⟨a-b, ?_⟩
    have he (π : S (n+1)) : (fixedExcess π : ℂ) * V.character π =
        (∑ i, if π i = i then V.character π else 0) - V.character π := by
      unfold fixedExcess cycleProfile
      push_cast
      simp only [cycleLength_one_iff, sub_mul, Finset.sum_mul, one_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      by_cases hi : π i = i <;> simp [hi]
    simp_rw [he]
    rw [Finset.sum_sub_distrib, hb, Finset.sum_comm]
    simp only [sum_at_point, ha, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Fintype.card_perm, Nat.factorial_succ, Nat.cast_mul, nsmul_eq_mul, Int.cast_sub]
    ring

private theorem unique_unit_coefficient {ι : Type} [Fintype ι] (a : ι → ℤ)
    (h : ∑ i, a i ^ 2 = 1) :
    ∃ i, (a i = 1 ∨ a i = -1) ∧ ∀ j, j ≠ i → a j = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! he
    simp [he] at h
  have hu : a i ^ 2 ≤ 1 := by
    rw [← h]
    exact Finset.single_le_sum (f := fun j => a j ^ 2) (fun _ _ => sq_nonneg _)
      (Finset.mem_univ i)
  have hp : 0 < a i ^ 2 := sq_pos_of_ne_zero hi
  have he : a i ^ 2 = 1 := by omega
  refine ⟨i, sq_eq_one_iff.mp he, ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), he, add_eq_left] at h
  intro j hj
  have hz := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => sq_nonneg (a k))).mp h j
    (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ _⟩)
  exact eq_zero_of_pow_eq_zero hz

/-- A real class function with integral character pairings, unit norm
and positive value at the identity is an irreducible character. -/
theorem repr_of_unit_moments (F : S n → ℝ)
    (hc : ∀ t π, F (t * π * t⁻¹) = F π) (hinv : ∀ π, F π⁻¹ = F π)
    (hnorm : (∑ π, F π ^ 2) = (n.factorial : ℝ)) (hdegree : 0 < F 1)
    (hint : ∀ V : FDRep ℂ (S n), ∃ k : ℤ, (∑ π, (F π : ℂ) * V.character π) =
      (Fintype.card (S n) : ℂ) * k) :
    ∃ i : IrredChar (S n), ∀ π, (F π : ℂ) = i.val π := by
  classical
  let M := (Fintype.card (S n) : ℂ)
  have hm : M ≠ 0 := by unfold M; exact_mod_cast Fintype.card_ne_zero
  let f := fun (π : S n) => (F π : ℂ)
  have hf (t π : S n) : f (t * π * t⁻¹) = f π := by simp [f, hc]
  have hcoeff (i : IrredChar (S n)) :
      ∃ k : ℤ, (∑ π, f π * i.val π) = M * k := by
    rw [← i.character]
    exact hint i.rep
  choose a ha using hcoeff
  have expand (g : S n) : f g = ∑ i, (a i : ℂ) * i.val g⁻¹ := by
    apply mul_left_cancel₀ hm
    have e := central_character_inversion f hf g
    rw [Nat.card_eq_fintype_card] at e
    simp_rw [ha, mul_assoc, ← Finset.mul_sum] at e
    exact e
  have hp : (∑ g : S n, f g * f g) = M := by
    have h := congrArg Complex.ofReal hnorm
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast, sq] at h
    simpa only [M, f, Fintype.card_perm, Fintype.card_fin] using h
  have hx : M = M * ((∑ i, a i ^ 2 : ℤ) : ℂ) := by
    calc
      _ = ∑ g : S n, f g * f g := hp.symm
      _ = ∑ g : S n, ∑ i, (a i : ℂ) * (f g * i.val g) := by
        apply Finset.sum_congr rfl
        intro g _
        have h := expand g⁻¹
        rw [inv_inv, show f g⁻¹ = f g from by simp [f, hinv]] at h
        conv_lhs => rhs; rw [h]
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => mul_left_comm _ _ _)
      _ = _ := by
        rw [Finset.sum_comm]
        push_cast
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [← Finset.mul_sum, ha]
        ring
  have hsq : (∑ i, a i ^ 2 : ℤ) = 1 := by
    apply Int.cast_injective (α := ℂ)
    rw [Int.cast_one]
    exact mul_left_cancel₀ hm (hx.symm.trans (mul_one _).symm)
  obtain ⟨i, hi, hi'⟩ := unique_unit_coefficient a hsq
  have hpoint (g : S n) : f g = (a i : ℂ) * i.val g := by
    have h := expand g⁻¹
    rw [inv_inv, show f g⁻¹ = f g from by simp [f, hinv],
      Finset.sum_eq_single_of_mem i (Finset.mem_univ _) (by
        intro j _ hj
        simp [hi' j hj])] at h
    exact h
  have hpos : a i = 1 := by
    rcases hi with h | h
    · exact h
    · have hz := hpoint 1
      rw [h, ← i.character, FDRep.char_one] at hz
      simp only [f, Int.cast_neg, Int.cast_one, neg_one_mul] at hz
      have e : F 1 = -(Module.finrank ℂ i.rep : ℝ) := by exact_mod_cast hz
      linarith [Nat.cast_nonneg (α := ℝ) (Module.finrank ℂ i.rep)]
  exact ⟨i, fun g => by simpa only [hpos, Int.cast_one, one_mul] using hpoint g⟩

theorem repr_fixedExcess (hn : 2 ≤ n) :
    ∃ i : IrredChar (S n), ∀ π : S n, (fixedExcess π : ℂ) = i.val π := by
  refine repr_of_unit_moments fixedExcess (fun _ _ => fixedExcess_conj _ _)
    (fun _ => fixedExcess_inv _) (sum_fixedExcess_sq hn) ?_ (fixedExcess_integral (by omega))
  rw [fixedExcess_one]
  have he : (2 : ℝ) ≤ n := by exact_mod_cast hn
  linarith

/-- On the original ordered-input law, the standard-character coefficient
is exactly the reciprocal of its dimension. -/
theorem wordMass_fixedExcess (hn : 3 ≤ n) :
    (∑ π : S n, wordMass n π * fixedExcess π) = 1 / ((n : ℝ) - 1) := by
  obtain ⟨i, hi⟩ := repr_fixedExcess (n := n) (by omega)
  have hc (g : S n) : Representation.character i.rep.ρ g = (fixedExcess g : ℂ) :=
    (congrFun i.character g).trans (hi g).symm
  have hd := hc 1
  rw [Representation.char_one, fixedExcess_one, Complex.ofReal_sub,
    Complex.ofReal_natCast, Complex.ofReal_one] at hd
  have h := wordMass_character i.rep.ρ
  simp_rw [hc, hd] at h
  have hf := congrArg Complex.ofReal (sum_fixedExcess_power hn)
  simp only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_natCast] at hf
  rw [← Finset.sum_div, hf, Fintype.card_perm, Fintype.card_fin] at h
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_sub,
    Complex.ofReal_one, Complex.ofReal_natCast, h]
  have ht : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  rw [div_right_comm, div_self ht]

end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordSignedMoments.lean =====
section
/-! Cancellation of sign and of the sign twist of the leading term.
The test of each summand inspects at most three specified letters. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}

def signReal (π : S n) : ℝ := ((π.sign : ℤ) : ℝ)

/-- A test inspecting the images of a fixed set of letters has zero signed
sum if two letters are available for a transposition outside that set. -/
theorem sum_signReal_local (s : Finset (Fin n)) (hs : s.card + 2 ≤ n)
    (f : S n → ℝ) (hf : ∀ π σ : S n, (∀ i ∈ s, π i = σ i) → f π = f σ) :
    (∑ π : S n, signReal π * f π) = 0 := by
  have h : 1 < (Finset.univ \ s).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨a, b, ha, hb, hab⟩ := Finset.one_lt_card_iff.mp h
  have he (π : S n) : f (π * swap a b) = f π := by
    apply hf
    intro i hi
    have hia : i ≠ a := fun h => (Finset.mem_sdiff.mp ha).2 (h ▸ hi)
    have hib : i ≠ b := fun h => (Finset.mem_sdiff.mp hb).2 (h ▸ hi)
    rw [Perm.mul_apply, swap_apply_of_ne_of_ne hia hib]
  have hz : (∑ π : S n, signReal π * f π) = -(∑ π : S n, signReal π * f π) := by
    rw [← Finset.sum_neg_distrib]
    symm
    apply Fintype.sum_equiv (Equiv.mulRight (swap a b))
    intro π
    change _ = signReal (π * swap a b) * f (π * swap a b)
    simp [he, signReal, sign_swap hab]
  linarith

theorem sum_signReal (hn : 2 ≤ n) : (∑ π : S n, signReal π) = 0 := by
  simpa using sum_signReal_local (n := n) ∅ (by simpa) (fun _ => 1) (by intros; rfl)

private def fixTest (i : Fin n) (π : S n) : ℝ := if π i = i then 1 else 0
private def squareTest (i j : Fin n) (π : S n) : ℝ :=
  if π i = j ∧ π j = i then 1 else 0

private theorem fixed_test_sum (π : S n) :
    fixedExcess π = (∑ i, fixTest i π) - 1 := by
  simp [fixedExcess, cycleProfile, cycleLength_one_iff, fixTest]

private theorem square_test_sum (π : S n) :
    fixedExcess (π ^ 2) = (∑ i, ∑ j, squareTest i j π) - 1 := by
  rw [fixed_test_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.sum_eq_single_of_mem (π i) (Finset.mem_univ _) (by
    intro j _ hj
    simp [squareTest, Ne.symm hj])]
  simp [squareTest, fixTest, sq, Perm.mul_apply]

theorem sum_signReal_fixedExcess (hn : 3 ≤ n) :
    (∑ π : S n, signReal π * fixedExcess π) = 0 := by
  simp only [fixed_test_sum, mul_sub, mul_one, Finset.mul_sum, Finset.sum_sub_distrib]
  rw [sum_signReal (by omega), sub_zero, Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  exact sum_signReal_local {i} (by simpa) (fixTest i) (fun π σ h => by
    simp only [fixTest, h i (by simp)])

private theorem signed_pair (hn : 5 ≤ n) (i j : Fin n) :
    (∑ π : S n, signReal π * (squareTest i j π * fixedExcess π)) = 0 := by
  simp only [fixed_test_sum, mul_sub, mul_one, Finset.mul_sum, Finset.sum_sub_distrib]
  have h : (∑ π : S n, signReal π * squareTest i j π) = 0 := by
    apply sum_signReal_local {i,j}
    · have := Finset.card_insert_le i ({j} : Finset (Fin n))
      simp only [Finset.card_singleton] at this
      omega
    · intro π σ e
      simp only [squareTest, e i (by simp), e j (by simp)]
  rw [h, sub_zero, Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro k _
  apply sum_signReal_local {i,j,k}
  · have ha := Finset.card_insert_le i ({j,k} : Finset (Fin n))
    have hb := Finset.card_insert_le j ({k} : Finset (Fin n))
    simp only [Finset.card_singleton] at hb
    omega
  · intro π σ e
    simp only [squareTest, fixTest, e i (by simp), e j (by simp), e k (by simp)]

theorem sum_signReal_fixedExcess_sq (hn : 5 ≤ n) :
    (∑ π : S n, signReal π * (fixedExcess π * fixedExcess π)) = 0 := by
  have h (π : S n) : fixedExcess π * fixedExcess π =
      ((∑ i, squareTest i i π) - 1) * fixedExcess π := by
    simp [fixed_test_sum, squareTest, fixTest]
  simp_rw [h]
  simp only [sub_mul, one_mul, mul_sub, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_sub_distrib]
  rw [sum_signReal_fixedExcess (by omega), sub_zero, Finset.sum_comm]
  exact Finset.sum_eq_zero fun i _ => signed_pair hn i i

theorem sum_signReal_power (hn : 5 ≤ n) :
    (∑ π : S n, signReal π * (fixedExcess (π ^ 2) * fixedExcess π)) = 0 := by
  simp only [square_test_sum, sub_mul, one_mul, mul_sub, Finset.sum_mul, Finset.mul_sum,
    Finset.sum_sub_distrib]
  rw [sum_signReal_fixedExcess (by omega), sub_zero, Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro i _
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun j _ => signed_pair hn i j

local notation "P" c:arg z:arg => classProductAtom (ConjClasses.mk (c ^ 2)) (ConjClasses.mk c) z

private theorem sign_class {x y : S n} (h : ConjClasses.mk x = ConjClasses.mk y) :
    x.sign = y.sign := by
  obtain ⟨t, rfl⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
  rw [map_mul, map_mul, map_inv, mul_comm (sign t), mul_inv_cancel_right]

private theorem sign_support (c z : S n) (h : P c z ≠ 0) : signReal z = signReal c := by
  have hne : Nonempty (ClassProducts (ConjClasses.mk (c ^ 2)) (ConjClasses.mk c) z) := by
    by_contra! he
    simp [classProductAtom] at h
  obtain ⟨⟨⟨x,y⟩, hx, hy, hxy⟩⟩ := hne
  change x * y = z at hxy
  unfold signReal
  rw [← hxy, map_mul, sign_class hx, sign_class hy, map_pow, Int.units_sq, one_mul]

/-- The conditional sign is constant across each product class. -/
theorem signed_word_test (f : S n → ℝ) :
    (∑ z : S n, wordMass n z * (signReal z * f z)) =
      (∑ c, signReal c * ∑ z, P c z * f z) / (Fintype.card (S n) : ℝ) := by
  have hm (z : S n) : wordMass n z = (∑ c : S n, P c z) / (Fintype.card (S n) : ℝ) := by
    simpa only [wordMass, WordInputs, Nat.card_eq_fintype_card, Fintype.card_subtype]
      using word_representative_mixture z
  simp only [hm, div_mul_eq_mul_div, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_div]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro c _
  apply Finset.sum_congr rfl
  intro z _
  by_cases he : P c z = 0
  · rw [he, zero_mul, zero_mul, mul_zero]
  · rw [sign_support c z he, mul_left_comm]

theorem wordMass_signReal (hn : 2 ≤ n) :
    (∑ z : S n, wordMass n z * signReal z) = 0 := by
  simpa only [mul_one, sum_classProductAtom, sum_signReal hn, zero_div] using
    signed_word_test (n := n) (fun _ => 1)

theorem classProduct_fixedExcess (hn : 2 ≤ n) (c : S n) :
    (∑ z : S n, P c z * fixedExcess z) =
      fixedExcess (c ^ 2) * fixedExcess c / ((n : ℝ) - 1) := by
  obtain ⟨i, hi⟩ := repr_fixedExcess hn
  have hc (g : S n) : Representation.character i.rep.ρ g = (fixedExcess g : ℂ) :=
    (congrFun i.character g).trans (hi g).symm
  have hd := hc 1
  rw [Representation.char_one, fixedExcess_one] at hd
  have h := classProductAtom_character i.rep.ρ (c ^ 2) c
  simp_rw [hc, hd] at h
  apply Complex.ofReal_injective
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_div] using h

/-- No contribution of the sign twist to the leading character. -/
theorem wordMass_signed_fixedExcess (hn : 5 ≤ n) :
    (∑ z : S n, wordMass n z * (signReal z * fixedExcess z)) = 0 := by
  rw [signed_word_test]
  simp_rw [classProduct_fixedExcess (by omega : 2 ≤ n), ← mul_div_assoc]
  rw [← Finset.sum_div, sum_signReal_power hn, zero_div, zero_div]

end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordQuadraticModes.lean =====
section
/-! Four explicit quadratic character polynomials (two shapes, with or
without sign). The estimates only require equality with a displayed
polynomial. The reciprocal dimension input concerns the complement. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}

def quadraticValue (b : Bool × Bool) (π : S n) : ℝ :=
  let F := (cycleProfile π 1 : ℝ)
  let P := (cycleProfile (π ^ 2) 1 : ℝ)
  (if b.2 then signReal π else 1) *
    (if b.1 then (F ^ 2 - 2 * F + 2 - P) / 2 else (F ^ 2 - 4 * F + P) / 2)

def quadraticMatch (i : IrredChar (S n)) : Prop :=
  ∃ b, ∀ π : S n, i.val π = (quadraticValue b π : ℂ)

/-- Distinct characters cannot outnumber the formulas they match. -/
theorem character_formula_count {α : Type} [Fintype α] (g : α → S n → ℂ) :
    (Finset.univ.filter (fun i : IrredChar (S n) => ∃ b, ∀ π, i.val π = g b π)).card ≤
      Fintype.card α := by
  let s := Finset.univ.filter (fun i : IrredChar (S n) => ∃ b, ∀ π, i.val π = g b π)
  have hsub : s.image Subtype.val ⊆ Finset.univ.image g := by
    intro f hf
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨b, hb⟩ := (Finset.mem_filter.mp hi).2
    exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, (funext hb).symm⟩
  have h := (Finset.card_le_card hsub).trans Finset.card_image_le
  rwa [Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ] at h

theorem quadraticMatch_count (n : ℕ) :
    (Finset.univ.filter (fun i : IrredChar (S n) => quadraticMatch i)).card ≤ 4 := by
  simpa [quadraticMatch] using character_formula_count (fun b (π : S n) => (quadraticValue b π : ℂ))

theorem abs_signReal (g : S n) : |signReal g| = 1 := by
  have h : signReal g ^ 2 = 1 := by
    have e := congrArg (fun z : ℤˣ => (z : ℤ)) (Int.units_sq g.sign)
    simp only [Units.val_pow_eq_pow_val, Units.val_one] at e
    unfold signReal
    exact_mod_cast e
  rcases sq_eq_one_iff.mp h with e | e <;> simp [e]

theorem quadraticValue_degree (hn : 6 ≤ n) (b : Bool × Bool) :
    (n : ℝ)^2 / 4 ≤ quadraticValue b (1 : S n) := by
  have he : (6 : ℝ) ≤ n := by exact_mod_cast hn
  rcases b with ⟨u, v⟩
  cases u <;> cases v <;> simp [quadraticValue, signReal, cycleProfile, cycleLength_one_iff] <;>
    nlinarith

theorem quadraticMatch_dim (hn : 6 ≤ n) {i : IrredChar (S n)} (hi : quadraticMatch i) :
    (n : ℝ)^2 / 4 ≤ (Module.finrank ℂ i.rep : ℝ) := by
  obtain ⟨b, hb⟩ := hi
  have e := hb 1
  rw [← i.character, FDRep.char_one] at e
  exact (quadraticValue_degree hn b).trans_eq (by exact_mod_cast e.symm)

private theorem quadraticValue_bound (b : Bool × Bool) (π : S n) (a : ℝ)
    (hx : (cycleProfile π 1 : ℝ) ≤ a) (hy : (cycleProfile (π^2) 1 : ℝ) ≤ a) :
    |quadraticValue b π| ≤ (4+a)^2 := by
  have h₁ := Nat.cast_nonneg (α := ℝ) (cycleProfile π 1)
  have h₂ := Nat.cast_nonneg (α := ℝ) (cycleProfile (π ^ 2) 1)
  have hs := pow_le_pow_left₀ h₁ hx 2
  unfold quadraticValue
  dsimp only
  rw [abs_mul, show |if b.2 then signReal π else (1 : ℝ)| = 1 by split <;> simp [abs_signReal],
    one_mul, abs_le]
  split <;> constructor <;> nlinarith

/-- Both factors are bounded by a quadratic in the same short-cycle count. -/
theorem quadraticMatch_product_bound {i : IrredChar (S n)} (hi : quadraticMatch i)
    (π : S n) : ‖i.val (π^2)‖ * ‖i.val π‖ ≤ (4 + shortLetters (cycleProfile π)) ^ 4 := by
  obtain ⟨b, hb⟩ := hi
  have h₁ := fixed_power_le_short (d := 1) (by decide) (by decide) π
  rw [pow_one] at h₁
  have h₂ := fixed_power_le_short (d := 2) (by decide) (by decide) π
  have h₄ := fixed_power_le_short (d := 4) (by decide) (by decide) π
  rw [show 4 = 2*2 from rfl, pow_mul] at h₄
  simp only [hb, Complex.norm_real, Real.norm_eq_abs]
  exact (mul_le_mul (quadraticValue_bound b _ _ h₂ h₄) (quadraticValue_bound b _ _ h₁ h₂)
    (abs_nonneg _) (sq_nonneg _)).trans_eq (by ring)

theorem quadraticMatch_mean {i : IrredChar (S n)} (hi : quadraticMatch i) :
    (∑ π : S n, ‖i.val (π^2)‖ * ‖i.val π‖) / (Fintype.card (S n) : ℝ) ≤ (20 : ℝ)^4 := by
  rw [Fintype.card_perm, Fintype.card_fin]
  refine (div_le_div_of_nonneg_right
    (Finset.sum_le_sum (fun π _ => quadraticMatch_product_bound hi π)) (by positivity)).trans ?_
  have h := shortLetters_moment 4 n 4 (by norm_num)
  norm_num only [Nat.cast_ofNat] at h
  exact h.trans_eq (by norm_num)

end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordPairMoments.lean =====
section
/-! Exact second moments of the exceptional quadratic functions used
in the restricted dimension sum for Féray's word. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}

/-- Test the number of fixed points and the number of letters in two-cycles. -/
def pairMean (n : ℕ) (f : ℝ → ℝ → ℝ) : ℝ :=
  profileMean n (fun w => f (w 1) (w 2))

private theorem mean_one_step (hn : 1 ≤ n) (f : ℝ → ℝ → ℝ) :
    pairMean n (fun x y => x * f x y) = pairMean (n-1) (fun x y => f (1+x) y) := by
  cases n with
  | zero => omega
  | succ n =>
    simpa [pairMean, oneCycle] using
      profileMean_weighted n 0 (fun w => f (w 1) (w 2))

private theorem mean_two_step (hn : 2 ≤ n) (f : ℝ → ℝ → ℝ) :
    pairMean n (fun x y => y * f x y) = pairMean (n-2) (fun x y => f x (2+y)) := by
  cases n with
  | zero => omega
  | succ n =>
    simpa [pairMean, oneCycle] using
      profileMean_weighted n ⟨1, by omega⟩ (fun w => f (w 1) (w 2))

private theorem mean_fixed (hn : 1 ≤ n) : pairMean n (fun x _ => x) = 1 :=
  profileMean_bin (by decide) hn

private theorem mean_two (hn : 2 ≤ n) : pairMean n (fun _ y => y) = 1 :=
  profileMean_bin (by decide) hn

private theorem mean_const (n : ℕ) (a : ℝ) : pairMean n (fun _ _ => a) = a :=
  profileMean_const n a

private theorem mean_add (n : ℕ) (f g : ℝ → ℝ → ℝ) :
    pairMean n (fun x y => f x y + g x y) = pairMean n f + pairMean n g := by
  simp only [pairMean, profileMean, Finset.sum_add_distrib, add_div]

private theorem mean_sub (n : ℕ) (f g : ℝ → ℝ → ℝ) :
    pairMean n (fun x y => f x y - g x y) = pairMean n f - pairMean n g := by
  simp only [pairMean, profileMean, Finset.sum_sub_distrib, sub_div]

private theorem mean_mul (n : ℕ) (a : ℝ) (f : ℝ → ℝ → ℝ) :
    pairMean n (fun x y => a * f x y) = a * pairMean n f := by
  simp only [pairMean, profileMean, ← Finset.mul_sum, mul_div_assoc]

private theorem mean_sq (hn : 2 ≤ n) : pairMean n (fun x _ => x^2) = 2 := by
  have e := mean_one_step (n := n) (by omega) (fun x _ => x)
  rw [mean_add, mean_const, mean_fixed (by omega)] at e
  simpa only [sq, one_add_one_eq_two] using e

private theorem mean_cube (hn : 3 ≤ n) : pairMean n (fun x _ => x^3) = 5 := by
  have e := mean_one_step (n := n) (by omega) (fun x _ => x^2)
  have h (x : ℝ) : (1+x)^2 = 1 + 2*x + x^2 := by ring
  simp_rw [h] at e
  rw [mean_add, mean_add, mean_const, mean_mul, mean_fixed (by omega), mean_sq (by omega)] at e
  norm_num at e
  simpa only [show ∀ x : ℝ, x*x^2 = x^3 from fun _ => by ring] using e

private theorem mean_four (hn : 4 ≤ n) : pairMean n (fun x _ => x^4) = 15 := by
  have e := mean_one_step (n := n) (by omega) (fun x _ => x^3)
  have h (x : ℝ) : (1+x)^3 = 1 + 3*x + 3*x^2 + x^3 := by ring
  simp_rw [h] at e
  rw [mean_add, mean_add, mean_add, mean_const, mean_mul, mean_fixed (by omega),
    mean_mul, mean_sq (by omega), mean_cube (by omega)] at e
  norm_num at e
  simpa only [show ∀ x : ℝ, x*x^3 = x^4 from fun _ => by ring] using e

private theorem mean_two_sq (hn : 4 ≤ n) : pairMean n (fun _ y => y^2) = 3 := by
  have e := mean_two_step (n := n) (by omega) (fun _ y => y)
  rw [mean_add, mean_const, mean_two (by omega)] at e
  norm_num at e
  simpa only [sq] using e

private theorem mean_mixed (hn : 3 ≤ n) : pairMean n (fun x y => x*y) = 1 :=
  (mean_one_step (by omega) (fun _ y => y)).trans (mean_two (by omega))

private theorem mean_mixed_sq (hn : 4 ≤ n) : pairMean n (fun x y => x^2*y) = 2 := by
  have e := mean_two_step (n := n) (by omega) (fun x _ => x^2)
  simp_rw [mul_comm _ (_^2)] at e
  exact e.trans (mean_sq (by omega))

def pairPolynomial (b : Bool) (x y : ℝ) : ℝ :=
  if b then (x^2 - 3*x + 2 - y) / 2 else (x^2 - 3*x + y) / 2

/-- The quadratic formulas expressed using only the first two length bins. -/
theorem quadraticValue_pair (b : Bool × Bool) (π : S n) :
    quadraticValue b π = (if b.2 then signReal π else 1) *
      pairPolynomial b.1 (cycleProfile π 1) (cycleProfile π 2) := by
  have h := fixedExcess_square π
  unfold fixedExcess at h
  have hp : (cycleProfile (π^2) 1 : ℝ) = cycleProfile π 1 + (cycleProfile π 2 : ℝ) := by
    linarith
  unfold quadraticValue pairPolynomial
  dsimp only
  rw [hp]
  congr 1
  split <;> ring

private theorem mean_polynomial_sq (hn : 4 ≤ n) (b : Bool) :
    pairMean n (fun x y => (pairPolynomial b x y)^2) = 1 := by
  have h₁ := mean_fixed (n := n) (by omega)
  have h₂ := mean_two (n := n) (by omega)
  have h₃ := mean_sq (n := n) (by omega)
  have h₄ := mean_cube (n := n) (by omega)
  have h₅ := mean_mixed (n := n) (by omega)
  cases b
  · have he (x y : ℝ) : (pairPolynomial false x y)^2 =
        (1/4) * (x^4 - 6*x^3 + 9*x^2 + 2*(x^2*y) - 6*(x*y) + y^2) := by
      simp only [pairPolynomial, Bool.false_eq_true, ↓reduceIte]
      ring
    simp_rw [he]
    simp only [mean_mul, mean_add, mean_sub, mean_four hn, h₄, h₃,
      mean_mixed_sq hn, h₅, mean_two_sq hn]
    norm_num
  · have he (x y : ℝ) : (pairPolynomial true x y)^2 =
        (1/4) * (x^4 - 6*x^3 + 13*x^2 - 12*x + 4 - 2*(x^2*y) + 6*(x*y) - 4*y + y^2) := by
      simp only [pairPolynomial, ↓reduceIte]
      ring
    simp_rw [he]
    simp only [mean_mul, mean_add, mean_sub, mean_const, mean_four hn, h₄, h₃,
      mean_mixed_sq hn, h₅, mean_two_sq hn, h₁, h₂]
    norm_num

theorem quadraticValue_norm_sq (hn : 4 ≤ n) (b : Bool × Bool) :
    (∑ π : S n, (quadraticValue b π)^2) = (n.factorial : ℝ) := by
  have h := mean_polynomial_sq hn b.1
  rw [pairMean, profileMean, div_eq_iff (by positivity), one_mul] at h
  apply Eq.trans _ h
  apply Finset.sum_congr rfl
  intro π _
  have ht : (if b.2 then signReal π else (1 : ℝ))^2 = 1 := by
    rw [← sq_abs]
    split <;> simp [abs_signReal]
  rw [quadraticValue_pair, mul_pow, ht, one_mul]

/-- Count fixed ordered pairs of distinct letters. When interchange is
allowed, each invariant two-element subset contributes twice. -/
def pairWeight (b : Bool) (π : S n) : ℝ :=
  (cycleProfile π 1 : ℝ)^2 - cycleProfile π 1 + if b then (cycleProfile π 2 : ℝ) else 0

theorem sum_pairWeight (hn : 2 ≤ n) (b : Bool) :
    (∑ π : S n, pairWeight b π) = (n.factorial : ℝ) * (if b then 2 else 1) := by
  have h : pairMean n (fun x y => x^2 - x + if b then y else 0) =
      if b then 2 else 1 := by
    rw [mean_add, mean_sub, mean_sq hn, mean_fixed (by omega)]
    cases b <;> norm_num [mean_two hn, mean_const]
  rw [pairMean, profileMean, div_eq_iff (by positivity), mul_comm] at h
  exact h


end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordPairStabilizers.lean =====
section
/-! Count fixed ordered and unordered pairs in the character estimates
for Féray's word. The two actions use pointwise and setwise stabilizers. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}


/-- The subgroup fixing both points, or preserving the pair as a set. -/
def pairStab (b : Bool) (x y : Fin n) : Subgroup (S n) where
  carrier := {π | (π x = x ∧ π y = y) ∨ (b = true ∧ π x = y ∧ π y = x)}
  one_mem' := Or.inl ⟨rfl, rfl⟩
  mul_mem' := by
    intro g h hg hh
    rcases hg with ⟨hx, hy⟩ | ⟨hb, hx, hy⟩ <;>
      rcases hh with ⟨hx', hy'⟩ | ⟨hb', hx', hy'⟩ <;>
      simp_all only [Set.mem_ofPred_eq, Perm.mul_apply, and_self, or_true, true_or]
  inv_mem' := by
    intro g hg
    rcases hg with ⟨hx, hy⟩ | ⟨hb, hx, hy⟩
    · exact Or.inl ⟨Perm.inv_eq_iff_eq.mpr hx.symm, Perm.inv_eq_iff_eq.mpr hy.symm⟩
    · exact Or.inr ⟨hb, Perm.inv_eq_iff_eq.mpr hy.symm, Perm.inv_eq_iff_eq.mpr hx.symm⟩

theorem mem_pairStab (b : Bool) (x y : Fin n) (π : S n) :
    π ∈ pairStab b x y ↔ (π x = x ∧ π y = y) ∨ (b = true ∧ π x = y ∧ π y = x) := Iff.rfl

private theorem pair_map {x y u v : Fin n} (h : x ≠ y) (h' : u ≠ v) :
    ∃ g : S n, g x = u ∧ g y = v := by
  let t := swap x u
  have ht : t x = u := swap_apply_left _ _
  have he : u ≠ t y := by rw [← ht]; exact t.injective.ne h
  exact ⟨swap (t y) v * t, by rw [Perm.mul_apply, ht, swap_apply_of_ne_of_ne he h'],
    swap_apply_left _ _⟩

private theorem sum_at_pair (b : Bool) (f : S n → ℂ)
    (hc : ∀ t π, f (t * π * t⁻¹) = f π)
    {x y u v : Fin n} (h : x ≠ y) (h' : u ≠ v) :
    (∑ π : S n, if π ∈ pairStab b x y then f π else 0) =
      ∑ π : S n, if π ∈ pairStab b u v then f π else 0 := by
  obtain ⟨g, hg, hg'⟩ := pair_map h h'
  apply Fintype.sum_equiv (MulAut.conj g).toEquiv
  intro π
  change _ = if (g * π * g⁻¹) ∈ pairStab b u v then f (g * π * g⁻¹) else 0
  rw [hc, ← hg, ← hg']
  simp [mem_pairStab, Perm.mul_apply]


private theorem fixed_ind (π : S n) (a : ℂ) :
    (cycleProfile π 1 : ℂ) * a = ∑ x, if π x = x then a else 0 := by
  unfold cycleProfile
  push_cast
  simp only [cycleLength_one_iff, Finset.sum_mul, ite_mul, one_mul, zero_mul]

private theorem fixed_pairs (π : S n) (a : ℂ) :
    ((cycleProfile π 1 : ℂ)^2 - cycleProfile π 1) * a =
      ∑ x, ∑ y, if x ≠ y ∧ π x = x ∧ π y = y then a else 0 := by
  rw [sq, sub_mul, mul_assoc, fixed_ind, fixed_ind, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : π x = x
  · rw [if_pos hx, if_pos hx]
    conv_lhs =>
      rhs
      rw [show a = ∑ y, if x = y then a else 0 by simp]
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro y _
    by_cases he : x = y
    · subst y; simp [hx]
    · simp [he, hx]
  · simp [hx]

private theorem exchanged_pairs (π : S n) (a : ℂ) :
    (cycleProfile π 2 : ℂ) * a = ∑ x, ∑ y, if x ≠ y ∧ π x = y ∧ π y = x then a else 0 := by
  unfold cycleProfile
  push_cast
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single_of_mem (π x) (Finset.mem_univ _) (by
    intro y _ hy
    simp [Ne.symm hy])]
  simp [cycleLength_two_iff, sq, Perm.mul_apply, ne_comm]

theorem pairWeight_sum (b : Bool) (π : S n) (a : ℂ) :
    (pairWeight b π : ℂ) * a =
      ∑ x, ∑ y, if x ≠ y then (if π ∈ pairStab b x y then a else 0) else 0 := by
  unfold pairWeight
  push_cast
  rw [add_mul, fixed_pairs]
  cases b
  · simp [mem_pairStab, ite_and]
  · rw [if_pos rfl, Complex.ofReal_natCast, exchanged_pairs, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro x _
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    by_cases he : x = y
    · simp [he]
    by_cases hx : π x = x
    · simp [he, hx, mem_pairStab]
    · simp [he, hx, mem_pairStab]


/-- Restrict to the pair stabilizer in the indicated action. -/
def pairRestriction (V : FDRep ℂ (S n)) (b : Bool) (x y : Fin n) :
    FDRep ℂ (pairStab b x y) := FDRep.of (MonoidHom.comp V.ρ (pairStab b x y).subtype)

def pairMultiplicity (V : FDRep ℂ (S n)) (b : Bool) (x y : Fin n) : ℕ :=
  Module.finrank ℂ (Representation.invariants (pairRestriction V b x y).ρ)

private theorem pair_average (V : FDRep ℂ (S n)) (b : Bool) (x y : Fin n) :
    (∑ π : S n, if π ∈ pairStab b x y then V.character π - (pairMultiplicity V b x y : ℂ)
      else 0) = 0 := by
  let H := pairStab b x y
  let W := pairRestriction V b x y
  let := invertibleOfNonzero (show (Nat.card H : ℂ) ≠ 0 by exact_mod_cast Nat.card_pos.ne')
  have he := (inv_mul_eq_iff_eq_mul₀ (by exact_mod_cast Nat.card_pos.ne' :
    (Nat.card H : ℂ) ≠ 0)).mp W.average_char_eq_finrank_invariants
  rw [← Finset.sum_filter]
  rw [Finset.sum_subtype _ (p := fun g => g ∈ H) (by intro g; simp [H])]
  change (∑ g : H, (W.character g - (pairMultiplicity V b x y : ℂ))) = 0
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, he,
    Nat.card_eq_fintype_card]
  exact sub_self _


/-- Each pair action recovers the exact dimension of its invariant
subspace, with a factor two for the two orders of an unordered pair. -/
theorem pairWeight_trace (V : FDRep ℂ (S n)) (b : Bool) {x y : Fin n} (h : x ≠ y) :
    (∑ π : S n, (pairWeight b π : ℂ) * V.character π) =
      (Fintype.card (S n) : ℂ) * (if b then 2 else 1) * pairMultiplicity V b x y := by
  let k := (pairMultiplicity V b x y : ℂ)
  let f := fun π => V.character π - k
  have hf (t π : S n) : f (t * π * t⁻¹) = f π := by simp [f, V.char_conj]
  have hzero : (∑ π : S n, (pairWeight b π : ℂ) * f π) = 0 := by
    simp_rw [pairWeight_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro u _
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro v _
    by_cases hu : u = v
    · simp [hu]
    simp only [hu, ne_eq, not_false_eq_true, ↓reduceIte]
    exact (sum_at_pair b f hf hu h).trans (pair_average V b x y)
  have hn : 2 ≤ n := by
    by_contra! hh
    exact h (Fin.ext (by omega))
  simp only [f, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, k, sub_eq_zero] at hzero
  rw [hzero, ← Complex.ofReal_sum, sum_pairWeight hn, Fintype.card_perm, Fintype.card_fin]
  cases b <;> simp


end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordSignedCharacters.lean =====
section
/-! Identify the constant, standard and sign-twisted character
functions in Féray's low-mode subtraction. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}


def signFactor (b : Bool) (g : S n) : ℝ := if b then signReal g else 1

theorem signFactor_mul (b : Bool) (g h : S n) :
    signFactor b (g*h) = signFactor b g * signFactor b h := by
  cases b <;> simp [signFactor, signReal]

theorem signFactor_one (b : Bool) : signFactor b (1 : S n) = 1 := by
  simp [signFactor, signReal]

theorem signFactor_sq (b : Bool) (g : S n) : signFactor b g ^ 2 = 1 := by
  rw [← sq_abs]
  cases b <;> simp [signFactor, abs_signReal]

theorem signFactor_conj (b : Bool) (t g : S n) :
    signFactor b (t * g * t⁻¹) = signFactor b g := by
  rw [signFactor_mul, signFactor_mul, mul_comm (signFactor b t), mul_assoc,
    ← signFactor_mul, mul_inv_cancel, signFactor_one, mul_one]

def twistAction (b : Bool) (V : FDRep ℂ (S n)) : Representation ℂ (S n) V where
  toFun g := (signFactor b g : ℂ) • V.ρ g
  map_one' := by rw [signFactor_one, Complex.ofReal_one, one_smul, map_one]
  map_mul' g h := by
    rw [signFactor_mul, Complex.ofReal_mul, map_mul, mul_smul, smul_mul_assoc, mul_smul_comm]

def twistRep (b : Bool) (V : FDRep ℂ (S n)) : FDRep ℂ (S n) :=
  FDRep.of (twistAction b V)

theorem twist_char (b : Bool) (V : FDRep ℂ (S n)) (g : S n) :
    (twistRep b V).character g = (signFactor b g : ℂ) * V.character g := by
  change LinearMap.trace ℂ V ((signFactor b g : ℂ) • V.ρ g) = _
  rw [map_smul, smul_eq_mul]
  rfl


/-- The same integral-pairing test handles the two orientations at once. -/
theorem repr_twisted_unit (b : Bool) (F : S n → ℝ)
    (hc : ∀ t π, F (t * π * t⁻¹) = F π)
    (hnorm : (∑ π, F π ^ 2) = (n.factorial : ℝ)) (hdegree : 0 < F 1)
    (hint : ∀ V : FDRep ℂ (S n), ∃ k : ℤ, (∑ π, (F π : ℂ) * V.character π) =
      (Fintype.card (S n) : ℂ) * k) :
    ∃ i : IrredChar (S n), ∀ π, ((signFactor b π * F π : ℝ) : ℂ) = i.val π := by
  let f := fun π => signFactor b π * F π
  have hf (t π : S n) : f (t * π * t⁻¹) = f π := by simp only [f, hc, signFactor_conj]
  apply repr_of_unit_moments f hf (same_inverse f hf)
  · simpa only [f, mul_pow, signFactor_sq, one_mul] using hnorm
  · simpa only [f, signFactor_one, one_mul] using hdegree
  · intro V
    obtain ⟨k, hk⟩ := hint (twistRep b V)
    refine ⟨k, ?_⟩
    rw [← hk]
    apply Finset.sum_congr rfl
    intro g _
    rw [twist_char]
    unfold f
    push_cast
    ring

theorem repr_signFactor (n : ℕ) (b : Bool) :
    ∃ i : IrredChar (S n), ∀ π : S n, (signFactor b π : ℂ) = i.val π := by
  simpa only [mul_one] using repr_twisted_unit b (fun _ : S n => 1)
    (fun _ _ => rfl) (by simp [Fintype.card_perm]) one_pos
    (fun V => by simpa using integral_trace V)

theorem repr_signed_fixedExcess (hn : 2 ≤ n) (b : Bool) :
    ∃ i : IrredChar (S n), ∀ π : S n, ((signFactor b π * fixedExcess π : ℝ) : ℂ) =
      i.val π := by
  have hp : 0 < fixedExcess (1 : S n) := by
    rw [fixedExcess_one]
    have he : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  exact repr_twisted_unit b fixedExcess fixedExcess_conj (sum_fixedExcess_sq hn) hp
    (fixedExcess_integral (by omega))


end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordQuadraticCharacters.lean =====
section
/-! Detect the two quadratic terms of Féray's finite residual, and both
of their sign twists, as actual irreducible characters. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}


/-- The first polynomial is the invariant unordered pair count minus
the fixed points. The second is the ordered count minus the unordered
count and the centered fixed-point count. -/
theorem quadraticValue_weights (b : Bool) (π : S n) :
    quadraticValue (b,false) π =
      if b then pairWeight false π - pairWeight true π / 2 - fixedExcess π
      else pairWeight true π / 2 - fixedExcess π - 1 := by
  rw [quadraticValue_pair]
  cases b <;> simp [pairPolynomial, pairWeight, fixedExcess] <;> ring

theorem quadraticValue_integral (hn : 2 ≤ n) (b : Bool) (V : FDRep ℂ (S n)) :
    ∃ k : ℤ, (∑ π : S n, (quadraticValue (b,false) π : ℂ) * V.character π) =
      (Fintype.card (S n) : ℂ) * k := by
  let x : Fin n := ⟨0, by omega⟩
  let y : Fin n := ⟨1, by omega⟩
  have h : x ≠ y := by simp [x, y]
  obtain ⟨a, ha⟩ := fixedExcess_integral (by omega) V
  obtain ⟨c, hc⟩ := integral_trace V
  have ht := pairWeight_trace V true h
  have hf := pairWeight_trace V false h
  cases b
  · refine ⟨(pairMultiplicity V true x y : ℤ) - a - c, ?_⟩
    have he (π : S n) : (quadraticValue (false,false) π : ℂ) * V.character π =
        ((pairWeight true π : ℂ) * V.character π) / 2 -
          (fixedExcess π : ℂ) * V.character π - V.character π := by
      rw [quadraticValue_weights]
      simp only [Bool.false_eq_true, ↓reduceIte]
      push_cast
      ring
    simp_rw [he]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ht, ha, hc]
    simp only [↓reduceIte, Int.cast_sub, Int.cast_natCast]
    ring
  · refine ⟨(pairMultiplicity V false x y : ℤ) - pairMultiplicity V true x y - a, ?_⟩
    have he (π : S n) : (quadraticValue (true,false) π : ℂ) * V.character π =
        (pairWeight false π : ℂ) * V.character π -
          ((pairWeight true π : ℂ) * V.character π) / 2 -
          (fixedExcess π : ℂ) * V.character π := by
      rw [quadraticValue_weights]
      simp only [↓reduceIte]
      push_cast
      ring
    simp_rw [he]
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_div, ht, hf, ha]
    simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_sub, Int.cast_natCast]
    ring

private theorem pair_bin_conj (k : ℕ) (t π : S n) :
    cycleProfile (t * π * t⁻¹) k = cycleProfile π k := by
  unfold cycleProfile
  apply Fintype.sum_equiv t.symm
  intro i
  simpa only [Equiv.apply_symm_apply] using
    congrArg (fun a : ℕ => if a = k then 1 else 0 : ℕ → ℕ)
      (cycleLength_conjugate π t (t.symm i))

theorem repr_quadraticValue (hn : 6 ≤ n) (b : Bool × Bool) :
    ∃ i : IrredChar (S n), ∀ π : S n, (quadraticValue b π : ℂ) = i.val π := by
  have hc (t π : S n) : quadraticValue (b.1,false) (t * π * t⁻¹) =
      quadraticValue (b.1,false) π := by
    simp only [quadraticValue_pair, pair_bin_conj, Bool.false_eq_true, ↓reduceIte]
  have hp : 0 < quadraticValue (b.1,false) (1 : S n) :=
    lt_of_lt_of_le (by have hn' : 0 < n := by omega
                       positivity) (quadraticValue_degree hn _)
  obtain ⟨i, hi⟩ := repr_twisted_unit b.2 _ hc (quadraticValue_norm_sq (by omega) _) hp
    (quadraticValue_integral (by omega) _)
  refine ⟨i, fun π => ?_⟩
  rw [← hi]
  simp [quadraticValue_pair, signFactor]


end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordMarkedLimit.lean =====
section
/-! A finite uniform error bound for the first cycle conjecture of Féray.
The limit follows from mixing in total variation. -/

namespace FerayConjugatePowerWord.Mixture

open Filter FerayConjugatePowerWord.Cycles
open scoped Classical Topology
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)

/-- The posted marked-cycle CDF on `n+1` letters, with mark zero. -/
def markedCycleCDF (n : ℕ) (x : ℝ) : ℝ :=
  ∑ π : S (n+1),
    if (cycleLength π 0 : ℝ) / (n+1) ≤ x then wordMass (n+1) π else 0

/-- Normalization of the actual word distribution, before taking any limit. -/
theorem sum_wordMass (n : ℕ) : ∑ π : S n, wordMass n π = 1 := by
  classical
  unfold wordMass
  rw [← Finset.sum_div]
  simp only [Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  rw [Finset.sum_comm]
  simp [Fintype.card_prod, sq, Fintype.card_ne_zero]

/-- Any event under the word law differs from its uniform probability by
at most `wordTV`, with the factor one half preserved. -/
theorem word_event_le_tv {n : ℕ} (E : S n → Prop) [DecidablePred E] :
    |(∑ π, if E π then wordMass n π else 0) -
      ∑ π, if E π then 1 / (Fintype.card (S n) : ℝ) else 0| ≤ wordTV n := by
  let d (π : S n) := wordMass n π - 1 / (Fintype.card (S n) : ℝ)
  have hd : ∑ π, d π = 0 := by
    simp [d, Finset.sum_sub_distrib, sum_wordMass, Fintype.card_ne_zero]
  have he : (∑ π, if E π then d π else -d π) =
      2 * ((∑ π, if E π then wordMass n π else 0) -
        ∑ π, if E π then 1 / (Fintype.card (S n) : ℝ) else 0) := by
    rw [← sub_zero (2 * _), ← hd, ← Finset.sum_sub_distrib,
      Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro π _
    by_cases h : E π <;> simp [h, d]
    ring
  have hh := Finset.abs_sum_le_sum_abs (fun π => if E π then d π else -d π) Finset.univ
  rw [he, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hh
  unfold wordTV
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 2), mul_comm]
  refine hh.trans_eq (Finset.sum_congr rfl ?_)
  intro π _
  by_cases h : E π <;> simp [h, d, abs_sub_comm]

/-- The uniform permutation CDF is the discrete uniform grid, at every
real threshold, including both endpoints and thresholds outside the unit interval. -/
theorem uniform_marked_cdf (n : ℕ) (x : ℝ) :
    (∑ π : S (n+1), if (cycleLength π 0 : ℝ) / (n+1) ≤ x then
      1 / (Fintype.card (S (n+1)) : ℝ) else 0) =
      (⌊min 1 (max 0 x) * (n+1)⌋₊ : ℝ) / (n+1) := by
  let t := min 1 (max 0 x)
  let m := ⌊t * (n + 1)⌋₊
  have ht : 0 ≤ t := le_min zero_le_one (le_max_left _ _)
  have ht' : t ≤ 1 := min_le_left _ _
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hm : m ≤ n + 1 := by
    have h : t * (n + 1) ≤ ((n+1 : ℕ) : ℝ) := by
      push_cast
      exact mul_le_of_le_one_left hn.le ht'
    exact (Nat.floor_mono h).trans_eq (Nat.floor_natCast _)
  have he (k : ℕ) (hk : k < n+1) : ((k+1 : ℕ) : ℝ) / (n+1) ≤ x ↔ k < m := by
    have hp : 0 < ((k+1 : ℕ) : ℝ) / (n + 1) := by positivity
    have hl : ((k+1 : ℕ) : ℝ) / (n + 1) ≤ 1 := by
      rw [div_le_iff₀ hn, one_mul]
      exact_mod_cast hk
    change _ ↔ k + 1 ≤ ⌊t * (n + 1)⌋₊
    rw [Nat.le_floor_iff (mul_nonneg ht hn.le), ← div_le_iff₀ hn]
    simp only [t, le_min_iff, le_max_iff, hl, not_le.mpr hp, false_or, true_and]
  let F (a : ℕ) := if (a : ℝ) / (n+1) ≤ x then 1 / (Fintype.card (S (n+1)) : ℝ) else 0
  rw [sum_marked_cycleLength n F, Fin.sum_univ_eq_sum_range (fun k => F (k+1))]
  have hset : (Finset.range (n+1)).filter (fun k => ((k+1 : ℕ) : ℝ) / (n+1) ≤ x)
      = Finset.range m := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨fun h => (he k h.1).mp h.2,
      fun h => ⟨lt_of_lt_of_le h hm, (he k (lt_of_lt_of_le h hm)).mpr h⟩⟩
  simp only [F, ← Finset.sum_filter, hset, Finset.sum_const, nsmul_eq_mul, Finset.card_range]
  simp only [Fintype.card_perm, Fintype.card_fin, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  change _ = (m : ℝ) / (n+1)
  have hf : (Nat.factorial n : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  field_simp

/-- A simultaneous bound for all thresholds in the first cycle conjecture.
It assumes neither an asymptotic mixing rate nor an external cycle law. -/
theorem marked_cycle_cdf_error (n : ℕ) (x : ℝ) :
    |markedCycleCDF n x - min 1 (max 0 x)| ≤ wordTV (n+1) + 1 / (n+1) := by
  let t := min 1 (max 0 x)
  have h := word_event_le_tv (n := n+1) (fun π => (cycleLength π 0 : ℝ) / (n+1) ≤ x)
  rw [uniform_marked_cdf] at h
  refine (abs_sub_le _ _ _).trans (add_le_add h ?_)
  have ht : 0 ≤ t := le_min zero_le_one (le_max_left _ _)
  have hn : 0 < (n : ℝ) + 1 := by positivity
  have hle := (div_le_iff₀ hn).mpr (Nat.floor_le (mul_nonneg ht hn.le))
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle), sub_le_iff_le_add, ← add_div,
    le_div_iff₀ hn, add_comm (1 : ℝ) (⌊t * (n + 1)⌋₊ : ℝ)]
  exact (Nat.lt_floor_add_one (t * (n + 1))).le

/-- Féray's marked-cycle limit follows from the precise total-variation
convergence of the original word. -/
theorem marked_cycle_uniform_of_wordTV (h : Tendsto wordTV atTop (𝓝 0)) (x : ℝ) :
    Tendsto (fun n => markedCycleCDF n x) atTop (𝓝 (min 1 (max 0 x))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq]
  refine squeeze_zero (fun _ => abs_nonneg _) (fun n => marked_cycle_cdf_error n x) ?_
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
    simpa [Function.comp_def] using (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_add_atTop_nat 1)
  simpa [Function.comp_def] using (h.comp (tendsto_add_atTop_nat 1)).add
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop ht)

/-- The two symmetric-group estimates used in the word proof also suffice
for the first numbered conjecture, with no further cycle-law input. -/
theorem marked_cycle_uniform_of_character_growth_and_zeta (A B : ℝ)
    (hchar : ∀ᶠ n : ℕ in atTop, ∀ (i : NonlinearChar n) (g : S n),
      ‖(nonlinearRep n i).character g‖ ≤ (Module.finrank ℂ (nonlinearRep n i) : ℝ) ^
        ((Real.log (cycleCount g) + A) / Real.log n))
    (hzeta : ∀ᶠ n : ℕ in atTop,
      (∑ i : NonlinearChar n, (Module.finrank ℂ (nonlinearRep n i) : ℝ)⁻¹) ≤ B / n)
    (x : ℝ) :
    Tendsto (fun n => markedCycleCDF n x) atTop (𝓝 (min 1 (max 0 x))) :=
  marked_cycle_uniform_of_wordTV (tendsto_wordTV_of_class_mixing
    (typicalClassMixing_of_character_growth_and_zeta A B hchar hzeta)) x

end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordRankedTransfer.lean =====
section
/-! Ranked cycle lengths of Féray's word. The indexing, zero padding and
threshold definition of ranked stick lengths follow the posted statement. -/

namespace FerayConjugatePowerWord.Mixture

open Filter MeasureTheory
open scoped Classical Topology
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)

def rankedCycles (n : ℕ) (π : S (n+1)) (k : ℕ) : ℝ := by
  classical
  let reps : Finset (Fin (n+1)) := Finset.univ.filter
    (fun i => ∀ j, π.SameCycle i j → i ≤ j)
  let lengths := (reps.toList.map (cycleLength π)).mergeSort (· ≥ ·)
  exact (lengths[k]?.getD 0 : ℝ) / (n+1)

def unitUniform : MeasureTheory.Measure ℝ :=
  MeasureTheory.volume.restrict (Set.Icc 0 1)

instance : MeasureTheory.IsProbabilityMeasure unitUniform :=
  ⟨by simp [unitUniform, Real.volume_Icc]⟩

def stickWeights (u : ℕ → ℝ) (k : ℕ) : ℝ :=
  u k * ∏ i ∈ Finset.range k, (1 - u i)

def rankedSticks (u : ℕ → ℝ) (k : ℕ) : ℝ :=
  sSup {a : ℝ | 0 ≤ a ∧ ∃ I : Finset ℕ, I.card = k+1 ∧ ∀ i ∈ I, a ≤ stickWeights u i}

/-- A bounded observable of a permutation changes in expectation by at most
twice its bound times the total-variation distance of the word from uniform. -/
theorem word_test_le_tv {n : ℕ} (g : S n → ℝ) (C : ℝ) (hg : ∀ π, |g π| ≤ C) :
    |(∑ π, wordMass n π * g π) -
      ∑ π, 1 / (Fintype.card (S n) : ℝ) * g π| ≤ 2 * wordTV n * C := by
  rw [← Finset.sum_sub_distrib]
  simp only [← sub_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  unfold wordTV
  rw [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0), Finset.sum_mul]
  exact Finset.sum_le_sum fun π _ => by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hg π) (abs_nonneg _)

/-- The uniform permutation input to the ranked-cycle part of the word proof. -/
def uniformRankedTest (f : BoundedContinuousFunction (ℕ → ℝ) ℝ) (n : ℕ) : ℝ :=
  ∑ π : S (n+1), 1 / (Fintype.card (S (n+1)) : ℝ) * f (rankedCycles n π)

/-- For the actual ranked cycles, the expectation error tends to zero with
total variation, independently of any claim about the limiting distribution. -/
theorem ranked_test_error_tendsto_zero (h : Tendsto wordTV atTop (𝓝 0))
    (f : BoundedContinuousFunction (ℕ → ℝ) ℝ) :
    Tendsto (fun n => (∑ π : S (n+1), wordMass (n+1) π * f (rankedCycles n π)) -
      uniformRankedTest f n) atTop (𝓝 0) := by
  rw [tendsto_iff_dist_tendsto_zero]
  simp only [Real.dist_eq, sub_zero]
  refine squeeze_zero (fun _ => abs_nonneg _) (fun n =>
    word_test_le_tv (n := n+1) (fun π => f (rankedCycles n π)) ‖f‖
      (fun π => by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm (rankedCycles n π))) ?_
  simpa [Function.comp_def] using ((h.comp (tendsto_add_atTop_nat 1)).const_mul 2).mul_const ‖f‖

/-- Transfer to the exact integral from the posted second conjecture.
The convergence under uniform permutations is explicit here. -/
theorem ranked_cycles_of_uniform_limit (h : Tendsto wordTV atTop (𝓝 0))
    (f : BoundedContinuousFunction (ℕ → ℝ) ℝ)
    (hu : Tendsto (uniformRankedTest f) atTop
      (𝓝 (∫ u, f (rankedSticks u) ∂(Measure.infinitePi (fun _ : ℕ => unitUniform))))) :
    Tendsto (fun n : ℕ => ∑ π : S (n+1), wordMass (n+1) π * f (rankedCycles n π))
      atTop (𝓝 (∫ u, f (rankedSticks u) ∂(Measure.infinitePi (fun _ : ℕ => unitUniform)))) := by
  simpa only [sub_add_cancel, zero_add] using (ranked_test_error_tendsto_zero h f).add hu

end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordRankedSticks.lean =====
section
/-! The ranked stick approximation used for the word's second cycle limit.
The integer remainder is bounded above by its continuous counterpart. This
gives a uniform upper error over *all* pieces. A finite witness suffices
for a lower bound on any fixed rank, even when lengths coincide. -/

namespace FerayConjugatePowerWord.Mixture

open Filter
open scoped Classical Topology
noncomputable section

/-- Draw an integer in `1,…,r` if the remainder is nonempty, and zero otherwise. -/
def cutSize (r : ℕ) (x : ℝ) := min r (⌊x * r⌋₊ + 1)

/-- Remaining number of letters after exposing `k` cycles. -/
def remainingLetters (N : ℕ) (u : ℕ → ℝ) : ℕ → ℕ
  | 0 => N
  | k + 1 => remainingLetters N u k - cutSize (remainingLetters N u k) (u k)

def cyclePart (N : ℕ) (u : ℕ → ℝ) (k : ℕ) :=
  cutSize (remainingLetters N u k) (u k)

def gridWeights (n : ℕ) (u : ℕ → ℝ) (k : ℕ) : ℝ :=
  (cyclePart (n + 1) u k : ℝ) / (n + 1)

/-- The zero-based order statistic from the posted stick definition. -/
def rankAt (w : ℕ → ℝ) (k : ℕ) :=
  sSup {a : ℝ | 0 ≤ a ∧ ∃ I : Finset ℕ, I.card = k+1 ∧ ∀ i ∈ I, a ≤ w i}

theorem remainingLetters_le (N : ℕ) (u : ℕ → ℝ) (k : ℕ) :
    remainingLetters N u k ≤ N - k := by
  induction k with
  | zero => simp [remainingLetters]
  | succ k ih =>
    rw [remainingLetters, cutSize]
    omega

private theorem cutSize_bounds {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) (r : ℕ) :
    x * r ≤ cutSize r x ∧ (cutSize r x : ℝ) ≤ x * r + 1 := by
  have h : 0 ≤ x * r := mul_nonneg hx.1 (Nat.cast_nonneg _)
  unfold cutSize
  push_cast
  exact ⟨le_min (mul_le_of_le_one_left (Nat.cast_nonneg _) hx.2)
    (Nat.lt_floor_add_one _).le, (min_le_right _ _).trans
      (add_le_add_left (Nat.floor_le h) _)⟩

private theorem remainder_bounds (N : ℕ) {u : ℕ → ℝ} (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1)
    (k : ℕ) :
    let t := (N : ℝ) * ∏ i ∈ Finset.range k, (1 - u i)
    t - k ≤ remainingLetters N u k ∧ (remainingLetters N u k : ℝ) ≤ t := by
  induction k with
  | zero => simp [remainingLetters]
  | succ k ih =>
    obtain ⟨hl, hr⟩ := ih
    have hle : cutSize (remainingLetters N u k) (u k) ≤ remainingLetters N u k :=
      min_le_left _ _
    have hfactor : 0 ≤ 1 - u k := sub_nonneg.mpr (hu k).2
    obtain ⟨ha, hb⟩ := cutSize_bounds (hu k) (remainingLetters N u k)
    simp only [remainingLetters, Nat.cast_sub hle, Nat.cast_succ, Finset.prod_range_succ]
    constructor
    · linarith [mul_le_mul_of_nonneg_right hl hfactor, mul_nonneg (Nat.cast_nonneg k) (hu k).1]
    · linarith [mul_le_mul_of_nonneg_right hr hfactor]

/-- Upper rounding costs at most one grid spacing at *every* index.
For the lower bound only the preceding `k` roundings can accumulate. -/
theorem gridWeights_bounds (n : ℕ) {u : ℕ → ℝ} (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1)
    (k : ℕ) :
    stickWeights u k - k / ((n : ℝ)+1) ≤ gridWeights n u k ∧
      gridWeights n u k ≤ stickWeights u k + 1 / ((n : ℝ)+1) := by
  have hn : (0 : ℝ) < n + 1 := by positivity
  obtain ⟨hl, hr⟩ := remainder_bounds (n + 1) hu k
  rw [Nat.cast_succ] at hl hr
  obtain ⟨ha, hb⟩ := cutSize_bounds (hu k) (remainingLetters (n + 1) u k)
  unfold stickWeights gridWeights cyclePart
  rw [le_div_iff₀ hn, div_le_iff₀ hn, sub_mul, add_mul, div_mul_cancel₀ _ hn.ne',
    div_mul_cancel₀ _ hn.ne']
  constructor
  · linarith [mul_le_mul_of_nonneg_left hl (hu k).1,
      mul_le_of_le_one_right (Nat.cast_nonneg k) (hu k).2]
  · linarith [mul_le_mul_of_nonneg_left hr (hu k).1]

private def levels (w : ℕ → ℝ) (k : ℕ) :=
  {a : ℝ | 0 ≤ a ∧ ∃ I : Finset ℕ, I.card = k+1 ∧ ∀ i ∈ I, a ≤ w i}

private theorem levels_zero {w : ℕ → ℝ} (h : ∀ i, 0 ≤ w i) (k : ℕ) : 0 ∈ levels w k :=
  ⟨le_rfl, Finset.range (k+1), Finset.card_range _, fun i _ => h i⟩

private theorem levels_bounded {w : ℕ → ℝ} {M : ℝ} (h : ∀ i, w i ≤ M) (k : ℕ) :
    BddAbove (levels w k) := by
  refine ⟨M, ?_⟩
  rintro a ⟨_, I, hI, hi⟩
  obtain ⟨i, hmem⟩ := Finset.card_pos.mp (show 0 < I.card by omega)
  exact (hi i hmem).trans (h i)

private theorem rankAt_upper {w v : ℕ → ℝ} {δ : ℝ}
    (hw : ∀ i, 0 ≤ w i) (hv : ∀ i, v i ∈ Set.Icc (0 : ℝ) 1)
    (h : ∀ i, w i ≤ v i + δ) (k : ℕ) : rankAt w k ≤ rankAt v k + δ := by
  have hb := levels_bounded (fun i => (hv i).2) k
  refine csSup_le (s := levels w k) ⟨0, levels_zero hw k⟩ ?_
  rintro a ⟨_, I, hc, ha⟩
  rw [← sub_le_iff_le_add]
  by_cases hp : 0 ≤ a - δ
  · exact le_csSup hb ⟨hp, I, hc, fun i hi => sub_le_iff_le_add.mpr ((ha i hi).trans (h i))⟩
  · exact (le_of_not_ge hp).trans (le_csSup hb (levels_zero (fun i => (hv i).1) _))

/-- The integer coupling converges in the product topology for every
sequence in the unit interval. No distinctness of the sticks is required. -/
theorem tendsto_grid_ranks {u : ℕ → ℝ} (hu : ∀ i, u i ∈ Set.Icc (0 : ℝ) 1) :
    Tendsto (fun n => rankAt (gridWeights n u)) atTop (𝓝 (rankedSticks u)) := by
  have hv (i : ℕ) : stickWeights u i ∈ Set.Icc (0 : ℝ) 1 := by
    have hp (j : ℕ) (_ : j ∈ Finset.range i) : 0 ≤ 1 - u j := sub_nonneg.mpr (hu j).2
    have hprod (m : ℕ) : ∏ j ∈ Finset.range m, (1 - u j) ≤ 1 := by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.prod_range_succ]
        exact (mul_le_mul_of_nonneg_right ih (sub_nonneg.mpr (hu m).2)).trans
          (by simpa using (hu m).1)
    exact ⟨mul_nonneg (hu i).1 (Finset.prod_nonneg hp),
      (mul_le_of_le_one_right (hu i).1 (hprod i)).trans (hu i).2⟩
  have hw (n i : ℕ) : 0 ≤ gridWeights n u i := by unfold gridWeights; positivity
  have ht : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop := by
    simpa [Function.comp_def] using (tendsto_natCast_atTop_atTop (R := ℝ)).comp
      (tendsto_add_atTop_nat 1)
  have herr (a : ℝ) : Tendsto (fun n : ℕ => a / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  rw [tendsto_pi_nhds]
  intro k
  rw [tendsto_order]
  constructor
  · intro a ha
    obtain ⟨b, ⟨hb, I, hI, hi⟩, hab⟩ :=
      exists_lt_of_lt_csSup (s := levels (stickWeights u) k)
        ⟨0, levels_zero (fun i => (hv i).1) k⟩ ha
    obtain ⟨c, hac, hcb⟩ := exists_between hab
    have he : ∀ᶠ n : ℕ in atTop, ∀ i ∈ I, c ≤ gridWeights n u i := by
      apply (Finset.eventually_all I).mpr
      intro i h
      filter_upwards [(herr (i : ℝ)).eventually_lt_const (sub_pos.mpr hcb)] with n hn
      exact le_trans (by linarith [hi i h] : c ≤ stickWeights u i - i / ((n : ℝ) + 1))
        (gridWeights_bounds n hu i).1
    filter_upwards [he] with n hn
    have bound (i : ℕ) : gridWeights n u i ≤ 1 + 1 / ((n : ℝ) + 1) :=
      (gridWeights_bounds n hu i).2.trans (add_le_add_left (hv i).2 _)
    apply lt_of_lt_of_le hac
    by_cases hc : 0 ≤ c
    · exact le_csSup (levels_bounded bound k) ⟨hc, I, hI, hn⟩
    · exact (le_of_not_ge hc).trans (le_csSup (levels_bounded bound k) (levels_zero (hw n) k))
  · intro b hb
    filter_upwards [(herr 1).eventually_lt_const (sub_pos.mpr hb)] with n hn
    refine lt_of_le_of_lt (rankAt_upper (hw n) hv
      (fun i => (gridWeights_bounds n hu i).2) k) ?_
    rw [add_comm]
    exact lt_sub_iff_add_lt.mp hn

end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordGridLimit.lean =====
section
/-! Bounded continuous tests of the rounded stick process converge to the
exact integral appearing in the ranked-cycle statement. -/

namespace FerayConjugatePowerWord.Mixture

open Filter MeasureTheory
open scoped Classical Topology
noncomputable section

/-- Measurability of the integer draw, also for an empty remainder. -/
theorem measurable_cutSize {α : Type*} [MeasurableSpace α] {r : α → ℕ} {x : α → ℝ}
    (hr : Measurable r) (hx : Measurable x) : Measurable (fun a => cutSize (r a) (x a)) := by
  have hr' := (measurable_of_countable (fun j : ℕ => (j : ℝ))).comp hr
  have hf : Measurable (fun t : ℝ => ⌊t⌋₊) := Nat.floor_mono.measurable
  exact (measurable_of_countable (fun p : ℕ × ℕ => min p.1 (p.2 + 1))).comp
    (hr.prodMk (hf.comp (hx.mul hr')))

theorem measurable_cyclePart (N k : ℕ) : Measurable (fun u => cyclePart N u k) := by
  have hr (i : ℕ) : Measurable (fun u => remainingLetters N u i) := by
    induction i with
    | zero => exact measurable_const
    | succ i ih =>
      exact (measurable_of_countable (fun p : ℕ × ℕ => p.1 - p.2)).comp
        (ih.prodMk (measurable_cutSize ih (measurable_pi_apply i)))
  exact measurable_cutSize (hr k) (measurable_pi_apply k)

/-- No pieces survive past the initial population, even outside the unit cube. -/
theorem cyclePart_zero {N k : ℕ} (h : N ≤ k) (u : ℕ → ℝ) : cyclePart N u k = 0 := by
  have hr := remainingLetters_le N u k
  have hz : remainingLetters N u k = 0 := by omega
  simp [cyclePart, hz, cutSize]

/-- All dependence on the infinite sequence factors through a finite vector of
integer lengths. This avoids measurability assumptions on an abstract sorting map. -/
theorem measurable_grid_test (n : ℕ) (f : (ℕ → ℝ) → ℝ) :
    Measurable (fun u => f (rankAt (gridWeights n u))) := by
  let data (u : ℕ → ℝ) : Fin (n+1) → ℕ := fun j => cyclePart (n+1) u j.val
  let pad (v : Fin (n+1) → ℕ) (i : ℕ) : ℝ :=
    if h : i < n+1 then (v ⟨i, h⟩ : ℝ) / (n+1) else 0
  have he (u : ℕ → ℝ) : gridWeights n u = pad (data u) := by
    funext i
    by_cases hi : i < n+1
    · unfold pad
      rw [dif_pos hi]
      rfl
    · unfold pad gridWeights
      rw [dif_neg hi, cyclePart_zero (le_of_not_gt hi), Nat.cast_zero, zero_div]
  have hd : Measurable data := measurable_pi_iff.mpr fun j => measurable_cyclePart _ _
  simp_rw [he]
  exact (measurable_of_countable fun v => f (rankAt (pad v))).comp hd

/-- The actual infinite product law is supported on sequences in the unit cube. -/
theorem unitUniform_support :
    ∀ᵐ u ∂(Measure.infinitePi (fun _ : ℕ => unitUniform)), ∀ i, u i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [ae_all_iff]
  intro i
  apply ae_of_ae_map (measurable_pi_apply i).aemeasurable
  rw [Measure.infinitePi_map_eval]
  exact ae_restrict_mem measurableSet_Icc

def gridRankedTest (f : BoundedContinuousFunction (ℕ → ℝ) ℝ) (n : ℕ) : ℝ :=
  ∫ u, f (rankAt (gridWeights n u)) ∂(Measure.infinitePi (fun _ : ℕ => unitUniform))

/-- Passage from discrete cycles in the coupling to the ranked stick law of
the mission uses bounded convergence on the posted product probability space. -/
theorem tendsto_gridRankedTest (f : BoundedContinuousFunction (ℕ → ℝ) ℝ) :
    Tendsto (gridRankedTest f) atTop
      (𝓝 (∫ u, f (rankedSticks u) ∂(Measure.infinitePi (fun _ : ℕ => unitUniform)))) := by
  apply tendsto_integral_of_dominated_convergence
    (F := fun n u => f (rankAt (gridWeights n u))) (fun _ => ‖f‖)
  · exact fun n => (measurable_grid_test n f).aestronglyMeasurable
  · exact integrable_const _
  · exact fun _ => Eventually.of_forall fun _ => f.norm_coe_le_norm _
  · filter_upwards [unitUniform_support] with u hu
    exact (f.continuous.tendsto _).comp (tendsto_grid_ranks hu)

/-- For the second conjecture it suffices to match the finite uniform
permutation expectations to this particular discrete sampling rule. -/
theorem ranked_cycles_of_finite_coupling (h : Tendsto wordTV atTop (𝓝 0))
    (f : BoundedContinuousFunction (ℕ → ℝ) ℝ)
    (hgrid : ∀ n, uniformRankedTest f n = gridRankedTest f n) :
    Tendsto (fun n : ℕ => ∑ π : Equiv.Perm (Fin (n+1)), wordMass (n+1) π * f (rankedCycles n π))
      atTop (𝓝 (∫ u, f (rankedSticks u) ∂(Measure.infinitePi (fun _ : ℕ => unitUniform)))) := by
  apply ranked_cycles_of_uniform_limit h f
  rw [funext hgrid]
  exact tendsto_gridRankedTest f

end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordDiscreteCuts.lean =====
section
/-! One step of the discrete sampling rule for Féray's ranked-cycle limit.
The rounding rule gives exactly equal mass to every possible first length. -/

namespace FerayConjugatePowerWord.Mixture

open MeasureTheory
open scoped Classical
noncomputable section

/-- Size histogram of a discrete sample. Zero parts add nothing. -/
def cutProfile (N : ℕ) (u : ℕ → ℝ) : ℕ → ℕ :=
  ∑ i ∈ Finset.range N, oneCycle (cyclePart N u i)

private theorem tail_remaining (N : ℕ) (u : ℕ → ℝ) (k : ℕ) :
    remainingLetters N u (k + 1) =
      remainingLetters (N - cutSize N (u 0)) (fun i => u (i+1)) k := by
  induction k with
  | zero => simp [remainingLetters]
  | succ k ih =>
    rw [remainingLetters, ih]
    rfl

theorem cutProfile_succ (n : ℕ) (u : ℕ → ℝ) (k : Fin (n+1))
    (h : cutSize (n+1) (u 0) = k.val + 1) :
    cutProfile (n+1) u = oneCycle (k.val+1) + cutProfile (n-k.val) (fun i => u (i+1)) := by
  have ht (i : ℕ) : cyclePart (n+1) u (i+1) = cyclePart (n-k.val) (fun j => u (j+1)) i := by
    simp only [cyclePart, tail_remaining, h, Nat.succ_sub_succ_eq_sub]
  have h0 : cyclePart (n+1) u 0 = k.val + 1 := h
  unfold cutProfile
  rw [Finset.sum_range_succ', h0, add_comm]
  simp_rw [ht]
  congr 1
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.sub_le n k.val))
  intro i _ hi
  rw [cyclePart_zero (not_lt.mp (mt Finset.mem_range.mpr hi))]
  funext t
  simp [oneCycle]

/-- Event specifying the integer selected by a single coordinate. -/
def cutBin (n : ℕ) (k : Fin (n+1)) : Set ℝ := {x | cutSize (n+1) x = k.val+1}

theorem measurableSet_cutBin (n : ℕ) (k : Fin (n+1)) : MeasurableSet (cutBin n k) :=
  (measurable_cutSize (measurable_const (a := n+1)) measurable_id)
    (measurableSet_singleton (k.val+1))

theorem exists_cutBin (n : ℕ) (x : ℝ) : ∃ k : Fin (n+1), x ∈ cutBin n k := by
  have hm : cutSize (n+1) x ≤ n+1 := min_le_left _ _
  have hp : 0 < cutSize (n+1) x := lt_min (by omega) (by omega)
  exact ⟨⟨cutSize (n+1) x - 1, by omega⟩, (Nat.sub_add_cancel hp).symm⟩

private theorem cutBin_inter (n : ℕ) (k : Fin (n+1)) :
    cutBin n k ∩ Set.Ico 0 1 =
      Set.Ico ((k.val : ℝ) / (n+1)) ((k.val + 1 : ℝ) / (n+1)) := by
  have hn : 0 < ((n+1 : ℕ) : ℝ) := by positivity
  have hk : (k.val : ℝ) + 1 ≤ ((n+1 : ℕ) : ℝ) := by exact_mod_cast k.isLt
  ext x
  rw [← Nat.cast_succ (R := ℝ) n, Set.mem_Ico, div_le_iff₀ hn, lt_div_iff₀ hn]
  have he (hx : x ∈ Set.Ico (0 : ℝ) 1) :
      x ∈ cutBin n k ↔ (k.val : ℝ) ≤ x * ((n+1 : ℕ) : ℝ) ∧
        x * ((n+1 : ℕ) : ℝ) < k.val + 1 := by
    have hp := mul_nonneg hx.1 hn.le
    have hl : ⌊x * ((n+1 : ℕ) : ℝ)⌋₊ < n+1 :=
      (Nat.floor_lt hp).mpr (mul_lt_of_lt_one_left hn hx.2)
    change min (n+1) (⌊x * ((n+1 : ℕ) : ℝ)⌋₊ + 1) = k.val+1 ↔ _
    rw [min_eq_right hl, Nat.succ.injEq, Nat.floor_eq_iff hp]
  refine ⟨fun h => (he h.2).mp h.1, fun h => ?_⟩
  have hx : x ∈ Set.Ico (0 : ℝ) 1 := by
    constructor
    · exact nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans h.1) hn
    · exact (mul_lt_mul_iff_left₀ hn).mp (by simpa using h.2.trans_le hk)
  exact ⟨(he hx).mpr h, hx⟩

theorem cutBin_mass (n : ℕ) (k : Fin (n+1)) :
    unitUniform.real (cutBin n k) = 1 / ((n : ℝ)+1) := by
  rw [measureReal_def, unitUniform, ← restrict_Ico_eq_restrict_Icc,
    Measure.restrict_apply (measurableSet_cutBin n k), cutBin_inter, Real.volume_Ico,
    ← sub_div, add_sub_cancel_left, ENNReal.toReal_ofReal (by positivity)]

end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordSampleLaw.lean =====
section
/-! Exact law of the integer coupling. Induction with a cylinder of previously
read coordinates supplies the independence required for each residual draw. -/

namespace FerayConjugatePowerWord.Mixture

open MeasureTheory
open scoped Classical
noncomputable section

private def prefixEvent (p : ℕ) (s : ℕ → Set ℝ) : Set (ℕ → ℝ) :=
  (↑(Finset.range p) : Set ℕ).pi s

private def prefixMass (p : ℕ) (s : ℕ → Set ℝ) : ℝ :=
  ∏ i ∈ Finset.range p, unitUniform.real (s i)

private theorem prefix_extend (p : ℕ) (s : ℕ → Set ℝ) (b : Set ℝ) (u : ℕ → ℝ) :
    u ∈ prefixEvent (p+1) (Function.update s p b) ↔ u ∈ prefixEvent p s ∧ u p ∈ b := by
  simp only [prefixEvent, Set.mem_pi, Finset.mem_coe, Finset.mem_range]
  constructor
  · intro h
    exact ⟨fun i hi => by simpa [Function.update_of_ne hi.ne] using h i (by omega),
      by simpa using h p (by omega)⟩
  · rintro ⟨h, hp⟩ i hi
    by_cases e : i = p
    · simpa [e] using hp
    · rw [Function.update_of_ne e]
      exact h i (by omega)

private theorem mass_extend (p : ℕ) (s : ℕ → Set ℝ) (n : ℕ) (k : Fin (n+1)) :
    prefixMass (p+1) (Function.update s p (cutBin n k)) =
      prefixMass p s / ((n : ℝ)+1) := by
  unfold prefixMass
  rw [Finset.prod_range_succ, Function.update_self, cutBin_mass, ← mul_div_assoc, mul_one]
  congr 1
  exact Finset.prod_congr rfl (fun i hi => by
    rw [Function.update_of_ne (Finset.mem_range.mp hi).ne])

private def restrictedTest (N p : ℕ) (s : ℕ → Set ℝ) (f : (ℕ → ℕ) → ℝ) :=
  (prefixEvent p s).indicator (fun u => f (cutProfile N (fun j => u (p+j))))

local notation "μ" => Measure.infinitePi (fun _ : ℕ => unitUniform)

private theorem first_draw (n p : ℕ) (s : ℕ → Set ℝ) (f : (ℕ → ℕ) → ℝ) (u : ℕ → ℝ) :
    restrictedTest (n+1) p s f u =
      ∑ k : Fin (n+1), restrictedTest (n-k.val) (p+1) (Function.update s p (cutBin n k))
        (fun w => f (oneCycle (k.val+1) + w)) u := by
  obtain ⟨k, hk⟩ := exists_cutBin n (u p)
  rw [Finset.sum_eq_single k]
  · unfold restrictedTest
    by_cases h : u ∈ prefixEvent p s
    · rw [Set.indicator_of_mem h, Set.indicator_of_mem ((prefix_extend _ _ _ _).mpr ⟨h, hk⟩),
        cutProfile_succ n _ k (by simpa [cutBin] using hk : cutSize (n+1) (u (p+0)) = k.val+1)]
      simp only [Nat.add_assoc, Nat.add_comm 1]
    · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (fun e =>
        h ((prefix_extend _ _ _ _).mp e).1)]
  · intro j _ hj
    apply Set.indicator_of_notMem
    intro h
    have he : cutSize (n+1) (u p) = j.val+1 := ((prefix_extend _ _ _ _).mp h).2
    exact hj (Fin.ext (Nat.succ.inj (he.symm.trans hk)))
  · simp

private theorem restricted_law (N p : ℕ) (s : ℕ → Set ℝ)
    (hs : ∀ i, MeasurableSet (s i)) (f : (ℕ → ℕ) → ℝ) :
    Integrable (restrictedTest N p s f) μ ∧
    (∫ u, restrictedTest N p s f u ∂μ) = prefixMass p s * profileMean N f := by
  induction N using Nat.strong_induction_on generalizing p s f with
  | h N ih =>
    cases N with
    | zero =>
      have he : restrictedTest 0 p s f = (prefixEvent p s).indicator (fun _ => f 0) := by
        simp [restrictedTest, cutProfile]
      have hm : MeasurableSet (prefixEvent p s) :=
        MeasurableSet.pi (Finset.countable_toSet _) fun i _ => hs i
      have hz : profileMean 0 f = f 0 := by
        have hp (π : Equiv.Perm (Fin 0)) : cycleProfile π = 0 := by
          ext t
          simp [cycleProfile]
        simp [profileMean, hp]
      rw [he, integral_indicator_const _ hm, hz, smul_eq_mul, measureReal_def,
        prefixEvent, Measure.infinitePi_pi _ (fun i _ => hs i), ENNReal.toReal_prod]
      exact ⟨(integrable_const _).indicator hm, rfl⟩
    | succ n =>
      let g (k : Fin (n+1)) := restrictedTest (n-k.val) (p+1)
        (Function.update s p (cutBin n k)) (fun w => f (oneCycle (k.val+1) + w))
      have hstep (k : Fin (n+1)) :
          Integrable (g k) μ ∧
          (∫ u, g k u ∂μ) = prefixMass p s / ((n : ℝ)+1) *
            profileMean (n-k.val) (fun w => f (oneCycle (k.val+1) + w)) := by
        have hnew (i : ℕ) : MeasurableSet (Function.update s p (cutBin n k) i) := by
          by_cases h : i = p
          · simpa [h] using measurableSet_cutBin n k
          · simpa [Function.update_of_ne h] using hs i
        rw [← mass_extend p s n k]
        exact ih (n-k.val) (by omega) (p+1) _ hnew _
      have eq : restrictedTest (n+1) p s f = fun u => ∑ k, g k u :=
        funext (first_draw n p s f)
      rw [eq, integral_finsetSum _ (fun k _ => (hstep k).1)]
      refine ⟨integrable_finsetSum _ (fun k _ => (hstep k).1), ?_⟩
      simp_rw [fun k => (hstep k).2]
      rw [← Finset.mul_sum, profileMean_succ]
      ring

/-- The full histogram of the rounded stick lengths and that of a uniform
permutation agree in law, including the empty permutation. -/
theorem cutProfile_law (N : ℕ) (f : (ℕ → ℕ) → ℝ) :
    (∫ u, f (cutProfile N u) ∂μ) = profileMean N f := by
  simpa [restrictedTest, prefixEvent, prefixMass] using
    (restricted_law N 0 (fun _ => Set.univ) (fun _ => MeasurableSet.univ) f).2

end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordHistogram.lean =====
section
/-! Reading cycle sizes from the two histograms. Only positive thresholds
are needed, so zero padding and zero-size draws never count as cycles. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}

/-- Use the smallest letter in each cycle, as in the posted ranked list. -/
def firstLetters (π : S n) : Finset (Fin n) :=
  Finset.univ.filter fun i => ∀ j, π.SameCycle i j → i ≤ j

private theorem unique_first (π : S n) (j : Fin n) :
    ∃ i ∈ firstLetters π, π.SameCycle i j ∧
      ∀ a ∈ firstLetters π, π.SameCycle a j → a = i := by
  let c := Finset.univ.filter (π.SameCycle j)
  have hc : c.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, .rfl⟩⟩
  let i := c.min' hc
  have hi : π.SameCycle j i := (Finset.mem_filter.mp (c.min'_mem hc)).2
  have hle (a : Fin n) (ha : π.SameCycle i a) : i ≤ a :=
    c.min'_le a (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi.trans ha⟩)
  refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle⟩, hi.symm, ?_⟩
  intro a h ha
  exact le_antisymm ((Finset.mem_filter.mp h).2 i (ha.trans hi))
    (hle a (hi.symm.trans ha.symm))

private theorem cycle_bin (π : S n) (i : Fin n) (t : ℕ) :
    oneCycle (cycleLength π i) t =
      ∑ j, if π.SameCycle i j then (if cycleLength π j = t then 1 else 0) else 0 := by
  have h := congrFun (cycleProfile_split π i) t
  rw [Pi.add_apply, cycleProfile, otherCycles] at h
  refine Nat.add_right_cancel (m := otherCycles π i t) ?_
  rw [otherCycles, ← h, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  by_cases he : π.SameCycle i j <;> simp [he]

theorem cycleProfile_firstLetters (π : S n) :
    cycleProfile π = ∑ i ∈ firstLetters π, oneCycle (cycleLength π i) := by
  funext t
  simp only [Finset.sum_apply, cycle_bin]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨i, hi, he, hu⟩ := unique_first π j
  rw [Finset.sum_eq_single_of_mem i hi]
  · simp [he]
  · intro a ha han
    simp [show ¬π.SameCycle a j from fun h => han (hu a ha h)]

/-- Number of parts at least a given fraction of the total. Each positive
bin is divided by its own size to undo the count of letters. -/
def thresholdCount (n : ℕ) (v : ℕ → ℕ) (a : ℝ) : ℕ :=
  ∑ t ∈ Finset.range (n+2), if a ≤ (t : ℝ) / (n+1) then v t / t else 0

theorem thresholdCount_eq {ι : Type*} (s : Finset ι) (g : ι → ℕ) (hg : ∀ i ∈ s, g i ≤ n+1)
    {a : ℝ} (ha : 0 < a) :
    thresholdCount n (∑ i ∈ s, oneCycle (g i)) a =
      (s.filter fun i => a ≤ (g i : ℝ) / (n+1)).card := by
  have h (t : ℕ) :
      (if a ≤ (t : ℝ) / (n+1) then (∑ i ∈ s, oneCycle (g i)) t / t else 0) =
        ∑ i ∈ s, if g i = t then (if a ≤ (g i : ℝ) / (n+1) then 1 else 0) else 0 := by
    by_cases ht : t = 0
    · subst t
      rw [if_neg (by simpa using ha : ¬ a ≤ ((0 : ℕ) : ℝ) / (n+1))]
      symm
      apply Finset.sum_eq_zero
      intro i _
      by_cases he : g i = 0 <;> simp [he, ha.not_ge]
    · have he : (∑ i ∈ s, oneCycle (g i)) t = (s.filter fun i => g i = t).card * t := by
        rw [Finset.sum_apply, Finset.card_filter, Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro i _
        by_cases eq : g i = t <;> simp [oneCycle, eq]
      rw [he, Nat.mul_div_cancel _ (Nat.pos_of_ne_zero ht)]
      by_cases hat : a ≤ (t : ℝ) / (n+1)
      · rw [if_pos hat, Finset.card_filter]
        apply Finset.sum_congr rfl
        intro i _
        by_cases eq : g i = t <;> simp [eq, hat]
      · rw [if_neg hat]
        symm
        apply Finset.sum_eq_zero
        intro i _
        by_cases eq : g i = t <;> simp [eq, hat]
  unfold thresholdCount
  simp_rw [h]
  rw [Finset.sum_comm, Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i hi
  exact Finset.sum_ite_eq_of_mem _ _ (fun _ => if a ≤ (g i : ℝ) / (n+1) then 1 else 0)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (hg i hi)))

/-- Common ranked statistic for the two finite models. -/
def histogramRanks (n : ℕ) (v : ℕ → ℕ) (k : ℕ) : ℝ :=
  sSup {a : ℝ | a = 0 ∨ (0 < a ∧ k+1 ≤ thresholdCount n v a)}

theorem histogramRanks_grid (n : ℕ) (u : ℕ → ℝ) :
    histogramRanks n (cutProfile (n+1) u) = rankAt (gridWeights n u) := by
  have hb (i : ℕ) (_ : i ∈ Finset.range (n+1)) : cyclePart (n+1) u i ≤ n+1 :=
    (min_le_left _ _).trans ((remainingLetters_le _ _ _).trans (Nat.sub_le _ _))
  funext k
  unfold histogramRanks rankAt
  congr 1
  ext a
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro (rfl | ⟨ha, hc⟩)
    · exact ⟨le_rfl, Finset.range (k+1), Finset.card_range _,
        fun i _ => by unfold gridWeights; positivity⟩
    · rw [cutProfile, thresholdCount_eq _ _ hb ha] at hc
      obtain ⟨I, hi, hI⟩ := Finset.exists_subset_card_eq hc
      exact ⟨ha.le, I, hI, fun i h => (Finset.mem_filter.mp (hi h)).2⟩
  · rintro ⟨ha, I, hI, hi⟩
    rcases ha.eq_or_lt with he | hp
    · exact Or.inl he.symm
    right
    refine ⟨hp, ?_⟩
    rw [cutProfile, thresholdCount_eq _ _ hb hp, ← hI]
    apply Finset.card_le_card
    intro i h
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, hi i h⟩
    by_contra! hle
    have h0 := hi i h
    rw [gridWeights, cyclePart_zero hle, Nat.cast_zero, zero_div] at h0
    exact hp.not_ge h0

end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordRankedCycles.lean =====
section
/-! Match the mission's sorted cycle list to the threshold statistic, and
finish the conditional Poisson–Dirichlet limit for the word. -/

namespace FerayConjugatePowerWord.Mixture

open Filter MeasureTheory FerayConjugatePowerWord.Cycles
open scoped Classical Topology
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)

private theorem sorted_threshold (P : ℕ → Prop) [DecidablePred P]
    (hzero : ¬P 0) (hmono : ∀ {x y}, x ≤ y → P x → P y)
    (l : List ℕ) (hl : l.Pairwise (· ≥ ·)) (k : ℕ) :
    k+1 ≤ (l.filter fun x => decide (P x)).length ↔ P (l[k]?.getD 0) := by
  induction l generalizing k with
  | nil => simp [hzero]
  | cons x l ih =>
    obtain ⟨hx, hl⟩ := List.pairwise_cons.mp hl
    rw [List.filter_cons]
    by_cases h : P x
    · rw [if_pos (decide_eq_true h), List.length_cons]
      cases k with
      | zero => simp [h]
      | succ k => rw [List.getElem?_cons_succ, Nat.succ_le_succ_iff, ih hl]
    · have hn (y : ℕ) (hy : y ∈ l) : ¬P y := fun e => h (hmono (hx y hy) e)
      have hf : l.filter (fun y => decide (P y)) = [] :=
        List.filter_eq_nil_iff.mpr fun y hy => by simp [hn y hy]
      rw [if_neg (by simp [h]), hf]
      cases k with
      | zero => simp [h]
      | succ k =>
        rw [List.getElem?_cons_succ]
        cases he : l[k]? with
        | none => simp [hzero]
        | some y => simp [hn y (List.mem_of_getElem? he)]

private theorem mergeSort_threshold {ι : Type} [DecidableEq ι] (s : Finset ι) (g : ι → ℕ)
    (P : ℕ → Prop) [DecidablePred P] (hzero : ¬P 0) (hmono : ∀ {x y}, x ≤ y → P x → P y)
    (k : ℕ) :
    k+1 ≤ (s.filter fun i => P (g i)).card ↔
      P (((s.toList.map g).mergeSort (· ≥ ·))[k]?.getD 0) := by
  let xs := s.toList.map g
  let cmp (a b : ℕ) : Bool := decide (a ≥ b)
  have hp : (xs.mergeSort cmp).Pairwise (· ≥ ·) := by
    have ht : ∀ a b c, cmp a b = true → cmp b c = true → cmp a c = true := by
      simp only [cmp, decide_eq_true_eq]
      omega
    have hall : ∀ a b, (cmp a b || cmp b a) = true := by
      simp only [cmp, Bool.or_eq_true, decide_eq_true_eq]
      omega
    simpa only [cmp, decide_eq_true_eq] using List.pairwise_mergeSort ht hall xs
  rw [← sorted_threshold P hzero hmono _ hp k,
    ((List.mergeSort_perm xs cmp).filter (fun x => decide (P x))).length_eq]
  have hc := List.Nodup.card_eq_countP (P := fun i => P (g i)) s.nodup_toList
  rw [Finset.toList_toFinset, List.countP_eq_length_filter] at hc
  rw [hc, show xs = s.toList.map g from rfl, List.filter_map, List.length_map]
  rfl

/-- Sorting the representative cycle lengths, with the specified zero
padding, gives exactly the ranks recovered from the letter counts. -/
theorem histogramRanks_perm (n : ℕ) (π : S (n+1)) :
    histogramRanks n (cycleProfile π) = rankedCycles n π := by
  have hg (i : Fin (n+1)) (_ : i ∈ firstLetters π) : cycleLength π i ≤ n+1 := by
    unfold cycleLength
    simpa only [Fintype.card_fin] using
      Finset.card_le_univ (Finset.univ.filter (π.SameCycle i))
  funext k
  have he (a : ℝ) (ha : 0 < a) :
      k+1 ≤ thresholdCount n (cycleProfile π) a ↔ a ≤ rankedCycles n π k := by
    rw [cycleProfile_firstLetters, thresholdCount_eq _ _ hg ha]
    exact mergeSort_threshold (firstLetters π) (cycleLength π)
      (fun i => a ≤ (i : ℝ) / (n+1)) (by simpa using ha)
      (fun {x y} h hh => hh.trans (div_le_div_of_nonneg_right
        (by exact_mod_cast h) (by positivity))) k
  have hn : 0 ≤ rankedCycles n π k := by unfold rankedCycles; positivity
  apply IsGreatest.csSup_eq
  constructor
  · rcases hn.eq_or_lt with h | h
    · exact Or.inl h.symm
    · exact Or.inr ⟨h, (he _ h).mpr le_rfl⟩
  · rintro a (rfl | ⟨ha, hc⟩)
    · exact hn
    · exact (he a ha).mp hc

/-- The finite identity has no assumption on a limiting cycle law. -/
theorem uniformRankedTest_eq_grid (f : BoundedContinuousFunction (ℕ → ℝ) ℝ) (n : ℕ) :
    uniformRankedTest f n = gridRankedTest f n := by
  have h := cutProfile_law (n+1) (fun p => f (histogramRanks n p))
  simp only [histogramRanks_grid, profileMean, histogramRanks_perm] at h
  unfold gridRankedTest uniformRankedTest
  rw [h, Finset.sum_div]
  simp [Fintype.card_perm, div_eq_mul_inv, mul_comm]

/-- The second cycle limit for the word, conditional only on its convergence
in total variation. The target uses the posted infinite product integral. -/
theorem ranked_cycles_of_wordTV (h : Tendsto wordTV atTop (𝓝 0))
    (f : BoundedContinuousFunction (ℕ → ℝ) ℝ) :
    Tendsto (fun n : ℕ => ∑ π : S (n+1), wordMass (n+1) π * f (rankedCycles n π))
      atTop (𝓝 (∫ u, f (rankedSticks u) ∂(Measure.infinitePi (fun _ : ℕ => unitUniform)))) :=
  ranked_cycles_of_finite_coupling h f (uniformRankedTest_eq_grid f)

/-- The two remaining symmetric-group estimates suffice for both numbered
cycle conjectures. This endpoint covers the ranked list. -/
theorem ranked_cycles_of_character_growth_and_zeta (A B : ℝ)
    (hchar : ∀ᶠ n : ℕ in atTop, ∀ (i : NonlinearChar n) (g : S n),
      ‖(nonlinearRep n i).character g‖ ≤ (Module.finrank ℂ (nonlinearRep n i) : ℝ) ^
        ((Real.log (cycleCount g) + A) / Real.log n))
    (hzeta : ∀ᶠ n : ℕ in atTop,
      (∑ i : NonlinearChar n, (Module.finrank ℂ (nonlinearRep n i) : ℝ)⁻¹) ≤ B / n)
    (f : BoundedContinuousFunction (ℕ → ℝ) ℝ) :
    Tendsto (fun n : ℕ => ∑ π : S (n+1), wordMass (n+1) π * f (rankedCycles n π))
      atTop (𝓝 (∫ u, f (rankedSticks u) ∂(Measure.infinitePi (fun _ : ℕ => unitUniform)))) :=
  ranked_cycles_of_wordTV (tendsto_wordTV_of_class_mixing
    (typicalClassMixing_of_character_growth_and_zeta A B hchar hzeta)) f

end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordDerangementTerm.lean =====
section
/-! The exact norm of the leading mode in Féray's word, with the
derangement probability controlled by the alternating-series remainder. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}

open NormedSpace

private theorem profile_zero_iff (π : S n) :
    cycleProfile π 1 = 0 ↔ π ∈ derangements (Fin n) := by
  simp [cycleProfile, cycleLength_one_iff, derangements]

/-- Since the fixed-point count is a nonnegative integer of mean one, its
centered absolute first moment is twice the probability of a derangement. -/
theorem sum_abs_fixedExcess (hn : 1 ≤ n) :
    (∑ π : S n, |fixedExcess π|) = 2 * (numDerangements n : ℝ) := by
  have h (π : S n) :
      |fixedExcess π| = fixedExcess π + if π ∈ derangements (Fin n) then (2 : ℝ) else 0 := by
    simp only [← profile_zero_iff]
    unfold fixedExcess
    by_cases he : cycleProfile π 1 = 0
    · norm_num [he]
    · have hp : (1 : ℝ) ≤ cycleProfile π 1 := by exact_mod_cast (Nat.pos_of_ne_zero he)
      rw [if_neg he, add_zero, abs_of_nonneg (sub_nonneg.mpr hp)]
  simp_rw [h]
  rw [Finset.sum_add_distrib, sum_fixedExcess hn, zero_add, ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul, ← Fintype.card_subtype, mul_comm]
  exact congrArg (fun m : ℕ => (2 : ℝ) * m) card_derangements_fin_eq_numDerangements

private theorem derangement_series (n : ℕ) :
    (numDerangements n : ℝ) / n.factorial =
      ∑ j ∈ Finset.range (n+1), (-1 : ℝ) ^ j * (j.factorial : ℝ)⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : (numDerangements (n+1) : ℝ) =
        ((n : ℝ)+1) * numDerangements n - (-1 : ℝ)^n := by
      exact_mod_cast numDerangements_succ n
    rw [Finset.sum_range_succ, ← ih, h, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, pow_succ]
    have h₁ : (n.factorial : ℝ) ≠ 0 := by positivity
    have h₂ : (n : ℝ)+1 ≠ 0 := by positivity
    field_simp
    ring

theorem derangement_probability_error (n : ℕ) :
    |(numDerangements n : ℝ) / n.factorial - Real.exp (-1)| ≤ 1 / ((n+1).factorial : ℝ) := by
  let f := fun i : ℕ => (i.factorial : ℝ)⁻¹
  have ha : Antitone f := by
    intro i j h
    exact (inv_le_inv₀ (by positivity : (0 : ℝ) < j.factorial)
      (by positivity : (0 : ℝ) < i.factorial)).mpr (by exact_mod_cast Nat.factorial_le h)
  have hs : Summable f := by simpa [f] using Real.summable_pow_div_factorial 1
  have he : ∑' i, (-1 : ℝ) ^ i * f i = Real.exp (-1) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa only [f, div_eq_mul_inv] using (expSeries_div_hasSum_exp (-1 : ℝ)).tsum_eq
  rw [abs_sub_comm, derangement_series, ← he, one_div]
  exact alternating_series_error_bound f ha hs (n+1)

/-- The exact finite first-order correction to the uniform mass. -/
def standardAtom (π : S n) : ℝ :=
  fixedExcess π / (n.factorial : ℝ) / ((n : ℝ)-1)

theorem standardAtom_variation (hn : 2 ≤ n) :
    (∑ π : S n, |standardAtom π|) / 2 =
      (numDerangements n : ℝ) / n.factorial / ((n : ℝ)-1) := by
  have hp : (0 : ℝ) < (n : ℝ)-1 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  simp only [standardAtom, abs_div, abs_of_pos hp, Nat.abs_cast]
  rw [← Finset.sum_div, ← Finset.sum_div, sum_abs_fixedExcess (by omega)]
  ring

theorem standardAtom_variation_error (hn : 2 ≤ n) :
    |(∑ π : S n, |standardAtom π|) / 2 - Real.exp (-1) / ((n : ℝ)-1)| ≤
      1 / (n : ℝ)^2 := by
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hp : (1 : ℝ) ≤ (n : ℝ)-1 := by linarith
  have hle : (n : ℝ)^2 ≤ (n+1).factorial := by
    have ht : n^2 ≤ (n+1).factorial := by
      rw [sq, Nat.factorial_succ]
      exact Nat.mul_le_mul (Nat.le_succ _) (Nat.self_le_factorial _)
    exact_mod_cast ht
  rw [standardAtom_variation hn, ← sub_div, abs_div, abs_of_pos (by linarith : (0 : ℝ) < n-1)]
  exact (div_le_self (abs_nonneg _) hp).trans ((derangement_probability_error n).trans
    (one_div_le_one_div_of_le (by positivity) hle))

end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordSharpLeading.lean =====
section
/-! Leading term in the variation of Féray's word. Only the uniform
quadratic bound on the remaining mass is a hypothesis in the final transfer. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}

/-- The remaining signed measure, in mass rather than density coordinates. -/
def residualAtom (π : S n) : ℝ :=
  wordMass n π - 1 / (Fintype.card (S n) : ℝ) - standardAtom π

def residualNorm (n : ℕ) : ℝ := ∑ π : S n, |residualAtom π|

theorem sum_residualAtom (hn : 1 ≤ n) : (∑ π : S n, residualAtom π) = 0 := by
  unfold residualAtom standardAtom
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, sum_wordMass,
    ← Finset.sum_div, ← Finset.sum_div, ← Finset.sum_div, sum_fixedExcess hn]
  simp [Fintype.card_ne_zero]

theorem residualAtom_fixedExcess (hn : 3 ≤ n) :
    (∑ π : S n, residualAtom π * fixedExcess π) = 0 := by
  have he : (∑ π : S n, standardAtom π * fixedExcess π) = 1 / ((n : ℝ)-1) := by
    simp only [standardAtom, div_mul_eq_mul_div, ← sq]
    rw [← Finset.sum_div, ← Finset.sum_div, sum_fixedExcess_sq (by omega),
      div_self (by positivity)]
  simp only [residualAtom, sub_mul, Finset.sum_sub_distrib]
  rw [wordMass_fixedExcess hn, he, ← Finset.mul_sum, sum_fixedExcess (by omega)]
  ring

theorem residualAtom_signReal (hn : 3 ≤ n) :
    (∑ π : S n, residualAtom π * signReal π) = 0 := by
  have ht : (∑ π : S n, standardAtom π * signReal π) = 0 := by
    simp only [standardAtom, div_mul_eq_mul_div, mul_comm (fixedExcess _) (signReal _)]
    rw [← Finset.sum_div, ← Finset.sum_div, sum_signReal_fixedExcess hn, zero_div, zero_div]
  simp only [residualAtom, sub_mul, Finset.sum_sub_distrib]
  rw [wordMass_signReal (by omega), ht, ← Finset.mul_sum, sum_signReal (by omega)]
  ring

theorem residualAtom_signed_fixedExcess (hn : 5 ≤ n) :
    (∑ π : S n, residualAtom π * (signReal π * fixedExcess π)) = 0 := by
  have ht : (∑ π : S n, standardAtom π * (signReal π * fixedExcess π)) = 0 := by
    simp only [standardAtom, div_mul_eq_mul_div, mul_left_comm (fixedExcess _) (signReal _)]
    rw [← Finset.sum_div, ← Finset.sum_div, sum_signReal_fixedExcess_sq hn, zero_div, zero_div]
  simp only [residualAtom, sub_mul, Finset.sum_sub_distrib]
  rw [wordMass_signed_fixedExcess hn, ht, ← Finset.mul_sum,
    sum_signReal_fixedExcess (by omega)]
  ring

/-- Exact comparison before replacing the derangement probability by its limit. -/
theorem wordTV_derangement_error (hn : 2 ≤ n) :
    |wordTV n - (numDerangements n : ℝ) / n.factorial / ((n : ℝ)-1)| ≤ residualNorm n / 2 := by
  rw [← standardAtom_variation hn, wordTV, ← sub_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2),
    ← Finset.sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun π _ => abs_abs_sub_abs_le_abs_sub _ _)

/-- The standard term costs at most an extra inverse square. -/
theorem wordTV_leading_error (hn : 2 ≤ n) :
    |wordTV n - Real.exp (-1) / ((n : ℝ)-1)| ≤ residualNorm n / 2 + 1 / (n : ℝ)^2 := by
  have h := standardAtom_variation_error hn
  rw [standardAtom_variation hn] at h
  exact (abs_sub_le _ _ _).trans (add_le_add (wordTV_derangement_error hn) h)

/-- The exact posted conclusion, conditional on the analytic remainder estimate.
The estimate controls all output masses together, not their signed sum. -/
theorem sharp_rate_of_residual (K : ℝ) (hK : 0 ≤ K)
    (h : ∀ᶠ n : ℕ in Filter.atTop, residualNorm n ≤ K / (n : ℝ)^2) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ 2 ≤ N ∧ ∀ n ≥ N,
      |wordTV n - Real.exp (-1) / ((n : ℝ)-1)| ≤ C / (n : ℝ)^2 := by
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 h
  refine ⟨K/2+1, max N 2, by positivity, le_max_right _ _, fun n hn => ?_⟩
  obtain ⟨ha, hb⟩ := max_le_iff.mp hn
  apply (wordTV_leading_error hb).trans
  calc
    _ ≤ K / (n : ℝ)^2 / 2 + 1 / (n : ℝ)^2 := by gcongr; exact hN n ha
    _ = _ := by ring

end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordTruncatedLaw.lean =====
section
/-! Remove the exceptional representatives in total variation before
applying the character bound. The normalization keeps the original group
order, so no lower bound for the number of typical classes is needed. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}

def exceptional (n : ℕ) : Finset (S n) :=
  Finset.univ.filter fun c => 4 * Real.logb 2 n < (cycleCount c : ℝ)

def typical (n : ℕ) : Finset (S n) := Finset.univ \ exceptional n

def centeredProduct (c z : S n) : ℝ :=
  classProductAtom (ConjClasses.mk (c^2)) (ConjClasses.mk c) z - parityAtom c z

def partialAverage (s : Finset (S n)) (z : S n) : ℝ :=
  (∑ c ∈ s, centeredProduct c z) / (Fintype.card (S n) : ℝ)

def typicalResidual (z : S n) : ℝ := partialAverage (typical n) z - standardAtom z

theorem residual_split (z : S n) :
    residualAtom z = typicalResidual z + partialAverage (exceptional n) z := by
  have h : partialAverage (typical n) z + partialAverage (exceptional n) z =
      wordMass n z - 1 / (Fintype.card (S n) : ℝ) := by
    have hp := parity_representative_mixture z
    rw [Nat.card_eq_fintype_card] at hp
    unfold partialAverage typical
    rw [← add_div, Finset.sum_sdiff (Finset.subset_univ _), mass_eq_average]
    unfold centeredProduct averageAtom
    rw [Finset.sum_sub_distrib, sub_div, hp]
  rw [residualAtom, typicalResidual, ← h]
  ring

theorem typicalResidual_conj (t z : S n) :
    typicalResidual (t * z * t⁻¹) = typicalResidual z := by
  have hsg : (t * z * t⁻¹).sign = z.sign := by
    rw [map_mul, map_mul, map_inv, mul_comm t.sign, mul_inv_cancel_right]
  simp only [typicalResidual, partialAverage, centeredProduct, classProduct_conj, parityAtom,
    hsg, standardAtom, fixedExcess_conj]

theorem partialAverage_norm (s : Finset (S n)) :
    (∑ z, |partialAverage s z|) ≤ 2 * s.card / (Fintype.card (S n) : ℝ) := by
  simp only [partialAverage, abs_div, Nat.abs_cast, ← Finset.sum_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine (Finset.sum_le_sum fun z _ => Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_comm]
  have he (c : S n) : (∑ z, |centeredProduct c z|) ≤ 2 := by
    have h := atomTV_le_one
      (p := classProductAtom (ConjClasses.mk (c^2)) (ConjClasses.mk c))
      (q := parityAtom c) ⟨classProductAtom_nonneg _ _, sum_classProductAtom _ _⟩
      ⟨parityAtom_nonneg c, sum_parityAtom c⟩
    unfold atomTV at h
    unfold centeredProduct
    linarith
  exact (Finset.sum_le_sum (fun c _ => he c)).trans_eq (by simp [mul_comm])

theorem exceptional_norm (hn : 1 ≤ n) :
    (∑ z, |partialAverage (exceptional n) z|) ≤ 4 / (n : ℝ)^3 := by
  have hs : exceptional n = Finset.univ.filter
      (fun c : S n => n^4 < 2 ^ cycleCount c) :=
    Finset.filter_congr fun c _ => logCutoff_iff hn (cycleCount c)
  have hcount : (n : ℝ)^4 * (exceptional n).card ≤ ((n : ℝ)+1) * (n.factorial : ℝ) := by
    rw [hs]
    exact_mod_cast exceptional_count_le n
  apply (partialAverage_norm _).trans
  rw [Fintype.card_perm, Fintype.card_fin]
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < n)
  nlinarith [mul_le_mul_of_nonneg_right hn' (Nat.cast_nonneg (α := ℝ) n.factorial)]

theorem residualNorm_split (hn : 1 ≤ n) :
    residualNorm n ≤ (∑ z : S n, |typicalResidual z|) + 4 / (n : ℝ)^3 := by
  unfold residualNorm
  simp_rw [residual_split]
  exact (Finset.sum_le_sum (fun _ _ => abs_add_le _ _)).trans
    (by rw [Finset.sum_add_distrib]; exact add_le_add le_rfl (exceptional_norm hn))

end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordTruncatedSpectrum.lean =====
section
/-! The truncated discrepancy is controlled by its character moments.
Only the first pair of characters needs a correction for truncation. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}

def characterMoment (f : S n → ℝ) (i : IrredChar (S n)) : ℂ :=
  ∑ z, (f z : ℂ) * i.val z

theorem typicalResidual_norm_le (n : ℕ) :
    (∑ z : S n, |typicalResidual z|) ≤
      ∑ i : IrredChar (S n), ‖characterMoment typicalResidual i‖ := by
  let f : S n → ℝ := typicalResidual
  have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (S n))
    (fun _ => (1 : ℝ)) (fun z => |f z|)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    sq_abs] at h
  have he := central_energy_le f typicalResidual_conj (same_inverse f typicalResidual_conj)
  exact le_of_sq_le_sq (h.trans (he.trans
    (Finset.sum_sq_le_sq_sum_of_nonneg (fun _ _ => norm_nonneg _))))
    (Finset.sum_nonneg fun _ _ => norm_nonneg _)

theorem characterMoment_partialAverage (s : Finset (S n)) (i : IrredChar (S n)) :
    characterMoment (partialAverage s) i =
      (∑ c ∈ s, characterMoment (centeredProduct c) i) / (Fintype.card (S n) : ℂ) := by
  simp only [characterMoment, partialAverage, Complex.ofReal_div, Complex.ofReal_sum,
    Complex.ofReal_natCast, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem centeredProduct_moment_zero (c : S n) (i : IrredChar (S n))
    (hi : ¬ 1 < Module.finrank ℂ i.rep) : characterMoment (centeredProduct c) i = 0 := by
  let _ : Nontrivial i.rep := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (S n))
    (Representation.asModule i.rep.ρ)
  have hd : Module.finrank ℂ i.rep = 1 := Nat.le_antisymm (not_lt.mp hi) Module.finrank_pos
  simp only [characterMoment, centeredProduct, Complex.ofReal_sub, ← i.character]
  exact linearCharacter_centered i.rep hd c

theorem centeredProduct_moment_norm (c : S n) (i : IrredChar (S n))
    (hi : 1 < Module.finrank ℂ i.rep) :
    ‖characterMoment (centeredProduct c) i‖ =
      ‖i.val (c^2)‖ * ‖i.val c‖ / Module.finrank ℂ i.rep := by
  have h := centeredClassProduct_character i.rep.ρ c hi
  have hc : Representation.character i.rep.ρ = i.val := i.character
  simp only [hc] at h
  simp only [characterMoment, centeredProduct, Complex.ofReal_sub, h, norm_div,
    norm_mul, Complex.norm_natCast]

def firstMatch (i : IrredChar (S n)) : Prop :=
  ∃ b : Bool, ∀ π : S n, i.val π = (((if b then signReal π else 1) * fixedExcess π : ℝ) : ℂ)

theorem firstMatch_count (n : ℕ) :
    (Finset.univ.filter (fun i : IrredChar (S n) => firstMatch i)).card ≤ 2 := by
  simpa [firstMatch] using character_formula_count (fun (b : Bool) (π : S n) =>
    (((if b then signReal π else 1) * fixedExcess π : ℝ) : ℂ))

theorem moment_standardAtom_zero (hn : 2 ≤ n) (i : IrredChar (S n)) (hi : ¬ firstMatch i) :
    characterMoment standardAtom i = 0 := by
  obtain ⟨j, hj⟩ := repr_fixedExcess hn
  have hij : i ≠ j := by
    rintro rfl
    exact hi ⟨false, by simpa using (fun π => (hj π).symm)⟩
  have hz := char_pairing i j
  rw [if_neg hij] at hz
  have hp : (Nat.card (S n) : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have hs := (mul_eq_zero.mp hz).resolve_left (inv_ne_zero hp)
  simp_rw [← hj, fixedExcess_inv] at hs
  simp only [characterMoment, standardAtom, Complex.ofReal_div, div_mul_eq_mul_div,
    ← Finset.sum_div, mul_comm (i.val _) _] at hs ⊢
  rw [hs, zero_div, zero_div]

theorem typicalResidual_moment (hn : 2 ≤ n) (i : IrredChar (S n)) (hi : ¬ firstMatch i) :
    characterMoment typicalResidual i =
      (∑ c ∈ typical n, characterMoment (centeredProduct c) i) / (Fintype.card (S n) : ℂ) := by
  rw [← characterMoment_partialAverage]
  have h := moment_standardAtom_zero hn i hi
  unfold characterMoment at *
  simp only [typicalResidual, Complex.ofReal_sub, sub_mul, Finset.sum_sub_distrib, h, sub_zero]

end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordLowModes.lean =====
section
/-! Finite estimates for all characters removed before applying the
restricted reciprocal-dimension estimate. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}

private theorem fixedExcess_bound (hn : 1 ≤ n) (g : S n) : |fixedExcess g| ≤ n := by
  have he : cycleProfile g 1 ≤ n := by
    unfold cycleProfile
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    exact (Finset.card_filter_le _ _).trans (by simp)
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have he' : (cycleProfile g 1 : ℝ) ≤ n := by exact_mod_cast he
  rw [fixedExcess, abs_le]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) (cycleProfile g 1)]

theorem firstMatch_moment (hn : 5 ≤ n) {i : IrredChar (S n)} (hi : firstMatch i) :
    ‖characterMoment typicalResidual i‖ ≤ 4 / (n : ℝ)^2 := by
  obtain ⟨b, hb⟩ := hi
  have h₀ : characterMoment residualAtom i = 0 := by
    unfold characterMoment
    simp_rw [hb, ← Complex.ofReal_mul, ← Complex.ofReal_sum]
    cases b
    · simp [residualAtom_fixedExcess (by omega : 3 ≤ n)]
    · simp [residualAtom_signed_fixedExcess hn]
  have hi' (π : S n) : ‖i.val π‖ ≤ n := by
    rw [hb, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    have he : |if b then signReal π else (1 : ℝ)| = 1 := by split <;> simp [abs_signReal]
    rw [he, one_mul]
    exact fixedExcess_bound (by omega) π
  have hs : characterMoment typicalResidual i +
      characterMoment (partialAverage (exceptional n)) i = 0 := by
    rw [← h₀]
    simp only [characterMoment, residual_split, Complex.ofReal_add, add_mul, Finset.sum_add_distrib]
  rw [eq_neg_of_add_eq_zero_left hs, norm_neg]
  let r : S n → ℝ := partialAverage (exceptional n)
  calc
    _ ≤ ∑ π, ‖(r π : ℂ) * i.val π‖ := norm_sum_le _ _
    _ ≤ ∑ π, |r π| * (n : ℝ) := by
      refine Finset.sum_le_sum fun π _ => ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hi' π) (abs_nonneg _)
    _ = (∑ π, |r π|) * n := (Finset.sum_mul _ _ _).symm
    _ ≤ 4 / (n : ℝ)^3 * n := mul_le_mul_of_nonneg_right
      (exceptional_norm (by omega)) (Nat.cast_nonneg _)
    _ = _ := by
      have h : (n : ℝ) ≠ 0 := by positivity
      field_simp

theorem linear_moment_zero (hn : 2 ≤ n) {i : IrredChar (S n)} (hi : ¬ firstMatch i)
    (hd : ¬ 1 < Module.finrank ℂ i.rep) : characterMoment typicalResidual i = 0 := by
  rw [typicalResidual_moment hn i hi]
  simp [centeredProduct_moment_zero _ i hd]

theorem moment_norm_le_average (hn : 2 ≤ n) {i : IrredChar (S n)} (hi : ¬ firstMatch i)
    (hd : 1 < Module.finrank ℂ i.rep) :
    ‖characterMoment typicalResidual i‖ ≤
      (∑ c ∈ typical n, ‖i.val (c^2)‖ * ‖i.val c‖ / (Module.finrank ℂ i.rep : ℝ)) /
        (Fintype.card (S n) : ℝ) := by
  rw [typicalResidual_moment hn i hi, norm_div, Complex.norm_natCast]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  exact (norm_sum_le _ _).trans_eq
    (Finset.sum_congr rfl fun c _ => centeredProduct_moment_norm c i hd)

theorem quadratic_moment_le (hn : 6 ≤ n) {i : IrredChar (S n)} (hi : ¬ firstMatch i)
    (hd : 1 < Module.finrank ℂ i.rep) (hq : quadraticMatch i) :
    ‖characterMoment typicalResidual i‖ ≤ (4 * 20^4 : ℝ) / (n : ℝ)^2 := by
  apply (moment_norm_le_average (by omega) hi hd).trans
  rw [← Finset.sum_div, div_right_comm]
  have h : (∑ c ∈ typical n, ‖i.val (c^2)‖ * ‖i.val c‖) /
      (Fintype.card (S n) : ℝ) ≤ (20 : ℝ)^4 :=
    (div_le_div_of_nonneg_right (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ _) (by intros; positivity)) (by positivity)).trans (quadraticMatch_mean hq)
  calc
    _ ≤ (20 : ℝ)^4 / ((n : ℝ)^2 / 4) :=
      div_le_div₀ (by positivity) h (by positivity) (quadraticMatch_dim hn hq)
    _ = _ := by ring

end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordHigherModes.lean =====
section
/-! A fixed exponent suffices after removing the first and second ranks.
On typical representatives one sixth for each character leaves two thirds
of the reciprocal dimension after taking the product. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}

/-- The remaining characters are specified by their functions. No partition
classification is built into the Lean index. -/
def higherMode (i : IrredChar (S n)) : Prop :=
  1 < Module.finrank ℂ i.rep ∧ ¬ firstMatch i ∧ ¬ quadraticMatch i

def higherWeight (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : IrredChar (S n) => higherMode i),
    (Module.finrank ℂ i.rep : ℝ) ^ (-(2/3) : ℝ)

/-- Only the two classes in a typical conditional product are tested. -/
def sixthBound (n : ℕ) : Prop :=
  ∀ i : IrredChar (S n), higherMode i → ∀ c ∈ typical n,
    ‖i.val (c^2)‖ ≤ (Module.finrank ℂ i.rep : ℝ) ^ (1/6 : ℝ) ∧
    ‖i.val c‖ ≤ (Module.finrank ℂ i.rep : ℝ) ^ (1/6 : ℝ)

private theorem product_sixth_bound {a b d : ℝ} (hd : 0 < d)
    (hb₀ : 0 ≤ b)
    (ha : a ≤ d ^ (1/6 : ℝ)) (hb : b ≤ d ^ (1/6 : ℝ)) :
    a * b / d ≤ d ^ (-(2/3) : ℝ) := by
  have h := mul_le_mul ha hb hb₀ (Real.rpow_nonneg hd.le _)
  apply (div_le_div_of_nonneg_right h hd.le).trans_eq
  rw [← Real.rpow_add hd, ← Real.rpow_sub_one hd.ne']
  congr 1
  norm_num

theorem higher_moment_le_of_sixth (hn : 2 ≤ n) {i : IrredChar (S n)}
    (hi : higherMode i) (h : ∀ c ∈ typical n,
      ‖i.val (c^2)‖ ≤ (Module.finrank ℂ i.rep : ℝ) ^ (1/6 : ℝ) ∧
      ‖i.val c‖ ≤ (Module.finrank ℂ i.rep : ℝ) ^ (1/6 : ℝ)) :
    ‖characterMoment typicalResidual i‖ ≤
      (Module.finrank ℂ i.rep : ℝ) ^ (-(2/3) : ℝ) := by
  apply (moment_norm_le_average hn hi.2.1 hi.1).trans
  let d := (Module.finrank ℂ i.rep : ℝ)
  have hd : 0 < d := by
    have h₁ := hi.1
    unfold d
    positivity
  have hcard : ((typical n).card : ℝ) ≤ Fintype.card (S n) := by
    exact_mod_cast (Finset.card_le_univ (typical n))
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < Fintype.card (S n))).mpr
  calc
    _ ≤ ∑ _ ∈ typical n, d ^ (-(2/3) : ℝ) := by
      apply Finset.sum_le_sum
      intro c hc
      obtain ⟨ha, hb⟩ := h c hc
      exact product_sixth_bound hd (norm_nonneg _) ha hb
    _ = d ^ (-(2/3) : ℝ) * (typical n).card := by simp [mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hcard (Real.rpow_nonneg hd.le _)

theorem higher_moment_le (hn : 2 ≤ n) (h : sixthBound n) {i : IrredChar (S n)}
    (hi : higherMode i) :
    ‖characterMoment typicalResidual i‖ ≤
      (Module.finrank ℂ i.rep : ℝ) ^ (-(2/3) : ℝ) :=
  higher_moment_le_of_sixth hn hi (h i hi)

/-- On higher modes alone, the same published growth hypothesis as in the
mixing reduction eventually supplies the fixed one-sixth exponent. -/
theorem eventually_sixthBound (A : ℝ)
    (hchar : ∀ᶠ n : ℕ in atTop, ∀ i : IrredChar (S n), higherMode i → ∀ g : S n,
      ‖i.val g‖ ≤ (Module.finrank ℂ i.rep : ℝ) ^
        ((Real.log (cycleCount g) + A) / Real.log n)) :
    ∀ᶠ n : ℕ in atTop, sixthBound n := by
  let K : ℝ := 8 / Real.log 2
  have hK : 0 < K := by dsimp [K]; positivity
  filter_upwards [hchar, eventually_loglog_ratio_le (Real.log K + A) (b := 1/6) (by norm_num),
    eventually_ge_atTop 2] with n hc hratio hn
  have hn' : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
  have hl := Real.log_pos hn'
  intro i hi c htyp
  have hd : (1 : ℝ) ≤ Module.finrank ℂ i.rep := by exact_mod_cast hi.1.le
  have hbound (g : S n) (hg : (cycleCount g : ℝ) ≤ 8 * Real.logb 2 n) :
      ‖i.val g‖ ≤ (Module.finrank ℂ i.rep : ℝ) ^ (1/6 : ℝ) := by
    have he : 8 * Real.logb 2 n = K * Real.log n := by rw [Real.logb]; dsimp [K]; ring
    have : Nonempty (Quotient (Equiv.Perm.SameCycle.setoid g)) := ⟨Quotient.mk _ ⟨0, by omega⟩⟩
    have hcnt : 0 < cycleCount g := Nat.card_pos
    have hg' := Real.log_le_log (by exact_mod_cast hcnt : (0 : ℝ) < cycleCount g)
      (hg.trans_eq he)
    rw [Real.log_mul hK.ne' hl.ne'] at hg'
    apply (hc i hi g).trans
    apply Real.rpow_le_rpow_of_exponent_le hd
    apply le_trans _ hratio
    apply div_le_div_of_nonneg_right _ hl.le
    linarith
  have he : (cycleCount c : ℝ) ≤ 4 * Real.logb 2 n := by
    simpa [typical, exceptional] using htyp
  have hs : (cycleCount (c ^ 2) : ℝ) ≤ 2 * cycleCount c := by exact_mod_cast cycleCount_square_le c
  constructor <;> apply hbound <;> linarith [Nat.cast_nonneg (α := ℝ) (cycleCount c)]

end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordResidualBound.lean =====
section
/-! Sum the distinct low modes and the remaining dimension weights, then
put back the exceptional representatives. All bounds in this module are
finite and refer to the original word distribution. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}

private theorem bound_by_modes (hn : 6 ≤ n) (i : IrredChar (S n)) :
    ‖characterMoment typicalResidual i‖ ≤
      (if firstMatch i then 4 / (n : ℝ)^2 else 0) +
      (if quadraticMatch i then 4 * 20^4 / (n : ℝ)^2 else 0) +
      (if higherMode i then ‖characterMoment typicalResidual i‖ else 0) := by
  have ha : 0 ≤ (if firstMatch i then 4 / (n : ℝ)^2 else 0) := by split <;> positivity
  have hb : 0 ≤ (if quadraticMatch i then 4 * 20^4 / (n : ℝ)^2 else 0) := by
    split <;> positivity
  have hc : 0 ≤ (if higherMode i then ‖characterMoment typicalResidual i‖
      else 0) := by split <;> positivity
  by_cases hf : firstMatch i
  · apply le_add_of_le_of_nonneg _ hc
    apply le_add_of_le_of_nonneg _ hb
    rw [if_pos hf]
    exact firstMatch_moment (by omega) hf
  by_cases hd : 1 < Module.finrank ℂ i.rep
  · by_cases hq : quadraticMatch i
    · apply le_add_of_le_of_nonneg _ hc
      apply le_add_of_nonneg_of_le ha
      rw [if_pos hq]
      exact quadratic_moment_le hn hf hd hq
    · have hi : higherMode i := ⟨hd, hf, hq⟩
      apply le_add_of_nonneg_of_le (add_nonneg ha hb)
      rw [if_pos hi]
  · exact (show ‖characterMoment typicalResidual i‖ = 0 by
      rw [linear_moment_zero (by omega) hf hd, norm_zero]).le.trans (add_nonneg (add_nonneg ha hb) hc)

theorem typical_norm_by_higher_sum (hn : 6 ≤ n) :
    (∑ z : S n, |typicalResidual z|) ≤ (8 + 16 * 20^4) / (n : ℝ)^2 +
      ∑ i ∈ Finset.univ.filter (fun i : IrredChar (S n) => higherMode i),
        ‖characterMoment typicalResidual i‖ := by
  apply (typicalResidual_norm_le n).trans
  apply (Finset.sum_le_sum (fun i _ => bound_by_modes hn i)).trans
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_filter,
    ← Finset.sum_filter, ← Finset.sum_filter]
  apply add_le_add _ le_rfl
  rw [Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have ha : ((Finset.univ.filter (fun i : IrredChar (S n) => firstMatch i)).card : ℝ) ≤ 2 :=
    by exact_mod_cast firstMatch_count n
  have hb : ((Finset.univ.filter (fun i : IrredChar (S n) => quadraticMatch i)).card : ℝ) ≤ 4 :=
    by exact_mod_cast quadraticMatch_count n
  exact (add_le_add (mul_le_mul_of_nonneg_right ha (by positivity))
    (mul_le_mul_of_nonneg_right hb (by positivity))).trans_eq (by ring)

theorem typical_norm_bound (hn : 6 ≤ n) (h : sixthBound n) :
    (∑ z : S n, |typicalResidual z|) ≤ (8 + 16 * 20^4) / (n : ℝ)^2 + higherWeight n := by
  apply (typical_norm_by_higher_sum hn).trans
  apply add_le_add le_rfl
  exact Finset.sum_le_sum fun _ hi => higher_moment_le (by omega) h (Finset.mem_filter.mp hi).2

/-- The last summand is the reciprocal dimension sum at the fixed exponent
two thirds, restricted by the explicit exceptional character functions. -/
theorem residualNorm_bound (hn : 6 ≤ n) (h : sixthBound n) :
    residualNorm n ≤ (12 + 16 * 20^4) / (n : ℝ)^2 + higherWeight n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have he : 4 / (n : ℝ)^3 ≤ 4 / (n : ℝ)^2 :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ hn' (by decide))
  exact (residualNorm_split (by omega)).trans
    ((add_le_add (typical_norm_bound hn h) he).trans_eq (by ring))

theorem residualNorm_bound_of_weight (hn : 6 ≤ n) (h : sixthBound n) (B : ℝ)
    (hz : higherWeight n ≤ B / (n : ℝ)^2) :
    residualNorm n ≤ (12 + 16 * 20^4 + B) / (n : ℝ)^2 := by
  rw [add_div]
  exact (residualNorm_bound hn h).trans (add_le_add le_rfl hz)

end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordSharpEstimates.lean =====
section
/-! Two representation-theoretic hypotheses for all four posted
conclusions on Féray's word. Neither estimate is postulated as an axiom. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}

open MeasureTheory
open scoped Topology

/-- Ordinary character growth restricted to the remaining modes. -/
def HigherCharacterGrowth (A : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ i : IrredChar (S n), higherMode i → ∀ g : S n,
    ‖i.val g‖ ≤ (Module.finrank ℂ i.rep : ℝ) ^
      ((Real.log (cycleCount g) + A) / Real.log n)

/-- The restricted Witten sum at exponent two thirds, counting both
members of every transposed pair when they are distinct. -/
def HigherDimensionEstimate (B : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, higherWeight n ≤ B / (n : ℝ)^2

variable {A B : ℝ}

theorem residual_of_higher_estimates (hg : HigherCharacterGrowth A)
    (hz : HigherDimensionEstimate B) :
    ∀ᶠ n : ℕ in atTop, residualNorm n ≤ (12 + 16 * 20^4 + max 0 B) / (n : ℝ)^2 := by
  filter_upwards [eventually_sixthBound A hg, hz, eventually_ge_atTop 6] with n h₁ h₂ hn
  exact residualNorm_bound_of_weight hn h₁ _
    (h₂.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)))

/-- The quadratic-remainder conclusion of the posted sharp-rate statement. -/
theorem sharp_rate_of_higher_estimates (hg : HigherCharacterGrowth A)
    (hz : HigherDimensionEstimate B) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ 2 ≤ N ∧ ∀ n ≥ N,
      |wordTV n - Real.exp (-1) / ((n : ℝ)-1)| ≤ C / (n : ℝ)^2 :=
  sharp_rate_of_residual _ (by positivity) (residual_of_higher_estimates hg hz)

theorem wordTV_of_sharp_estimate
    (hs : ∃ (C : ℝ) (N : ℕ), 0 < C ∧ 2 ≤ N ∧ ∀ n ≥ N,
      |wordTV n - Real.exp (-1) / ((n : ℝ)-1)| ≤ C / (n : ℝ)^2) : Tendsto wordTV atTop (𝓝 0) := by
  obtain ⟨C, N, _, _, h⟩ := hs
  have ht : Tendsto (fun n : ℕ => (n : ℝ) - 1) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (b+1)]
      with n hn using le_sub_iff_add_le.mpr hn
  have hq : Tendsto (fun n : ℕ => (n : ℝ)^2) atTop atTop := by
    apply tendsto_atTop.2
    intro b
    filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop b,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop 1] with n hn h₁
    exact hn.trans (by nlinarith)
  have hu := ((tendsto_const_nhds (x := Real.exp (-1))).div_atTop ht).add
    ((tendsto_const_nhds (x := C)).div_atTop hq)
  rw [zero_add] at hu
  refine squeeze_zero' (Eventually.of_forall (fun n => by unfold wordTV; positivity)) ?_ hu
  filter_upwards [eventually_ge_atTop N] with n hn
  exact sub_le_iff_le_add'.mp ((le_abs_self _).trans (h n hn))

theorem wordTV_of_higher_estimates (hg : HigherCharacterGrowth A)
    (hz : HigherDimensionEstimate B) : Tendsto wordTV atTop (𝓝 0) :=
  wordTV_of_sharp_estimate (sharp_rate_of_higher_estimates hg hz)

theorem marked_cycle_of_higher_estimates (hg : HigherCharacterGrowth A)
    (hz : HigherDimensionEstimate B) (x : ℝ) :
    Tendsto (fun n => markedCycleCDF n x) atTop (𝓝 (min 1 (max 0 x))) :=
  marked_cycle_uniform_of_wordTV (wordTV_of_higher_estimates hg hz) x

theorem ranked_cycles_of_higher_estimates (hg : HigherCharacterGrowth A)
    (hz : HigherDimensionEstimate B) (f : BoundedContinuousFunction (ℕ → ℝ) ℝ) :
    Tendsto (fun n : ℕ => ∑ π : S (n+1), wordMass (n+1) π * f (rankedCycles n π))
      atTop (𝓝 (∫ u, f (rankedSticks u) ∂(Measure.infinitePi (fun _ : ℕ => unitUniform)))) :=
  ranked_cycles_of_wordTV (wordTV_of_higher_estimates hg hz) f

end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordPairMultiplicity.lean =====
section
/-! Multiplicity of each irreducible in the action on ordered pairs,
optionally tensored by sign. This measures exactly the modes removed
from the higher-character hypotheses in Féray's word problem. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}


def formulaHit (F : S n → ℝ) (i : IrredChar (S n)) : ℕ :=
  if ∀ π, i.val π = (F π : ℂ) then 1 else 0

theorem formulaHit_eq_zero (F : S n → ℝ) (i : IrredChar (S n)) :
    formulaHit F i = 0 ↔ ¬ ∀ π, i.val π = (F π : ℂ) := by
  simp [formulaHit]

private theorem hit_trace (F : S n → ℝ)
    (h : ∃ j : IrredChar (S n), ∀ π, (F π : ℂ) = j.val π) (i : IrredChar (S n)) :
    (∑ π, (F π : ℂ) * i.val π) =
      (Fintype.card (S n) : ℂ) * formulaHit F i := by
  obtain ⟨j, hj⟩ := h
  have hi (π : S n) : i.val π⁻¹ = i.val π := by
    rw [← i.character]
    exact same_inverse i.rep.character (fun t g => i.rep.char_conj g t) π
  have hp := char_pairing j i
  simp_rw [hi, Nat.card_eq_fintype_card] at hp
  have he : (∀ π : S n, i.val π = (F π : ℂ)) ↔ j = i := by
    simp_rw [hj]
    exact ⟨fun e => Subtype.ext (funext e).symm, fun e => by rw [e]; exact fun _ => rfl⟩
  simp_rw [hj]
  simp only [formulaHit, he]
  rw [inv_mul_eq_iff_eq_mul₀ (by exact_mod_cast
    Fintype.card_ne_zero : (Fintype.card (S n) : ℂ) ≠ 0)] at hp
  by_cases hji : j = i <;> simpa [hji] using hp


/-- The ordered-pair permutation module contains the constant and both
quadratic characters once and the standard character twice. This equality
also computes the multiplicity after twisting the input representation. -/
theorem pairMultiplicity_formula (hn : 6 ≤ n) (i : IrredChar (S n)) (b : Bool)
    {x y : Fin n} (h : x ≠ y) :
    pairMultiplicity (twistRep b i.rep) false x y =
      formulaHit (signFactor b) i + 2 * formulaHit (fun π => signFactor b π * fixedExcess π) i +
      formulaHit (quadraticValue (false,b)) i + formulaHit (quadraticValue (true,b)) i := by
  let F := fun π : S n => signFactor b π * fixedExcess π
  have he (π : S n) : (pairWeight false π : ℂ) * (twistRep b i.rep).character π =
      (signFactor b π : ℂ) * i.val π + 2 * ((F π : ℂ) * i.val π) +
        (quadraticValue (false,b) π : ℂ) * i.val π +
        (quadraticValue (true,b) π : ℂ) * i.val π := by
    rw [twist_char, i.character, quadraticValue_pair, quadraticValue_pair]
    simp only [pairWeight, pairPolynomial, F, signFactor, fixedExcess, Bool.false_eq_true,
      ↓reduceIte]
    push_cast
    ring
  have ht := pairWeight_trace (twistRep b i.rep) false h
  simp_rw [he] at ht
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hit_trace _ (repr_signFactor n b) i,
    hit_trace F (repr_signed_fixedExcess (by omega) b) i,
    hit_trace _ (repr_quadraticValue hn (false,b)) i,
    hit_trace _ (repr_quadraticValue hn (true,b)) i] at ht
  simp only [Bool.false_eq_true, ↓reduceIte, mul_one] at ht
  apply Nat.cast_injective (R := ℂ)
  apply mul_left_cancel₀ (by exact_mod_cast Fintype.card_ne_zero :
    (Fintype.card (S n) : ℂ) ≠ 0)
  rw [← ht]
  push_cast
  dsimp only [F]
  ring


/-- No partition indexing is needed to recognize a higher mode.
Test the pointwise stabilizer of any two distinct letters, with both signs. -/
theorem higherMode_iff_pairMultiplicity (hn : 6 ≤ n) (i : IrredChar (S n))
    {x y : Fin n} (h : x ≠ y) :
    higherMode i ↔ ∀ b : Bool, pairMultiplicity (twistRep b i.rep) false x y = 0 := by
  simp only [pairMultiplicity_formula hn i _ h, Nat.add_eq_zero_iff, Nat.mul_eq_zero,
    OfNat.ofNat_ne_zero, false_or, formulaHit_eq_zero]
  constructor
  · rintro ⟨hd, hf, hq⟩ b
    refine ⟨⟨⟨?_, fun he => hf ⟨b, he⟩⟩, fun he => hq ⟨(false,b), he⟩⟩,
      fun he => hq ⟨(true,b), he⟩⟩
    intro he
    have ho := he 1
    rw [← i.character, FDRep.char_one, signFactor_one, Complex.ofReal_one] at ho
    have : Module.finrank ℂ i.rep = 1 := by exact_mod_cast ho
    omega
  · intro hz
    refine ⟨?_, ?_, ?_⟩
    · by_contra! hd
      let _ : Nontrivial i.rep := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (S n))
        (Representation.asModule i.rep.ρ)
      have he : Module.finrank ℂ i.rep = 1 := Nat.le_antisymm hd Module.finrank_pos
      obtain ⟨b, hb⟩ := linearCharacter_formula i.rep he h
      apply (hz b).1.1.1
      intro π
      rw [← i.character, hb]
      cases b <;> simp [signFactor, signReal]
    · rintro ⟨b, hb⟩
      exact (hz b).1.1.2 hb
    · rintro ⟨⟨q,b⟩, hb⟩
      cases q
      · exact (hz b).1.2 hb
      · exact (hz b).2 hb

theorem higherMode_iff_pair_invariants (hn : 6 ≤ n) (i : IrredChar (S n))
    {x y : Fin n} (h : x ≠ y) :
    higherMode i ↔ ∀ b : Bool,
      Representation.invariants (pairRestriction (twistRep b i.rep) false x y).ρ = ⊥ := by
  rw [higherMode_iff_pairMultiplicity hn i h]
  simp only [pairMultiplicity, Submodule.finrank_eq_zero]


end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordCharacterReality.lean =====
section
/-! The finite sums in the high-degree bound for Féray's word use
absolute squares. Derive reality by applying a class average to the
character itself and pairing with its complex conjugate. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}


open scoped ComplexConjugate

private theorem class_left_trace (i : IrredChar (S n)) (g h : S n) :
    (Fintype.card (ClassMembers (ConjClasses.mk g)) : ℂ)⁻¹ *
      (∑ a : ClassMembers (ConjClasses.mk g), i.val (a.val * h)) =
      i.val g / (Module.finrank ℂ i.rep : ℂ) * i.val h := by
  have ht := congrArg (fun f : Module.End ℂ i.rep =>
    LinearMap.trace ℂ i.rep (f * i.rep.ρ h)) (uniformClass_fourier_scalar i.rep.ρ g)
  rw [← i.character]
  simp only [Algebra.smul_mul_assoc, one_mul, Finset.sum_mul, map_smul,
    map_sum, smul_eq_mul, Representation.character] at ht
  simp only [FDRep.character, map_mul]
  rw [Fintype.card_eq_nat_card] at ht ⊢
  convert ht using 2
  exact Finset.sum_congr (by ext x; simp only [Finset.mem_univ]) fun _ _ => rfl

private theorem character_correlation (i : IrredChar (S n)) (a : S n) :
    conj (∑ h, i.val (a*h) * conj (i.val h)) = ∑ h, i.val (a*h) * conj (i.val h) := by
  have hi (g : S n) : i.val g⁻¹ = i.val g := by
    rw [← i.character]
    exact same_inverse i.rep.character (fun t x => i.rep.char_conj x t) g
  rw [map_sum]
  apply Fintype.sum_equiv ((Equiv.mulLeft a).trans (Equiv.inv _))
  intro h
  change conj (i.val (a*h) * conj (i.val h)) = i.val (a*(a*h)⁻¹) * conj (i.val (a*h)⁻¹)
  rw [map_mul, starRingEnd_self_apply, hi, mul_inv_rev, mul_comm]
  have hc (t g : S n) : i.val (t * g * t⁻¹) = i.val g := by
    rw [← i.character, FDRep.char_conj]
  rw [← mul_assoc, hc, hi]


/-- Reality for these character values follows from the class scalar
and the nonzero inner product of the character with itself. -/
theorem irredChar_real (i : IrredChar (S n)) (g : S n) : conj (i.val g) = i.val g := by
  let d := Module.finrank ℂ i.rep
  let _ : Nontrivial i.rep := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (S n))
    (Representation.asModule i.rep.ρ)
  have hd : (d : ℂ) ≠ 0 := by exact_mod_cast (Module.finrank_pos (R := ℂ) (M := i.rep)).ne'
  have hone : i.val 1 ≠ 0 := by rw [← i.character, FDRep.char_one]; exact hd
  let N := ∑ h, ‖i.val h‖ ^ 2
  have hn : 0 < N := Finset.sum_pos' (fun _ _ => sq_nonneg _)
    ⟨1, Finset.mem_univ _, sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hone)⟩
  let A := ClassMembers (ConjClasses.mk g)
  let c := (Fintype.card A : ℂ)⁻¹
  have he : c * (∑ a : A, ∑ h, i.val (a.val*h) * conj (i.val h)) =
      i.val g / (d : ℂ) * (N : ℂ) := by
    rw [Finset.sum_comm, Finset.mul_sum]
    unfold N
    rw [Complex.ofReal_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h _
    rw [← Finset.sum_mul, ← mul_assoc, class_left_trace, mul_assoc,
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hc := congrArg (starRingEnd ℂ) he
  rw [map_mul, map_sum, map_mul, map_div₀, map_natCast, Complex.conj_ofReal] at hc
  simp only [c, map_inv₀, map_natCast, character_correlation] at hc
  exact (div_left_inj' hd).mp (mul_right_cancel₀
    (by exact_mod_cast hn.ne' : (N : ℂ) ≠ 0) (hc.symm.trans he))


end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordColumnEnergy.lean =====
section
/-! Bound a full character column by the number of choices of one
image per cycle. Féray's typical factors have logarithmically many cycles. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}


private def conjugationCount (g h : S n) : ℂ :=
  ∑ t : S n, if t * g * t⁻¹ = h then (1 : ℂ) else 0

private theorem conjugationCount_conj (g u h : S n) :
    conjugationCount g (u * h * u⁻¹) = conjugationCount g h := by
  unfold conjugationCount
  symm
  apply Fintype.sum_equiv (Equiv.mulLeft u)
  intro t
  change _ = if u * t * g * (u * t)⁻¹ = u * h * u⁻¹ then _ else _
  rw [mul_inv_rev, ← mul_assoc _ _ u⁻¹, mul_assoc u t g, mul_assoc u (t*g)]
  simp

private theorem conjugationCount_trace (g : S n) (i : IrredChar (S n)) :
    (∑ h, conjugationCount g h * i.val h) = (Nat.card (S n) : ℂ) * i.val g := by
  simp only [conjugationCount, Finset.sum_mul, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_comm, Nat.card_eq_fintype_card]
  simp [← i.character, FDRep.char_conj]

theorem column_energy (g : S n) :
    (∑ i : IrredChar (S n), ‖i.val g‖ ^ 2) =
      (Nat.card {t : S n // Commute t g} : ℝ) := by
  have h := central_character_inversion (conjugationCount g) (conjugationCount_conj g) g
  simp_rw [conjugationCount_trace, mul_assoc, ← Finset.mul_sum] at h
  have he := mul_left_cancel₀ (by exact_mod_cast Nat.card_pos.ne' :
    (Nat.card (S n) : ℂ) ≠ 0) h
  have hi (i : IrredChar (S n)) : i.val g * i.val g⁻¹ = ((‖i.val g‖ ^ 2 : ℝ) : ℂ) := by
    have hi' : i.val g⁻¹ = i.val g := by
      rw [← i.character]
      exact same_inverse i.rep.character (fun t x => i.rep.char_conj x t) g
    rw [hi', ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, irredChar_real]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_natCast]
  simp_rw [hi] at he
  rw [← he, conjugationCount]
  simp only [mul_inv_eq_iff_eq_mul, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    mul_one, Nat.card_eq_fintype_card]
  rw [Fintype.card_subtype]
  exact congrArg (fun s : Finset (S n) => (s.card : ℂ))
    (Finset.filter_congr (fun _ _ => Iff.rfl))

private def cycleImages (g : S n) (t : {t : S n // Commute t g}) :
    Quotient (SameCycle.setoid g) → Fin n := fun q => t.val q.out

private theorem cycleImages_injective (g : S n) : Function.Injective (cycleImages g) := by
  intro a b h
  apply Subtype.ext
  ext x
  let q : Quotient (SameCycle.setoid g) := Quotient.mk _ x
  have he : g.SameCycle q.out x := Quotient.exact q.out_eq
  obtain ⟨m, hm⟩ := he
  have e (t : {t : S n // Commute t g}) :
      t.val x = (g^m) (cycleImages g t q) := by
    rw [← hm]
    exact congrArg (fun z : S n => z q.out) (t.property.zpow_right m).eq
  rw [e a, e b, h]

theorem column_energy_le (g : S n) :
    (∑ i : IrredChar (S n), ‖i.val g‖ ^ 2) ≤ (n : ℝ) ^ cycleCount g := by
  rw [column_energy]
  have h := Nat.card_le_card_of_injective _ (cycleImages_injective g)
  rw [Nat.card_fun, Nat.card_fin] at h
  exact_mod_cast h


end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordLargeDegrees.lean =====
section
/-! Discard the entire high-degree tail of Féray's signed remainder
using only the column energies of the two typical permutations. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}


/-- Cauchy–Schwarz for the two columns used in the actual product. -/
theorem typical_column_product (hn : 2 ≤ n) {c : S n} (hc : c ∈ typical n) :
    (∑ i : IrredChar (S n), ‖i.val (c^2)‖ * ‖i.val c‖) ≤
      (n : ℝ) ^ (6 * Real.logb 2 n) := by
  have he : (cycleCount c : ℝ) ≤ 4 * Real.logb 2 n := by
    simpa [typical, exceptional] using hc
  have hs : (cycleCount (c ^ 2) : ℝ) ≤ 2 * cycleCount c := by exact_mod_cast cycleCount_square_le c
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hp : 0 < (n : ℝ) := by positivity
  apply le_of_sq_le_sq _ (by positivity)
  apply (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i : IrredChar (S n) => ‖i.val (c^2)‖) (fun i => ‖i.val c‖)).trans
  apply (mul_le_mul (column_energy_le (c^2)) (column_energy_le c)
    (by positivity) (by positivity)).trans
  rw [← pow_add, ← Real.rpow_natCast, ← Real.rpow_mul_natCast hp.le]
  push_cast
  exact Real.rpow_le_rpow_of_exponent_le hn' (by linarith)

/-- Above this dimension, neither asymptotic character growth nor
a reciprocal-dimension estimate is needed. -/
def largeCutoff (n : ℕ) : ℝ := (n : ℝ) ^ (6 * Real.logb 2 n) * (n : ℝ)^2

private theorem large_product (hn : 2 ≤ n) {c : S n} (hc : c ∈ typical n)
    (s : Finset (IrredChar (S n)))
    (hs : ∀ i ∈ s, largeCutoff n ≤ (Module.finrank ℂ i.rep : ℝ)) :
    (∑ i ∈ s, ‖i.val (c^2)‖ * ‖i.val c‖ / (Module.finrank ℂ i.rep : ℝ)) ≤
      1 / (n : ℝ)^2 := by
  have hd : 0 < largeCutoff n := by unfold largeCutoff; positivity
  calc
    _ ≤ ∑ i ∈ s, ‖i.val (c^2)‖ * ‖i.val c‖ / largeCutoff n :=
      Finset.sum_le_sum fun i hi => div_le_div_of_nonneg_left (by positivity) hd (hs i hi)
    _ ≤ (n : ℝ) ^ (6 * Real.logb 2 n) / largeCutoff n := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right ((Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (by intros; positivity)).trans (typical_column_product hn hc)) hd.le
    _ = _ := by
      have hx : 0 < (n : ℝ) ^ (6 * Real.logb 2 n) := by positivity
      unfold largeCutoff
      field_simp

theorem large_moment_sum (hn : 2 ≤ n) (s : Finset (IrredChar (S n)))
    (hh : ∀ i ∈ s, higherMode i) (hs : ∀ i ∈ s, largeCutoff n ≤ (Module.finrank ℂ i.rep : ℝ)) :
    (∑ i ∈ s, ‖characterMoment typicalResidual i‖) ≤ 1 / (n : ℝ)^2 := by
  apply (Finset.sum_le_sum (fun i hi =>
    moment_norm_le_average hn (hh i hi).2.1 (hh i hi).1)).trans
  rw [← Finset.sum_div, Finset.sum_comm]
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < Fintype.card (S n))).mpr
  have hcard : ((typical n).card : ℝ) ≤ Fintype.card (S n) := by
    exact_mod_cast (Finset.card_le_univ (typical n))
  calc
    _ ≤ ∑ _ ∈ typical n, 1 / (n : ℝ)^2 := Finset.sum_le_sum fun _ hc => large_product hn hc s hs
    _ = 1 / (n : ℝ)^2 * (typical n).card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left hcard (by positivity)


end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordMiddleDegrees.lean =====
section
/-! Only the intermediate dimensions without a pair-fixed vector need
external estimates. Both signs and the original ordered word are retained. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}


/-- Neither orientation contains a vector fixed by the pointwise
stabilizer of two distinct letters. -/
def noPairVectors (i : IrredChar (S n)) : Prop :=
  ∀ x y : Fin n, x ≠ y → ∀ b : Bool,
    Representation.invariants (pairRestriction (twistRep b i.rep) false x y).ρ = ⊥

theorem noPairVectors_iff (hn : 6 ≤ n) (i : IrredChar (S n)) :
    noPairVectors i ↔ higherMode i := by
  constructor
  · let x : Fin n := ⟨0, by omega⟩
    let y : Fin n := ⟨1, by omega⟩
    have h : x ≠ y := by simp [x,y]
    intro hi
    exact (higherMode_iff_pair_invariants hn i h).mpr (hi x y h)
  · exact fun hi _ _ h => (higherMode_iff_pair_invariants hn i h).mp hi

def middleModes (n : ℕ) : Finset (IrredChar (S n)) :=
  Finset.univ.filter (fun i => noPairVectors i ∧ (Module.finrank ℂ i.rep : ℝ) < largeCutoff n)

def middleWeight (n : ℕ) : ℝ :=
  ∑ i ∈ middleModes n, (Module.finrank ℂ i.rep : ℝ) ^ (-(2/3) : ℝ)

def middleSixth (n : ℕ) : Prop :=
  ∀ i ∈ middleModes n, ∀ c ∈ typical n,
    ‖i.val (c^2)‖ ≤ (Module.finrank ℂ i.rep : ℝ) ^ (1/6 : ℝ) ∧
    ‖i.val c‖ ≤ (Module.finrank ℂ i.rep : ℝ) ^ (1/6 : ℝ)

/-- No growth or dimension-sum assumption above the cutoff. -/
theorem residualNorm_by_middle_moments (hn : 6 ≤ n) :
    residualNorm n ≤ (13 + 16 * 20^4) / (n : ℝ)^2 +
      ∑ i ∈ middleModes n, ‖characterMoment typicalResidual i‖ := by
  let s := Finset.univ.filter (fun i : IrredChar (S n) => higherMode i)
  let p := fun i : IrredChar (S n) => (Module.finrank ℂ i.rep : ℝ) < largeCutoff n
  have hm : s.filter p = middleModes n := by
    ext i
    simp only [s, p, middleModes, Finset.mem_filter, Finset.mem_univ, true_and,
      noPairVectors_iff hn]
  have hl : (∑ i ∈ s.filter (fun i => ¬ p i), ‖characterMoment typicalResidual i‖) ≤
      1 / (n : ℝ)^2 := by
    apply large_moment_sum (by omega)
    · exact fun _ h => (Finset.mem_filter.mp (Finset.mem_filter.mp h).1).2
    · exact fun _ h => le_of_not_gt (Finset.mem_filter.mp h).2
  have he : 4 / (n : ℝ)^3 ≤ 4 / (n : ℝ)^2 := by
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (pow_le_pow_right₀ hn' (by decide))
  have ht := typical_norm_by_higher_sum hn
  rw [← Finset.sum_filter_add_sum_filter_not s p, hm] at ht
  exact (residualNorm_split (by omega)).trans
    ((add_le_add (ht.trans (add_le_add le_rfl (add_le_add le_rfl hl))) he).trans_eq (by ring))

theorem residualNorm_by_middle_weight (hn : 6 ≤ n) (h : middleSixth n) :
    residualNorm n ≤ (13 + 16 * 20^4) / (n : ℝ)^2 + middleWeight n := by
  apply (residualNorm_by_middle_moments hn).trans
  apply add_le_add le_rfl
  apply Finset.sum_le_sum
  intro i hi
  have hh := (noPairVectors_iff hn i).mp (Finset.mem_filter.mp hi).2.1
  exact higher_moment_le_of_sixth (by omega) hh (h i hi)


open MeasureTheory
open scoped Topology

def MiddleDimensionEstimate (B : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, middleWeight n ≤ B / (n : ℝ)^2

variable {B : ℝ}

theorem sharp_rate_of_middle_estimates (hg : ∀ᶠ n : ℕ in atTop, middleSixth n)
    (hz : MiddleDimensionEstimate B) :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ 2 ≤ N ∧ ∀ n ≥ N,
      |wordTV n - Real.exp (-1) / ((n : ℝ)-1)| ≤ C / (n : ℝ)^2 := by
  apply sharp_rate_of_residual (13 + 16 * 20^4 + max 0 B) (by positivity)
  filter_upwards [hg, hz, eventually_ge_atTop 6] with n h₁ h₂ hn
  rw [add_div]
  exact (residualNorm_by_middle_weight hn h₁).trans (add_le_add le_rfl
    (h₂.trans (div_le_div_of_nonneg_right (le_max_right _ _) (by positivity))))

theorem wordTV_of_middle_estimates (hg : ∀ᶠ n : ℕ in atTop, middleSixth n)
    (hz : MiddleDimensionEstimate B) : Tendsto wordTV atTop (𝓝 0) :=
  wordTV_of_sharp_estimate (sharp_rate_of_middle_estimates hg hz)

theorem marked_cycle_of_middle_estimates (hg : ∀ᶠ n : ℕ in atTop, middleSixth n)
    (hz : MiddleDimensionEstimate B) (x : ℝ) :
    Tendsto (fun n => markedCycleCDF n x) atTop (𝓝 (min 1 (max 0 x))) :=
  marked_cycle_uniform_of_wordTV (wordTV_of_middle_estimates hg hz) x

theorem ranked_cycles_of_middle_estimates (hg : ∀ᶠ n : ℕ in atTop, middleSixth n)
    (hz : MiddleDimensionEstimate B) (f : BoundedContinuousFunction (ℕ → ℝ) ℝ) :
    Tendsto (fun n : ℕ => ∑ π : S (n+1), wordMass (n+1) π * f (rankedCycles n π))
      atTop (𝓝 (∫ u, f (rankedSticks u) ∂(Measure.infinitePi (fun _ : ℕ => unitUniform)))) :=
  ranked_cycles_of_wordTV (wordTV_of_middle_estimates hg hz) f


end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordMarkedSupport.lean =====
section
/-! A stabilizer description of the intermediate dimensions in the
Féray word estimate. Marking a letter means fixing it pointwise. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}


def markStab (A : Finset (Fin n)) : Subgroup (S n) :=
  fixingSubgroup (S n) (A : Set (Fin n))

theorem mem_markStab (A : Finset (Fin n)) (g : S n) :
    g ∈ markStab A ↔ ∀ x ∈ A, g x = x := mem_fixingSubgroup_iff _

theorem markStab_pair (x y : Fin n) : markStab {x,y} = pairStab false x y := by
  ext g
  simp [mem_markStab, mem_pairStab]

def hasMarkedVector (V : FDRep ℂ (S n)) (A : Finset (Fin n)) : Prop :=
  ∃ v : V, v ≠ 0 ∧ ∀ g ∈ markStab A, V.ρ g v = v

theorem hasMarkedVector_mono {V : FDRep ℂ (S n)} {A B : Finset (Fin n)}
    (h : hasMarkedVector V A) (hs : A ⊆ B) : hasMarkedVector V B := by
  obtain ⟨v, hv, hfix⟩ := h
  exact ⟨v, hv, fun g hg => hfix g ((mem_markStab _ _).mpr fun x hx =>
    (mem_markStab _ _).mp hg x (hs hx))⟩

theorem hasMarkedVector_pair (V : FDRep ℂ (S n)) (x y : Fin n) :
    hasMarkedVector V {x,y} ↔
      Representation.invariants (pairRestriction V false x y).ρ ≠ ⊥ := by
  rw [Submodule.ne_bot_iff]
  constructor
  · rintro ⟨v, hv, hfix⟩
    refine ⟨v, ?_, hv⟩
    refine (Representation.mem_invariants (pairRestriction V false x y).ρ v).mpr ?_
    intro g
    exact hfix g.val (by rw [markStab_pair]; exact g.property)
  · rintro ⟨v, hv, hn⟩
    refine ⟨v, hn, ?_⟩
    intro g hg
    rw [markStab_pair] at hg
    exact (Representation.mem_invariants _ _).mp hv ⟨g,hg⟩

theorem middle_no_small_support {i : IrredChar (S n)} (hi : i ∈ middleModes n) (hn : 2 ≤ n)
    (b : Bool) (A : Finset (Fin n)) (h : hasMarkedVector (twistRep b i.rep) A) :
    3 ≤ A.card := by
  by_contra! hlt
  obtain ⟨B, hAB, _, hB⟩ := Finset.exists_subsuperset_card_eq (Finset.subset_univ A)
    (show A.card ≤ 2 by omega) (show 2 ≤ Finset.univ.card by simpa using hn)
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hB
  have hne := (hasMarkedVector_pair _ x y).mp (hasMarkedVector_mono h hAB)
  exact hne ((Finset.mem_filter.mp hi).2.1 x y hxy b)


private theorem support_exists (i : IrredChar (S n)) :
    ∃ r, ∃ (b : Bool) (A : Finset (Fin n)), A.card = r ∧
      hasMarkedVector (twistRep b i.rep) A := by
  let _ : Nontrivial i.rep := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (S n))
    (Representation.asModule i.rep.ρ)
  obtain ⟨v,hv⟩ := exists_ne (0 : i.rep)
  refine ⟨n, false, Finset.univ, by simp, v, hv, ?_⟩
  intro g hg
  have he : g = 1 := by
    apply Equiv.ext
    intro x
    exact (mem_markStab _ _).mp hg x (Finset.mem_univ _)
  rw [he, map_one]
  rfl

/-- Choose the least number of marked letters supporting an invariant
vector, minimizing over both orientations. -/
def supportSize (i : IrredChar (S n)) : ℕ :=
  Nat.find (support_exists i)

theorem supportSize_spec (i : IrredChar (S n)) :
    ∃ (b : Bool) (A : Finset (Fin n)), A.card = supportSize i ∧
      hasMarkedVector (twistRep b i.rep) A := by
  unfold supportSize
  exact Nat.find_spec (support_exists i)

theorem supportSize_min (i : IrredChar (S n)) (b : Bool) (A : Finset (Fin n))
    (h : hasMarkedVector (twistRep b i.rep) A) : supportSize i ≤ A.card := by
  unfold supportSize
  exact Nat.find_min' (support_exists i) ⟨b, A, rfl, h⟩

theorem supportSize_le (i : IrredChar (S n)) : supportSize i ≤ n := by
  obtain ⟨_, A, ha, _⟩ := supportSize_spec i
  rw [← ha]
  simpa using Finset.card_le_univ A

theorem middle_supportSize_ge (hn : 2 ≤ n) {i : IrredChar (S n)} (hi : i ∈ middleModes n) :
    3 ≤ supportSize i := by
  obtain ⟨b, A, ha, h⟩ := supportSize_spec i
  rw [← ha]
  exact middle_no_small_support hi hn b A h


end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordStabilizerCoefficient.lean =====
section
/-! Normalized, bounded coefficients for the intermediate degrees in
Féray's word. Maximize over the finite orbit, then average over the
stabilizer. No choice of invariant inner product is needed. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}


private theorem orbit_normalization (V : FDRep ℂ (S n)) (v : V) (hv : v ≠ 0) :
    ∃ f : Module.Dual ℂ V, f v = 1 ∧ ∀ g, ‖f (V.ρ g v)‖ ≤ 1 := by
  obtain ⟨a, ha⟩ := Module.Projective.exists_dual_eq_one ℂ hv
  let t := fun g => a (V.ρ g v)
  obtain ⟨g, _, hg⟩ := Finset.exists_max_image Finset.univ (fun g => ‖t g‖)
    Finset.univ_nonempty
  have hp : 0 < ‖t g‖ := by
    have h := hg 1 (Finset.mem_univ _)
    have he : t 1 = 1 := by simp [t, ha]
    rw [he, norm_one] at h
    exact one_pos.trans_le h
  refine ⟨(t g)⁻¹ • (a.comp (V.ρ g)), inv_mul_cancel₀ (norm_pos_iff.mp hp), ?_⟩
  intro h
  change ‖(t g)⁻¹ * a (V.ρ g (V.ρ h v))‖ ≤ 1
  rw [← Module.End.mul_apply, ← map_mul, norm_mul, norm_inv, inv_mul_le_iff₀ hp, mul_one]
  exact hg (g*h) (Finset.mem_univ _)

private def meanDual (V : FDRep ℂ (S n)) (H : Subgroup (S n))
    (f : Module.Dual ℂ V) : Module.Dual ℂ V :=
  (Fintype.card H : ℂ)⁻¹ • ∑ h : H, f.comp (V.ρ h.val)

private theorem meanDual_apply (V : FDRep ℂ (S n)) (H : Subgroup (S n))
    (f : Module.Dual ℂ V) (w : V) : meanDual V H f w =
      (Fintype.card H : ℂ)⁻¹ * ∑ h : H, f (V.ρ h.val w) := by
  simp only [meanDual, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    smul_eq_mul]

theorem marked_normalization {V : FDRep ℂ (S n)} {A : Finset (Fin n)}
    (h : hasMarkedVector V A) :
    ∃ (v : V) (f : Module.Dual ℂ V), f v = 1 ∧ (∀ g, ‖f (V.ρ g v)‖ ≤ 1) ∧
      (∀ g ∈ markStab A, V.ρ g v = v) ∧
      (∀ g ∈ markStab A, ∀ w : V, f (V.ρ g w) = f w) := by
  obtain ⟨v, hv, hs⟩ := h
  obtain ⟨a, ha, hb⟩ := orbit_normalization V v hv
  let H := markStab A
  refine ⟨v, meanDual V H a, ?_, ?_, hs, ?_⟩
  · rw [meanDual_apply]
    simp_rw [show ∀ g : H, V.ρ g.val v = v from fun g => hs g.val g.property, ha]
    simp
  · intro g
    rw [meanDual_apply, norm_mul, norm_inv, Complex.norm_natCast,
      inv_mul_le_iff₀ (by positivity : (0 : ℝ) < Fintype.card H), mul_one]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _ : H, (1 : ℝ) := by
        apply Finset.sum_le_sum
        intro t _
        rw [← Module.End.mul_apply, ← map_mul]
        exact hb _
      _ = _ := by simp
  · intro g hg w
    rw [meanDual_apply, meanDual_apply]
    congr 1
    apply Fintype.sum_equiv (Equiv.mulRight (⟨g,hg⟩ : H))
    intro t
    change a (V.ρ t.val (V.ρ g w)) = a (V.ρ (t.val * g) w)
    rw [map_mul, Module.End.mul_apply]


end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordMarkedTrace.lean =====
section
/-! Exact identities for the coefficient of a representation with a
marked vector, as needed for the Féray dimension and character bounds. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}


variable (V : FDRep ℂ (S n))

private def conjugateAverage (T : Module.End ℂ V) : Representation.IntertwiningMap V.ρ V.ρ where
  toLinearMap := ∑ t : S n, V.ρ t * T * V.ρ t⁻¹
  isIntertwining' g := by
    change (∑ t : S n, V.ρ t * T * V.ρ t⁻¹) * V.ρ g =
      V.ρ g * (∑ t : S n, V.ρ t * T * V.ρ t⁻¹)
    rw [Finset.sum_mul, Finset.mul_sum]
    symm
    apply Fintype.sum_equiv (Equiv.mulLeft g)
    intro t
    change V.ρ g * (V.ρ t * T * V.ρ t⁻¹) = V.ρ (g*t) * T * V.ρ (g*t)⁻¹ * V.ρ g
    rw [mul_inv_rev, map_mul, map_mul, mul_assoc _ (V.ρ t⁻¹ * V.ρ g⁻¹),
      mul_assoc (V.ρ t⁻¹), ← map_mul V.ρ g⁻¹ g, inv_mul_cancel, map_one, mul_one]
    simp only [mul_assoc]

private theorem conjugateAverage_trace (T : Module.End ℂ V) :
    LinearMap.trace ℂ V (∑ t : S n, V.ρ t * T * V.ρ t⁻¹) =
      (Fintype.card (S n) : ℂ) * LinearMap.trace ℂ V T := by
  have he (t : S n) : LinearMap.trace ℂ V (V.ρ t * T * V.ρ t⁻¹) =
      LinearMap.trace ℂ V T := by
    rw [LinearMap.trace_mul_comm, ← mul_assoc, ← map_mul, inv_mul_cancel, map_one, one_mul]
  simp [map_sum, he]

theorem marked_schur [Representation.IsIrreducible V.ρ] (T : Module.End ℂ V) :
    (∑ t : S n, V.ρ t * T * V.ρ t⁻¹) =
      ((Fintype.card (S n) : ℂ) * LinearMap.trace ℂ V T / Module.finrank ℂ V) •
        (1 : Module.End ℂ V) := by
  obtain ⟨a, ha⟩ :=
    (Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed
      (ρ := V.ρ)).surjective (conjugateAverage V T)
  have h : (∑ t : S n, V.ρ t * T * V.ρ t⁻¹) = a • (1 : Module.End ℂ V) :=
    (congrArg Representation.IntertwiningMap.toLinearMap ha).symm
  have ht := conjugateAverage_trace V T
  rw [h, map_smul, LinearMap.trace_one, smul_eq_mul] at ht
  let _ : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (S n))
    (Representation.asModule V.ρ)
  have hd : (Module.finrank ℂ V : ℂ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  rw [h, ← ht, mul_div_cancel_right₀ _ hd]


/-- The sign factors cancel around the operator. This handles either
choice of orientation without a second irreducibility argument. -/
theorem marked_twist_schur [Representation.IsIrreducible V.ρ] (b : Bool)
    (T : Module.End ℂ V) :
    (∑ t : S n, twistAction b V t * T * twistAction b V t⁻¹) =
      ((Fintype.card (S n) : ℂ) * LinearMap.trace ℂ V T / Module.finrank ℂ V) •
        (1 : Module.End ℂ V) := by
  rw [← marked_schur V T]
  apply Finset.sum_congr rfl
  intro t _
  change ((signFactor b t : ℂ) • V.ρ t) * T * ((signFactor b t⁻¹ : ℂ) • V.ρ t⁻¹) = _
  rw [smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, ← Complex.ofReal_mul,
    ← signFactor_mul, mul_inv_cancel, signFactor_one, Complex.ofReal_one, one_smul]

theorem marked_coefficient_pairing [Representation.IsIrreducible V.ρ] (b : Bool)
    (v : V) (f : Module.Dual ℂ V) (hf : f v = 1) :
    (∑ g : S n, f (twistAction b V g v) * f (twistAction b V g⁻¹ v)) =
      (Fintype.card (S n) : ℂ) / Module.finrank ℂ V := by
  have h := congrArg (fun T : Module.End ℂ V => f (T v)) (marked_twist_schur V b (f.smulRight v))
  simp only [LinearMap.sum_apply, Module.End.mul_apply, LinearMap.smulRight_apply,
    map_smul, map_sum, smul_eq_mul, LinearMap.trace_smulRight, hf, mul_one,
    LinearMap.smul_apply, Module.End.one_apply] at h
  simpa only [mul_comm] using h

theorem marked_coefficient_trace [Representation.IsIrreducible V.ρ] (b : Bool)
    (v : V) (f : Module.Dual ℂ V) (hf : f v = 1) (g : S n) :
    (∑ t : S n, f (twistAction b V (t*g*t⁻¹) v)) =
      (Fintype.card (S n) : ℂ) * (twistRep b V).character g / Module.finrank ℂ V := by
  have h := congrArg (fun T : Module.End ℂ V => f (T v)) (marked_twist_schur V b (twistAction b V g))
  simp only [LinearMap.sum_apply, Module.End.mul_apply, map_sum, LinearMap.smul_apply,
    map_smul, smul_eq_mul, Module.End.one_apply, hf, mul_one] at h
  simp only [map_mul, Module.End.mul_apply]
  exact h


end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordMarkedExchange.lean =====
section
/-! At the least marking size, freeing one letter kills the stabilizer
average of a marked vector. Compute this average with single exchanges. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}


variable {A : Finset (Fin n)} {x : Fin n}

private theorem free_image {g : S n} (hg : g ∈ markStab (A.erase x)) (u : Fin n) :
    g u ∈ (A.erase x)ᶜ ↔ u ∈ (A.erase x)ᶜ := by
  rw [Finset.mem_compl, Finset.mem_compl, not_congr]
  constructor
  · intro h
    rwa [show u = g u from (g.injective ((mem_markStab _ _).mp hg (g u) h)).symm]
  · intro h
    rwa [(mem_markStab _ _).mp hg u h]

private theorem exchange_fixed {g : S n} (hg : g ∈ markStab (A.erase x))
    {u : Fin n} (hu : u ∈ (A.erase x)ᶜ) :
    (swap x (g u))⁻¹ * (g * swap x u) ∈ markStab A := by
  rw [swap_inv, mem_markStab]
  intro z hz
  by_cases he : z = x
  · subst z
    simp [Perm.mul_apply]
  have hmem := Finset.mem_erase.mpr ⟨he,hz⟩
  have hzu : z ≠ u := by
    intro e
    exact Finset.mem_compl.mp hu (e ▸ hmem)
  have hzgu : z ≠ g u := by
    intro e
    exact Finset.mem_compl.mp ((free_image hg u).mpr hu) (e ▸ hmem)
  rw [Perm.mul_apply, Perm.mul_apply, swap_apply_of_ne_of_ne he hzu,
    (mem_markStab _ _).mp hg z hmem, swap_apply_of_ne_of_ne he hzgu]

theorem exchange_sum_zero (V : FDRep ℂ (S n)) (v : V)
    (hv : ∀ g ∈ markStab A, V.ρ g v = v)
    (hmin : ¬ hasMarkedVector V (A.erase x)) :
    (∑ u ∈ (A.erase x)ᶜ, V.ρ (swap x u) v) = 0 := by
  by_contra he
  refine hmin ⟨_, he, ?_⟩
  intro g hg
  rw [map_sum]
  apply Finset.sum_equiv g (fun z => (free_image hg z).symm)
  intro u hu
  have h := hv _ (exchange_fixed hg hu)
  rw [← Module.End.mul_apply, ← map_mul]
  have hh := congrArg (V.ρ (swap x (g u))) h
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left] at hh
  exact hh


/-- Zero-sum relation when the mark at x is freed. -/
theorem marked_coefficient_exchange (V : FDRep ℂ (S n)) (v : V) (f : Module.Dual ℂ V)
    (hv : ∀ g ∈ markStab A, V.ρ g v = v)
    (hmin : ¬ hasMarkedVector V (A.erase x)) (g : S n) :
    (∑ u ∈ (A.erase x)ᶜ, f (V.ρ (g * swap x u) v)) = 0 := by
  simp only [map_mul, Module.End.mul_apply, ← map_sum, exchange_sum_zero V v hv hmin, map_zero]

/-- When both images fall outside the marked set, the swap on the right
is equivalent to a swap on the left that fixes every mark. -/
theorem exchange_unchanged (V : FDRep ℂ (S n)) (v : V) (f : Module.Dual ℂ V)
    (hf : ∀ t ∈ markStab A, ∀ w : V, f (V.ρ t w) = f w)
    {u : Fin n} {g : S n} (hx : g x ∉ A) (hu : g u ∉ A) :
    f (V.ρ (g * swap x u) v) = f (V.ρ g v) := by
  have he : g * swap x u = swap (g x) (g u) * g := by
    apply Equiv.ext
    intro z
    simp [Perm.mul_apply, swap_apply_def, apply_ite g]
  have hs : swap (g x) (g u) ∈ markStab A := by
    rw [mem_markStab]
    intro z hz
    exact swap_apply_of_ne_of_ne (fun h => hx (h ▸ hz)) (fun h => hu (h ▸ hz))
  rw [he, map_mul, Module.End.mul_apply, hf _ hs]


end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordMarkedOverlap.lean =====
section
/-! Count the possible exchanges according to the overlap between the
marked set and its image under a permutation. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}


def leavingMarks (A : Finset (Fin n)) (g : S n) := A.filter (fun x => g x ∉ A)

def enteringMarks (A : Finset (Fin n)) (g : S n) := Aᶜ.filter (fun x => g x ∈ A)

theorem entering_card (A : Finset (Fin n)) (g : S n) :
    (enteringMarks A g).card = (leavingMarks A g).card := by
  let p := fun x => g x ∈ A
  have h : (Finset.univ.filter p).card = A.card := by
    apply Finset.card_bij (fun x _ => g x)
    · exact fun _ hx => (Finset.mem_filter.mp hx).2
    · exact fun _ _ _ _ h => g.injective h
    · intro y hy
      exact ⟨g⁻¹ y, by simp [p, hy], by simp⟩
  have h₁ : A.filter p ∪ Aᶜ.filter p = Finset.univ.filter p := by
    rw [← Finset.filter_union, Finset.union_compl]
  have hd : Disjoint (A.filter p) (Aᶜ.filter p) := by
    refine Finset.disjoint_left.mpr fun x hx hy => ?_
    exact Finset.mem_compl.mp (Finset.mem_filter.mp hy).1 (Finset.mem_filter.mp hx).1
  rw [← h₁, Finset.card_union_of_disjoint hd] at h
  exact Nat.add_left_cancel (h.trans (Finset.card_filter_add_card_filter_not p).symm)

theorem leaving_bound (A : Finset (Fin n)) (g : S n) :
    (leavingMarks A g).card ≤ n - A.card := by
  rw [← entering_card, enteringMarks]
  simpa [Finset.card_compl] using Finset.card_filter_le Aᶜ (fun x => g x ∈ A)

theorem leaving_inverse (A : Finset (Fin n)) (g : S n) :
    (leavingMarks A g⁻¹).card = (leavingMarks A g).card := by
  rw [← entering_card A g]
  apply Finset.card_bij (fun x _ => g⁻¹ x)
  · intro x hx
    simp only [leavingMarks, Finset.mem_filter] at hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr hx.2, by simpa using hx.1⟩
  · exact fun _ _ _ _ h => g⁻¹.injective h
  · intro y hy
    simp only [enteringMarks, Finset.mem_filter, Finset.mem_compl] at hy
    exact ⟨g y, by simp [leavingMarks, Finset.mem_filter, hy.1, hy.2], by simp⟩

theorem exchange_leaving {A : Finset (Fin n)} {g : S n} {x u : Fin n}
    (hu : u ∈ enteringMarks A g) :
    leavingMarks A (g * swap x u) = (leavingMarks A g).erase x := by
  simp only [enteringMarks, Finset.mem_filter, Finset.mem_compl] at hu
  apply Finset.ext
  intro y
  simp only [leavingMarks, Finset.mem_filter, Finset.mem_erase]
  by_cases hy : y ∈ A
  · by_cases he : y = x
    · subst y
      simp [Perm.mul_apply, hu.2]
    · have hne : y ≠ u := by intro h; exact hu.1 (h ▸ hy)
      simp [Perm.mul_apply, he, swap_apply_of_ne_of_ne he hne]
  · simp [hy]


theorem entering_subset (A : Finset (Fin n)) (g : S n) (x : Fin n) :
    enteringMarks A g ⊆ (A.erase x)ᶜ := by
  intro u hu
  exact Finset.mem_compl.mpr fun h => Finset.mem_compl.mp
    (Finset.mem_filter.mp hu).1 (Finset.mem_of_mem_erase h)

theorem exchange_choices {A : Finset (Fin n)} {g : S n} {x : Fin n}
    (hx : x ∈ leavingMarks A g) {u : Fin n}
    (hu : u ∈ (A.erase x)ᶜ \ enteringMarks A g) : g u ∉ A := by
  obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp hu
  intro h
  by_cases he : u = x
  · subst u
    exact (Finset.mem_filter.mp hx).2 h
  · exact h₂ (Finset.mem_filter.mpr ⟨Finset.mem_compl.mpr fun ht =>
      (Finset.mem_compl.mp h₁) (Finset.mem_erase.mpr ⟨he,ht⟩), h⟩)

theorem exchange_count {A : Finset (Fin n)} {g : S n} {x : Fin n}
    (hx : x ∈ leavingMarks A g) :
    ((A.erase x)ᶜ \ enteringMarks A g).card =
      n - A.card + 1 - (leavingMarks A g).card := by
  have hm := (Finset.mem_filter.mp hx).1
  have hpos := Finset.card_pos.mpr ⟨x,hm⟩
  have hle : A.card ≤ n := by simpa using Finset.card_le_univ A
  rw [Finset.card_sdiff_of_subset (entering_subset A g x), entering_card,
    Finset.card_compl, Fintype.card_fin, Finset.card_erase_of_mem hm]
  omega


end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordOverlapBound.lean =====
section
/-! A reciprocal-binomial bound for the normalized coefficient at
minimal support. Every exchange either leaves the value unchanged or
reduces the number of escaping marks by exactly one. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}


variable {A : Finset (Fin n)} {φ : S n → ℂ}

theorem marked_overlap_recurrence
    (hz : ∀ x ∈ A, ∀ g : S n, (∑ u ∈ (A.erase x)ᶜ, φ (g * swap x u)) = 0)
    (hc : ∀ (g : S n) (x u : Fin n), g x ∉ A → g u ∉ A → φ (g * swap x u) = φ g)
    {g : S n} {x : Fin n} (hx : x ∈ leavingMarks A g) :
    ((n - A.card + 1 - (leavingMarks A g).card : ℕ) : ℝ) * ‖φ g‖ ≤
      ∑ u ∈ enteringMarks A g, ‖φ (g * swap x u)‖ := by
  have he := Finset.sum_sdiff (entering_subset A g x) (f := fun u => φ (g * swap x u))
  rw [hz x (Finset.mem_filter.mp hx).1 g] at he
  have hs : (∑ u ∈ (A.erase x)ᶜ \ enteringMarks A g, φ (g * swap x u)) =
      ((n - A.card + 1 - (leavingMarks A g).card : ℕ) : ℂ) * φ g := by
    have ht : (∑ u ∈ (A.erase x)ᶜ \ enteringMarks A g, φ (g * swap x u)) =
        ∑ _ ∈ (A.erase x)ᶜ \ enteringMarks A g, φ g := by
      exact Finset.sum_congr rfl fun u hu =>
        hc g x u (Finset.mem_filter.mp hx).2 (exchange_choices hx hu)
    rw [ht, Finset.sum_const, exchange_count hx, nsmul_eq_mul]
  rw [hs] at he
  have hn := congrArg norm (eq_neg_of_add_eq_zero_left he)
  rw [norm_mul, Complex.norm_natCast, norm_neg] at hn
  exact hn.le.trans (norm_sum_le _ _)

theorem marked_overlap_bound
    (hb : ∀ g : S n, ‖φ g‖ ≤ 1)
    (hz : ∀ x ∈ A, ∀ g : S n, (∑ u ∈ (A.erase x)ᶜ, φ (g * swap x u)) = 0)
    (hc : ∀ (g : S n) (x u : Fin n), g x ∉ A → g u ∉ A → φ (g * swap x u) = φ g)
    (g : S n) :
    ((n - A.card).choose (leavingMarks A g).card : ℝ) * ‖φ g‖ ≤ 1 := by
  let N := n - A.card
  suffices ∀ m : ℕ, ∀ t : S n, (leavingMarks A t).card = m →
      (N.choose m : ℝ) * ‖φ t‖ ≤ 1 from this _ g rfl
  intro m
  induction m with
  | zero =>
    intro t _
    simpa using hb t
  | succ m ih =>
    intro t ht
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (leavingMarks A t).card by omega)
    have he := marked_overlap_recurrence hz hc hx
    rw [ht, Nat.add_sub_add_right] at he
    have hm : (N.choose m : ℝ) * ((N - m : ℕ) * ‖φ t‖) ≤ ((m + 1 : ℕ) : ℝ) := by
      apply (mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) (N.choose m))).trans
      rw [Finset.mul_sum, ← ht, ← entering_card A t]
      calc
        _ ≤ ∑ _ ∈ enteringMarks A t, (1 : ℝ) := by
          apply Finset.sum_le_sum
          intro u hu
          apply ih
          rw [exchange_leaving hu, Finset.card_erase_of_mem hx, ht, Nat.add_sub_cancel]
        _ = _ := by simp
    apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < (↑(m+1 : ℕ) : ℝ))
    rw [one_mul, mul_right_comm, ← Nat.cast_mul, Nat.choose_succ_right_eq,
      Nat.cast_mul, mul_assoc]
    exact hm


end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordSupportBounds.lean =====
section
/-! Pass from the marked coefficient to two finite bounds on each
actual irreducible in the Féray sums. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}


/-- Conditions on the coefficient preserved by linear combinations
at a fixed marked set. -/
structure MarkedRelations (A : Finset (Fin n)) (φ : S n → ℂ) : Prop where
  free_sum : ∀ x ∈ A, ∀ g : S n, (∑ u ∈ (A.erase x)ᶜ, φ (g * swap x u)) = 0
  outside : ∀ (g : S n) (x u : Fin n), g x ∉ A → g u ∉ A → φ (g * swap x u) = φ g
  agree : ∀ g h : S n, (∀ x ∈ A, g x = h x) → φ g = φ h

theorem marked_test (i : IrredChar (S n)) (b : Bool) (A : Finset (Fin n))
    (hA : A.card = supportSize i) (hv : hasMarkedVector (twistRep b i.rep) A) :
    ∃ φ : S n → ℂ, MarkedRelations A φ ∧ (∀ g, ‖φ g‖ ≤ 1) ∧
      (∑ g, φ g * φ g⁻¹) = (Fintype.card (S n) : ℂ) / Module.finrank ℂ i.rep ∧
      (∀ g, (∑ t : S n, φ (t*g*t⁻¹)) =
        (Fintype.card (S n) : ℂ) * ((signFactor b g : ℂ) * i.val g) / Module.finrank ℂ i.rep) := by
  obtain ⟨v,f,h₁,hb,hs,hf⟩ := marked_normalization hv
  let V := twistRep b i.rep
  let φ := fun g => f (V.ρ g v)
  refine ⟨φ, ?_, hb, marked_coefficient_pairing i.rep b v f h₁, ?_⟩
  · constructor
    · intro x hx
      have he : ¬ hasMarkedVector V (A.erase x) := by
        intro h
        have ht := supportSize_min i b _ h
        rw [Finset.card_erase_of_mem hx] at ht
        have hp := Finset.card_pos.mpr ⟨x,hx⟩
        omega
      exact marked_coefficient_exchange V v f hs he
    · exact fun _ _ _ h₀ h₂ => exchange_unchanged V v f hf h₀ h₂
    · intro g h hgh
      have he : h⁻¹ * g ∈ markStab A := by
        rw [mem_markStab]
        intro x hx
        rw [Perm.mul_apply, hgh x hx]
        exact Perm.inv_eq_iff_eq.mpr rfl
      have hk := congrArg (V.ρ h) (hs _ he)
      change V.ρ h (V.ρ (h⁻¹*g) v) = V.ρ h v at hk
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left] at hk
      exact congrArg f hk
  · intro g
    have h := marked_coefficient_trace i.rep b v f h₁ g
    rw [twist_char, i.character] at h
    exact h

/-- A least support gives a bounded test with both trace identities.
These identities hold for the same function, with either orientation. -/
theorem support_coefficient (i : IrredChar (S n)) :
    ∃ (b : Bool) (A : Finset (Fin n)) (φ : S n → ℂ), A.card = supportSize i ∧
      (∀ g, ((n - A.card).choose (leavingMarks A g).card : ℝ) * ‖φ g‖ ≤ 1) ∧
      (∑ g, φ g * φ g⁻¹) = (Fintype.card (S n) : ℂ) / Module.finrank ℂ i.rep ∧
      (∀ g, (∑ t : S n, φ (t*g*t⁻¹)) =
        (Fintype.card (S n) : ℂ) * ((signFactor b g : ℂ) * i.val g) / Module.finrank ℂ i.rep) := by
  obtain ⟨b, A, hA, hv⟩ := supportSize_spec i
  obtain ⟨φ,hr,hb,hp,ht⟩ := marked_test i b A hA hv
  exact ⟨b,A,φ,hA,marked_overlap_bound hb hr.free_sum hr.outside,hp,ht⟩

def overlapWeight (A : Finset (Fin n)) (g : S n) : ℝ :=
  ((n - A.card).choose (leavingMarks A g).card : ℝ)⁻¹

theorem support_bounds (i : IrredChar (S n)) :
    ∃ A : Finset (Fin n), A.card = supportSize i ∧
      (Fintype.card (S n) : ℝ) / Module.finrank ℂ i.rep ≤ ∑ g, (overlapWeight A g)^2 ∧
      ∀ g : S n, (Fintype.card (S n) : ℝ) * ‖i.val g‖ / Module.finrank ℂ i.rep ≤
        ∑ t : S n, overlapWeight A (t*g*t⁻¹) := by
  obtain ⟨b,A,φ,hA,hb,hp,ht⟩ := support_coefficient i
  have he (g : S n) : ‖φ g‖ ≤ overlapWeight A g := by
    have hc := Nat.choose_pos (leaving_bound A g)
    rw [overlapWeight, ← one_div, le_div_iff₀ (by positivity), mul_comm]
    exact hb g
  refine ⟨A, hA, ?_, ?_⟩
  · have h := congrArg norm hp
    rw [norm_div, Complex.norm_natCast, Complex.norm_natCast] at h
    rw [← h]
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro g _
    rw [norm_mul, sq]
    have hinv := he g⁻¹
    simp only [overlapWeight, leaving_inverse] at hinv ⊢
    exact mul_le_mul (he g) hinv (norm_nonneg _) (by positivity)
  · intro g
    have hn : ‖(signFactor b g : ℂ)‖ = 1 := by
      cases b <;> simp [signFactor, abs_signReal]
    have h := congrArg norm (ht g)
    rw [norm_div, norm_mul, norm_mul, hn, one_mul, Complex.norm_natCast,
      Complex.norm_natCast] at h
    rw [← h]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ => he _)


end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordSupportOrbit.lean =====
section
/-! Average over the orbit of the marked set rather than over ordered
labelings. This retains the full binomial factor in the dimension bound. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}


theorem marks_transitive (A B : Finset (Fin n)) (h : A.card = B.card) :
    ∃ g : S n, A.image g = B := by
  have he : (B : Set (Fin n)).ncard = (A : Set (Fin n)).ncard := by simpa using h.symm
  obtain ⟨g,hg⟩ := (subsetOrbit_iff_ncard_eq _ _).mpr he
  refine ⟨g, Finset.coe_injective ?_⟩
  rw [Finset.coe_image]
  exact hg

private theorem permute_mark_sets (r : ℕ) (g : S n) (F : Finset (Fin n) → ℝ) :
    (∑ B ∈ Finset.univ.powersetCard r, F (B.image g)) =
      ∑ B ∈ Finset.univ.powersetCard r, F B := by
  refine Finset.sum_bij' (fun B _ => B.image g) (fun B _ => B.image (fun x => g⁻¹ x)) ?_ ?_ ?_ ?_ ?_
  · intro B h
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      (Finset.card_image_of_injective _ g.injective).trans (Finset.mem_powersetCard.mp h).2⟩
  · intro B h
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,
      (Finset.card_image_of_injective _ g⁻¹.injective).trans (Finset.mem_powersetCard.mp h).2⟩
  · intro B _
    simp [Finset.image_image, Function.comp_def]
  · intro B _
    simp [Finset.image_image, Function.comp_def]
  · intros; rfl

theorem marked_image_average (A : Finset (Fin n)) (F : Finset (Fin n) → ℝ) :
    (n.choose A.card : ℝ) * ∑ g : S n, F (A.image g) =
      (Fintype.card (S n) : ℝ) * ∑ B ∈ Finset.univ.powersetCard A.card, F B := by
  have he (B : Finset (Fin n)) (h : B ∈ Finset.univ.powersetCard A.card) :
      (∑ g : S n, F (A.image g)) = ∑ g : S n, F (B.image g) := by
    obtain ⟨t,ht⟩ := marks_transitive B A (Finset.mem_powersetCard.mp h).2
    apply Fintype.sum_equiv (Equiv.mulRight t)
    intro g
    rw [← ht, Finset.image_image]
    rfl
  calc
    _ = ∑ _ ∈ Finset.univ.powersetCard A.card (α := Fin n), ∑ g : S n, F (A.image g) := by
      rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
    _ = ∑ B ∈ Finset.univ.powersetCard A.card, ∑ g : S n, F (B.image g) :=
      Finset.sum_congr rfl he
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [permute_mark_sets, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem leaving_image (A : Finset (Fin n)) (g : S n) :
    (A.image g \ A).card = (leavingMarks A g).card := by
  have he : (leavingMarks A g).image g = A.image g \ A := by
    apply Finset.ext
    intro y
    simp only [leavingMarks, Finset.mem_image, Finset.mem_filter, Finset.mem_sdiff]
    constructor
    · rintro ⟨x, ⟨hx, h⟩, rfl⟩
      exact ⟨⟨x,hx,rfl⟩,h⟩
    · rintro ⟨⟨x,hx,rfl⟩,h⟩
      exact ⟨x,⟨hx,h⟩,rfl⟩
  rw [← he, Finset.card_image_of_injective _ g.injective]


private theorem exchanged_sets_bound (A : Finset (Fin n)) (m : ℕ) :
    ((Finset.univ.powersetCard A.card).filter (fun B : Finset (Fin n) => (B \ A).card = m)).card
      ≤ A.card.choose m * (n-A.card).choose m := by
  let s := (Finset.univ.powersetCard A.card).filter (fun B : Finset (Fin n) => (B \ A).card = m)
  let t := (A.powersetCard m).product (Aᶜ.powersetCard m)
  let f := fun B : Finset (Fin n) => (A \ B, B \ A)
  have hf : Set.MapsTo f (s : Set _) (t : Set _) := by
    intro B hB
    obtain ⟨hb,hm⟩ := Finset.mem_filter.mp hB
    apply Finset.mem_product.mpr
    have hcard := (Finset.mem_powersetCard.mp hb).2
    exact ⟨Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset,
      (Finset.card_sdiff_comm hcard.symm).trans hm⟩,
      Finset.mem_powersetCard.mpr ⟨fun _ h => Finset.mem_compl.mpr (Finset.mem_sdiff.mp h).2, hm⟩⟩
  have hinj : Function.Injective f := by
    intro B C h
    have h₁ : A \ B = A \ C := congrArg Prod.fst h
    have h₂ : B \ A = C \ A := congrArg Prod.snd h
    apply Finset.ext
    intro x
    by_cases hx : x ∈ A
    · have he : x ∈ A \ B ↔ x ∈ A \ C := by rw [h₁]
      exact not_iff_not.mp (by simpa only [Finset.mem_sdiff, hx, true_and] using he)
    · have he : x ∈ B \ A ↔ x ∈ C \ A := by rw [h₂]
      simpa [hx] using he
  have ht := Finset.card_le_card_of_injOn f hf hinj.injOn
  have hc : t.card = A.card.choose m * (n-A.card).choose m := by
    exact (Finset.card_product _ _).trans (by
      rw [Finset.card_powersetCard, Finset.card_powersetCard, Finset.card_compl,
        Fintype.card_fin])
  exact ht.trans_eq hc


theorem overlap_weight_sum (A : Finset (Fin n)) (ha : 2 * A.card ≤ n) :
    (n.choose A.card : ℝ) * ∑ g : S n, (overlapWeight A g)^2 ≤
      (Fintype.card (S n) : ℝ) * (A.card + 1 : ℝ) := by
  let N := n - A.card
  let s := Finset.univ.powersetCard A.card (α := Fin n)
  let k := fun B : Finset (Fin n) => (B \ A).card
  let F := fun B : Finset (Fin n) => ((N.choose (k B) : ℝ)⁻¹)^2
  have he (g : S n) : (overlapWeight A g)^2 = F (A.image g) := by
    simp only [F, k, overlapWeight, N, leaving_image]
  simp_rw [he]
  rw [marked_image_average]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  have hmem (B : Finset (Fin n)) (hB : B ∈ s) : k B ∈ Finset.range (A.card + 1) := by
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    exact (Finset.card_le_card Finset.sdiff_subset).trans_eq (Finset.mem_powersetCard.mp hB).2
  rw [← Finset.sum_fiberwise_of_maps_to hmem F]
  calc
    _ ≤ ∑ _ ∈ Finset.range (A.card + 1), (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro m hm
      have hmn : m ≤ N := (Nat.le_of_lt_succ (Finset.mem_range.mp hm)).trans (by
        unfold N; omega)
      have hp : (0 : ℝ) < N.choose m := by exact_mod_cast Nat.choose_pos hmn
      let sf := s.filter fun B => k B = m
      have hc : sf.card ≤ (N.choose m)^2 := by
        rw [sq]
        exact (exchanged_sets_bound A m).trans (Nat.mul_le_mul_right _
          (Nat.choose_le_choose m (by unfold N; omega)))
      calc
        _ = ∑ _ ∈ sf, ((N.choose m : ℝ)⁻¹)^2 := by
          apply Finset.sum_congr rfl
          intro B hB
          unfold F
          rw [(Finset.mem_filter.mp hB).2]
        _ = (sf.card : ℝ) / (N.choose m : ℝ)^2 := by
          rw [Finset.sum_const, nsmul_eq_mul, inv_pow, div_eq_mul_inv]
        _ ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hc)
    _ = _ := by simp


/-- The dimension is bounded from below by the number of supports
divided by the number of possible overlap sizes. -/
theorem support_dimension_bound (i : IrredChar (S n)) (hs : 2 * supportSize i ≤ n) :
    n.choose (supportSize i) ≤ (supportSize i + 1) * Module.finrank ℂ i.rep := by
  obtain ⟨A,hA,h,_⟩ := support_bounds i
  rw [← hA] at hs ⊢
  have ht := (mul_le_mul_of_nonneg_left h
    (Nat.cast_nonneg (α := ℝ) (n.choose A.card))).trans (overlap_weight_sum A hs)
  let _ : Nontrivial i.rep := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (S n))
    (Representation.asModule i.rep.ρ)
  have hd : 0 < (Module.finrank ℂ i.rep : ℝ) := by exact_mod_cast Module.finrank_pos
  rw [← mul_div_assoc, div_le_iff₀ hd, mul_comm (n.choose A.card : ℝ),
    mul_assoc] at ht
  have he := le_of_mul_le_mul_left ht (by positivity : (0 : ℝ) < Fintype.card (S n))
  exact_mod_cast he


end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordSupportSwaps.lean =====
section
/-! A support too large for the binomial argument still forces
independent choices of sign under disjoint transpositions. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}


variable {A : Finset (Fin n)} {x y : Fin n}

theorem swap_mem_markStab (hx : x ∉ A) (hy : y ∉ A) : swap x y ∈ markStab A := by
  rw [mem_markStab]
  exact fun _ hz => swap_apply_of_ne_of_ne (fun h => hx (h ▸ hz)) (fun h => hy (h ▸ hz))

private theorem fixed_from_swaps (V : FDRep ℂ (S n)) (v : V)
    (hf : ∀ x ∉ A, ∀ y ∉ A, x ≠ y → V.ρ (swap x y) v = v) :
    ∀ g ∈ markStab A, V.ρ g v = v := by
  suffices ∀ k, ∀ g ∈ markStab A, g.support.card = k → V.ρ g v = v from
    fun g hg => this _ g hg rfl
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro g hg hk
    by_cases he : ∀ a, g a = a
    · have h : g = 1 := Equiv.ext he
      rw [h, map_one]; rfl
    push Not at he
    obtain ⟨x,hx⟩ := he
    have h₁ : x ∉ A := fun h => hx ((mem_markStab _ _).mp hg x h)
    have h₂ : g x ∉ A := fun h => hx (g.injective ((mem_markStab _ _).mp hg (g x) h))
    have hlt := card_support_swap_mul hx
    rw [hk] at hlt
    have h := ih _ hlt _ ((markStab A).mul_mem (swap_mem_markStab h₁ h₂) hg) rfl
    rw [map_mul, Module.End.mul_apply] at h
    have hh := congrArg (V.ρ (swap x (g x))) h
    rw [← Module.End.mul_apply, ← map_mul, show swap x (g x) * swap x (g x) = 1 from
      by simpa only [swap_inv] using inv_mul_cancel (swap x (g x)), map_one, Module.End.one_apply, hf x h₁ _ h₂ hx.symm] at hh
    exact hh

theorem support_moves_by_swap (i : IrredChar (S n)) (ha : A.card < supportSize i)
    (b : Bool) (v : i.rep) (hv : v ≠ 0) :
    ∃ x ∉ A, ∃ y ∉ A, x ≠ y ∧ twistAction b i.rep (swap x y) v ≠ v := by
  by_contra! hh
  exact (not_le.mpr ha) (supportSize_min i b A
    ⟨v,hv,fixed_from_swaps (twistRep b i.rep) v hh⟩)

theorem outside_swap_conjugate {u w : Fin n} (hx : x ∉ A) (hy : y ∉ A) (hu : u ∉ A)
    (hw : w ∉ A) (hxy : x ≠ y) (huw : u ≠ w) :
    ∃ t ∈ markStab A, t * swap x y = swap u w * t := by
  let s := swap x u
  have hs : s ∈ markStab A := swap_mem_markStab hx hu
  have hsy : s y ∉ A := by
    intro h
    exact hy (by rwa [show y = s y from (s.injective ((mem_markStab _ _).mp hs _ h)).symm])
  let t := swap (s y) w * s
  have htx : t x = u := by
    have h : s x = u := swap_apply_left _ _
    have he : u ≠ s y := h ▸ s.injective.ne hxy
    unfold t
    rw [Perm.mul_apply, h, swap_apply_of_ne_of_ne he huw]
  have hty : t y = w := swap_apply_left _ _
  refine ⟨t, (markStab A).mul_mem (swap_mem_markStab hsy hw) hs, ?_⟩
  rw [← htx, ← hty]
  apply Equiv.ext
  intro z
  simp [Perm.mul_apply, swap_apply_def, apply_ite t]


end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordSwapSplitting.lean =====
section
/-! Split a nonzero subspace into the two signs of one free swap.
Each part remains stable once the two swapped letters are marked. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}


def markedStable (V : FDRep ℂ (S n)) (A : Finset (Fin n)) (U : Submodule ℂ V) : Prop :=
  ∀ g ∈ markStab A, ∀ v ∈ U, V.ρ g v ∈ U

variable {A : Finset (Fin n)} {x y : Fin n} {i : IrredChar (S n)} {U : Submodule ℂ i.rep}

theorem both_swap_signs (ha : A.card < supportSize i) (hu : U ≠ ⊥)
    (hs : markedStable i.rep A U) :
    ∃ x ∉ A, ∃ y ∉ A, x ≠ y ∧
      (∃ v ∈ U, v ≠ (0 : i.rep) ∧ i.rep.ρ (swap x y) v = v) ∧
      (∃ w ∈ U, w ≠ (0 : i.rep) ∧ i.rep.ρ (swap x y) w = -w) := by
  rw [Submodule.ne_bot_iff] at hu
  obtain ⟨v,hv,hv'⟩ := hu
  obtain ⟨x,hx,y,hy,hxy,h₁⟩ := support_moves_by_swap i ha false v hv'
  obtain ⟨u,hu',w,hw,huw,h₂⟩ := support_moves_by_swap i ha true v hv'
  have he : i.rep.ρ (swap x y) v ≠ v := by
    change ((signFactor false (swap x y) : ℂ) • i.rep.ρ (swap x y)) v ≠ v at h₁
    simpa [signFactor] using h₁
  have he' : -i.rep.ρ (swap u w) v ≠ v := by
    change ((signFactor true (swap u w) : ℂ) • i.rep.ρ (swap u w)) v ≠ v at h₂
    simpa [signFactor, signReal, sign_swap huw] using h₂
  have hsq (a b : Fin n) : i.rep.ρ (swap a b) (i.rep.ρ (swap a b) v) = v := by
    rw [← Module.End.mul_apply, ← map_mul, show swap a b * swap a b = 1 by
      simpa only [swap_inv] using inv_mul_cancel (swap a b), map_one, Module.End.one_apply]
  refine ⟨x,hx,y,hy,hxy,?_,?_⟩
  · obtain ⟨t,ht,ht'⟩ := outside_swap_conjugate hu' hw hx hy huw hxy
    let z := v + i.rep.ρ (swap u w) v
    have hz : z ∈ U := U.add_mem hv (hs _ (swap_mem_markStab hu' hw) v hv)
    have hn : z ≠ 0 := by
      intro h
      exact he' (eq_neg_of_add_eq_zero_left h).symm
    refine ⟨i.rep.ρ t z,hs t ht _ hz,?_,?_⟩
    · intro h
      apply hn
      have hh := congrArg (i.rep.ρ t⁻¹) h
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply,
        map_zero] at hh
      exact hh
    · have hm : i.rep.ρ (swap u w) z = z := by
        unfold z
        rw [map_add, hsq, add_comm]
      rw [← Module.End.mul_apply, ← map_mul, ← ht', map_mul, Module.End.mul_apply, hm]
  · refine ⟨i.rep.ρ (swap x y) v - v, U.sub_mem (hs _ (swap_mem_markStab hx hy) v hv) hv,
      sub_ne_zero.mpr he, ?_⟩
    rw [map_sub, hsq, neg_sub]

private theorem swap_commutes (g : S n) (hx : g x = x) (hy : g y = y) :
    g * swap x y = swap x y * g := by
  have h : g * swap x y = swap (g x) (g y) * g := by
    apply Equiv.ext
    intro z
    simp [Perm.mul_apply, swap_apply_def, apply_ite g]
  rwa [hx,hy] at h


theorem swap_split (ha : A.card < supportSize i) (hu : U ≠ ⊥)
    (hs : markedStable i.rep A U) :
    ∃ (B : Finset (Fin n)) (P Q : Submodule ℂ i.rep), B.card ≤ A.card + 2 ∧
      P ≠ ⊥ ∧ Q ≠ ⊥ ∧ markedStable i.rep B P ∧ markedStable i.rep B Q ∧
      Module.finrank ℂ P + Module.finrank ℂ Q ≤ Module.finrank ℂ U := by
  obtain ⟨x,_,y,_,_,⟨v,hv,hv',hp⟩,⟨w,hw,hw',hq⟩⟩ := both_swap_signs ha hu hs
  let B := insert x (insert y A)
  let T := i.rep.ρ (swap x y)
  let P := U ⊓ LinearMap.ker (T - 1)
  let Q := U ⊓ LinearMap.ker (T + 1)
  have memP (a : i.rep) : a ∈ P ↔ a ∈ U ∧ T a = a := by
    simp only [P, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.sub_apply,
      Module.End.one_apply, sub_eq_zero]
  have memQ (a : i.rep) : a ∈ Q ↔ a ∈ U ∧ T a = -a := by
    simp only [Q, Submodule.mem_inf, LinearMap.mem_ker, LinearMap.add_apply,
      Module.End.one_apply, add_eq_zero_iff_eq_neg]
  have hc (g : S n) (hg : g ∈ markStab B) :
      g ∈ markStab A ∧ ∀ a : i.rep, T (i.rep.ρ g a) = i.rep.ρ g (T a) := by
    simp only [B, mem_markStab, Finset.forall_mem_insert] at hg
    refine ⟨(mem_markStab _ _).mpr hg.2.2, ?_⟩
    intro a
    unfold T
    rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← map_mul, ← map_mul,
      swap_commutes g hg.1 hg.2.1]
  refine ⟨B,P,Q,?_,?_,?_,?_,?_,?_⟩
  · exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right (Finset.card_insert_le _ _) _)
  · rw [Submodule.ne_bot_iff]; exact ⟨v,(memP _).mpr ⟨hv,hp⟩,hv'⟩
  · rw [Submodule.ne_bot_iff]; exact ⟨w,(memQ _).mpr ⟨hw,hq⟩,hw'⟩
  · intro g hg a ha'
    obtain ⟨ha₁,ha₂⟩ := (memP _).mp ha'
    exact (memP _).mpr ⟨hs g (hc g hg).1 a ha₁, by rw [(hc g hg).2,ha₂]⟩
  · intro g hg a ha'
    obtain ⟨ha₁,ha₂⟩ := (memQ _).mp ha'
    exact (memQ _).mpr ⟨hs g (hc g hg).1 a ha₁, by rw [(hc g hg).2,ha₂,map_neg]⟩
  · have he : P ⊓ Q = ⊥ := by
      apply (Submodule.eq_bot_iff _).mpr
      intro a h
      have e := ((memP _).mp h.1).2.symm.trans ((memQ _).mp h.2).2
      have hz : (2 : ℂ) • a = 0 := by rw [two_smul, ← sub_neg_eq_add, ← e, sub_self]
      exact (smul_eq_zero.mp hz).resolve_left (by norm_num)
    have hle : P ⊔ Q ≤ U := sup_le inf_le_left inf_le_left
    rw [← Submodule.finrank_sup_add_finrank_inf_eq, (Submodule.finrank_eq_zero.mpr he),
      add_zero]
    exact Submodule.finrank_mono hle


theorem marked_rank_doubling (i : IrredChar (S n)) (k : ℕ)
    (A : Finset (Fin n)) (U : Submodule ℂ i.rep)
    (h : A.card + 2*k ≤ supportSize i + 1) (hu : U ≠ ⊥) (hs : markedStable i.rep A U) :
    2^k ≤ Module.finrank ℂ U := by
  induction k generalizing A U with
  | zero =>
    rw [pow_zero]
    exact Nat.one_le_iff_ne_zero.mpr (mt Submodule.finrank_eq_zero.mp hu)
  | succ k ih =>
    obtain ⟨B,P,Q,hB,hP,hQ,hP',hQ',he⟩ := swap_split (by omega) hu hs
    have hp := ih B P (by omega) hP hP'
    have hq := ih B Q (by omega) hQ hQ'
    rw [pow_succ, mul_two]
    exact (Nat.add_le_add hp hq).trans he

/-- This lower bound holds without any restriction on support size. -/
theorem support_exponential_bound (i : IrredChar (S n)) :
    2 ^ ((supportSize i + 1) / 2) ≤ Module.finrank ℂ i.rep := by
  let _ : Nontrivial i.rep := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (S n))
    (Representation.asModule i.rep.ρ)
  have h := marked_rank_doubling i ((supportSize i + 1) / 2) ∅ ⊤
    (by rw [Finset.card_empty]; omega) top_ne_bot (fun _ _ _ _ => Submodule.mem_top)
  simpa using h


end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordSupportRestriction.lean =====
section
/-! Compress each marked test to maps on the marked letters. The
zero-sum exchange relation recovers its values on all permutations. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}


variable {A : Finset (Fin n)} {φ : S n → ℂ}

theorem marked_relations_sum {ι : Type} [Fintype ι] (f : ι → S n → ℂ)
    (h : ∀ i, MarkedRelations A (f i)) (c : ι → ℂ) :
    MarkedRelations A (fun g => ∑ i, c i * f i g) := by
  constructor
  · intro x hx g
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun i _ => by rw [← Finset.mul_sum, (h i).free_sum x hx, mul_zero]
  · intro g x u hx hu
    exact Finset.sum_congr rfl fun i _ => by rw [(h i).outside g x u hx hu]
  · intro g t ht
    exact Finset.sum_congr rfl fun i _ => by rw [(h i).agree g t ht]

private theorem test_zero (h : MarkedRelations A φ)
    (h₀ : ∀ g : S n, (leavingMarks A g).card = 0 → φ g = 0) :
    ∀ g, φ g = 0 := by
  suffices ∀ m, ∀ g, (leavingMarks A g).card = m → φ g = 0 from fun g => this _ g rfl
  intro m
  induction m with
  | zero => exact h₀
  | succ m ih =>
    intro g hg
    obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (leavingMarks A g).card by omega)
    have he := marked_overlap_recurrence h.free_sum h.outside hx
    have hs : (∑ u ∈ enteringMarks A g, ‖φ (g * swap x u)‖) = 0 := by
      apply Finset.sum_eq_zero
      intro u hu
      rw [ih _ (by rw [exchange_leaving hu, Finset.card_erase_of_mem hx, hg,
        Nat.add_sub_cancel]), norm_zero]
    have hp : (0 : ℝ) < (↑(n - A.card + 1 - (leavingMarks A g).card : ℕ) : ℝ) := by
      have := leaving_bound A g
      exact_mod_cast (show 0 < n - A.card + 1 - (leavingMarks A g).card by omega)
    rw [hs] at he
    exact norm_eq_zero.mp (le_antisymm (nonpos_of_mul_nonpos_right he hp) (norm_nonneg _))

def markRestriction (A : Finset (Fin n)) (φ : S n → ℂ) (p : A → A) : ℂ :=
  if h : ∃ g : S n, ∀ x : A, g x.val = (p x).val then φ h.choose else 0

theorem markRestriction_injective (h : MarkedRelations A φ)
    (h₀ : ∀ p, markRestriction A φ p = 0) : ∀ g, φ g = 0 := by
  apply test_zero h
  intro g hg
  have ht (x : A) : g x.val ∈ A := by
    by_contra hx
    exact (Finset.card_pos.mpr (show (leavingMarks A g).Nonempty from
      ⟨x.val, Finset.mem_filter.mpr ⟨x.property,hx⟩⟩)).ne' hg
  let p : A → A := fun x => ⟨g x.val, ht x⟩
  have he : ∃ t : S n, ∀ x : A, t x.val = (p x).val := ⟨g,fun _ => rfl⟩
  have hz := h₀ p
  rw [markRestriction, dif_pos he] at hz
  exact (h.agree g he.choose (fun x hx => (he.choose_spec ⟨x,hx⟩).symm)).trans hz


theorem restriction_sum_zero {ι : Type} [Fintype ι] (f : ι → S n → ℂ)
    (h : ∀ i, MarkedRelations A (f i)) (c : ι → ℂ)
    (hz : ∑ i, c i • markRestriction A (f i) = 0) :
    ∀ g : S n, ∑ i, c i * f i g = 0 := by
  apply markRestriction_injective (marked_relations_sum f h c)
  intro p
  have he := congrFun hz p
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, markRestriction] at he
  unfold markRestriction
  split
  next hh =>
    simp only [dif_pos hh] at he
    exact he
  · rfl

theorem move_marked_vector (V : FDRep ℂ (S n)) {B : Finset (Fin n)}
    (h : hasMarkedVector V B) (he : B.card = A.card) : hasMarkedVector V A := by
  obtain ⟨v,hv,hfix⟩ := h
  obtain ⟨t,ht⟩ := marks_transitive B A he
  refine ⟨V.ρ t v, ?_, ?_⟩
  · intro hz
    have h₀ := congrArg (V.ρ t⁻¹) hz
    rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply,
      map_zero] at h₀
    exact hv h₀
  · intro g hg
    have hmem : t⁻¹ * (g*t) ∈ markStab B := by
      rw [mem_markStab]
      intro z hz
      have hw := (mem_markStab _ _).mp hg (t z)
        (by rw [← ht]; exact Finset.mem_image_of_mem _ hz)
      rw [Perm.mul_apply, Perm.mul_apply, hw]
      exact Perm.inv_eq_iff_eq.mpr rfl
    have h₁ := congrArg (V.ρ t) (hfix _ hmem)
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left, map_mul,
      Module.End.mul_apply] at h₁
    exact h₁


end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordSupportCount.lean =====
section
/-! Count distinct irreducible characters by minimal support for the
restricted reciprocal-dimension sum. The alphabet of size r gives at
most r^r coordinates for each of the two orientations. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}


variable {ι : Type} [Fintype ι]

private theorem independent_character_rows (j : ι → IrredChar (S n))
    (hj : Function.Injective j) (w : ι → ℂ)
    (h : ∀ g : S n, (∑ i, w i * (j i).val g) = 0) :
    ∀ k, w k = 0 := by
  intro k
  calc
    _ = (Nat.card (S n) : ℂ)⁻¹ * ∑ g : S n, (∑ i, w i * (j i).val g) * (j k).val g⁻¹ := by
      simp only [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm, Finset.mul_sum]
      have he (i : ι) :
          (Nat.card (S n) : ℂ)⁻¹ * (∑ g : S n, w i * ((j i).val g * (j k).val g⁻¹)) =
            if i = k then w i else 0 := by
        rw [← Finset.mul_sum, mul_left_comm, char_pairing]
        by_cases hi : i = k <;> simp [hi, hj.eq_iff]
      simp_rw [he]
      simp
    _ = 0 := by simp [h]

private theorem independent_marked_tests (j : ι → IrredChar (S n))
    (hj : Function.Injective j) (b : Bool) (A : Finset (Fin n)) (f : ι → S n → ℂ)
    (hf : ∀ i, MarkedRelations A (f i))
    (ht : ∀ i, ∀ g : S n, (∑ t : S n, f i (t*g*t⁻¹)) =
      (Fintype.card (S n) : ℂ) * ((signFactor b g : ℂ) * (j i).val g) /
        Module.finrank ℂ (j i).rep) :
    LinearIndependent ℂ (fun i => markRestriction A (f i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let M := (Fintype.card (S n) : ℂ)
  have hm : M ≠ 0 := by unfold M; exact_mod_cast Fintype.card_ne_zero
  let d := fun i => (Module.finrank ℂ (j i).rep : ℂ)
  let w := fun i => c i * M / d i
  have h (g : S n) : (∑ i, w i * (j i).val g) = 0 := by
    have hs : (signFactor b g : ℂ) ≠ 0 := by
      have e := signFactor_sq b g
      exact_mod_cast (show signFactor b g ≠ 0 by intro hz; simp [hz] at e)
    apply mul_left_cancel₀ hs
    rw [mul_zero, Finset.mul_sum]
    calc
      _ = ∑ i, c i * (∑ t : S n, f i (t*g*t⁻¹)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [ht]
        unfold w M d
        ring
      _ = _ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun _ _ => restriction_sum_zero f hf c hc _
  intro i
  have hc₀ := independent_character_rows j hj w h i
  let _ : Nontrivial (j i).rep := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (S n))
    (Representation.asModule (j i).rep.ρ)
  have hd : d i ≠ 0 := by unfold d; exact_mod_cast Module.finrank_pos.ne'
  exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hc₀).resolve_right hd)).resolve_right hm

theorem marked_orientation_count (A : Finset (Fin n)) (b : Bool)
    (s : Finset (IrredChar (S n))) (hs : ∀ i ∈ s,
      A.card = supportSize i ∧ hasMarkedVector (twistRep b i.rep) A) :
    s.card ≤ A.card ^ A.card := by
  have ht (i : s) := marked_test i.val b A (hs _ i.property).1 (hs _ i.property).2
  choose f hf using ht
  have h := independent_marked_tests (fun i : s => i.val) Subtype.val_injective b A f
    (fun i => (hf i).1) (fun i => (hf i).2.2.2)
  have he := h.fintype_card_le_finrank
  rw [Module.finrank_pi, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe] at he
  exact he

theorem support_count_bound (n r : ℕ) (hr : r ≤ n) :
    (Finset.univ.filter (fun i : IrredChar (S n) => supportSize i = r)).card ≤ 2 * r^r := by
  obtain ⟨A,_,_,hA⟩ := Finset.exists_subsuperset_card_eq
    (Finset.empty_subset (Finset.univ : Finset (Fin n))) (by simp : (∅ : Finset (Fin n)).card ≤ r)
    (show r ≤ Finset.univ.card by simpa using hr)
  let s := fun b => Finset.univ.filter (fun i : IrredChar (S n) =>
    A.card = supportSize i ∧ hasMarkedVector (twistRep b i.rep) A)
  have h (b : Bool) : (s b).card ≤ r ^ r := by
    rw [← hA]
    exact marked_orientation_count A b (s b) fun _ hi => (Finset.mem_filter.mp hi).2
  rw [two_mul]
  apply le_trans _ ((Finset.card_union_le (s false) (s true)).trans (Nat.add_le_add (h _) (h _)))
  apply Finset.card_le_card
  intro i hi
  have he := hA.trans (Finset.mem_filter.mp hi).2.symm
  obtain ⟨b,B,hB,hv⟩ := supportSize_spec i
  have hmem : i ∈ s b := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he,
    move_marked_vector _ hv (hB.trans he.symm)⟩
  cases b
  · exact Finset.mem_union_left _ hmem
  · exact Finset.mem_union_right _ hmem


end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordMiddleSupport.lean =====
section
/-! The exponential support bound turns the Féray dimension cutoff
into a uniform polylogarithmic bound on the number of marked letters. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}


/-- For a middle degree the marked set has size at most sixteen times
the square of the binary logarithm. -/
theorem middle_support_le (hn : 2 ≤ n) {i : IrredChar (S n)} (hi : i ∈ middleModes n) :
    (supportSize i : ℝ) ≤ 16 * (Real.logb 2 n)^2 := by
  have hp : 0 < (n : ℝ) := by positivity
  have h := (Finset.mem_filter.mp hi).2.2
  let k := (supportSize i + 1) / 2
  have he : ((2 : ℝ)^k) < largeCutoff n := lt_of_le_of_lt
    (by exact_mod_cast support_exponential_bound i : (2 : ℝ)^k ≤ Module.finrank ℂ i.rep) h
  have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by positivity) he.le
  have htwo : Real.logb 2 2 = 1 := by rw [Real.logb, div_self (Real.log_pos (by norm_num)).ne']
  have hl : 1 ≤ Real.logb 2 n := by
    rw [← htwo]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
  rw [Real.logb_pow, htwo, mul_one, largeCutoff, Real.logb_mul (by positivity) (by positivity),
    Real.logb_rpow_eq_mul_logb_of_pos hp, Real.logb_pow, Nat.cast_ofNat] at hlog
  have hk : (supportSize i : ℝ) ≤ 2 * (k : ℝ) := by
    exact_mod_cast (show supportSize i ≤ 2 * k by unfold k; omega)
  nlinarith

private theorem eventually_log_power (K : ℝ) (hK : 0 < K) (p : ℕ) :
    ∀ᶠ n : ℕ in atTop, K * (Real.log n)^p ≤ n := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_loglog_ratio_le |Real.log K|
      (by positivity : (0 : ℝ) < 1 / ((p : ℝ)+1)),
    hl.eventually_ge_atTop 1, eventually_ge_atTop 2] with n h hn hn'
  change 1 ≤ Real.log n at hn
  have hp : 0 < Real.log n := zero_lt_one.trans_le hn
  rw [div_le_iff₀ hp, div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity)] at h
  rw [← Real.log_le_log_iff (by positivity) (by positivity),
    Real.log_mul hK.ne' (by positivity), Real.log_pow]
  linarith [Real.log_nonneg hn, le_abs_self (Real.log K),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) p) (abs_nonneg (Real.log K))]

theorem eventually_middle_polynomial (K : ℝ) (hK : 0 < K) (p : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ i ∈ middleModes n,
      K * ((supportSize i : ℝ) + 8 * Real.logb 2 n + 1)^p ≤ n := by
  let c := 25 / (Real.log 2)^2
  have hc : 0 < c := by unfold c; positivity
  filter_upwards [eventually_log_power (K * c ^ p) (by positivity) (2 * p),
      eventually_ge_atTop 2] with n h hn
  intro i hi
  have htwo : Real.logb 2 2 = 1 := by rw [Real.logb, div_self (Real.log_pos (by norm_num)).ne']
  have hl : 1 ≤ Real.logb 2 n := by
    rw [← htwo]
    exact Real.logb_le_logb_of_le (by norm_num) (by norm_num) (by exact_mod_cast hn)
  have he : c * (Real.log n)^2 = 25 * (Real.logb 2 n)^2 := by
    unfold c
    rw [Real.logb, div_pow]
    ring
  have hx : (supportSize i : ℝ) + 8 * Real.logb 2 n + 1 ≤ c * (Real.log n)^2 := by
    rw [he]
    nlinarith [middle_support_le hn hi]
  rw [pow_mul, mul_assoc, ← mul_pow] at h
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hx p) hK.le).trans h


end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordSupportWeight.lean =====
section
/-! A summable geometric bound for each support size. Work over
naturals after cubing to keep the fixed two-thirds exponent exact. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}


theorem support_power_bound (i : IrredChar (S n)) (h : 2 * supportSize i ≤ n) :
    n ^ supportSize i ≤ (4 * supportSize i) ^ supportSize i * Module.finrank ℂ i.rep := by
  let r := supportSize i
  have he : n ≤ 2 * (n + 1 - r) := by unfold r; omega
  calc
    n^r ≤ (2 * (n+1-r)) ^ r := Nat.pow_le_pow_left he r
    _ = 2^r * (n+1-r)^r := mul_pow _ _ _
    _ ≤ 2^r * n.descFactorial r := Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial n r)
    _ = 2^r * (r.factorial * n.choose r) := by rw [Nat.descFactorial_eq_factorial_mul_choose]
    _ ≤ 2^r * (r^r * (2^r * Module.finrank ℂ i.rep)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.factorial_le_pow _) ((support_dimension_bound i h).trans
        (Nat.mul_le_mul_right _ Nat.lt_two_pow_self)))
    _ = (4 * r)^r * Module.finrank ℂ i.rep := by
      rw [show 4 * r = (2*2)*r by ring, mul_pow, mul_pow]
      ring

private theorem weight_cube_aux {r : ℕ} (hn : 2 ≤ n) (hr : 3 ≤ r)
    (h : (128*r^5)^2 ≤ n) :
    (128*r^5)^r * n^6 ≤ 31104^3 * (n^r)^2 := by
  by_cases he : r = 3
  · subst r
    ring_nf
    exact le_rfl
  have hr' : 4 ≤ r := by omega
  apply le_trans _ (Nat.le_mul_of_pos_left _ (by decide : 0 < 31104^3))
  apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
  calc
    _ = ((128*r^5)^2)^r * n^12 := by
      rw [mul_pow, ← pow_mul (128*r^5), ← pow_mul (128*r^5), mul_comm r 2, ← pow_mul n]
    _ ≤ n^r * n^12 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h r)
    _ = n^(r + 12) := (pow_add _ _ _).symm
    _ ≤ n^(4*r) := Nat.pow_le_pow_right (by omega) (by omega)
    _ = _ := by ring

theorem weight_cube_bound {r d : ℕ} (hn : 2 ≤ n) (hr : 3 ≤ r)
    (h : (128*r^5)^2 ≤ n) (hd : n^r ≤ (4*r)^r * d) :
    (2^r * r^r * n^2)^3 ≤ 31104^3 * d^2 := by
  apply Nat.le_of_mul_le_mul_right _ (show 0 < ((4*r)^r)^2 by positivity)
  calc
    _ = (128*r^5)^r * n^6 := by
      rw [show (128*r^5)^r = ((2^3) * r^3 * (4*r)^2)^r by ring,
        mul_pow (2^3*r^3), mul_pow (2^3), ← pow_mul (2:ℕ) 3 r, ← pow_mul (4*r) 2 r]
      ring
    _ ≤ 31104^3 * (n^r)^2 := weight_cube_aux hn hr h
    _ ≤ 31104^3 * ((4*r)^r * d)^2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd 2)
    _ = _ := by ring

theorem support_weight_bound {r d : ℕ} (hn : 2 ≤ n) (hr : 3 ≤ r)
    (h : (128*r^5)^2 ≤ n) (hd : n^r ≤ (4*r)^r * d) (hd' : 0 < d) :
    (2:ℝ)^r * (r:ℝ)^r * (n:ℝ)^2 * (d:ℝ)^(-(2/3) : ℝ) ≤ 31104 := by
  have hc : ((2:ℝ)^r * (r:ℝ)^r * (n:ℝ)^2)^3 ≤ 31104^3 * (d:ℝ)^2 := by
    exact_mod_cast weight_cube_bound hn hr h hd
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv,
    div_le_iff₀ (by positivity)]
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 3 ≠ 0)).mp
  rw [mul_pow (31104:ℝ), ← Real.rpow_mul_natCast (by positivity), show (2/3:ℝ) * ↑(3:ℕ) = 2 by norm_num,
    Real.rpow_two]
  exact hc


end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordMiddleSum.lean =====
section
/-! Sum the dimension weights by support size. This supplies the
restricted dimension hypothesis in Féray's four conclusions. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}


theorem eventually_support_small :
    ∀ᶠ n : ℕ in atTop, ∀ i ∈ middleModes n,
      2 * supportSize i ≤ n ∧ (128 * supportSize i ^ 5)^2 ≤ n := by
  filter_upwards [eventually_ge_atTop 2,
    eventually_middle_polynomial 2 (by norm_num) 1,
    eventually_middle_polynomial 16384 (by norm_num) 10] with n hn h₁ h₂
  intro i hi
  have hl : 0 ≤ Real.logb 2 n := Real.logb_nonneg (by norm_num)
    (by exact_mod_cast (show 1 ≤ n by omega))
  have h : (supportSize i : ℝ) ≤ (supportSize i : ℝ) + 8 * Real.logb 2 n + 1 := by linarith
  constructor
  · have he := h₁ i hi
    rw [pow_one] at he
    exact_mod_cast (show 2 * (supportSize i : ℝ) ≤ n by linarith)
  · have he := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h 10)
      (by norm_num : (0 : ℝ) ≤ 16384)).trans (h₂ i hi)
    rw [show (128 * supportSize i ^ 5)^2 = 16384 * supportSize i ^ 10 by ring]
    exact_mod_cast he

private theorem support_slice (hn : 6 ≤ n) (hn' : 2 ≤ n) (hsmall : ∀ i ∈ middleModes n,
    2 * supportSize i ≤ n ∧ (128 * supportSize i ^ 5)^2 ≤ n) (r : ℕ) (hr : r ≤ n) :
    (∑ i ∈ (middleModes n).filter (fun i => supportSize i = r),
      (Module.finrank ℂ i.rep : ℝ) ^ (-(2/3) : ℝ)) ≤
      (62208 / (n : ℝ)^2) * (1/2 : ℝ)^r := by
  let s := (middleModes n).filter (fun i => supportSize i = r)
  by_cases hz : r = 0
  · have he : s = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro i hi
      obtain ⟨hm,he⟩ := Finset.mem_filter.mp hi
      have h := middle_supportSize_ge hn' hm
      omega
    change (∑ i ∈ s, _) ≤ _
    rw [he, Finset.sum_empty]
    positivity
  have hc : (s.card : ℝ) ≤ 2 * (r : ℝ)^r := by
    have hs : s ⊆ Finset.univ.filter (fun i => supportSize i = r) :=
      Finset.filter_subset_filter _ (Finset.subset_univ _)
    exact_mod_cast (Finset.card_le_card hs).trans (support_count_bound n r hr)
  let D := (2:ℝ)^r * (r:ℝ)^r * (n:ℝ)^2
  have hp : 0 < D := by unfold D; positivity
  calc
    _ ≤ ∑ _ ∈ s, 31104 / D := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hm,he⟩ := Finset.mem_filter.mp hi
      obtain ⟨h₁,h₂⟩ := hsmall i hm
      have hd := support_power_bound i h₁
      have h₃ := middle_supportSize_ge hn' hm
      rw [he] at h₂ hd h₃
      have hdim := (noPairVectors_iff (n := n) (by omega) i).mp (Finset.mem_filter.mp hm).2.1
      rw [le_div_iff₀ hp, mul_comm]
      exact support_weight_bound hn' h₃ h₂ hd (by have h := hdim.1; omega)
    _ = (s.card : ℝ) * (31104 / D) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (r:ℝ)^r * (31104 / D) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by
      unfold D
      rw [div_pow, one_pow]
      field_simp
      ring


theorem middle_dimension_estimate : MiddleDimensionEstimate 124416 := by
  filter_upwards [eventually_support_small, eventually_ge_atTop 6] with n h hn
  unfold middleWeight
  have hmem (i : IrredChar (S n)) (_ : i ∈ middleModes n) :
      supportSize i ∈ Finset.range (n+1) :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (supportSize_le i))
  rw [← Finset.sum_fiberwise_of_maps_to hmem]
  apply (Finset.sum_le_sum (fun r hr =>
    support_slice hn (by omega) h r (Nat.le_of_lt_succ (Finset.mem_range.mp hr)))).trans
  rw [← Finset.mul_sum]
  have hg : (∑ r ∈ Finset.range (n+1), (1/2:ℝ)^r) ≤ 2 := by
    have e := geom_sum_mul (1/2:ℝ) (n+1)
    linarith [show 0 ≤ (1/2:ℝ)^(n+1) by positivity]
  exact (mul_le_mul_of_nonneg_left hg (by positivity : (0:ℝ) ≤ 62208/(n:ℝ)^2)).trans_eq
    (by ring)


end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordSupportUpper.lean =====
section
/-! Count the possible images of a fixed marked vector. The rank-one
Schur average shows that these images span the whole representation. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}

private theorem marked_span (V : FDRep ℂ (S n)) [Representation.IsIrreducible V.ρ]
    (b : Bool) (v : V) (f : Module.Dual ℂ V) (hf : f v = 1)
    (U : Submodule ℂ V) (hU : ∀ g : S n, twistAction b V g v ∈ U) :
    U = ⊤ := by
  let _ : Nontrivial V := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (S n))
    (Representation.asModule V.ρ)
  have hd : (Module.finrank ℂ V : ℂ) ≠ 0 := by exact_mod_cast Module.finrank_pos.ne'
  let a := (Fintype.card (S n) : ℂ) / Module.finrank ℂ V
  have ha : a ≠ 0 := div_ne_zero (by exact_mod_cast Fintype.card_ne_zero) hd
  apply Submodule.eq_top_iff'.mpr
  intro w
  have h := congrArg (fun T : Module.End ℂ V => T w) (marked_twist_schur V b (f.smulRight v))
  simp only [LinearMap.sum_apply, Module.End.mul_apply, LinearMap.smulRight_apply,
    map_smul, LinearMap.trace_smulRight, hf, mul_one, LinearMap.smul_apply,
    Module.End.one_apply] at h
  have hw : a • w ∈ U := by
    unfold a
    rw [← h]
    exact Submodule.sum_mem U fun t _ => U.smul_mem _ (hU t)
  simpa only [inv_smul_smul₀ ha] using U.smul_mem a⁻¹ hw

theorem support_dimension_upper (i : IrredChar (S n)) :
    Module.finrank ℂ i.rep ≤ n ^ supportSize i := by
  obtain ⟨b, A, hA, hv⟩ := supportSize_spec i
  obtain ⟨v,f,hf,_,hs,_⟩ := marked_normalization hv
  let V := twistRep b i.rep
  let res : S n → (A → Fin n) := fun g x => g x
  let F : (A → Fin n) → V := fun u =>
    if h : ∃ g, res g = u then V.ρ h.choose v else 0
  have he (g : S n) : F (res g) = V.ρ g v := by
    have ht : ∃ t, res t = res g := ⟨g,rfl⟩
    unfold F
    rw [dif_pos ht]
    have hm : g⁻¹ * ht.choose ∈ markStab A := by
      rw [mem_markStab]
      intro x hx
      have hx' : ht.choose x = g x := congrFun ht.choose_spec ⟨x,hx⟩
      rw [Perm.mul_apply, hx']
      exact Perm.inv_eq_iff_eq.mpr rfl
    have hk := congrArg (V.ρ g) (hs _ hm)
    change V.ρ g (V.ρ (g⁻¹ * ht.choose) v) = V.ρ g v at hk
    rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left] at hk
    exact hk
  have hx (g : S n) : V.ρ g v ∈ Submodule.span ℂ (Set.range F) :=
    Submodule.subset_span (Set.mem_range.mpr ⟨res g, he g⟩)
  have hu : Submodule.span ℂ (Set.range F) = ⊤ :=
    marked_span i.rep b v f hf (Submodule.span ℂ (Set.range F)) hx
  have hc : Module.finrank ℂ (Submodule.span ℂ (Set.range F)) ≤
      Fintype.card (A → Fin n) := finrank_range_le_card F
  rw [hu, finrank_top, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, hA] at hc
  exact hc


end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordConjugateOverlap.lean =====
section
/-! Turn the conjugate average of the normalized character into a sum
over subsets. Each subset is weighted by its number of exits. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}

theorem overlap_conjugate (A : Finset (Fin n)) (g t : S n) :
    overlapWeight A (t*g*t⁻¹) = overlapWeight (A.image (⇑t⁻¹)) g := by
  have he (x : Fin n) : x ∈ A.image (⇑t⁻¹) ↔ t x ∈ A := by
    simp only [Finset.mem_image, Perm.inv_eq_iff_eq]
    simp
  have hi : (leavingMarks (A.image (⇑t⁻¹)) g).image t = leavingMarks A (t*g*t⁻¹) := by
    apply Finset.ext
    intro x
    rw [Finset.mem_image]
    unfold leavingMarks
    rw [Finset.mem_filter]
    simp only [Finset.mem_filter, Perm.mul_apply, he]
    constructor
    · rintro ⟨y,⟨h₁,h₂⟩,rfl⟩
      simpa using And.intro h₁ h₂
    · rintro ⟨h₁,h₂⟩
      refine ⟨t⁻¹ x, ⟨?_, h₂⟩, ?_⟩ <;> simp [h₁]
  rw [overlapWeight, overlapWeight, ← hi, Finset.card_image_of_injective _ t.injective,
    Finset.card_image_of_injective _ t⁻¹.injective]

theorem support_trace_bound (i : IrredChar (S n)) (g : S n) :
    (n.choose (supportSize i) : ℝ) * ‖i.val g‖ ≤ (Module.finrank ℂ i.rep : ℝ) *
      ∑ B ∈ Finset.univ.powersetCard (supportSize i), overlapWeight B g := by
  obtain ⟨A,hA,_,h⟩ := support_bounds i
  rw [← hA]
  have he : (∑ t : S n, overlapWeight A (t*g*t⁻¹)) =
      ∑ t : S n, overlapWeight (A.image t) g :=
    Fintype.sum_equiv (Equiv.inv _) _ _ (fun t => overlap_conjugate A g t)
  have ht := mul_le_mul_of_nonneg_left (h g) (Nat.cast_nonneg (α := ℝ) (n.choose A.card))
  have ha := marked_image_average A (fun B => overlapWeight B g)
  let _ : Nontrivial i.rep := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (S n))
    (Representation.asModule i.rep.ρ)
  have hd : 0 < (Module.finrank ℂ i.rep : ℝ) := by exact_mod_cast Module.finrank_pos
  rw [he, ha, ← mul_div_assoc, div_le_iff₀ hd, mul_left_comm, mul_assoc,
    mul_comm _ (Module.finrank ℂ i.rep : ℝ)] at ht
  exact le_of_mul_le_mul_left ht (by positivity : (0:ℝ) < Fintype.card (S n))


end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordMarkedRuns.lean =====
section
/-! A starting point in a marked set reaches either an exit or a
representative of its cycle before visiting more points than the size
of the set. An exit is the last marked point of a run. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}

def cycleAnchors (g : S n) : Finset (Fin n) :=
  Finset.univ.image (fun q : Quotient (SameCycle.setoid g) => q.out)

theorem cycleAnchors_card (g : S n) : (cycleAnchors g).card ≤ cycleCount g := by
  unfold cycleAnchors cycleCount
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  exact Finset.card_image_le

private theorem anchor_or_exit (g : S n) (A : Finset (Fin n)) (x : Fin n) :
    ∃ k : ℕ, (g^k) x ∈ leavingMarks A g ∪ cycleAnchors g := by
  let q := Quotient.mk (SameCycle.setoid g) x
  have he : g.SameCycle q.out x := Quotient.mk_out (s := SameCycle.setoid g) x
  obtain ⟨j,_,_,hj⟩ := SameCycle.exists_pow_eq g he.symm
  exact ⟨j, Finset.mem_union_right _ (hj.symm ▸
    (Finset.mem_image_of_mem (fun p : Quotient (SameCycle.setoid g) => p.out)
      (Finset.mem_univ q)))⟩

private theorem first_visit {g : S n} {x : Fin n} {E : Finset (Fin n)}
    (h : ∃ k : ℕ, (g^k) x ∈ E) {i j : ℕ} (hij : i < j) (hj : j ≤ Nat.find h) :
    (g^i) x ≠ (g^j) x := by
  intro he
  let m := Nat.find h - j
  apply Nat.find_min h (show m + i < Nat.find h by unfold m; omega)
  rw [pow_add, Perm.mul_apply, he, ← Perm.mul_apply, ← pow_add,
    show m + j = Nat.find h by unfold m; omega]
  exact Nat.find_spec h

theorem marked_run (g : S n) (A : Finset (Fin n)) {x : Fin n} (hx : x ∈ A) :
    ∃ k < A.card, (g^k) x ∈ leavingMarks A g ∪ cycleAnchors g := by
  have h := anchor_or_exit g A x
  let k := Nat.find h
  have hm : ∀ j ≤ k, (g^j) x ∈ A := by
    intro j
    induction j with
    | zero => simpa
    | succ j ih =>
      intro hj
      rw [pow_succ', Perm.mul_apply]
      by_contra h₀
      exact Nat.find_min h (show j < k from hj) (Finset.mem_union_left _
        (Finset.mem_filter.mpr ⟨ih (by omega),h₀⟩))
  have hc : (Finset.range (k+1)).card ≤ A.card := by
    apply Finset.card_le_card_of_injOn (fun i : ℕ => (g^i) x)
    · exact fun j hj => hm j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    · intro i hi j hj he
      rcases lt_trichotomy i j with hlt | h₀ | hgt
      · exact False.elim (first_visit h hlt (Nat.le_of_lt_succ (Finset.mem_range.mp hj)) he)
      · exact h₀
      · exact False.elim (first_visit h hgt (Nat.le_of_lt_succ (Finset.mem_range.mp hi)) he.symm)
  rw [Finset.card_range] at hc
  exact ⟨k,hc,Nat.find_spec h⟩


end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordRunCount.lean =====
section
/-! Count marked sets by first choosing their exits. For fixed exits
all marks are in a small set of predecessors. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}

def runPool (g : S n) (r : ℕ) (E : Finset (Fin n)) : Finset (Fin n) :=
  (Finset.range r ×ˢ (E ∪ cycleAnchors g)).image
    (fun p => (g^p.1)⁻¹ p.2)

theorem runPool_card (g : S n) (r : ℕ) (E : Finset (Fin n)) :
    (runPool g r E).card ≤ r * (E.card + cycleCount g) := by
  apply Finset.card_image_le.trans
  rw [Finset.card_product, Finset.card_range]
  exact Nat.mul_le_mul_left _ ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left (cycleAnchors_card g) _))

theorem runPool_contains (g : S n) (A : Finset (Fin n)) :
    A ⊆ runPool g A.card (leavingMarks A g) := by
  intro x hx
  obtain ⟨k,hk,h⟩ := marked_run g A hx
  exact Finset.mem_image.mpr ⟨(k,(g^k) x),
    Finset.mem_product.mpr ⟨Finset.mem_range.mpr hk,h⟩, Perm.inv_eq_iff_eq.mpr rfl⟩

def exitSets (g : S n) (r m : ℕ) : Finset (Finset (Fin n)) :=
  (Finset.univ.powersetCard r).filter (fun B => (leavingMarks B g).card = m)

theorem exitSets_bound (g : S n) (r m : ℕ) :
    (exitSets g r m).card ≤ (r * (m + cycleCount g))^r * n^m := by
  let f := fun B => leavingMarks B g
  let t := Finset.univ.powersetCard m (α := Fin n)
  have hf (B) (hB : B ∈ exitSets g r m) : f B ∈ t :=
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hB).2⟩
  have ht : t.card ≤ n^m := by
    rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    exact Nat.choose_le_pow _ _
  apply le_trans _ (Nat.mul_le_mul_left _ ht)
  apply Finset.card_le_mul_card_image_of_maps_to hf
  intro E hE
  have hs : ((exitSets g r m).filter (fun B => f B = E)) ⊆
      (runPool g r E).powersetCard r := by
    intro B hB
    obtain ⟨hb,he⟩ := Finset.mem_filter.mp hB
    have hr := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hb).1).2
    exact Finset.mem_powersetCard.mpr ⟨by rw [← hr, ← he]; exact runPool_contains g B, hr⟩
  refine (Finset.card_le_card hs).trans ?_
  rw [Finset.card_powersetCard]
  apply (Nat.choose_le_pow _ _).trans
  have h := runPool_card g r E
  rw [(Finset.mem_powersetCard.mp hE).2] at h
  exact Nat.pow_le_pow_left h r


end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordExitWeights.lean =====
section
/-! The reciprocal binomial weight pays for the labels of the exits.
This leaves a bound depending only on support size and cycle count. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}

theorem label_cost {r a m : ℕ} (hn : 4*r ≤ n) (hr : 0 < r) (ha : a ≤ r) (hm : m ≤ r) :
    n^m ≤ (2*r)^r * (n-a).choose m := by
  have he : n ≤ 2 * (n-a + 1 - m) := by omega
  calc
    n^m ≤ (2 * (n-a + 1 - m))^m := Nat.pow_le_pow_left he m
    _ = 2^m * (n-a + 1 - m)^m := mul_pow _ _ _
    _ ≤ 2^m * (n-a).descFactorial m :=
      Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial _ _)
    _ = 2^m * (m.factorial * (n-a).choose m) := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]
    _ ≤ 2^m * (r^m * (n-a).choose m) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _
      ((Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left hm _)))
    _ = (2*r)^m * (n-a).choose m := by rw [mul_pow, mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hm)

theorem exitSets_paid (g : S n) {r m : ℕ} (hn : 4*r ≤ n) (hr : 0 < r) (hm : m ≤ r) :
    (exitSets g r m).card ≤ (2 * (r + cycleCount g + 1)^3)^r * (n-r).choose m := by
  let P := r + cycleCount g + 1
  have he : r * (m + cycleCount g) * (2*r) ≤ 2 * P^3 := by
    have hs : r ≤ P := by unfold P; omega
    have ht : m + cycleCount g ≤ P := by unfold P; omega
    exact (Nat.mul_le_mul (Nat.mul_le_mul hs ht) (Nat.mul_le_mul_left 2 hs)).trans_eq (by ring)
  apply (exitSets_bound g r m).trans
  apply (Nat.mul_le_mul_left _ (label_cost hn hr le_rfl hm)).trans
  rw [← mul_assoc, ← mul_pow]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left he _)

theorem exit_weight_sum (g : S n) {r m : ℕ} (hn : 4*r ≤ n) (hr : 0 < r) (hm : m ≤ r) :
    (∑ B ∈ exitSets g r m, overlapWeight B g) ≤
      ((2 * (r + cycleCount g + 1)^3)^r : ℕ) := by
  have hp : 0 < ((n-r).choose m : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  calc
    _ = ∑ _ ∈ exitSets g r m, ((n-r).choose m : ℝ)⁻¹ := by
      apply Finset.sum_congr rfl
      intro B hB
      obtain ⟨hb,he⟩ := Finset.mem_filter.mp hB
      rw [overlapWeight, (Finset.mem_powersetCard.mp hb).2, he]
    _ = ((exitSets g r m).card : ℝ) / (n-r).choose m := by
      rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
    _ ≤ _ := (div_le_iff₀ hp).mpr (by exact_mod_cast exitSets_paid g hn hr hm)

theorem run_weight_sum (g : S n) {r : ℕ} (hn : 4*r ≤ n) (hr : 0 < r) :
    (∑ B ∈ Finset.univ.powersetCard r, overlapWeight B g) ≤
      ((4 * (r + cycleCount g + 1)^3)^r : ℕ) := by
  have hmem (B : Finset (Fin n)) (hB : B ∈ Finset.univ.powersetCard r) :
      (leavingMarks B g).card ∈ Finset.range (r+1) := by
    apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    exact (Finset.card_le_card (Finset.filter_subset _ B)).trans_eq
      (Finset.mem_powersetCard.mp hB).2
  rw [← Finset.sum_fiberwise_of_maps_to hmem]
  apply (Finset.sum_le_sum (fun m hm =>
    exit_weight_sum g hn hr (Nat.le_of_lt_succ (Finset.mem_range.mp hm)))).trans
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have h : (r+1) * (2 * (r + cycleCount g + 1)^3)^r ≤
      (4 * (r + cycleCount g + 1)^3)^r := by
    apply (Nat.mul_le_mul_right _ (show r+1 ≤ 2^r from Nat.lt_two_pow_self)).trans
    rw [← mul_pow, ← mul_assoc]
    exact le_rfl
  exact_mod_cast h


end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordSupportCharacter.lean =====
section
/-! Character growth in terms of the least number of marked letters and
the cycle count. Both orientations and all cycle types are included. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}

theorem support_character_bound (i : IrredChar (S n)) (g : S n)
    (hn : 4 * supportSize i ≤ n) (hr : 0 < supportSize i) :
    ‖i.val g‖ ≤ ((8 * (supportSize i + cycleCount g + 1)^4) ^ supportSize i : ℕ) := by
  let r := supportSize i
  let P := r + cycleCount g + 1
  let W := (4*P^3)^r
  have hd : Module.finrank ℂ i.rep ≤ (2*r)^r * n.choose r :=
    (support_dimension_upper i).trans (label_cost (a := 0) hn hr (Nat.zero_le r) le_rfl)
  have hc : Module.finrank ℂ i.rep * W ≤ n.choose r * (8*P^4)^r := by
    have h : 2*r * (4*P^3) ≤ 8*P^4 :=
      (Nat.mul_le_mul_right (4*P^3) (Nat.mul_le_mul_left 2
        (show r ≤ P by unfold P; omega))).trans_eq (by ring)
    apply (Nat.mul_le_mul_right W hd).trans
    unfold W
    rw [mul_comm ((2*r)^r), mul_assoc, ← mul_pow]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h r)
  have hp : (0 : ℝ) < n.choose r := by
    exact_mod_cast Nat.choose_pos (show r ≤ n by unfold r; omega)
  apply le_of_mul_le_mul_left _ hp
  apply (support_trace_bound i g).trans
  apply (mul_le_mul_of_nonneg_left (run_weight_sum g hn hr) (Nat.cast_nonneg _)).trans
  exact_mod_cast hc


end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordSupportSixth.lean =====
section
/-! Compare the polynomial cost of locating the marks with the sixth
root of the dimension. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}

private theorem sixth_cost {r P d : ℕ} (hr : 0 < r) (hP : r ≤ P)
    (hp : 4 * 8^6 * P^25 ≤ n) (hd : n^r ≤ (4*r)^r * d) :
    ((8*P^4)^r)^6 ≤ d := by
  have h : (8*P^4)^6 * (4*r) ≤ n := by
    apply le_trans _ hp
    apply (Nat.mul_le_mul_left ((8*P^4)^6) (Nat.mul_le_mul_left 4 hP)).trans
    rw [mul_pow, ← pow_mul, show 25 = 4*6 + 1 by decide, pow_succ]
    exact le_of_eq (by ring)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (4*r)^r by positivity)
  rw [← pow_mul, mul_comm r 6, pow_mul, ← mul_pow]
  exact (Nat.pow_le_pow_left h r).trans (hd.trans_eq (mul_comm _ _))

private theorem real_sixth_le {m d : ℕ} (h : m^6 ≤ d) :
    (m:ℝ) ≤ (d:ℝ)^(1/6 : ℝ) := by
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by decide : 6 ≠ 0)).mp
  rw [← Real.rpow_mul_natCast (by positivity), show (1/6:ℝ) * ↑(6:ℕ) = 1 by norm_num,
    Real.rpow_one]
  exact_mod_cast h

theorem support_character_sixth (i : IrredChar (S n)) (g : S n)
    (hn : 4 * supportSize i ≤ n) (hr : 0 < supportSize i)
    (hp : 4 * 8^6 * (supportSize i + cycleCount g + 1)^25 ≤ n) :
    ‖i.val g‖ ≤ (Module.finrank ℂ i.rep : ℝ) ^ (1/6 : ℝ) :=
  (support_character_bound i g hn hr).trans (real_sixth_le
    (sixth_cost hr (by omega) hp (support_power_bound i (by omega))))


end
end FerayConjugatePowerWord.Mixture
end

-- ===== from lean/Conjectures/FerayWordConclusions.lean =====
section
/-! Unconditional forms of the four posted conclusions for the Féray
conjugate-power word. The dimension and character estimates used below
are internal theorems. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}

theorem middle_sixth_eventually : ∀ᶠ n : ℕ in atTop, middleSixth n := by
  filter_upwards [eventually_ge_atTop 2,
    eventually_middle_polynomial 4 (by norm_num) 1,
    eventually_middle_polynomial (4 * 8^6) (by positivity) 25] with n hn h₁ h₂
  intro i hi c hc
  have he : (cycleCount c : ℝ) ≤ 4 * Real.logb 2 n := by
    simpa [typical, exceptional] using hc
  have hs : (cycleCount (c^2) : ℝ) ≤ 2 * cycleCount c := by
    exact_mod_cast cycleCount_square_le c
  have hr : 0 < supportSize i := by
    have h := middle_supportSize_ge hn hi
    omega
  have h₀ : 0 ≤ Real.logb 2 n :=
    Real.logb_nonneg (by norm_num) (by exact_mod_cast (show 1 ≤ n by omega))
  have hn' : 4 * supportSize i ≤ n := by
    have h := h₁ i hi
    rw [pow_one] at h
    exact_mod_cast (show 4 * (supportSize i : ℝ) ≤ n by linarith)
  have h (g : S n) (hg : (cycleCount g : ℝ) ≤ 8 * Real.logb 2 n) :
      ‖i.val g‖ ≤ (Module.finrank ℂ i.rep : ℝ) ^ (1/6 : ℝ) := by
    apply support_character_sixth i g hn' hr
    have ht : (supportSize i : ℝ) + cycleCount g + 1 ≤
        (supportSize i : ℝ) + 8 * Real.logb 2 n + 1 := by linarith
    have hp := (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ht 25)
      (show (0:ℝ) ≤ 4 * 8^6 by positivity)).trans (h₂ i hi)
    exact_mod_cast hp
  exact ⟨h _ (by linarith), h _ (by linarith)⟩

open MeasureTheory
open scoped Topology

theorem sharp_rate :
    ∃ (C : ℝ) (N : ℕ), 0 < C ∧ 2 ≤ N ∧ ∀ n ≥ N,
      |wordTV n - Real.exp (-1) / ((n : ℝ)-1)| ≤ C / (n : ℝ)^2 :=
  sharp_rate_of_middle_estimates middle_sixth_eventually middle_dimension_estimate

theorem total_variation_mixing : Tendsto wordTV atTop (𝓝 0) :=
  wordTV_of_middle_estimates middle_sixth_eventually middle_dimension_estimate

theorem marked_cycle_uniform (x : ℝ) :
    Tendsto (fun n => markedCycleCDF n x) atTop (𝓝 (min 1 (max 0 x))) :=
  marked_cycle_of_middle_estimates middle_sixth_eventually middle_dimension_estimate x

theorem ranked_cycles_poisson_dirichlet (f : BoundedContinuousFunction (ℕ → ℝ) ℝ) :
    Tendsto (fun n : ℕ => ∑ π : S (n+1), wordMass (n+1) π * f (rankedCycles n π))
      atTop (𝓝 (∫ u, f (rankedSticks u) ∂(Measure.infinitePi (fun _ : ℕ => unitUniform)))) :=
  ranked_cycles_of_middle_estimates middle_sixth_eventually middle_dimension_estimate f


end
end FerayConjugatePowerWord.Mixture
end
open Prove2MeConjugatePower

open scoped BigOperators

-- ===== bridge to the platform statement (new, written for this port) =====
theorem solution (f : BoundedContinuousFunction (ℕ → ℝ) ℝ) :
    Filter.Tendsto (fun n : ℕ => ∑ π : Perm (n+1), wordMass (n+1) π * f (rankedCycles n π))
      Filter.atTop
      (nhds (∫ u, f (rankedSticks u)
        ∂(MeasureTheory.Measure.infinitePi (fun _ : ℕ => unitUniform)))) :=
  FerayConjugatePowerWord.Mixture.ranked_cycles_poisson_dirichlet f
