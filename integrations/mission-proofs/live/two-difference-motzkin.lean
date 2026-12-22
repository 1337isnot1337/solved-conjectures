import Mathlib
import Definitions.Def_Prove2MeCompactTwoDifferenceDensity

/-
Ported from 1337isnot1337/solved-conjectures, commit 63769c6281f5d47c3a71d7af4c062648b277f25b
(https://github.com/1337isnot1337/solved-conjectures), curated by OpenAI Codex and Cinna Davis
(results/two-difference-motzkin). The problem is the two-difference case of Problem 1.1 of
Candela, Chamizo and Cordoba. The merged closure of lean/Conjectures/MotzkinCompact.lean has two
parts under two licences:

* the repository's modules (Motzkin*, Haralambis*, Loneliness) under its MIT License (below);
* the sixteen modules lean/Conjectures/MotzkinImported/*.lean, ported by the repository from the
  FormalFrontier projects restricted-product-duality (commit df6cc0bb), group-theory (commit
  221983a8) and complex-analysis (commit ec0323f8) (https://github.com/FormalFrontier; authors:
  Formal Frontier Agents; SPDX-License-Identifier: Apache-2.0), used under the Apache License,
  Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0). These were modified (import paths by
  the repository; here as described below).

MIT License (for the repository part):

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

Changes for Prove2Me: all modules merged into one file in dependency order (imports removed, each
module wrapped in its own `section`); `set_option autoImplicit false` added; backports
`ite_eq_left/right` -> `if_pos/if_neg`, `dite_eq_left/right` -> `dif_pos/dif_neg`, and in the
imported Stone-Weierstrass step `ContinuousMap.subtypeVal (Metric.sphere 0 1)` replaced by the
explicit continuous coercion `Circle → ℂ`. New: the namespace `MotzkinBridge` (the platform's
`Avoids` with differences `y - x` agrees with the source's `x + a ∉ A`; continuous additive
homomorphisms to `UnitAddCircle` are `ContinuousAddMonoidHom`s) and the final `solution`, which
applies `Motzkin.compact_two_difference_theorem`.
-/

set_option autoImplicit false

-- ===== from lean/Conjectures/MotzkinBoxes.lean =====
section
/-! Interior boxes in a finitely generated abelian group project injectively
to a finite quotient. A bounded generator cannot create a wrapped edge. -/
namespace Motzkin

variable {F I : Type*} [AddCommGroup F]

def boxQuotient (n : ℕ) : (F × (I → ℤ)) →+ (F × (I → ZMod n)) where
  toFun x := (x.1,fun i => (x.2 i : ZMod n))
  map_zero' := by
    apply Prod.ext
    · rfl
    · funext i
      exact Int.cast_zero
  map_add' x y := by
    apply Prod.ext
    · rfl
    · funext i
      exact Int.cast_add _ _

theorem boxQuotient_surjective (n : ℕ) [NeZero n] :
    Function.Surjective (boxQuotient (F:=F) (I:=I) n) := by
  intro y
  refine ⟨(y.1,fun i => (y.2 i).val),?_⟩
  apply Prod.ext
  · rfl
  · funext i
    change (((y.2 i).val:ℤ):ZMod n)=y.2 i
    rw [Int.cast_natCast,ZMod.natCast_zmod_val]

def boxLift (L : ℕ) {m : ℕ} (x : F × (I → Fin m)) : F × (I → ℤ) :=
  (x.1,fun i => (x.2 i:ℕ)+(L:ℤ))

def boxProject (L m : ℕ) (x : F × (I → Fin m)) : F × (I → ZMod (m+2*L)) :=
  boxQuotient (m+2*L) (boxLift L x)

omit [AddCommGroup F] in
theorem boxLift_injective (L : ℕ) (m : ℕ) :
    Function.Injective (boxLift (F:=F) (I:=I) L (m:=m)) := by
  intro x y hxy
  apply Prod.ext
  · have hfirst := congrArg (fun z : F × (I → ℤ) => z.1) hxy
    exact hfirst
  · funext i
    apply Fin.ext
    have hi := congrFun (congrArg Prod.snd hxy) i
    change ((x.2 i:ℕ):ℤ)+L=((y.2 i:ℕ):ℤ)+L at hi
    omega

/-- Equality after reducing an interior edge modulo the box period already
holds before reduction. Both endpoints may lie anywhere in the interior. -/
theorem boxLift_eq_of_project_step (L m : ℕ) (δ : F × (I → ℤ))
    (hδ : ∀ i, |δ.2 i| ≤ (L:ℤ)) (x y : F × (I → Fin m))
    (h : boxProject L m y = boxProject L m x + boxQuotient (m+2*L) δ) :
    boxLift L y = boxLift L x+δ := by
  apply Prod.ext
  · have hfirst := congrArg (fun z : F × (I → ZMod (m+2*L)) => z.1) h
    exact hfirst
  · funext i
    have hi := congrFun (congrArg Prod.snd h) i
    change (((y.2 i:ℕ)+(L:ℤ):ℤ):ZMod (m+2*L)) =
      (((x.2 i:ℕ)+(L:ℤ):ℤ):ZMod (m+2*L))+(δ.2 i:ZMod (m+2*L)) at hi
    rw [← Int.cast_add,ZMod.intCast_eq_intCast_iff'] at hi
    have hx := (x.2 i).isLt
    have hy := (y.2 i).isLt
    have hd := abs_le.mp (hδ i)
    rw [Int.emod_eq_of_lt (by omega) (by omega),
      Int.emod_eq_of_lt (by omega) (by omega)] at hi
    exact hi

theorem boxProject_injective (L m : ℕ) :
    Function.Injective (boxProject (F:=F) (I:=I) L m) := by
  intro x y hxy
  apply boxLift_injective L m
  have h := boxLift_eq_of_project_step L m (0 : F × (I → ℤ))
    (by intro i; simp) y x (by simpa only [map_zero,add_zero] using hxy)
  simpa only [add_zero] using h

omit [AddCommGroup F] in
theorem box_index_card [Fintype F] [Fintype I] [DecidableEq I] (m : ℕ) :
    Fintype.card (F × (I → Fin m)) = Fintype.card F*m^Fintype.card I := by
  simp only [Fintype.card_prod,Fintype.card_fun,Fintype.card_fin]

omit [AddCommGroup F] in
theorem box_quotient_card [Fintype F] [Fintype I] [DecidableEq I] (n : ℕ) [NeZero n] :
    Fintype.card (F × (I → ZMod n)) = Fintype.card F*n^Fintype.card I := by
  simp only [Fintype.card_prod,Fintype.card_fun,ZMod.card]

end Motzkin
end

-- ===== from lean/Conjectures/MotzkinMeasure.lean =====
section
/-! Haar-measure bounds and finite-window averaging for two forbidden
differences. These statements use actual measurable sets and probability measures. -/
namespace Motzkin

open MeasureTheory
open MeasureTheory.Measure
open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G]

def Avoids (A : Set G) (a b : G) : Prop :=
  ∀ x ∈ A, x+a ∉ A ∧ x+b ∉ A

noncomputable def indicator (A : Set G) : G → ℝ := A.indicator (fun _ => 1)

omit [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G] in
@[simp] theorem indicator_of_mem {A : Set G} {x : G} (hx : x ∈ A) :
    indicator A x = 1 := Set.indicator_of_mem hx _

omit [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G] in
@[simp] theorem indicator_of_not_mem {A : Set G} {x : G} (hx : x ∉ A) :
    indicator A x = 0 := Set.indicator_of_notMem hx _

omit [MeasurableSpace G] [MeasurableAdd G] in
theorem avoiding_indicator_le {A : Set G} {a : G}
    (ha : ∀ x ∈ A, x+a ∉ A) (x : G) :
    indicator A x+indicator A (a+x) ≤ 1 := by
  by_cases hx : x ∈ A
  · have hn : a+x ∉ A := by simpa only [add_comm a x] using ha x hx
    rw [indicator_of_mem hx,indicator_of_not_mem hn]
    norm_num
  · rw [indicator_of_not_mem hx,zero_add]
    by_cases ht : a+x ∈ A
    · rw [indicator_of_mem ht]
    · rw [indicator_of_not_mem ht]
      norm_num

omit [AddCommGroup G] [MeasurableAdd G] in
theorem integrable_indicator (μ : Measure G) [IsFiniteMeasure μ]
    {A : Set G} (hA : MeasurableSet A) : Integrable (indicator A) μ :=
  (integrable_const (1:ℝ)).indicator hA

omit [AddCommGroup G] [MeasurableAdd G] in
theorem integral_indicator (μ : Measure G) {A : Set G} (hA : MeasurableSet A) :
    ∫ x, indicator A x ∂μ = μ.real A := integral_indicator_one hA

/-- One forbidden translation already imposes the universal one-half bound. -/
theorem avoiding_measure_le_half (μ : Measure G) [IsProbabilityMeasure μ]
    [IsAddLeftInvariant μ] {A : Set G} (hA : MeasurableSet A) {a : G}
    (ha : ∀ x ∈ A, x+a ∉ A) : μ.real A ≤ 1/2 := by
  have hi := integrable_indicator μ hA
  have ht := hi.comp_add_left a
  have hb := integral_mono (hi.add ht) (integrable_const (1:ℝ))
    (avoiding_indicator_le ha)
  change (∫ x, indicator A x+indicator A (a+x) ∂μ) ≤ (∫ _ : G, (1:ℝ) ∂μ) at hb
  rw [MeasureTheory.integral_add hi ht,
    integral_add_left_eq_self (indicator A) a,integral_indicator μ hA] at hb
  have hc : (∫ _ : G, (1:ℝ) ∂μ) = 1 := by simp
  rw [hc] at hb
  linarith

noncomputable def translatedCount (A : Set G) (B : Finset G) (t : G) : ℕ := by
  classical
  exact (B.filter (fun b => b+t ∈ A)).card

omit [MeasurableSpace G] [MeasurableAdd G] in
theorem translatedCount_eq_sum (A : Set G) (B : Finset G) (t : G) :
    (translatedCount A B t : ℝ) = ∑ b ∈ B, indicator A (b+t) := by
  classical
  simp only [translatedCount,Finset.card_filter,indicator,Set.indicator_apply]
  push_cast
  rfl

theorem integrable_translatedCount (μ : Measure G) [IsFiniteMeasure μ]
    [IsAddLeftInvariant μ] {A : Set G} (hA : MeasurableSet A) (B : Finset G) :
    Integrable (fun t => (translatedCount A B t : ℝ)) μ := by
  simp only [translatedCount_eq_sum]
  exact integrable_finsetSum B (fun b _ => (integrable_indicator μ hA).comp_add_left b)

theorem integral_translatedCount (μ : Measure G) [IsFiniteMeasure μ]
    [IsAddLeftInvariant μ] {A : Set G} (hA : MeasurableSet A) (B : Finset G) :
    (∫ t, (translatedCount A B t : ℝ) ∂μ) = (B.card:ℝ)*μ.real A := by
  simp only [translatedCount_eq_sum]
  rw [integral_finsetSum B (fun b _ => (integrable_indicator μ hA).comp_add_left b)]
  simp only [integral_add_left_eq_self,integral_indicator μ hA,Finset.sum_const,
    nsmul_eq_mul]

/-- Some translated finite window has occupied fraction at least the Haar
measure. No compactness or freeness assumption on the finite window is needed. -/
theorem exists_translatedCount_ge (μ : Measure G) [IsProbabilityMeasure μ]
    [IsAddLeftInvariant μ] {A : Set G} (hA : MeasurableSet A) (B : Finset G) :
    ∃ t : G, (B.card:ℝ)*μ.real A ≤ (translatedCount A B t : ℝ) := by
  obtain ⟨t,ht⟩ := exists_integral_le (integrable_translatedCount μ hA B)
  rw [integral_translatedCount μ hA B] at ht
  exact ⟨t,ht⟩

end Motzkin
end

-- ===== from lean/Conjectures/MotzkinAveraging.lean =====
section
/-! Averaging a finite indexed family, including repeated vertices. A closed
walk of odd length gives the sharp odd-cycle upper bound for Haar measure. -/
namespace Motzkin

open MeasureTheory MeasureTheory.Measure
open scoped BigOperators

variable {G I : Type*} [AddCommGroup G] [Fintype I]

noncomputable def familyCount (A : Set G) (p : I → G) (t : G) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i => p i+t ∈ A)).card

theorem familyCount_eq_sum (A : Set G) (p : I → G) (t : G) :
    (familyCount A p t : ℝ) = ∑ i, indicator A (p i+t) := by
  classical
  simp only [familyCount,Finset.card_filter,indicator,Set.indicator_apply]
  push_cast
  rfl

variable [MeasurableSpace G] [MeasurableAdd G]

theorem integrable_familyCount (μ : Measure G) [IsFiniteMeasure μ]
    [IsAddLeftInvariant μ] {A : Set G} (hA : MeasurableSet A) (p : I → G) :
    Integrable (fun t => (familyCount A p t : ℝ)) μ := by
  simp only [familyCount_eq_sum]
  exact integrable_finsetSum Finset.univ
    (fun i _ => (integrable_indicator μ hA).comp_add_left (p i))

theorem integral_familyCount (μ : Measure G) [IsFiniteMeasure μ]
    [IsAddLeftInvariant μ] {A : Set G} (hA : MeasurableSet A) (p : I → G) :
    (∫ t, (familyCount A p t : ℝ) ∂μ) = (Fintype.card I:ℝ)*μ.real A := by
  simp only [familyCount_eq_sum]
  rw [integral_finsetSum Finset.univ
    (fun i _ => (integrable_indicator μ hA).comp_add_left (p i))]
  simp only [integral_add_left_eq_self,integral_indicator μ hA,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul]

theorem exists_familyCount_ge (μ : Measure G) [IsProbabilityMeasure μ]
    [IsAddLeftInvariant μ] {A : Set G} (hA : MeasurableSet A) (p : I → G) :
    ∃ t : G, (Fintype.card I:ℝ)*μ.real A ≤ (familyCount A p t : ℝ) := by
  obtain ⟨t,ht⟩ := exists_integral_le (integrable_familyCount μ hA p)
  rw [integral_familyCount μ hA p] at ht
  exact ⟨t,ht⟩

omit [MeasurableSpace G] [MeasurableAdd G] in
def ForbiddenStep (a b x y : G) : Prop :=
  y=x+a ∨ x=y+a ∨ y=x+b ∨ x=y+b

omit [MeasurableSpace G] [MeasurableAdd G] in
theorem avoids_forbiddenStep {A : Set G} {a b x y : G} (hA : Avoids A a b)
    (hxy : ForbiddenStep a b x y) (hx : x ∈ A) : y ∉ A := by
  intro hy
  rcases hxy with h | h | h | h
  · exact (hA x hx).1 (h ▸ hy)
  · exact (hA y hy).1 (h ▸ hx)
  · exact (hA x hx).2 (h ▸ hy)
  · exact (hA y hy).2 (h ▸ hx)

omit [MeasurableSpace G] [MeasurableAdd G] in
theorem ForbiddenStep.add_right {a b x y : G} (h : ForbiddenStep a b x y) (t : G) :
    ForbiddenStep a b (x+t) (y+t) := by
  rcases h with h | h | h | h
  · exact Or.inl (by rw [h]; abel)
  · exact Or.inr (Or.inl (by rw [h]; abel))
  · exact Or.inr (Or.inr (Or.inl (by rw [h]; abel)))
  · exact Or.inr (Or.inr (Or.inr (by rw [h]; abel)))

omit [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G] in
theorem permutation_independent_card (σ : Equiv.Perm I) (S : Finset I)
    (hS : ∀ i ∈ S, σ i ∉ S) : S.card ≤ Fintype.card I / 2 := by
  classical
  have hd : Disjoint S (S.map σ.toEmbedding) := by
    apply Finset.disjoint_left.mpr
    intro i hi hmap
    obtain ⟨j,hjS,rfl⟩ := Finset.mem_map.mp hmap
    exact hS j hjS hi
  have hc := Finset.card_le_univ (S ∪ S.map σ.toEmbedding)
  rw [Finset.card_union_of_disjoint hd,Finset.card_map] at hc
  omega

omit [MeasurableSpace G] [MeasurableAdd G] in
theorem walk_familyCount_le {A : Set G} {a b : G} (hA : Avoids A a b)
    (p : I → G) (σ : Equiv.Perm I)
    (hstep : ∀ i, ForbiddenStep a b (p i) (p (σ i))) (t : G) :
    familyCount A p t ≤ Fintype.card I / 2 := by
  classical
  apply permutation_independent_card σ
  intro i hi hj
  exact avoids_forbiddenStep hA ((hstep i).add_right t)
    (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2

/-- A finite closed walk, with repetitions allowed, bounds the measure of every
measurable avoiding set by the independence ratio of the cycle of that length. -/
theorem closed_walk_measure_bound (μ : Measure G) [IsProbabilityMeasure μ]
    [IsAddLeftInvariant μ] {A : Set G} (hA : MeasurableSet A) {a b : G}
    (havoid : Avoids A a b) {n : ℕ} (hn : 0 < n) (p : Fin n → G)
    (hstep : ∀ i, ForbiddenStep a b (p i) (p (finRotate n i))) :
    μ.real A ≤ (n/2:ℕ)/(n:ℝ) := by
  obtain ⟨t,ht⟩ := exists_familyCount_ge μ hA p
  have hc := walk_familyCount_le havoid p (finRotate n) hstep t
  rw [Fintype.card_fin] at ht hc
  have hcr : (familyCount A p t:ℝ) ≤ (n/2:ℕ) := by exact_mod_cast hc
  apply (le_div_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)).mpr
  nlinarith only [ht,hcr]

end Motzkin
end

-- ===== from lean/Conjectures/MotzkinSkew.lean =====
section
/-! Integer skew translations give an algebraic replacement for integrating
a closed cochain on the infinite square lattice. -/
namespace Motzkin

open scoped BigOperators

structure IntegralLift (G : Type*) where
  displacement : G
  step : G → ℤ

namespace IntegralLift

variable {G : Type*} [AddCommGroup G]

omit [AddCommGroup G] in
@[ext] theorem ext {X Y : IntegralLift G}
    (hd : X.displacement = Y.displacement) (hs : ∀ x, X.step x = Y.step x) : X=Y := by
  cases X
  cases Y
  simp only [mk.injEq]
  exact ⟨hd,funext hs⟩

instance : Zero (IntegralLift G) := ⟨⟨0,fun _ => 0⟩⟩

instance : Add (IntegralLift G) := ⟨fun X Y =>
  ⟨X.displacement+Y.displacement,fun x => Y.step x+X.step (x+Y.displacement)⟩⟩

instance : Neg (IntegralLift G) := ⟨fun X =>
  ⟨-X.displacement,fun x => -X.step (x-X.displacement)⟩⟩

@[simp] theorem zero_displacement : (0 : IntegralLift G).displacement = 0 := rfl
@[simp] theorem zero_step (x : G) : (0 : IntegralLift G).step x = 0 := rfl
@[simp] theorem add_displacement (X Y : IntegralLift G) :
    (X+Y).displacement = X.displacement+Y.displacement := rfl
@[simp] theorem add_step (X Y : IntegralLift G) (x : G) :
    (X+Y).step x = Y.step x+X.step (x+Y.displacement) := rfl
@[simp] theorem neg_displacement (X : IntegralLift G) :
    (-X).displacement = -X.displacement := rfl
@[simp] theorem neg_step (X : IntegralLift G) (x : G) :
    (-X).step x = -X.step (x-X.displacement) := rfl

instance : AddGroup (IntegralLift G) := AddGroup.ofLeftAxioms
  (fun X Y Z => by
    apply ext
    · simp only [add_displacement,add_assoc]
    · intro x
      simp only [add_step,add_displacement]
      have he : x+(Y.displacement+Z.displacement) = (x+Z.displacement)+Y.displacement := by abel
      rw [he]
      omega)
  (fun X => by
    apply ext
    · simp only [add_displacement,zero_displacement,zero_add]
    · intro x
      simp only [add_step,zero_step,add_zero])
  (fun X => by
    apply ext
    · simp only [add_displacement,neg_displacement,neg_add_cancel,zero_displacement]
    · intro x
      simp only [add_step,neg_step,add_sub_cancel_right,add_neg_cancel,zero_step])

def displacementHom : IntegralLift G →+ G where
  toFun := displacement
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp] theorem displacementHom_apply (X : IntegralLift G) :
    displacementHom X = X.displacement := rfl

theorem commute_iff (X Y : IntegralLift G) : X+Y=Y+X ↔
    ∀ x, X.step x+Y.step (x+X.displacement) = Y.step x+X.step (x+Y.displacement) := by
  constructor
  · intro h x
    have hh := congrArg (fun Z : IntegralLift G => Z.step x) h
    exact hh.symm
  · intro h
    apply ext
    · simp only [add_displacement,add_comm]
    · intro x
      exact (h x).symm

def translationPeriods (f : G → ℤ) : AddSubgroup G where
  carrier := {a | ∀ x, f (x+a)=f x}
  zero_mem' := by intro x; rw [add_zero]
  add_mem' := by
    intro a b ha hb x
    rw [← add_assoc,hb,ha]
  neg_mem' := by
    intro a ha x
    have hh := ha (x-a)
    rw [sub_add_cancel] at hh
    simpa only [sub_eq_add_neg] using hh.symm

theorem constant_of_generator_periods {a b : G}
    (hgen : AddSubgroup.closure ({a,b} : Set G) = ⊤) (f : G → ℤ)
    (ha : ∀ x, f (x+a)=f x) (hb : ∀ x, f (x+b)=f x) : ∀ x, f x=f 0 := by
  have hle : AddSubgroup.closure ({a,b} : Set G) ≤ translationPeriods f := by
    apply (AddSubgroup.closure_le _).mpr
    intro x hx
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb
  rw [hgen] at hle
  intro x
  have hx := hle (show x ∈ (⊤ : AddSubgroup G) from trivial)
  simpa only [zero_add] using hx 0

/-- A lift that has zero base translation and commutes with both generators
is an integer vertical translation independent of the starting point. -/
theorem kernel_step_constant {X Y Z : IntegralLift G}
    (hgen : AddSubgroup.closure ({X.displacement,Y.displacement} : Set G) = ⊤)
    (hZ : Z.displacement=0) (hZX : Z+X=X+Z) (hZY : Z+Y=Y+Z) :
    ∀ x, Z.step x=Z.step 0 := by
  apply constant_of_generator_periods hgen
  · intro x
    have hh := (commute_iff Z X).mp hZX x
    rw [hZ,add_zero] at hh
    omega
  · intro x
    have hh := (commute_iff Z Y).mp hZY x
    rw [hZ,add_zero] at hh
    omega

variable [Fintype G]

def total (X : IntegralLift G) : ℤ := ∑ x, X.step x

theorem total_add (X Y : IntegralLift G) : total (X+Y) = total X+total Y := by
  have hshift : (∑ x, X.step (x+Y.displacement)) = ∑ x, X.step x := by
    apply Fintype.sum_equiv (Equiv.addRight Y.displacement)
    intro x
    rfl
  simp only [total,add_step,Finset.sum_add_distrib,hshift]
  omega

def totalHom : IntegralLift G →+ ℤ where
  toFun := total
  map_zero' := by simp only [total,zero_step,Finset.sum_const_zero]
  map_add' := total_add

theorem total_of_constant {X : IntegralLift G} (hX : ∀ x, X.step x=X.step 0) :
    total X = (Fintype.card G : ℤ)*X.step 0 := by
  simp only [total,hX,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

end IntegralLift
end Motzkin
end

-- ===== from lean/Conjectures/MotzkinCocycle.lean =====
section
/-! A closed integral cochain on a finite two-generator Cayley graph yields
a circle character whose generator values are its averaged increments. -/
namespace Motzkin

open scoped BigOperators

theorem exists_character_factor {K H C : Type*} [AddGroup K] [AddGroup H] [AddCommGroup C]
    (f : K →+ H) (g : K →+ C) (hf : Function.Surjective f) (hker : f.ker ≤ g.ker) :
    ∃ χ : H →+ C, ∀ x : K, χ (f x)=g x := by
  classical
  choose r hr using hf
  have hzero : g (r 0)=0 := hker (by change f (r 0)=0; exact hr 0)
  have hadd : ∀ x y, g (r (x+y)) = g (r x)+g (r y) := by
    intro x y
    have hh : r (x+y)-r y-r x ∈ f.ker := by
      change f (r (x+y)-r y-r x)=0
      rw [map_sub,map_sub,hr,hr,hr,add_sub_cancel_right,sub_self]
    have hg := hker hh
    change g (r (x+y)-r y-r x)=0 at hg
    rw [map_sub,map_sub] at hg
    apply sub_eq_zero.mp
    calc
      g (r (x+y))-(g (r x)+g (r y)) = g (r (x+y))-g (r y)-g (r x) := by abel
      _ = 0 := hg
  let χ : H →+ C := {toFun := fun x => g (r x),map_zero' := hzero,map_add' := hadd}
  refine ⟨χ,?_⟩
  intro x
  have hh : r (f x)-x ∈ f.ker := by
    change f (r (f x)-x)=0
    rw [map_sub,hr,sub_self]
  have hg := hker hh
  change g (r (f x)-x)=0 at hg
  rw [map_sub] at hg
  exact sub_eq_zero.mp hg

namespace IntegralLift

variable {G : Type*} [AddCommGroup G] [Fintype G]

noncomputable def averageCharacter : IntegralLift G →+ UnitAddCircle where
  toFun X := (((total X:ℤ):ℝ)/(Fintype.card G:ℝ) : UnitAddCircle)
  map_zero' := by
    simp only [total,zero_step,Finset.sum_const_zero,Int.cast_zero,zero_div,AddCircle.coe_zero]
  map_add' X Y := by
    rw [total_add,Int.cast_add,add_div,AddCircle.coe_add]

theorem averageCharacter_of_constant {X : IntegralLift G}
    (hX : ∀ x, X.step x=X.step 0) : averageCharacter X=0 := by
  have hN : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  change (((total X:ℤ):ℝ)/(Fintype.card G:ℝ) : UnitAddCircle)=0
  rw [total_of_constant hX,Int.cast_mul,Int.cast_natCast,
    mul_div_cancel_left₀ _ hN]
  apply (AddCircle.coe_eq_zero_iff (1:ℝ)).mpr
  exact ⟨X.step 0,by simp⟩

theorem cocycle_character (X Y : IntegralLift G) (hcomm : X+Y=Y+X)
    (hgen : AddSubgroup.closure ({X.displacement,Y.displacement} : Set G)=⊤) :
    ∃ χ : G →+ UnitAddCircle,
      χ X.displacement=averageCharacter X ∧ χ Y.displacement=averageCharacter Y := by
  let K := AddSubgroup.centralizer ({X,Y} : Set (IntegralLift G))
  have hX : X ∈ K := by
    apply AddSubgroup.mem_centralizer_iff.mpr
    intro Z hZ
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hZ
    rcases hZ with rfl | rfl
    · rfl
    · exact hcomm.symm
  have hY : Y ∈ K := by
    apply AddSubgroup.mem_centralizer_iff.mpr
    intro Z hZ
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hZ
    rcases hZ with rfl | rfl
    · exact hcomm
    · rfl
  let f : K →+ G := displacementHom.comp K.subtype
  let g : K →+ UnitAddCircle := averageCharacter.comp K.subtype
  have hf : Function.Surjective f := by
    apply AddMonoidHom.range_eq_top.mp
    apply le_antisymm le_top
    rw [← hgen]
    apply (AddSubgroup.closure_le _).mpr
    intro z hz
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
    rcases hz with rfl | rfl
    · exact ⟨⟨X,hX⟩,rfl⟩
    · exact ⟨⟨Y,hY⟩,rfl⟩
  have hker : f.ker ≤ g.ker := by
    intro Z hZ
    have hd : Z.val.displacement=0 := hZ
    have hZX := (AddSubgroup.mem_centralizer_iff.mp Z.property) X (by simp)
    have hZY := (AddSubgroup.mem_centralizer_iff.mp Z.property) Y (by simp)
    have hc := kernel_step_constant hgen hd hZX.symm hZY.symm
    exact averageCharacter_of_constant hc
  obtain ⟨χ,hχ⟩ := exists_character_factor f g hf hker
  exact ⟨χ,hχ ⟨X,hX⟩,hχ ⟨Y,hY⟩⟩

/-- Only the closed-square equation and generation are required. -/
theorem character_of_closed (a b : G) (f g : G → ℤ)
    (hclosed : ∀ x, f x+g (x+a)=g x+f (x+b))
    (hgen : AddSubgroup.closure ({a,b} : Set G)=⊤) :
    ∃ χ : G →+ UnitAddCircle,
      χ a = (((∑ x, f x : ℤ):ℝ)/(Fintype.card G:ℝ) : UnitAddCircle) ∧
      χ b = (((∑ x, g x : ℤ):ℝ)/(Fintype.card G:ℝ) : UnitAddCircle) := by
  exact cocycle_character ⟨a,f⟩ ⟨b,g⟩ ((commute_iff _ _).mpr hclosed) hgen

end IntegralLift
end Motzkin
end

-- ===== from lean/Conjectures/HaralambisOrientation.lean =====
section
namespace Haralambis

open Finset

/-- Edges have independent identities, so parallel edges and loops are
retained. The two endpoint incidences both contribute to the degree. -/
def edgeDegree {E V : Type*} [Fintype E] [DecidableEq V] (lo hi : E → V) (v : V) : ℕ := by
  exact (univ.filter (fun e => lo e=v)).card+(univ.filter (fun e => hi e=v)).card

theorem degree_sum_on {E V : Type*} [Fintype E] [DecidableEq V]
    (lo hi : E → V) (S : Finset V) :
    ∑ v ∈ S, edgeDegree lo hi v =
      (univ.filter (fun e => lo e ∈ S)).card+(univ.filter (fun e => hi e ∈ S)).card := by
  simp only [edgeDegree,sum_add_distrib]
  exact congrArg₂ (·+·) (sum_card_fiberwise_eq_card_filter univ S lo)
    (sum_card_fiberwise_eq_card_filter univ S hi)

def slotNeighbors {E V : Type*} [Fintype E] [DecidableEq V]
    (lo hi : E → V) (q : V → ℕ) (s : Σ v, Fin (q v)) : Finset E := by
  exact univ.filter (fun e => lo e=s.1 ∨ hi e=s.1)

theorem half_degree_hall {E V : Type*} [Fintype E] [Fintype V]
    [DecidableEq E] [DecidableEq V]
    (lo hi : E → V) (q : V → ℕ) (hq : ∀ v, edgeDegree lo hi v=2*q v)
    (S : Finset (Σ v, Fin (q v))) :
    S.card ≤ (S.biUnion (slotNeighbors lo hi q)).card := by
  let VS : Finset V := S.image Sigma.fst
  let N : Finset E := S.biUnion (slotNeighbors lo hi q)
  have hs : S ⊆ VS.sigma (fun v => (univ : Finset (Fin (q v)))) := by
    intro s hs
    exact mem_sigma.mpr ⟨mem_image.mpr ⟨s,hs,rfl⟩,mem_univ _⟩
  have hslots : S.card ≤ ∑ v ∈ VS, q v := by
    have hh := card_le_card hs
    simpa only [card_sigma,card_univ,Fintype.card_fin] using hh
  have hLo : (univ.filter (fun e => lo e ∈ VS)).card ≤ N.card := by
    apply card_le_card
    intro e he
    obtain ⟨s,hs,hsv⟩ := mem_image.mp (mem_filter.mp he).2
    apply mem_biUnion.mpr
    refine ⟨s,hs,?_⟩
    apply mem_filter.mpr
    exact ⟨mem_univ _,Or.inl hsv.symm⟩
  have hHi : (univ.filter (fun e => hi e ∈ VS)).card ≤ N.card := by
    apply card_le_card
    intro e he
    obtain ⟨s,hs,hsv⟩ := mem_image.mp (mem_filter.mp he).2
    apply mem_biUnion.mpr
    refine ⟨s,hs,?_⟩
    apply mem_filter.mpr
    exact ⟨mem_univ _,Or.inr hsv.symm⟩
  have hsum : 2*(∑ v ∈ VS, q v) = ∑ v ∈ VS, edgeDegree lo hi v := by
    simp only [hq,mul_sum]
  rw [degree_sum_on] at hsum
  have hh : 2*S.card ≤ 2*N.card := by omega
  change S.card ≤ N.card
  omega

theorem slots_card {E V : Type*} [Fintype E] [Fintype V]
    [DecidableEq V]
    (lo hi : E → V) (q : V → ℕ) (hq : ∀ v, edgeDegree lo hi v=2*q v) :
    Fintype.card (Σ v, Fin (q v)) = Fintype.card E := by
  have hh := degree_sum_on lo hi (univ : Finset V)
  simp only [hq,mem_univ,filter_true,card_univ,←mul_sum] at hh
  have hsum : ∑ v, q v = Fintype.card E := by omega
  simpa only [Fintype.card_sigma,Fintype.card_fin] using hsum

theorem signed_incidence_identity {V : Type*} [DecidableEq V] (a b c v : V)
    (hc : c=a ∨ c=b) :
    (if c=a then (1:ℤ) else -1)*((if a=v then 1 else 0)-(if b=v then 1 else 0)) =
      2*(if c=v then 1 else 0)-(if a=v then 1 else 0)-(if b=v then 1 else 0) := by
  rcases hc with hc | hc <;> subst c <;> split_ifs <;> simp_all

/-- Every finite multigraph of even degree has a balanced orientation. The
proof matches half-degree vertex slots to incident edge IDs using finite
Hall marriage, rather than assuming an Euler tour or an embedded surface. -/
theorem exists_balanced_signs_of_half_degree {E V : Type*} [Fintype E] [Fintype V]
    [DecidableEq E] [DecidableEq V]
    (lo hi : E → V) (q : V → ℕ) (hq : ∀ v, edgeDegree lo hi v=2*q v) :
    ∃ s : E → ℤ, (∀ e, s e=1 ∨ s e= -1) ∧
      ∀ v, ∑ e, s e*((if lo e=v then 1 else 0)-(if hi e=v then 1 else 0))=0 := by
  obtain ⟨f,hfinj,hfmem⟩ :=
    (all_card_le_biUnion_card_iff_existsInjective' (slotNeighbors lo hi q)).mp
      (half_degree_hall lo hi q hq)
  have hfbij := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨hfinj,slots_card lo hi q hq⟩
  let e : (Σ v, Fin (q v)) ≃ E := Equiv.ofBijective f hfbij
  let assigned : E → V := fun x => (e.symm x).1
  have hincident : ∀ x, assigned x=lo x ∨ assigned x=hi x := by
    intro x
    have hh := hfmem (e.symm x)
    have he : f (e.symm x)=x := e.apply_symm_apply x
    simp only [slotNeighbors,mem_filter,mem_univ,true_and,he] at hh
    exact hh.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
  let s : E → ℤ := fun x => if assigned x=lo x then 1 else -1
  refine ⟨s,?_,?_⟩
  · intro x
    dsimp [s]
    split_ifs <;> simp
  · intro v
    have hassigned : (∑ x : E, if assigned x=v then (1:ℤ) else 0) = q v := by
      calc
        _ = ∑ t : (Σ w, Fin (q w)), if t.1=v then (1:ℤ) else 0 := by
          symm
          apply Fintype.sum_equiv e
          intro t
          simp only [assigned,e.symm_apply_apply]
        _ = _ := by
          rw [Fintype.sum_sigma]
          calc
            _ = ∑ w : V, if w=v then (q w:ℤ) else 0 := by
              apply sum_congr rfl
              intro w hw
              by_cases hwv : w=v <;> simp [hwv]
            _ = _ := by simp
    have hlo : (∑ x : E, if lo x=v then (1:ℤ) else 0) =
        ((univ.filter (fun x => lo x=v)).card:ℤ) := by simp
    have hhi : (∑ x : E, if hi x=v then (1:ℤ) else 0) =
        ((univ.filter (fun x => hi x=v)).card:ℤ) := by simp
    have hdegree : ((univ.filter (fun x => lo x=v)).card:ℤ)+
        ((univ.filter (fun x => hi x=v)).card:ℤ) = 2*(q v:ℤ) := by
      have hh := hq v
      unfold edgeDegree at hh
      exact_mod_cast hh
    calc
      _ = ∑ x : E, (2*(if assigned x=v then (1:ℤ) else 0)-
          (if lo x=v then 1 else 0)-(if hi x=v then 1 else 0)) := by
        apply sum_congr rfl
        intro x hx
        exact signed_incidence_identity (lo x) (hi x) (assigned x) v (hincident x)
      _ = 0 := by
        rw [sum_sub_distrib,sum_sub_distrib,←mul_sum,hassigned,hlo,hhi]
        omega

theorem exists_balanced_signs {E V : Type*} [Fintype E] [Fintype V]
    [DecidableEq E] [DecidableEq V]
    (lo hi : E → V) (hdeg : ∀ v, Even (edgeDegree lo hi v)) :
    ∃ s : E → ℤ, (∀ e, s e=1 ∨ s e= -1) ∧
      ∀ v, ∑ e, s e*((if lo e=v then 1 else 0)-(if hi e=v then 1 else 0))=0 := by
  choose q hq using hdeg
  apply exists_balanced_signs_of_half_degree lo hi q
  intro v
  have hh := hq v
  omega

end Haralambis
end

-- ===== from lean/Conjectures/HaralambisFaces.lean =====
section
namespace Haralambis

def nextAxis (i : Fin 3) : Fin 3 := i+1
def prevAxis (i : Fin 3) : Fin 3 := i+2

@[simp] theorem next_zero : nextAxis 0=1 := rfl
@[simp] theorem next_one : nextAxis 1=2 := rfl
@[simp] theorem next_two : nextAxis 2=0 := rfl
@[simp] theorem prev_zero : prevAxis 0=2 := rfl
@[simp] theorem prev_one : prevAxis 1=0 := rfl
@[simp] theorem prev_two : prevAxis 2=1 := rfl
@[simp] theorem next_prev (i : Fin 3) : nextAxis (prevAxis i)=i := by fin_cases i <;> rfl
@[simp] theorem prev_next (i : Fin 3) : prevAxis (nextAxis i)=i := by fin_cases i <;> rfl
@[simp] theorem next_next (i : Fin 3) : nextAxis (nextAxis i)=prevAxis i := by fin_cases i <;> rfl
@[simp] theorem prev_prev (i : Fin 3) : prevAxis (prevAxis i)=nextAxis i := by fin_cases i <;> rfl
theorem next_ne_prev (i : Fin 3) : nextAxis i ≠ prevAxis i := by fin_cases i <;> decide
@[simp] theorem fin_three_mk_two (h : 2 < 3) : (⟨2,h⟩ : Fin 3) = 2 := rfl

def windowLength (d : Fin 3 → ℕ) : ℕ := d 0+d 1+d 2
def edgeLength (d : Fin 3 → ℕ) (i : Fin 3) : ℕ := d (nextAxis i)+d (prevAxis i)
abbrev SurfaceEdge (d : Fin 3 → ℕ) := Σ i : Fin 3, Fin (edgeLength d i)
abbrev SurfaceFace (d : Fin 3 → ℕ) := Σ k : Fin 3, Fin (d k)

instance (d : Fin 3 → ℕ) : Fintype (SurfaceEdge d) := inferInstanceAs (Fintype (Σ i, Fin (edgeLength d i)))
instance (d : Fin 3 → ℕ) : Fintype (SurfaceFace d) := inferInstanceAs (Fintype (Σ k, Fin (d k)))
instance (d : Fin 3 → ℕ) : DecidableEq (SurfaceEdge d) := inferInstanceAs (DecidableEq (Σ i, Fin (edgeLength d i)))
instance (d : Fin 3 → ℕ) : DecidableEq (SurfaceFace d) := inferInstanceAs (DecidableEq (Σ k, Fin (d k)))

theorem edge_window (d : Fin 3 → ℕ) (i : Fin 3) (t : ℕ) :
    t < edgeLength d i ↔ t+d i < windowLength d := by
  fin_cases i <;> simp only [Fin.mk_zero,Fin.mk_one,fin_three_mk_two,edgeLength,windowLength,next_zero,next_one,next_two,
    prev_zero,prev_one,prev_two] <;> omega

def positiveFace (d : Fin 3 → ℕ) (e : SurfaceEdge d) : SurfaceFace d :=
  if h : e.2.val < d (prevAxis e.1) then ⟨prevAxis e.1,⟨e.2.val,h⟩⟩
  else ⟨nextAxis e.1,⟨e.2.val-d (prevAxis e.1),by
    have hh := e.2.isLt
    dsimp [edgeLength] at hh
    omega⟩⟩

def negativeFace (d : Fin 3 → ℕ) (e : SurfaceEdge d) : SurfaceFace d :=
  if h : e.2.val < d (nextAxis e.1) then ⟨nextAxis e.1,⟨e.2.val,h⟩⟩
  else ⟨prevAxis e.1,⟨e.2.val-d (nextAxis e.1),by
    have hh := e.2.isLt
    dsimp [edgeLength] at hh
    omega⟩⟩

def facePositiveLower (d : Fin 3 → ℕ) (v : SurfaceFace d) : SurfaceEdge d :=
  ⟨nextAxis v.1,⟨v.2.val,by
    have hh := v.2.isLt
    simp only [edgeLength,next_next,prev_next]
    omega⟩⟩

def facePositiveUpper (d : Fin 3 → ℕ) (v : SurfaceFace d) : SurfaceEdge d :=
  ⟨prevAxis v.1,⟨v.2.val+d (nextAxis v.1),by
    have hh := v.2.isLt
    simp only [edgeLength,next_prev,prev_prev]
    omega⟩⟩

def faceNegativeUpper (d : Fin 3 → ℕ) (v : SurfaceFace d) : SurfaceEdge d :=
  ⟨nextAxis v.1,⟨v.2.val+d (prevAxis v.1),by
    have hh := v.2.isLt
    simp only [edgeLength,next_next,prev_next]
    omega⟩⟩

def faceNegativeLower (d : Fin 3 → ℕ) (v : SurfaceFace d) : SurfaceEdge d :=
  ⟨prevAxis v.1,⟨v.2.val,by
    have hh := v.2.isLt
    simp only [edgeLength,next_prev,prev_prev]
    omega⟩⟩

theorem face_positive_ne (d : Fin 3 → ℕ) (v : SurfaceFace d) :
    facePositiveLower d v ≠ facePositiveUpper d v := by
  intro hh
  have hx := congrArg Sigma.fst hh
  exact next_ne_prev v.1 hx

theorem face_negative_ne (d : Fin 3 → ℕ) (v : SurfaceFace d) :
    faceNegativeUpper d v ≠ faceNegativeLower d v := by
  intro hh
  have hx := congrArg Sigma.fst hh
  exact next_ne_prev v.1 hx

theorem sigma_fin_eq_iff {α : Type*} {n : α → ℕ} (x y : Σ i, Fin (n i)) :
    x=y ↔ x.1=y.1 ∧ x.2.val=y.2.val := by
  constructor
  · rintro rfl
    exact ⟨rfl,rfl⟩
  · rcases x with ⟨i,x⟩
    rcases y with ⟨j,y⟩
    rintro ⟨rfl,h⟩
    exact congrArg (fun z => Sigma.mk i z) (Fin.ext h)

@[simp] theorem positiveFace_facePositiveLower (d : Fin 3 → ℕ) (v : SurfaceFace d) :
    positiveFace d (facePositiveLower d v)=v := by
  rcases v with ⟨k,⟨t,ht⟩⟩
  unfold facePositiveLower positiveFace
  simp only [prev_next]
  rw [dif_pos ht]
  apply (sigma_fin_eq_iff _ _).mpr
  simp

@[simp] theorem positiveFace_facePositiveUpper (d : Fin 3 → ℕ) (v : SurfaceFace d) :
    positiveFace d (facePositiveUpper d v)=v := by
  rcases v with ⟨k,⟨t,ht⟩⟩
  unfold facePositiveUpper positiveFace
  simp only [prev_prev]
  rw [dif_neg (show ¬ t+d (nextAxis k) < d (nextAxis k) by omega)]
  apply (sigma_fin_eq_iff _ _).mpr
  simp

@[simp] theorem negativeFace_faceNegativeUpper (d : Fin 3 → ℕ) (v : SurfaceFace d) :
    negativeFace d (faceNegativeUpper d v)=v := by
  rcases v with ⟨k,⟨t,ht⟩⟩
  unfold faceNegativeUpper negativeFace
  simp only [next_next]
  rw [dif_neg (show ¬ t+d (prevAxis k) < d (prevAxis k) by omega)]
  apply (sigma_fin_eq_iff _ _).mpr
  simp

@[simp] theorem negativeFace_faceNegativeLower (d : Fin 3 → ℕ) (v : SurfaceFace d) :
    negativeFace d (faceNegativeLower d v)=v := by
  rcases v with ⟨k,⟨t,ht⟩⟩
  unfold faceNegativeLower negativeFace
  simp only [next_prev]
  rw [dif_pos ht]
  apply (sigma_fin_eq_iff _ _).mpr
  simp

theorem positiveFace_fiber (d : Fin 3 → ℕ) (v : SurfaceFace d) (e : SurfaceEdge d) :
    positiveFace d e=v ↔ e=facePositiveLower d v ∨ e=facePositiveUpper d v := by
  constructor
  · intro he
    rw [←he]
    unfold positiveFace
    split_ifs with h
    · left
      apply (sigma_fin_eq_iff _ _).mpr
      simp [facePositiveLower]
    · right
      apply (sigma_fin_eq_iff _ _).mpr
      simp only [facePositiveUpper,prev_next,next_next]
      exact ⟨True.intro,by omega⟩
  · rintro (rfl | rfl) <;> simp

theorem negativeFace_fiber (d : Fin 3 → ℕ) (v : SurfaceFace d) (e : SurfaceEdge d) :
    negativeFace d e=v ↔ e=faceNegativeUpper d v ∨ e=faceNegativeLower d v := by
  constructor
  · intro he
    rw [←he]
    unfold negativeFace
    split_ifs with h
    · right
      apply (sigma_fin_eq_iff _ _).mpr
      simp [faceNegativeLower]
    · left
      apply (sigma_fin_eq_iff _ _).mpr
      simp only [faceNegativeUpper,next_prev,prev_prev]
      exact ⟨True.intro,by omega⟩
  · rintro (rfl | rfl) <;> simp

theorem sum_positive_fiber (d : Fin 3 → ℕ) (v : SurfaceFace d) (f : SurfaceEdge d → ℤ) :
    (∑ e, if positiveFace d e=v then f e else 0) =
      f (facePositiveLower d v)+f (facePositiveUpper d v) := by
  classical
  have hset : Finset.univ.filter (fun e => positiveFace d e=v) =
      {facePositiveLower d v,facePositiveUpper d v} := by
    ext e
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,
      Finset.mem_singleton,positiveFace_fiber]
  rw [←Finset.sum_filter,hset,Finset.sum_pair (face_positive_ne d v)]

theorem sum_negative_fiber (d : Fin 3 → ℕ) (v : SurfaceFace d) (f : SurfaceEdge d → ℤ) :
    (∑ e, if negativeFace d e=v then f e else 0) =
      f (faceNegativeUpper d v)+f (faceNegativeLower d v) := by
  classical
  have hset : Finset.univ.filter (fun e => negativeFace d e=v) =
      {faceNegativeUpper d v,faceNegativeLower d v} := by
    ext e
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_insert,
      Finset.mem_singleton,negativeFace_fiber]
  rw [←Finset.sum_filter,hset,Finset.sum_pair (face_negative_ne d v)]

end Haralambis
end

-- ===== from lean/Conjectures/HaralambisDefects.lean =====
section
namespace Haralambis

def IsDefect (d : Fin 3 → ℕ) (occ : ℕ → ℤ) (e : SurfaceEdge d) : Prop :=
  occ e.2.val=0 ∧ occ (e.2.val+d e.1)=0

instance (d : Fin 3 → ℕ) (occ : ℕ → ℤ) (e : SurfaceEdge d) : Decidable (IsDefect d occ e) :=
  inferInstanceAs (Decidable (occ e.2.val=0 ∧ occ (e.2.val+d e.1)=0))

def defectWeight (d : Fin 3 → ℕ) (occ : ℕ → ℤ) (e : SurfaceEdge d) : ℤ :=
  if IsDefect d occ e then 1 else 0

theorem defect_weight_eq (d : Fin 3 → ℕ) (occ : ℕ → ℤ)
    (hbinary : ∀ t, occ t=0 ∨ occ t=1)
    (havoid : ∀ i t, t+d i < windowLength d → occ t+occ (t+d i) ≤ 1)
    (e : SurfaceEdge d) : defectWeight d occ e=1-occ e.2.val-occ (e.2.val+d e.1) := by
  have hA := havoid e.1 e.2.val ((edge_window d _ _).mp e.2.isLt)
  rcases hbinary e.2.val with h0 | h1 <;>
    rcases hbinary (e.2.val+d e.1) with h0' | h1' <;>
    simp_all [defectWeight,IsDefect]

theorem sum_subtype_support {E : Type*} [Fintype E] (P : E → Prop) [DecidablePred P]
    (f : E → ℤ) :
    (∑ e : {e : E // P e}, f e.val) = ∑ e : E, if P e then f e else 0 := by
  rw [←Finset.sum_filter]
  exact (Finset.sum_subtype (Finset.univ.filter P) (by simp) f).symm

theorem defect_incident_sum (d : Fin 3 → ℕ) (occ : ℕ → ℤ)
    (g : SurfaceEdge d → SurfaceFace d) (v : SurfaceFace d) :
    (∑ e : {e : SurfaceEdge d // IsDefect d occ e}, if g e.val=v then (1:ℤ) else 0) =
      ∑ e : SurfaceEdge d, if g e=v then defectWeight d occ e else 0 := by
  rw [sum_subtype_support (IsDefect d occ) (fun e : SurfaceEdge d => if g e=v then (1:ℤ) else 0)]
  apply Finset.sum_congr rfl
  intro e he
  by_cases hD : IsDefect d occ e <;> by_cases hgv : g e=v <;>
    simp [hD,hgv,defectWeight]

theorem defect_degree_formula (d : Fin 3 → ℕ) (occ : ℕ → ℤ) (v : SurfaceFace d) :
    (edgeDegree
      (fun e : {e : SurfaceEdge d // IsDefect d occ e} => positiveFace d e.val)
      (fun e : {e : SurfaceEdge d // IsDefect d occ e} => negativeFace d e.val) v : ℤ) =
      defectWeight d occ (facePositiveLower d v)+defectWeight d occ (facePositiveUpper d v)+
      defectWeight d occ (faceNegativeUpper d v)+defectWeight d occ (faceNegativeLower d v) := by
  simp only [edgeDegree,Nat.cast_add,Finset.natCast_card_filter]
  rw [defect_incident_sum,defect_incident_sum,sum_positive_fiber,sum_negative_fiber]
  ring

theorem defect_degree_even (d : Fin 3 → ℕ) (occ : ℕ → ℤ)
    (hbinary : ∀ t, occ t=0 ∨ occ t=1)
    (havoid : ∀ i t, t+d i < windowLength d → occ t+occ (t+d i) ≤ 1)
    (v : SurfaceFace d) :
    Even (edgeDegree
      (fun e : {e : SurfaceEdge d // IsDefect d occ e} => positiveFace d e.val)
      (fun e : {e : SurfaceEdge d // IsDefect d occ e} => negativeFace d e.val) v) := by
  apply (Int.even_coe_nat _).mp
  refine ⟨2-occ v.2.val-occ (v.2.val+d (nextAxis v.1))-
    occ (v.2.val+d (prevAxis v.1))-
    occ (v.2.val+d (nextAxis v.1)+d (prevAxis v.1)),?_⟩
  rw [defect_degree_formula]
  simp only [defect_weight_eq d occ hbinary havoid,
    facePositiveLower,facePositiveUpper,faceNegativeUpper,faceNegativeLower]
  simp only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]
  ring

/-- The finite, explicitly indexed surface has a closed integer edge field
whose absolute value is exactly the indicator of two empty endpoints. -/
theorem exists_surface_signs (d : Fin 3 → ℕ) (occ : ℕ → ℤ)
    (hbinary : ∀ t, occ t=0 ∨ occ t=1)
    (havoid : ∀ i t, t+d i < windowLength d → occ t+occ (t+d i) ≤ 1) :
    ∃ f : SurfaceEdge d → ℤ,
      (∀ e, |f e|=1-occ e.2.val-occ (e.2.val+d e.1)) ∧
      ∀ v, f (facePositiveLower d v)+f (facePositiveUpper d v)=
        f (faceNegativeUpper d v)+f (faceNegativeLower d v) := by
  let lo := fun e : {e : SurfaceEdge d // IsDefect d occ e} => positiveFace d e.val
  let hi := fun e : {e : SurfaceEdge d // IsDefect d occ e} => negativeFace d e.val
  obtain ⟨s,hs,hbalance⟩ := exists_balanced_signs lo hi (defect_degree_even d occ hbinary havoid)
  let f : SurfaceEdge d → ℤ := fun e => if h : IsDefect d occ e then s ⟨e,h⟩ else 0
  refine ⟨f,?_,?_⟩
  · intro e
    have habs : |f e|=defectWeight d occ e := by
      by_cases hD : IsDefect d occ e
      · simp only [f,dif_pos hD,defectWeight,ite_true,hD]
        rcases hs ⟨e,hD⟩ with hh | hh <;> rw [hh] <;> norm_num
      · simp only [f,dif_neg hD,defectWeight,ite_false,hD,abs_zero]
    exact habs.trans (defect_weight_eq d occ hbinary havoid e)
  · intro v
    let c : SurfaceEdge d → ℤ := fun e =>
      (if positiveFace d e=v then 1 else 0)-(if negativeFace d e=v then 1 else 0)
    have hb : (∑ e : SurfaceEdge d, f e*c e)=0 := by
      have hh := sum_subtype_support (IsDefect d occ) (fun e => f e*c e)
      have he : (∑ e : SurfaceEdge d, if IsDefect d occ e then f e*c e else 0)=
          ∑ e : SurfaceEdge d, f e*c e := by
        apply Finset.sum_congr rfl
        intro e he
        by_cases hD : IsDefect d occ e <;> simp [hD,f]
      rw [he] at hh
      rw [←hh]
      simpa only [f,c,lo,hi,dif_pos,Subtype.property] using hbalance v
    have he : (∑ e : SurfaceEdge d, f e*c e) =
        (∑ e : SurfaceEdge d, if positiveFace d e=v then f e else 0)-
        (∑ e : SurfaceEdge d, if negativeFace d e=v then f e else 0) := by
      rw [←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro e he
      dsimp [c]
      split_ifs <;> ring
    rw [he,sum_positive_fiber,sum_negative_fiber] at hb
    omega

def extendSurfaceFunction (d : Fin 3 → ℕ) (f : SurfaceEdge d → ℤ)
    (i : Fin 3) (t : ℕ) : ℤ :=
  if h : t < edgeLength d i then f ⟨i,⟨t,h⟩⟩ else 0

theorem extendSurfaceFunction_apply (d : Fin 3 → ℕ) (f : SurfaceEdge d → ℤ) (e : SurfaceEdge d) :
    extendSurfaceFunction d f e.1 e.2.val=f e := by
  obtain ⟨i,⟨t,ht⟩⟩ := e
  simp only [extendSurfaceFunction,dif_pos ht]

theorem parity_of_defect_absolute {x c c' : ℤ} (h : |x|=1-c-c') :
    x%2=(1+c+c')%2 := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx] at h
    omega
  · rw [abs_of_nonpos hx] at h
    omega

/-- The finite certificate used by the density argument. No primitive-gcd,
topological, or orientation hypothesis is assumed. -/
theorem finite_signed_edges (d : Fin 3 → ℕ) (occ : ℕ → ℤ)
    (hbinary : ∀ t, occ t=0 ∨ occ t=1)
    (havoid : ∀ i t, t+d i < d 0+d 1+d 2 → occ t+occ (t+d i) ≤ 1) :
    ∃ F : Fin 3 → ℕ → ℤ,
      (∀ i t, t+d i < d 0+d 1+d 2 → |F i t|=1-occ t-occ (t+d i)) ∧
      (∀ t, t < d 2 → F 0 t+F 1 (t+d 0)=F 1 t+F 0 (t+d 1)) ∧
      (∀ t, t < d 0 → F 1 t+F 2 (t+d 1)=F 2 t+F 1 (t+d 2)) ∧
      (∀ t, t < d 1 → F 2 t+F 0 (t+d 2)=F 0 t+F 2 (t+d 0)) := by
  obtain ⟨f,habs,hclosed⟩ := exists_surface_signs d occ hbinary havoid
  let F := extendSurfaceFunction d f
  have hsquare : ∀ k t, t < d k →
      F (nextAxis k) t+F (prevAxis k) (t+d (nextAxis k))=
      F (prevAxis k) t+F (nextAxis k) (t+d (prevAxis k)) := by
    intro k t ht
    let v : SurfaceFace d := ⟨k,⟨t,ht⟩⟩
    have hh := hclosed v
    rw [←extendSurfaceFunction_apply d f (facePositiveLower d v),
      ←extendSurfaceFunction_apply d f (facePositiveUpper d v),
      ←extendSurfaceFunction_apply d f (faceNegativeUpper d v),
      ←extendSurfaceFunction_apply d f (faceNegativeLower d v)] at hh
    change F (nextAxis k) t+F (prevAxis k) (t+d (nextAxis k))=
      F (nextAxis k) (t+d (prevAxis k))+F (prevAxis k) t at hh
    omega
  refine ⟨F,?_,?_,?_,?_⟩
  · intro i t ht
    have he : t < edgeLength d i := (edge_window d i t).mpr ht
    simpa only [F,extendSurfaceFunction,dif_pos he] using habs ⟨i,⟨t,he⟩⟩
  · intro t ht
    simpa only [next_two,prev_two] using hsquare 2 t ht
  · intro t ht
    simpa only [next_zero,prev_zero] using hsquare 0 t ht
  · intro t ht
    simpa only [next_one,prev_one] using hsquare 1 t ht

end Haralambis
end

-- ===== from lean/Conjectures/MotzkinDefects.lean =====
section
/-! The labelled two-dimensional torus retains parallel edges and loops.
Balanced signs on its defect dual produce a closed integral edge field. -/
namespace Motzkin.Torus

open scoped BigOperators
open Haralambis

variable {G : Type*} [AddCommGroup G] [Fintype G]

abbrev Edge (G : Type*) := Bool × G

def jump (a b : G) (e : Edge G) : G := if e.1 then b else a
def positiveFace (a : G) (e : Edge G) : G := if e.1 then e.2-a else e.2
def negativeFace (b : G) (e : Edge G) : G := if e.1 then e.2 else e.2-b

theorem sum_positive_fiber [DecidableEq G] (a v : G) (f : Edge G → ℤ) :
    (∑ e, if positiveFace a e=v then f e else 0) = f (false,v)+f (true,v+a) := by
  classical
  simp [positiveFace,Fintype.sum_prod_type,sub_eq_iff_eq_add,add_comm]

theorem sum_negative_fiber [DecidableEq G] (b v : G) (f : Edge G → ℤ) :
    (∑ e, if negativeFace b e=v then f e else 0) = f (false,v+b)+f (true,v) := by
  classical
  simp [negativeFace,Fintype.sum_prod_type,sub_eq_iff_eq_add,add_comm]

def IsDefect (a b : G) (occ : G → ℤ) (e : Edge G) : Prop :=
  occ e.2=0 ∧ occ (e.2+jump a b e)=0

instance (a b : G) (occ : G → ℤ) (e : Edge G) : Decidable (IsDefect a b occ e) :=
  inferInstanceAs (Decidable (occ e.2=0 ∧ occ (e.2+jump a b e)=0))

def defectWeight (a b : G) (occ : G → ℤ) (e : Edge G) : ℤ :=
  if IsDefect a b occ e then 1 else 0

omit [Fintype G] in
theorem defect_weight_eq (a b : G) (occ : G → ℤ)
    (hbinary : ∀ x, occ x=0 ∨ occ x=1)
    (havoid : ∀ e : Edge G, occ e.2+occ (e.2+jump a b e) ≤ 1) (e : Edge G) :
    defectWeight a b occ e=1-occ e.2-occ (e.2+jump a b e) := by
  have hA := havoid e
  rcases hbinary e.2 with h0 | h1 <;>
    rcases hbinary (e.2+jump a b e) with h0' | h1' <;>
    simp_all [defectWeight,IsDefect]

theorem defect_incident_sum [DecidableEq G] (a b : G) (occ : G → ℤ) (g : Edge G → G) (v : G) :
    (∑ e : {e : Edge G // IsDefect a b occ e}, if g e.val=v then (1:ℤ) else 0) =
      ∑ e : Edge G, if g e=v then defectWeight a b occ e else 0 := by
  classical
  rw [sum_subtype_support (IsDefect a b occ) (fun e : Edge G => if g e=v then (1:ℤ) else 0)]
  apply Finset.sum_congr rfl
  intro e he
  by_cases hD : IsDefect a b occ e <;> by_cases hgv : g e=v <;>
    simp [hD,hgv,defectWeight]

theorem defect_degree_formula [DecidableEq G] (a b : G) (occ : G → ℤ) (v : G) :
    (edgeDegree
      (fun e : {e : Edge G // IsDefect a b occ e} => positiveFace a e.val)
      (fun e : {e : Edge G // IsDefect a b occ e} => negativeFace b e.val) v : ℤ) =
      defectWeight a b occ (false,v)+defectWeight a b occ (true,v+a)+
      defectWeight a b occ (false,v+b)+defectWeight a b occ (true,v) := by
  simp only [edgeDegree,Nat.cast_add,Finset.natCast_card_filter]
  rw [defect_incident_sum,defect_incident_sum,sum_positive_fiber,sum_negative_fiber]
  ring

theorem defect_degree_even [DecidableEq G] (a b : G) (occ : G → ℤ)
    (hbinary : ∀ x, occ x=0 ∨ occ x=1)
    (havoid : ∀ e : Edge G, occ e.2+occ (e.2+jump a b e) ≤ 1) (v : G) :
    Even (edgeDegree
      (fun e : {e : Edge G // IsDefect a b occ e} => positiveFace a e.val)
      (fun e : {e : Edge G // IsDefect a b occ e} => negativeFace b e.val) v) := by
  apply (Int.even_coe_nat _).mp
  refine ⟨2-occ v-occ (v+a)-occ (v+b)-occ (v+a+b),?_⟩
  rw [defect_degree_formula]
  simp only [defect_weight_eq a b occ hbinary havoid,jump,Bool.false_eq_true,
    ite_false,ite_true]
  have he : (v+b)+a=(v+a)+b := by abel
  rw [he]
  ring

theorem exists_closed_signs (a b : G) (occ : G → ℤ)
    (hbinary : ∀ x, occ x=0 ∨ occ x=1)
    (havoid : ∀ e : Edge G, occ e.2+occ (e.2+jump a b e) ≤ 1) :
    ∃ w : Edge G → ℤ,
      (∀ e, |w e|=1-occ e.2-occ (e.2+jump a b e)) ∧
      ∀ x, w (false,x)+w (true,x+a)=w (true,x)+w (false,x+b) := by
  classical
  let lo := fun e : {e : Edge G // IsDefect a b occ e} => positiveFace a e.val
  let hi := fun e : {e : Edge G // IsDefect a b occ e} => negativeFace b e.val
  obtain ⟨s,hs,hbalance⟩ := exists_balanced_signs lo hi (defect_degree_even a b occ hbinary havoid)
  let w : Edge G → ℤ := fun e => if h : IsDefect a b occ e then s ⟨e,h⟩ else 0
  refine ⟨w,?_,?_⟩
  · intro e
    have habs : |w e|=defectWeight a b occ e := by
      by_cases hD : IsDefect a b occ e
      · simp only [w,dif_pos hD,defectWeight,ite_true,hD]
        rcases hs ⟨e,hD⟩ with hh | hh <;> rw [hh] <;> norm_num
      · simp only [w,dif_neg hD,defectWeight,ite_false,hD,abs_zero]
    exact habs.trans (defect_weight_eq a b occ hbinary havoid e)
  · intro v
    let c : Edge G → ℤ := fun e =>
      (if positiveFace a e=v then 1 else 0)-(if negativeFace b e=v then 1 else 0)
    have hb : (∑ e : Edge G, w e*c e)=0 := by
      have hh := sum_subtype_support (IsDefect a b occ) (fun e => w e*c e)
      have he : (∑ e : Edge G, if IsDefect a b occ e then w e*c e else 0)=
          ∑ e : Edge G, w e*c e := by
        apply Finset.sum_congr rfl
        intro e he
        by_cases hD : IsDefect a b occ e <;> simp [hD,w]
      rw [he] at hh
      rw [←hh]
      simpa only [w,c,lo,hi,dif_pos,Subtype.property] using hbalance v
    have he : (∑ e : Edge G, w e*c e) =
        (∑ e : Edge G, if positiveFace a e=v then w e else 0)-
        (∑ e : Edge G, if negativeFace b e=v then w e else 0) := by
      rw [←Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro e he
      dsimp [c]
      split_ifs <;> ring
    rw [he,sum_positive_fiber,sum_negative_fiber] at hb
    omega

omit [AddCommGroup G] [Fintype G] in
theorem half_increment {w c d : ℤ} (hw : |w|=1-c-d) :
    2*((1-w-c+d)/2)=1-w-c+d ∧ d ≤ (1-w-c+d)/2 ∧ (1-w-c+d)/2 ≤ 1-c := by
  rcases le_total 0 w with h | h
  · rw [abs_of_nonneg h] at hw
    omega
  · rw [abs_of_nonpos h] at hw
    omega

/-- The parity correction produces integral increments in the exact interval
from the endpoint indicators. -/
theorem exists_closed_integers (a b : G) (occ : G → ℤ)
    (hbinary : ∀ x, occ x=0 ∨ occ x=1)
    (havoid : ∀ e : Edge G, occ e.2+occ (e.2+jump a b e) ≤ 1) :
    ∃ f g : G → ℤ,
      (∀ x, f x+g (x+a)=g x+f (x+b)) ∧
      (∀ x, occ (x+a) ≤ f x ∧ f x ≤ 1-occ x) ∧
      (∀ x, occ (x+b) ≤ g x ∧ g x ≤ 1-occ x) := by
  obtain ⟨w,hw,hclosed⟩ := exists_closed_signs a b occ hbinary havoid
  let f : G → ℤ := fun x => (1-w (false,x)-occ x+occ (x+a))/2
  let g : G → ℤ := fun x => (1-w (true,x)-occ x+occ (x+b))/2
  have hf : ∀ x, 2*f x=1-w (false,x)-occ x+occ (x+a) ∧
      occ (x+a) ≤ f x ∧ f x ≤ 1-occ x := fun x => half_increment (hw (false,x))
  have hg : ∀ x, 2*g x=1-w (true,x)-occ x+occ (x+b) ∧
      occ (x+b) ≤ g x ∧ g x ≤ 1-occ x := fun x => half_increment (hw (true,x))
  refine ⟨f,g,?_,fun x => (hf x).2,fun x => (hg x).2⟩
  intro x
  have h0 := (hf x).1
  have h1 := (hg (x+a)).1
  have h2 := (hg x).1
  have h3 := (hf (x+b)).1
  have hc := hclosed x
  have he : (x+a)+b=(x+b)+a := by abel
  rw [he] at h1
  omega

end Motzkin.Torus
end

-- ===== from lean/Conjectures/Loneliness.lean =====
section
/-!
# Exact real-time loneliness certificates

The distance is the distance to the nearest integer. `clearance` takes the
minimum over a finite speed list; its value on an empty list is one half.
`value` is the supremum over the real unit interval.

The upper certificate consists of rational intervals, each with a speed and
an integer that is close throughout the interval. A checked overlapping
chain covers every real time in the unit interval. The lower certificate is
one rational time, with exact bounds between consecutive integers. Thus a
certificate proves the actual real-time maximum, not a sampled maximum.
-/

namespace Loneliness

noncomputable section

def distance (x : ℝ) : ℝ := |x - (round x : ℝ)|

def clearance : List ℕ → ℝ → ℝ
  | [], _ => 1 / 2
  | d :: ds, t => min (distance (d * t)) (clearance ds t)

def value (ds : List ℕ) : ℝ :=
  sSup (clearance ds '' Set.Icc (0 : ℝ) 1)

theorem distance_nonneg (x : ℝ) : 0 ≤ distance x := abs_nonneg _

theorem distance_le_half (x : ℝ) : distance x ≤ 1 / 2 := abs_sub_round x

theorem distance_le_int (x : ℝ) (k : ℤ) : distance x ≤ |x - k| := round_le x k

theorem clearance_nonneg (ds : List ℕ) (t : ℝ) : 0 ≤ clearance ds t := by
  induction ds with
  | nil => norm_num [clearance]
  | cons d ds ih => exact le_min (distance_nonneg _) ih

theorem clearance_le_half (ds : List ℕ) (t : ℝ) : clearance ds t ≤ 1 / 2 := by
  cases ds with
  | nil => exact le_rfl
  | cons d ds => exact (min_le_left _ _).trans (distance_le_half _)

theorem clearance_le_of_mem {ds : List ℕ} {d : ℕ} (hd : d ∈ ds) (t : ℝ) :
    clearance ds t ≤ distance (d * t) := by
  induction ds with
  | nil => simp at hd
  | cons e es ih =>
    rcases List.mem_cons.mp hd with rfl | h
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (ih h)

theorem le_clearance {ds : List ℕ} {t r : ℝ} (hr : r ≤ 1 / 2)
    (h : ∀ d ∈ ds, r ≤ distance (d * t)) : r ≤ clearance ds t := by
  induction ds with
  | nil => exact hr
  | cons d ds ih =>
    exact le_min (h d (by simp)) (ih (fun e he => h e (by simp [he])))

theorem image_nonempty (ds : List ℕ) :
    (clearance ds '' Set.Icc (0 : ℝ) 1).Nonempty := by
  exact ⟨clearance ds 0, 0, by norm_num, rfl⟩

theorem image_bddAbove (ds : List ℕ) :
    BddAbove (clearance ds '' Set.Icc (0 : ℝ) 1) := by
  refine ⟨1 / 2, ?_⟩
  rintro y ⟨t, _, rfl⟩
  exact clearance_le_half ds t

theorem value_le {ds : List ℕ} {r : ℝ}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, clearance ds t ≤ r) : value ds ≤ r := by
  apply csSup_le (image_nonempty ds)
  rintro y ⟨t, ht, rfl⟩
  exact h t ht

theorem le_value {ds : List ℕ} {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    clearance ds t ≤ value ds :=
  le_csSup (image_bddAbove ds) ⟨t, ht, rfl⟩

theorem distance_lower_of_cell {x r : ℝ} {k : ℤ}
    (hl : r ≤ x - k) (hu : x - k ≤ 1 - r) : r ≤ distance x := by
  rcases le_or_gt (round x) k with hk | hk
  · have hk' : (round x : ℝ) ≤ k := by exact_mod_cast hk
    exact le_trans (by linarith : r ≤ x - round x) (le_abs_self _)
  · have hki : k + 1 ≤ round x := by omega
    have hk' : (k : ℝ) + 1 ≤ round x := by exact_mod_cast hki
    exact le_trans (by linarith : r ≤ -(x - round x)) (neg_le_abs _)

end

structure Segment where
  left : ℚ
  right : ℚ
  speed : ℕ
  shift : ℤ
  deriving DecidableEq, Repr

def Segment.Valid (ds : List ℕ) (r : ℚ) (c : Segment) : Prop :=
  c.speed ∈ ds ∧
    -r ≤ (c.speed : ℚ) * c.left - c.shift ∧
    (c.speed : ℚ) * c.right - c.shift ≤ r

instance (ds : List ℕ) (r : ℚ) (c : Segment) : Decidable (c.Valid ds r) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _))

def coversFrom : ℚ → List Segment → Prop
  | x, [] => 1 ≤ x
  | x, c :: cs => c.left ≤ x ∧ x ≤ c.right ∧ coversFrom c.right cs

instance (x : ℚ) (cs : List Segment) : Decidable (coversFrom x cs) := by
  induction cs generalizing x with
  | nil => exact inferInstanceAs (Decidable (1 ≤ x))
  | cons c cs ih =>
    unfold coversFrom
    exact @instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance (ih _))

def LowerCertificate : List ℕ → ℚ → ℚ → List ℤ → Prop
  | [], _, _, [] => True
  | d :: ds, r, t, k :: ks =>
    r ≤ (d : ℚ) * t - k ∧ (d : ℚ) * t - k ≤ 1 - r ∧ LowerCertificate ds r t ks
  | _, _, _, _ => False

instance (ds : List ℕ) (r t : ℚ) (ks : List ℤ) :
    Decidable (LowerCertificate ds r t ks) := by
  induction ds generalizing ks with
  | nil => cases ks <;> simp only [LowerCertificate] <;> infer_instance
  | cons d ds ih =>
    cases ks with
    | nil => exact isFalse id
    | cons k ks =>
      unfold LowerCertificate
      exact @instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance (ih ks))

theorem segment_upper {ds : List ℕ} {r : ℚ} {c : Segment}
    (hc : c.Valid ds r) {t : ℝ} (hl : (c.left : ℝ) ≤ t) (hu : t ≤ c.right) :
    clearance ds t ≤ (r : ℝ) := by
  rcases hc with ⟨hm, h₁, h₂⟩
  have h₁' : -(r : ℝ) ≤ (c.speed : ℝ) * c.left - c.shift := by exact_mod_cast h₁
  have h₂' : (c.speed : ℝ) * c.right - c.shift ≤ (r : ℝ) := by exact_mod_cast h₂
  have hs : (0 : ℝ) ≤ c.speed := Nat.cast_nonneg _
  have hx₁ := mul_le_mul_of_nonneg_left hl hs
  have hx₂ := mul_le_mul_of_nonneg_left hu hs
  apply (clearance_le_of_mem hm t).trans
  apply (distance_le_int _ c.shift).trans
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem coversFrom_upper {ds : List ℕ} {r x : ℚ} {cs : List Segment}
    (hvalid : ∀ c ∈ cs, c.Valid ds r) (hcover : coversFrom x cs)
    {t : ℝ} (hl : (x : ℝ) < t) (hu : t ≤ 1) : clearance ds t ≤ (r : ℝ) := by
  induction cs generalizing x with
  | nil =>
    have hx : (1 : ℝ) ≤ x := by exact_mod_cast hcover
    linarith
  | cons c cs ih =>
    rcases hcover with ⟨hc₁, hc₂, htail⟩
    by_cases htc : t ≤ (c.right : ℝ)
    · have hc₁' : (c.left : ℝ) ≤ x := by exact_mod_cast hc₁
      exact segment_upper (hvalid c (by simp)) (hc₁'.trans hl.le) htc
    · exact ih (fun a ha => hvalid a (by simp [ha])) htail (lt_of_not_ge htc)

theorem cover_upper {ds : List ℕ} {r : ℚ} {cs : List Segment}
    (hvalid : ∀ c ∈ cs, c.Valid ds r) (hcover : coversFrom 0 cs)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : clearance ds t ≤ (r : ℝ) := by
  rcases eq_or_lt_of_le ht.1 with ht0 | ht0
  · cases cs with
    | nil => norm_num [coversFrom] at hcover
    | cons c cs =>
      rcases hcover with ⟨hl, hu, _⟩
      apply segment_upper (hvalid c (by simp))
      · rw [← ht0]
        exact_mod_cast hl
      · rw [← ht0]
        exact_mod_cast hu
  · exact coversFrom_upper hvalid hcover (by simpa using ht0) ht.2

theorem lowerCertificate_sound {ds : List ℕ} {r t : ℚ} {ks : List ℤ}
    (h : LowerCertificate ds r t ks) :
    ∀ d ∈ ds, (r : ℝ) ≤ distance (d * (t : ℝ)) := by
  induction ds generalizing ks with
  | nil => simp
  | cons d ds ih =>
    cases ks with
    | nil => exact False.elim h
    | cons k ks =>
      rcases h with ⟨hl, hu, htail⟩
      intro e he
      rcases List.mem_cons.mp he with rfl | he
      · apply distance_lower_of_cell (k := k)
        · exact_mod_cast hl
        · exact_mod_cast hu
      · exact ih htail e he

theorem certified_value {ds : List ℕ} {r t : ℚ} {cs : List Segment} {ks : List ℤ}
    (hvalid : ∀ c ∈ cs, c.Valid ds r) (hcover : coversFrom 0 cs)
    (hlower : LowerCertificate ds r t ks) (hr : r ≤ 1 / 2)
    (ht : 0 ≤ t ∧ t ≤ 1) : value ds = (r : ℝ) := by
  have ht' : (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact_mod_cast ht.1
    · exact_mod_cast ht.2
  have hr' : (r : ℝ) ≤ 1 / 2 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hr
    norm_num at h ⊢
    exact h
  apply le_antisymm
  · exact value_le (fun u hu => cover_upper hvalid hcover hu)
  · exact (le_clearance hr' (lowerCertificate_sound hlower)).trans
      (le_value ht')

theorem certified_maximum {ds : List ℕ} {r t : ℚ} {cs : List Segment} {ks : List ℤ}
    (hvalid : ∀ c ∈ cs, c.Valid ds r) (hcover : coversFrom 0 cs)
    (hlower : LowerCertificate ds r t ks) (hr : r ≤ 1 / 2)
    (ht : 0 ≤ t ∧ t ≤ 1) :
    clearance ds (t : ℝ) = (r : ℝ) ∧
      ∀ u ∈ Set.Icc (0 : ℝ) 1, clearance ds u ≤ clearance ds (t : ℝ) := by
  have ht' : (t : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact_mod_cast ht.1
    · exact_mod_cast ht.2
  have hr' : (r : ℝ) ≤ 1 / 2 := by
    have h := (Rat.cast_le (K := ℝ)).mpr hr
    norm_num at h ⊢
    exact h
  have heq : clearance ds (t : ℝ) = (r : ℝ) := le_antisymm
    (cover_upper hvalid hcover ht')
    (le_clearance hr' (lowerCertificate_sound hlower))
  refine ⟨heq, fun u hu => ?_⟩
  rw [heq]
  exact cover_upper hvalid hcover hu

end Loneliness
end

-- ===== from lean/Conjectures/MotzkinFinite.lean =====
section
/-! Every independent set in a finite abelian two-generator Cayley graph
produces a character with both circle distances at least its occupied fraction. -/
namespace Motzkin

open scoped BigOperators

variable {G : Type*} [AddCommGroup G] [Fintype G]

noncomputable def occupancy (A : Finset G) (x : G) : ℤ := by
  classical
  exact if x ∈ A then 1 else 0

omit [AddCommGroup G] [Fintype G] in
theorem occupancy_binary (A : Finset G) (x : G) : occupancy A x=0 ∨ occupancy A x=1 := by
  classical
  by_cases hx : x ∈ A <;> simp [occupancy,hx]

omit [AddCommGroup G] in
theorem occupancy_sum (A : Finset G) : (∑ x, occupancy A x) = (A.card:ℤ) := by
  classical
  simp [occupancy]

omit [Fintype G] in
theorem occupancy_avoids (A : Finset G) {a : G}
    (ha : ∀ x ∈ A, x+a ∉ A) (x : G) : occupancy A x+occupancy A (x+a) ≤ 1 := by
  classical
  by_cases hx : x ∈ A
  · have hn := ha x hx
    simp [occupancy,hx,hn]
  · rcases occupancy_binary A (x+a) with h | h <;> simp [occupancy,hx] at h ⊢ <;> omega

theorem sum_shift (f : G → ℤ) (a : G) : (∑ x, f (x+a)) = ∑ x, f x := by
  apply Fintype.sum_equiv (Equiv.addRight a)
  intro x
  rfl

theorem sum_increment_bounds (A : Finset G) (a : G) (f : G → ℤ)
    (hf : ∀ x, occupancy A (x+a) ≤ f x ∧ f x ≤ 1-occupancy A x) :
    (A.card:ℤ) ≤ ∑ x, f x ∧ (∑ x, f x) ≤ (Fintype.card G:ℤ)-A.card := by
  constructor
  · have hh := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => (hf x).1)
    rwa [sum_shift,occupancy_sum] at hh
  · have hh := Finset.sum_le_sum (fun x (_ : x ∈ Finset.univ) => (hf x).2)
    simpa only [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      nsmul_eq_mul,mul_one,occupancy_sum] using hh

theorem norm_average_lower (A : Finset G) (z : ℤ)
    (hl : (A.card:ℤ) ≤ z) (hu : z ≤ (Fintype.card G:ℤ)-A.card) :
    (A.card:ℝ)/(Fintype.card G:ℝ) ≤
      ‖((z:ℝ)/(Fintype.card G:ℝ) : UnitAddCircle)‖ := by
  have hN : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  have hlR : (A.card:ℝ) ≤ z := by exact_mod_cast hl
  have huR : (z:ℝ) ≤ (Fintype.card G:ℝ)-A.card := by exact_mod_cast hu
  have hl' := div_le_div_of_nonneg_right hlR (le_of_lt hN)
  have hsum : (z:ℝ)/(Fintype.card G:ℝ)+(A.card:ℝ)/(Fintype.card G:ℝ) ≤ 1 := by
    rw [← add_div]
    apply (div_le_one hN).mpr
    linarith only [huR]
  have hh := Loneliness.distance_lower_of_cell (k:=0)
    (by simpa only [Int.cast_zero,sub_zero] using hl')
    (by simp only [Int.cast_zero,sub_zero]; linarith only [hsum])
  simpa only [UnitAddCircle.norm_eq,Loneliness.distance] using hh

/-- The finite upper theorem includes noncyclic groups and labelled repeated
directions. Every character produced here is a genuine additive homomorphism. -/
theorem finite_independent_character (a b : G)
    (hgen : AddSubgroup.closure ({a,b} : Set G)=⊤) (A : Finset G)
    (hA : ∀ x ∈ A, x+a ∉ A ∧ x+b ∉ A) :
    ∃ χ : G →+ UnitAddCircle,
      (A.card:ℝ)/(Fintype.card G:ℝ) ≤ min ‖χ a‖ ‖χ b‖ := by
  have havoid : ∀ e : Torus.Edge G,
      occupancy A e.2+occupancy A (e.2+Torus.jump a b e) ≤ 1 := by
    rintro ⟨i,x⟩
    cases i
    · exact occupancy_avoids A (fun y hy => (hA y hy).1) x
    · exact occupancy_avoids A (fun y hy => (hA y hy).2) x
  obtain ⟨f,g,hclosed,hf,hg⟩ :=
    Torus.exists_closed_integers a b (occupancy A) (occupancy_binary A) havoid
  obtain ⟨χ,hχa,hχb⟩ := IntegralLift.character_of_closed a b f g hclosed hgen
  refine ⟨χ,le_min ?_ ?_⟩
  · rw [hχa]
    obtain ⟨hl,hu⟩ := sum_increment_bounds A a f hf
    exact norm_average_lower A (∑ x, f x) hl hu
  · rw [hχb]
    obtain ⟨hl,hu⟩ := sum_increment_bounds A b g hg
    exact norm_average_lower A (∑ x, g x) hl hu

end Motzkin
end

-- ===== from lean/Conjectures/MotzkinBoxTransfer.lean =====
section
/-! Haar averaging over an interior box transfers an avoiding set to an actual
independent set in a finite quotient, with the exact cardinality ratio. -/
namespace Motzkin

open MeasureTheory MeasureTheory.Measure

theorem closure_pair_image {H Q : Type*} [AddCommGroup H] [AddCommGroup Q]
    (q : H →+ Q) (hq : Function.Surjective q) (a b : H)
    (hgen : AddSubgroup.closure ({a,b} : Set H)=⊤) :
    AddSubgroup.closure ({q a,q b} : Set Q)=⊤ := by
  have h := q.map_closure ({a,b} : Set H)
  rw [hgen,AddSubgroup.map_top_of_surjective q hq] at h
  simpa only [Set.image_insert_eq,Set.image_singleton] using h.symm

variable {F I G : Type*} [AddCommGroup F] [Fintype F] [Fintype I]
variable [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G]

theorem box_measure_character (μ : Measure G) [IsProbabilityMeasure μ]
    [IsAddLeftInvariant μ] (f : (F × (I → ℤ)) →+ G)
    (a b : F × (I → ℤ)) (hgen : AddSubgroup.closure ({a,b} : Set (F × (I → ℤ)))=⊤)
    {A : Set G} (hA : MeasurableSet A) (havoid : Avoids A (f a) (f b))
    (L m : ℕ) (hm : 0 < m)
    (ha : ∀ i, |a.2 i| ≤ (L:ℤ)) (hb : ∀ i, |b.2 i| ≤ (L:ℤ)) :
    ∃ ψ : (F × (I → ℤ)) →+ UnitAddCircle,
      μ.real A * ((m:ℝ)/(m+2*L:ℝ))^Fintype.card I ≤ min ‖ψ a‖ ‖ψ b‖ := by
  classical
  let _ : NeZero (m+2*L) := ⟨by omega⟩
  let Q := F × (I → ZMod (m+2*L))
  let J := F × (I → Fin m)
  let q : (F × (I → ℤ)) →+ Q := boxQuotient (m+2*L)
  obtain ⟨t,ht⟩ := exists_familyCount_ge μ hA (fun x : J => f (boxLift L x))
  let S : Finset J := Finset.univ.filter (fun x => f (boxLift L x)+t ∈ A)
  let B : Finset Q := S.image (boxProject L m)
  have hcard : B.card=familyCount A (fun x : J => f (boxLift L x)) t := by
    rw [Finset.card_image_of_injective S (boxProject_injective L m)]
    rfl
  have hno (δ : F × (I → ℤ)) (hδ : ∀ i, |δ.2 i| ≤ (L:ℤ))
      (hstep : ∀ z ∈ A, z+f δ ∉ A) : ∀ z ∈ B, z+q δ ∉ B := by
    intro z hz hzδ
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hz
    obtain ⟨y,hy,he⟩ := Finset.mem_image.mp hzδ
    have hexy := boxLift_eq_of_project_step L m δ hδ x y he
    have hxA : f (boxLift L x)+t ∈ A := (Finset.mem_filter.mp hx).2
    have hyA : f (boxLift L y)+t ∈ A := (Finset.mem_filter.mp hy).2
    have heA : f (boxLift L y)+t=(f (boxLift L x)+t)+f δ := by
      rw [hexy,map_add]
      abel
    rw [heA] at hyA
    exact hstep _ hxA hyA
  have hB : ∀ z ∈ B, z+q a ∉ B ∧ z+q b ∉ B := by
    intro z hz
    exact ⟨hno a ha (fun w hw => (havoid w hw).1) z hz,
      hno b hb (fun w hw => (havoid w hw).2) z hz⟩
  have hgenQ : AddSubgroup.closure ({q a,q b} : Set Q)=⊤ :=
    closure_pair_image q (boxQuotient_surjective (m+2*L)) a b hgen
  obtain ⟨χ,hχ⟩ := finite_independent_character (q a) (q b) hgenQ B hB
  have hQ : (0:ℝ) < Fintype.card Q := by exact_mod_cast Fintype.card_pos
  have hocc : (Fintype.card J:ℝ)*μ.real A ≤ (B.card:ℝ) := by rwa [hcard]
  have hratio : (Fintype.card J:ℝ)/(Fintype.card Q:ℝ) =
      ((m:ℝ)/(m+2*L:ℝ))^Fintype.card I := by
    have hF : (Fintype.card F:ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    change (Fintype.card (F × (I → Fin m)):ℝ)/(Fintype.card (F × (I → ZMod (m+2*L))):ℝ)=_
    rw [box_index_card,box_quotient_card]
    push_cast
    rw [mul_div_mul_left _ _ hF,div_pow]
  refine ⟨χ.comp q,?_⟩
  change μ.real A * ((m:ℝ)/(m+2*L:ℝ))^Fintype.card I ≤ min ‖χ (q a)‖ ‖χ (q b)‖
  rw [← hratio]
  calc
    μ.real A*((Fintype.card J:ℝ)/(Fintype.card Q:ℝ)) =
        ((Fintype.card J:ℝ)*μ.real A)/(Fintype.card Q:ℝ) := by ring
    _ ≤ (B.card:ℝ)/(Fintype.card Q:ℝ) := div_le_div_of_nonneg_right hocc hQ.le
    _ ≤ min ‖χ (q a)‖ ‖χ (q b)‖ := hχ

end Motzkin
end

-- ===== from lean/Conjectures/MotzkinImported/HaarLpAction.lean =====
section
/-
SPDX-License-Identifier: Apache-2.0
Authors: Formal Frontier Agents
-/

/- Ported from https://github.com/FormalFrontier/restricted-product-duality
   commit df6cc0bb4483970cf5eb7d668fc7cc6f2c8e581d
   original module RestrictedProductDuality.Analysis.HaarLpAction.
   Local adaptation: import paths for the Lean 4.35 verification package. -/


/-!
# Right translation on Haar L²

For a compact Hausdorff commutative topological group, `MeasureTheory.Lp.haarRightTranslation`
is the complex-linear isometric action obtained by pulling back along `s ↦ s * g`. The
measurable space is the Borel space of the original topology, and the measure is
`MeasureTheory.Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts K)`.

The construction reuses the measure-preserving pullback on `Lp` and
`LinearIsometryEquiv.ofLinearIsometry`. Its covariance with `ContinuousMap.toLp` identifies
translated continuous functions in L² and recovers their pointwise equalities.

## Implementation notes

Commutativity is used to deduce right invariance from left Haar invariance. This is a
specialization to commutative groups, not an obstruction to right regular actions for
noncommutative compact groups. No countability assumption on the group, simultaneous
conull set of translation formulas, or continuity of the action in the L² norm is used.
Character separation is not proved here.
-/


open MeasureTheory

open scoped ENNReal

universe u

namespace MeasureTheory.Lp

variable (K : Type u) [CommGroup K]

private def rightMul (g : K) : K → K := fun s => s * g

private theorem rightMul_one : rightMul K 1 = id := by
  funext s
  exact mul_one s

private theorem rightMul_mul (a b : K) :
    rightMul K (a * b) = rightMul K b ∘ rightMul K a := by
  funext s
  exact (mul_assoc s a b).symm

variable [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K]

omit [T2Space K]

-- Fix the measurable dictionary, without changing the group or its topology.
/-- The canonical Borel measurable space used for Haar L² on `K`. -/
local instance haarBorelMeasurableSpace : MeasurableSpace K := borel K
local instance : BorelSpace K := ⟨rfl⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
local instance : SecondCountableTopologyEither K ℂ := inferInstance

local notation "μ" => Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts K)
local notation "H" => Lp ℂ (2 : ℝ≥0∞) μ

private theorem haarRightPreserving (g : K) :
    MeasurePreserving (rightMul K g) μ μ := by
  have hL := MeasureTheory.measurePreserving_mul_left μ g
  have c : (fun s : K => g * s) = rightMul K g := by
    funext s
    exact mul_comm g s
  exact c ▸ hL

private theorem haarPullback_congr {f g : K → K}
    (hf : MeasurePreserving f μ μ) (hg : MeasurePreserving g μ μ) (hfg : f = g) :
    compMeasurePreserving (E := ℂ) (p := (2 : ℝ≥0∞)) f hf =
      compMeasurePreserving g hg := by
  cases hfg
  rfl

private theorem haarPullback_one :
    compMeasurePreserving (E := ℂ) (p := (2 : ℝ≥0∞))
      (rightMul K 1) (haarRightPreserving K 1) = AddMonoidHom.id H := by
  exact (haarPullback_congr K (haarRightPreserving K 1)
    (MeasurePreserving.id μ) (rightMul_one K)).trans
    (compMeasurePreserving_id (E := ℂ) (p := (2 : ℝ≥0∞)) (μb := μ))

private theorem haarPullback_mul (a b : K) :
    compMeasurePreserving (E := ℂ) (p := (2 : ℝ≥0∞))
      (rightMul K (a * b)) (haarRightPreserving K (a * b)) =
      (compMeasurePreserving (rightMul K a) (haarRightPreserving K a)).comp
        (compMeasurePreserving (rightMul K b) (haarRightPreserving K b)) := by
  exact (haarPullback_congr K (haarRightPreserving K (a * b))
    ((haarRightPreserving K b).comp (haarRightPreserving K a))
    (rightMul_mul K a b)).trans
    (compMeasurePreserving_comp (E := ℂ) (p := (2 : ℝ≥0∞))
      (haarRightPreserving K b) (haarRightPreserving K a))

private noncomputable def rightTranslationIsometry (g : K) : H →ₗᵢ[ℂ] H :=
  compMeasurePreservingₗᵢ ℂ (rightMul K g) (haarRightPreserving K g)

private noncomputable def rightTranslationInverse (g : K) : H →ₗ[ℂ] H :=
  compMeasurePreservingₗ ℂ (rightMul K g⁻¹) (haarRightPreserving K g⁻¹)

private theorem rightTranslationIsometry_apply (g : K) (u : H) :
    (rightTranslationIsometry K g).toLinearMap u =
      compMeasurePreserving (rightMul K g) (haarRightPreserving K g) u := rfl

private theorem rightTranslationInverse_apply (g : K) (u : H) :
    rightTranslationInverse K g u =
      compMeasurePreserving (rightMul K g⁻¹) (haarRightPreserving K g⁻¹) u := rfl

private theorem rightTranslation_comp_inverse (g : K) :
    (rightTranslationIsometry K g).toLinearMap.comp (rightTranslationInverse K g) =
      LinearMap.id := by
  ext u : 1
  rw [LinearMap.comp_apply, rightTranslationIsometry_apply,
    rightTranslationInverse_apply, LinearMap.id_apply]
  have h := congrArg (fun f : H →+ H => f u) (haarPullback_mul K g g⁻¹).symm
  simpa only [mul_inv_cancel, haarPullback_one, AddMonoidHom.comp_apply,
    AddMonoidHom.id_apply] using h

private theorem rightTranslation_inverse_comp (g : K) :
    (rightTranslationInverse K g).comp (rightTranslationIsometry K g).toLinearMap =
      LinearMap.id := by
  ext u : 1
  rw [LinearMap.comp_apply, rightTranslationInverse_apply,
    rightTranslationIsometry_apply, LinearMap.id_apply]
  have h := congrArg (fun f : H →+ H => f u) (haarPullback_mul K g⁻¹ g).symm
  simpa only [inv_mul_cancel, haarPullback_one, AddMonoidHom.comp_apply,
    AddMonoidHom.id_apply] using h

private noncomputable def rightTranslationEquiv (g : K) : H ≃ₗᵢ[ℂ] H :=
  LinearIsometryEquiv.ofLinearIsometry (rightTranslationIsometry K g)
    (rightTranslationInverse K g) (rightTranslation_comp_inverse K g)
    (rightTranslation_inverse_comp K g)

private theorem rightTranslationEquiv_coe (g : K) :
    (rightTranslationEquiv K g : H → H) = (rightTranslationIsometry K g : H → H) :=
  LinearIsometryEquiv.coe_ofLinearIsometry _ _ _ _

private theorem rightTranslationEquiv_symm_coe (g : K) :
    ((rightTranslationEquiv K g).symm : H → H) =
      (rightTranslationInverse K g : H → H) :=
  LinearIsometryEquiv.coe_ofLinearIsometry_symm _ _ _ _

private theorem rightTranslationEquiv_apply (g : K) (u : H) :
    rightTranslationEquiv K g u =
      compMeasurePreserving (rightMul K g) (haarRightPreserving K g) u :=
  congrFun (rightTranslationEquiv_coe K g) u

/-- Right translation on complex L² for the Haar measure of a compact Hausdorff commutative
topological group, with its canonical Borel measurable space. The value at `g` pulls back
along `s ↦ s * g`; its inverse pulls back along `s ↦ s * g⁻¹`. -/
noncomputable def haarRightTranslation :
    K →*
      (Lp ℂ (2 : ℝ≥0∞) (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts K)) ≃ₗᵢ[ℂ]
        Lp ℂ (2 : ℝ≥0∞) (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts K))) where
  toFun g := LinearIsometryEquiv.ofLinearIsometry
    (compMeasurePreservingₗᵢ ℂ (fun s : K => s * g)
      (by simpa only [mul_comm] using (measurePreserving_mul_left μ g)))
    (compMeasurePreservingₗ ℂ (fun s : K => s * g⁻¹)
      (by simpa only [mul_comm] using (measurePreserving_mul_left μ g⁻¹)))
    (by exact rightTranslation_comp_inverse K g)
    (by exact rightTranslation_inverse_comp K g)
  map_one' := by
    ext u : 1
    change rightTranslationEquiv K 1 u = u
    rw [rightTranslationEquiv_apply]
    exact congrArg (fun f : H →+ H => f u) (haarPullback_one K)
  map_mul' a b := by
    ext u : 1
    change rightTranslationEquiv K (a * b) u =
      rightTranslationEquiv K a (rightTranslationEquiv K b u)
    simp only [rightTranslationEquiv_apply]
    exact congrArg (fun f : H →+ H => f u) (haarPullback_mul K a b)

/-- The action is the stock linear-isometric measure-preserving pullback. -/
theorem coe_haarRightTranslation (g : K) :
    (haarRightTranslation K g : H → H) =
      (compMeasurePreservingₗᵢ ℂ (fun s : K => s * g)
        (by simpa only [mul_comm] using (measurePreserving_mul_left μ g)) : H → H) :=
  rightTranslationEquiv_coe K g

/-- Applying right translation agrees with the stock additive pullback. -/
theorem haarRightTranslation_apply (g : K) (u : H) :
    haarRightTranslation K g u =
      compMeasurePreserving (fun s : K => s * g)
        (by simpa only [mul_comm] using (measurePreserving_mul_left μ g)) u :=
  congrFun (coe_haarRightTranslation K g) u

/-- The inverse action is the stock linear pullback along right multiplication by `g⁻¹`. -/
theorem coe_haarRightTranslation_inv (g : K) :
    ⇑((haarRightTranslation K g)⁻¹) =
      (compMeasurePreservingₗ ℂ (fun s : K => s * g⁻¹)
        (by simpa only [mul_comm] using (measurePreserving_mul_left μ g⁻¹)) : H → H) := by
  rw [LinearIsometryEquiv.coe_inv]
  exact rightTranslationEquiv_symm_coe K g

/-- Each fixed translation has the expected almost-everywhere value. -/
theorem coeFn_haarRightTranslation (g : K) (u : H) :
    (haarRightTranslation K g u : K → ℂ) =ᵐ[μ] fun s => u (s * g) := by
  rw [haarRightTranslation_apply]
  exact coeFn_compMeasurePreserving u (haarRightPreserving K g)

/-- Each fixed inverse translation has the expected almost-everywhere value. -/
theorem coeFn_haarRightTranslation_inv (g : K) (u : H) :
    ((haarRightTranslation K g)⁻¹ u : K → ℂ) =ᵐ[μ] fun s => u (s * g⁻¹) := by
  rw [congrFun (coe_haarRightTranslation_inv K g) u]
  exact coeFn_compMeasurePreserving u (haarRightPreserving K g⁻¹)

/-- The identity law is the stock monoid-homomorphism identity law. -/
theorem haarRightTranslation_one : haarRightTranslation K 1 = 1 :=
  (haarRightTranslation K).map_one

/-- Right pullback has the order `ρ a * ρ b = ρ (a * b)`. -/
theorem haarRightTranslation_mul (a b : K) :
    haarRightTranslation K a * haarRightTranslation K b = haarRightTranslation K (a * b) :=
  ((haarRightTranslation K).map_mul a b).symm

/-- The inverse law is the stock group-homomorphism inverse law. -/
theorem haarRightTranslation_inv (g : K) :
    (haarRightTranslation K g)⁻¹ = haarRightTranslation K g⁻¹ :=
  ((haarRightTranslation K).map_inv g).symm

/-- Right translation preserves the L² norm. -/
theorem norm_haarRightTranslation (g : K) (u : H) :
    ‖haarRightTranslation K g u‖ = ‖u‖ :=
  (haarRightTranslation K g).norm_map u

/-- The stock continuous-to-L² map intertwines continuous right translation and the Haar
L² action. The continuous function on the left has value `s ↦ w (s * g)`. -/
theorem haarRightTranslation_toLp (g : K) (w : C(K, ℂ)) :
    ContinuousMap.toLp (2 : ℝ≥0∞) μ ℂ
      { toFun := fun s => w (s * g)
        continuous_toFun := w.continuous.comp (continuous_id.mul continuous_const) } =
      haarRightTranslation K g (ContinuousMap.toLp (2 : ℝ≥0∞) μ ℂ w) := by
  apply Lp.ext
  have hw := (haarRightPreserving K g).quasiMeasurePreserving.ae
    (ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (𝕜 := ℂ) μ w)
  filter_upwards [ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (𝕜 := ℂ) μ
      { toFun := fun s => w (s * g)
        continuous_toFun := w.continuous.comp (continuous_id.mul continuous_const) },
    hw, coeFn_haarRightTranslation K g (ContinuousMap.toLp (2 : ℝ≥0∞) μ ℂ w)]
    with s hs hw' ht
  exact hs.trans (hw'.symm.trans ht.symm)

/-- Equality of a translated continuous L² vector with another continuous L² vector is
exactly their pointwise translation identity. This uses injectivity of the stock `toLp`
map for Haar measure, which is positive on nonempty open sets. -/
theorem haarRightTranslation_toLp_eq_iff (g : K) (w z : C(K, ℂ)) :
    haarRightTranslation K g (ContinuousMap.toLp (2 : ℝ≥0∞) μ ℂ w) =
      ContinuousMap.toLp (2 : ℝ≥0∞) μ ℂ z ↔ ∀ s, w (s * g) = z s := by
  rw [← haarRightTranslation_toLp K g w, ContinuousMap.toLp_inj]
  constructor
  · intro h s
    exact congrArg (fun f : C(K, ℂ) => f s) h
  · intro h
    ext s
    exact h s

end MeasureTheory.Lp
end

-- ===== from lean/Conjectures/MotzkinImported/CharacterContinuity.lean =====
section
/-
SPDX-License-Identifier: Apache-2.0
Authors: Formal Frontier Agents
-/

/- Ported from https://github.com/FormalFrontier/restricted-product-duality
   commit df6cc0bb4483970cf5eb7d668fc7cc6f2c8e581d
   original module RestrictedProductDuality.Analysis.CharacterContinuity.
   Local adaptation: import paths for the Lean 4.35 verification package. -/


/-!
# Continuity from continuous weights

A nonzero continuous complex-valued right weight makes its Circle-valued function
continuous. Only a multiplication and an identity on the domain are needed; no
compatibility between that multiplication and the topology is required. The character
case is retained as a specialization for monoid homomorphisms.
-/

public section

universe u

namespace Function

/-- A Circle-valued function with a nonzero continuous complex-valued right weight
is continuous. The weight identity at the identity element expresses the function
as the weight divided by its nonzero value there. -/
theorem continuous_of_continuous_weight
    {G : Type u} [MulOneClass G] [TopologicalSpace G]
    (χ : G → Circle) (w : C(G, ℂ)) (hw : w ≠ 0)
    (hweight : ∀ s g : G, w (s * g) = (χ g : ℂ) * w s) :
    Continuous χ := by
  have hw_one : w 1 ≠ 0 := by
    intro h
    apply hw
    apply ContinuousMap.ext
    intro g
    simpa [h] using hweight 1 g
  have hcoe : Continuous (fun g : G => (χ g : ℂ)) := by
    have heq : (fun g : G => (χ g : ℂ)) = fun g => w g / w 1 := by
      funext g
      apply (eq_div_iff hw_one).2
      simpa only [one_mul] using (hweight 1 g).symm
    rw [heq]
    exact w.continuous.div_const (w 1)
  exact continuous_induced_rng.2 hcoe

end Function

namespace MonoidHom

/-- A Circle-valued character with a nonzero continuous complex-valued right weight
is continuous, by the corresponding result for Circle-valued functions. -/
theorem continuous_of_continuous_weight
    {G : Type u} [MulOneClass G] [TopologicalSpace G]
    (χ : G →* Circle) (w : C(G, ℂ)) (hw : w ≠ 0)
    (hweight : ∀ s g : G, w (s * g) = (χ g : ℂ) * w s) :
    Continuous χ :=
  Function.continuous_of_continuous_weight (χ : G → Circle) w hw hweight

end MonoidHom
end

-- ===== from lean/Conjectures/MotzkinImported/ContinuousMapIntegral.lean =====
section
/-
SPDX-License-Identifier: Apache-2.0
Authors: Formal Frontier Agents
-/

/- Ported from https://github.com/FormalFrontier/complex-analysis
   commit ec0323f84c5bf2e6639f4a4a02955264baa94e6a
   original module ComplexAnalysis.MeasureTheory.Integral.ContinuousMap.
   Local adaptation: import paths for the Lean 4.35 verification package. -/


/-!
# Integration of continuous complex-vector-valued functions

Bochner integration on a compact measured space defines a bounded complex-linear map on
continuous functions. On the angular cube, division by its volume gives a contractive
averaging operator, including for the zero-dimensional cube.
-/

set_option warningAsError true


open MeasureTheory Set

universe u v

namespace ContinuousMap

variable {X : Type u} {F : Type v} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X] [NormedAddCommGroup F]
  (μ : Measure X) [IsFiniteMeasure μ]

/-- A continuous function on a compact space is Bochner-integrable for any finite Borel measure. -/
theorem integrable (f : C(X, F)) : Integrable (fun x => f x) μ := by
  simpa only [IntegrableOn, Measure.restrict_univ] using
    f.continuous.continuousOn.integrableOn_of_subset_isCompact isCompact_univ
      MeasurableSet.univ Subset.rfl (measure_ne_top μ univ)

variable [NormedSpace ℂ F] [CompleteSpace F]

/-- The linear map underlying Bochner integration of continuous functions. -/
noncomputable def integralLinearMap : C(X, F) →ₗ[ℂ] F where
  toFun f := ∫ x, f x ∂μ
  map_add' f g := by
    simpa only [ContinuousMap.coe_add, Pi.add_apply] using
      (integral_add (integrable μ f) (integrable μ g))
  map_smul' c f := by
    simp only [ContinuousMap.coe_smul, Pi.smul_apply, RingHom.id_apply]
    exact integral_smul c (fun x => f x)

omit [CompleteSpace F] in
@[simp]
theorem integralLinearMap_apply (f : C(X, F)) :
    integralLinearMap μ f = ∫ x, f x ∂μ := rfl

/-- Bochner integration of continuous functions as a continuous complex-linear map. -/
noncomputable def integralCLM : C(X, F) →L[ℂ] F :=
  (integralLinearMap μ).mkContinuous (μ.real univ) (fun f => by
    rw [integralLinearMap_apply]
    simpa only [mul_comm (‖f‖) (μ.real univ)] using
      (norm_integral_le_of_norm_le_const (μ := μ) (Filter.Eventually.of_forall fun x =>
        f.norm_coe_le_norm x)))

omit [CompleteSpace F] in
@[simp]
theorem integralCLM_apply (f : C(X, F)) : integralCLM μ f = ∫ x, f x ∂μ := rfl

omit [CompleteSpace F] in
/-- The operator norm of integration is bounded by the total mass of the measure. -/
theorem norm_integralCLM_le : ‖integralCLM (F := F) μ‖ ≤ μ.real univ :=
  LinearMap.mkContinuous_norm_le _ (by positivity) _

/-- Integration sends a constant function to its value scaled by the total mass. -/
theorem integralCLM_const (value : F) :
    integralCLM μ (ContinuousMap.const X value) = μ.real univ • value := by
  simp [integralCLM_apply]

end ContinuousMap

/-- The compact cube of angular parameters for an `n`-fold circle integral. -/
abbrev angularCube (n : ℕ) : Type :=
  {θ : Fin n → ℝ // θ ∈ Set.Icc 0 (fun _ => 2 * Real.pi)}

namespace angularCube

variable (n : ℕ)

instance : CompactSpace (angularCube n) :=
  isCompact_iff_compactSpace.mp isCompact_Icc

/-- Lebesgue measure restricted to the angular cube. -/
noncomputable instance : MeasureSpace (angularCube n) := Measure.Subtype.measureSpace

instance : IsFiniteMeasure (volume : Measure (angularCube n)) := by
  refine ⟨?_⟩
  rw [Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]
  exact isCompact_Icc.measure_lt_top

/-- The volume of the angular cube is `(2π)^n`, including `n = 0`. -/
theorem volume_univ : (volume (univ : Set (angularCube n))).toReal = (2 * Real.pi) ^ n := by
  rw [Measure.Subtype.volume_univ measurableSet_Icc.nullMeasurableSet]
  rw [Real.volume_Icc_pi_toReal (fun _ => by positivity)]
  simp

end angularCube

namespace ContinuousMap

variable {F : Type v} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

/-- The normalized angular-cube integral as a bounded complex-linear map. -/
noncomputable def cubeAverageCLM (n : ℕ) : C(angularCube n, F) →L[ℂ] F :=
  (((((2 * Real.pi) ^ n)⁻¹ : ℝ) : ℂ)) •
    integralCLM (F := F) (volume : Measure (angularCube n))

omit [CompleteSpace F] in
/-- The average is the normalized subtype integral. -/
theorem cubeAverageCLM_apply (n : ℕ) (f : C(angularCube n, F)) :
    cubeAverageCLM (F := F) n f =
      (((((2 * Real.pi) ^ n)⁻¹ : ℝ) : ℂ)) • ∫ θ : angularCube n, f θ := by
  simp [cubeAverageCLM]

omit [CompleteSpace F] in
/-- Angular-cube averaging agrees with integration over the ambient closed box. -/
theorem cubeAverageCLM_apply_box (n : ℕ) (f : C(angularCube n, F))
    (g : (Fin n → ℝ) → F) (hfg : ∀ θ : angularCube n, f θ = g θ) :
    cubeAverageCLM n f = (((((2 * Real.pi) ^ n)⁻¹ : ℝ) : ℂ)) •
      ∫ θ in Set.Icc (0 : Fin n → ℝ) (fun _ => 2 * Real.pi), g θ := by
  have heq : (∫ θ : angularCube n, f θ) = ∫ θ : angularCube n, g θ :=
    integral_congr_ae (Filter.Eventually.of_forall hfg)
  rw [cubeAverageCLM_apply, heq, integral_subtype measurableSet_Icc g]

omit [CompleteSpace F] in
/-- The average is a contraction for every dimension, including zero. -/
theorem norm_cubeAverageCLM_le (n : ℕ) : ‖cubeAverageCLM (F := F) n‖ ≤ 1 := by
  have hpos : 0 < (2 * Real.pi) ^ n := pow_pos (by positivity) _
  calc
    ‖cubeAverageCLM (F := F) n‖ ≤ ‖(((((2 * Real.pi) ^ n)⁻¹ : ℝ) : ℂ))‖ *
        ‖integralCLM (F := F) (volume : Measure (angularCube n))‖ := by
          simpa only [cubeAverageCLM] using
            (norm_smul_le ((((2 * Real.pi) ^ n)⁻¹ : ℝ) : ℂ)
              (integralCLM (F := F) (volume : Measure (angularCube n))))
    _ ≤ ‖(((((2 * Real.pi) ^ n)⁻¹ : ℝ) : ℂ))‖ *
        (volume (univ : Set (angularCube n))).toReal := by
      exact mul_le_mul_of_nonneg_left (norm_integralCLM_le (F := F)
        (volume : Measure (angularCube n))) (norm_nonneg _)
    _ = 1 := by
      rw [angularCube.volume_univ, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hpos)]
      exact inv_mul_cancel₀ hpos.ne'

/-- Averaging preserves constant functions, even on the zero-dimensional cube. -/
@[simp]
theorem cubeAverageCLM_const (n : ℕ) (value : F) :
    cubeAverageCLM n (ContinuousMap.const (angularCube n) value) = value := by
  rw [cubeAverageCLM_apply]
  simp only [ContinuousMap.const_apply, integral_const]
  rw [Measure.real_def, angularCube.volume_univ]
  have hne : (2 * Real.pi) ^ n ≠ 0 := (pow_pos (by positivity) _).ne'
  calc
    (((((2 * Real.pi) ^ n)⁻¹ : ℝ) : ℂ)) • (((2 * Real.pi) ^ n : ℝ) • value) =
        (((2 * Real.pi) ^ n)⁻¹ : ℝ) • (((2 * Real.pi) ^ n : ℝ) • value) :=
      (RCLike.real_smul_eq_coe_smul (K := ℂ) _ _).symm
    _ = value := by rw [smul_smul, inv_mul_cancel₀ hne, one_smul]

end ContinuousMap
end

-- ===== from lean/Conjectures/MotzkinImported/Kernel.lean =====
section
/-
SPDX-License-Identifier: Apache-2.0
Authors: Formal Frontier Agents
-/

/- Ported from https://github.com/FormalFrontier/complex-analysis
   commit ec0323f84c5bf2e6639f4a4a02955264baa94e6a
   original module ComplexAnalysis.MeasureTheory.Integral.Kernel.
   Local adaptation: import paths for the Lean 4.35 verification package. -/


/-!
# Continuous fields of operators and scalar integral kernels

An operator-norm-continuous field `φ : C(X, E →L[𝕜] F)` transposes to a continuous
linear map `E →L[𝕜] C(X, F)`. Here the space of continuous functions has the
compact-open topology, and `X` need not be compact or locally compact. A proper
normed target makes the transpose compact by the Arzelà–Ascoli theorem. Only the
operator-norm assertions require compact `X`.

For a finite Borel measure on compact `Y`, a continuous complex scalar kernel
on `X × Y` gives a compact operator `L²(Y, μ) →L[ℂ] C(X, ℂ)`. Conjugation of the
kernel section before the `L²` inner product makes its value the integral of
`κ (x, y) * u y`, without conjugating `κ` in that formula.

## Implementation notes

The kernel construction uses the stock finite-Borel continuous-function
embedding into `L²`. It imposes no measure or compactness on `X`, nor positivity,
full support, regularity, or countability on the measure space.

## References

The compactness argument uses Mathlib's compact-open Arzelà–Ascoli theorem.
The scalar-kernel application follows the compact-kernel argument in the
exposition *Pontryagin bidual reflexivity* by Formal Frontier Agents, §§1–2 and
9.1, in the context of Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*,
corrected second edition, electronic version 2.3, Definition (1.1.10) and
Theorem (1.1.11). No character-separation theorem is used here.
-/


open MeasureTheory Set
open scoped ENNReal Topology

universe u𝕜 uX uY uE uF

namespace ContinuousMap

section FieldTranspose

variable {𝕜 : Type u𝕜} [NontriviallyNormedField 𝕜]
variable {X : Type uX} [TopologicalSpace X]
variable {E : Type uE} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {F : Type uF} [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Transpose an operator-norm-continuous field by evaluation, with compact-open codomain. -/
def flipLinear (φ : C(X, E →L[𝕜] F)) : E →L[𝕜] C(X, F) where
  toFun v :=
    { toFun := fun x => φ x v
      continuous_toFun := (ContinuousLinearMap.apply 𝕜 F v).continuous.comp φ.continuous }
  map_add' v w := by
    ext x
    exact (φ x).map_add v w
  map_smul' a v := by
    ext x
    exact (φ x).map_smul a v
  cont := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    exact (ContinuousLinearMap.apply 𝕜 F).continuous₂.comp₂ continuous_fst
      (φ.continuous.comp continuous_snd)

@[simp]
theorem flipLinear_apply (φ : C(X, E →L[𝕜] F)) (v : E) (x : X) :
    φ.flipLinear v x = φ x v := rfl

@[simp]
theorem evalCLM_comp_flipLinear (φ : C(X, E →L[𝕜] F)) (x : X) :
    (ContinuousMap.evalCLM (R := 𝕜) x).comp φ.flipLinear = φ x := by
  ext v
  rfl

@[simp]
theorem flipLinear_zero : (0 : C(X, E →L[𝕜] F)).flipLinear = 0 := by
  ext v x
  rfl

@[simp]
theorem flipLinear_add (φ ψ : C(X, E →L[𝕜] F)) :
    (φ + ψ).flipLinear = φ.flipLinear + ψ.flipLinear := by
  ext v x
  rfl

@[simp]
theorem flipLinear_smul (a : 𝕜) (φ : C(X, E →L[𝕜] F)) :
    (a • φ).flipLinear = a • φ.flipLinear := by
  ext v x
  rfl

variable [CompactSpace X]

/-- Transposition does not increase the sup operator norm on a compact parameter space. -/
theorem norm_flipLinear_le (φ : C(X, E →L[𝕜] F)) : ‖φ.flipLinear‖ ≤ ‖φ‖ := by
  apply ContinuousLinearMap.opNorm_le_bound φ.flipLinear (M := ‖φ‖) (norm_nonneg φ)
  intro v
  apply ((φ.flipLinear v).norm_le (mul_nonneg (norm_nonneg φ) (norm_nonneg v))).2
  intro x
  exact ((φ x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (φ.norm_coe_le_norm x) (norm_nonneg v))

/-- Transposition preserves the sup operator norm on a compact parameter space. -/
theorem norm_flipLinear (φ : C(X, E →L[𝕜] F)) : ‖φ.flipLinear‖ = ‖φ‖ := by
  refine le_antisymm (norm_flipLinear_le φ) ?_
  apply (φ.norm_le (norm_nonneg _)).2
  intro x
  apply (φ x).opNorm_le_bound (norm_nonneg _)
  intro v
  exact ((φ.flipLinear v).norm_coe_le_norm x).trans (φ.flipLinear.le_opNorm v)

end FieldTranspose

section CompactFieldTranspose

variable {𝕜 : Type u𝕜} [NontriviallyNormedField 𝕜]
variable {X : Type uX} [TopologicalSpace X]
variable {E : Type uE} [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
variable {F : Type uF} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [ProperSpace F]

/-- A continuous field with proper normed target has compact transpose, for arbitrary `X`.

The proof applies the compact-open Arzelà–Ascoli theorem to the pointwise closure
of the image of the closed unit ball. -/
theorem isCompactOperator_flipLinear
    (φ : C(X, E →L[𝕜] F)) : IsCompactOperator φ.flipLinear := by
  let A : Set (X → F) :=
    (fun v : E => fun x : X => φ x v) '' Metric.closedBall (0 : E) 1
  have hAeq : A.Equicontinuous := by
    intro x
    rw [Metric.equicontinuousAt_iff_right]
    intro ε hε
    filter_upwards [(φ.continuous.tendsto x).eventually
      (Metric.ball_mem_nhds (φ x) hε)] with y hy
    rintro ⟨f, hf⟩
    rcases hf with ⟨v, hv, rfl⟩
    have hv1 : ‖v‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hv
    calc
      dist (φ x v) (φ y v) = ‖(φ x - φ y) v‖ := by
        rw [dist_eq_norm]
        rfl
      _ ≤ ‖φ x - φ y‖ * 1 := (φ x - φ y).le_opNorm_of_le hv1
      _ = dist (φ x) (φ y) := by rw [mul_one, dist_eq_norm]
      _ < ε := by simpa only [Metric.mem_ball, dist_comm] using hy
  let P : Set (X → F) :=
    {f | ∀ x, f x ∈ Metric.closedBall (0 : F) ‖φ x‖}
  have hP : IsCompact P :=
    isCompact_pi_infinite (fun x => isCompact_closedBall (0 : F) ‖φ x‖)
  have hAP : A ⊆ P := by
    rintro f ⟨v, hv, rfl⟩
    intro x
    have hv1 : ‖v‖ ≤ 1 := by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hv
    simpa only [Metric.mem_closedBall, dist_zero_right, mul_one] using
      (φ x).le_opNorm_of_le hv1
  have hK : IsCompact (closure A) :=
    hP.of_isClosed_subset isClosed_closure (closure_minimal hAP hP.isClosed)
  have hKeq : (closure A).Equicontinuous := hAeq.closure
  let S : Set C(X, F) := {f | (f : X → F) ∈ closure A}
  have hSK : ContinuousMap.toFun '' S = closure A := by
    ext f
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact hg
    · intro hf
      exact ⟨⟨f, hKeq.continuous_of_mem hf⟩, hf, rfl⟩
  have hS : IsCompact S := by
    apply ArzelaAscoli.isCompact_of_equicontinuous S
    · rw [hSK]
      exact hK
    · exact hKeq.comp
        (fun g : S => (⟨(g.1 : X → F), g.2⟩ : closure A))
  refine ⟨S, hS, Filter.mem_of_superset
    (Metric.closedBall_mem_nhds (0 : E)
      (show (0 : ℝ) < 1 from zero_lt_one)) ?_⟩
  intro v hv
  change (φ.flipLinear v : X → F) ∈ closure A
  apply subset_closure
  refine ⟨v, hv, ?_⟩
  funext x
  simp only [ContinuousMap.flipLinear_apply]

end CompactFieldTranspose

section ScalarKernel

variable {X : Type uX} [TopologicalSpace X]
variable {Y : Type uY} [TopologicalSpace Y] [CompactSpace Y]
variable [MeasurableSpace Y] [BorelSpace Y]

local instance : Fact ((1 : ℝ≥0∞) ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩

/-- The field of functionals associated to the conjugated kernel sections. -/
private noncomputable def kernelFunctional (μ : Measure Y) [IsFiniteMeasure μ]
    (κ : C(X × Y, ℂ)) : C(X, Lp ℂ (2 : ℝ≥0∞) μ →L[ℂ] ℂ) where
  toFun x := innerSL ℂ
    (ContinuousMap.toLp (E := ℂ) (2 : ℝ≥0∞) μ ℂ (star (κ.curry x)))
  continuous_toFun := (innerSL ℂ).continuous.comp
    ((ContinuousMap.toLp (E := ℂ) (2 : ℝ≥0∞) μ ℂ).continuous.comp
      κ.curry.continuous.star)

/-- Integrate a continuous complex scalar kernel against an `L²` input. -/
noncomputable def kernelOperator (μ : Measure Y) [IsFiniteMeasure μ]
    (κ : C(X × Y, ℂ)) : Lp ℂ (2 : ℝ≥0∞) μ →L[ℂ] C(X, ℂ) :=
  ({ toFun := fun x => innerSL ℂ
       (ContinuousMap.toLp (E := ℂ) (2 : ℝ≥0∞) μ ℂ (star (κ.curry x)))
     continuous_toFun := (innerSL ℂ).continuous.comp
       ((ContinuousMap.toLp (E := ℂ) (2 : ℝ≥0∞) μ ℂ).continuous.comp
         κ.curry.continuous.star) } : C(X, Lp ℂ (2 : ℝ≥0∞) μ →L[ℂ] ℂ)).flipLinear

/-- Evaluation of a scalar-kernel operator as the `L²` inner product with its
conjugate kernel section. -/
theorem kernelOperator_apply_eq_inner (μ : Measure Y) [IsFiniteMeasure μ]
    (κ : C(X × Y, ℂ)) (u : Lp ℂ (2 : ℝ≥0∞) μ) (x : X) :
    kernelOperator μ κ u x =
      inner ℂ (ContinuousMap.toLp (E := ℂ) (2 : ℝ≥0∞) μ ℂ (star (κ.curry x))) u := rfl

private theorem kernelOperator_eq_flipLinear (μ : Measure Y) [IsFiniteMeasure μ]
    (κ : C(X × Y, ℂ)) :
    kernelOperator μ κ = (kernelFunctional μ κ).flipLinear := rfl

private theorem kernel_inner_ae (μ : Measure Y) [IsFiniteMeasure μ]
    (κ : C(X × Y, ℂ)) (u : Lp ℂ (2 : ℝ≥0∞) μ) (x : X) :
    (fun y => inner ℂ
      (ContinuousMap.toLp (E := ℂ) (2 : ℝ≥0∞) μ ℂ (star (κ.curry x)) y) (u y))
      =ᵐ[μ] (fun y => κ (x, y) * u y) := by
  filter_upwards
    [ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (𝕜 := ℂ) μ (star (κ.curry x))] with y hy
  simp only [ContinuousMap.coe_toLp] at hy ⊢
  rw [hy]
  simp [mul_comm]

private theorem integrable_kernel_mul (μ : Measure Y) [IsFiniteMeasure μ]
    (κ : C(X × Y, ℂ)) (u : Lp ℂ (2 : ℝ≥0∞) μ) (x : X) :
    Integrable (fun y => κ (x, y) * u y) μ :=
  (L2.integrable_inner (𝕜 := ℂ)
    (ContinuousMap.toLp (E := ℂ) (2 : ℝ≥0∞) μ ℂ (star (κ.curry x))) u).congr
      (kernel_inner_ae μ κ u x)

/-- The kernel operator integrates the kernel itself, not its complex conjugate. -/
@[simp]
theorem kernelOperator_apply (μ : Measure Y) [IsFiniteMeasure μ]
    (κ : C(X × Y, ℂ)) (u : Lp ℂ (2 : ℝ≥0∞) μ) (x : X) :
    kernelOperator μ κ u x = ∫ y, κ (x, y) * u y ∂μ := by
  rw [kernelOperator_eq_flipLinear, flipLinear_apply]
  change innerSL ℂ
    (ContinuousMap.toLp (E := ℂ) (2 : ℝ≥0∞) μ ℂ (star (κ.curry x))) u = _
  rw [innerSL_apply_apply, L2.inner_def]
  exact integral_congr_ae (kernel_inner_ae μ κ u x)

@[simp]
theorem kernelOperator_zero (μ : Measure Y) [IsFiniteMeasure μ] :
    kernelOperator μ (0 : C(X × Y, ℂ)) = 0 := by
  ext u x
  simp

@[simp]
theorem kernelOperator_add (μ : Measure Y) [IsFiniteMeasure μ]
    (κ η : C(X × Y, ℂ)) :
    kernelOperator μ (κ + η) = kernelOperator μ κ + kernelOperator μ η := by
  ext u x
  simp only [_root_.add_apply, ContinuousMap.add_apply, kernelOperator_apply,
    add_mul]
  exact integral_add (integrable_kernel_mul μ κ u x) (integrable_kernel_mul μ η u x)

@[simp]
theorem kernelOperator_smul (μ : Measure Y) [IsFiniteMeasure μ]
    (a : ℂ) (κ : C(X × Y, ℂ)) :
    kernelOperator μ (a • κ) = a • kernelOperator μ κ := by
  ext u x
  simp only [_root_.smul_apply, ContinuousMap.smul_apply, kernelOperator_apply,
    smul_eq_mul, mul_assoc, integral_const_mul]

/-- On continuous inputs the kernel operator agrees with continuous-map integration. -/
theorem kernelOperator_toLp_apply (μ : Measure Y) [IsFiniteMeasure μ]
    (κ : C(X × Y, ℂ)) (f : C(Y, ℂ)) (x : X) :
    kernelOperator μ κ (ContinuousMap.toLp (2 : ℝ≥0∞) μ ℂ f) x =
      integralCLM μ (κ.curry x * f) := by
  rw [kernelOperator_apply, integralCLM_apply]
  apply integral_congr_ae
  filter_upwards [ContinuousMap.coeFn_toLp (p := (2 : ℝ≥0∞)) (𝕜 := ℂ) μ f] with y hy
  simp only [ContinuousMap.coe_toLp] at hy ⊢
  rw [hy]
  rfl

/-- A continuous scalar kernel gives a compact operator into the compact-open function space. -/
theorem isCompactOperator_kernelOperator (μ : Measure Y) [IsFiniteMeasure μ]
    (κ : C(X × Y, ℂ)) : IsCompactOperator (kernelOperator μ κ) := by
  rw [kernelOperator_eq_flipLinear]
  exact isCompactOperator_flipLinear (kernelFunctional μ κ)

variable [CompactSpace X]

/-- The scalar-kernel operator is bounded by the sup norm times the square root of the mass. -/
theorem norm_kernelOperator_le (μ : Measure Y) [IsFiniteMeasure μ]
    (κ : C(X × Y, ℂ)) :
    ‖kernelOperator μ κ‖ ≤ Real.sqrt (μ.real univ) * ‖κ‖ := by
  rw [kernelOperator_eq_flipLinear]
  have hLp : ‖(ContinuousMap.toLp (E := ℂ) (2 : ℝ≥0∞) μ ℂ)‖ ≤
      Real.sqrt (μ.real univ) := by
    have h := ContinuousMap.toLp_norm_le (E := ℂ) (p := (2 : ℝ≥0∞)) (𝕜 := ℂ) μ
    rw [ENNReal.toReal_ofNat] at h
    simpa only [Real.sqrt_eq_rpow, measureUnivNNReal, Measure.real, ENNReal.toReal,
      one_div] using h
  refine (norm_flipLinear_le (kernelFunctional μ κ)).trans ?_
  apply ((kernelFunctional μ κ).norm_le
    (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg κ))).2
  intro x
  change ‖innerSL ℂ
    (ContinuousMap.toLp (E := ℂ) (2 : ℝ≥0∞) μ ℂ (star (κ.curry x)))‖ ≤ _
  rw [innerSL_apply_norm]
  calc
    ‖ContinuousMap.toLp (2 : ℝ≥0∞) μ ℂ (star (κ.curry x))‖ ≤
        ‖(ContinuousMap.toLp (E := ℂ) (2 : ℝ≥0∞) μ ℂ)‖ * ‖star (κ.curry x)‖ :=
      ContinuousLinearMap.le_opNorm _ _
    _ ≤ Real.sqrt (μ.real univ) * ‖κ.curry x‖ := by
      rw [norm_star]
      exact mul_le_mul_of_nonneg_right hLp (norm_nonneg _)
    _ ≤ Real.sqrt (μ.real univ) * ‖κ‖ := by
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      apply ((κ.curry x).norm_le (norm_nonneg κ)).2
      intro y
      exact κ.norm_coe_le_norm (x, y)

end ScalarKernel

end ContinuousMap
end

-- ===== from lean/Conjectures/MotzkinImported/CompactConvolution.lean =====
section
/-
SPDX-License-Identifier: Apache-2.0
Authors: Formal Frontier Agents
-/

/- Ported from https://github.com/FormalFrontier/restricted-product-duality
   commit df6cc0bb4483970cf5eb7d668fc7cc6f2c8e581d
   original module RestrictedProductDuality.Analysis.CompactConvolution.
   Local adaptation: import paths for the Lean 4.35 verification package. -/


/-!
# A specified evaluation defect for compact-group convolution

For any nonidentity point of a compact Hausdorff topological group, some continuous
convolution kernel sends a continuous input to a function with different values at
that point and at the identity. The measure need only be finite and positive on
nonempty open sets; translation invariance is not required.

Urysohn separation supplies the kernel, and injectivity of the continuous-function
embedding into L² turns its conjugate slice difference into a nonzero test input.
This result does not assert character separation or spectral invariance.
-/

public section

universe u

open MeasureTheory

namespace ContinuousMap

/-- Every specified nonidentity point is detected by an output of a genuine convolution
kernel. This holds for arbitrary compact Hausdorff topological groups and finite Borel
measures positive on nonempty opens, without commutativity or translation invariance. -/
theorem exists_kernelOperator_comp_mul_inv_ne
    {K : Type u} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [CompactSpace K] [T2Space K] [MeasurableSpace K] [BorelSpace K]
    (μ : Measure K) [IsFiniteMeasure μ] [Measure.IsOpenPosMeasure μ]
    {x : K} (hx : x ≠ 1) :
    ∃ f h : C(K, ℂ),
      let κ : C(K × K, ℂ) :=
        f.comp ⟨fun p : K × K => p.1 * p.2⁻¹,
          continuous_fst.mul continuous_snd.inv⟩
      kernelOperator μ κ (toLp (E := ℂ) (2 : ENNReal) μ ℂ h) x ≠
        kernelOperator μ κ (toLp (E := ℂ) (2 : ENNReal) μ ℂ h) 1 := by
  obtain ⟨r, hrx, hr1, -⟩ := exists_continuous_zero_one_of_isClosed
    (isClosed_singleton : IsClosed ({x} : Set K))
    (isClosed_singleton : IsClosed ({(1 : K)} : Set K))
    (by simpa using hx : Disjoint ({x} : Set K) ({(1 : K)} : Set K))
  have hrx' : r x = 0 := hrx (by simp)
  have hr1' : r (1 : K) = 1 := hr1 (by simp)
  let f : C(K, ℂ) := ⟨fun y => (r y : ℂ), Complex.continuous_ofReal.comp r.continuous⟩
  have hfx : f x = 0 := by simp [f, hrx']
  have hf1 : f (1 : K) = 1 := by simp [f, hr1']
  let κ : C(K × K, ℂ) :=
    f.comp ⟨fun p : K × K => p.1 * p.2⁻¹,
      continuous_fst.mul continuous_snd.inv⟩
  let h : C(K, ℂ) := star (κ.curry x - κ.curry 1)
  have hh1 : h 1 = -1 := by simp [h, κ, hfx, hf1]
  have hh : h ≠ 0 := by
    intro hz
    have hz1 : h 1 = 0 := congrArg (fun g : C(K, ℂ) => g 1) hz
    rw [hh1] at hz1
    exact (neg_ne_zero.mpr one_ne_zero) hz1
  let J := toLp (E := ℂ) (2 : ENNReal) μ ℂ
  have hJinj : Function.Injective J :=
    toLp_injective (p := (2 : ENNReal)) (μ := μ) (𝕜 := ℂ)
  have hJh : J h ≠ 0 := by
    intro hz
    exact hh (hJinj (by simpa using hz))
  have hJ : J h = J (star (κ.curry x)) - J (star (κ.curry 1)) := by
    dsimp [h]
    rw [star_sub, map_sub]
  refine ⟨f, h, ?_⟩
  change kernelOperator μ κ (J h) x ≠ kernelOperator μ κ (J h) 1
  intro heq
  have hz : inner ℂ (J h) (J h) = 0 := by
    calc
      inner ℂ (J h) (J h) =
          inner ℂ (J (star (κ.curry x)) - J (star (κ.curry 1))) (J h) :=
        congrArg (fun v => inner ℂ v (J h)) hJ
      _ = kernelOperator μ κ (J h) x - kernelOperator μ κ (J h) 1 := by
        rw [inner_sub_left, kernelOperator_apply_eq_inner, kernelOperator_apply_eq_inner]
      _ = 0 := sub_eq_zero.mpr heq
  exact hJh (inner_self_eq_zero.mp hz)

end ContinuousMap
end

-- ===== from lean/Conjectures/MotzkinImported/HaarConvolution.lean =====
section
/-
SPDX-License-Identifier: Apache-2.0
Authors: Formal Frontier Agents
-/

/- Ported from https://github.com/FormalFrontier/restricted-product-duality
   commit df6cc0bb4483970cf5eb7d668fc7cc6f2c8e581d
   original module RestrictedProductDuality.Analysis.HaarConvolution.
   Local adaptation: import paths for the Lean 4.35 verification package. -/


/-!
# Haar convolution and right translation

Convolution with the kernel `f (s * t⁻¹)` intertwines the right translations
on the original Haar `L²` space. Its continuous-to-`L²` realization, its
adjoint, and its product with that adjoint commute with right translation.

The kernel evaluation is the inner product with the embedded conjugated
kernel section. Translating this section by `g⁻¹` translates its parameter
by `g`; unitarity then gives covariance without an integral substitution.

For every nonidentity group element, some continuous kernel gives a nonzero
right-translation defect after the continuous-function embedding into Haar L².
The convolution evaluation witness and the pointwise translation eliminator
keep the same group, measure and continuous functions.

## References

The proof follows the right-translation and positive-square argument in
*Right translations and continuous convolution*, §§3–6. Its source context
is Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*, corrected second
edition, electronic version 2.3, Definition (1.1.10) and Theorem (1.1.11).
The embedding, kernel operator and unitary/adjoint identities are those of
Mathlib and ComplexAnalysis.
-/


open MeasureTheory
open scoped ENNReal

noncomputable section

universe u

namespace ContinuousMap

variable (K : Type u) [CommGroup K] [TopologicalSpace K]
  [IsTopologicalGroup K] [CompactSpace K]

/-- The Borel measurable structure of the given topology. -/
local instance haarConvolutionBorelMeasurableSpace : MeasurableSpace K := borel K
local instance : BorelSpace K := ⟨rfl⟩
local instance : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
local instance : SecondCountableTopologyEither K ℂ := inferInstance

local notation "μ" => Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts K)
local notation "H" => Lp ℂ (2 : ℝ≥0∞) μ

/-- The continuous Haar convolution output is covariant under right translation. -/
theorem kernelOperator_haarRightTranslation_apply
    (f : C(K, ℂ)) (g : K)
    (u : Lp ℂ (2 : ℝ≥0∞)
      (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts K))) (s : K) :
    let κ : C(K × K, ℂ) := f.comp
      ⟨(fun p : K × K => p.1 * p.2⁻¹), continuous_fst.mul continuous_snd.inv⟩
    kernelOperator (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts K)) κ
        (Lp.haarRightTranslation K g u) s =
      kernelOperator (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts K)) κ
        u (s * g) := by
  let κ : C(K × K, ℂ) := f.comp
    ⟨(fun p : K × K => p.1 * p.2⁻¹), continuous_fst.mul continuous_snd.inv⟩
  let Γ : K → H := fun a => toLp (E := ℂ) (2 : ℝ≥0∞) μ ℂ (star (κ.curry a))
  have hq :
      ({ toFun := fun t => (star (κ.curry s)) (t * g⁻¹)
         continuous_toFun := (star (κ.curry s)).continuous.comp
           (continuous_id.mul continuous_const) } : C(K, ℂ)) =
        star (κ.curry (s * g)) := by
    ext t
    change star (f (s * (t * g⁻¹)⁻¹)) = star (f ((s * g) * t⁻¹))
    simp only [mul_inv_rev, inv_inv, mul_assoc]
  have hΓ : (Lp.haarRightTranslation K g).symm (Γ s) = Γ (s * g) := by
    simpa only [map_inv, LinearIsometryEquiv.coe_inv, hq] using
      (Lp.haarRightTranslation_toLp K (g⁻¹) (star (κ.curry s))).symm
  calc
    kernelOperator μ κ (Lp.haarRightTranslation K g u) s =
        inner ℂ (Γ s) (Lp.haarRightTranslation K g u) :=
      kernelOperator_apply_eq_inner μ κ _ s
    _ = inner ℂ ((Lp.haarRightTranslation K g).symm (Γ s)) u := by
      simpa only [LinearIsometryEquiv.symm_symm] using
        ((Lp.haarRightTranslation K g).symm.inner_map_eq_flip (Γ s) u).symm
    _ = inner ℂ (Γ (s * g)) u := congrArg (fun v => inner ℂ v u) hΓ
    _ = kernelOperator μ κ u (s * g) :=
      (kernelOperator_apply_eq_inner μ κ u (s * g)).symm

/-- The Haar convolution operator on `L²` commutes with right translation. -/
theorem kernelOperator_toLp_haarRightTranslation_comm
    (f : C(K, ℂ)) (g : K) :
    let κ : C(K × K, ℂ) := f.comp
      ⟨(fun p : K × K => p.1 * p.2⁻¹), continuous_fst.mul continuous_snd.inv⟩
    let T := (toLp (E := ℂ) (2 : ℝ≥0∞)
      (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts K)) ℂ).comp
        (kernelOperator
          (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts K)) κ)
    T.comp (Lp.haarRightTranslation K g).toLinearIsometry.toContinuousLinearMap =
      (Lp.haarRightTranslation K g).toLinearIsometry.toContinuousLinearMap.comp T := by
  let κ : C(K × K, ℂ) := f.comp
    ⟨(fun p : K × K => p.1 * p.2⁻¹), continuous_fst.mul continuous_snd.inv⟩
  let C := kernelOperator μ κ
  apply ContinuousLinearMap.ext
  intro u
  have hC : C (Lp.haarRightTranslation K g u) =
      ({ toFun := fun s => C u (s * g)
         continuous_toFun := (C u).continuous.comp
           (continuous_id.mul continuous_const) } : C(K, ℂ)) := by
    ext s
    exact kernelOperator_haarRightTranslation_apply K f g u s
  calc
    toLp (E := ℂ) (2 : ℝ≥0∞) μ ℂ (C (Lp.haarRightTranslation K g u)) =
        toLp (E := ℂ) (2 : ℝ≥0∞) μ ℂ
          { toFun := fun s => C u (s * g)
            continuous_toFun := (C u).continuous.comp
              (continuous_id.mul continuous_const) } :=
      congrArg (toLp (E := ℂ) (2 : ℝ≥0∞) μ ℂ) hC
    _ = Lp.haarRightTranslation K g (toLp (E := ℂ) (2 : ℝ≥0∞) μ ℂ (C u)) :=
      Lp.haarRightTranslation_toLp K g (C u)

private theorem haarRightTranslation_inv_adjoint (g : K) :
    (Lp.haarRightTranslation K (g⁻¹)).toLinearIsometry.toContinuousLinearMap.adjoint =
      (Lp.haarRightTranslation K g).toLinearIsometry.toContinuousLinearMap := by
  symm
  apply (ContinuousLinearMap.eq_adjoint_iff _ _).2
  intro x y
  simpa only [LinearIsometry.coe_toContinuousLinearMap,
    LinearIsometryEquiv.coe_toLinearIsometry, map_inv, LinearIsometryEquiv.coe_inv] using
    (Lp.haarRightTranslation K g).inner_map_eq_flip x y

/-- The adjoint Haar convolution operator commutes with right translation. -/
theorem kernelOperator_toLp_adjoint_haarRightTranslation_comm
    (f : C(K, ℂ)) (g : K) :
    let κ : C(K × K, ℂ) := f.comp
      ⟨(fun p : K × K => p.1 * p.2⁻¹), continuous_fst.mul continuous_snd.inv⟩
    let T := (toLp (E := ℂ) (2 : ℝ≥0∞)
      (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts K)) ℂ).comp
        (kernelOperator
          (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts K)) κ)
    T.adjoint.comp
        (Lp.haarRightTranslation K g).toLinearIsometry.toContinuousLinearMap =
      (Lp.haarRightTranslation K g).toLinearIsometry.toContinuousLinearMap.comp
        T.adjoint := by
  have h := congrArg (fun A : H →L[ℂ] H => A.adjoint)
    (kernelOperator_toLp_haarRightTranslation_comm K f (g⁻¹))
  simpa only [ContinuousLinearMap.adjoint_comp,
    haarRightTranslation_inv_adjoint K g] using h.symm

/-- The product of Haar convolution with its adjoint commutes with right translation. -/
theorem kernelOperator_toLp_comp_adjoint_haarRightTranslation_comm
    (f : C(K, ℂ)) (g : K) :
    let κ : C(K × K, ℂ) := f.comp
      ⟨(fun p : K × K => p.1 * p.2⁻¹), continuous_fst.mul continuous_snd.inv⟩
    let T := (toLp (E := ℂ) (2 : ℝ≥0∞)
      (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts K)) ℂ).comp
        (kernelOperator
          (Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts K)) κ)
    (T.comp T.adjoint).comp
        (Lp.haarRightTranslation K g).toLinearIsometry.toContinuousLinearMap =
      (Lp.haarRightTranslation K g).toLinearIsometry.toContinuousLinearMap.comp
        (T.comp T.adjoint) := by
  let κ : C(K × K, ℂ) := f.comp
    ⟨(fun p : K × K => p.1 * p.2⁻¹), continuous_fst.mul continuous_snd.inv⟩
  let T := (toLp (E := ℂ) (2 : ℝ≥0∞) μ ℂ).comp (kernelOperator μ κ)
  have hT :
      T.comp (Lp.haarRightTranslation K g).toLinearIsometry.toContinuousLinearMap =
        (Lp.haarRightTranslation K g).toLinearIsometry.toContinuousLinearMap.comp T :=
    kernelOperator_toLp_haarRightTranslation_comm K f g
  have hA :
      T.adjoint.comp
          (Lp.haarRightTranslation K g).toLinearIsometry.toContinuousLinearMap =
        (Lp.haarRightTranslation K g).toLinearIsometry.toContinuousLinearMap.comp
          T.adjoint :=
    kernelOperator_toLp_adjoint_haarRightTranslation_comm K f g
  apply ContinuousLinearMap.ext
  intro u
  calc
    T (T.adjoint (Lp.haarRightTranslation K g u)) =
        T (Lp.haarRightTranslation K g (T.adjoint u)) :=
      congrArg T (congrArg (fun A : H →L[ℂ] H => A u) hA)
    _ = Lp.haarRightTranslation K g (T (T.adjoint u)) :=
      congrArg (fun A : H →L[ℂ] H => A (T.adjoint u)) hT

variable [T2Space K]

/-- At every nonidentity point, some continuous convolution kernel has a nonzero
right-translation defect as an operator on Haar L². -/
theorem exists_haarRightTranslation_sub_id_comp_kernelOperator_toLp_ne_zero
    (x : K) (hx : x ≠ 1) :
    ∃ f : C(K, ℂ),
      let κ : C(K × K, ℂ) := f.comp
        ⟨(fun p : K × K => p.1 * p.2⁻¹), continuous_fst.mul continuous_snd.inv⟩
      let T := (ContinuousMap.toLp (E := ℂ) (2 : ℝ≥0∞)
        (MeasureTheory.Measure.haarMeasure
          (⊤ : TopologicalSpace.PositiveCompacts K)) ℂ).comp
          (ContinuousMap.kernelOperator
            (MeasureTheory.Measure.haarMeasure
              (⊤ : TopologicalSpace.PositiveCompacts K)) κ)
      ((MeasureTheory.Lp.haarRightTranslation K x).toLinearIsometry.toContinuousLinearMap -
        ContinuousLinearMap.id ℂ
          (MeasureTheory.Lp ℂ (2 : ℝ≥0∞)
            (MeasureTheory.Measure.haarMeasure
              (⊤ : TopologicalSpace.PositiveCompacts K)))).comp T ≠ 0 := by
  let nu : Measure K := Measure.haarMeasure (⊤ : TopologicalSpace.PositiveCompacts K)
  obtain ⟨f, h, hfh⟩ := exists_kernelOperator_comp_mul_inv_ne nu hx
  refine ⟨f, ?_⟩
  dsimp only
  intro hzero
  let κ : C(K × K, ℂ) := f.comp
    ⟨(fun p : K × K => p.1 * p.2⁻¹), continuous_fst.mul continuous_snd.inv⟩
  let J : C(K, ℂ) →L[ℂ] Lp ℂ (2 : ℝ≥0∞) nu :=
    ContinuousMap.toLp (E := ℂ) (2 : ℝ≥0∞) nu ℂ
  let y : C(K, ℂ) := kernelOperator nu κ (J h)
  have hzero_apply := congrArg
    (fun A : Lp ℂ (2 : ℝ≥0∞) nu →L[ℂ] Lp ℂ (2 : ℝ≥0∞) nu => A (J h)) hzero
  have hfixed : Lp.haarRightTranslation K x (J y) = J y := by
    apply sub_eq_zero.mp
    simpa only [ContinuousLinearMap.comp_apply, _root_.sub_apply,
      ContinuousLinearMap.id_apply, _root_.zero_apply,
      LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry] using hzero_apply
  have hpoint : ∀ s : K, y (s * x) = y s :=
    (Lp.haarRightTranslation_toLp_eq_iff K x y y).mp hfixed
  exact hfh (by simpa only [one_mul] using hpoint (1 : K))

end ContinuousMap
end

-- ===== from lean/Conjectures/MotzkinImported/UnitaryWeight.lean =====
section
/-
SPDX-License-Identifier: Apache-2.0
Authors: Formal Frontier Agents
-/

/- Ported from https://github.com/FormalFrontier/restricted-product-duality
   commit df6cc0bb4483970cf5eb7d668fc7cc6f2c8e581d
   original module RestrictedProductDuality.Analysis.UnitaryWeight.
   Local adaptation: import paths for the Lean 4.35 verification package. -/


/-!
# Detecting weights of commuting unitary actions

A nonidentity operator in a finite-dimensional complex unitary action of a commutative
monoid is detected by a common Circle weight. No topology or inverses on the source monoid
are required. The proof uses the full span of joint eigenspaces, rather than selecting an
arbitrary common eigenvector, which might belong to the trivial weight.

## References

The simultaneous-diagonalization input is Mathlib's
`LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute`. This finite-unitary argument is a step
in compact abelian character separation; the broader context is Neukirch--Schmidt--Wingberg,
*Cohomology of Number Fields*, corrected second edition, Theorem (1.1.11).
-/


open scoped InnerProductSpace

universe uG uV

variable {E : Type uV} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The real and imaginary symmetric parts, without dividing by two. -/
private def unitaryPart (U : E ≃ₗᵢ[ℂ] E) (b : Bool) : E →ₗ[ℂ] E :=
  if b then (-Complex.I) • (U.toLinearEquiv.toLinearMap - U.symm.toLinearEquiv.toLinearMap)
  else U.toLinearEquiv.toLinearMap + U.symm.toLinearEquiv.toLinearMap

private theorem unitaryPart_symmetric (U : E ≃ₗᵢ[ℂ] E) (b : Bool) :
    (unitaryPart U b).IsSymmetric := by
  intro v w
  cases b with
  | false =>
    change ⟪U v + U.symm v, w⟫_ℂ = ⟪v, U w + U.symm w⟫_ℂ
    rw [inner_add_left, inner_add_right, U.inner_map_eq_flip, U.symm.inner_map_eq_flip]
    simp only [LinearIsometryEquiv.symm_symm]
    exact add_comm _ _
  | true =>
    change ⟪(-Complex.I) • (U v - U.symm v), w⟫_ℂ =
      ⟪v, (-Complex.I) • (U w - U.symm w)⟫_ℂ
    simp only [inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
      U.inner_map_eq_flip, U.symm.inner_map_eq_flip, LinearIsometryEquiv.symm_symm,
      map_neg, Complex.conj_I, neg_neg]
    ring

private theorem commute_toLinearMap {U V : E ≃ₗᵢ[ℂ] E} (h : Commute U V) :
    Commute U.toLinearEquiv.toLinearMap V.toLinearEquiv.toLinearMap := by
  change U.toLinearEquiv.toLinearMap * V.toLinearEquiv.toLinearMap =
    V.toLinearEquiv.toLinearMap * U.toLinearEquiv.toLinearMap
  ext v
  exact congrArg (fun W : E ≃ₗᵢ[ℂ] E => W v) h.eq

private theorem commute_smul_right {A B : E →ₗ[ℂ] E} (h : Commute A B) (c : ℂ) :
    Commute A (c • B) := by
  change A * (c • B) = (c • B) * A
  rw [mul_smul_comm, smul_mul_assoc, h.eq]

private theorem unitaryPart_commute {U V : E ≃ₗᵢ[ℂ] E} (h : Commute U V)
    (b c : Bool) : Commute (unitaryPart U b) (unitaryPart V c) := by
  have h00 := commute_toLinearMap h
  have h01 := commute_toLinearMap h.inv_right
  have h10 := commute_toLinearMap h.inv_left
  have h11 := commute_toLinearMap h.inv_left.inv_right
  cases b <;> cases c
  · exact (h00.add_right h01).add_left (h10.add_right h11)
  · exact commute_smul_right ((h00.sub_right h01).add_left (h10.sub_right h11)) _
  · exact (commute_smul_right ((h00.add_right h01).sub_left
      (h10.add_right h11)).symm _).symm
  · exact (commute_smul_right (commute_smul_right ((h00.sub_right h01).sub_left
      (h10.sub_right h11)) _).symm _).symm

/-- A nonidentity action in a finite-dimensional commuting unitary representation is
 detected by a common Circle weight. The full joint-eigenspace span ensures detection of
 the specified action, not just existence of an arbitrary weight. -/
theorem MonoidHom.exists_circle_weight_ne_one
    {G : Type uG} [CommMonoid G]
    {E : Type uV} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [FiniteDimensional ℂ E] (ρ : G →* (E ≃ₗᵢ[ℂ] E))
    {x : G} (hx : ρ x ≠ 1) :
    ∃ χ : G →* Circle, χ x ≠ 1 ∧
      ∃ v : E, v ≠ 0 ∧ ∀ g : G, ρ g v = (χ g : ℂ) • v := by
  classical
  let T : G × Bool → E →ₗ[ℂ] E := fun i => unitaryPart (ρ i.1) i.2
  have hcomm (g h : G) : Commute (ρ g) (ρ h) := by
    change ρ g * ρ h = ρ h * ρ g
    rw [← ρ.map_mul, ← ρ.map_mul, mul_comm g h]
  let S : (G × Bool → ℂ) → Submodule ℂ E := fun μ =>
    ⨅ i, Module.End.eigenspace (T i) (μ i)
  have hspan : ⨆ μ, S μ = ⊤ :=
    LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute (T := T)
      (fun i => unitaryPart_symmetric (ρ i.1) i.2)
      (fun i j _ => unitaryPart_commute (hcomm i.1 j.1) i.2 j.2)
  have hdetect : ∃ μ v, v ∈ S μ ∧ ρ x v ≠ v := by
    by_contra! h
    apply hx
    ext w
    change ρ x w = w
    have hw : w ∈ ⨆ μ, S μ := by rw [hspan]; trivial
    exact Submodule.iSup_induction S (motive := fun v => ρ x v = v) hw
      (fun μ v hv => h μ v hv) (by simp)
      (fun v w hv hw => by rw [map_add, hv, hw])
  obtain ⟨μ, v, hv, hnot⟩ := hdetect
  have hv0 : v ≠ 0 := by
    rintro rfl
    exact hnot (by simp)
  have heig (i : G × Bool) : T i v = μ i • v :=
    Module.End.mem_eigenspace_iff.mp
      ((iInf_le (fun j => Module.End.eigenspace (T j) (μ j)) i) hv)
  let a : G → ℂ := fun g => (μ (g, false) + Complex.I * μ (g, true)) / 2
  have hweight (g : G) : ρ g v = a g • v := by
    have hA := heig (g, false)
    have hB := heig (g, true)
    change ρ g v + (ρ g).symm v = μ (g, false) • v at hA
    change (-Complex.I) • (ρ g v - (ρ g).symm v) = μ (g, true) • v at hB
    have hB' : ρ g v - (ρ g).symm v = (Complex.I * μ (g, true)) • v := by
      calc
        _ = Complex.I • ((-Complex.I) • (ρ g v - (ρ g).symm v)) := by
          simp [smul_smul]
        _ = Complex.I • (μ (g, true) • v) := by rw [hB]
        _ = _ := smul_smul _ _ _
    have hsum : (ρ g v + (ρ g).symm v) + (ρ g v - (ρ g).symm v) =
        (2 : ℂ) • ρ g v := by
      rw [two_smul ℂ]
      abel
    calc
      ρ g v = (2 : ℂ)⁻¹ • ((ρ g v + (ρ g).symm v) +
          (ρ g v - (ρ g).symm v)) := by
        rw [hsum, smul_smul]
        norm_num
      _ = (2 : ℂ)⁻¹ • (μ (g, false) • v + (Complex.I * μ (g, true)) • v) := by
        rw [hA, hB']
      _ = a g • v := by
        rw [← add_smul, smul_smul]
        congr 1
        dsimp only [a]
        ring
  have hnorm (g : G) : ‖a g‖ = 1 := by
    have hn := congrArg norm (hweight g)
    rw [(ρ g).norm_map, norm_smul] at hn
    apply mul_right_cancel₀ (norm_ne_zero_iff.mpr hv0)
    simpa only [one_mul] using hn.symm
  have hone : a 1 = 1 := by
    apply smul_left_injective ℂ hv0
    calc
      a 1 • v = ρ 1 v := (hweight 1).symm
      _ = (1 : ℂ) • v := by simp
  have hmul (g h : G) : a (g * h) = a g * a h := by
    apply smul_left_injective ℂ hv0
    calc
      a (g * h) • v = ρ (g * h) v := (hweight _).symm
      _ = ρ g (ρ h v) := by rw [ρ.map_mul]; rfl
      _ = ρ g (a h • v) := by rw [hweight h]
      _ = a h • (a g • v) := by rw [map_smul, hweight g]
      _ = (a g * a h) • v := by rw [smul_smul, mul_comm]
  let χ : G →* Circle :=
    { toFun := fun g => ⟨a g, mem_sphere_zero_iff_norm.mpr (hnorm g)⟩
      map_one' := by apply Circle.ext; exact hone
      map_mul' := fun g h => by apply Circle.ext; exact hmul g h }
  refine ⟨χ, ?_, v, hv0, fun g => hweight g⟩
  intro hχ
  apply hnot
  have ha : a x = 1 := congrArg (fun z : Circle => (z : ℂ)) hχ
  rw [hweight x, ha, one_smul]
end

-- ===== from lean/Conjectures/MotzkinImported/EigenspaceWeight.lean =====
section
/-
SPDX-License-Identifier: Apache-2.0
Authors: Formal Frontier Agents
-/

/- Ported from https://github.com/FormalFrontier/restricted-product-duality
   commit df6cc0bb4483970cf5eb7d668fc7cc6f2c8e581d
   original module RestrictedProductDuality.Analysis.EigenspaceWeight.
   Local adaptation: import paths for the Lean 4.35 verification package. -/


/-!
# Detecting weights in an invariant eigenspace

A commuting isometric action restricts to the original eigenspace of a linear
endomorphism. If that eigenspace is finite dimensional, a vector moved by the
action yields a detecting Circle weight with a nonzero vector in the same
ambient eigenspace. The ambient inner-product space need not be finite
dimensional or complete, and the acting commutative monoid need not be a group.

The inverse restriction uses the inverse of each original isometry, not an
inverse element of the monoid. Finite dimensionality is used only for
`MonoidHom.exists_circle_weight_ne_one` after the restriction is constructed.
-/


universe uG uH

section Restriction

variable {G : Type uG} [CommMonoid G]
    {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (S : Module.End ℂ H) («λ₀» : ℂ)

private theorem eigenspace_map_mem
    (hcomm : ∀ g z, S (ρ g z) = ρ g (S z)) (g : G)
    {a : H} (ha : a ∈ Module.End.eigenspace S «λ₀») :
    ρ g a ∈ Module.End.eigenspace S «λ₀» := by
  apply Module.End.mem_eigenspace_iff.mpr
  rw [hcomm, Module.End.mem_eigenspace_iff.mp ha, map_smul]

private theorem eigenspace_symm_mem
    (hcomm : ∀ g z, S (ρ g z) = ρ g (S z)) (g : G)
    {a : H} (ha : a ∈ Module.End.eigenspace S «λ₀») :
    (ρ g).symm a ∈ Module.End.eigenspace S «λ₀» := by
  apply Module.End.mem_eigenspace_iff.mpr
  apply (ρ g).injective
  calc
    ρ g (S ((ρ g).symm a)) = S (ρ g ((ρ g).symm a)) := (hcomm g _).symm
    _ = S a := by rw [(ρ g).apply_symm_apply]
    _ = «λ₀» • a := Module.End.mem_eigenspace_iff.mp ha
    _ = ρ g («λ₀» • (ρ g).symm a) := by rw [map_smul, (ρ g).apply_symm_apply]

private def eigenspaceEquiv
    (hcomm : ∀ g z, S (ρ g z) = ρ g (S z)) (g : G) :
    Module.End.eigenspace S «λ₀» ≃ₗᵢ[ℂ] Module.End.eigenspace S «λ₀» where
  toLinearEquiv :=
    { toFun := fun a => ⟨ρ g (a : H), eigenspace_map_mem ρ S «λ₀» hcomm g a.property⟩
      invFun := fun a => ⟨(ρ g).symm (a : H), eigenspace_symm_mem ρ S «λ₀» hcomm g a.property⟩
      left_inv := fun a => Subtype.ext ((ρ g).symm_apply_apply (a : H))
      right_inv := fun a => Subtype.ext ((ρ g).apply_symm_apply (a : H))
      map_add' := fun a b => Subtype.ext (map_add (ρ g) (a : H) (b : H))
      map_smul' := fun c a => Subtype.ext (map_smul (ρ g) c (a : H)) }
  norm_map' a := (ρ g).norm_map (a : H)

private theorem eigenspaceEquiv_coe_apply
    (hcomm : ∀ g z, S (ρ g z) = ρ g (S z)) (g : G)
    (a : Module.End.eigenspace S «λ₀») :
    (eigenspaceEquiv ρ S «λ₀» hcomm g a : H) = ρ g (a : H) := rfl

private def eigenspaceAction
    (hcomm : ∀ g z, S (ρ g z) = ρ g (S z)) :
    G →* (Module.End.eigenspace S «λ₀» ≃ₗᵢ[ℂ] Module.End.eigenspace S «λ₀») where
  toFun := eigenspaceEquiv ρ S «λ₀» hcomm
  map_one' := by
    apply LinearIsometryEquiv.ext
    intro a
    apply Subtype.ext
    simp only [eigenspaceEquiv_coe_apply, map_one, LinearIsometryEquiv.coe_one, id_eq]
  map_mul' g h := by
    apply LinearIsometryEquiv.ext
    intro a
    apply Subtype.ext
    simp only [eigenspaceEquiv_coe_apply, map_mul, LinearIsometryEquiv.coe_mul,
      Function.comp_apply]

private theorem eigenspaceAction_coe_apply
    (hcomm : ∀ g z, S (ρ g z) = ρ g (S z)) (g : G)
    (a : Module.End.eigenspace S «λ₀») :
    (eigenspaceAction ρ S «λ₀» hcomm g a : H) = ρ g (a : H) := rfl

end Restriction

/-- A moved vector in a finite-dimensional eigenspace gives a Circle character
that detects the moving element and a nonzero common weight vector in that
same eigenspace. Only the eigenspace, not the ambient space, must be finite
dimensional; the endomorphism is merely linear and its eigenvalue may be zero. -/
theorem MonoidHom.exists_circle_weight_ne_one_of_mem_eigenspace
    {G : Type uG} [CommMonoid G]
    {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (ρ : G →* (H ≃ₗᵢ[ℂ] H)) (S : Module.End ℂ H) («λ₀» : ℂ)
    [FiniteDimensional ℂ (Module.End.eigenspace S «λ₀»)]
    (hcomm : ∀ (g : G) (z : H), S (ρ g z) = ρ g (S z))
    {x : G} {v₀ : H} (hv : v₀ ∈ Module.End.eigenspace S «λ₀»)
    (hmove : ρ x v₀ ≠ v₀) :
    ∃ χ : G →* Circle, χ x ≠ 1 ∧
      ∃ w : H, w ≠ 0 ∧ w ∈ Module.End.eigenspace S «λ₀» ∧
        ∀ g : G, ρ g w = (χ g : ℂ) • w := by
  let E := Module.End.eigenspace S «λ₀»
  let τ := eigenspaceAction ρ S «λ₀» hcomm
  have hx : τ x ≠ 1 := by
    intro h
    apply hmove
    have he := congrArg (fun U : E ≃ₗᵢ[ℂ] E => (U ⟨v₀, hv⟩ : H)) h
    calc
      ρ x v₀ = (τ x ⟨v₀, hv⟩ : H) :=
        (eigenspaceAction_coe_apply ρ S «λ₀» hcomm x ⟨v₀, hv⟩).symm
      _ = ((1 : E ≃ₗᵢ[ℂ] E) ⟨v₀, hv⟩ : H) := he
      _ = v₀ := rfl
  obtain ⟨χ, hχ, w, hw, hweight⟩ := MonoidHom.exists_circle_weight_ne_one τ hx
  refine ⟨χ, hχ, (w : H), ?_, w.property, ?_⟩
  · intro hzero
    exact hw (Subtype.ext hzero)
  · intro g
    calc
      ρ g (w : H) = (τ g w : H) :=
        (eigenspaceAction_coe_apply ρ S «λ₀» hcomm g w).symm
      _ = (χ g : ℂ) • (w : H) := congrArg (fun a : E => (a : H)) (hweight g)
end

-- ===== from lean/Conjectures/MotzkinImported/CompactOperator.lean =====
section
/-
SPDX-License-Identifier: Apache-2.0
Authors: Formal Frontier Agents
-/

/- Ported from https://github.com/FormalFrontier/complex-analysis
   commit ec0323f84c5bf2e6639f4a4a02955264baa94e6a
   original module ComplexAnalysis.Analysis.InnerProductSpace.CompactOperator.
   Local adaptation: import paths for the Lean 4.35 verification package. -/


/-!
# Detecting eigenspaces of compact positive squares

For a compact operator `T` on a complete real or complex Hilbert space, a
continuous linear map `B` which is nonzero on the range of `T` detects a vector
in a nonzero, finite-dimensional eigenspace of `T.comp T.adjoint`.

The proof uses Mathlib's compact self-adjoint spectral theorem: all eigenspaces,
including the kernel, have dense span. No separability, ambient finite dimension,
normality of `T`, or commutation hypothesis on `B` is needed. The zero-product
identity is valid without compactness.

## References

The compact self-adjoint spectral theorem and adjoint identities are provided by
Mathlib's `Analysis.InnerProductSpace.Spectrum` and
`Analysis.InnerProductSpace.Adjoint`.
-/


namespace ContinuousLinearMap

universe u𝕜 uH

variable {𝕜 : Type u𝕜} [RCLike 𝕜]
variable {H : Type uH} [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
variable [CompleteSpace H]

/-- A continuous linear map annihilates `T T*` exactly when it annihilates `T`.
There is no commutation hypothesis on the two operators. -/
theorem comp_comp_adjoint_eq_zero_iff (B T : H →L[𝕜] H) :
    B.comp (T.comp T.adjoint) = 0 ↔ B.comp T = 0 := by
  constructor
  · intro h
    have hprod : (B.comp T).comp (B.comp T).adjoint = 0 := by
      rw [adjoint_comp]
      calc
        (B.comp T).comp (T.adjoint.comp B.adjoint) =
            (B.comp (T.comp T.adjoint)).comp B.adjoint := by
          ext v
          rfl
        _ = 0 := by rw [h]; rfl
    have hzero : (B.comp T).adjoint = 0 :=
      adjoint_comp_self_eq_zero_iff.mp (by
        simpa only [adjoint_adjoint] using hprod)
    apply adjoint.injective
    simpa using hzero
  · intro h
    calc
      B.comp (T.comp T.adjoint) = (B.comp T).comp T.adjoint := by
        ext v
        rfl
      _ = 0 := by rw [h]; rfl

/-- A nonzero defect on the range of a compact operator is detected on a
nonzero finite-dimensional eigenspace of its positive square. The eigenspace
has the submodule structure inherited from the original Hilbert space. -/
theorem exists_eigenvector_comp_adjoint_detected (T B : H →L[𝕜] H)
    (hT : IsCompactOperator T) (hBT : B.comp T ≠ 0) :
    ∃ eigenvalue : 𝕜, eigenvalue ≠ 0 ∧
      FiniteDimensional 𝕜 (Module.End.eigenspace (T.comp T.adjoint).toLinearMap eigenvalue) ∧
      ∃ v : H, (T.comp T.adjoint) v = eigenvalue • v ∧ B v ≠ 0 := by
  classical
  let S : H →L[𝕜] H := T.comp T.adjoint
  have hcompact : IsCompactOperator S := hT.comp_clm T.adjoint
  have hself : IsSelfAdjoint S := by
    apply isSelfAdjoint_iff'.mpr
    simp only [S, adjoint_comp, adjoint_adjoint]
  have hsymm : S.IsSymmetric := isSelfAdjoint_iff_isSymmetric.mp hself
  suffices hex : ∃ eigenvalue : 𝕜, eigenvalue ≠ 0 ∧
      ∃ v : H, S v = eigenvalue • v ∧ B v ≠ 0 by
    obtain ⟨eigenvalue, heigenvalue, v, hv, hBv⟩ := hex
    exact ⟨eigenvalue, heigenvalue,
      ContinuousLinearMap.finite_dimensional_eigenspace hcompact eigenvalue heigenvalue,
      v, hv, hBv⟩
  by_contra! h
  -- On the zero eigenspace `S` vanishes; on every other one `B` vanishes.
  have heigen (eigenvalue : 𝕜) (v : H)
      (hv : v ∈ Module.End.eigenspace S.toLinearMap eigenvalue) : (B.comp S) v = 0 := by
    have hv' : S v = eigenvalue • v := Module.End.mem_eigenspace_iff.mp hv
    by_cases heigenvalue : eigenvalue = 0
    · simp [ContinuousLinearMap.comp_apply, hv', heigenvalue]
    · simp [ContinuousLinearMap.comp_apply, hv', h eigenvalue heigenvalue v hv']
  let K : Submodule 𝕜 H :=
    ⨆ eigenvalue : 𝕜, Module.End.eigenspace S.toLinearMap eigenvalue
  have hclosure : K.topologicalClosure = ⊤ := by
    rw [← Submodule.orthogonal_orthogonal_eq_closure]
    have horth : Kᗮ = ⊥ :=
      orthogonalComplement_iSup_eigenspaces_eq_bot hcompact hsymm
    rw [horth]
    simp
  have hspan : ∀ v ∈ K, (B.comp S) v = 0 := by
    intro v hv
    exact Submodule.iSup_induction
      (fun eigenvalue : 𝕜 => Module.End.eigenspace S.toLinearMap eigenvalue)
      (motive := fun z : H => (B.comp S) z = 0) hv heigen
      (map_zero (B.comp S))
      (fun x y hx hy => by
        calc
          (B.comp S) (x + y) = (B.comp S) x + (B.comp S) y :=
            map_add (B.comp S) x y
          _ = 0 := by rw [hx, hy, add_zero])
  -- Continuity extends vanishing from the spectral span to its closure.
  have hzero : B.comp S = 0 := by
    ext v
    have hv : v ∈ closure (K : Set H) := by
      rw [← Submodule.topologicalClosure_coe, hclosure]
      trivial
    exact closure_minimal hspan
      (isClosed_singleton.preimage (B.comp S).continuous) hv
  exact hBT ((comp_comp_adjoint_eq_zero_iff B T).mp hzero)

end ContinuousLinearMap
end

-- ===== from lean/Conjectures/MotzkinImported/HaarCharacter.lean =====
section
/-
SPDX-License-Identifier: Apache-2.0
Authors: Formal Frontier Agents
-/

/- Ported from https://github.com/FormalFrontier/restricted-product-duality
   commit df6cc0bb4483970cf5eb7d668fc7cc6f2c8e581d
   original module RestrictedProductDuality.Analysis.HaarCharacter.
   Local adaptation: import paths for the Lean 4.35 verification package. -/


/-!
# Haar L² weights and compact-group character separation

A nonzero continuous complex-valued weight for the canonical Haar right-translation
action makes its Circle-valued function continuous. The translation/toLp equality
criterion converts each fixed translation separately to a pointwise weight identity;
continuity then follows from `Function.continuous_of_continuous_weight`.

For a compact Hausdorff commutative topological group,
`exists_continuous_character_ne_one` separates every nonidentity element by a
continuous Circle character. A convolution detecting the prescribed element gives
a compact operator `T`; a nonzero eigenspace of `T T*` contains a moved vector.
A detecting weight in that same eigenspace has a continuous representative, so
the Haar weight continuity criterion applies to the same algebraic character.

## References

The compact-Haar convolution and spectral argument follows the exposition
*Pontryagin bidual reflexivity*, §§1–2 and 9.1. The source context is
Neukirch–Schmidt–Wingberg, *Cohomology of Number Fields*, corrected second
edition, electronic version 2.3, Definition (1.1.10) and Theorem (1.1.11).
Only compact-group character separation is established here, not the full
locally compact duality theorem.
-/


open scoped ENNReal

universe u

namespace Function

/-- The Borel measurable structure used by Haar L² weights. -/
local instance haarWeightMeasurableSpace
    (K : Type u) [TopologicalSpace K] : MeasurableSpace K := borel K

/-- The measurable structure for Haar L² weights is the Borel structure. -/
local instance haarWeightBorelSpace (K : Type u) [TopologicalSpace K] :
    BorelSpace K := ⟨rfl⟩

/-- The L² exponent satisfies the lower bound required by the continuous-to-Lp map. -/
local instance twoLpExponentAtLeastOne : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩

/-- A Circle-valued function with a nonzero continuous weight for the canonical Haar
L² right-translation action is continuous. No homomorphism laws are assumed. -/
theorem continuous_of_toLp_haarRightTranslation_weight
    {K : Type u} [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K]
    (χ : K → Circle) (w : C(K, ℂ)) (hw : w ≠ 0)
    (hweight :
      let μ := MeasureTheory.Measure.haarMeasure
        (⊤ : TopologicalSpace.PositiveCompacts K)
      let J := ContinuousMap.toLp (E := ℂ) 2 μ ℂ
      let ρ := MeasureTheory.Lp.haarRightTranslation K
      ∀ g : K, ρ g (J w) = (χ g : ℂ) • J w) :
    Continuous χ := by
  let μ := MeasureTheory.Measure.haarMeasure
    (⊤ : TopologicalSpace.PositiveCompacts K)
  let J := ContinuousMap.toLp (E := ℂ) 2 μ ℂ
  let ρ := MeasureTheory.Lp.haarRightTranslation K
  change ∀ g : K, ρ g (J w) = (χ g : ℂ) • J w at hweight
  apply Function.continuous_of_continuous_weight χ w hw
  intro s g
  have htranslated : ρ g (J w) = J ((χ g : ℂ) • w) := by
    rw [map_smul]
    exact hweight g
  have hs :=
    (MeasureTheory.Lp.haarRightTranslation_toLp_eq_iff
      K g w ((χ g : ℂ) • w)).mp htranslated s
  simpa only [ContinuousMap.smul_apply, smul_eq_mul] using hs

end Function

/-- A nonidentity element of a compact Hausdorff commutative topological group is
detected by a continuous circle-valued character. The proof follows the compact-Haar
convolution and spectral argument in *Pontryagin bidual reflexivity*, §9.1. -/
theorem exists_continuous_character_ne_one
    {K : Type u} [CommGroup K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
    {x : K} (hx : x ≠ 1) :
    ∃ χ : K →ₜ* Circle, χ x ≠ 1 := by
  classical
  let _ : MeasurableSpace K := borel K
  let _ : BorelSpace K := ⟨rfl⟩
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  let _ : SecondCountableTopologyEither K ℂ := inferInstance
  let μ := MeasureTheory.Measure.haarMeasure
    (⊤ : TopologicalSpace.PositiveCompacts K)
  let H := MeasureTheory.Lp ℂ 2 μ
  let J := ContinuousMap.toLp (E := ℂ) 2 μ ℂ
  let ρ := MeasureTheory.Lp.haarRightTranslation K
  let U (g : K) : H →L[ℂ] H :=
    (ρ g).toLinearIsometry.toContinuousLinearMap
  obtain ⟨f, hf⟩ :=
    ContinuousMap.exists_haarRightTranslation_sub_id_comp_kernelOperator_toLp_ne_zero K x hx
  let κ_f : C(K × K, ℂ) := f.comp
    ⟨(fun p : K × K => p.1 * p.2⁻¹), continuous_fst.mul continuous_snd.inv⟩
  let C_f := ContinuousMap.kernelOperator μ κ_f
  let T_f := J.comp C_f
  let S_f := T_f.comp T_f.adjoint
  let B_x := U x - ContinuousLinearMap.id ℂ H
  have hBT : B_x.comp T_f ≠ 0 := hf
  have hC : IsCompactOperator C_f :=
    ContinuousMap.isCompactOperator_kernelOperator μ κ_f
  have hT : IsCompactOperator T_f := hC.clm_comp J
  obtain ⟨eigenvalue, heigenvalue, hfinite, v_detect, hv_detect_eigen, hdetect⟩ :=
    ContinuousLinearMap.exists_eigenvector_comp_adjoint_detected T_f B_x hT hBT
  let S : Module.End ℂ H := S_f.toLinearMap
  let _ : FiniteDimensional ℂ (Module.End.eigenspace S eigenvalue) := hfinite
  have hcomm (g : K) (z : H) : S (ρ g z) = ρ g (S z) := by
    change S_f (ρ g z) = ρ g (S_f z)
    have hcov : S_f.comp (U g) = (U g).comp S_f :=
      ContinuousMap.kernelOperator_toLp_comp_adjoint_haarRightTranslation_comm K f g
    simpa only [ContinuousLinearMap.comp_apply, U,
      LinearIsometry.coe_toContinuousLinearMap,
      LinearIsometryEquiv.coe_toLinearIsometry] using
      congrArg (fun A : H →L[ℂ] H => A z) hcov
  have hv_detect : v_detect ∈ Module.End.eigenspace S eigenvalue :=
    Module.End.mem_eigenspace_iff.mpr hv_detect_eigen
  have hmove : ρ x v_detect ≠ v_detect := by
    intro hfix
    apply hdetect
    change ρ x v_detect - v_detect = 0
    exact sub_eq_zero.mpr hfix
  obtain ⟨χ_alg, hχx, v_weight, hv_weight_ne, hv_weight, hweight⟩ :=
    MonoidHom.exists_circle_weight_ne_one_of_mem_eigenspace
      ρ S eigenvalue hcomm hv_detect hmove
  have hv_weight_eigen : S v_weight = eigenvalue • v_weight :=
    Module.End.mem_eigenspace_iff.mp hv_weight
  let w : C(K, ℂ) := eigenvalue⁻¹ • C_f (T_f.adjoint v_weight)
  have hJw : J w = v_weight := by
    calc
      J w = eigenvalue⁻¹ • J (C_f (T_f.adjoint v_weight)) :=
        J.map_smul eigenvalue⁻¹ (C_f (T_f.adjoint v_weight))
      _ = eigenvalue⁻¹ • S v_weight := rfl
      _ = eigenvalue⁻¹ • (eigenvalue • v_weight) := by rw [hv_weight_eigen]
      _ = v_weight := by
        rw [smul_smul, inv_mul_cancel₀ heigenvalue, one_smul]
  have hw : w ≠ 0 := by
    intro hw_zero
    apply hv_weight_ne
    calc
      v_weight = J w := hJw.symm
      _ = J 0 := congrArg J hw_zero
      _ = 0 := map_zero J
  have hL2weight : ∀ g : K, ρ g (J w) = (χ_alg g : ℂ) • J w := by
    intro g
    rw [hJw]
    exact hweight g
  have hχcont : Continuous (χ_alg : K → Circle) :=
    Function.continuous_of_toLp_haarRightTranslation_weight
      (χ_alg : K → Circle) w hw hL2weight
  let χ_cont : K →ₜ* Circle := ⟨χ_alg, hχcont⟩
  exact ⟨χ_cont, hχx⟩
end

-- ===== from lean/Conjectures/MotzkinImported/DualTransport.lean =====
section
/-
SPDX-License-Identifier: Apache-2.0
Authors: Formal Frontier Agents
-/


/- Ported from https://github.com/FormalFrontier/group-theory
   commit 221983a8c9169347f8f27e20fb092aefa625eef7
   original module GroupTheory.Topology.Algebra.ContinuousMonoidHom.
   Local adaptation: import paths for the Lean 4.35 verification package. -/


/-!
# Equivalences of continuous homomorphism spaces

A continuous multiplicative equivalence acts on continuous homomorphisms by
postcomposition. This is a homeomorphism for arbitrary monoids with topologies,
with no continuity assumption on their operations. For commutative codomains with
continuous multiplication, it is a continuous multiplicative equivalence.

The constructions use Mathlib's induced compact-open topology and its continuity
of fixed postcomposition. The multiplicative construction agrees with Mathlib's
`ContinuousMonoidHom.compRight` when the codomains are commutative topological groups.
Precomposition with the inverse of a continuous multiplicative equivalence likewise
gives domain transport, agreeing with Mathlib's algebraic domain congruence and,
for a commutative topological-group target, `ContinuousMonoidHom.compLeft`.
Coordinatewise equivalences lift to arbitrary dependent products, using Mathlib's
`MulEquiv.piCongrRight` and `Homeomorph.piCongrRight` data. These constructions
retain the original algebraic structures and topologies. Additive counterparts
of the transport and coordinatewise constructions are generated by `to_additive`.

For monoids `A` and `B` with topologies and a commutative topological group `E`,
Mathlib's coproduct identifies pairs of continuous homomorphisms into `E` with
continuous homomorphisms from `A × B`. The inverse restricts along the two factor
inclusions. Both sides retain their compact-open topologies; no continuity of the
source operations, source separation or local compactness is assumed. The algebraic
coproduct and restriction universal property only needs a commutative monoid `E`
with continuous multiplication.

## Main definitions

* `ContinuousMulEquiv.continuousMonoidHomCongrLeftHomeomorph`: domain transport
  on compact-open hom spaces, without continuous-operation hypotheses.
* `ContinuousMulEquiv.continuousMonoidHomCongrLeft`: its multiplicative refinement.
* `ContinuousMulEquiv.piCongrRight`: coordinatewise continuous multiplicative transport.
* `ContinuousMonoidHom.coprodContinuousMulEquiv`: the coproduct equivalence for
  compact-open continuous homomorphism spaces.

## References

* Mathlib's `Algebra.Group.Equiv.Basic` (Johannes Hölzl, Callum Sutton and
  Yury Kudryashov), for algebraic domain and dependent-product congruences.
* Mathlib's `Topology.Homeomorph.Lemmas` (Johannes Hölzl, Patrick Massot,
  Sébastien Gouëzel, Zhouhang Zhou and Reid Barton), for the Pi homeomorphism.
* Mathlib's `ContinuousMonoidHom.coprod`, `prodMap`, `inl`, and `inr` in
  `Topology.Algebra.ContinuousMonoidHom`, and fixed precomposition in
  `Topology.Algebra.Group.CompactOpen`.
* Mathlib's `MonoidHom.coprod` and `MonoidHom.coprod_unique` in `Algebra.Group.Prod`,
  for the algebraic coproduct and its universal property.
-/


universe u v w z

namespace ContinuousMulEquiv

variable (A : Type u) [Monoid A] [TopologicalSpace A]
variable {B : Type v} {C : Type w} {D : Type z}
variable [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D]

section Monoid

variable [Monoid B] [Monoid C] [Monoid D]

/-- Postcomposition by a continuous multiplicative equivalence is a homeomorphism
of continuous homomorphism spaces, with their induced compact-open topologies. -/
@[to_additive /-- Postcomposition by a continuous additive equivalence is a homeomorphism
of continuous additive homomorphism spaces, with their induced compact-open topologies. -/]
def continuousMonoidHomCongrRightHomeomorph (e : B ≃ₜ* C) :
    (A →ₜ* B) ≃ₜ (A →ₜ* C) where
  toFun χ := (e : B →ₜ* C).comp χ
  invFun χ := (e.symm : C →ₜ* B).comp χ
  left_inv χ := ContinuousMonoidHom.ext fun a => e.symm_apply_apply (χ a)
  right_inv χ := ContinuousMonoidHom.ext fun a => e.apply_symm_apply (χ a)
  continuous_toFun := ContinuousMonoidHom.continuous_comp_right _
  continuous_invFun := ContinuousMonoidHom.continuous_comp_right _

@[to_additive (attr := simp)]
theorem continuousMonoidHomCongrRightHomeomorph_apply (e : B ≃ₜ* C) (χ : A →ₜ* B) :
    continuousMonoidHomCongrRightHomeomorph A e χ = (e : B →ₜ* C).comp χ := rfl

@[to_additive (attr := simp)]
theorem continuousMonoidHomCongrRightHomeomorph_symm_apply (e : B ≃ₜ* C) (χ : A →ₜ* C) :
    (continuousMonoidHomCongrRightHomeomorph A e).symm χ =
      (e.symm : C →ₜ* B).comp χ := rfl

/-- Identity codomain transport induces the identity homeomorphism. -/
@[to_additive (attr := simp) /-- Identity codomain transport induces the identity homeomorphism. -/]
theorem continuousMonoidHomCongrRightHomeomorph_refl :
    continuousMonoidHomCongrRightHomeomorph A (ContinuousMulEquiv.refl B) =
      Homeomorph.refl (A →ₜ* B) := by
  ext χ a
  rfl

/-- Successive codomain transports agree with transport along the composite. -/
@[to_additive /-- Successive codomain transports agree with transport along the composite. -/]
theorem continuousMonoidHomCongrRightHomeomorph_trans (e : B ≃ₜ* C) (f : C ≃ₜ* D) :
    continuousMonoidHomCongrRightHomeomorph A (e.trans f) =
      (continuousMonoidHomCongrRightHomeomorph A e).trans
        (continuousMonoidHomCongrRightHomeomorph A f) := by
  ext χ a
  rfl

end Monoid

section CommMonoid

variable [CommMonoid B] [CommMonoid C] [CommMonoid D]
variable [ContinuousMul B] [ContinuousMul C] [ContinuousMul D]

/-- Postcomposition by a continuous multiplicative equivalence, as a continuous
multiplicative equivalence of continuous homomorphism spaces. -/
@[to_additive /-- Postcomposition by a continuous additive equivalence, as a continuous
additive equivalence of continuous additive homomorphism spaces. -/]
def continuousMonoidHomCongrRight (e : B ≃ₜ* C) : (A →ₜ* B) ≃ₜ* (A →ₜ* C) :=
  ContinuousMulEquiv.mk' (continuousMonoidHomCongrRightHomeomorph A e) (by
    intro χ ψ
    exact ContinuousMonoidHom.ext fun a => map_mul e (χ a) (ψ a))

@[to_additive (attr := simp)]
theorem continuousMonoidHomCongrRight_apply (e : B ≃ₜ* C) (χ : A →ₜ* B) :
    continuousMonoidHomCongrRight A e χ = (e : B →ₜ* C).comp χ := rfl

@[to_additive (attr := simp)]
theorem continuousMonoidHomCongrRight_symm_apply (e : B ≃ₜ* C) (χ : A →ₜ* C) :
    (continuousMonoidHomCongrRight A e).symm χ = (e.symm : C →ₜ* B).comp χ := rfl

/-- Identity codomain transport induces the identity continuous multiplicative equivalence. -/
@[to_additive (attr := simp) /-- Identity codomain transport induces the identity continuous
additive equivalence. -/]
theorem continuousMonoidHomCongrRight_refl :
    continuousMonoidHomCongrRight A (ContinuousMulEquiv.refl B) =
      ContinuousMulEquiv.refl (A →ₜ* B) := by
  ext χ a
  rfl

/-- Successive codomain transports agree with transport along the composite. -/
@[to_additive /-- Successive codomain transports agree with transport along the composite. -/]
theorem continuousMonoidHomCongrRight_trans (e : B ≃ₜ* C) (f : C ≃ₜ* D) :
    continuousMonoidHomCongrRight A (e.trans f) =
      (continuousMonoidHomCongrRight A e).trans (continuousMonoidHomCongrRight A f) := by
  ext χ a
  rfl

end CommMonoid

section CommGroup

variable [CommGroup B] [CommGroup C] [IsTopologicalGroup B] [IsTopologicalGroup C]

/-- For commutative topological groups, the homomorphism underlying codomain transport
is Mathlib's bundled postcomposition map. -/
@[to_additive /-- For commutative topological additive groups, the homomorphism underlying
codomain transport is Mathlib's bundled postcomposition map. -/]
theorem continuousMonoidHomCongrRight_toContinuousMonoidHom (e : B ≃ₜ* C) :
    (continuousMonoidHomCongrRight A e : (A →ₜ* B) →ₜ* (A →ₜ* C)) =
      ContinuousMonoidHom.compRight A (e : B →ₜ* C) := by
  ext χ a
  rfl

end CommGroup

end ContinuousMulEquiv

namespace ContinuousMonoidHom

section Product

variable {A : Type u} {B : Type v} {C : Type w} {D : Type z}
variable [Monoid A] [Monoid B] [Monoid C] [Monoid D]
variable [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C] [TopologicalSpace D]

/-- A product map applies each continuous homomorphism to its coordinate. -/
@[simp]
theorem prodMap_apply (f : A →ₜ* C) (g : B →ₜ* D) (x : A × B) :
    f.prodMap g x = (f x.1, g x.2) := rfl

/-- The left factor inclusion has one in the second coordinate. -/
@[simp]
theorem inl_apply (a : A) : inl A B a = (a, 1) := rfl

/-- The right factor inclusion has one in the first coordinate. -/
@[simp]
theorem inr_apply (b : B) : inr A B b = (1, b) := rfl

end Product

variable (A : Type u) (B : Type v) (E : Type w)
variable [Monoid A] [Monoid B] [TopologicalSpace A] [TopologicalSpace B]

variable {A B E} in
/-- Forgetting continuity sends a coproduct to the coproduct of monoid homomorphisms. -/
@[to_additive (attr := simp) /-- Forgetting continuity sends a coproduct to the coproduct
of additive monoid homomorphisms. -/]
theorem coe_coprod [CommMonoid E] [TopologicalSpace E] [ContinuousMul E]
    (f : A →ₜ* E) (g : B →ₜ* E) :
    (f.coprod g : (A × B) →* E) = (f : A →* E).coprod (g : B →* E) := by
  exact MonoidHom.ext fun _ => rfl

private theorem coprod_restrictions [CommMonoid E] [TopologicalSpace E] [ContinuousMul E]
    (f : A →ₜ* E) (g : B →ₜ* E) :
    ((f.coprod g).comp (inl A B), (f.coprod g).comp (inr A B)) = (f, g) := by
  apply Prod.ext
  · apply toMonoidHom_injective
    exact MonoidHom.coprod_comp_inl f.toMonoidHom g.toMonoidHom
  · apply toMonoidHom_injective
    exact MonoidHom.coprod_comp_inr f.toMonoidHom g.toMonoidHom

private theorem coprod_reconstruct [CommMonoid E] [TopologicalSpace E] [ContinuousMul E]
    (χ : (A × B) →ₜ* E) :
    (χ.comp (inl A B)).coprod (χ.comp (inr A B)) = χ := by
  apply toMonoidHom_injective
  exact MonoidHom.coprod_unique χ.toMonoidHom

section CommGroup

variable [CommGroup E] [TopologicalSpace E] [IsTopologicalGroup E]

/-- The coproduct of continuous homomorphisms into a commutative topological group
is a continuous multiplicative equivalence for the compact-open topologies. Its inverse restricts
along the two factor inclusions. -/
def coprodContinuousMulEquiv :
    ((A →ₜ* E) × (B →ₜ* E)) ≃ₜ* ((A × B) →ₜ* E) where
  toFun fg := fg.1.coprod fg.2
  invFun χ := (χ.comp (inl A B), χ.comp (inr A B))
  left_inv := by
    intro fg
    exact coprod_restrictions A B E fg.1 fg.2
  right_inv := by
    intro χ
    exact coprod_reconstruct A B E χ
  map_mul' := by
    intro fg hk
    exact ContinuousMonoidHom.ext fun ab =>
      mul_mul_mul_comm (fg.1 ab.1) (hk.1 ab.1) (fg.2 ab.2) (hk.2 ab.2)
  continuous_toFun := by
    -- Fixed pullbacks and pointwise multiplication need no source local compactness.
    change Continuous (fun fg : (A →ₜ* E) × (B →ₜ* E) =>
      fg.1.comp (fst A B) * fg.2.comp (snd A B))
    exact ((continuous_comp_left (C := E) (fst A B)).comp continuous_fst).mul
      ((continuous_comp_left (C := E) (snd A B)).comp continuous_snd)
  continuous_invFun := by
    exact (continuous_comp_left (C := E) (inl A B)).prodMk
      (continuous_comp_left (C := E) (inr A B))

/-- The forward map of the coproduct equivalence is the coproduct. -/
@[simp]
theorem coprodContinuousMulEquiv_apply (fg : (A →ₜ* E) × (B →ₜ* E)) :
    coprodContinuousMulEquiv A B E fg = fg.1.coprod fg.2 := rfl

/-- The inverse coproduct equivalence restricts to the factors. -/
@[simp]
theorem coprodContinuousMulEquiv_symm_apply (χ : (A × B) →ₜ* E) :
    (coprodContinuousMulEquiv A B E).symm χ =
      (χ.comp (inl A B), χ.comp (inr A B)) := rfl

/-- Evaluation of the coproduct equivalence is pointwise multiplication. -/
theorem coprodContinuousMulEquiv_apply_apply (fg : (A →ₜ* E) × (B →ₜ* E))
    (a : A) (b : B) :
    coprodContinuousMulEquiv A B E fg (a, b) = fg.1 a * fg.2 b := rfl

/-- Forgetting continuity gives the coproduct of monoid homomorphisms. -/
theorem coprodContinuousMulEquiv_toMonoidHom (fg : (A →ₜ* E) × (B →ₜ* E)) :
    (coprodContinuousMulEquiv A B E fg).toMonoidHom =
      fg.1.toMonoidHom.coprod fg.2.toMonoidHom := by
  exact MonoidHom.ext fun _ => rfl

end CommGroup

variable [CommMonoid E] [TopologicalSpace E] [ContinuousMul E]

/-- A continuous homomorphism out of a product is the coproduct of prescribed
factor maps exactly when its restrictions are those maps. -/
theorem coprod_eq_iff (f : A →ₜ* E) (g : B →ₜ* E) (χ : (A × B) →ₜ* E) :
    f.coprod g = χ ↔ χ.comp (inl A B) = f ∧ χ.comp (inr A B) = g := by
  constructor
  · rintro rfl
    have h := coprod_restrictions A B E f g
    exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
  · rintro ⟨hf, hg⟩
    rw [← hf, ← hg]
    exact coprod_reconstruct A B E χ

end ContinuousMonoidHom

namespace ContinuousMulEquiv

section Domain

variable (E : Type w) {A : Type u} {B : Type v} {C : Type z}
variable [Monoid A] [Monoid B] [Monoid C]
variable [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace C]

section Monoid

variable [Monoid E] [TopologicalSpace E]

/-- Precomposition with the inverse of a continuous multiplicative equivalence
is a homeomorphism of compact-open continuous homomorphism spaces. -/
@[to_additive /-- Precomposition with the inverse of a continuous additive equivalence
is a homeomorphism of compact-open continuous additive homomorphism spaces. -/]
def continuousMonoidHomCongrLeftHomeomorph (e : A ≃ₜ* B) :
    (A →ₜ* E) ≃ₜ (B →ₜ* E) where
  toFun χ := χ.comp (e.symm : B →ₜ* A)
  invFun χ := χ.comp (e : A →ₜ* B)
  left_inv χ := ContinuousMonoidHom.ext fun a => congrArg χ (e.symm_apply_apply a)
  right_inv χ := ContinuousMonoidHom.ext fun b => congrArg χ (e.apply_symm_apply b)
  continuous_toFun := ContinuousMonoidHom.continuous_comp_left _
  continuous_invFun := ContinuousMonoidHom.continuous_comp_left _

@[to_additive (attr := simp)]
theorem continuousMonoidHomCongrLeftHomeomorph_apply (e : A ≃ₜ* B) (χ : A →ₜ* E) :
    continuousMonoidHomCongrLeftHomeomorph E e χ = χ.comp (e.symm : B →ₜ* A) := rfl

@[to_additive (attr := simp)]
theorem continuousMonoidHomCongrLeftHomeomorph_symm_apply (e : A ≃ₜ* B) (χ : B →ₜ* E) :
    (continuousMonoidHomCongrLeftHomeomorph E e).symm χ = χ.comp (e : A →ₜ* B) := rfl

/-- Forgetting continuity commutes with domain transport. -/
@[to_additive /-- Forgetting continuity commutes with domain transport. -/]
theorem continuousMonoidHomCongrLeftHomeomorph_toMonoidHom
    (e : A ≃ₜ* B) (χ : A →ₜ* E) :
    (continuousMonoidHomCongrLeftHomeomorph E e χ).toMonoidHom =
      MulEquiv.monoidHomCongrLeftEquiv e.toMulEquiv χ.toMonoidHom := rfl

/-- The inverse transport also commutes with forgetting continuity. -/
@[to_additive /-- The inverse transport also commutes with forgetting continuity. -/]
theorem continuousMonoidHomCongrLeftHomeomorph_symm_toMonoidHom
    (e : A ≃ₜ* B) (χ : B →ₜ* E) :
    ((continuousMonoidHomCongrLeftHomeomorph E e).symm χ).toMonoidHom =
      (MulEquiv.monoidHomCongrLeftEquiv e.toMulEquiv).symm χ.toMonoidHom := rfl

/-- Identity domain transport is the identity homeomorphism. -/
@[to_additive (attr := simp) /-- Identity domain transport is the identity homeomorphism. -/]
theorem continuousMonoidHomCongrLeftHomeomorph_refl :
    continuousMonoidHomCongrLeftHomeomorph E (ContinuousMulEquiv.refl A) =
      Homeomorph.refl (A →ₜ* E) := by
  ext χ a
  rfl

/-- Successive domain transports agree with transport along their composite. -/
@[to_additive /-- Successive domain transports agree with transport along their composite. -/]
theorem continuousMonoidHomCongrLeftHomeomorph_trans (e : A ≃ₜ* B) (f : B ≃ₜ* C) :
    continuousMonoidHomCongrLeftHomeomorph E (e.trans f) =
      (continuousMonoidHomCongrLeftHomeomorph E e).trans
        (continuousMonoidHomCongrLeftHomeomorph E f) := by
  ext χ c
  rfl

end Monoid

section CommMonoid

variable [CommMonoid E] [TopologicalSpace E] [ContinuousMul E]

/-- Domain transport as a continuous multiplicative equivalence, with the same
homeomorphism as `continuousMonoidHomCongrLeftHomeomorph`. -/
@[to_additive /-- Domain transport as a continuous additive equivalence, with the same
homeomorphism as `continuousAddMonoidHomCongrLeftHomeomorph`. -/]
def continuousMonoidHomCongrLeft (e : A ≃ₜ* B) : (A →ₜ* E) ≃ₜ* (B →ₜ* E) :=
  ContinuousMulEquiv.mk' (continuousMonoidHomCongrLeftHomeomorph E e) (fun _ _ => rfl)

/-- The multiplicative transport retains the domain-transport homeomorphism. -/
@[to_additive (attr := simp) /-- The additive transport retains the domain-transport
homeomorphism. -/]
theorem continuousMonoidHomCongrLeft_toHomeomorph (e : A ≃ₜ* B) :
    (continuousMonoidHomCongrLeft E e).toHomeomorph =
      continuousMonoidHomCongrLeftHomeomorph E e := rfl

@[to_additive (attr := simp)]
theorem continuousMonoidHomCongrLeft_apply (e : A ≃ₜ* B) (χ : A →ₜ* E) :
    continuousMonoidHomCongrLeft E e χ = χ.comp (e.symm : B →ₜ* A) := rfl

@[to_additive (attr := simp)]
theorem continuousMonoidHomCongrLeft_symm_apply (e : A ≃ₜ* B) (χ : B →ₜ* E) :
    (continuousMonoidHomCongrLeft E e).symm χ = χ.comp (e : A →ₜ* B) := rfl

/-- The algebraic map of domain transport agrees with Mathlib's algebraic congruence
after forgetting continuity of the characters. -/
@[to_additive /-- The algebraic map of domain transport agrees with Mathlib's algebraic
congruence after forgetting continuity of the characters. -/]
theorem continuousMonoidHomCongrLeft_toMulEquiv_apply (e : A ≃ₜ* B) (χ : A →ₜ* E) :
    ((continuousMonoidHomCongrLeft E e).toMulEquiv χ).toMonoidHom =
      MulEquiv.monoidHomCongrLeft e.toMulEquiv χ.toMonoidHom := rfl

/-- The inverse algebraic transport agrees with the inverse algebraic congruence. -/
@[to_additive /-- The inverse algebraic transport agrees with the inverse algebraic
congruence. -/]
theorem continuousMonoidHomCongrLeft_symm_toMonoidHom (e : A ≃ₜ* B) (χ : B →ₜ* E) :
    ((continuousMonoidHomCongrLeft E e).symm χ).toMonoidHom =
      (MulEquiv.monoidHomCongrLeft e.toMulEquiv).symm χ.toMonoidHom := rfl

/-- Identity domain transport is the identity continuous multiplicative equivalence. -/
@[to_additive (attr := simp) /-- Identity domain transport is the identity continuous
additive equivalence. -/]
theorem continuousMonoidHomCongrLeft_refl :
    continuousMonoidHomCongrLeft E (ContinuousMulEquiv.refl A) =
      ContinuousMulEquiv.refl (A →ₜ* E) := by
  ext χ a
  rfl

/-- Successive domain transports agree with transport along their composite. -/
@[to_additive /-- Successive domain transports agree with transport along their composite. -/]
theorem continuousMonoidHomCongrLeft_trans (e : A ≃ₜ* B) (f : B ≃ₜ* C) :
    continuousMonoidHomCongrLeft E (e.trans f) =
      (continuousMonoidHomCongrLeft E e).trans (continuousMonoidHomCongrLeft E f) := by
  ext χ c
  rfl

end CommMonoid

section CommGroup

variable [CommGroup E] [TopologicalSpace E] [IsTopologicalGroup E]

/-- Under Mathlib's topological-group hypotheses, domain transport has underlying
continuous homomorphism `compLeft E e.symm`. -/
@[to_additive /-- Under Mathlib's topological additive-group hypotheses, domain transport
has underlying continuous homomorphism `compLeft E e.symm`. -/]
theorem continuousMonoidHomCongrLeft_toContinuousMonoidHom (e : A ≃ₜ* B) :
    (continuousMonoidHomCongrLeft E e : (A →ₜ* E) →ₜ* (B →ₜ* E)) =
      ContinuousMonoidHom.compLeft E (e.symm : B →ₜ* A) := by
  ext χ b
  rfl

end CommGroup

end Domain

section Pi

variable {I : Type u} {A : I → Type v} {B : I → Type w} {C : I → Type z}
variable [∀ i, Mul (A i)] [∀ i, Mul (B i)] [∀ i, Mul (C i)]
variable [∀ i, TopologicalSpace (A i)] [∀ i, TopologicalSpace (B i)]
variable [∀ i, TopologicalSpace (C i)]

/-- A family of continuous multiplicative equivalences induces a continuous
multiplicative equivalence of dependent products, with Mathlib's algebraic Pi data. -/
@[to_additive /-- A family of continuous additive equivalences induces a continuous
additive equivalence of dependent products, with Mathlib's algebraic Pi data. -/]
def piCongrRight (e : ∀ i, A i ≃ₜ* B i) : (∀ i, A i) ≃ₜ* (∀ i, B i) where
  toMulEquiv := MulEquiv.piCongrRight fun i => (e i).toMulEquiv
  continuous_toFun := (Homeomorph.piCongrRight fun i => (e i).toHomeomorph).continuous_toFun
  continuous_invFun := (Homeomorph.piCongrRight fun i => (e i).toHomeomorph).continuous_invFun

@[to_additive (attr := simp)]
theorem piCongrRight_apply (e : ∀ i, A i ≃ₜ* B i) (a : ∀ i, A i) (i : I) :
    piCongrRight e a i = e i (a i) := rfl

@[to_additive (attr := simp)]
theorem piCongrRight_symm_apply (e : ∀ i, A i ≃ₜ* B i) (b : ∀ i, B i) (i : I) :
    (piCongrRight e).symm b i = (e i).symm (b i) := rfl

/-- Forgetting topology gives Mathlib's coordinatewise multiplicative equivalence. -/
@[to_additive (attr := simp) /-- Forgetting topology gives Mathlib's coordinatewise
additive equivalence. -/]
theorem piCongrRight_toMulEquiv (e : ∀ i, A i ≃ₜ* B i) :
    (piCongrRight e : (∀ i, A i) ≃* (∀ i, B i)) =
      MulEquiv.piCongrRight fun i => (e i : A i ≃* B i) := rfl

/-- Forgetting multiplication gives Mathlib's coordinatewise homeomorphism. -/
@[to_additive (attr := simp) /-- Forgetting addition gives Mathlib's coordinatewise
homeomorphism. -/]
theorem piCongrRight_toHomeomorph (e : ∀ i, A i ≃ₜ* B i) :
    (piCongrRight e).toHomeomorph = Homeomorph.piCongrRight fun i => (e i).toHomeomorph := by
  ext a i
  rfl

/-- Coordinatewise identity transport is the identity. -/
@[to_additive (attr := simp) /-- Coordinatewise identity transport is the identity. -/]
theorem piCongrRight_refl :
    (piCongrRight fun i => ContinuousMulEquiv.refl (A i)) =
      ContinuousMulEquiv.refl (∀ i, A i) := by
  ext a i
  rfl

/-- Inverting coordinatewise transport inverts each coordinate equivalence. -/
@[to_additive (attr := simp) /-- Inverting coordinatewise transport inverts each coordinate
 equivalence. -/]
theorem piCongrRight_symm (e : ∀ i, A i ≃ₜ* B i) :
    (piCongrRight e).symm = piCongrRight fun i => (e i).symm := by
  ext b i
  rfl

/-- Composition of coordinatewise transports is coordinatewise composition. -/
@[to_additive /-- Composition of coordinatewise transports is coordinatewise composition. -/]
theorem piCongrRight_trans (e : ∀ i, A i ≃ₜ* B i) (f : ∀ i, B i ≃ₜ* C i) :
    (piCongrRight e).trans (piCongrRight f) = piCongrRight fun i => (e i).trans (f i) := by
  ext a i
  rfl

end Pi

end ContinuousMulEquiv
end

-- ===== from lean/Conjectures/MotzkinImported/DualEvaluation.lean =====
section
/-
SPDX-License-Identifier: Apache-2.0
Authors: Formal Frontier Agents
-/


/- Ported from https://github.com/FormalFrontier/group-theory
   commit 221983a8c9169347f8f27e20fb092aefa625eef7
   original module GroupTheory.Topology.PontryaginDual.
   Local adaptation: import paths for the Lean 4.35 verification package. -/


/-!
# Pontryagin dual transport and bidual evaluation

Precomposition by a continuous multiplicative equivalence gives a continuous
multiplicative equivalence of the entire Pontryagin duals with their compact-open
topologies. The direction is contravariant: an equivalence `A ≃ₜ* B` gives
`PontryaginDual B ≃ₜ* PontryaginDual A`. This transport requires only monoids with
topologies, without local compactness or continuity of their operations.

For a monoid with a topology, evaluation at a point is a continuous circle-valued
character of its Pontryagin dual. When the monoid and the circle form a locally
compact pair, these characters assemble into a continuous homomorphism to the
bidual, equipped with its iterated compact-open topology.

The evaluation homomorphism is natural under continuous monoid homomorphisms.
If the dual and the circle also form a locally compact pair, evaluation on the
dual is a section of the dual of evaluation. This triangular identity does not
assert that evaluation on the original monoid is an isomorphism.

## Main definitions

* `PontryaginDual.mapEquiv`: contravariant transport of the whole compact-open dual
  along a continuous multiplicative equivalence.
* `PontryaginDual.evalHom`: canonical evaluation as an algebraic homomorphism into
  the compact-open bidual, without a locally compact pair hypothesis.
* `PontryaginDual.eval`: the canonical continuous homomorphism into the bidual.

## References

* Neukirch, Schmidt and Wingberg, *Cohomology of Number Fields*, Chapter I, §1,
  (1.1.10)–(1.1.11), for canonical bidual evaluation and its naturality.
* Mathlib's `Topology.Algebra.PontryaginDual` and
  `Topology.Algebra.ContinuousMonoidHom`, for `PontryaginDual.map` and continuous
  multiplicative equivalences.
* Mathlib's `Topology.Algebra.Group.CompactOpen`, for fixed precomposition via
  `ContinuousMonoidHom.compLeft` and `ContinuousMonoidHom.continuous_comp_left`,
  and, with `Topology.CompactOpen`, for compact-open evaluation and currying on
  the existing continuous homomorphism spaces.
* Mathlib's `MonoidHom.eval` and `AddChar.doubleDualEmb` are algebraic counterparts;
  `AddChar.doubleDualEquiv` in `Analysis.Fourier.FiniteAbelian.PontryaginDuality`
  gives finite-character biduality. Those abstract-character models are not
  substituted for the continuous characters or topologies used here.
-/


universe u v

namespace PontryaginDual

section MapEquiv

/-- Precomposition by a continuous multiplicative equivalence, as a contravariant
continuous multiplicative equivalence of the whole compact-open Pontryagin duals.
Its inverse is precomposition by the inverse equivalence. -/
noncomputable def mapEquiv {A : Type u} {B : Type v} [Monoid A] [Monoid B]
    [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ* B) :
    PontryaginDual B ≃ₜ* PontryaginDual A where
  toFun := map (e : A →ₜ* B)
  invFun := map (e.symm : B →ₜ* A)
  left_inv := by
    intro χ
    refine PontryaginDual.ext fun b => ?_
    simp only [map_apply, ContinuousMonoidHom.coe_coe, e.apply_symm_apply]
  right_inv := by
    intro ψ
    refine PontryaginDual.ext fun a => ?_
    simp only [map_apply, ContinuousMonoidHom.coe_coe, e.symm_apply_apply]
  map_mul' := _root_.map_mul (map (e : A →ₜ* B))
  continuous_toFun := (map (e : A →ₜ* B)).continuous
  continuous_invFun := (map (e.symm : B →ₜ* A)).continuous

variable {A : Type u} {B : Type v}
variable [Monoid A] [Monoid B] [TopologicalSpace A] [TopologicalSpace B]

/-- The continuous homomorphism underlying dual transport is the dual map. -/
@[simp] theorem mapEquiv_toContinuousMonoidHom (e : A ≃ₜ* B) :
    (mapEquiv e : PontryaginDual B →ₜ* PontryaginDual A) = map (e : A →ₜ* B) := rfl

/-- A transported character is evaluated by applying the source equivalence first. -/
@[simp] theorem mapEquiv_apply (e : A ≃ₜ* B) (χ : PontryaginDual B) (a : A) :
    mapEquiv e χ a = χ (e a) := rfl

/-- Inverse dual transport is precomposition by the inverse equivalence. -/
@[simp] theorem mapEquiv_symm_apply (e : A ≃ₜ* B) (ψ : PontryaginDual A) (b : B) :
    (mapEquiv e).symm ψ b = ψ (e.symm b) := rfl

/-- Transport along the inverse equivalence is inverse dual transport. -/
@[simp] theorem mapEquiv_symm (e : A ≃ₜ* B) :
    mapEquiv e.symm = (mapEquiv e).symm := rfl

variable (A) in
/-- The identity equivalence induces the identity equivalence of the dual. -/
@[simp] theorem mapEquiv_refl :
    mapEquiv (ContinuousMulEquiv.refl A) = ContinuousMulEquiv.refl (PontryaginDual A) := by
  refine ContinuousMulEquiv.ext fun χ => PontryaginDual.ext fun a => ?_
  rfl

universe w

/-- Dual transport reverses the order of composition of equivalences. -/
theorem mapEquiv_trans {C : Type w} [Monoid C] [TopologicalSpace C]
    (e : A ≃ₜ* B) (f : B ≃ₜ* C) :
    mapEquiv (e.trans f) = (mapEquiv f).trans (mapEquiv e) := by
  refine ContinuousMulEquiv.ext fun χ => PontryaginDual.ext fun a => ?_
  rfl

end MapEquiv

/-- Canonical evaluation as an algebraic homomorphism into the compact-open
Pontryagin bidual. For each point, fixed evaluation is a continuous character;
continuity in the source point is not asserted. -/
noncomputable def evalHom (A : Type u) [Monoid A] [TopologicalSpace A] :
    A →* PontryaginDual (PontryaginDual A) where
  toFun a :=
    { toFun := fun χ => χ a
      map_one' := one_apply a
      map_mul' := fun χ ψ => ContinuousMonoidHom.mul_apply χ ψ a
      continuous_toFun := continuous_eval_const (F := A →ₜ* Circle) a }
  map_one' := PontryaginDual.ext fun χ => _root_.map_one χ
  map_mul' := fun a b => PontryaginDual.ext fun χ => _root_.map_mul χ a b

/-- Fixed evaluation pairs a point with a continuous circle-valued character. -/
@[simp] theorem evalHom_apply {A : Type u} [Monoid A] [TopologicalSpace A]
    (a : A) (χ : PontryaginDual A) : evalHom A a χ = χ a := rfl

/-- The canonical continuous homomorphism into the Pontryagin bidual, sending
`a` to the character `χ ↦ χ a`. The locally compact pair hypothesis supplies
joint evaluation on the original monoid; no local compactness of its dual is needed. -/
noncomputable def eval (A : Type u) [Monoid A] [TopologicalSpace A] [LocallyCompactPair A Circle] :
    A →ₜ* PontryaginDual (PontryaginDual A) where
  toMonoidHom := evalHom A
  continuous_toFun := ContinuousMonoidHom.continuous_of_continuous_uncurry _
    (continuous_snd.eval (F := A →ₜ* Circle) continuous_fst)

/-- Forgetting continuity of canonical evaluation gives the algebraic evaluation map. -/
theorem eval_toMonoidHom (A : Type u) [Monoid A] [TopologicalSpace A]
    [LocallyCompactPair A Circle] : (eval A).toMonoidHom = evalHom A := rfl

variable {A : Type u} [Monoid A] [TopologicalSpace A] [LocallyCompactPair A Circle]

/-- Evaluating the bidual character associated to `a` at `χ` gives `χ a`. -/
@[simp] theorem eval_apply (a : A) (χ : PontryaginDual A) : eval A a χ = χ a := rfl

/-- Canonical bidual evaluation commutes with continuous monoid homomorphisms
and their twice-contravariant Pontryagin dual maps. -/
theorem eval_naturality {B : Type v} [Monoid B] [TopologicalSpace B]
    [LocallyCompactPair B Circle] (f : A →ₜ* B) :
    (map (map f)).comp (eval A) = (eval B).comp f := by
  refine ContinuousMonoidHom.ext fun a => PontryaginDual.ext fun χ => ?_
  simp only [ContinuousMonoidHom.coe_comp, Function.comp_apply, map_apply, eval_apply]

/-- Evaluation on the Pontryagin dual is a section of the dual of evaluation. -/
theorem map_eval_comp_eval [LocallyCompactPair (PontryaginDual A) Circle] :
    (map (eval A)).comp (eval (PontryaginDual A)) =
      ContinuousMonoidHom.id (PontryaginDual A) := by
  refine ContinuousMonoidHom.ext fun χ => PontryaginDual.ext fun a => ?_
  simp only [ContinuousMonoidHom.coe_comp, Function.comp_apply, map_apply, eval_apply,
    ContinuousMonoidHom.coe_id, id_eq]

end PontryaginDual

namespace PontryaginDual

/-- Contravariant transport of circle-valued characters is generic domain transport
along the inverse equivalence. -/
theorem mapEquiv_eq_continuousMonoidHomCongrLeft {A : Type u} {B : Type v}
    [Monoid A] [Monoid B] [TopologicalSpace A] [TopologicalSpace B] (e : A ≃ₜ* B) :
    mapEquiv e = ContinuousMulEquiv.continuousMonoidHomCongrLeft Circle e.symm := by
  ext χ a
  rfl

end PontryaginDual
end

-- ===== from lean/Conjectures/MotzkinImported/CharacterIntegral.lean =====
section
/-
SPDX-License-Identifier: Apache-2.0
Authors: Formal Frontier Agents
-/


/- Ported from https://github.com/FormalFrontier/group-theory
   commit 221983a8c9169347f8f27e20fb092aefa625eef7
   original module GroupTheory.Topology.PontryaginDual.Integral.
   Local adaptation: import paths for the Lean 4.35 verification package. -/


/-!
# Integrals of Pontryagin characters

A nontrivial continuous circle-valued character has integral zero against any
left-invariant measure. Applying this to the quotient of two distinct characters
gives their off-diagonal orthogonality. The domain need only be a monoid with
measurable translations; neither compactness nor finiteness of the measure is
required. The Bochner integral is zero by definition for nonintegrable functions.

The proof uses Mathlib's change-of-variables formula for the Bochner integral,
`MeasureTheory.map_mul_left_eq_self`, and the existing complex coercion of `Circle`.
-/


open MeasureTheory
open scoped ComplexConjugate

universe u

namespace PontryaginDual

variable {K : Type u} [Monoid K] [TopologicalSpace K]
  [MeasurableSpace K] [OpensMeasurableSpace K] [MeasurableMul K]
  (μ : Measure K) [Measure.IsMulLeftInvariant μ]

/-- The integral of a nontrivial Pontryagin character against a left-invariant
measure is zero. -/
theorem integral_eq_zero_of_ne_one (χ : PontryaginDual K) (hχ : χ ≠ 1) :
    (∫ x, (χ x : ℂ) ∂μ) = 0 := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : K, χ g ≠ 1 :=
    not_forall.mp fun h => hχ (ext fun x => by simpa only [one_apply] using h x)
  have hm : StronglyMeasurable (fun x : K => (χ x : ℂ)) :=
    (continuous_subtype_val.comp (map_continuous χ)).stronglyMeasurable
  have htranslate : (∫ x, (χ (g * x) : ℂ) ∂μ) = ∫ x, (χ x : ℂ) ∂μ := by
    simpa only [map_mul_left_eq_self] using
      (integral_map_of_stronglyMeasurable (μ := μ) (measurable_const_mul g) hm).symm
  have hmul : (χ g : ℂ) * (∫ x, (χ x : ℂ) ∂μ) = ∫ x, (χ x : ℂ) ∂μ := by
    rw [← integral_const_mul]
    simpa only [_root_.map_mul, Circle.coe_mul] using htranslate
  have hzero : ((χ g : ℂ) - 1) * (∫ x, (χ x : ℂ) ∂μ) = 0 := by
    rw [sub_mul, one_mul, hmul, sub_self]
  have hgC : (χ g : ℂ) ≠ 1 := by
    intro h
    exact hg ((Circle.coe_eq_one (x := χ g)).mp h)
  exact (mul_eq_zero.mp hzero).resolve_left (sub_ne_zero.mpr hgC)

/-- Distinct Pontryagin characters are orthogonal under integration against any
left-invariant measure. -/
theorem integral_mul_conj_eq_zero (χ ψ : PontryaginDual K) (hχψ : χ ≠ ψ) :
    (∫ x, (χ x : ℂ) * conj (ψ x : ℂ) ∂μ) = 0 := by
  have hne : χ * ψ⁻¹ ≠ 1 := fun h => hχψ (mul_inv_eq_one.mp h)
  calc
    (∫ x, (χ x : ℂ) * conj (ψ x : ℂ) ∂μ) =
        ∫ x, ((χ * ψ⁻¹) x : ℂ) ∂μ := by
      apply integral_congr_ae
      exact Filter.Eventually.of_forall fun x => by
        change (χ x : ℂ) * conj (ψ x : ℂ) = ((χ * ψ⁻¹) x : ℂ)
        calc
          (χ x : ℂ) * conj (ψ x : ℂ) =
              (χ x : ℂ) * (((ψ x)⁻¹ : Circle) : ℂ) :=
            congrArg (fun z : ℂ => (χ x : ℂ) * z)
              (Circle.coe_inv_eq_conj (ψ x)).symm
          _ = ((χ x * (ψ x)⁻¹ : Circle) : ℂ) :=
            (Circle.coe_mul (χ x) ((ψ x)⁻¹)).symm
          _ = ((χ * ψ⁻¹) x : ℂ) := rfl
    _ = 0 := integral_eq_zero_of_ne_one μ (χ * ψ⁻¹) hne

end PontryaginDual
end

-- ===== from lean/Conjectures/MotzkinImported/CharacterStoneWeierstrass.lean =====
section
/-
SPDX-License-Identifier: Apache-2.0
Authors: Formal Frontier Agents
-/


/- Ported from https://github.com/FormalFrontier/group-theory
   commit 221983a8c9169347f8f27e20fb092aefa625eef7
   original module GroupTheory.Topology.PontryaginDual.StoneWeierstrass.
   Local adaptation: import paths for the Lean 4.35 verification package. -/


/-!
# Uniform density of scalar Pontryagin characters

A point-separating subgroup of the Pontryagin dual of a compact monoid has
complex linear span dense in the continuous complex-valued functions. The
characters are the original continuous `Circle`-valued monoid homomorphisms,
composed with the coercion `Circle → ℂ`.

The scalar characters form a multiplicative monoid containing one. Inversion
in the subgroup gives closure under complex conjugation, so their algebraic
span is a star subalgebra. Density then follows from Mathlib's scalar
Stone–Weierstrass theorem in the existing topology on `C(K, ℂ)`, which is the
uniform topology for compact `K`.

## References

* Mathlib's `ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints`
  supplies the scalar Stone–Weierstrass theorem.
* Mathlib's `Algebra.adjoin_eq_span` and the proof of
  `span_fourier_closure_eq_top` in `Analysis.Fourier.AddCircle` supply the
  algebraic-span bridge and its continuous-map closure formulation.
-/


universe u

namespace PontryaginDual

/-- If a subgroup of continuous circle-valued characters separates points of a
compact monoid, the complex linear span of its scalar characters is uniformly
dense in `C(K, ℂ)`. This is a bridge to the scalar Stone–Weierstrass theorem;
it needs neither a measure nor separation or countability assumptions on `K`. -/
theorem topologicalClosure_span_eq_top_of_separatesPoints
    {K : Type u} [Monoid K] [TopologicalSpace K] [CompactSpace K]
    (S : Subgroup (PontryaginDual K))
    (hS : ∀ x y : K, x ≠ y → ∃ χ ∈ S, χ x ≠ χ y) :
    (Submodule.span ℂ
      {f : C(K, ℂ) | ∃ χ ∈ S, ∀ x, f x = (χ x : ℂ)}).topologicalClosure = ⊤ := by
  let M : Submonoid C(K, ℂ) :=
    { carrier := {f | ∃ χ ∈ S, ∀ x, f x = (χ x : ℂ)}
      one_mem' := ⟨1, S.one_mem, fun x => by simp⟩
      mul_mem' := by
        rintro f g ⟨χ, hχ, hf⟩ ⟨ψ, hψ, hg⟩
        refine ⟨χ * ψ, S.mul_mem hχ hψ, fun x => ?_⟩
        rw [ContinuousMap.mul_apply, hf, hg]
        change (χ x : ℂ) * (ψ x : ℂ) = ((χ x * ψ x : Circle) : ℂ)
        exact (Circle.coe_mul (χ x) (ψ x)).symm }
  let A : StarSubalgebra ℂ C(K, ℂ) :=
    { toSubalgebra := Algebra.adjoin ℂ (M : Set C(K, ℂ))
      star_mem' := by
        change Algebra.adjoin ℂ (M : Set C(K, ℂ)) ≤
          star (Algebra.adjoin ℂ (M : Set C(K, ℂ)))
        refine Algebra.adjoin_le ?_
        rintro f ⟨χ, hχ, hf⟩
        refine Algebra.subset_adjoin ⟨χ⁻¹, S.inv_mem hχ, fun x => ?_⟩
        rw [ContinuousMap.star_apply, hf]
        exact (Circle.coe_inv_eq_conj (χ x)).symm }
  have hA : A.SeparatesPoints := by
    intro x y hxy
    obtain ⟨χ, hχ, hχxy⟩ := hS x y hxy
    let f : C(K, ℂ) :=
      (⟨fun z : Circle => (z : ℂ), continuous_subtype_val⟩ : C(Circle, ℂ)).comp χ.toContinuousMap
    have hf : f ∈ A := Algebra.subset_adjoin ⟨χ, hχ, fun _ => rfl⟩
    exact ⟨f, ⟨f, hf, rfl⟩, fun h => hχxy (Circle.coe_injective h)⟩
  have hspan : A.toSubalgebra.toSubmodule =
      Submodule.span ℂ (M : Set C(K, ℂ)) := by
    change (Algebra.adjoin ℂ (M : Set C(K, ℂ))).toSubmodule = _
    rw [Algebra.adjoin_eq_span, Submonoid.closure_eq]
  change (Submodule.span ℂ (M : Set C(K, ℂ))).topologicalClosure = ⊤
  rw [← hspan]
  exact congrArg (fun B : StarSubalgebra ℂ C(K, ℂ) => B.toSubalgebra.toSubmodule)
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints A hA)

end PontryaginDual
end

-- ===== from lean/Conjectures/MotzkinImported/CharacterSaturation.lean =====
section
/-
SPDX-License-Identifier: Apache-2.0
Authors: Formal Frontier Agents
-/


/- Ported from https://github.com/FormalFrontier/group-theory
   commit 221983a8c9169347f8f27e20fb092aefa625eef7
   original module GroupTheory.Topology.PontryaginDual.Saturation.
   Local adaptation: import paths for the Lean 4.35 verification package. -/


/-!
# Saturation of uniformly spanning character sets

On a compact monoid carrying a finite nonzero left-invariant measure, a set of
continuous circle-valued characters with uniformly dense complex linear span
contains every character. Consequently, a point-separating subgroup of the
Pontryagin dual is the whole dual.

The proof integrates against a missing character. Orthogonality annihilates the
span, whereas uniform approximation of that character would give a nonzero
diagonal integral.

## References

* `PontryaginDual.integral_mul_conj_eq_zero` supplies character orthogonality.
* `PontryaginDual.topologicalClosure_span_eq_top_of_separatesPoints` supplies the
  scalar Stone–Weierstrass density bridge for the subgroup corollary.
* Mathlib's bounded-continuous-function integrability and Bochner integral norm
  estimate supply the uniform error bound.
-/


open MeasureTheory
open scoped ComplexConjugate

universe u

/-- A set of characters whose scalar complex span is uniformly dense contains
every character, provided the compact monoid carries a finite nonzero
left-invariant measure. -/
theorem PontryaginDual.eq_univ_of_topologicalClosure_span_eq_top
    {K : Type u} [Monoid K] [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K] [MeasurableMul K]
    (μ : MeasureTheory.Measure K) [MeasureTheory.IsFiniteMeasure μ]
    [NeZero μ] [MeasureTheory.Measure.IsMulLeftInvariant μ]
    (S : Set (PontryaginDual K))
    (hS : (Submodule.span ℂ
      {f : C(K, ℂ) | ∃ χ ∈ S, ∀ x, f x = (χ x : ℂ)}).topologicalClosure = ⊤) :
    S = Set.univ := by
  classical
  apply Set.eq_univ_of_forall
  intro γ
  by_contra hγ
  let V : Submodule ℂ C(K, ℂ) := Submodule.span ℂ
    {f : C(K, ℂ) | ∃ χ ∈ S, ∀ x, f x = (χ x : ℂ)}
  have hV : V.topologicalClosure = ⊤ := hS
  let p : C(K, ℂ) :=
    (⟨fun z : Circle => (z : ℂ), continuous_subtype_val⟩ : C(Circle, ℂ)).comp γ.toContinuousMap
  have hcontinuous_integrable (f : C(K, ℂ)) : Integrable (fun x => f x) μ := by
    exact BoundedContinuousFunction.integrable μ
      (ContinuousMap.equivBoundedOfCompact K ℂ f)
  have hweighted_integrable (f : C(K, ℂ)) :
      Integrable (fun x => f x * conj (γ x : ℂ)) μ := by
    change Integrable (fun x => (f * star p) x) μ
    exact hcontinuous_integrable (f * star p)
  have hvanish (f : C(K, ℂ)) (hf : f ∈ V) :
      (∫ x, f x * conj (γ x : ℂ) ∂μ) = 0 := by
    refine Submodule.span_induction (R := ℂ)
      (p := fun (f : C(K, ℂ)) _ =>
        (∫ x, f x * conj (γ x : ℂ) ∂μ) = 0) ?_ ?_ ?_ ?_ hf
    · rintro f ⟨χ, hχ, hfχ⟩
      have hχγ : χ ≠ γ := fun h => hγ (h ▸ hχ)
      simpa only [hfχ] using
        PontryaginDual.integral_mul_conj_eq_zero μ χ γ hχγ
    · simp
    · intro f g _ _ hf hg
      simp only [ContinuousMap.add_apply, add_mul]
      rw [integral_add (hweighted_integrable f) (hweighted_integrable g), hf, hg,
        add_zero]
    · intro c f _ hf
      simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc]
      rw [integral_const_mul, hf, mul_zero]
  have hclosure : p ∈ closure (V : Set C(K, ℂ)) := by
    rw [← Submodule.topologicalClosure_coe, hV]
    exact Submodule.mem_top
  obtain ⟨f, hf, hdist⟩ :=
    Metric.mem_closure_iff.mp hclosure (1 / 2) (by norm_num)
  have hnorm : ‖p - f‖ < (1 / 2 : ℝ) := by
    simpa only [dist_eq_norm] using hdist
  have hdiag : (∫ x, p x * conj (γ x : ℂ) ∂μ) =
      μ.real Set.univ • (1 : ℂ) := by
    calc
      _ = ∫ _ : K, (1 : ℂ) ∂μ := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall fun x => by
          change (γ x : ℂ) * conj (γ x : ℂ) = 1
          rw [← Circle.coe_inv_eq_conj, ← Circle.coe_mul, mul_inv_cancel,
            Circle.coe_one]
      _ = _ := integral_const _
  have herror : (∫ x, (p x - f x) * conj (γ x : ℂ) ∂μ) =
      μ.real Set.univ • (1 : ℂ) := by
    simp_rw [sub_mul]
    rw [integral_sub (hweighted_integrable p) (hweighted_integrable f),
      hdiag, hvanish f hf, sub_zero]
  have hbound : ‖∫ x, (p x - f x) * conj (γ x : ℂ) ∂μ‖ ≤
      ‖p - f‖ * μ.real Set.univ := by
    apply norm_integral_le_of_norm_le_const
    exact Filter.Eventually.of_forall fun x => by
      calc
        ‖(p x - f x) * conj (γ x : ℂ)‖ = ‖p x - f x‖ := by
          rw [norm_mul, Complex.norm_conj, Circle.norm_coe, mul_one]
        _ ≤ ‖p - f‖ := (p - f).norm_coe_le_norm x
  have hm : 0 < μ.real Set.univ := measureReal_univ_pos (μ := μ)
  rw [herror, norm_smul, Real.norm_eq_abs, abs_of_pos hm, norm_one, mul_one] at hbound
  have hsmall : ‖p - f‖ < 1 := lt_trans hnorm (by norm_num)
  have hlt : ‖p - f‖ * μ.real Set.univ < μ.real Set.univ := by
    simpa only [one_mul] using mul_lt_mul_of_pos_right hsmall hm
  exact (not_lt_of_ge hbound) hlt

/-- A point-separating subgroup of characters of a compact monoid is the whole
dual if the monoid carries a finite nonzero left-invariant measure. -/
theorem PontryaginDual.subgroup_eq_top_of_separatesPoints
    {K : Type u} [Monoid K] [TopologicalSpace K] [CompactSpace K]
    [MeasurableSpace K] [OpensMeasurableSpace K] [MeasurableMul K]
    (μ : MeasureTheory.Measure K) [MeasureTheory.IsFiniteMeasure μ]
    [NeZero μ] [MeasureTheory.Measure.IsMulLeftInvariant μ]
    (S : Subgroup (PontryaginDual K))
    (hS : ∀ x y : K, x ≠ y → ∃ χ ∈ S, χ x ≠ χ y) :
    S = ⊤ := by
  have hset : (S : Set (PontryaginDual K)) = Set.univ :=
    PontryaginDual.eq_univ_of_topologicalClosure_span_eq_top μ
      (S : Set (PontryaginDual K))
      (PontryaginDual.topologicalClosure_span_eq_top_of_separatesPoints S hS)
  apply Subgroup.ext
  intro χ
  change χ ∈ (S : Set (PontryaginDual K)) ↔ χ ∈ (⊤ : Subgroup (PontryaginDual K))
  rw [hset]
  simp only [Set.mem_univ, Subgroup.mem_top]
end

-- ===== from lean/Conjectures/MotzkinImported/DiscreteBidual.lean =====
section
/-
SPDX-License-Identifier: Apache-2.0
Authors: Formal Frontier Agents
-/

/- Ported from https://github.com/FormalFrontier/group-theory
   commit 221983a8c9169347f8f27e20fb092aefa625eef7
   original module GroupTheory.Topology.PontryaginDual.Discrete.Surjective.
   Local adaptation: import paths for the Lean 4.35 verification package. -/


/-!
# Surjectivity of evaluation for discrete groups

Every continuous circle-valued character of the compact-open Pontryagin dual of
a discrete group is evaluation at a group element. The group need not be
commutative: the evaluation characters separate points of the dual, and
saturation with respect to Haar measure makes their subgroup the whole bidual.

This is a surjectivity theorem, not an injectivity or reflexivity theorem for
noncommutative groups.

## References

* Neukirch, Schmidt and Wingberg, *Cohomology of Number Fields*, Chapter I, §1,
  (1.1.11), for bidual evaluation in the classical abelian setting.
* Mathlib's `Topology.Algebra.PontryaginDual` supplies compactness of the dual of
  a discrete monoid, and `MeasureTheory.Measure.Haar.Basic` supplies Haar measure.
* `PontryaginDual.subgroup_eq_top_of_separatesPoints` supplies saturation of a
  point-separating subgroup of characters.
-/


universe u

/-- Canonical Pontryagin evaluation is surjective for every discrete group,
without a commutativity hypothesis on that group. -/
theorem PontryaginDual.eval_surjective_of_discrete
    (A : Type u) [Group A] [TopologicalSpace A] [DiscreteTopology A] :
    Function.Surjective (PontryaginDual.eval A) := by
  classical
  let : MeasurableSpace (PontryaginDual A) := borel (PontryaginDual A)
  let : BorelSpace (PontryaginDual A) := ⟨rfl⟩
  let μ : MeasureTheory.Measure (PontryaginDual A) :=
    MeasureTheory.Measure.haar (G := PontryaginDual A)
  let : MeasureTheory.Measure.IsHaarMeasure μ := inferInstance
  let : MeasureTheory.IsFiniteMeasure μ := inferInstance
  let : NeZero μ := inferInstance
  have h_range : (PontryaginDual.eval A).toMonoidHom.range = ⊤ := by
    apply PontryaginDual.subgroup_eq_top_of_separatesPoints μ
    intro χ ψ hχψ
    have h : ¬ ∀ a : A, χ a = ψ a := by
      intro h
      exact hχψ (PontryaginDual.ext h)
    obtain ⟨a, ha⟩ := not_forall.mp h
    refine ⟨PontryaginDual.eval A a, ?_, ?_⟩
    · exact MonoidHom.mem_range.mpr ⟨a, rfl⟩
    · simpa only [PontryaginDual.eval_apply] using ha
  change Function.Surjective (PontryaginDual.eval A).toMonoidHom
  exact MonoidHom.range_eq_top.mp h_range
end

-- ===== from lean/Conjectures/MotzkinDualRestriction.lean =====
section
/-! Continuous characters of a compact abelian group restrict densely to the
dual of any discrete subgroup. No continuous extension of an individual
character of a dense abstract subgroup is asserted or used. -/
namespace Motzkin

theorem denseRange_dual_map {H G : Type*} [CommGroup H] [CommGroup G]
    [TopologicalSpace H] [DiscreteTopology H]
    [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (f : H →ₜ* G) (hf : Function.Injective f) :
    DenseRange (PontryaginDual.map f) := by
  classical
  let r := PontryaginDual.map f
  let R : Subgroup (PontryaginDual H) := r.toMonoidHom.range
  let K : Subgroup (PontryaginDual H) := R.topologicalClosure
  have hK : K=⊤ := by
    apply top_unique
    intro ψ _
    by_contra hψ
    let _ : IsClosed (K : Set (PontryaginDual H)) := R.isClosed_topologicalClosure
    let _ : K.Normal := inferInstance
    let Q := PontryaginDual H ⧸ K
    let _ : CompactSpace Q := inferInstance
    let _ : IsTopologicalGroup Q := inferInstance
    let _ : T3Space Q := QuotientGroup.instT3Space K
    let _ : T2Space Q := inferInstance
    let q : PontryaginDual H →ₜ* Q :=
      {toMonoidHom := QuotientGroup.mk' K,
       continuous_toFun := QuotientGroup.continuous_mk}
    have hq (z : PontryaginDual H) : q z=1 ↔ z ∈ K := QuotientGroup.eq_one_iff z
    have hqψ : q ψ ≠ 1 := fun h => hψ ((hq ψ).mp h)
    obtain ⟨θ,hθ⟩ := exists_continuous_character_ne_one hqψ
    let ξ : PontryaginDual (PontryaginDual H) := θ.comp q
    obtain ⟨h,hh⟩ := PontryaginDual.eval_surjective_of_discrete H ξ
    have hkill (χ : PontryaginDual G) : ξ (r χ)=1 := by
      change θ (q (r χ))=1
      rw [(hq (r χ)).mpr (R.le_topologicalClosure ⟨χ,rfl⟩),map_one]
    have hfh : f h=1 := by
      by_contra hne
      obtain ⟨χ,hχ⟩ := exists_continuous_character_ne_one hne
      apply hχ
      calc
        χ (f h) = PontryaginDual.eval H h (r χ) := rfl
        _ = ξ (r χ) := DFunLike.congr_fun hh (r χ)
        _ = 1 := hkill χ
    have hh1 : h=1 := hf (hfh.trans f.map_one.symm)
    have hξ : ξ=1 := by rw [← hh,hh1,map_one]
    apply hθ
    change ξ ψ=1
    rw [hξ]
    rfl
  change Dense (Set.range r)
  rw [dense_iff_closure_eq]
  change (K : Set (PontryaginDual H))=Set.univ
  rw [hK]
  rfl

end Motzkin
end

-- ===== from lean/Conjectures/MotzkinCharacterLower.lean =====
section
/-! Averaging circle windows proves the character lower bound without
classifying the closed image of the character. -/
namespace Motzkin

open MeasureTheory MeasureTheory.Measure Metric

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G]

def characterBall (χ : G →+ UnitAddCircle) (r : ℝ) (t : UnitAddCircle) : Set G :=
  χ ⁻¹' ball t (r/2)

theorem measurableSet_characterBall (χ : G →+ UnitAddCircle) (hχ : Measurable χ)
    (r : ℝ) (t : UnitAddCircle) : MeasurableSet (characterBall χ r t) :=
  measurableSet_ball.preimage hχ

omit [MeasurableSpace G] in
theorem characterBall_avoids_step (χ : G →+ UnitAddCircle) (r : ℝ) (t : UnitAddCircle)
    (a : G) (ha : r ≤ ‖χ a‖) : ∀ x ∈ characterBall χ r t, x+a ∉ characterBall χ r t := by
  intro x hx hxa
  change dist (χ x) t < r/2 at hx
  change dist (χ (x+a)) t < r/2 at hxa
  have he : dist (χ (x+a)) (χ x)=‖χ a‖ := by
    rw [dist_eq_norm,map_add]
    congr 1
    abel
  have hh := dist_triangle (χ (x+a)) t (χ x)
  rw [he,dist_comm t (χ x)] at hh
  linarith

omit [AddCommGroup G] [MeasurableSpace G] in
theorem circle_ball_measure (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    (volume : Measure UnitAddCircle).real (ball 0 (r/2))=r := by
  unfold Measure.real
  rw [← measure_congr (AddCircle.closedBall_ae_eq_ball (x:=(0:UnitAddCircle)) (ε:=r/2)),
    AddCircle.volume_closedBall]
  have he : 2*(r/2)=r := by ring
  rw [he,min_eq_right hr1,ENNReal.toReal_ofReal hr0]

omit [MeasurableSpace G] in
theorem indicator_characterBall (χ : G →+ UnitAddCircle) (r : ℝ) (t : UnitAddCircle) (x : G) :
    indicator (characterBall χ r t) x = indicator (ball (0:UnitAddCircle) (r/2)) (t-χ x) := by
  classical
  have he : x ∈ characterBall χ r t ↔ t-χ x ∈ ball (0:UnitAddCircle) (r/2) := by
    change dist (χ x) t < r/2 ↔ dist (t-χ x) 0 < r/2
    rw [dist_comm (χ x) t,dist_eq_norm,dist_zero_right]
  simp only [indicator,Set.indicator_apply,he]

/-- A translated circle window captures at least its length under any
probability measure on the source. -/
theorem exists_characterBall_measure (μ : Measure G) [IsProbabilityMeasure μ]
    (χ : G →+ UnitAddCircle) (hχ : Measurable χ) (r : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∃ t : UnitAddCircle, r ≤ μ.real (characterBall χ r t) := by
  classical
  let : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  let C : Set UnitAddCircle := ball 0 (r/2)
  have hC : MeasurableSet C := measurableSet_ball
  let E : Set (UnitAddCircle × G) := {p | p.1-χ p.2 ∈ C}
  have hE : MeasurableSet E := hC.preimage (measurable_fst.sub (hχ.comp measurable_snd))
  let F : UnitAddCircle → G → ℝ := fun t x => indicator C (t-χ x)
  have hF : Integrable (Function.uncurry F) ((volume : Measure UnitAddCircle).prod μ) :=
    (integrable_const (1:ℝ)).indicator hE
  have hinner : ∀ x : G, (∫ t, F t x)=r := by
    intro x
    change (∫ t : UnitAddCircle, indicator C (t-χ x))=r
    rw [integral_sub_right_eq_self,integral_indicator volume hC]
    exact circle_ball_measure r hr0 hr1
  have havg : (∫ t : UnitAddCircle, ∫ x, F t x ∂μ)=r := by
    rw [integral_integral_swap hF]
    simp only [hinner]
    simp
  have hfiber : ∀ t : UnitAddCircle, (∫ x, F t x ∂μ)=μ.real (characterBall χ r t) := by
    intro t
    have he : (fun x => F t x)=indicator (characterBall χ r t) := by
      funext x
      exact (indicator_characterBall χ r t x).symm
    rw [he,integral_indicator μ (measurableSet_characterBall χ hχ r t)]
  obtain ⟨t,ht⟩ := exists_integral_le hF.integral_prod_left
  simp only [Function.uncurry] at ht
  rw [havg,hfiber t] at ht
  exact ⟨t,ht⟩

/-- Every measurable circle character gives a Borel/measurable avoiding set
of at least the claimed character value. -/
theorem character_lower_bound (μ : Measure G) [IsProbabilityMeasure μ]
    (χ : G →+ UnitAddCircle) (hχ : Measurable χ) (a b : G) :
    ∃ A : Set G, MeasurableSet A ∧ Avoids A a b ∧ min ‖χ a‖ ‖χ b‖ ≤ μ.real A := by
  let r : ℝ := min ‖χ a‖ ‖χ b‖
  have hr0 : 0 ≤ r := le_min (norm_nonneg _) (norm_nonneg _)
  have hr1 : r ≤ 1 := by
    have ha := AddCircle.norm_le_half_period (1:ℝ) (x:=χ a) (by norm_num)
    have hh : r ≤ ‖χ a‖ := min_le_left _ _
    norm_num only [abs_one] at ha
    linarith
  obtain ⟨t,ht⟩ := exists_characterBall_measure μ χ hχ r hr0 hr1
  refine ⟨characterBall χ r t,measurableSet_characterBall χ hχ r t,?_,ht⟩
  intro x hx
  exact ⟨characterBall_avoids_step χ r t a (min_le_left _ _) x hx,
    characterBall_avoids_step χ r t b (min_le_right _ _) x hx⟩

end Motzkin
end

-- ===== from lean/Conjectures/MotzkinFiniteTheorem.lean =====
section
/-! The exact two-difference character theorem for every finite abelian group
generated by the two marked elements, with both optimizing objects attained. -/
namespace Motzkin

open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

variable {G : Type*} [AddCommGroup G] [Fintype G]

theorem finite_character_independent (a b : G) (χ : G →+ UnitAddCircle) :
    ∃ A : Finset G, (∀ x ∈ A, x+a ∉ A ∧ x+b ∉ A) ∧
      min ‖χ a‖ ‖χ b‖ ≤ (A.card:ℝ)/(Fintype.card G:ℝ) := by
  classical
  let : MeasurableSpace G := ⊤
  let : MeasurableSingletonClass G := ⟨fun _ => trivial⟩
  let μ : Measure G := ((count : Measure G) Set.univ)⁻¹ • count
  let : IsProbabilityMeasure μ := inferInstance
  have huniv : (count : Measure G) Set.univ = (Fintype.card G : ℝ≥0∞) := by
    simpa only [Finset.coe_univ,Finset.card_univ] using
      (count_apply_finset (Finset.univ : Finset G))
  have hratio : ∀ A : Set G, μ.real A = ((Set.toFinite A).toFinset.card:ℝ)/(Fintype.card G:ℝ) := by
    intro A
    change ((((count : Measure G) Set.univ)⁻¹ • (count : Measure G)) A).toReal = _
    rw [Measure.smul_apply,smul_eq_mul,huniv,count_apply_finite A (Set.toFinite A)]
    simp [ENNReal.toReal_mul,ENNReal.toReal_inv,div_eq_mul_inv,mul_comm]
  obtain ⟨A,hmeas,hA,hval⟩ := character_lower_bound μ χ measurable_from_top a b
  refine ⟨(Set.toFinite A).toFinset,?_,?_⟩
  · intro x hx
    have hxA : x ∈ A := by simpa using hx
    have hh := hA x hxA
    simpa using hh
  · rwa [hratio A] at hval

theorem exists_maximum_independent (a b : G) :
    ∃ A : Finset G, (∀ x ∈ A, x+a ∉ A ∧ x+b ∉ A) ∧
      ∀ B : Finset G, (∀ x ∈ B, x+a ∉ B ∧ x+b ∉ B) → B.card ≤ A.card := by
  classical
  let S : Finset (Finset G) := (Finset.univ.powerset).filter
    (fun A => ∀ x ∈ A, x+a ∉ A ∧ x+b ∉ A)
  have hmem : ∀ A : Finset G, A ∈ S ↔ (∀ x ∈ A, x+a ∉ A ∧ x+b ∉ A) := by
    intro A
    simp only [S,Finset.mem_filter,Finset.mem_powerset,Finset.subset_univ,true_and]
  have hS : S.Nonempty := by
    refine ⟨∅,(hmem ∅).mpr ?_⟩
    simp
  obtain ⟨A,hA,hmax⟩ := Finset.exists_max_image S Finset.card hS
  exact ⟨A,(hmem A).mp hA,fun B hB => hmax B ((hmem B).mpr hB)⟩

/-- Exact finite Motzkin density and character maximization. The independent
set and character are both actual attaining witnesses. -/
theorem finite_two_difference_theorem (a b : G)
    (hgen : AddSubgroup.closure ({a,b} : Set G)=⊤) :
    ∃ A : Finset G, ∃ χ : G →+ UnitAddCircle,
      (∀ x ∈ A, x+a ∉ A ∧ x+b ∉ A) ∧
      (A.card:ℝ)/(Fintype.card G:ℝ)=min ‖χ a‖ ‖χ b‖ ∧
      (∀ B : Finset G, (∀ x ∈ B, x+a ∉ B ∧ x+b ∉ B) → B.card ≤ A.card) ∧
      ∀ ψ : G →+ UnitAddCircle, min ‖ψ a‖ ‖ψ b‖ ≤ min ‖χ a‖ ‖χ b‖ := by
  obtain ⟨A,hA,hmax⟩ := exists_maximum_independent a b
  obtain ⟨χ,hχ⟩ := finite_independent_character a b hgen A hA
  have hupper : ∀ ψ : G →+ UnitAddCircle,
      min ‖ψ a‖ ‖ψ b‖ ≤ (A.card:ℝ)/(Fintype.card G:ℝ) := by
    intro ψ
    obtain ⟨B,hB,hψ⟩ := finite_character_independent a b ψ
    have hc : (B.card:ℝ) ≤ A.card := by exact_mod_cast hmax B hB
    exact hψ.trans (div_le_div_of_nonneg_right hc (Nat.cast_nonneg _))
  have he := le_antisymm hχ (hupper χ)
  exact ⟨A,χ,hA,he,hmax,fun ψ => (hupper ψ).trans he.le⟩

end Motzkin
end

-- ===== from lean/Conjectures/MotzkinDensity.lean =====
section
/-! Actual measurable-set suprema and continuous-character suprema. The
character lower bound is general; the equality here is the complete finite case. -/
namespace Motzkin

open MeasureTheory MeasureTheory.Measure

variable {G : Type*} [AddCommGroup G] [MeasurableSpace G]

noncomputable def density (μ : Measure G) (a b : G) : ℝ :=
  sSup {ρ : ℝ | ∃ A : Set G, MeasurableSet A ∧ Avoids A a b ∧ ρ=μ.real A}

theorem density_candidates_nonempty (μ : Measure G) (a b : G) :
    {ρ : ℝ | ∃ A : Set G, MeasurableSet A ∧ Avoids A a b ∧ ρ=μ.real A}.Nonempty := by
  refine ⟨μ.real ∅,∅,MeasurableSet.empty,?_,rfl⟩
  intro x hx
  exact hx.elim

theorem density_candidates_bounded (μ : Measure G) [IsProbabilityMeasure μ] (a b : G) :
    BddAbove {ρ : ℝ | ∃ A : Set G, MeasurableSet A ∧ Avoids A a b ∧ ρ=μ.real A} := by
  refine ⟨1,?_⟩
  rintro ρ ⟨A,_,_,rfl⟩
  exact measureReal_le_one

theorem le_density (μ : Measure G) [IsProbabilityMeasure μ] {a b : G} {A : Set G}
    (hA : MeasurableSet A) (havoid : Avoids A a b) : μ.real A ≤ density μ a b :=
  le_csSup (density_candidates_bounded μ a b) ⟨A,hA,havoid,rfl⟩

theorem density_le (μ : Measure G) {a b : G} {r : ℝ}
    (h : ∀ A : Set G, MeasurableSet A → Avoids A a b → μ.real A ≤ r) : density μ a b ≤ r := by
  apply csSup_le (density_candidates_nonempty μ a b)
  rintro ρ ⟨A,hA,havoid,rfl⟩
  exact h A hA havoid

theorem density_le_half [MeasurableAdd G] (μ : Measure G) [IsProbabilityMeasure μ]
    [IsAddLeftInvariant μ] (a b : G) : density μ a b ≤ 1/2 := by
  apply density_le μ
  intro A hA havoid
  exact avoiding_measure_le_half μ hA (fun x hx => (havoid x hx).1)

section ContinuousCharacters

variable [TopologicalSpace G]

noncomputable def characterValue (a b : G) : ℝ :=
  sSup (Set.range (fun χ : ContinuousAddMonoidHom G UnitAddCircle => min ‖χ a‖ ‖χ b‖))

omit [MeasurableSpace G] in
theorem character_candidates_nonempty (a b : G) :
    (Set.range (fun χ : ContinuousAddMonoidHom G UnitAddCircle => min ‖χ a‖ ‖χ b‖)).Nonempty :=
  Set.range_nonempty _

omit [MeasurableSpace G] in
theorem character_candidates_bounded (a b : G) :
    BddAbove (Set.range (fun χ : ContinuousAddMonoidHom G UnitAddCircle => min ‖χ a‖ ‖χ b‖)) := by
  refine ⟨1/2,?_⟩
  rintro r ⟨χ,rfl⟩
  have hh := AddCircle.norm_le_half_period (1:ℝ) (x:=χ a) (by norm_num)
  norm_num only [abs_one] at hh
  exact (min_le_left _ _).trans hh

omit [MeasurableSpace G] in
theorem le_characterValue (a b : G) (χ : ContinuousAddMonoidHom G UnitAddCircle) :
    min ‖χ a‖ ‖χ b‖ ≤ characterValue a b :=
  le_csSup (character_candidates_bounded a b) ⟨χ,rfl⟩

theorem characterValue_le_density [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ]
    (a b : G) : characterValue a b ≤ density μ a b := by
  apply csSup_le (character_candidates_nonempty a b)
  rintro r ⟨χ,rfl⟩
  obtain ⟨A,hA,havoid,hr⟩ := character_lower_bound μ χ.toAddMonoidHom χ.continuous.measurable a b
  exact hr.trans (le_density μ hA havoid)

theorem finite_measure_le_characterValue [Fintype G] [DiscreteTopology G] [BorelSpace G]
    [MeasurableAdd G] (μ : Measure G) [IsProbabilityMeasure μ] [IsAddLeftInvariant μ]
    (a b : G) (hgen : AddSubgroup.closure ({a,b} : Set G)=⊤)
    {A : Set G} (hA : MeasurableSet A) (havoid : Avoids A a b) :
    μ.real A ≤ characterValue a b := by
  classical
  obtain ⟨t,ht⟩ := exists_translatedCount_ge μ hA (Finset.univ : Finset G)
  let B : Finset G := Finset.univ.filter (fun x => x+t ∈ A)
  have hB : ∀ x ∈ B, x+a ∉ B ∧ x+b ∉ B := by
    intro x hx
    have hxA := (Finset.mem_filter.mp hx).2
    constructor
    · intro hxa
      have hh := (Finset.mem_filter.mp hxa).2
      apply (havoid (x+t) hxA).1
      simpa only [add_assoc,add_comm,add_left_comm] using hh
    · intro hxb
      have hh := (Finset.mem_filter.mp hxb).2
      apply (havoid (x+t) hxA).2
      simpa only [add_assoc,add_comm,add_left_comm] using hh
  have hρ : μ.real A ≤ (B.card:ℝ)/(Fintype.card G:ℝ) := by
    have hN : (0:ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
    apply (le_div_iff₀ hN).mpr
    change ((Finset.univ : Finset G).card:ℝ)*μ.real A ≤ (B.card:ℝ) at ht
    rw [Finset.card_univ] at ht
    nlinarith only [ht]
  obtain ⟨χ,hχ⟩ := finite_independent_character a b hgen B hB
  let ψ : ContinuousAddMonoidHom G UnitAddCircle :=
    {toAddMonoidHom := χ,continuous_toFun := continuous_of_discreteTopology}
  exact hρ.trans (hχ.trans (le_characterValue a b ψ))

/-- Full Motzkin equality for finite Hausdorff abelian groups generated by
the two differences, at the actual measure and continuous-character suprema. -/
theorem finite_density_eq_characterValue [Fintype G] [DiscreteTopology G] [BorelSpace G]
    [MeasurableAdd G] (μ : Measure G) [IsProbabilityMeasure μ] [IsAddLeftInvariant μ]
    (a b : G) (hgen : AddSubgroup.closure ({a,b} : Set G)=⊤) :
    density μ a b=characterValue a b := by
  apply le_antisymm
  · apply density_le μ
    intro A hA havoid
    exact finite_measure_le_characterValue μ a b hgen hA havoid
  · exact characterValue_le_density μ a b

end ContinuousCharacters
end Motzkin
end

-- ===== from lean/Conjectures/MotzkinCharacterTransfer.lean =====
section
/-! Transfer of two character values from an abstract subgroup into a compact
group. Dense restriction, not extension of a character, supplies the inequality. -/
namespace Motzkin

noncomputable def circleInverse : Circle → UnitAddCircle :=
  (AddCircle.homeomorphCircle (T:=1) one_ne_zero).symm

theorem continuous_circleInverse : Continuous circleInverse :=
  (AddCircle.homeomorphCircle (T:=1) one_ne_zero).symm.continuous

theorem toCircle_circleInverse (z : Circle) : AddCircle.toCircle (circleInverse z)=z := by
  rw [← AddCircle.homeomorphCircle_apply one_ne_zero]
  exact (AddCircle.homeomorphCircle (T:=1) one_ne_zero).apply_symm_apply z

theorem circleInverse_toCircle (z : UnitAddCircle) : circleInverse (AddCircle.toCircle z)=z := by
  rw [← AddCircle.homeomorphCircle_apply one_ne_zero]
  exact (AddCircle.homeomorphCircle (T:=1) one_ne_zero).symm_apply_apply z

theorem circleInverse_one : circleInverse 1=0 := by
  apply AddCircle.injective_toCircle one_ne_zero
  rw [toCircle_circleInverse,AddCircle.toCircle_zero]

theorem circleInverse_mul (z w : Circle) : circleInverse (z*w)=circleInverse z+circleInverse w := by
  apply AddCircle.injective_toCircle one_ne_zero
  rw [toCircle_circleInverse,AddCircle.toCircle_add,toCircle_circleInverse,toCircle_circleInverse]

noncomputable def additiveCharacter {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (χ : PontryaginDual (Multiplicative G)) : G →ₜ+ UnitAddCircle where
  toFun x := circleInverse (χ (Multiplicative.ofAdd x))
  map_zero' := by
    change circleInverse (χ 1)=0
    rw [map_one,circleInverse_one]
  map_add' x y := by
    change circleInverse (χ (Multiplicative.ofAdd x*Multiplicative.ofAdd y))=_
    rw [map_mul,circleInverse_mul]
  continuous_toFun := continuous_circleInverse.comp (χ.continuous.comp continuous_ofAdd)

noncomputable def multiplicativeCharacter {H : Type*} [AddCommGroup H]
    [TopologicalSpace H] [DiscreteTopology H] (ψ : H →+ UnitAddCircle) :
    PontryaginDual (Multiplicative H) where
  toFun x := AddCircle.toCircle (ψ x.toAdd)
  map_one' := by
    change AddCircle.toCircle (ψ 0)=1
    rw [map_zero,AddCircle.toCircle_zero]
  map_mul' x y := by
    change AddCircle.toCircle (ψ (x.toAdd+y.toAdd))=_
    rw [map_add,AddCircle.toCircle_add]
  continuous_toFun := continuous_of_discreteTopology

/-- Every algebraic character of an abstract subgroup gives a lower bound for
the supremum over continuous characters of the ambient compact abelian group. -/
theorem algebraic_character_le_characterValue {H G : Type*} [AddCommGroup H] [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G]
    (f : H →+ G) (hf : Function.Injective f) (a b : H) (ψ : H →+ UnitAddCircle) :
    min ‖ψ a‖ ‖ψ b‖ ≤ characterValue (f a) (f b) := by
  let _ : TopologicalSpace H := ⊥
  let _ : DiscreteTopology H := ⟨rfl⟩
  let _ : T2Space (Multiplicative G) := inferInstanceAs (T2Space G)
  let f' : Multiplicative H →ₜ* Multiplicative G :=
    {toFun := fun x => Multiplicative.ofAdd (f x.toAdd),
     map_one' := f.map_zero,
     map_mul' := fun x y => f.map_add x.toAdd y.toAdd,
     continuous_toFun := continuous_of_discreteTopology}
  have hf' : Function.Injective f' := by
    intro x y h
    change f x.toAdd=f y.toAdd at h
    exact congrArg Multiplicative.ofAdd (hf h)
  have hdense := denseRange_dual_map f' hf'
  let s : PontryaginDual (Multiplicative H) → ℝ := fun χ =>
    min ‖circleInverse (χ (Multiplicative.ofAdd a))‖
      ‖circleInverse (χ (Multiplicative.ofAdd b))‖
  have hs : Continuous s :=
    (continuous_circleInverse.comp
      (continuous_eval_const (F:=Multiplicative H →ₜ* Circle) (Multiplicative.ofAdd a))).norm.min
      (continuous_circleInverse.comp
        (continuous_eval_const (F:=Multiplicative H →ₜ* Circle) (Multiplicative.ofAdd b))).norm
  have hclosed : IsClosed {χ | s χ ≤ characterValue (f a) (f b)} :=
    isClosed_le hs continuous_const
  have hsub : Set.range (PontryaginDual.map f') ⊆
      {χ | s χ ≤ characterValue (f a) (f b)} := by
    rintro χ ⟨η,rfl⟩
    exact le_characterValue (f a) (f b) (additiveCharacter η)
  have hb := closure_minimal hsub hclosed (hdense (multiplicativeCharacter ψ))
  change min ‖circleInverse (AddCircle.toCircle (ψ a))‖
    ‖circleInverse (AddCircle.toCircle (ψ b))‖ ≤ characterValue (f a) (f b) at hb
  simpa only [circleInverse_toCircle] using hb

end Motzkin
end

-- ===== from lean/Conjectures/MotzkinCompact.lean =====
section
/-! The full two-difference Motzkin equality for compact Hausdorff abelian
groups, with Haar probability measure and continuous circle characters. -/
namespace Motzkin

open MeasureTheory MeasureTheory.Measure Filter
open scoped Topology DirectSum

theorem structured_measure_le_characterValue {F I G : Type*}
    [AddCommGroup F] [Fintype F] [Fintype I] [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [IsAddLeftInvariant μ]
    (f : (F × (I → ℤ)) →+ G) (hf : Function.Injective f)
    (a b : F × (I → ℤ)) (hgen : AddSubgroup.closure ({a,b} : Set (F × (I → ℤ)))=⊤)
    {A : Set G} (hA : MeasurableSet A) (havoid : Avoids A (f a) (f b)) :
    μ.real A ≤ characterValue (f a) (f b) := by
  classical
  let L : ℕ := Finset.univ.sup (fun i => (a.2 i).natAbs+(b.2 i).natAbs)
  have ha : ∀ i, |a.2 i| ≤ (L:ℤ) := by
    intro i
    have hi := Finset.le_sup (f:=fun i => (a.2 i).natAbs+(b.2 i).natAbs) (Finset.mem_univ i)
    have hc : (a.2 i).natAbs ≤ L := by dsimp only [L]; omega
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hc
  have hb : ∀ i, |b.2 i| ≤ (L:ℤ) := by
    intro i
    have hi := Finset.le_sup (f:=fun i => (a.2 i).natAbs+(b.2 i).natAbs) (Finset.mem_univ i)
    have hc : (b.2 i).natAbs ≤ L := by dsimp only [L]; omega
    rw [Int.abs_eq_natAbs]
    exact_mod_cast hc
  have hbound (m : ℕ) (hm : 0 < m) :
      μ.real A*((m:ℝ)/(m+2*L:ℝ))^Fintype.card I ≤ characterValue (f a) (f b) := by
    obtain ⟨ψ,hψ⟩ := box_measure_character μ f a b hgen hA havoid L m hm ha hb
    exact hψ.trans (algebraic_character_le_characterValue f hf a b ψ)
  have hlim : Tendsto (fun m : ℕ => μ.real A*((m:ℝ)/(m+2*L:ℝ))^Fintype.card I)
      atTop (𝓝 (μ.real A)) := by
    simpa only [one_pow,mul_one] using
      tendsto_const_nhds.mul ((tendsto_natCast_div_add_atTop (2*(L:ℝ))).pow (Fintype.card I))
  exact le_of_tendsto hlim (eventually_atTop.2 ⟨1,fun m hm => hbound m (by omega)⟩)

theorem closure_pair_subtype {G : Type*} [AddCommGroup G] (a b : G) :
    let H := AddSubgroup.closure ({a,b} : Set G)
    let aH : H := ⟨a,AddSubgroup.subset_closure (by simp)⟩
    let bH : H := ⟨b,AddSubgroup.subset_closure (by simp)⟩
    AddSubgroup.closure ({aH,bH} : Set H)=⊤ := by
  classical
  dsimp only
  let H := AddSubgroup.closure ({a,b} : Set G)
  let aH : H := ⟨a,AddSubgroup.subset_closure (by simp)⟩
  let bH : H := ⟨b,AddSubgroup.subset_closure (by simp)⟩
  let K := AddSubgroup.closure ({aH,bH} : Set H)
  have hmap : K.map H.subtype=H := by
    change (AddSubgroup.closure ({aH,bH} : Set H)).map H.subtype=H
    rw [AddMonoidHom.map_closure]
    simp only [Set.image_insert_eq,Set.image_singleton]
    rfl
  apply top_unique
  intro x _
  have hx : (x:G) ∈ K.map H.subtype := by rw [hmap]; exact x.property
  obtain ⟨y,hy,he⟩ := hx
  have hey : y=x := Subtype.ext he
  exact hey ▸ hy

/-- Every Borel avoiding set in a compact abelian group is bounded by the
continuous-character supremum. The subgroup generated by the differences may
be infinite, nonclosed, and noncyclic. -/
theorem compact_measure_le_characterValue {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [IsAddLeftInvariant μ]
    (a b : G) {A : Set G} (hA : MeasurableSet A) (havoid : Avoids A a b) :
    μ.real A ≤ characterValue a b := by
  classical
  let H := AddSubgroup.closure ({a,b} : Set G)
  let aH : H := ⟨a,AddSubgroup.subset_closure (by simp)⟩
  let bH : H := ⟨b,AddSubgroup.subset_closure (by simp)⟩
  have hgenH : AddSubgroup.closure ({aH,bH} : Set H)=⊤ := closure_pair_subtype a b
  let _ : AddGroup.FG H := AddGroup.fg_iff.mpr
    ⟨{aH,bH},hgenH,(Set.finite_singleton bH).insert aH⟩
  obtain ⟨d,ι,hι,p,hp,e,⟨E⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod H
  let _ : Fintype ι := hι
  let _ : ∀ i, NeZero (p i^e i) := fun i => ⟨pow_ne_zero _ (hp i).ne_zero⟩
  let F := ⨁ i : ι, ZMod (p i^e i)
  let _ : Fintype F := Fintype.ofEquiv (∀ i, ZMod (p i^e i)) DFinsupp.equivFunOnFintype.symm
  let E' : H ≃+ F × (Fin d → ℤ) :=
    (E.trans ((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin d)).toAddEquiv.prodCongr
      (AddEquiv.refl F))).trans AddEquiv.prodComm
  let f : (F × (Fin d → ℤ)) →+ G := H.subtype.comp E'.symm.toAddMonoidHom
  have hf : Function.Injective f := Subtype.val_injective.comp E'.symm.injective
  have hgen : AddSubgroup.closure ({E' aH,E' bH} : Set (F × (Fin d → ℤ)))=⊤ :=
    closure_pair_image E'.toAddMonoidHom E'.surjective aH bH hgenH
  have hfa : f (E' aH)=a := by
    change ((E'.symm (E' aH):H):G)=a
    rw [E'.symm_apply_apply]
  have hfb : f (E' bH)=b := by
    change ((E'.symm (E' bH):H):G)=b
    rw [E'.symm_apply_apply]
  have havoid' : Avoids A (f (E' aH)) (f (E' bH)) := by
    simpa only [hfa,hfb] using havoid
  simpa only [hfa,hfb] using
    structured_measure_le_characterValue μ f hf (E' aH) (E' bH) hgen hA havoid'

/-- The full compact two-difference Motzkin theorem, for actual measurable-set
and continuous-character suprema. The statement includes zero differences. -/
theorem compact_two_difference_theorem {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [CompactSpace G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [IsAddLeftInvariant μ] (a b : G) :
    density μ a b=characterValue a b := by
  apply le_antisymm
  · apply density_le μ
    intro A hA havoid
    exact compact_measure_le_characterValue μ a b hA havoid
  · exact characterValue_le_density μ a b

end Motzkin
end

namespace MotzkinBridge
open MeasureTheory

lemma avoids_iff {G : Type*} [AddCommGroup G] (A : Set G) (a b : G) :
    Prove2MeCompactTwoDifferenceDensity.Avoids A a b ↔ Motzkin.Avoids A a b := by
  unfold Prove2MeCompactTwoDifferenceDensity.Avoids Motzkin.Avoids
  constructor
  · intro h x hx
    refine ⟨fun hxa => (h x hx _ hxa).1 (by abel), fun hxb => (h x hx _ hxb).2 (by abel)⟩
  · intro h x hx y hy
    refine ⟨fun hya => (h x hx).1 ?_, fun hyb => (h x hx).2 ?_⟩
    · rw [← hya]; simpa using hy
    · rw [← hyb]; simpa using hy

lemma characterValue_eq {G : Type*} [AddCommGroup G] [TopologicalSpace G] (a b : G) :
    Prove2MeCompactTwoDifferenceDensity.characterValue a b = Motzkin.characterValue a b := by
  unfold Prove2MeCompactTwoDifferenceDensity.characterValue Motzkin.characterValue
  congr 1
  ext v
  simp only [Set.mem_setOf_eq, Set.mem_range]
  constructor
  · rintro ⟨χ, hχ, rfl⟩
    exact ⟨⟨χ, hχ⟩, rfl⟩
  · rintro ⟨χ, rfl⟩
    exact ⟨χ.toAddMonoidHom, χ.continuous, rfl⟩

end MotzkinBridge

open Prove2MeCompactTwoDifferenceDensity

open scoped BigOperators

theorem solution (G : Type*) [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    (μ : MeasureTheory.Measure G) [MeasureTheory.IsProbabilityMeasure μ]
    [MeasureTheory.Measure.IsAddLeftInvariant μ] (a b : G) :
    motzkin μ a b = characterValue a b := by
  rw [MotzkinBridge.characterValue_eq, ← Motzkin.compact_two_difference_theorem μ a b]
  unfold motzkin Motzkin.density
  congr 1
  ext v
  simp only [Set.mem_setOf_eq, MotzkinBridge.avoids_iff]
  rfl
