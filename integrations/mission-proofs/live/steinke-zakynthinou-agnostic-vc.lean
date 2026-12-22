import Definitions.Def_Prove2MeSteinkeZakynthinouFixedPairing
import Mathlib

/-!
Ported from the solved-conjectures repository,
https://github.com/1337isnot1337/solved-conjectures, commit 63769c62
(directory `lean/Conjectures/`, the 57 modules in the import closure of
`AgnosticVC/FixedPairing.lean`:
AgnosticVC/Traces, VC, Optimizer, OptimizerInterior, LearnerContinuity, Learner, Parameters,
VCEmpirical, VCRademacher, VCChaining, VCWeights, VCAccuracy, EmpiricalInfimum,
SteinkeZakynthinou/Statement, Information, Tensor, Channel, AgnosticVC/Information, Output,
Exchangeability, PairedDeletion, DeletionChannel, VCMeasurability, Kernel, OriginalInformation,
PairedIntegral, Mixtures, DeletionCoupling, OptimizerGradient, OptimizerSensitivity,
OptimizerEnergy, OptimizerRestriction, OptimizerSubsetSwap, OptimizerRestrictionDeletion,
OptimizerCollapse, OptimizerDeletionFibers, OptimizerDeletion, VCRenumber,
OptimizerDeletionBudget, DeletionSum, SelectorBound, FixedPool, ProjectionWeightFubini,
ProjectionOverlap, VCVariance, ProjectionConditional, ProjectionInverse, ProjectionMultiscale,
ProjectionBudget, OptimizerLossDeletion, ProjectionScore, ProjectionWeightIntegral, Rates,
ShuffleIntegral, MeasurableInformation, Theorem, FixedPairing),
ending with `AgnosticVC.properLearner_fixedPairing_information_le` and
`AgnosticVC.properLearner_empirical_le_iInf`. Proof by OpenAI Codex, curated and committed by
Cinna Davis; written proof in `results/steinke-zakynthinou-agnostic-vc/PROOF.md`.
This file uses only the imports `Definitions.Def_Prove2MeSteinkeZakynthinouFixedPairing` and
`Mathlib`.

Modified for Prove2Me (Lean 4.33.1 / Mathlib 0df444a3):
* the modules are concatenated in dependency order (imports, `module` and `public section`
  lines removed, each module wrapped in a `section`);
* backports placed before the first module: `List.Pairwise.rel_getElem_of_lt`,
  `continuous_of_isClosed_graph`, `Measurable.of_eval` (as written for an earlier port of the
  same repository) and an `IsOrderedAddMonoid` instance for the Loewner order on `E →L[𝕜] E`
  (new);
* renamed lemmas: `dite_eq_left` -> `dif_pos`, `Finset.prod_le_prod₀` -> `Finset.prod_le_prod`,
  `ContinuousLinearMap.le_def.mp(r)` / `nonneg_iff_isPositive.mpr` take explicit arguments;
* instance side goals left by `convert ... using n` are closed by
  `with_reducible_and_instances rfl`; `universe u` declared in `OptimizerRestriction`;
* the bridge (`port_vc_bridge`, `port_empiricalError_bridge`,
  `port_information_eq_channelInfo`) and `solution` are new: they identify the platform's
  `VCBound`, `empiricalError` and `information` with the source's notions for the source's
  proper learner `AgnosticVC.properLearner` (with the default well-order `TraceOrder.standard`).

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

-- ===== backports for Mathlib 0df444a (written for this port) =====
section
theorem List.Pairwise.rel_getElem_of_lt {α : Type*} {R : α → α → Prop} {l : List α}
    (h : l.Pairwise R) {i j : ℕ} (hi : i < l.length) (hj : j < l.length) (hij : i < j) :
    R l[i] l[j] :=
  List.pairwise_iff_getElem.mp h i j hi hj hij

theorem continuous_of_isClosed_graph {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [CompactSpace Y] {f : X → Y} (hf : IsClosed (Function.graph f : Set (X × Y))) :
    Continuous f := by
  rw [continuous_iff_isClosed]
  intro C hC
  have he : f ⁻¹' C = Prod.fst '' ((Function.graph f : Set (X × Y)) ∩ Prod.snd ⁻¹' C) := by
    ext x
    constructor
    · intro hx
      exact ⟨(x, f x), ⟨rfl, hx⟩, rfl⟩
    · rintro ⟨⟨y, z⟩, ⟨hyz, hz⟩, rfl⟩
      have hyz' : f y = z := hyz
      show f y ∈ C
      rw [hyz']
      exact hz
  rw [he]
  exact isClosedMap_fst_of_compactSpace _ (hf.inter (hC.preimage continuous_snd))

theorem Measurable.of_eval {α ι : Type*} {X : ι → Type*} [MeasurableSpace α]
    [∀ i, MeasurableSpace (X i)] {f : α → ∀ i, X i} (hf : ∀ i, Measurable fun a => f a i) :
    Measurable f :=
  measurable_pi_lambda f hf
end

-- ===== backport for Mathlib 0df444a (new for this port) =====
section
/-- The Loewner order on continuous linear maps is compatible with addition (in newer Mathlib
this instance exists; here only the `→ₗ` version does). -/
instance ContinuousLinearMap.instIsOrderedAddMonoidPort {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] : IsOrderedAddMonoid (E →L[𝕜] E) where
  add_le_add_left a b hab c := by simpa [ContinuousLinearMap.le_def] using hab
end

-- ===== from sc/lean/Conjectures/AgnosticVC/Traces.lean =====
section
/-! Realized traces of an arbitrary hypothesis class on sampled positions.
The positions may repeat the same feature. All representatives use one well-order. -/


namespace AgnosticVC

/-- The global order used to choose every trace representative for a hypothesis class. -/
class TraceOrder (H : Type*) where
  rel : H → H → Prop
  isWellOrder : IsWellOrder H rel

attribute [instance] TraceOrder.isWellOrder

/-- The default order, used when a caller supplies no chosen order. -/
noncomputable instance (priority := low) TraceOrder.standard (H : Type*) : TraceOrder H :=
  ⟨WellOrderingRel, WellOrderingRel.isWellOrder⟩

variable {H X I K : Type*} [Fintype I]

/-- The one-positions of a prediction trace. -/
noncomputable def sampleTrace (predict : H → X → Bool) (x : I → X) (h : H) : Finset I :=
  Finset.univ.filter (fun i => predict h (x i) = true)

@[simp] theorem mem_sampleTrace (predict : H → X → Bool) (x : I → X) (h : H) (i : I) :
    i ∈ sampleTrace predict x h ↔ predict h (x i) = true := by simp [sampleTrace]

/-- The family is finite regardless of the cardinality of the hypothesis class. -/
noncomputable def sampleFamily (predict : H → X → Bool) (x : I → X) : Finset (Finset I) := by
  classical
  exact Finset.univ.filter (fun v => ∃ h, sampleTrace predict x h = v)

theorem mem_sampleFamily {predict : H → X → Bool} {x : I → X} {v : Finset I} :
    v ∈ sampleFamily predict x ↔ ∃ h, sampleTrace predict x h = v := by
  classical
  simp [sampleFamily]

theorem sampleTrace_mem (predict : H → X → Bool) (x : I → X) (h : H) :
    sampleTrace predict x h ∈ sampleFamily predict x := mem_sampleFamily.mpr ⟨h, rfl⟩

/-- Usual upper bound on the VC dimension on the feature space itself. -/
def HasVCDimensionAtMost (predict : H → X → Bool) (d : ℕ) : Prop :=
  ∀ S : Finset X,
    (∀ t : Finset X, t ⊆ S → ∃ h, ∀ x ∈ S, predict h x = true ↔ x ∈ t) →
    S.card ≤ d

private theorem realizes_on [DecidableEq I] {predict : H → X → Bool} {x : I → X}
    {s : Finset I} (hs : (sampleFamily predict x).Shatters s) {t : Finset I} (ht : t ⊆ s) :
    ∃ h, ∀ i ∈ s, predict h (x i) = true ↔ i ∈ t := by
  obtain ⟨v, hv, hst⟩ := hs ht
  obtain ⟨h, rfl⟩ := mem_sampleFamily.mp hv
  refine ⟨h, fun i hi => ?_⟩
  rw [← hst, Finset.mem_inter, mem_sampleTrace, and_iff_right hi]

/-- A shattered set of sampled positions injects into the feature space. -/
theorem injOn_shattered_positions [DecidableEq I] {predict : H → X → Bool} {x : I → X}
    {s : Finset I} (hs : (sampleFamily predict x).Shatters s) : Set.InjOn x s := by
  intro i hi j hj hx
  obtain ⟨h, hh⟩ := realizes_on hs (Finset.singleton_subset_iff.mpr hi)
  have hp := (hh i hi).2 (Finset.mem_singleton_self i)
  rw [hx] at hp
  exact (Finset.mem_singleton.mp ((hh j hj).1 hp)).symm

theorem sampleFamily_vcDim_le [DecidableEq I] {predict : H → X → Bool}
    {d : ℕ} (hd : HasVCDimensionAtMost predict d) (x : I → X) :
    (sampleFamily predict x).vcDim ≤ d := by
  classical
  apply Finset.sup_le
  intro s hs
  have hsh := Finset.mem_shatterer.mp hs
  rw [← Finset.card_image_of_injOn (injOn_shattered_positions hsh)]
  apply hd
  intro t _
  let u := s.filter (fun i => x i ∈ t)
  obtain ⟨h, hh⟩ := realizes_on hsh (Finset.filter_subset _ s : u ⊆ s)
  refine ⟨h, ?_⟩
  intro y hy
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
  simpa [u, hi] using hh i hi

variable [TraceOrder H]

/-- First actual hypothesis (in the fixed global well-order) realizing a trace. -/
noncomputable def canonicalRep (predict : H → X → Bool) (x : I → X)
    (v : {v // v ∈ sampleFamily predict x}) : H :=
  (TraceOrder.isWellOrder (H := H)).wf.min
    {h | sampleTrace predict x h = v.val} (mem_sampleFamily.mp v.property)

theorem canonicalRep_trace (predict : H → X → Bool) (x : I → X)
    (v : {v // v ∈ sampleFamily predict x}) :
    sampleTrace predict x (canonicalRep predict x v) = v.val :=
  (TraceOrder.isWellOrder (H := H)).wf.min_mem
    {h | sampleTrace predict x h = v.val} (mem_sampleFamily.mp v.property)

theorem canonicalRep_injective (predict : H → X → Bool) (x : I → X) :
    Function.Injective (canonicalRep predict x) := by
  intro v w hvw
  apply Subtype.ext
  rw [← canonicalRep_trace predict x v, ← canonicalRep_trace predict x w, hvw]

omit [TraceOrder H] in
private theorem restrict_trace_eq [Fintype K] {predict : H → X → Bool} {x : I → X}
    {a b : H} (hab : sampleTrace predict x a = sampleTrace predict x b) (e : K → I) :
    sampleTrace predict (x ∘ e) a = sampleTrace predict (x ∘ e) b := by
  ext j
  simpa only [mem_sampleTrace, Function.comp_apply] using
    (show e j ∈ sampleTrace predict x a ↔ e j ∈ sampleTrace predict x b from hab ▸ Iff.rfl)

/-- Each canonical hypothesis on any sub-block also represents its full-block trace.
In particular dropping an example can only remove existing output names. -/
theorem canonicalRep_refinement [Fintype K] (predict : H → X → Bool) (x : I → X)
    (e : K → I) (v : {v // v ∈ sampleFamily predict (x ∘ e)}) :
    let h := canonicalRep predict (x ∘ e) v
    canonicalRep predict x ⟨sampleTrace predict x h, sampleTrace_mem predict x h⟩ = h := by
  let h := canonicalRep predict (x ∘ e) v
  change canonicalRep predict x ⟨sampleTrace predict x h, _⟩ = h
  apply (TraceOrder.isWellOrder (H := H)).wf.min_eq_of_forall_not_lt
    (s := {a | sampleTrace predict x a = sampleTrace predict x h}) (m := h) rfl
  intro a ha
  apply (TraceOrder.isWellOrder (H := H)).wf.not_lt_min
    {a | sampleTrace predict (x ∘ e) a = v.val}
  exact (restrict_trace_eq ha e).trans (canonicalRep_trace predict (x ∘ e) v)

end AgnosticVC
end

-- ===== from sc/lean/Conjectures/AgnosticVC/VC.lean =====
section
namespace AgnosticVC

open Finset
open scoped BigOperators

variable {α : Type*} [DecidableEq α]

/-- The traces of a set family on the indicated coordinates. -/
def traceRestriction (F : Finset (Finset α)) (coords : Finset α) : Finset (Finset α) :=
  F.image (coords ∩ ·)

lemma traceRestriction_vcDim_le (F : Finset (Finset α)) (coords : Finset α) :
    (traceRestriction F coords).vcDim ≤ F.vcDim := by
  rw [vcDim, Finset.sup_le_iff]
  intro s hs
  have hsh := Finset.mem_shatterer.mp hs
  obtain ⟨r, hr, hsr⟩ := hsh.exists_superset
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hr
  have hsc : s ⊆ coords := hsr.trans Finset.inter_subset_left
  apply Finset.Shatters.card_le_vcDim
  intro t ht
  obtain ⟨r, hr, hrt⟩ := hsh ht
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hr
  exact ⟨u, hu, by rwa [← Finset.inter_assoc, Finset.inter_eq_left.mpr hsc] at hrt⟩

/-- Lower endpoints of the edges that differ only in coordinate `i`. -/
def oneInclusionEdges (F : Finset (Finset α)) (i : α) : Finset (Finset α) :=
  F.nonMemberSubfamily i ∩ F.memberSubfamily i

@[simp] lemma mem_oneInclusionEdges {F : Finset (Finset α)} {i : α} {s : Finset α} :
    s ∈ oneInclusionEdges F i ↔ s ∈ F ∧ i ∉ s ∧ insert i s ∈ F := by
  simp only [oneInclusionEdges, Finset.mem_inter, Finset.mem_nonMemberSubfamily,
    Finset.mem_memberSubfamily]
  tauto

lemma oneInclusionEdges_mono {F G : Finset (Finset α)} (h : F ⊆ G) (i : α) :
    oneInclusionEdges F i ⊆ oneInclusionEdges G i := by
  intro s hs
  rcases mem_oneInclusionEdges.mp hs with ⟨hs, hi, his⟩
  exact mem_oneInclusionEdges.mpr ⟨h hs, hi, h his⟩

private lemma oneInclusionEdges_inter (F G : Finset (Finset α)) (i : α) :
    oneInclusionEdges (F ∩ G) i = oneInclusionEdges F i ∩ oneInclusionEdges G i := by
  ext s
  simp only [mem_oneInclusionEdges, Finset.mem_inter]
  tauto

private lemma oneInclusionEdges_split (F : Finset (Finset α)) {i j : α} (hji : j ≠ i) :
    (oneInclusionEdges F j).card =
      (oneInclusionEdges (F.nonMemberSubfamily i) j).card +
      (oneInclusionEdges (F.memberSubfamily i) j).card := by
  have h0 : (oneInclusionEdges F j).nonMemberSubfamily i =
      oneInclusionEdges (F.nonMemberSubfamily i) j := by
    ext s
    simp only [Finset.mem_nonMemberSubfamily, mem_oneInclusionEdges,
      Finset.mem_insert, hji.symm, false_or]
    tauto
  have h1 : (oneInclusionEdges F j).memberSubfamily i =
      oneInclusionEdges (F.memberSubfamily i) j := by
    ext s
    simp only [Finset.mem_memberSubfamily, mem_oneInclusionEdges,
      Finset.mem_insert, hji, hji.symm, false_or]
    rw [Finset.insert_comm j i s]
    tauto
  rw [← h0, ← h1, Nat.add_comm, Finset.card_memberSubfamily_add_card_nonMemberSubfamily]

private lemma shatters_insert_of_layers (F : Finset (Finset α)) {i : α} {s : Finset α}
    (hs : (oneInclusionEdges F i).Shatters s) :
    i ∉ s ∧ F.Shatters (insert i s) := by
  obtain ⟨r, hr, hsr⟩ := hs.exists_superset
  have hi : i ∉ s := fun his => (mem_oneInclusionEdges.mp hr).2.1 (hsr his)
  refine ⟨hi, ?_⟩
  intro t ht
  obtain ⟨r, hr, hrt⟩ := hs (Finset.subset_insert_iff.mp ht)
  obtain ⟨hr, hir, hri⟩ := mem_oneInclusionEdges.mp hr
  by_cases hit : i ∈ t
  · exact ⟨insert i r, hri, by rw [← Finset.insert_inter_distrib, hrt, Finset.insert_erase hit]⟩
  · exact ⟨r, hr, by rw [Finset.insert_inter_of_notMem hir, hrt, Finset.erase_eq_self.mpr hit]⟩

/-- The unit-distance graph of a finite trace family has at most `d * |F|` edges. -/
theorem card_oneInclusionEdges_le (F : Finset (Finset α)) (coords : Finset α) (d : ℕ)
    (hF : ∀ s ∈ F, s ⊆ coords) (hd : F.vcDim ≤ d) :
    ∑ i ∈ coords, (oneInclusionEdges F i).card ≤ d * F.card := by
  induction coords using Finset.induction generalizing F d with
  | empty => simp
  | @insert i coords hi ih =>
    let F₀ := F.nonMemberSubfamily i
    let F₁ := F.memberSubfamily i
    let G := F₀ ∪ F₁
    let H := oneInclusionEdges F i
    have hH : H = F₀ ∩ F₁ := rfl
    have hcoords : ∀ s ∈ G, s ⊆ coords := by
      intro s hs
      rcases Finset.mem_union.mp hs with hs | hs
      · obtain ⟨hs, hsi⟩ := Finset.mem_nonMemberSubfamily.mp hs
        exact (Finset.subset_insert_iff_of_notMem hsi).mp (hF s hs)
      · obtain ⟨hs, hsi⟩ := Finset.mem_memberSubfamily.mp hs
        exact (Finset.insert_subset_insert_iff hsi).mp (hF _ hs)
    have hG : G.vcDim ≤ d := by
      have heq : G = traceRestriction F coords := by
        rw [show G = F₀ ∪ F₁ from rfl, Finset.union_comm,
          Finset.memberSubfamily_union_nonMemberSubfamily, traceRestriction]
        apply Finset.image_congr
        intro s hs
        ext j
        specialize hF s hs
        simp only [Finset.mem_erase, Finset.mem_inter]
        constructor
        · rintro ⟨hji, hjs⟩
          exact ⟨(Finset.mem_insert.mp (hF hjs)).resolve_left hji, hjs⟩
        · rintro ⟨hj, hjs⟩
          exact ⟨fun h => hi (h ▸ hj), hjs⟩
      exact heq ▸ (traceRestriction_vcDim_le F coords).trans hd
    have hdimH : ∀ s ∈ H.shatterer, s.card + 1 ≤ d := by
      intro s hs
      obtain ⟨his, hsh⟩ := shatters_insert_of_layers F (Finset.mem_shatterer.mp hs)
      simpa [Finset.card_insert_of_notMem his] using hsh.card_le_vcDim.trans hd
    have hcard : G.card + H.card = F.card := by
      rw [hH, Finset.card_union_add_card_inter, Nat.add_comm,
        Finset.card_memberSubfamily_add_card_nonMemberSubfamily]
    have hGbound := ih G d hcoords hG
    have hHbound : (∑ j ∈ coords, (oneInclusionEdges H j).card) + H.card ≤ d * H.card := by
      by_cases hne : H.Nonempty
      · have hdpos := hdimH ∅ (Finset.mem_shatterer.mpr (Finset.shatters_empty.mpr hne))
        have hdim : H.vcDim ≤ d - 1 := by
          rw [Finset.vcDim, Finset.sup_le_iff]
          intro s hs
          have := hdimH s hs
          omega
        have h := ih H (d - 1) (fun s hs => hcoords s (Finset.mem_union_left _
          (Finset.mem_inter.mp (hH ▸ hs)).1)) hdim
        have heq : d - 1 + 1 = d := by simp at hdpos; omega
        calc
          _ ≤ (d - 1) * H.card + H.card := Nat.add_le_add_right h _
          _ = d * H.card := by rw [← Nat.succ_mul, Nat.succ_eq_add_one, heq]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
        simp [oneInclusionEdges, Finset.nonMemberSubfamily]
    have hcompare : ∀ j ∈ coords, (oneInclusionEdges F j).card ≤
        (oneInclusionEdges G j).card + (oneInclusionEdges H j).card := by
      intro j hj
      have hji : j ≠ i := fun e => hi (e ▸ hj)
      rw [oneInclusionEdges_split F hji, hH, oneInclusionEdges_inter,
        ← Finset.card_union_add_card_inter]
      apply Nat.add_le_add_right
      exact Finset.card_le_card (Finset.union_subset
        (oneInclusionEdges_mono Finset.subset_union_left j)
        (oneInclusionEdges_mono Finset.subset_union_right j))
    rw [Finset.sum_insert hi]
    have hsum := Finset.sum_le_sum hcompare
    rw [Finset.sum_add_distrib] at hsum
    change H.card + _ ≤ _
    rw [← hcard, Nat.mul_add]
    omega

/-- The unit-distance edges weighted by their smaller endpoint masses. -/
theorem weighted_oneInclusionEdges_le (F : Finset (Finset α)) (coords : Finset α) (d : ℕ)
    (p : Finset α → ℝ) (hF : ∀ s ∈ F, s ⊆ coords) (hd : F.vcDim ≤ d)
    (hp : ∀ s ∈ F, 0 ≤ p s) :
    (∑ i ∈ coords, ∑ s ∈ oneInclusionEdges F i, min (p s) (p (insert i s))) ≤
      (d : ℝ) * ∑ s ∈ F, p s := by
  induction F using Finset.strongInductionOn generalizing p with
  | _ F ih =>
    by_cases hne : F.Nonempty
    · obtain ⟨u, hu, hmin⟩ := Finset.exists_min_image F p hne
      let q : Finset α → ℝ := fun s => p s - p u
      have hq : ∀ s ∈ F, 0 ≤ q s := fun s hs => sub_nonneg.mpr (hmin s hs)
      have hqu : q u = 0 := sub_self _
      have hsubset : F.erase u ⊆ F := Finset.erase_subset _ _
      have him := ih (F.erase u) (Finset.erase_ssubset hu) q
        (fun s hs => hF s (hsubset hs)) ((Finset.vcDim_mono hsubset).trans hd)
        (fun s hs => hq s (hsubset hs))
      have hedge : ∀ i, (∑ s ∈ oneInclusionEdges (F.erase u) i,
          min (q s) (q (insert i s))) = ∑ s ∈ oneInclusionEdges F i,
          min (q s) (q (insert i s)) := by
        intro i
        refine Finset.sum_subset (oneInclusionEdges_mono hsubset i) ?_
        intro s hs hs'
        obtain ⟨hs, hi, his⟩ := mem_oneInclusionEdges.mp hs
        have heq : s = u ∨ insert i s = u := by
          simp only [mem_oneInclusionEdges, Finset.mem_erase, hs, hi, his, not_false_eq_true,
            and_true, true_and, not_and, not_not] at hs'
          tauto
        rcases heq with heq | heq
        · rw [heq, hqu, min_eq_left (hq _ (heq ▸ his))]
        · rw [heq, hqu, min_eq_right (hq _ hs)]
      simp_rw [hedge] at him
      have hmass : ∑ s ∈ F.erase u, q s = (∑ s ∈ F, p s) - (F.card : ℝ) * p u := by
        calc
          _ = ∑ s ∈ F, q s := by rw [← Finset.sum_erase_add _ _ hu, hqu, add_zero]
          _ = _ := by simp [q, Finset.sum_sub_distrib, nsmul_eq_mul]
      rw [hmass] at him
      have hsplit : ∀ i s, min (p s) (p (insert i s)) =
          p u + min (q s) (q (insert i s)) := by
        intro i s
        unfold q
        by_cases hle : p s ≤ p (insert i s)
        · rw [min_eq_left hle, min_eq_left (sub_le_sub_right hle _)]
          ring
        · have hge := le_of_not_ge hle
          rw [min_eq_right hge, min_eq_right (sub_le_sub_right hge _)]
          ring
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
      rw [← Finset.sum_mul]
      have hc : (∑ i ∈ coords, ((oneInclusionEdges F i).card : ℝ)) ≤
          (d : ℝ) * (F.card : ℝ) := by
        exact_mod_cast card_oneInclusionEdges_le F coords d hF hd
      have hscale := mul_le_mul_of_nonneg_right hc (hp u hu)
      linarith only [hscale, him]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
      simp [oneInclusionEdges, Finset.nonMemberSubfamily]

end AgnosticVC
end

-- ===== from sc/lean/Conjectures/AgnosticVC/Optimizer.lean =====
section
open scoped BigOperators Pointwise Topology

namespace AgnosticVC

variable {α β κ : Type*} [Fintype α] [Fintype β] [Fintype κ]

/-- A probability mass function on a finite type. -/
def IsLaw (p : α → ℝ) : Prop := (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

noncomputable def atom (a : α) : α → ℝ := by
  classical
  exact fun x => if x = a then 1 else 0

theorem isLaw_atom (a : α) : IsLaw (atom a) := by
  classical
  exact ⟨fun x => by rw [atom]; split <;> norm_num, by simp [atom]⟩

theorem IsLaw.le_one {p : α → ℝ} (hp : IsLaw p) (a : α) : p a ≤ 1 := by
  rw [← hp.2]
  exact Finset.single_le_sum (fun x _ => hp.1 x) (Finset.mem_univ a)

theorem isCompact_laws : IsCompact {p : α → ℝ | IsLaw p} := by
  have he : {p : α → ℝ | IsLaw p} =
      (Set.univ.pi fun _ : α => Set.Icc (0 : ℝ) 1) ∩ {p | ∑ a, p a = 1} := by
    ext p
    constructor
    · intro hp
      exact ⟨fun a _ => ⟨hp.1 a, hp.le_one a⟩, hp.2⟩
    · rintro ⟨hp, hs⟩
      exact ⟨fun a => (hp a (Set.mem_univ _)).1, hs⟩
  rw [he]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).inter_right
    (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)

/-- The mass of each fiber of a map. The definition also applies to signed weights. -/
noncomputable def marginal (r : α → β) (p : α → ℝ) (b : β) : ℝ := by
  classical
  exact ∑ a ∈ Finset.univ.filter (fun a => r a = b), p a

omit [Fintype β] in
theorem marginal_nonneg (r : α → β) {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (b : β) :
    0 ≤ marginal r p b := Finset.sum_nonneg fun a _ => hp a

omit [Fintype β] in
theorem marginal_pos (r : α → β) {p : α → ℝ} (hp : ∀ a, 0 < p a) (a : α) :
    0 < marginal r p (r a) := by
  classical
  exact lt_of_lt_of_le (hp a) (Finset.single_le_sum (fun x _ => (hp x).le) (by simp))

theorem marginal_sum (r : α → β) (p : α → ℝ) : ∑ b, marginal r p b = ∑ a, p a := by
  classical
  exact Finset.sum_fiberwise Finset.univ r p

theorem IsLaw.marginal {p : α → ℝ} (hp : IsLaw p) (r : α → β) : IsLaw (marginal r p) :=
  ⟨marginal_nonneg r hp.1, (marginal_sum r p).trans hp.2⟩

omit [Fintype β] in
@[simp] theorem marginal_atom (r : α → β) (a : α) : marginal r (atom a) = atom (r a) := by
  classical
  funext b
  simp [marginal, atom, eq_comm]

omit [Fintype β] in
@[fun_prop] theorem continuous_marginal_apply (r : α → β) (b : β) :
    Continuous (fun p : α → ℝ => marginal r p b) := by
  classical
  unfold marginal
  exact continuous_finsetSum _ fun a _ => continuous_apply a

/-- The linear loss of a probability law. -/
noncomputable def expected (p f : α → ℝ) : ℝ := ∑ a, p a * f a

@[simp] theorem expected_atom (a : α) (f : α → ℝ) : expected (atom a) f = f a := by
  classical
  simp [expected, atom, ite_mul, Finset.sum_ite_eq']

/-- Negative Shannon entropy, with the value zero at a zero mass. -/
noncomputable def negEntropy (p : α → ℝ) : ℝ := ∑ a, p a * Real.log (p a)

@[simp] theorem negEntropy_atom (a : α) : negEntropy (atom a) = 0 := by
  classical
  simp [negEntropy, atom, apply_ite (fun x : ℝ => x * Real.log x)]

@[fun_prop] theorem continuous_negEntropy : Continuous (negEntropy : (α → ℝ) → ℝ) := by
  unfold negEntropy
  exact continuous_finsetSum _ fun a _ => Real.continuous_mul_log.comp (continuous_apply a)

theorem negEntropy_nonpos {p : α → ℝ} (hp : IsLaw p) : negEntropy p ≤ 0 :=
  Finset.sum_nonpos fun a _ => Real.mul_log_nonpos (hp.1 a) (hp.le_one a)

/-- The scalar Bregman remainder of `x log x` is nonnegative on the half line. -/
theorem mul_log_support {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    y * Real.log y + (Real.log y + 1) * (x - y) ≤ x * Real.log x := by
  have hc := Real.self_sub_one_le_mul_log (div_nonneg hx hy.le)
  by_cases h : x = 0
  · simp [h]; linarith
  rw [Real.log_div h hy.ne'] at hc
  have hm := mul_le_mul_of_nonneg_left hc hy.le
  field_simp [hy.ne'] at hm
  nlinarith

theorem negEntropy_lower {p : α → ℝ} (hp : IsLaw p) :
    -Real.log (Fintype.card α : ℝ) ≤ negEntropy p := by
  classical
  have hn : Nonempty α := by
    by_contra! h
    have hz := hp.2
    simp at hz
  let k : ℝ := Fintype.card α
  have hk : 0 < k := by dsimp [k]; exact_mod_cast Fintype.card_pos
  have hb := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) =>
    mul_log_support (hp.1 a) (inv_pos.mpr hk)
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hp.2] at hb
  change k⁻¹ * (k * Real.log k⁻¹) + (Real.log k⁻¹ + 1) * (1 - k * k⁻¹) ≤ negEntropy p at hb
  rw [← mul_assoc, inv_mul_cancel₀ hk.ne', mul_inv_cancel₀ hk.ne', one_mul, sub_self,
    mul_zero, add_zero, Real.log_inv] at hb
  exact hb

variable {γ : κ → Type*} [∀ j, Fintype (γ j)]

/-- Loss with a full-entropy term and any finite collection of weighted restriction entropies. -/
noncomputable def objective (loss : α → ℝ) (τ : ℝ) (coeff : κ → ℝ)
    (restriction : ∀ j, α → γ j) (p : α → ℝ) : ℝ :=
  expected p loss + τ * negEntropy p +
    ∑ j, coeff j * negEntropy (marginal (restriction j) p)

@[fun_prop] theorem continuous_objective (loss : α → ℝ) (τ : ℝ) (coeff : κ → ℝ)
    (restriction : ∀ j, α → γ j) : Continuous (objective loss τ coeff restriction) := by
  unfold objective expected
  fun_prop

@[simp] theorem objective_atom (loss : α → ℝ) (τ : ℝ) (coeff : κ → ℝ)
    (restriction : ∀ j, α → γ j) (a : α) : objective loss τ coeff restriction (atom a) = loss a := by
  simp [objective]

/-- Every finite nonempty trace family has an entropy-regularized minimizer. -/
theorem exists_minimizer [Nonempty α] (loss : α → ℝ) (τ : ℝ) (coeff : κ → ℝ)
    (restriction : ∀ j, α → γ j) :
    ∃ p, IsLaw p ∧ ∀ q, IsLaw q → objective loss τ coeff restriction p ≤
      objective loss τ coeff restriction q := by
  classical
  obtain ⟨p, hp, hmin⟩ := (isCompact_laws (α := α)).exists_isMinOn
    ⟨atom (Classical.choice inferInstance), isLaw_atom _⟩
    (continuous_objective loss τ coeff restriction).continuousOn
  exact ⟨p, hp, fun q hq => hmin hq⟩

/-- Against every point-mass comparator, the increase in weighted loss is at most the entropy
penalty evaluated at the minimizer. -/
theorem expected_le_comparator {loss : α → ℝ} {τ : ℝ} {coeff : κ → ℝ}
    {restriction : ∀ j, α → γ j} {p : α → ℝ}
    (hmin : ∀ q, IsLaw q → objective loss τ coeff restriction p ≤
      objective loss τ coeff restriction q) (a : α) :
    expected p loss ≤ loss a - τ * negEntropy p -
      ∑ j, coeff j * negEntropy (marginal (restriction j) p) := by
  have h := hmin (atom a) (isLaw_atom a)
  rw [objective_atom, objective] at h
  linarith

/-- The objective comparison for empirical loss, with an arbitrary uniform bound on the
weighted-to-unweighted discrepancy. -/
theorem empirical_le_comparator {loss empirical : α → ℝ} {τ slack : ℝ} {coeff : κ → ℝ}
    {restriction : ∀ j, α → γ j} {p : α → ℝ}
    (hp : IsLaw p) (hτ : 0 ≤ τ) (hc : ∀ j, 0 ≤ coeff j)
    (hmin : ∀ q, IsLaw q → objective loss τ coeff restriction p ≤
      objective loss τ coeff restriction q)
    (hdiff : ∀ a, |loss a - empirical a| ≤ slack) (a : α) :
    expected p empirical ≤ empirical a + τ * Real.log (Fintype.card α) +
      (∑ j, coeff j * Real.log (Fintype.card (γ j))) + 2 * slack := by
  have hdiff' (x : α) := abs_le.mp (hdiff x)
  have hdis : expected p empirical ≤ expected p loss + slack := by
    have h := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (show empirical x ≤ loss x + slack by linarith [(hdiff' x).1])
        (hp.1 x)
    simpa only [expected, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hp.2, one_mul] using h
  have hfull := mul_le_mul_of_nonneg_left (negEntropy_lower hp) hτ
  have hparts := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (negEntropy_lower (hp.marginal (restriction j))) (hc j)
  simp only [mul_neg, Finset.sum_neg_distrib] at hparts hfull
  linarith [expected_le_comparator hmin a, (hdiff' a).2]

end AgnosticVC
end

-- ===== from sc/lean/Conjectures/AgnosticVC/OptimizerInterior.lean =====
section
open scoped BigOperators

namespace AgnosticVC

variable {α β κ : Type*} [Fintype α] [Fintype κ]
variable {γ : κ → Type*} [∀ j, Fintype (γ j)]

/-- A convex combination of two probability laws, evaluated coordinatewise. -/
def mix (t : ℝ) (p q : α → ℝ) (a : α) : ℝ := (1 - t) * p a + t * q a

theorem isLaw_mix {t : ℝ} {p q : α → ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hp : IsLaw p) (hq : IsLaw q) : IsLaw (mix t p q) := by
  refine ⟨fun a => add_nonneg (mul_nonneg (sub_nonneg.mpr ht₁) (hp.1 a))
    (mul_nonneg ht₀ (hq.1 a)), ?_⟩
  simp [mix, Finset.sum_add_distrib, ← Finset.mul_sum, hp.2, hq.2]

theorem marginal_mix (r : α → β) (t : ℝ) (p q : α → ℝ) :
    marginal r (mix t p q) = mix t (marginal r p) (marginal r q) := by
  classical
  funext b
  simp [marginal, mix, Finset.sum_add_distrib, Finset.mul_sum]

theorem expected_mix (t : ℝ) (p q loss : α → ℝ) :
    expected (mix t p q) loss = (1 - t) * expected p loss + t * expected q loss := by
  simp [expected, mix, add_mul, mul_assoc, Finset.sum_add_distrib, Finset.mul_sum]

theorem negEntropy_mix_le {t : ℝ} {p q : α → ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a) :
    negEntropy (mix t p q) ≤ (1 - t) * negEntropy p + t * negEntropy q := by
  unfold negEntropy
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ =>
    Real.convexOn_mul_log.2 (hp a) (hq a) (sub_nonneg.mpr ht₁) ht₀ (by ring)

theorem negEntropy_mix_lt {t : ℝ} {p q : α → ℝ} (ht₀ : 0 < t) (ht₁ : t < 1)
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a) (hne : p ≠ q) :
    negEntropy (mix t p q) < (1 - t) * negEntropy p + t * negEntropy q := by
  obtain ⟨a, ha⟩ := Function.ne_iff.mp hne
  unfold negEntropy
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_lt_sum (fun x _ =>
    Real.convexOn_mul_log.2 (hp x) (hq x) (sub_nonneg.mpr ht₁.le) ht₀.le (by ring))
    ⟨a, Finset.mem_univ _, Real.strictConvexOn_mul_log.2 (hp a) (hq a) ha
      (sub_pos.mpr ht₁) ht₀ (by ring)⟩

private theorem objective_marginals_mix_le {t : ℝ} {p q : α → ℝ}
    {coeff : κ → ℝ} {restriction : ∀ j, α → γ j} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hp : IsLaw p) (hq : IsLaw q) (hc : ∀ j, 0 ≤ coeff j) :
    ∑ j, coeff j * negEntropy (marginal (restriction j) (mix t p q)) ≤
      (1 - t) * (∑ j, coeff j * negEntropy (marginal (restriction j) p)) +
      t * (∑ j, coeff j * negEntropy (marginal (restriction j) q)) := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [marginal_mix]
  have h := mul_le_mul_of_nonneg_left (negEntropy_mix_le ht₀ ht₁
    (hp.marginal (restriction j)).1 (hq.marginal (restriction j)).1) (hc j)
  linarith only [h]

/-- Positive weight on full entropy makes the minimizing law unique. -/
theorem minimizer_unique {loss : α → ℝ} {τ : ℝ} {coeff : κ → ℝ}
    {restriction : ∀ j, α → γ j} {p q : α → ℝ} (hτ : 0 < τ) (hc : ∀ j, 0 ≤ coeff j)
    (hp : IsLaw p) (hq : IsLaw q)
    (hminp : ∀ r, IsLaw r → objective loss τ coeff restriction p ≤ objective loss τ coeff restriction r)
    (hminq : ∀ r, IsLaw r → objective loss τ coeff restriction q ≤ objective loss τ coeff restriction r) :
    p = q := by
  by_contra hne
  have hm := hminp (mix (1 / 2) p q) (isLaw_mix (by norm_num) (by norm_num) hp hq)
  have he := le_antisymm (hminp q hq) (hminq p hp)
  have h₁ := mul_lt_mul_of_pos_left
    (negEntropy_mix_lt (t := 1 / 2) (by norm_num) (by norm_num) hp.1 hq.1 hne) hτ
  have h₂ := objective_marginals_mix_le (restriction := restriction) (coeff := coeff)
    (t := 1 / 2) (by norm_num) (by norm_num) hp hq hc
  unfold objective at hm he
  rw [expected_mix] at hm
  linarith

private theorem negEntropy_mix_atom_of_zero {p : α → ℝ} (hp : IsLaw p)
    {a : α} (ha : p a = 0) {t : ℝ} (ht : t < 1) :
    negEntropy (mix t p (atom a)) =
      (1 - t) * negEntropy p + (1 - t) * Real.log (1 - t) + t * Real.log t := by
  classical
  have hs (x : α) : mix t p (atom a) x * Real.log (mix t p (atom a) x) =
      (1 - t) * (p x * Real.log (p x)) + (1 - t) * p x * Real.log (1 - t) +
        atom a x * (t * Real.log t) := by
    by_cases hx : x = a
    · simp [hx, ha, atom, mix]
    · simp only [atom, hx, ite_false, mul_zero, add_zero, zero_mul, mix]
      by_cases hz : p x = 0
      · simp [hz]
      · rw [Real.log_mul (sub_pos.mpr ht).ne' hz]
        ring
  unfold negEntropy
  simp only [hs, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← Finset.sum_mul, hp.2,
    (isLaw_atom a).2, mul_one, one_mul]

/-- Positive full-entropy weight rules out zero mass at every candidate. -/
theorem minimizer_pos {loss : α → ℝ} {τ : ℝ} {coeff : κ → ℝ}
    {restriction : ∀ j, α → γ j} {p : α → ℝ} (hτ : 0 < τ) (hc : ∀ j, 0 ≤ coeff j)
    (hp : IsLaw p)
    (hmin : ∀ q, IsLaw q → objective loss τ coeff restriction p ≤
      objective loss τ coeff restriction q) (a : α) : 0 < p a := by
  by_contra! h
  have ha : p a = 0 := le_antisymm h (hp.1 a)
  let f := objective loss τ coeff restriction p
  let t := Real.exp (min (-1) ((f - loss a) / τ - 1))
  have ht₀ : 0 < t := Real.exp_pos _
  have ht₁ : t < 1 := Real.exp_lt_one_iff.mpr ((min_le_left _ _).trans_lt (by norm_num))
  have hlog : Real.log t ≤ (f - loss a) / τ - 1 := by
    unfold t
    rw [Real.log_exp]
    exact min_le_right _ _
  have hm := hmin _ (isLaw_mix ht₀.le ht₁.le hp (isLaw_atom a))
  have hparts := objective_marginals_mix_le (restriction := restriction) (coeff := coeff)
    ht₀.le ht₁.le hp (isLaw_atom a) hc
  simp only [marginal_atom, negEntropy_atom, mul_zero, Finset.sum_const_zero, add_zero] at hparts
  have hs : τ * Real.log t ≤ f - loss a - τ := by
    have hh := mul_le_mul_of_nonneg_left hlog hτ.le
    rw [mul_sub, mul_one] at hh
    have he : τ * ((f - loss a) / τ) = f - loss a := by field_simp
    rwa [he] at hh
  have hg := mul_le_mul_of_nonneg_left hs ht₀.le
  have hr : τ * ((1 - t) * Real.log (1 - t)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hτ.le (mul_nonpos_of_nonneg_of_nonpos
      (sub_nonneg.mpr ht₁.le) (Real.log_nonpos (sub_nonneg.mpr ht₁.le) (by linarith)))
  have hpos : 0 < t * τ := mul_pos ht₀ hτ
  unfold objective at hm
  rw [expected_mix, expected_atom, negEntropy_mix_atom_of_zero hp ha ht₁] at hm
  unfold f objective at hg
  nlinarith only [hm, hg, hr, hpos, hparts]

/-- The unique optimizer, defined by compactness. -/
noncomputable def optimizer [Nonempty α] (loss : α → ℝ) (τ : ℝ) (coeff : κ → ℝ)
    (restriction : ∀ j, α → γ j) : α → ℝ :=
  (exists_minimizer loss τ coeff restriction).choose

theorem optimizer_isLaw [Nonempty α] (loss : α → ℝ) (τ : ℝ) (coeff : κ → ℝ)
    (restriction : ∀ j, α → γ j) : IsLaw (optimizer loss τ coeff restriction) :=
  (exists_minimizer loss τ coeff restriction).choose_spec.1

theorem optimizer_min [Nonempty α] (loss : α → ℝ) (τ : ℝ) (coeff : κ → ℝ)
    (restriction : ∀ j, α → γ j) (q : α → ℝ) (hq : IsLaw q) :
    objective loss τ coeff restriction (optimizer loss τ coeff restriction) ≤
      objective loss τ coeff restriction q :=
  (exists_minimizer loss τ coeff restriction).choose_spec.2 q hq

theorem optimizer_pos [Nonempty α] (loss : α → ℝ) {τ : ℝ} {coeff : κ → ℝ}
    (restriction : ∀ j, α → γ j) (hτ : 0 < τ) (hc : ∀ j, 0 ≤ coeff j) (a : α) :
    0 < optimizer loss τ coeff restriction a :=
  minimizer_pos hτ hc (optimizer_isLaw loss τ coeff restriction)
    (optimizer_min loss τ coeff restriction) a

end AgnosticVC
end

-- ===== from sc/lean/Conjectures/AgnosticVC/LearnerContinuity.lean =====
section
/-! Measurability of the optimizer for a full vector of random loss weights. -/


namespace AgnosticVC

variable {α κ : Type*} [Fintype α] [Nonempty α] [Fintype κ]
variable {γ : κ → Type*} [∀ j, Fintype (γ j)]

/-- At fixed positive full temperature and nonnegative restriction coefficients, the
entire optimizing probability vector is continuous in all losses simultaneously. -/
theorem continuous_optimizer {τ : ℝ} {coeff : κ → ℝ} (hτ : 0 < τ) (hc : ∀ j, 0 ≤ coeff j)
    (restriction : ∀ j, α → γ j) :
    Continuous (fun loss : α → ℝ => optimizer loss τ coeff restriction) := by
  let P := {p : α → ℝ // IsLaw p}
  let : CompactSpace P := isCompact_iff_compactSpace.mp isCompact_laws
  let f : (α → ℝ) → P := fun L => ⟨optimizer L τ coeff restriction, optimizer_isLaw ..⟩
  have joint : Continuous fun z : (α → ℝ) × P =>
      objective z.1 τ coeff restriction z.2.val := by
    have hp : Continuous (fun z : (α → ℝ) × P => (z.2.val : α → ℝ)) :=
      continuous_subtype_val.comp continuous_snd
    have l (i : α) : Continuous fun z : (α → ℝ) × P => z.1 i :=
      (continuous_apply i).comp continuous_fst
    have w (i : α) : Continuous fun z : (α → ℝ) × P => z.2.val i :=
      (continuous_apply i).comp hp
    unfold objective expected
    exact ((continuous_finsetSum _ fun i _ => (w i).mul (l i)).add
      (continuous_const.mul (continuous_negEntropy.comp hp))).add
      (continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_negEntropy.comp
        (continuous_pi fun b => (continuous_marginal_apply (restriction j) b).comp hp)))
  have right (r : P) : Continuous fun z : (α → ℝ) × P =>
      objective z.1 τ coeff restriction r.val := by
    unfold objective expected
    fun_prop
  have graph : f.graph = ⋂ r : P, {z | objective z.1 τ coeff restriction z.2.val ≤
                                         objective z.1 τ coeff restriction r.val} := by
    ext z
    simp only [Set.mem_iInter, Set.mem_ofPred_eq]
    change (f z.1 = z.2) ↔ _
    constructor
    · intro h r
      rw [← h]
      exact optimizer_min _ _ _ _ _ r.property
    · intro h
      apply Subtype.ext
      exact minimizer_unique hτ hc (optimizer_isLaw ..) z.2.property
        (optimizer_min z.1 τ coeff restriction) (fun r hr => h ⟨r,hr⟩)
  have cf : Continuous f := continuous_of_isClosed_graph (graph ▸
    isClosed_iInter (fun r => isClosed_le joint (right r)))
  exact continuous_subtype_val.comp cf

end AgnosticVC
end

-- ===== from sc/lean/Conjectures/AgnosticVC/Learner.lean =====
section
/-! The distribution-independent proper learner on a labeled sample. The weights
are continuous independent uniform random variables. The sum and integral give
the actual law on the finite set of realized traces. -/


open MeasureTheory
open scoped BigOperators

namespace AgnosticVC

/-- Parameters are chosen at the training size and kept fixed for block deletions. -/
structure Schedule where
  levels : ℕ
  size : Fin levels → ℕ
  coeff : Fin levels → ℝ
  temperature : ℝ

/-- The largest j with d * 16^j ≤ n when 1 ≤ d ≤ n. -/
def depth (n d : ℕ) := Nat.log 16 (n / d)

noncomputable def temperatureAt (n d j : ℕ) : ℝ :=
  Real.sqrt ((n : ℝ) / d) / (21 / 20 : ℝ) ^ j

noncomputable def schedule (n d : ℕ) : Schedule where
  levels := depth n d + 1
  size j := d * 4 ^ j.val
  coeff j := temperatureAt n d j.val - temperatureAt n d (j.val+1)
  temperature := temperatureAt n d (depth n d + 1)

theorem schedule_temperature_pos {n d : ℕ} (hd : 0 < d) (hn : 0 < n) :
    0 < (schedule n d).temperature := by
  change 0 < Real.sqrt ((n : ℝ) / d) / (21 / 20 : ℝ) ^ _
  positivity

theorem schedule_coeff_nonneg (n d : ℕ) (j : Fin (schedule n d).levels) :
    0 ≤ (schedule n d).coeff j := by
  change 0 ≤ temperatureAt n d j.val - temperatureAt n d (j.val+1)
  unfold temperatureAt
  rw [sub_nonneg, pow_succ]
  apply div_le_div_of_nonneg_left (Real.sqrt_nonneg _) (by positivity)
  exact le_mul_of_one_le_right (by positivity) (by norm_num)

abbrev SampleSubset (I : Type*) [Fintype I] (σ : Schedule) :=
  (j : Fin σ.levels) × {M : Finset I // M.card = σ.size j}

/-- Averaging each restriction entropy uniformly among sets of its size. -/
noncomputable def restrictionCoeff {I : Type*} [Fintype I] (σ : Schedule)
    (k : SampleSubset I σ) : ℝ :=
  σ.coeff k.1 / (Fintype.card {M : Finset I // M.card = σ.size k.1} : ℝ)

variable {I H X : Type*} [Fintype I] [DecidableEq I]

abbrev TraceSpace (predict : H → X → Bool) (x : I → X) := ↥(sampleFamily predict x)

instance traceSpace_nonempty [Nonempty H] (predict : H → X → Bool) (x : I → X) :
    Nonempty (TraceSpace predict x) :=
  Nonempty.map (fun h : H => ⟨sampleTrace predict x h, sampleTrace_mem predict x h⟩) inferInstance

/-- Project to the realized traces on the restriction. This finite codomain preserves the
VC trace count used in the entropy comparison. -/
noncomputable def restrictTrace (predict : H → X → Bool) (x : I → X) (σ : Schedule)
    (k : SampleSubset I σ) (v : TraceSpace predict x) :
    ↥(traceRestriction (sampleFamily predict x) k.2.val) :=
  ⟨k.2.val ∩ v.val, Finset.mem_image.mpr ⟨v.val, v.property, rfl⟩⟩

noncomputable def mistakeCount (y : I → Bool) (w : I → ℝ) (v : Finset I) : ℝ :=
  ∑ i, if decide (i ∈ v) = y i then 0 else w i

variable [Nonempty H]

noncomputable def traceLaw (σ : Schedule) (predict : H → X → Bool) (x : I → X)
    (y : I → Bool) (w : I → ℝ) : TraceSpace predict x → ℝ :=
  optimizer (fun v => mistakeCount y w v.val) σ.temperature
    (restrictionCoeff σ) (restrictTrace predict x σ)

theorem traceLaw_isLaw (σ : Schedule) (predict : H → X → Bool) (x : I → X)
    (y : I → Bool) (w : I → ℝ) : IsLaw (traceLaw σ predict x y w) :=
  optimizer_isLaw _ _ _ _

theorem continuous_traceLaw {σ : Schedule} (hτ : 0 < σ.temperature)
    (ha : ∀ j, 0 ≤ σ.coeff j) (predict : H → X → Bool) (x : I → X) (y : I → Bool) :
    Continuous (traceLaw σ predict x y) := by
  apply (continuous_optimizer hτ (fun k => div_nonneg (ha k.1) (Nat.cast_nonneg _))
    (restrictTrace predict x σ)).comp
  apply continuous_pi
  intro v
  unfold mistakeCount
  apply continuous_finsetSum
  intro i _
  split <;> fun_prop

/-- Uniform draws in [0,1] scaled to training weights in [0,2]. -/
noncomputable def weightDraw {I : Type*} (u : I → unitInterval) : I → ℝ :=
  fun i => 2 * (u i : ℝ)

noncomputable def weightMeasure (I : Type*) [Fintype I] : Measure (I → unitInterval) :=
  Measure.pi (fun _ : I => (volume : Measure unitInterval))

instance {I : Type*} [Fintype I] : IsProbabilityMeasure (weightMeasure I) := by
  unfold weightMeasure
  infer_instance

noncomputable def learnedTraceMass (σ : Schedule) (predict : H → X → Bool) (x : I → X)
    (y : I → Bool) (v : TraceSpace predict x) : ℝ :=
  ∫ u, traceLaw σ predict x y (weightDraw u) v ∂weightMeasure I

theorem integrable_traceLaw {σ : Schedule} (hτ : 0 < σ.temperature) (ha : ∀ j, 0 ≤ σ.coeff j)
    (predict : H → X → Bool) (x : I → X) (y : I → Bool) (v : TraceSpace predict x) :
    Integrable (fun u => traceLaw σ predict x y (weightDraw u) v) (weightMeasure I) := by
  have cw : Continuous (weightDraw (I := I)) := by unfold weightDraw; fun_prop
  have cf := ((continuous_apply v).comp (continuous_traceLaw hτ ha predict x y)).comp cw
  apply Integrable.of_bound cf.aestronglyMeasurable 1
  filter_upwards with u
  exact (Real.norm_of_nonneg ((traceLaw_isLaw σ predict x y _).1 v)).le.trans
    ((traceLaw_isLaw σ predict x y _).le_one v)

theorem learnedTraceMass_isLaw {σ : Schedule} (hτ : 0 < σ.temperature) (ha : ∀ j, 0 ≤ σ.coeff j)
    (predict : H → X → Bool) (x : I → X) (y : I → Bool) :
    IsLaw (learnedTraceMass σ predict x y) := by
  refine ⟨fun v => integral_nonneg (fun u => (traceLaw_isLaw σ predict x y _).1 v), ?_⟩
  unfold learnedTraceMass
  rw [← integral_finsetSum _ (fun v _ => integrable_traceLaw hτ ha predict x y v)]
  simp only [(traceLaw_isLaw σ predict x y _).2]
  simp

/-- Push the trace optimizer through a choice of named output for each trace. -/
noncomputable def traceReadoutLearner {n d : ℕ} (hd : 0 < d) (hn : d ≤ n)
    (predict : H → X → Bool) (z : Fin n → X × Bool)
    (represent : TraceSpace predict (fun i => (z i).1) → H) : PMF H := by
  classical
  let x := fun i => (z i).1
  let y := fun i => (z i).2
  let w := learnedTraceMass (schedule n d) predict x y
  have hw : IsLaw w := learnedTraceMass_isLaw
    (schedule_temperature_pos hd (hd.trans_le hn)) (schedule_coeff_nonneg n d) predict x y
  have hnorm : ∑ v, ENNReal.ofReal (w v) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ => hw.1 v), hw.2, ENNReal.ofReal_one]
  exact (PMF.ofFintype (fun v => ENNReal.ofReal (w v)) hnorm).map represent

/-- The distribution on actual hypotheses, using the globally ordered representatives. -/
noncomputable def properLearner [TraceOrder H] {n d : ℕ} (hd : 0 < d) (hn : d ≤ n)
    (predict : H → X → Bool) (z : Fin n → X × Bool) : PMF H :=
  traceReadoutLearner hd hn predict z (canonicalRep predict (fun i => (z i).1))

end AgnosticVC
end

-- ===== from sc/lean/Conjectures/AgnosticVC/Parameters.lean =====
section
/-! Quantitative budget estimates for the parameters used by the learner. -/


open scoped BigOperators

namespace AgnosticVC

theorem depth_bounds {n d : ℕ} (hd : 0 < d) (hn : d ≤ n) :
    d * 16 ^ depth n d ≤ n ∧ n < d * 16 ^ (depth n d + 1) := by
  have hdiv : 0 < n / d := Nat.div_pos hn hd
  constructor
  · simpa [depth, Nat.mul_comm] using (Nat.le_div_iff_mul_le hd).mp (Nat.pow_log_le_self 16 hdiv.ne')
  · simpa [depth, Nat.mul_comm] using (Nat.div_lt_iff_lt_mul hd).mp
      (Nat.lt_pow_succ_log_self (by decide : 1 < 16) (n/d))

theorem last_size_sq_le {n d : ℕ} (hd : 0 < d) (hn : d ≤ n) :
    (d * 4 ^ depth n d)^2 ≤ n*d := by
  have he : (4 ^ depth n d)^2 = 16 ^ depth n d := by rw [← Nat.pow_mul, Nat.mul_comm, Nat.pow_mul]
  rw [Nat.mul_pow, he]
  calc
    _ = (d * 16^depth n d) * d := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (depth_bounds hd hn).1

theorem schedule_size_le {n d : ℕ} (hd : 0 < d) (hn : d ≤ n) (j : Fin (schedule n d).levels) :
    (schedule n d).size j ≤ n := by
  have hj : j.val ≤ depth n d := Nat.le_of_lt_succ j.isLt
  change d * 4 ^ j.val ≤ n
  exact (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide : 0 < 4) hj).trans
    (Nat.pow_le_pow_left (by decide : 4 ≤ 16) _))).trans (depth_bounds hd hn).1

theorem temperatureAt_nonneg (n d j : ℕ) : 0 ≤ temperatureAt n d j := by
  unfold temperatureAt
  positivity

theorem temperatureAt_succ (n d j : ℕ) :
    temperatureAt n d j = (21/20 : ℝ) * temperatureAt n d (j+1) := by
  unfold temperatureAt
  rw [pow_succ]
  ring

/-- The affine weights telescope, avoiding an infinite-series estimate. -/
private theorem entropy_sum_eq (n d k : ℕ) :
    (∑ j ∈ Finset.range k, (temperatureAt n d j - temperatureAt n d (j+1)) *
      (1+4*(j:ℝ))) =
      81 * temperatureAt n d 0 - temperatureAt n d k * (81 + 4*k) := by
  induction k with
  | zero => simp [mul_comm]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih, Nat.cast_succ]
    nth_rw 2 [temperatureAt_succ n d k]
    rw [temperatureAt_succ n d k]
    ring

theorem entropy_sum_le (n d k : ℕ) :
    (∑ j ∈ Finset.range k, (temperatureAt n d j - temperatureAt n d (j+1)) *
      (1+4*(j:ℝ))) ≤ 81 * Real.sqrt ((n:ℝ)/d) := by
  rw [entropy_sum_eq]
  simpa [temperatureAt] using sub_le_self (81 * temperatureAt n d 0)
    (mul_nonneg (temperatureAt_nonneg n d k) (by positivity : 0 ≤ (81 : ℝ) + 4*k))

theorem full_entropy_budget {n d : ℕ} (hd : 0 < d) (hn : d ≤ n) :
    (schedule n d).temperature * (1 + Real.log ((n:ℝ)/d)) ≤
      320 * Real.sqrt ((n:ℝ)/d) := by
  let k := depth n d + 1
  have hdr : (0:ℝ) < d := by exact_mod_cast hd
  have hnr : (0:ℝ) < n := by exact_mod_cast hd.trans_le hn
  have hr : (n:ℝ)/d ≤ (16:ℝ)^k := by
    apply (div_le_iff₀ hdr).mpr
    exact_mod_cast (show n ≤ 16^k*d by simpa [k, Nat.mul_comm] using (depth_bounds hd hn).2.le)
  have hl := Real.log_le_log (div_pos hnr hdr) hr
  rw [Real.log_pow] at hl
  have h16 : Real.log 16 ≤ 16 := Real.log_le_self (by norm_num)
  have hb := one_add_mul_sub_le_pow (by norm_num : (-1:ℝ) ≤ 21/20) k
  have ha : 1 + Real.log ((n:ℝ)/d) ≤ 320 * (21/20:ℝ)^k := by
    nlinarith [mul_le_mul_of_nonneg_left h16 (Nat.cast_nonneg (α := ℝ) k)]
  change (Real.sqrt ((n:ℝ)/d) / (21/20:ℝ)^k) * _ ≤ _
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg ((n:ℝ)/d))]

/-- Total restriction-replacement sensitivity accumulated through k levels. -/
theorem restriction_size_sum_le (n d k : ℕ) :
    (∑ j ∈ Finset.range k, (temperatureAt n d j - temperatureAt n d (j+1)) *
      ((d:ℝ)*4^j)) ≤ temperatureAt n d k * ((d:ℝ)*4^k) / 4 := by
  induction k with
  | zero => simp; positivity [temperatureAt_nonneg n d 0]
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    rw [temperatureAt_succ n d k] at ih ⊢
    nlinarith [mul_nonneg (temperatureAt_nonneg n d (k+1))
      (mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (pow_nonneg (by norm_num : 0 ≤ (4:ℝ)) k))]

end AgnosticVC
end

-- ===== from sc/lean/Conjectures/AgnosticVC/VCEmpirical.lean =====
section
namespace AgnosticVC

open Finset
open scoped BigOperators

variable {α : Type*} [DecidableEq α]

/-- Sauer–Shelah with the cardinality of the chosen coordinates. -/
theorem card_traceRestriction_le_sum_choose (F : Finset (Finset α)) (coords : Finset α)
    (n d : ℕ) (hn : coords.card ≤ n) (hd : F.vcDim ≤ d) :
    (traceRestriction F coords).card ≤ ∑ k ∈ Finset.range (d + 1), n.choose k := by
  let G := traceRestriction F coords
  have hsub : G.shatterer ⊆ (Finset.range (d + 1)).biUnion coords.powersetCard := by
    intro s hs
    have hsh := Finset.mem_shatterer.mp hs
    obtain ⟨v, hv, hsv⟩ := hsh.exists_superset
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
    have hsize := hsh.card_le_vcDim.trans ((traceRestriction_vcDim_le F coords).trans hd)
    exact Finset.mem_biUnion.mpr ⟨s.card, Finset.mem_range.mpr (Nat.lt_succ_of_le hsize),
      Finset.mem_powersetCard.mpr ⟨hsv.trans Finset.inter_subset_left, rfl⟩⟩
  calc
    G.card ≤ G.shatterer.card := Finset.card_le_card_shatterer G
    _ ≤ ((Finset.range (d + 1)).biUnion coords.powersetCard).card := Finset.card_le_card hsub
    _ ≤ ∑ k ∈ Finset.range (d + 1), (coords.powersetCard k).card := Finset.card_biUnion_le
    _ ≤ _ := Finset.sum_le_sum fun k _ => by
      rw [Finset.card_powersetCard]
      exact Nat.choose_mono k hn

private lemma log_le_of_le_sum_choose (p n d : ℕ) (hp : 0 < p) (hd : 0 < d) (hn : d ≤ n)
    (hcount : p ≤ ∑ k ∈ Finset.range (d + 1), n.choose k) :
    Real.log p ≤ (d : ℝ) * (1 + Real.log ((n : ℝ) / d)) := by
  have hpr : 0 < (p : ℝ) := by exact_mod_cast hp
  have hdr : 0 < (d : ℝ) := by exact_mod_cast hd
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hd.trans_le hn
  let x : ℝ := (d : ℝ) / n
  have hx : 0 < x := div_pos hdr hnr
  have hx1 : x ≤ 1 := (div_le_one hnr).mpr (Nat.cast_le.mpr hn)
  have hpow : (p : ℝ) * x ^ d ≤ Real.exp d := by
    calc
      (p : ℝ) * x ^ d ≤ (∑ k ∈ Finset.range (d + 1), (n.choose k : ℝ)) * x ^ d :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hcount) (pow_nonneg hx.le _)
      _ ≤ ∑ k ∈ Finset.range (d + 1), (n.choose k : ℝ) * x ^ k := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hx.le hx1 (Nat.le_of_lt_succ (Finset.mem_range.mp hk)))
          (Nat.cast_nonneg _)
      _ ≤ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * x ^ k :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hn))
          (fun k _ _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx.le _))
      _ = (1 + x) ^ n := by rw [add_comm 1 x, add_pow]; simp [mul_comm]
      _ ≤ Real.exp d := by
        have h := pow_le_pow_left₀ (by linarith : 0 ≤ 1 + x)
          (show 1 + x ≤ Real.exp x from by simpa [add_comm] using Real.add_one_le_exp x) n
        rw [← Real.exp_nat_mul] at h
        have hnx : (n : ℝ) * x = d := by dsimp [x]; field_simp
        exact hnx ▸ h
  have hl := Real.log_le_log (mul_pos hpr (pow_pos hx _)) hpow
  rw [Real.log_mul hpr.ne' (pow_pos hx _).ne', Real.log_pow, Real.log_exp] at hl
  dsimp [x] at hl
  rw [Real.log_div hdr.ne' hnr.ne'] at hl
  rw [Real.log_div hnr.ne' hdr.ne']
  linarith only [hl]

/-- The logarithmic form of Sauer–Shelah on a positive, finite trace family. -/
theorem log_card_traceRestriction_le (F : Finset (Finset α)) (coords : Finset α)
    (n d : ℕ) (hF : F.Nonempty) (hn : coords.card ≤ n) (hd : F.vcDim ≤ d)
    (hdpos : 0 < d) (hdn : d ≤ n) :
    Real.log (traceRestriction F coords).card ≤ (d : ℝ) * (1 + Real.log ((n : ℝ) / d)) := by
  apply log_le_of_le_sum_choose _ n d ((hF.image _).card_pos) hdpos hdn
  exact card_traceRestriction_le_sum_choose F coords n d hn hd

variable [Fintype α]

/-- Coordinates where two traces agree. -/
def agreement (u v : Finset α) : Finset α :=
  Finset.univ.filter (fun a => a ∈ u ↔ a ∈ v)

/-- Normalized Hamming distance. Its square root is the empirical Euclidean distance for
binary predictions. -/
noncomputable def hammingDistance (u v : Finset α) : ℝ :=
  1 - (agreement u v).card / (Fintype.card α : ℝ)

private lemma exists_separating_positions [Nonempty α] (F : Finset (Finset α)) (k : ℕ)
    (δ : ℝ)
    (hsep : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → δ ≤ hammingDistance u v)
    (hk : 2 * Real.log F.card < δ * k) :
    ∃ coords : Finset α, coords.card ≤ k ∧ (traceRestriction F coords).card = F.card := by
  classical
  let B : Finset (Finset α × Finset α) := (F ×ˢ F).filter (fun uv => uv.1 ≠ uv.2)
  let bad (uv : Finset α × Finset α) : Finset (Fin k → α) :=
    Fintype.piFinset (fun _ : Fin k => agreement uv.1 uv.2)
  let W := B.biUnion bad
  let N : ℝ := Fintype.card α
  let p : ℝ := F.card
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hbad (uv : Finset α × Finset α) (huv : uv ∈ B) :
      ((bad uv).card : ℝ) ≤ N ^ k * Real.exp (-(δ * k)) := by
    obtain ⟨huv, hne⟩ := Finset.mem_filter.mp huv
    obtain ⟨hu, hv⟩ := Finset.mem_product.mp huv
    have hs : δ ≤ 1 - (agreement uv.1 uv.2).card / N := hsep uv.1 hu uv.2 hv hne
    have hagree : ((agreement uv.1 uv.2).card : ℝ) ≤ N * Real.exp (-δ) := by
      calc
        _ ≤ (1 - δ) * N := (div_le_iff₀ hN).mp (by linarith)
        _ ≤ Real.exp (-δ) * N := mul_le_mul_of_nonneg_right
          (by simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-δ)) hN.le
        _ = _ := mul_comm _ _
    calc
      ((bad uv).card : ℝ) = ((agreement uv.1 uv.2).card : ℝ) ^ k := by
        simp [bad]
      _ ≤ (N * Real.exp (-δ)) ^ k := pow_le_pow_left₀ (Nat.cast_nonneg _) hagree _
      _ = _ := by rw [mul_pow, ← Real.exp_nat_mul]; congr 2; ring
  have hcardB : (B.card : ℝ) ≤ p ^ 2 := by
    have hb := Finset.card_filter_le (s := F ×ˢ F) (fun uv => uv.1 ≠ uv.2)
    rw [Finset.card_product, ← pow_two] at hb
    dsimp [B, p]
    exact_mod_cast hb
  have hW : (W.card : ℝ) < N ^ k := by
    have hUnion : (W.card : ℝ) ≤ ∑ uv ∈ B, ((bad uv).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := B) (t := bad))
    have hbound := hUnion.trans (Finset.sum_le_sum hbad)
    rw [Finset.sum_const, nsmul_eq_mul] at hbound
    by_cases hp : p = 0
    · have h0 : (W.card : ℝ) ≤ 0 := by
        exact (hbound.trans (mul_le_mul_of_nonneg_right hcardB
          (mul_nonneg (pow_nonneg hN.le _) (Real.exp_nonneg _)))).trans_eq (by simp [hp])
      exact h0.trans_lt (pow_pos hN _)
    · have hp' : 0 < p := lt_of_le_of_ne (Nat.cast_nonneg _) (Ne.symm hp)
      have hLt : p ^ 2 * Real.exp (-(δ * k)) < 1 := by
        rw [← Real.exp_log hp', ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_zero]
        apply Real.exp_lt_exp.mpr
        push_cast
        dsimp [p]
        linarith only [hk]
      calc
        _ ≤ (B.card : ℝ) * (N ^ k * Real.exp (-(δ * k))) := hbound
        _ ≤ p ^ 2 * (N ^ k * Real.exp (-(δ * k))) :=
          mul_le_mul_of_nonneg_right hcardB (mul_nonneg (pow_nonneg hN.le _) (Real.exp_nonneg _))
        _ = N ^ k * (p ^ 2 * Real.exp (-(δ * k))) := by ring
        _ < N ^ k * 1 := mul_lt_mul_of_pos_left hLt (pow_pos hN _)
        _ = _ := mul_one _
  have hW' : W.card < (Finset.univ : Finset (Fin k → α)).card := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
    dsimp [N] at hW
    exact_mod_cast hW
  obtain ⟨w, hw⟩ := Finset.exists_mem_notMem_of_card_lt_card hW'
  let coords := Finset.univ.image w
  have hc : coords.card ≤ k := by simpa [coords] using Finset.card_image_le (s := Finset.univ) (f := w)
  refine ⟨coords, hc, Finset.card_image_of_injOn ?_⟩
  intro u hu v hv huv
  by_contra hne
  have hwnot : w ∉ W := hw.2
  apply hwnot
  refine Finset.mem_biUnion.mpr ⟨(u, v), ?_, ?_⟩
  · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hu, hv⟩, hne⟩
  · refine Fintype.mem_piFinset.mpr fun j => Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    have hj : w j ∈ coords := Finset.mem_image_of_mem _ (Finset.mem_univ j)
    simpa only [Finset.mem_inter, hj, true_and] using
      (congrArg (fun s : Finset α => w j ∈ s) huv).to_iff

/-- A finite VC family separated in normalized Hamming distance has polynomial packing size
with exponent proportional to its VC dimension. -/
theorem log_card_le_of_hamming_separated [Nonempty α] (F : Finset (Finset α)) (d : ℕ)
    (hF : F.Nonempty) (hd : F.vcDim ≤ d) (hdpos : 0 < d) (δ : ℝ) (hδ : 0 < δ)
    (hδ1 : δ ≤ 1) (hsep : ∀ u ∈ F, ∀ v ∈ F, u ≠ v → δ ≤ hammingDistance u v) :
    Real.log F.card ≤ (d : ℝ) * (1 + 2 * Real.log (6 / δ)) := by
  let L := Real.log F.card
  let u := L / d
  let x := 2 * L / δ
  let k := d + ⌈x⌉₊ + 1
  have hd1 : 1 ≤ (d : ℝ) := by exact_mod_cast hdpos
  have hdr : 0 < (d : ℝ) := Nat.cast_pos.mpr hdpos
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast hF.card_pos)
  have hu : 0 ≤ u := div_nonneg hL hdr.le
  have hx : 0 ≤ x := div_nonneg (mul_nonneg (by norm_num) hL) hδ.le
  have hdk : d ≤ k := by dsimp [k]; omega
  have hk : 2 * L < δ * k := by
    have hlt : x < (k : ℝ) := by
      dsimp [k]
      push_cast
      linarith only [Nat.le_ceil x, hdr]
    calc
      2 * L = x * δ := (div_mul_cancel₀ (2 * L) hδ.ne').symm
      _ < (k : ℝ) * δ := mul_lt_mul_of_pos_right hlt hδ
      _ = _ := mul_comm _ _
  obtain ⟨coords, hc, hcard⟩ := exists_separating_positions F k δ hsep hk
  have hlog := log_card_traceRestriction_le F coords k d hF hc hd hdpos hdk
  rw [hcard] at hlog
  have hkl : (k : ℝ) ≤ (d : ℝ) + x + 2 := by
    dsimp [k]
    push_cast
    linarith only [Nat.ceil_lt_add_one hx]
  have hratio : (k : ℝ) / d ≤ 3 * (1 + u) / δ := by
    calc
      _ ≤ ((d : ℝ) + x + 2) / d := div_le_div_of_nonneg_right hkl hdr.le
      _ = 1 + 2 * u / δ + 2 / d := by dsimp [x, u]; field_simp
      _ ≤ 1 + 2 * u / δ + 2 := by gcongr; exact (div_le_iff₀ hdr).mpr (by linarith)
      _ ≤ _ := by
        apply (le_div_iff₀ hδ).mpr
        have hz : (2 * u / δ) * δ = 2 * u := div_mul_cancel₀ _ hδ.ne'
        nlinarith only [hz, hδ1, hu]
  have hlogk := Real.log_le_log (div_pos (Nat.cast_pos.mpr (hdpos.trans_le hdk)) hdr) hratio
  have hpos : 0 < 1 + u := by linarith
  have hlog1 := Real.log_le_sub_one_of_pos (div_pos hpos (by norm_num : 0 < (2 : ℝ)))
  rw [Real.log_div hpos.ne' (by norm_num : (2 : ℝ) ≠ 0)] at hlog1
  have hrw : 3 * (1 + u) / δ = (3 / δ) * (1 + u) := by ring
  rw [hrw, Real.log_mul (div_pos (by norm_num) hδ).ne' hpos.ne'] at hlogk
  have hfinal : Real.log (6 / δ) = Real.log (3 / δ) + Real.log 2 := by
    rw [show (6 : ℝ) / δ = (3 / δ) * 2 by ring,
      Real.log_mul (div_pos (by norm_num) hδ).ne' (by norm_num : (2 : ℝ) ≠ 0)]
  have hu' : u ≤ 1 + Real.log ((k : ℝ) / d) := by
    apply (div_le_iff₀ hdr).mpr
    simpa [L, mul_comm] using hlog
  have huBound : u ≤ 1 + 2 * Real.log (6 / δ) := by linarith only [hu', hlogk, hlog1, hfinal]
  simpa [L, mul_comm] using (div_le_iff₀ hdr).mp huBound

end AgnosticVC
end

-- ===== from sc/lean/Conjectures/AgnosticVC/VCRademacher.lean =====
section
namespace AgnosticVC

open Finset
open scoped BigOperators

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The finite uniform average over all choices of independent signs. -/
noncomputable def signAverage (f : (α → Bool) → ℝ) : ℝ :=
  (∑ σ, f σ) / (Fintype.card (α → Bool) : ℝ)

lemma signAverage_mono {f g : (α → Bool) → ℝ} (h : ∀ σ, f σ ≤ g σ) :
    signAverage f ≤ signAverage g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ => h σ) (Nat.cast_nonneg _)

lemma signAverage_add (f g : (α → Bool) → ℝ) :
    signAverage (fun σ => f σ + g σ) = signAverage f + signAverage g := by
  simp [signAverage, Finset.sum_add_distrib, add_div]

lemma signAverage_sum {β : Type*} (s : Finset β) (f : β → (α → Bool) → ℝ) :
    signAverage (fun σ => ∑ j ∈ s, f j σ) = ∑ j ∈ s, signAverage (f j) := by
  unfold signAverage
  rw [Finset.sum_comm]
  simp only [div_eq_mul_inv, Finset.sum_mul]

lemma signAverage_const (c : ℝ) : signAverage (fun _ : α → Bool => c) = c := by
  simp [signAverage, nsmul_eq_mul]

/-- The sum of the coefficients with prescribed independent signs. -/
def signedSum (c : α → ℝ) (σ : α → Bool) : ℝ :=
  ∑ i, (if σ i then 1 else -1) * c i

omit [DecidableEq α] in
lemma signedSum_sub (c d : α → ℝ) (σ : α → Bool) :
    signedSum (fun i => c i - d i) σ = signedSum c σ - signedSum d σ := by
  simp [signedSum, mul_sub, Finset.sum_sub_distrib]

omit [DecidableEq α] in
lemma signedSum_neg (c : α → ℝ) (σ : α → Bool) :
    signedSum (fun i => -c i) σ = -signedSum c σ := by
  simp [signedSum]

/-- The moment generating function bound for a sum of independent signs. -/
theorem signAverage_exp_signedSum_le (c : α → ℝ) (θ : ℝ) :
    signAverage (fun σ => Real.exp (θ * signedSum c σ)) ≤
      Real.exp (θ ^ 2 * (∑ i, c i ^ 2) / 2) := by
  classical
  have hprod : (∑ σ : α → Bool, Real.exp (θ * signedSum c σ)) =
      ∏ i : α, ∑ b : Bool, Real.exp ((if b then 1 else -1) * (θ * c i)) := by
    simp only [signedSum, Finset.mul_sum, Real.exp_sum]
    rw [← Finset.sum_prod_piFinset Finset.univ]
    rw [Fintype.piFinset_univ]
    congr 1
    funext σ
    congr 1
    funext i
    congr 1
    ring
  have hnormalize : signAverage (fun σ => Real.exp (θ * signedSum c σ)) =
      ∏ i : α, Real.cosh (θ * c i) := by
    unfold signAverage
    rw [hprod, Fintype.card_fun, Fintype.card_bool, Nat.cast_pow, Nat.cast_ofNat,
      ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro i hi
    rw [Fintype.sum_bool, Real.cosh_eq]
    simp [div_eq_mul_inv]
  rw [hnormalize, Finset.mul_sum]
  simp only [div_eq_mul_inv, Finset.sum_mul, Real.exp_sum]
  apply Finset.prod_le_prod (fun i _ => (Real.cosh_pos (θ * c i)).le)
  intro i hi
  rw [show θ ^ 2 * c i ^ 2 * (2 : ℝ)⁻¹ = (θ * c i) ^ 2 / 2 by ring]
  exact Real.cosh_le_exp_half_sq _

private lemma exp_signAverage_le (f : (α → Bool) → ℝ) :
    Real.exp (signAverage f) ≤ signAverage (fun σ => Real.exp (f σ)) := by
  let N : ℝ := Fintype.card (α → Bool)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∑ _σ : α → Bool, N⁻¹ = 1 := by
    simp [nsmul_eq_mul, N]
  have hJ := convexOn_exp.map_sum_le (w := fun _σ : α → Bool => N⁻¹)
    (t := Finset.univ) (p := f) (fun _ _ => inv_nonneg.mpr hN.le) hsum
    (fun _ _ => Set.mem_univ _)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hJ
  simpa only [signAverage, div_eq_inv_mul, N] using hJ

/-- A finite collection of signed sums with bounded squared coefficients satisfies the
logarithmic bound for the expected largest absolute value. -/
theorem signAverage_sup_abs_signedSum_le {β : Type*} (B : Finset β) (hB : B.Nonempty)
    (c : β → α → ℝ) (v θ : ℝ) (hθ : 0 < θ) (hv : ∀ b ∈ B, ∑ i, (c b i) ^ 2 ≤ v) :
    signAverage (fun σ => B.sup' hB (fun b => |signedSum (c b) σ|)) ≤
      (Real.log (2 * B.card) + θ ^ 2 * v / 2) / θ := by
  let X (σ : α → Bool) := B.sup' hB (fun b => |signedSum (c b) σ|)
  let g (b : β) (σ : α → Bool) :=
    Real.exp (θ * signedSum (c b) σ) + Real.exp (θ * signedSum (fun i => - c b i) σ)
  have hpoint (σ : α → Bool) : Real.exp (θ * X σ) ≤ ∑ b ∈ B, g b σ := by
    obtain ⟨b, hb, hX⟩ := Finset.exists_mem_eq_sup' hB (fun b => |signedSum (c b) σ|)
    apply le_trans _ (Finset.single_le_sum (f := fun b => g b σ)
      (fun j _ => add_nonneg (Real.exp_nonneg _) (Real.exp_nonneg _)) hb)
    change X σ = _ at hX
    rw [hX]
    by_cases hsign : 0 ≤ signedSum (c b) σ
    · rw [abs_of_nonneg hsign]
      exact le_add_of_nonneg_right (Real.exp_nonneg _)
    · rw [abs_of_neg (lt_of_not_ge hsign), ← signedSum_neg]
      exact le_add_of_nonneg_left (Real.exp_nonneg _)
  have hmgf (b : β) (hb : b ∈ B) : signAverage (g b) ≤ 2 * Real.exp (θ ^ 2 * v / 2) := by
    have h := mul_le_mul_of_nonneg_left (hv b hb) (sq_nonneg θ)
    have h' : Real.exp (θ ^ 2 * (∑ i, c b i ^ 2) / 2) ≤ Real.exp (θ ^ 2 * v / 2) := by
      exact Real.exp_le_exp.mpr (div_le_div_of_nonneg_right h (by norm_num))
    have hpos := (signAverage_exp_signedSum_le (c b) θ).trans h'
    have hneg := signAverage_exp_signedSum_le (fun i => -c b i) θ
    simp only [neg_sq] at hneg
    change signAverage (fun σ => _ + _) ≤ _
    rw [signAverage_add, two_mul]
    exact add_le_add hpos (hneg.trans h')
  have hsum : Real.exp (θ * signAverage X) ≤ 2 * B.card * Real.exp (θ ^ 2 * v / 2) := by
    have heq : signAverage (fun σ => θ * X σ) = θ * signAverage X := by
      simp [signAverage, ← Finset.mul_sum, mul_div_assoc]
    rw [← heq]
    calc
      _ ≤ signAverage (fun σ => Real.exp (θ * X σ)) := exp_signAverage_le _
      _ ≤ signAverage (fun σ => ∑ b ∈ B, g b σ) := signAverage_mono hpoint
      _ = ∑ b ∈ B, signAverage (g b) := signAverage_sum _ _
      _ ≤ ∑ b ∈ B, 2 * Real.exp (θ ^ 2 * v / 2) := Finset.sum_le_sum hmgf
      _ = _ := by simp [nsmul_eq_mul]; ring
  have hcard : 0 < (2 * B.card : ℝ) := mul_pos (by norm_num) (Nat.cast_pos.mpr hB.card_pos)
  rw [← Real.exp_log hcard, ← Real.exp_add] at hsum
  exact (le_div_iff₀ hθ).mpr (by simpa only [mul_comm θ] using Real.exp_le_exp.mp hsum)

end AgnosticVC
end

-- ===== from sc/lean/Conjectures/AgnosticVC/VCChaining.lean =====
section
namespace AgnosticVC

open Finset
open scoped BigOperators

variable {α : Type*} [DecidableEq α] [Fintype α] [Nonempty α]

/-- The classification loss on a coordinate, with the positives encoded as sets. -/
def binaryLoss (labels trace : Finset α) (i : α) : ℝ :=
  if i ∈ trace ↔ i ∈ labels then 0 else 1

omit [Nonempty α] in
private lemma hammingDistance_comm (u v : Finset α) :
    hammingDistance u v = hammingDistance v u := by
  have h : agreement u v = agreement v u := by
    ext i
    simp [agreement, iff_comm]
  simp [hammingDistance, h]

private lemma hammingDistance_self (u : Finset α) : hammingDistance u u = 0 := by
  have hN : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp [hammingDistance, agreement, hN]

private lemma hammingDistance_separated {u v : Finset α} (hne : u ≠ v) :
    1 / (Fintype.card α : ℝ) ≤ hammingDistance u v := by
  have hne' : agreement u v ≠ Finset.univ := by
    intro heq
    apply hne
    ext i
    have hi : i ∈ agreement u v := heq ▸ Finset.mem_univ i
    simpa [agreement] using hi
  have hcard := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
    ⟨Finset.subset_univ _, hne'⟩)
  have hcast : ((agreement u v).card : ℝ) + 1 ≤ Fintype.card α := by
    exact_mod_cast Nat.succ_le_of_lt (by simpa only [Finset.card_univ] using hcard)
  have hN : 0 < (Fintype.card α : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [hammingDistance]
  apply (div_le_iff₀ hN).mpr
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hN.ne']
  linarith only [hcast]

private lemma exists_hamming_net (F : Finset (Finset α)) (hF : F.Nonempty) (δ : ℝ)
    (hδ : 0 ≤ δ) : ∃ G ⊆ F, G.Nonempty ∧
      (∀ u ∈ G, ∀ v ∈ G, u ≠ v → δ ≤ hammingDistance u v) ∧
      (∀ u ∈ F, ∃ v ∈ G, hammingDistance u v ≤ δ) ∧
      (∀ H ⊆ F, (∀ u ∈ H, ∀ v ∈ H, u ≠ v → δ ≤ hammingDistance u v) → H.card ≤ G.card) := by
  classical
  let sep (H : Finset (Finset α)) := ∀ u ∈ H, ∀ v ∈ H, u ≠ v → δ ≤ hammingDistance u v
  let P := F.powerset.filter sep
  have hu : {hF.choose} ∈ P := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩
    · simpa using hF.choose_spec
    · simp [sep]
  obtain ⟨G, hG, hmax⟩ := Finset.exists_max_image P Finset.card ⟨_, hu⟩
  obtain ⟨hsub, hsep⟩ := Finset.mem_filter.mp hG |>.imp_left Finset.mem_powerset.mp
  have hGne : G.Nonempty := Finset.card_pos.mp (by simpa using hmax _ hu)
  refine ⟨G, hsub, hGne, hsep, ?_, ?_⟩
  · intro u huF
    by_contra! hn
    have hnu : u ∉ G := fun hum => (not_lt_of_ge hδ) (hammingDistance_self u ▸ hn u hum)
    have hinsert : insert u G ∈ P := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.insert_subset huF hsub), ?_⟩
      intro v hv w hw hne
      rcases Finset.mem_insert.mp hv with hv | hv
      · subst v
        rcases Finset.mem_insert.mp hw with hw | hw
        · exact (hne hw.symm).elim
        · exact (hn w hw).le
      · rcases Finset.mem_insert.mp hw with hw | hw
        · subst w
          rw [hammingDistance_comm]
          exact (hn v hv).le
        · exact hsep _ hv _ hw hne
    have h := hmax _ hinsert
    rw [Finset.card_insert_of_notMem hnu] at h
    omega
  · intro H hH hHsep
    exact hmax H (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hH, hHsep⟩)

omit [Nonempty α] in
private lemma sum_sq_binaryLoss_le (a : α → ℝ) (ha : ∀ i, |a i| ≤ 1)
    (y u : Finset α) : ∑ i, (a i * binaryLoss y u i) ^ 2 ≤ Fintype.card α := by
  calc
    _ ≤ ∑ _i : α, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro i hi
      have hsq : (a i) ^ 2 ≤ 1 := by simpa using (sq_le_sq.mpr (show |a i| ≤ |(1 : ℝ)| by simpa using ha i))
      by_cases h : i ∈ u ↔ i ∈ y <;> simp [binaryLoss, h, hsq]
    _ = _ := by simp

private lemma sum_sq_binaryLoss_sub_le (a : α → ℝ) (ha : ∀ i, |a i| ≤ 1)
    (y u v : Finset α) :
    ∑ i, (a i * binaryLoss y u i - a i * binaryLoss y v i) ^ 2 ≤
      (Fintype.card α : ℝ) * hammingDistance u v := by
  have hcount : (∑ i : α, if ¬ (i ∈ u ↔ i ∈ v) then (1 : ℝ) else 0) =
      (Fintype.card α : ℝ) - (agreement u v).card := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset α))
      (fun i => i ∈ u ↔ i ∈ v)
    have hc := congrArg (fun n : ℕ => (n : ℝ)) h
    simp only [Finset.card_univ, Nat.cast_add] at hc
    rw [Finset.sum_boole, ← hc]
    change _ = ((agreement u v).card : ℝ) + _ - (agreement u v).card
    ring
  have hN : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    _ ≤ ∑ i : α, if ¬ (i ∈ u ↔ i ∈ v) then (1 : ℝ) else 0 := by
      apply Finset.sum_le_sum
      intro i hi
      have hsq : (a i) ^ 2 ≤ 1 := by simpa using (sq_le_sq.mpr (show |a i| ≤ |(1 : ℝ)| by simpa using ha i))
      by_cases hu : i ∈ u <;> by_cases hv : i ∈ v <;> by_cases hy : i ∈ y <;>
        simp [binaryLoss, hu, hv, hy, hsq]
    _ = _ := by rw [hcount, hammingDistance, mul_sub, mul_one, mul_div_cancel₀ _ hN]

omit [Nonempty α] in
private lemma signedSup_at_scale {β : Type*} (B : Finset β) (hB : B.Nonempty)
    (c : β → α → ℝ) (N d R r L : ℝ) (hd : 0 < d) (hR : 0 < R) (hr : 0 < r) (hRd : R ^ 2 = N * d)
    (hlog : Real.log (2 * B.card) ≤ d * L) (hv : ∀ b ∈ B, ∑ i, (c b i) ^ 2 ≤ N * r ^ 2) :
    signAverage (fun σ => B.sup' hB (fun b => |signedSum (c b) σ|)) ≤ (L + 1 / 2) * R * r := by
  let θ := d / (R * r)
  have hθ : 0 < θ := div_pos hd (mul_pos hR hr)
  apply (signAverage_sup_abs_signedSum_le B hB c _ θ hθ hv).trans
  apply (div_le_iff₀ hθ).mpr
  have hhalf : θ ^ 2 * (N * r ^ 2) / 2 = d / 2 := by
    calc
      _ = d * (N * d) / (2 * R ^ 2) := by dsimp [θ]; field_simp
      _ = _ := by rw [← hRd]; field_simp
  rw [hhalf]
  calc
    _ ≤ d * L + d / 2 := add_le_add hlog le_rfl
    _ = _ := by dsimp [θ]; field_simp

private lemma sum_chaining_scales (k : ℕ) :
    ∑ s ∈ Finset.range k, ((s : ℝ) + 2) * (1 / 2 : ℝ) ^ s ≤ 6 := by
  have heq : ∀ n : ℕ, (∑ s ∈ Finset.range n, ((s : ℝ) + 2) * (1 / 2 : ℝ) ^ s) +
      (2 * (n : ℝ) + 6) * (1 / 2 : ℝ) ^ n = 6 := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ]
      push_cast
      linarith only [ih]
  have ht : 0 ≤ (2 * (k : ℝ) + 6) * (1 / 2 : ℝ) ^ k := by positivity
  linarith only [heq k, ht]

set_option maxHeartbeats 800000 in
/-- Finite empirical-process bound for VC losses with arbitrary fixed amplitudes in `[−1, 1]`
and independent uniform signs. -/
theorem signAverage_max_binaryLoss_le (F : Finset (Finset α)) (hF : F.Nonempty) (d : ℕ)
    (hdpos : 0 < d) (hd : F.vcDim ≤ d) (y : Finset α) (a : α → ℝ) (ha : ∀ i, |a i| ≤ 1) :
    signAverage (fun σ => F.sup' hF (fun u => |signedSum (fun i => a i * binaryLoss y u i) σ|)) ≤
      91 * Real.sqrt ((Fintype.card α : ℝ) * d) := by
  classical
  let K := Fintype.card α
  let N : ℝ := K
  let D : ℝ := d
  let R := Real.sqrt (N * D)
  let r (s : ℕ) : ℝ := (1 / 2 : ℝ) ^ s
  let δ (s : ℕ) : ℝ := (r s) ^ 2
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hD : 0 < D := Nat.cast_pos.mpr hdpos
  have hD1 : 1 ≤ D := by
    change 1 ≤ (d : ℝ)
    exact_mod_cast Nat.succ_le_of_lt hdpos
  have hR : 0 < R := Real.sqrt_pos.mpr (mul_pos hN hD)
  have hR2 : R ^ 2 = N * D := Real.sq_sqrt (mul_nonneg hN.le hD.le)
  have hr (s : ℕ) : 0 < r s := pow_pos (by norm_num) _
  have hδpos (s : ℕ) : 0 < δ s := pow_pos (hr s) _
  have hδle (s : ℕ) : δ s ≤ 1 := by
    apply pow_le_one₀ (hr s).le
    exact pow_le_one₀ (by norm_num) (by norm_num)
  choose G hsub hne hsep hcover hmax using fun s : ℕ => exists_hamming_net F hF (δ s) (hδpos s).le
  let c (u : Finset α) (i : α) : ℝ := a i * binaryLoss y u i
  have hentropy (s : ℕ) : Real.log (2 * (G s).card) ≤ D * (12 * ((s : ℝ) + 1)) := by
    have hpacking := log_card_le_of_hamming_separated (G s) d (hne s)
      ((Finset.vcDim_mono (hsub s)).trans hd) hdpos (δ s) (hδpos s) (hδle s) (hsep s)
    have h6 := Real.log_le_sub_one_of_pos (by norm_num : 0 < (6 : ℝ))
    have h2 : Real.log 2 ≤ 1 := by
      simpa only [show (2 : ℝ) - 1 = 1 by norm_num] using
        Real.log_le_sub_one_of_pos (by norm_num : 0 < (2 : ℝ))
    have hh : Real.log (δ s) = -(2 * (s : ℝ) * Real.log 2) := by
      dsimp [δ, r]
      rw [Real.log_pow, Real.log_pow, Real.log_div (by norm_num) (by norm_num), Real.log_one]
      ring
    have hlog : 1 + 2 * Real.log (6 / δ s) ≤ 11 + 4 * (s : ℝ) := by
      rw [Real.log_div (by norm_num) (hδpos s).ne', hh]
      nlinarith only [h6, mul_nonneg (Nat.cast_nonneg (α := ℝ) s) (sub_nonneg.mpr h2)]
    rw [Real.log_mul (by norm_num) (Nat.cast_ne_zero.mpr (hne s).card_ne_zero)]
    have hp : Real.log (G s).card ≤ D * (11 + 4 * (s : ℝ)) :=
      hpacking.trans (mul_le_mul_of_nonneg_left hlog hD.le)
    nlinarith only [h2, hp, hD1, mul_nonneg hD.le (Nat.cast_nonneg (α := ℝ) s)]
  let E (s : ℕ) (σ : α → Bool) := (G s).sup' (hne s) (fun u => |signedSum (c u) σ|)
  have hE0 : signAverage (E 0) ≤ 13 * R := by
    have h := signedSup_at_scale (G 0) (hne 0) c N D R 1 12 hD hR (by norm_num) hR2
      (by simpa using hentropy 0) (by simpa [c, N, K] using
        fun u (_ : u ∈ G 0) => sum_sq_binaryLoss_le a ha y u)
    change signAverage (E 0) ≤ _ at h
    linarith only [h, hR]
  have hstep (s : ℕ) : signAverage (E (s + 1)) ≤
      signAverage (E s) + (13 * R) * ((s : ℝ) + 2) * r s := by
    have hparents : ∀ u ∈ G (s + 1), ∃ v ∈ G s, hammingDistance u v ≤ δ s :=
      fun u hu => hcover s u (hsub _ hu)
    let parent (u : Finset α) := if hu : u ∈ G (s + 1) then (hparents u hu).choose else hF.choose
    have hp (u : Finset α) (hu : u ∈ G (s + 1)) :
        parent u ∈ G s ∧ hammingDistance u (parent u) ≤ δ s := by
      simpa [parent, hu] using (hparents u hu).choose_spec
    let Δ (u : Finset α) (i : α) := c u i - c (parent u) i
    let X (σ : α → Bool) := (G (s + 1)).sup' (hne (s + 1)) (fun u => |signedSum (Δ u) σ|)
    have hpoint (σ : α → Bool) : E (s + 1) σ ≤ E s σ + X σ := by
      apply Finset.sup'_le
      intro u hu
      have hpar : |signedSum (c (parent u)) σ| ≤ E s σ :=
        Finset.le_sup' (fun w : Finset α => |signedSum (c w) σ|) (hp u hu).1
      have hinc : |signedSum (Δ u) σ| ≤ X σ :=
        Finset.le_sup' (fun w : Finset α => |signedSum (Δ w) σ|) hu
      have heq : signedSum (c u) σ = signedSum (c (parent u)) σ + signedSum (Δ u) σ := by
        rw [show signedSum (Δ u) σ = _ from signedSum_sub _ _ _, add_sub_cancel]
      exact (heq ▸ abs_add_le (signedSum (c (parent u)) σ) (signedSum (Δ u) σ)).trans
        (add_le_add hpar hinc)
    have hcoef (u : Finset α) (hu : u ∈ G (s + 1)) : ∑ i, (Δ u i) ^ 2 ≤ N * (r s) ^ 2 :=
      (sum_sq_binaryLoss_sub_le a ha y u (parent u)).trans
        (mul_le_mul_of_nonneg_left (hp u hu).2 hN.le)
    have hL : Real.log (2 * (G (s + 1)).card) ≤ D * (12 * ((s : ℝ) + 2)) := by
      convert hentropy (s + 1) using 1
      all_goals try (with_reducible_and_instances rfl)
      push_cast
      ring
    have hmgf := signedSup_at_scale (G (s + 1)) (hne _) Δ N D R (r s) _ hD hR (hr s) hR2 hL hcoef
    have hX : signAverage X ≤ (13 * R) * ((s : ℝ) + 2) * r s := by
      change signAverage X ≤ _ at hmgf
      apply hmgf.trans
      have hscalar : 12 * ((s : ℝ) + 2) + 1 / 2 ≤ 13 * ((s : ℝ) + 2) := by
        linarith only [Nat.cast_nonneg (α := ℝ) s]
      calc
        _ ≤ (13 * ((s : ℝ) + 2)) * R * r s :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hscalar hR.le) (hr s).le
        _ = _ := by ring
    have hh := signAverage_mono hpoint
    rw [signAverage_add] at hh
    exact hh.trans (add_le_add le_rfl hX)
  have hchain : ∀ k, signAverage (E k) ≤ 13 * R +
      13 * R * ∑ s ∈ Finset.range k, ((s : ℝ) + 2) * r s := by
    intro k
    induction k with
    | zero => simpa using hE0
    | succ k ih =>
      rw [Finset.sum_range_succ, mul_add]
      exact (hstep k).trans (by linarith only [ih])
  have hK : K ≤ 4 ^ K := by
    suffices ∀ k : ℕ, k ≤ 4 ^ k from this K
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ]
      have ht : 0 < 4 ^ k := pow_pos (by decide : 0 < (4 : ℕ)) _
      omega
  have hδK : δ K ≤ 1 / N := by
    have heq : δ K = 1 / (4 : ℝ) ^ K := by
      dsimp [δ, r]
      rw [← pow_mul, mul_comm K 2, pow_mul, div_pow]
      norm_num
      simp only [one_div, inv_pow]
    rw [heq]
    apply one_div_le_one_div_of_le hN
    dsimp [N]
    exact_mod_cast hK
  have hterminal : G K = F := by
    apply Finset.eq_of_subset_of_card_le (hsub K)
    apply hmax K F Subset.rfl
    intro u hu v hv hne
    exact hδK.trans (hammingDistance_separated hne)
  have hsums : ∑ s ∈ Finset.range K, ((s : ℝ) + 2) * r s ≤ 6 := sum_chaining_scales K
  have hscale : 0 ≤ 13 * R := mul_nonneg (by norm_num) hR.le
  have hfinal := (hchain K).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hsums hscale))
  rw [show 13 * R + 13 * R * 6 = 91 * R by ring] at hfinal
  simpa only [E, hterminal, R, N, D, K, c] using hfinal

end AgnosticVC
end

-- ===== from sc/lean/Conjectures/AgnosticVC/VCWeights.lean =====
section
namespace AgnosticVC

open Finset MeasureTheory
open scoped BigOperators

variable {I : Type*} [Fintype I] [DecidableEq I]

private def reflectCoordinates (σ : I → Bool) : (I → unitInterval) ≃ᵐ (I → unitInterval) :=
  MeasurableEquiv.piCongrRight fun i =>
    if σ i then MeasurableEquiv.refl _ else unitInterval.symmMeasurableEquiv

omit [DecidableEq I] in
private lemma reflectCoordinates_measurePreserving (σ : I → Bool) :
    MeasurePreserving (reflectCoordinates σ) (weightMeasure I) (weightMeasure I) := by
  unfold weightMeasure reflectCoordinates
  apply MeasureTheory.measurePreserving_pi
  intro i
  by_cases h : σ i = true
  · simpa [h] using MeasurePreserving.id (volume : Measure unitInterval)
  · simpa [h] using unitInterval.measurePreserving_symm

private lemma integrable_signAverage_reflect {f : (I → unitInterval) → ℝ}
    (hf : Integrable f (weightMeasure I)) :
    Integrable (fun u => signAverage (fun σ => f (reflectCoordinates σ u))) (weightMeasure I) := by
  unfold signAverage
  apply Integrable.div_const
  exact integrable_finsetSum _ (fun σ _ =>
    (reflectCoordinates_measurePreserving σ).integrable_comp_of_integrable hf)

private lemma integral_signAverage_reflect {f : (I → unitInterval) → ℝ}
    (hf : Integrable f (weightMeasure I)) :
    (∫ u, signAverage (fun σ => f (reflectCoordinates σ u)) ∂weightMeasure I) =
      ∫ u, f u ∂weightMeasure I := by
  unfold signAverage
  have hI (σ : I → Bool) : Integrable (fun u => f (reflectCoordinates σ u)) (weightMeasure I) :=
    (reflectCoordinates_measurePreserving σ).integrable_comp_of_integrable hf
  rw [integral_div, integral_finsetSum Finset.univ (fun σ _ => hI σ)]
  simp_rw [(reflectCoordinates_measurePreserving _).integral_comp' f]
  simp [nsmul_eq_mul]

/-- Maximum absolute change of any mistake count when the weights are perturbed. -/
noncomputable def maxWeightDeviation (F : Finset (Finset I)) (hF : F.Nonempty)
    (y : I → Bool) (u : I → unitInterval) : ℝ :=
  F.sup' hF fun v => |mistakeCount y (weightDraw u) v - mistakeCount y (fun _ => 1) v|

lemma continuous_maxWeightDeviation (F : Finset (Finset I)) (hF : F.Nonempty) (y : I → Bool) :
    Continuous (maxWeightDeviation F hF y) := by
  apply Continuous.finset_sup'_apply hF
  intro v hv
  apply Continuous.abs
  apply Continuous.sub _ continuous_const
  unfold mistakeCount
  apply continuous_finsetSum
  intro i hi
  split
  · exact continuous_const
  · unfold weightDraw
    fun_prop

lemma integrable_maxWeightDeviation (F : Finset (Finset I)) (hF : F.Nonempty) (y : I → Bool) :
    Integrable (maxWeightDeviation F hF y) (weightMeasure I) :=
  (continuous_maxWeightDeviation F hF y).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

omit [Fintype I] [DecidableEq I] in
private lemma reflect_centered_weight (σ : I → Bool) (u : I → unitInterval) (i : I) :
    weightDraw (reflectCoordinates σ u) i - 1 =
      (if σ i then 1 else -1) * (weightDraw u i - 1) := by
  have heq : reflectCoordinates σ u i = if σ i then u i else unitInterval.symm (u i) := by
    change (if σ i then MeasurableEquiv.refl _ else unitInterval.symmMeasurableEquiv) (u i) = _
    split <;> rfl
  by_cases h : σ i = true
  · simp [weightDraw, heq, h]
  · simp [weightDraw, heq, h, unitInterval.coe_symm_eq]
    ring

private lemma mistakeCount_reflect_sub (σ : I → Bool) (u : I → unitInterval) (y : I → Bool)
    (v : Finset I) :
    mistakeCount y (weightDraw (reflectCoordinates σ u)) v - mistakeCount y (fun _ => 1) v =
      signedSum (fun i => (weightDraw u i - 1) * binaryLoss (Finset.univ.filter (fun j => y j)) v i) σ := by
  unfold mistakeCount signedSum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hv : i ∈ v <;> cases hy : y i <;>
    simp [binaryLoss, hv, hy, reflect_centered_weight σ u i]

/-- VC empirical-process bound for the continuous product weight distribution used by the learner. -/
theorem integral_maxWeightDeviation_le [Nonempty I] (F : Finset (Finset I)) (hF : F.Nonempty)
    (d : ℕ) (hdpos : 0 < d) (hd : F.vcDim ≤ d) (y : I → Bool) :
    (∫ u, maxWeightDeviation F hF y u ∂weightMeasure I) ≤
      91 * Real.sqrt ((Fintype.card I : ℝ) * d) := by
  have hf := integrable_maxWeightDeviation F hF y
  rw [← integral_signAverage_reflect hf]
  calc
    _ ≤ ∫ _u : I → unitInterval, 91 * Real.sqrt ((Fintype.card I : ℝ) * d) ∂weightMeasure I := by
      apply integral_mono (integrable_signAverage_reflect hf) (integrable_const _)
      intro u
      have hamp : ∀ i, |weightDraw u i - 1| ≤ 1 := by
        intro i
        apply abs_le.mpr
        have hlo : 0 ≤ (u i : ℝ) := (u i).2.1
        have hhi : (u i : ℝ) ≤ 1 := (u i).2.2
        unfold weightDraw
        constructor <;> linarith
      change signAverage (fun σ => F.sup' hF (fun v =>
        |mistakeCount y (weightDraw (reflectCoordinates σ u)) v - mistakeCount y (fun _ => 1) v|)) ≤ _
      simp_rw [mistakeCount_reflect_sub]
      exact signAverage_max_binaryLoss_le F hF d hdpos hd _ (fun i => weightDraw u i - 1) hamp
    _ = _ := by simp

end AgnosticVC
end

-- ===== from sc/lean/Conjectures/AgnosticVC/VCAccuracy.lean =====
section
namespace AgnosticVC

open Finset MeasureTheory
open scoped BigOperators

private lemma entropy_scale {n d : ℕ} (hd : 0 < d) :
    (d : ℝ) * Real.sqrt ((n : ℝ) / d) = Real.sqrt ((n : ℝ) * d) := by
  have hdr : 0 < (d : ℝ) := Nat.cast_pos.mpr hd
  apply (sq_eq_sq₀ (mul_nonneg hdr.le (Real.sqrt_nonneg _)) (Real.sqrt_nonneg _)).mp
  rw [mul_pow, Real.sq_sqrt (div_nonneg (Nat.cast_nonneg _) hdr.le),
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) hdr.le)]
  field_simp

private lemma full_trace_entropy_le {n d : ℕ} (hd : 0 < d) (hn : d ≤ n)
    (F : Finset (Finset (Fin n))) (hF : F.Nonempty) (hvc : F.vcDim ≤ d) :
    (schedule n d).temperature * Real.log F.card ≤ 320 * Real.sqrt ((n : ℝ) * d) := by
  have hl := log_card_traceRestriction_le F (Finset.univ : Finset (Fin n)) n d hF (by simp) hvc hd hn
  have hre : traceRestriction F Finset.univ = F := by simp [traceRestriction]
  rw [hre] at hl
  have hb := full_entropy_budget hd hn
  calc
    _ ≤ (schedule n d).temperature * ((d : ℝ) * (1 + Real.log ((n : ℝ) / d))) :=
      mul_le_mul_of_nonneg_left hl (schedule_temperature_pos hd (hd.trans_le hn)).le
    _ = (d : ℝ) * ((schedule n d).temperature * (1 + Real.log ((n : ℝ) / d))) := by ring
    _ ≤ (d : ℝ) * (320 * Real.sqrt ((n : ℝ) / d)) :=
      mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)
    _ = _ := by rw [← entropy_scale (n := n) hd]; ring

private lemma restriction_trace_entropy_le {n d : ℕ} (hd : 0 < d)
    (F : Finset (Finset (Fin n))) (hF : F.Nonempty) (hvc : F.vcDim ≤ d) :
    (∑ k : SampleSubset (Fin n) (schedule n d),
      restrictionCoeff (schedule n d) k *
        Real.log (Fintype.card ↥(traceRestriction F k.2.val))) ≤
      81 * Real.sqrt ((n : ℝ) * d) := by
  let σ := schedule n d
  let S (j : Fin σ.levels) := {M : Finset (Fin n) // M.card = σ.size j}
  let B (j : Fin σ.levels) := (d : ℝ) * (1 + 4 * (j.val : ℝ))
  have hwithin (j : Fin σ.levels) (M : S j) :
      Real.log (Fintype.card ↥(traceRestriction F M.val)) ≤ B j := by
    have hsize : σ.size j = d * 4 ^ j.val := rfl
    have hpow : 1 ≤ (4 : ℕ) ^ j.val := Nat.one_le_pow _ _ (by decide)
    have hle : d ≤ σ.size j := by rw [hsize]; exact Nat.le_mul_of_pos_right d hpow
    have h := log_card_traceRestriction_le F M.val (σ.size j) d hF M.property.le hvc hd hle
    rw [Fintype.card_coe]
    apply h.trans
    have hratio : ((σ.size j : ℕ) : ℝ) / d = (4 : ℝ) ^ j.val := by
      rw [hsize, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr hd.ne')
    rw [hratio, Real.log_pow]
    have hlog4 : Real.log 4 ≤ 4 := Real.log_le_self (by norm_num)
    dsimp [B]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    have hm := mul_le_mul_of_nonneg_left hlog4 (Nat.cast_nonneg (α := ℝ) j.val)
    exact add_le_add le_rfl (by nlinarith only [hm])
  have hfiber (j : Fin σ.levels) :
      (∑ M : S j, restrictionCoeff σ ⟨j, M⟩ *
        Real.log (Fintype.card ↥(traceRestriction F M.val))) ≤ σ.coeff j * B j := by
    let c := σ.coeff j / (Fintype.card (S j) : ℝ)
    have hcoef : 0 ≤ c := div_nonneg (schedule_coeff_nonneg n d j) (Nat.cast_nonneg _)
    calc
      _ ≤ ∑ _ : S j, c * B j :=
        Finset.sum_le_sum (fun M _ => mul_le_mul_of_nonneg_left (hwithin j M) hcoef)
      _ ≤ _ := by
        by_cases hne : Fintype.card (S j) = 0
        · simp [hne]
          exact mul_nonneg (schedule_coeff_nonneg n d j) (by dsimp [B]; positivity)
        · simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, c]
          rw [← mul_assoc, mul_comm _ (σ.coeff j / (Fintype.card (S j) : ℝ)),
            div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr hne)]
  change (∑ k : (j : Fin σ.levels) × S j,
    restrictionCoeff σ k * Real.log (Fintype.card ↥(traceRestriction F k.2.val))) ≤ _
  rw [Fintype.sum_sigma]
  calc
    _ ≤ ∑ j : Fin σ.levels, σ.coeff j * B j := Finset.sum_le_sum fun j _ => hfiber j
    _ = (d : ℝ) * ∑ j : Fin σ.levels,
        (temperatureAt n d j.val - temperatureAt n d (j.val + 1)) * (1 + 4 * (j.val : ℝ)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      change (temperatureAt n d j.val - temperatureAt n d (j.val + 1)) * ((d : ℝ) * _) = _
      ring
    _ ≤ (d : ℝ) * (81 * Real.sqrt ((n : ℝ) / d)) := by
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      let f (j : ℕ) := (temperatureAt n d j - temperatureAt n d (j + 1)) * (1 + 4 * (j : ℝ))
      change (∑ j : Fin σ.levels, f j.val) ≤ _
      rw [Fin.sum_univ_eq_sum_range f]
      exact entropy_sum_le n d σ.levels
    _ = _ := by rw [← entropy_scale (n := n) hd]; ring

set_option maxHeartbeats 800000 in
/-- The empirical mistake-count bound for the finite trace law of the actual learner.
The comparator can be the trace of any hypothesis in the class. -/
theorem learnedTraceMass_empirical_le {H X : Type*} [Nonempty H] {n d : ℕ}
    (hd : 0 < d) (hn : d ≤ n) (predict : H → X → Bool) (hvc : HasVCDimensionAtMost predict d)
    (x : Fin n → X) (y : Fin n → Bool) (v : TraceSpace predict x) :
    expected (learnedTraceMass (schedule n d) predict x y)
        (fun u => mistakeCount y (fun _ => 1) u.val) ≤
      mistakeCount y (fun _ => 1) v.val + 583 * Real.sqrt ((n : ℝ) * d) := by
  classical
  let σ := schedule n d
  let F := sampleFamily predict x
  let emp (u : TraceSpace predict x) := mistakeCount y (fun _ => 1) u.val
  let R := Real.sqrt ((n : ℝ) * d)
  let dev := maxWeightDeviation F ⟨v.val, v.property⟩ y
  let obj (w : Fin n → unitInterval) (u : TraceSpace predict x) := traceLaw σ predict x y (weightDraw w) u
  have hτ := schedule_temperature_pos hd (hd.trans_le hn)
  have hc := schedule_coeff_nonneg n d
  have hF : F.Nonempty := ⟨v.val, v.property⟩
  have hvcF : F.vcDim ≤ d := sampleFamily_vcDim_le hvc x
  have hfull : σ.temperature * Real.log (Fintype.card (TraceSpace predict x)) ≤ 320 * R := by
    rw [Fintype.card_coe]
    exact full_trace_entropy_le hd hn F hF hvcF
  have hres : (∑ k : SampleSubset (Fin n) σ, restrictionCoeff σ k *
        Real.log (Fintype.card ↥(traceRestriction F k.2.val))) ≤ 81 * R :=
    restriction_trace_entropy_le hd F hF hvcF
  have hpoint (w : Fin n → unitInterval) : expected (obj w) emp ≤ emp v + 401 * R + 2 * dev w := by
    let loss (u : TraceSpace predict x) := mistakeCount y (weightDraw w) u.val
    have hdiff (u : TraceSpace predict x) : |loss u - emp u| ≤ dev w :=
      Finset.le_sup' (fun t => |mistakeCount y (weightDraw w) t -
        mistakeCount y (fun _ => 1) t|) u.property
    have h := empirical_le_comparator (loss := loss) (empirical := emp)
      (τ := σ.temperature) (coeff := restrictionCoeff σ) (restriction := restrictTrace predict x σ)
      (p := obj w) (slack := dev w) (traceLaw_isLaw σ predict x y (weightDraw w)) hτ.le
      (fun k => div_nonneg (hc k.1) (Nat.cast_nonneg _))
      (optimizer_min loss σ.temperature (restrictionCoeff σ) (restrictTrace predict x σ)) hdiff v
    linarith only [h, hfull, hres]
  have hI (u : TraceSpace predict x) : Integrable (fun w => obj w u * emp u) (weightMeasure (Fin n)) :=
    (integrable_traceLaw hτ hc predict x y u).mul_const _
  have hdev : Integrable dev (weightMeasure (Fin n)) := integrable_maxWeightDeviation F hF y
  have hIE : Integrable (fun w => expected (obj w) emp) (weightMeasure (Fin n)) :=
    integrable_finsetSum _ (fun u _ => hI u)
  have hE : expected (learnedTraceMass σ predict x y) emp =
      ∫ w, expected (obj w) emp ∂weightMeasure (Fin n) := by
    unfold expected learnedTraceMass
    rw [integral_finsetSum _ (fun u _ => hI u)]
    simp_rw [integral_mul_const]
    rfl
  have hcalc := integral_mono hIE ((integrable_const (emp v + 401 * R)).add (hdev.const_mul 2)) hpoint
  rw [← hE, integral_add' (integrable_const _) (hdev.const_mul 2), integral_const_mul] at hcalc
  have : Nonempty (Fin n) := ⟨⟨0, hd.trans_le hn⟩⟩
  have hpert : (∫ w, dev w ∂weightMeasure (Fin n)) ≤ 91 * R := by
    simpa only [R, Fintype.card_fin] using integral_maxWeightDeviation_le F hF d hd hvcF y
  have hconst : (∫ _ : Fin n → unitInterval, emp v + 401 * R ∂weightMeasure (Fin n)) =
      emp v + 401 * R := by simp
  rw [hconst] at hcalc
  change expected (learnedTraceMass σ predict x y) emp ≤ emp v + 583 * R
  linarith only [hcalc, hpert]

/-- The empirical fraction of classification mistakes made by a hypothesis. -/
noncomputable def empiricalError {H X : Type*} {n : ℕ} (predict : H → X → Bool)
    (z : Fin n → X × Bool) (h : H) : ℝ :=
  mistakeCount (fun i => (z i).2) (fun _ => 1) (sampleTrace predict (fun i => (z i).1) h) / n

/-- On every fixed sample, the actual proper learner's expected empirical error is within
`583 * √(d / n)` of every comparator in the class. The expectation is over its finite
support of actual hypothesis names. -/
theorem traceReadoutLearner_empirical_le {H X : Type*} [Nonempty H] {n d : ℕ}
    (hd : 0 < d) (hn : d ≤ n) (predict : H → X → Bool) (hvc : HasVCDimensionAtMost predict d)
    (z : Fin n → X × Bool)
    (represent : TraceSpace predict (fun i => (z i).1) → H)
    (hrep : ∀ v, sampleTrace predict (fun i => (z i).1) (represent v) = v.val) (h : H) :
    (∑' t : H, (traceReadoutLearner hd hn predict z represent t).toReal * empiricalError predict z t) ≤
      empiricalError predict z h + 583 * Real.sqrt ((d : ℝ) / n) := by
  classical
  let x := fun i => (z i).1
  let y := fun i => (z i).2
  let q := traceReadoutLearner hd hn predict z represent
  let law := learnedTraceMass (schedule n d) predict x y
  let e : TraceSpace predict x ↪ H := ⟨represent, fun a b hab => Subtype.ext
    ((hrep a).symm.trans ((congrArg (sampleTrace predict x) hab).trans (hrep b)))⟩
  let emp (u : TraceSpace predict x) := mistakeCount y (fun _ => 1) u.val
  have hp : IsLaw law := learnedTraceMass_isLaw (schedule_temperature_pos hd (hd.trans_le hn))
    (schedule_coeff_nonneg n d) predict x y
  have hnorm : ∑ v, ENNReal.ofReal (law v) = 1 := by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ => hp.1 v), hp.2, ENNReal.ofReal_one]
  let p := PMF.ofFintype (fun v => ENNReal.ofReal (law v)) hnorm
  have hq : q = p.map e := rfl
  have hzero (t : H) (ht : t ∉ (Finset.univ : Finset (TraceSpace predict x)).map e) : q t = 0 := by
    have hne (u : TraceSpace predict x) : t ≠ e u := by
      intro heq
      exact ht (Finset.mem_map.mpr ⟨u, Finset.mem_univ u, heq.symm⟩)
    rw [hq, PMF.map_apply]
    simp [hne]
  have hmass (u : TraceSpace predict x) : (q (e u)).toReal = law u := by
    rw [hq, PMF.map_apply, tsum_fintype]
    simp only [e.injective.eq_iff]
    rw [Finset.sum_eq_single u]
    · simp [p, ENNReal.toReal_ofReal (hp.1 u)]
    · intro v hv hne
      simp [Ne.symm hne]
    · simp
  have hval (u : TraceSpace predict x) : empiricalError predict z (e u) = emp u / n := by
    unfold empiricalError
    rw [show sampleTrace predict x (e u) = u.val from hrep u]
  have he : (∑' t : H, (q t).toReal * empiricalError predict z t) = expected law emp / n := by
    rw [tsum_eq_sum (s := Finset.univ.map e) (fun t ht => by simp [hzero t ht]), Finset.sum_map]
    simp_rw [hmass, hval, ← mul_div_assoc, div_eq_mul_inv, ← Finset.sum_mul]
    rfl
  have hnpos : 0 < (n : ℝ) := Nat.cast_pos.mpr (hd.trans_le hn)
  have hdnon : 0 ≤ (d : ℝ) := Nat.cast_nonneg _
  have hscale : Real.sqrt ((n : ℝ) * d) / n = Real.sqrt ((d : ℝ) / n) := by
    apply (sq_eq_sq₀ (div_nonneg (Real.sqrt_nonneg _) hnpos.le) (Real.sqrt_nonneg _)).mp
    rw [div_pow, Real.sq_sqrt (mul_nonneg hnpos.le hdnon), Real.sq_sqrt (div_nonneg hdnon hnpos.le)]
    field_simp
  let v : TraceSpace predict x := ⟨sampleTrace predict x h, sampleTrace_mem predict x h⟩
  have hb := div_le_div_of_nonneg_right (learnedTraceMass_empirical_le hd hn predict hvc x y v) hnpos.le
  rw [add_div, mul_div_assoc, hscale] at hb
  change (∑' t : H, (q t).toReal * empiricalError predict z t) ≤ _
  rw [he]
  exact hb

/-- The same empirical bound for globally ordered representatives. -/
theorem properLearner_empirical_le {H X : Type*} [Nonempty H] [TraceOrder H] {n d : ℕ}
    (hd : 0 < d) (hn : d ≤ n) (predict : H → X → Bool) (hvc : HasVCDimensionAtMost predict d)
    (z : Fin n → X × Bool) (h : H) :
    (∑' t : H, (properLearner hd hn predict z t).toReal * empiricalError predict z t) ≤
      empiricalError predict z h + 583 * Real.sqrt ((d : ℝ) / n) :=
  traceReadoutLearner_empirical_le hd hn predict hvc z
    (canonicalRep predict (fun i => (z i).1)) (canonicalRep_trace predict _) h

end AgnosticVC
end

-- ===== from sc/lean/Conjectures/AgnosticVC/EmpiricalInfimum.lean =====
section
namespace AgnosticVC

open scoped BigOperators

/-- The empirical error is the average binary classification loss on the labeled sample. -/
theorem empiricalError_eq_zeroOne {H X : Type*} {n : ℕ} (predict : H → X → Bool)
    (z : Fin n → X × Bool) (h : H) :
    empiricalError predict z h =
      (∑ i, if predict h (z i).1 = (z i).2 then (0 : ℝ) else 1) / n := by
  unfold empiricalError mistakeCount
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  have hb : decide (i ∈ sampleTrace predict (fun j => (z j).1) h) = predict h (z i).1 := by
    cases hh : predict h (z i).1 <;> simp [hh]
  rw [hb]

/-- The expected empirical error of the actual proper learner, compared with the infimum
of empirical errors in the hypothesis class. -/
theorem properLearner_empirical_le_iInf {H X : Type*} [Nonempty H] [TraceOrder H] {n d : ℕ}
    (hd : 0 < d) (hn : d ≤ n) (predict : H → X → Bool) (hvc : HasVCDimensionAtMost predict d)
    (z : Fin n → X × Bool) :
    (∑' t : H, (properLearner hd hn predict z t).toReal * empiricalError predict z t) ≤
      (⨅ h : H, empiricalError predict z h) + 583 * Real.sqrt ((d : ℝ) / n) := by
  apply sub_le_iff_le_add.mp
  apply le_ciInf
  intro h
  exact sub_le_iff_le_add.mpr (properLearner_empirical_le hd hn predict hvc z h)

end AgnosticVC
end

-- ===== from sc/lean/Conjectures/SteinkeZakynthinou/Statement.lean =====
section
/-!
The proper real-threshold case of Steinke and Zakynthinou, COLT 2020,
Conjecture 6 and §3. Information is measured in nats.
-/

open MeasureTheory

open scoped BigOperators

namespace SteinkeZakynthinou

abbrev Observation := ℝ × Bool
abbrev Sample (n : ℕ) := Fin n → Observation
abbrev Pool (n : ℕ) := Fin n → Bool → Observation
abbrev Selector (n : ℕ) := Fin n → Bool

def select {n : ℕ} (pool : Pool n) (s : Selector n) : Sample n :=
  fun i => pool i (s i)

noncomputable def totalLoss {n : ℕ} (z : Sample n) (t : ℝ) : ℝ :=
  ∑ i, if (decide (t ≤ (z i).1) : Bool) = (z i).2 then 0 else 1

noncomputable def empiricalLoss {n : ℕ} (z : Sample n) (t : ℝ) : ℝ :=
  totalLoss z t / n

/-- A finite-support randomized real-threshold learner. The indices of
its random outcomes form a fixed finite set. Several indices may produce
the same threshold, and every returned parameter is a finite real. -/
structure Learner (n : ℕ) where
  outcomes : ℕ
  threshold : Sample n → Fin outcomes → ℝ
  weight : Sample n → Fin outcomes → ℝ
  weight_nonneg : ∀ z i, 0 ≤ weight z i
  weight_sum : ∀ z, ∑ i, weight z i = 1
  measurable_threshold : ∀ i, Measurable (fun z => threshold z i)
  measurable_weight : ∀ i, Measurable (fun z => weight z i)

namespace Learner

variable {n : ℕ}

noncomputable def expectedLoss (a : Learner n) (z : Sample n) : ℝ :=
  ∑ i, a.weight z i * empiricalLoss z (a.threshold z i)

/-- The total mass at a parameter, combining all indices returning it. -/
noncomputable def mass (a : Learner n) (z : Sample n) (t : ℝ) : ℝ :=
  ∑ i, if a.threshold z i = t then a.weight z i else 0

noncomputable def selectorMean (f : Selector n → ℝ) : ℝ :=
  (∑ s, f s) / Fintype.card (Selector n)

/-- Mutual information at a fixed pool. The denominator is the output
mass averaged over all independent fair selections of the pool. The sum
over outcome indices equals the sum over distinct returned thresholds
because the likelihood ratio is constant across indices with the same
threshold. -/
noncomputable def poolInformation (a : Learner n) (pool : Pool n) : ℝ :=
  selectorMean fun s =>
    ∑ i,
      let z := select pool s
      let t := a.threshold z i
      a.weight z i * Real.log (a.mass z t / selectorMean (fun v => a.mass (select pool v) t))

/-- Original CMI, with all 2n pool entries independently drawn from D. -/
noncomputable def cmi (a : Learner n) (D : Measure Observation) : ℝ :=
  ∫ pool, a.poolInformation pool ∂(Measure.pi fun _ : Fin n => Measure.pi fun _ : Bool => D)

end Learner

/-- One constant serves every positive sample size, every distribution,
and every fixed sample. The loss inequality is stated for every
comparator, equivalently for the infimum over real thresholds. -/
def ProperThresholdProblem : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → ∃ a : Learner n,
    (∀ D : Measure Observation, IsProbabilityMeasure D →
      Integrable a.poolInformation
        (Measure.pi fun _ : Fin n => Measure.pi fun _ : Bool => D) ∧ a.cmi D ≤ C) ∧
    ∀ (z : Sample n) (t : ℝ),
      a.expectedLoss z ≤ empiricalLoss z t + C / Real.sqrt n

end SteinkeZakynthinou
end

-- ===== from sc/lean/Conjectures/SteinkeZakynthinou/Information.lean =====
section
/-! Finite relative entropy estimates used for the paired selector. -/


open scoped BigOperators

namespace SteinkeZakynthinou

noncomputable def relativeTerm (p q : ℝ) : ℝ :=
  q * InformationTheory.klFun (p / q)

theorem relativeTerm_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 ≤ relativeTerm p q :=
  mul_nonneg hq (InformationTheory.klFun_nonneg (div_nonneg hp hq))

theorem relativeTerm_eq {p q : ℝ} (h : q = 0 → p = 0) :
    relativeTerm p q = p * Real.log (p / q) + q - p := by
  by_cases hq : q = 0
  · simp [hq, h hq, relativeTerm]
  · rw [relativeTerm, InformationTheory.klFun_apply]
    field_simp

theorem relativeTerm_scale (a p q : ℝ) :
    relativeTerm (a * p) (a * q) = a * relativeTerm p q := by
  by_cases ha : a = 0
  · simp [ha, relativeTerm]
  · unfold relativeTerm
    rw [mul_div_mul_left _ _ ha, mul_assoc]

/-- Scalar log-sum inequality in homogeneous form, including zero masses. -/
theorem relativeTerm_add_le {p q r s : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hpq : q = 0 → p = 0) (hrs : s = 0 → r = 0) :
    relativeTerm (p + r) (q + s) ≤ relativeTerm p q + relativeTerm r s := by
  rcases hq.eq_or_lt with hq | hq
  · simp [← hq, hpq hq.symm, relativeTerm]
  rcases hs.eq_or_lt with hs | hs
  · simp [← hs, hrs hs.symm, relativeTerm]
  have ht : 0 < q + s := add_pos hq hs
  have hab : q / (q + s) + s / (q + s) = 1 := by
    rw [← add_div, div_self ht.ne']
  have hv := InformationTheory.convexOn_klFun.2
    (show p / q ∈ Set.Ici (0 : ℝ) by exact div_nonneg hp hq.le)
    (show r / s ∈ Set.Ici (0 : ℝ) by exact div_nonneg hr hs.le)
    (div_nonneg hq.le ht.le) (div_nonneg hs.le ht.le) hab
  simp only [smul_eq_mul] at hv
  have he : q / (q + s) * (p / q) + s / (q + s) * (r / s) =
      (p + r) / (q + s) := by
    field_simp
  rw [he] at hv
  have hw := mul_le_mul_of_nonneg_left hv ht.le
  unfold relativeTerm
  convert hw using 1
  all_goals try (with_reducible_and_instances rfl)
  rw [mul_add]
  congr 1
  · rw [← mul_assoc, mul_comm (q + s) (q / (q+s)), div_mul_cancel₀ _ ht.ne']
  · rw [← mul_assoc, mul_comm (q + s) (s / (q+s)), div_mul_cancel₀ _ ht.ne']

theorem relativeTerm_sum_le {α : Type*} (u : Finset α) (p q : α → ℝ)
    (hp : ∀ i ∈ u, 0 ≤ p i) (hq : ∀ i ∈ u, 0 ≤ q i)
    (h : ∀ i ∈ u, q i = 0 → p i = 0) :
    relativeTerm (∑ i ∈ u, p i) (∑ i ∈ u, q i) ≤
      ∑ i ∈ u, relativeTerm (p i) (q i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp [relativeTerm]
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sum_insert ha]
    have hi := Finset.mem_insert_self a u
    have hu {i : α} (hi : i ∈ u) : i ∈ insert a u := Finset.mem_insert_of_mem hi
    have hqu : 0 ≤ ∑ i ∈ u, q i := Finset.sum_nonneg fun i hi => hq i (hu hi)
    have hpu : 0 ≤ ∑ i ∈ u, p i := Finset.sum_nonneg fun i hi => hp i (hu hi)
    have hz (he : ∑ i ∈ u, q i = 0) : ∑ i ∈ u, p i = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      exact h i (hu hi) ((Finset.sum_eq_zero_iff_of_nonneg
        (fun j hj => hq j (hu hj))).mp he i hi)
    exact (relativeTerm_add_le (hp a hi) (hq a hi) hpu hqu (h a hi) hz).trans
      (add_le_add_right (ih (fun i hi => hp i (hu hi)) (fun i hi => hq i (hu hi))
        (fun i hi => h i (hu hi))) _)

/-- A single output's contribution to the equal-mixture Jensen–Shannon divergence. -/
noncomputable def jsTerm (p q : ℝ) : ℝ :=
  (relativeTerm p ((p + q) / 2) + relativeTerm q ((p + q) / 2)) / 2

theorem jsTerm_nonneg {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    0 ≤ jsTerm p q :=
  div_nonneg (add_nonneg (relativeTerm_nonneg hp (by positivity))
    (relativeTerm_nonneg hq (by positivity))) (by norm_num)

theorem jsTerm_eq {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    jsTerm p q = (p * Real.log (p / ((p + q) / 2)) +
      q * Real.log (q / ((p + q) / 2))) / 2 := by
  rw [jsTerm, relativeTerm_eq (by intro h; linarith), relativeTerm_eq (by intro h; linarith)]
  ring

theorem jsTerm_zero_right {p : ℝ} (hp : 0 ≤ p) :
    jsTerm p 0 = p * Real.log 2 / 2 := by
  rcases hp.eq_or_lt with hp | hp
  · simp [← hp, jsTerm, relativeTerm]
  rw [jsTerm_eq hp.le le_rfl, add_zero, zero_mul, add_zero]
  have he : p / (p / 2) = 2 := by field_simp
  rw [he]

theorem jsTerm_comm (p q : ℝ) : jsTerm p q = jsTerm q p := by
  unfold jsTerm
  rw [add_comm p q, add_comm (relativeTerm p _)]

/-- The shared-support contribution is quadratic in the log likelihood ratio. -/
theorem jsTerm_le_log_sq {p q : ℝ} (hp : 0 < p) (hq : 0 < q) :
    jsTerm p q ≤ (p + q) * (Real.log p - Real.log q) ^ 2 / 2 := by
  let m := (p + q) / 2
  have hm : 0 < m := by dsimp [m]; positivity
  have h₁ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hp hm)) hp.le
  have h₂ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos hq hm)) hq.le
  have halg : (p * (p / m - 1) + q * (q / m - 1)) / 2 = (p - q)^2 / (2 * (p + q)) := by
    dsimp [m]
    field_simp
    ring
  have h : |p - q| ≤ (p + q) * |Real.log p - Real.log q| := by
    clear h₁ h₂ halg hm m
    wlog hpq : q ≤ p
    · simpa only [abs_sub_comm, add_comm] using this hq hp (le_of_not_ge hpq)
    have hl : 0 ≤ Real.log p - Real.log q :=
      sub_nonneg.mpr (Real.log_le_log hq hpq)
    rw [abs_of_nonneg (sub_nonneg.mpr hpq), abs_of_nonneg hl]
    have hh := Real.log_le_sub_one_of_pos (div_pos hq hp)
    rw [Real.log_div hq.ne' hp.ne'] at hh
    have hh' := mul_le_mul_of_nonneg_left hh hp.le
    rw [mul_sub p (q / p) 1, ← mul_div_assoc, mul_div_cancel_left₀ _ hp.ne', mul_one] at hh'
    calc
      _ ≤ p * (Real.log p - Real.log q) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hl
  have hs : (p - q)^2 ≤ ((p + q) * |Real.log p - Real.log q|)^2 := by
    rw [← sq_abs (p - q)]
    exact pow_le_pow_left₀ (abs_nonneg _) h _
  rw [mul_pow, sq_abs] at hs
  calc
    _ ≤ (p * (p / m - 1) + q * (q / m - 1)) / 2 := by
      rw [jsTerm_eq hp.le hq.le]
      exact div_le_div_of_nonneg_right (add_le_add h₁ h₂) (by norm_num)
    _ = _ := halg
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity : 0 < 2 * (p + q))]
      convert hs using 1
      all_goals try (with_reducible_and_instances rfl)
      ring

end SteinkeZakynthinou

namespace SteinkeZakynthinou

noncomputable def entropyTerm (p : ℝ) : ℝ := p * Real.log p

theorem jsTerm_entropy {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    jsTerm p q = (entropyTerm p + entropyTerm q) / 2 - entropyTerm ((p + q) / 2) := by
  rcases (add_nonneg hp hq).eq_or_lt with he | he
  · have hp0 : p = 0 := by linarith
    have hq0 : q = 0 := by linarith
    simp [hp0, hq0, jsTerm, relativeTerm, entropyTerm]
  have hmid : 0 < (p + q) / 2 := by positivity
  have hlog (x : ℝ) :
      x * Real.log (x / ((p + q) / 2)) =
        entropyTerm x - x * Real.log ((p + q) / 2) := by
    by_cases hz : x = 0
    · simp [hz, entropyTerm]
    rw [entropyTerm, Real.log_div hz hmid.ne', mul_sub]
  rw [jsTerm_eq hp hq, hlog, hlog]
  unfold entropyTerm
  ring

theorem jsTerm_sum_le {α : Type*} (u : Finset α) (p q : α → ℝ)
    (hp : ∀ i ∈ u, 0 ≤ p i) (hq : ∀ i ∈ u, 0 ≤ q i) :
    jsTerm (∑ i ∈ u, p i) (∑ i ∈ u, q i) ≤ ∑ i ∈ u, jsTerm (p i) (q i) := by
  let m := fun i => (p i + q i) / 2
  have hm : ∀ i ∈ u, 0 ≤ m i := by intro i hi; dsimp [m]; linarith [hp i hi, hq i hi]
  have he : (∑ i ∈ u, p i + ∑ i ∈ u, q i) / 2 = ∑ i ∈ u, m i := by
    rw [← Finset.sum_add_distrib, Finset.sum_div]
  have h₁ := relativeTerm_sum_le u p m hp hm (fun i hi h => by
    dsimp [m] at h; linarith [hp i hi, hq i hi])
  have h₂ := relativeTerm_sum_le u q m hq hm (fun i hi h => by
    dsimp [m] at h; linarith [hp i hi, hq i hi])
  unfold jsTerm
  rw [he]
  calc
    _ ≤ ((∑ i ∈ u, relativeTerm (p i) (m i)) + ∑ i ∈ u, relativeTerm (q i) (m i)) / 2 :=
      div_le_div_of_nonneg_right (add_le_add h₁ h₂) (by norm_num : (0 : ℝ) ≤ 2)
    _ = _ := by rw [← Finset.sum_add_distrib, Finset.sum_div]

theorem jsTerm_scale (a p q : ℝ) :
    jsTerm (a * p) (a * q) = a * jsTerm p q := by
  unfold jsTerm
  rw [← mul_add, mul_div_assoc, relativeTerm_scale, relativeTerm_scale]
  ring

end SteinkeZakynthinou
end

-- ===== from sc/lean/Conjectures/SteinkeZakynthinou/Tensor.lean =====
section
/-! Entropy tensorization for the independent fair selector bits. -/


open scoped BigOperators

namespace SteinkeZakynthinou

open Learner (selectorMean)

def prepend {n : ℕ} (b : Bool) (s : Selector n) : Selector (n + 1) :=
  Fin.cons (α := fun _ => Bool) b s

theorem selectorMean_add {n : ℕ} (f g : Selector n → ℝ) :
    selectorMean (fun s => f s + g s) = selectorMean f + selectorMean g := by
  simp [selectorMean, Finset.sum_add_distrib, add_div]

theorem selectorMean_div {n : ℕ} (f : Selector n → ℝ) (a : ℝ) :
    selectorMean (fun s => f s / a) = selectorMean f / a := by
  unfold selectorMean
  calc
    _ = (∑ s, f s) / a / Fintype.card (Selector n) := by
      rw [← Finset.sum_div]
    _ = _ := by rw [div_div, div_div, mul_comm a]

theorem selectorMean_nonneg {n : ℕ} {f : Selector n → ℝ} (h : ∀ s, 0 ≤ f s) :
    0 ≤ selectorMean f :=
  div_nonneg (Finset.sum_nonneg (fun s _ => h s)) (by positivity)

theorem selectorMean_succ {n : ℕ} (f : Selector (n + 1) → ℝ) :
    selectorMean f =
      (selectorMean (fun s => f (prepend false s)) +
        selectorMean (fun s => f (prepend true s))) / 2 := by
  let e : Selector (n + 1) ≃ Bool × Selector n := (Fin.consEquiv _).symm
  have h := Fintype.sum_equiv e f (fun b => f (prepend b.1 b.2)) (fun x => congrArg f (e.symm_apply_apply x).symm)
  unfold selectorMean
  rw [h, Fintype.sum_prod_type, Fintype.sum_bool, Fintype.card_congr e, Fintype.card_prod]
  simp only [Fintype.card_bool, Nat.cast_mul, Nat.cast_ofNat, ← add_div]
  rw [div_div, mul_comm 2, add_comm]

theorem jsTerm_selectorMean_le {n : ℕ} (f g : Selector n → ℝ)
    (hf : ∀ s, 0 ≤ f s) (hg : ∀ s, 0 ≤ g s) :
    jsTerm (selectorMean f) (selectorMean g) ≤ selectorMean (fun s => jsTerm (f s) (g s)) := by
  unfold selectorMean
  simp only [div_eq_inv_mul]
  rw [jsTerm_scale]
  exact mul_le_mul_of_nonneg_left
    (jsTerm_sum_le Finset.univ f g (fun _ _ => hf _) (fun _ _ => hg _)) (by positivity)

noncomputable def entropyGap {n : ℕ} (f : Selector n → ℝ) : ℝ :=
  selectorMean (fun s => entropyTerm (f s)) - entropyTerm (selectorMean f)

noncomputable def coordinateCharge {n : ℕ} (f : Selector n → ℝ) (i : Fin n) : ℝ :=
  selectorMean fun s => jsTerm (f (Function.update s i false)) (f (Function.update s i true))

theorem average_coordinate_sum {n : ℕ} (f : Fin n → Selector n → ℝ) :
    selectorMean (fun s => ∑ i, f i s) = ∑ i, selectorMean (f i) := by
  simp only [selectorMean, ← Finset.sum_div]
  rw [Finset.sum_comm]

private theorem coordinateCharge_zero {n : ℕ} (f : Selector (n + 1) → ℝ)
    (h : ∀ s, 0 ≤ f s) :
    jsTerm (selectorMean (fun s => f (prepend false s)))
        (selectorMean (fun s => f (prepend true s))) ≤ coordinateCharge f 0 := by
  have h0 : ∀ (b c : Bool) (s : Selector n), Function.update (prepend b s) 0 c =
      prepend c s := by
    intro b c s
    funext i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp [Function.update, prepend]
  rw [coordinateCharge, selectorMean_succ]
  simp only [h0, ← two_mul, mul_div_cancel_left₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact jsTerm_selectorMean_le _ _ (fun s => h _) (fun s => h _)

private theorem coordinateCharge_succ {n : ℕ} (f : Selector (n + 1) → ℝ) (i : Fin n) :
    coordinateCharge f i.succ =
      (coordinateCharge (fun s => f (prepend false s)) i +
        coordinateCharge (fun s => f (prepend true s)) i) / 2 := by
  have hs : ∀ (b c : Bool) (s : Selector n),
      Function.update (prepend b s) i.succ c = prepend b (Function.update s i c) := by
    intro b c s
    funext j
    refine Fin.cases ?_ (fun j => ?_) j
    · simp [Function.update, prepend, Ne.symm (Fin.succ_ne_zero i)]
    · by_cases he : j = i <;> simp [Function.update, prepend, he]
  unfold coordinateCharge
  rw [selectorMean_succ]
  simp only [hs]

theorem entropyGap_le_coordinateCharges {n : ℕ} (f : Selector n → ℝ)
    (h : ∀ s, 0 ≤ f s) : entropyGap f ≤ ∑ i, coordinateCharge f i := by
  induction n with
  | zero => simp [entropyGap, selectorMean]
  | succ n ih =>
    let f₀ := fun s : Selector n => f (prepend false s)
    let f₁ := fun s : Selector n => f (prepend true s)
    have he : entropyGap f = (entropyGap f₀ + entropyGap f₁) / 2 +
        jsTerm (selectorMean f₀) (selectorMean f₁) := by
      unfold entropyGap
      rw [selectorMean_succ, selectorMean_succ (f := f)]
      rw [jsTerm_entropy (selectorMean_nonneg fun s => h _) (selectorMean_nonneg fun s => h _)]
      dsimp [f₀, f₁]
      ring
    rw [he, Fin.sum_univ_succ]
    have h₀ := ih f₀ (fun s => h _)
    have h₁ := ih f₁ (fun s => h _)
    have hj := coordinateCharge_zero f h
    simp only [coordinateCharge_succ]
    rw [← Finset.sum_div, Finset.sum_add_distrib]
    change (entropyGap f₀ + entropyGap f₁) / 2 + jsTerm (selectorMean f₀) (selectorMean f₁) ≤
      coordinateCharge f 0 + ((∑ i, coordinateCharge f₀ i) + ∑ i, coordinateCharge f₁ i) / 2
    change jsTerm (selectorMean f₀) (selectorMean f₁) ≤ coordinateCharge f 0 at hj
    linarith

end SteinkeZakynthinou
end

-- ===== from sc/lean/Conjectures/SteinkeZakynthinou/Channel.lean =====
section
/-! Finite output channels in the fair selector experiment. -/


open scoped BigOperators

namespace SteinkeZakynthinou

open Learner (selectorMean)

theorem selectorMean_const {n : ℕ} (x : ℝ) : selectorMean (n := n) (fun _ => x) = x := by
  have h : (Fintype.card (Selector n) : ℝ) ≠ 0 := by positivity
  simp only [selectorMean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm _ x]
  exact mul_div_cancel_right₀ x h

theorem selectorMean_sum {n : ℕ} {α : Type*} (u : Finset α) (f : Selector n → α → ℝ) :
    selectorMean (fun s => ∑ a ∈ u, f s a) = ∑ a ∈ u, selectorMean (fun s => f s a) := by
  unfold selectorMean
  rw [← Finset.sum_div, Finset.sum_comm]

theorem selectorMean_mul_const {n : ℕ} (f : Selector n → ℝ) (x : ℝ) :
    selectorMean (fun s => f s * x) = selectorMean f * x := by
  unfold selectorMean
  rw [← Finset.sum_mul, mul_div_right_comm]

theorem selectorMean_sub {n : ℕ} (f g : Selector n → ℝ) :
    selectorMean (fun s => f s - g s) = selectorMean f - selectorMean g := by
  unfold selectorMean
  rw [Finset.sum_sub_distrib, sub_div]

theorem selectorMean_mono {n : ℕ} {f g : Selector n → ℝ} (h : ∀ s, f s ≤ g s) :
    selectorMean f ≤ selectorMean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun s _ => h s) (by positivity)

theorem eq_zero_of_selectorMean_eq_zero {n : ℕ} {f : Selector n → ℝ}
    (hf : ∀ s, 0 ≤ f s) (h : selectorMean f = 0) (s : Selector n) : f s = 0 := by
  have hpos : (Fintype.card (Selector n) : ℝ) ≠ 0 := by positivity
  unfold selectorMean at h
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hf i)).mp
    ((div_eq_zero_iff.mp h).resolve_right hpos) s (Finset.mem_univ s)

private theorem relativeTerm_expand {p r : ℝ} (h : r = 0 → p = 0) :
    relativeTerm p r = entropyTerm p - p * Real.log r + r - p := by
  by_cases hp : p = 0
  · simp [hp, entropyTerm, relativeTerm, InformationTheory.klFun_zero]
  have hr : r ≠ 0 := fun he => hp (h he)
  rw [relativeTerm_eq h, entropyTerm, Real.log_div hp hr, mul_sub]

theorem mean_relativeTerm_eq {n : ℕ} (f : Selector n → ℝ) (r : ℝ)
    (h : ∀ s, r = 0 → f s = 0) :
    selectorMean (fun s => relativeTerm (f s) r) =
      entropyGap f + relativeTerm (selectorMean f) r := by
  have hr : r = 0 → selectorMean f = 0 := by
    intro he
    unfold selectorMean
    simp [fun s => h s he]
  rw [relativeTerm_expand hr, entropyGap]
  simp only [relativeTerm_expand (h _), selectorMean_add, selectorMean_sub, selectorMean_const,
    selectorMean_mul_const]
  ring

noncomputable def channelInfo {n : ℕ} {α : Type*} [Fintype α] (p : Selector n → α → ℝ) : ℝ :=
  ∑ a, entropyGap (fun s => p s a)

theorem channelInfo_eq {n : ℕ} {α : Type*} [Fintype α]
    (p : Selector n → α → ℝ) (hp : ∀ s a, 0 ≤ p s a) :
    channelInfo p = selectorMean fun s =>
      ∑ a, relativeTerm (p s a) (selectorMean fun v => p v a) := by
  unfold channelInfo
  rw [selectorMean_sum]
  apply Finset.sum_congr rfl
  intro a _
  have he := mean_relativeTerm_eq (fun s => p s a) (selectorMean fun v => p v a)
    (fun s h => eq_zero_of_selectorMean_eq_zero (fun v => hp v a) h s)
  rw [he]
  have hz (x : ℝ) : relativeTerm x x = 0 := by
    by_cases h : x = 0
    · simp [h, relativeTerm]
    · simp [relativeTerm, div_self h, InformationTheory.klFun_one]
  rw [hz, add_zero]

theorem channelInfo_nonneg {n : ℕ} {α : Type*} [Fintype α]
    (p : Selector n → α → ℝ) (hp : ∀ s a, 0 ≤ p s a) :
    0 ≤ channelInfo p := by
  rw [channelInfo_eq p hp]
  exact selectorMean_nonneg (fun s => Finset.sum_nonneg (fun a _ =>
    relativeTerm_nonneg (hp s a) (selectorMean_nonneg (fun v => hp v a))))

theorem channelInfo_le_reference {n : ℕ} {α : Type*} [Fintype α]
    (p : Selector n → α → ℝ) (hp : ∀ s a, 0 ≤ p s a)
    (r : α → ℝ) (hr : ∀ a, 0 ≤ r a) (hs : ∀ s a, r a = 0 → p s a = 0) :
    channelInfo p ≤ selectorMean (fun s => ∑ a, relativeTerm (p s a) (r a)) := by
  unfold channelInfo
  rw [selectorMean_sum]
  exact Finset.sum_le_sum (fun a _ => by
    rw [mean_relativeTerm_eq _ _ (fun s => hs s a)]
    exact le_add_of_nonneg_right (relativeTerm_nonneg (selectorMean_nonneg (fun s => hp s a)) (hr a)))

theorem channelInfo_le_js {n : ℕ} {α : Type*} [Fintype α]
    (p : Selector n → α → ℝ) (hp : ∀ s a, 0 ≤ p s a) :
    channelInfo p ≤ ∑ i : Fin n, selectorMean (fun s =>
      ∑ a, jsTerm (p (Function.update s i false) a) (p (Function.update s i true) a)) := by
  unfold channelInfo
  simp only [selectorMean_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_le_sum fun a _ =>
    entropyGap_le_coordinateCharges (fun s => p s a) (fun s => hp s a)

noncomputable def pushChannel {n : ℕ} {α β : Type*} [Fintype α] [DecidableEq β]
    (g : α → β) (p : Selector n → α → ℝ) (s : Selector n) (b : β) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a => g a = b), p s a

/-- Conditional data processing, pointwise in the pool. -/
theorem channelInfo_push_le {n : ℕ} {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β]
    (g : α → β) (p : Selector n → α → ℝ) (hp : ∀ s a, 0 ≤ p s a) :
    channelInfo (pushChannel g p) ≤ channelInfo p := by
  have hh : ∀ s b, 0 ≤ pushChannel g p s b := fun s b =>
    Finset.sum_nonneg fun a _ => hp s a
  rw [channelInfo_eq p hp, channelInfo_eq _ hh]
  apply selectorMean_mono
  intro s
  unfold pushChannel
  simp only [selectorMean_sum]
  calc
    _ ≤ ∑ b, ∑ a ∈ Finset.univ.filter (fun a => g a = b),
          relativeTerm (p s a) (selectorMean (fun v => p v a)) :=
      Finset.sum_le_sum (fun b _ =>
        relativeTerm_sum_le _ _ _ (fun a _ => hp s a)
          (fun a _ => selectorMean_nonneg (fun v => hp v a))
          (fun a _ h => eq_zero_of_selectorMean_eq_zero (fun v => hp v a) h s))
    _ = _ := Finset.sum_fiberwise Finset.univ g _

end SteinkeZakynthinou
end

-- ===== from sc/lean/Conjectures/AgnosticVC/Information.lean =====
section
/-! The selector-information inequality for the agnostic VC learner, in nats. -/


open scoped BigOperators

namespace AgnosticVC

open SteinkeZakynthinou
open SteinkeZakynthinou.Learner (selectorMean)

/-- Squared Hellinger distance without the factor of one half. -/
noncomputable def hellingerSq {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ a, (Real.sqrt (p a) - Real.sqrt (q a)) ^ 2

theorem hellingerSq_nonneg {α : Type*} [Fintype α] (p q : α → ℝ) :
    0 ≤ hellingerSq p q :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem hellingerSq_triangle {α : Type*} [Fintype α] (p q r : α → ℝ) :
    hellingerSq p q ≤ 2 * (hellingerSq p r + hellingerSq q r) := by
  unfold hellingerSq
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun a _ => by
    nlinarith [sq_nonneg (Real.sqrt (p a) + Real.sqrt (q a) - 2 * Real.sqrt (r a))]

private theorem weighted_log_le {p m : ℝ} (hp : 0 ≤ p) (hm : 0 < m) :
    p * Real.log (p / m) ≤ p * (p / m - 1) := by
  rcases hp.eq_or_lt with h | h
  · simp [← h]
  exact mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (div_pos h hm)) h.le

/-- The pointwise inequality also covers outputs present on only one side of a deletion. -/
theorem jsTerm_le_sqrt_sub_sq {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) :
    jsTerm p q ≤ (Real.sqrt p - Real.sqrt q)^2 := by
  by_cases h : p + q = 0
  · have hp0 : p = 0 := by linarith
    have hq0 : q = 0 := by linarith
    simp [hp0, hq0, jsTerm_zero_right]
  have hs : 0 < p + q := lt_of_le_of_ne (add_nonneg hp hq) (Ne.symm h)
  have hm : 0 < (p + q) / 2 := by positivity
  have hsquares : (Real.sqrt p + Real.sqrt q)^2 ≤ 2 * (p+q) := by
    nlinarith [Real.sq_sqrt hp, Real.sq_sqrt hq, sq_nonneg (Real.sqrt p - Real.sqrt q)]
  have hdiff : p - q = (Real.sqrt p - Real.sqrt q) * (Real.sqrt p + Real.sqrt q) := by
    nlinarith [Real.sq_sqrt hp, Real.sq_sqrt hq]
  rw [jsTerm_eq hp hq]
  calc
    _ ≤ (p * (p / ((p+q)/2) - 1) + q * (q / ((p+q)/2) - 1)) / 2 :=
      div_le_div_of_nonneg_right (add_le_add (weighted_log_le hp hm) (weighted_log_le hq hm))
        (by norm_num)
    _ = (p - q)^2 / (2*(p+q)) := by field_simp; ring
    _ ≤ _ := by
      rw [div_le_iff₀ (by positivity), hdiff, mul_pow]
      exact mul_le_mul_of_nonneg_left hsquares (sq_nonneg _)

/-- Information in the output channel is controlled by deleting either member
of each row from a common law. Output names are indexed identically in all laws. -/
theorem channelInfo_le_deletionCharges {n : ℕ} {α : Type*} [Fintype α]
    (p : Selector n → α → ℝ) (hp : ∀ s a, 0 ≤ p s a)
    (full : Fin n → Selector n → α → ℝ) :
    channelInfo p ≤ ∑ i : Fin n, selectorMean (fun s =>
      2 * (hellingerSq (p (Function.update s i false)) (full i s) +
        hellingerSq (p (Function.update s i true)) (full i s))) := by
  refine (channelInfo_le_js p hp).trans (Finset.sum_le_sum fun i _ =>
    selectorMean_mono fun s => ?_)
  exact (Finset.sum_le_sum fun a _ => jsTerm_le_sqrt_sub_sq (hp _ a) (hp _ a)).trans
    (hellingerSq_triangle _ _ (full i s))

private theorem selectorMean_update_add {n : ℕ} (f : Selector n → ℝ) (i : Fin n) :
    selectorMean (fun s => f (Function.update s i false) + f (Function.update s i true)) =
      2 * selectorMean f := by
  let flip (s : Selector n) : Selector n := Function.update s i (!(s i))
  have hf : Function.Involutive flip := by
    intro s
    funext j
    by_cases h : j = i
    · subst j
      simp [flip]
    · simp [flip, Function.update_of_ne h]
  let e : Selector n ≃ Selector n := ⟨flip, flip, hf, hf⟩
  have hmean : selectorMean (fun s => f (flip s)) = selectorMean f := by
    unfold selectorMean
    rw [Fintype.sum_equiv e (fun s => f (flip s)) f (fun _ => rfl)]
  have hsum (s : Selector n) : f (Function.update s i false) + f (Function.update s i true) =
      f s + f (flip s) := by
    cases h : s i with
    | false => simp [flip, h, show Function.update s i false = s by simp [h]]
    | true => simp [flip, h, show Function.update s i true = s by simp [h], add_comm]
  simp_rw [hsum]
  rw [selectorMean_add, hmean, two_mul]

/-- Compare both choices in each row with the law on the same deleted sample. Averaging
over the fair bit then charges the two comparisons to the respective selected samples. -/
theorem channelInfo_le_commonDeletion {n : ℕ} {α : Type*} [Fintype α]
    (p : Selector n → α → ℝ) (hp : ∀ s a, 0 ≤ p s a)
    (deleted : Fin n → Selector n → α → ℝ) (charge : Fin n → Selector n → ℝ)
    (B : ℝ) (hbudget : ∀ s, ∑ i, charge i s ≤ B)
    (hcharge : ∀ i s b, hellingerSq (p (Function.update s i b)) (deleted i s) ≤
      charge i (Function.update s i b)) : channelInfo p ≤ 4 * B := by
  calc
    _ ≤ ∑ i : Fin n, selectorMean (fun s => 2 *
        (charge i (Function.update s i false) + charge i (Function.update s i true))) :=
      (channelInfo_le_deletionCharges p hp deleted).trans
        (Finset.sum_le_sum fun i _ => selectorMean_mono fun s => by
          linarith only [hcharge i s false, hcharge i s true])
    _ = 4 * selectorMean (fun s => ∑ i, charge i s) := by
      rw [average_coordinate_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simp_rw [show ∀ a : ℝ, 2 * a = a * 2 by intro; ring,
        selectorMean_mul_const, selectorMean_update_add]
      ring
    _ ≤ 4 * B := by
      rw [← selectorMean_const (n := n) B]
      exact mul_le_mul_of_nonneg_left (selectorMean_mono hbudget) (by norm_num)

/-- A coarse bound for the case where dimension equals the sample size. -/
theorem channelInfo_le_two_mul_size {n : ℕ} {α : Type*} [Fintype α]
    (p : Selector n → α → ℝ) (hp : ∀ s a, 0 ≤ p s a) (hm : ∀ s, ∑ a, p s a = 1) :
    channelInfo p ≤ 2 * n := by
  refine (channelInfo_le_js p hp).trans ?_
  calc
    _ ≤ ∑ _ : Fin n, (2 : ℝ) := Finset.sum_le_sum fun i _ => by
      rw [← selectorMean_const (n := n) (2 : ℝ)]
      apply selectorMean_mono
      intro s
      let u := Function.update s i false
      let v := Function.update s i true
      calc
        _ ≤ ∑ a, (Real.sqrt (p u a) - Real.sqrt (p v a))^2 :=
          Finset.sum_le_sum fun a _ => jsTerm_le_sqrt_sub_sq (hp u a) (hp v a)
        _ ≤ ∑ a, (p u a + p v a) := Finset.sum_le_sum fun a _ => by
          nlinarith only [Real.sq_sqrt (hp u a), Real.sq_sqrt (hp v a),
            mul_nonneg (Real.sqrt_nonneg (p u a)) (Real.sqrt_nonneg (p v a))]
        _ = 2 := by rw [Finset.sum_add_distrib, hm, hm]; norm_num
    _ = _ := by simp [mul_comm]

end AgnosticVC
end

-- ===== from sc/lean/Conjectures/AgnosticVC/Output.lean =====
section
/-! Encode complete hypothesis names by a common finite alphabet on each supersample. -/


open scoped BigOperators

namespace AgnosticVC

variable {I K H X : Type*} [Fintype I] [Fintype K] [TraceOrder H]

/-- Embed a realized sub-block trace into the full block by the predictions of
its canonical representative on *all* positions. -/
noncomputable def extendTrace (predict : H → X → Bool) (x : I → X) (e : K → I)
    (v : TraceSpace predict (x ∘ e)) : TraceSpace predict x :=
  ⟨sampleTrace predict x (canonicalRep predict (x ∘ e) v), sampleTrace_mem ..⟩

theorem canonicalRep_extendTrace (predict : H → X → Bool) (x : I → X) (e : K → I)
    (v : TraceSpace predict (x ∘ e)) :
    canonicalRep predict x (extendTrace predict x e v) = canonicalRep predict (x ∘ e) v :=
  canonicalRep_refinement predict x e v

theorem extendTrace_injective (predict : H → X → Bool) (x : I → X) (e : K → I) :
    Function.Injective (extendTrace predict x e) := by
  intro v w he
  apply canonicalRep_injective predict (x ∘ e)
  simpa only [canonicalRep_extendTrace] using congrArg (canonicalRep predict x) he

/-- The exact PMF on returned hypothesis names evaluated at a full-block representative. -/
theorem properLearner_mass [Nonempty H] {n d : ℕ} (hd : 0 < d) (hn : d ≤ n)
    (predict : H → X → Bool) (x : I → X) (e : Fin n → I) (y : Fin n → Bool)
    (v : TraceSpace predict x) :
    (properLearner hd hn predict (fun i => (x (e i), y i)) (canonicalRep predict x v)).toReal =
      marginal (extendTrace predict x e) (learnedTraceMass (schedule n d) predict (x ∘ e) y) v := by
  classical
  let p := learnedTraceMass (schedule n d) predict (x ∘ e) y
  have hp : IsLaw p := learnedTraceMass_isLaw
    (schedule_temperature_pos hd (hd.trans_le hn)) (schedule_coeff_nonneg n d) predict _ _
  have he (w : TraceSpace predict (x ∘ e)) :
      canonicalRep predict x v = canonicalRep predict (x ∘ e) w ↔ extendTrace predict x e w = v := by
    rw [← canonicalRep_extendTrace predict x e w, (canonicalRep_injective predict x).eq_iff, eq_comm]
  unfold properLearner traceReadoutLearner
  rw [PMF.map_apply, tsum_fintype]
  change (∑ w, if canonicalRep predict x v = canonicalRep predict (x ∘ e) w
    then ENNReal.ofReal (p w) else 0).toReal = marginal _ p v
  simp_rw [he]
  rw [← Finset.sum_filter, ← ENNReal.ofReal_sum_of_nonneg (fun w _ => hp.1 w),
      ENNReal.toReal_ofReal (Finset.sum_nonneg (fun w _ => hp.1 w))]
  simp only [marginal, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : extendTrace predict x e a = v <;> simp [ha]

/-- The carrier for the fixed-pool information sum contains every possible output name. -/
theorem properLearner_supported [Nonempty H] {n d : ℕ} (hd : 0 < d) (hn : d ≤ n)
    (predict : H → X → Bool) (x : I → X) (e : Fin n → I) (y : Fin n → Bool) {h : H}
    (hh : h ∈ (properLearner hd hn predict (fun i => (x (e i), y i))).support) :
    ∃ v : TraceSpace predict x, canonicalRep predict x v = h := by
  classical
  unfold properLearner traceReadoutLearner at hh
  obtain ⟨v, _, hv⟩ := (PMF.mem_support_map_iff _ _ _).mp hh
  exact ⟨extendTrace predict x e v, (canonicalRep_extendTrace predict x e v).trans hv⟩

abbrev Pool (n : ℕ) (X : Type*) := (Fin n × Bool) → X × Bool

/-- At a fixed pool, every output hypothesis is encoded by its complete prediction
trace there. Global coherence of the representative makes this encoding injective. -/
noncomputable def outputChannel [Nonempty H] {n d : ℕ} (_hd : 0 < d) (_hn : d ≤ n)
    (predict : H → X → Bool) (z : Pool n X) (s : Fin n → Bool) :
    TraceSpace predict (fun i => (z i).1) → ℝ :=
  marginal (extendTrace predict (fun i => (z i).1) (fun i => (i,s i)))
    (learnedTraceMass (schedule n d) predict (fun i => (z (i,s i)).1) (fun i => (z (i,s i)).2))

theorem outputChannel_isLaw [Nonempty H] {n d : ℕ} (hd : 0 < d) (hn : d ≤ n)
    (predict : H → X → Bool) (z : Pool n X) (s : Fin n → Bool) :
    IsLaw (outputChannel hd hn predict z s) := by
  exact (learnedTraceMass_isLaw (schedule_temperature_pos hd (hd.trans_le hn))
    (schedule_coeff_nonneg n d) predict _ _).marginal _

/-- Mutual information of the full returned hypothesis and the fair selector
conditioned on this pool. The carrier consists of distinct actual output names. -/
noncomputable def poolInformation [Nonempty H] {n d : ℕ} (hd : 0 < d) (hn : d ≤ n)
    (predict : H → X → Bool) (z : Pool n X) : ℝ :=
  SteinkeZakynthinou.channelInfo (outputChannel hd hn predict z)

theorem poolInformation_eq_original [Nonempty H] {n d : ℕ} (hd : 0 < d) (hn : d ≤ n)
    (predict : H → X → Bool) (z : Pool n X) :
    poolInformation hd hn predict z =
      SteinkeZakynthinou.Learner.selectorMean fun s =>
        ∑ v : TraceSpace predict (fun i => (z i).1),
          let mass (s' : Fin n → Bool) := (properLearner hd hn predict
            (fun i => z (i,s' i)) (canonicalRep predict (fun i => (z i).1) v)).toReal
          SteinkeZakynthinou.relativeTerm (mass s) (SteinkeZakynthinou.Learner.selectorMean mass) := by
  rw [poolInformation, SteinkeZakynthinou.channelInfo_eq _ (fun s => (outputChannel_isLaw hd hn predict z s).1)]
  have he (s : Fin n → Bool) (v : TraceSpace predict (fun i => (z i).1)) :
      (properLearner hd hn predict (fun i => z (i,s i))
        (canonicalRep predict (fun i => (z i).1) v)).toReal = outputChannel hd hn predict z s v :=
    properLearner_mass hd hn predict (fun i => (z i).1) (fun i => (i,s i)) (fun i => (z (i,s i)).2) v
  simp only [he]

end AgnosticVC
end

-- ===== from sc/lean/Conjectures/AgnosticVC/Exchangeability.lean =====
section
/-! Exchangeability transfers a permutation-averaged finite-pool bound to an iid law. -/


open MeasureTheory
open scoped BigOperators

namespace AgnosticVC

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [MeasurableSpace X]

/-- Uniformly permute the named positions of a fixed observation pool. -/
noncomputable def permMean (f : (ι → X) → ℝ) (z : ι → X) : ℝ :=
  (∑ e : Equiv.Perm ι, f (MeasurableEquiv.piCongrLeft (fun _ : ι => X) e z)) /
    Fintype.card (Equiv.Perm ι)

/-- Permuting a fixed pool before evaluating an integrable statistic leaves its
expectation under every iid probability law unchanged. -/
theorem integral_permMean (D : Measure X) [IsProbabilityMeasure D]
    {f : (ι → X) → ℝ} (hf : Integrable f (Measure.pi fun _ : ι => D)) :
    (∫ z, permMean f z ∂Measure.pi (fun _ : ι => D)) =
      ∫ z, f z ∂Measure.pi (fun _ : ι => D) := by
  classical
  let μ := Measure.pi fun _ : ι => D
  let g (e : Equiv.Perm ι) := MeasurableEquiv.piCongrLeft (fun _ : ι => X) e
  have mp (e : Equiv.Perm ι) : MeasurePreserving (g e) μ μ :=
    measurePreserving_piCongrLeft (fun _ : ι => D) e
  have hgi (e : Equiv.Perm ι) : Integrable (fun z => f (g e z)) μ :=
    (mp e).integrable_comp_of_integrable hf
  change (∫ z, (∑ e : Equiv.Perm ι, f (g e z)) / _ ∂μ) = ∫ z, f z ∂μ
  rw [integral_div, integral_finsetSum _ (fun e _ => hgi e)]
  simp only [(mp _).integral_comp' f, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

/-- The finite-pool hypothesis averages over the permutation. It need not hold
for a particular pairing of the positions of the deterministic pool. -/
theorem integral_le_of_permMean_le (D : Measure X) [IsProbabilityMeasure D]
    {f : (ι → X) → ℝ} {C : ℝ} (hf : Integrable f (Measure.pi fun _ : ι => D))
    (h : ∀ z, permMean f z ≤ C) :
    (∫ z, f z ∂Measure.pi (fun _ : ι => D)) ≤ C := by
  classical
  have hi (e : Equiv.Perm ι) : Integrable
      (fun z => f (MeasurableEquiv.piCongrLeft (fun _ : ι => X) e z))
      (Measure.pi fun _ : ι => D) :=
    (measurePreserving_piCongrLeft (fun _ : ι => D) e).integrable_comp_of_integrable hf
  have hmean : Integrable (permMean f) (Measure.pi fun _ : ι => D) :=
    (integrable_finsetSum _ (fun e _ => hi e)).div_const _
  rw [← integral_permMean D hf]
  simpa using integral_mono hmean (integrable_const C) h

end AgnosticVC
end

-- ===== from sc/lean/Conjectures/AgnosticVC/PairedDeletion.lean =====
section
/-! Inserting the two alternatives in adjacent positions of a common block
preserves training order under both deletions. -/


open MeasureTheory
open scoped BigOperators

namespace AgnosticVC

/-- Embed the common block into the paired supersample without reordering the
unchanged rows. The copy before the insertion point uses bit zero. -/
def unionIndex {n : ℕ} (i : Fin n) (s : Fin n → Bool) : Fin (n+1) → Fin n × Bool :=
  Fin.insertNth (α := fun _ => Fin n × Bool) i.castSucc (i,false)
    (fun j => (j,Function.update s i true j))

@[simp] theorem unionIndex_skip_left {n : ℕ} (i : Fin n) (s : Fin n → Bool) (j : Fin n) :
    unionIndex i s (i.castSucc.succAbove j) = (j, Function.update s i true j) :=
  Fin.insertNth_apply_succAbove ..

theorem unionIndex_skip_right {n : ℕ} (i : Fin n) (s : Fin n → Bool) (j : Fin n) :
    unionIndex i s (i.succ.succAbove j) = (j, Function.update s i false j) := by
  rcases lt_trichotomy j i with h | heq | h
  · have h₁ : j.castSucc < i.succ := Nat.lt_succ_of_lt h
    have h₂ : j.castSucc < i.castSucc := h
    rw [Fin.succAbove_of_castSucc_lt _ _ h₁, ← Fin.succAbove_of_castSucc_lt _ _ h₂,
        unionIndex_skip_left]
    simp [Function.update_of_ne h.ne]
  · subst j
    have hh : i.castSucc < i.succ := Nat.lt_succ_self _
    simp [Fin.succAbove_of_castSucc_lt _ _ hh, unionIndex]
  · have h₁ : i.succ ≤ j.castSucc := h
    have h₂ : i.castSucc ≤ j.castSucc := h.le
    rw [Fin.succAbove_of_le_castSucc _ _ h₁, ← Fin.succAbove_of_le_castSucc _ _ h₂,
        unionIndex_skip_left]
    simp [Function.update_of_ne h.ne']

theorem unionIndex_injective {n : ℕ} (i : Fin n) (s : Fin n → Bool) :
    Function.Injective (unionIndex i s) := by
  intro a b h
  rcases Fin.eq_self_or_eq_succAbove i.castSucc a with rfl | ⟨a,rfl⟩ <;>
    rcases Fin.eq_self_or_eq_succAbove i.castSucc b with rfl | ⟨b,rfl⟩
  · rfl
  · rw [unionIndex_skip_left] at h
    have hh : unionIndex i s i.castSucc = (i,false) := Fin.insertNth_apply_same ..
    rw [hh] at h
    have hb := congrArg Prod.fst h
    change i = b at hb
    subst b
    simp at h
  · rw [unionIndex_skip_left] at h
    have hh : unionIndex i s i.castSucc = (i,false) := Fin.insertNth_apply_same ..
    rw [hh] at h
    have ha := congrArg Prod.fst h
    change a = i at ha
    subst a
    simp at h
  · rw [unionIndex_skip_left, unionIndex_skip_left] at h
    exact congrArg _ (congrArg Prod.fst h)

/-- Restriction to any injectively indexed subtuple preserves the iid product law. -/
theorem measurePreserving_subtuple {I K Z : Type*} [Fintype I] [Fintype K]
    [MeasurableSpace Z] (D : Measure Z) [IsProbabilityMeasure D]
    (e : K → I) (he : Function.Injective e) :
    MeasurePreserving (fun z : I → Z => z ∘ e) (Measure.pi fun _ : I => D)
      (Measure.pi fun _ : K => D) := by
  have hi : ProbabilityTheory.iIndepFun (fun i (z : I → Z) => z i)
      (Measure.pi fun _ : I => D) :=
    ProbabilityTheory.iIndepFun_pi (X := fun _ : I => id) (fun _ => aemeasurable_id)
  have h := (hi.precomp he).map_fun_eq_pi_map
    (fun k => (measurable_pi_apply (e k)).aemeasurable)
  refine ⟨Measurable.of_eval (fun k => measurable_pi_apply (e k)), ?_⟩
  simpa only [Function.comp_def, (measurePreserving_eval (fun _ : I => D) _).map_eq] using h

/-- Adding both ends of adjacent deletions counts each position at most twice. -/
theorem sum_adjacent_deletions_le {n : ℕ} (a : Fin (n+1) → ℝ) (ha : ∀ i, 0 ≤ a i) :
    (∑ i : Fin n, (a i.castSucc + a i.succ)) ≤ 2 * ∑ j, a j := by
  rw [Finset.sum_add_distrib]
  have hc := Fin.sum_univ_castSucc a
  have hs := Fin.sum_univ_succ a
  linarith [ha (Fin.last n), ha 0]

end AgnosticVC
end

-- ===== from sc/lean/Conjectures/AgnosticVC/DeletionChannel.lean =====
section
/-! Exact deletion charges on the canonical full-block output alphabet. -/


namespace AgnosticVC

variable {n : ℕ} {X H : Type*} [Nonempty H]

noncomputable def liftedDeletionCharge (σ : Schedule) (predict : H → X → Bool)
    (T : Fin (n+1) → X × Bool) (i : Fin (n+1))
    (lift : TraceSpace predict (Prod.fst ∘ T ∘ i.succAbove) → TraceSpace predict (Prod.fst ∘ T)) : ℝ :=
  let x := Prod.fst ∘ T
  let y := Prod.snd ∘ T
  let e := i.succAbove
  hellingerSq (marginal lift (learnedTraceMass σ predict (x ∘ e) (y ∘ e)))
    (learnedTraceMass σ predict x y)

noncomputable def rawLiftedDeletionCharge (σ : Schedule) (predict : H → X → Bool)
    (T : Fin (n+1) → X × Bool) (i : Fin (n+1))
    (lift : TraceSpace predict (Prod.fst ∘ T ∘ i.succAbove) → TraceSpace predict (Prod.fst ∘ T))
    (w : Fin (n+1) → ℝ) : ℝ :=
  let x := Prod.fst ∘ T
  let y := Prod.snd ∘ T
  let e := i.succAbove
  hellingerSq (marginal lift (traceLaw σ predict (x ∘ e) (y ∘ e) (w ∘ e)))
    (traceLaw σ predict x y w)

variable [TraceOrder H]

noncomputable def blockDeletionCharge (σ : Schedule) (predict : H → X → Bool)
    (T : Fin (n+1) → X × Bool) (i : Fin (n+1)) : ℝ :=
  liftedDeletionCharge σ predict T i (extendTrace predict (Prod.fst ∘ T) i.succAbove)

noncomputable def rawBlockDeletionCharge (σ : Schedule) (predict : H → X → Bool)
    (T : Fin (n+1) → X × Bool) (i : Fin (n+1)) (w : Fin (n+1) → ℝ) : ℝ :=
  rawLiftedDeletionCharge σ predict T i (extendTrace predict (Prod.fst ∘ T) i.succAbove) w

theorem blockDeletionCharge_nonneg (σ : Schedule) (predict : H → X → Bool)
    (T : Fin (n+1) → X × Bool) (i : Fin (n+1)) :
    0 ≤ blockDeletionCharge σ predict T i := by
  unfold blockDeletionCharge liftedDeletionCharge
  exact hellingerSq_nonneg _ _

end AgnosticVC
end

-- ===== from sc/lean/Conjectures/AgnosticVC/VCMeasurability.lean =====
section
namespace AgnosticVC

open Finset MeasureTheory
open scoped BigOperators

variable {H X : Type*} [MeasurableSpace X] [TraceOrder H]

/-- The events that determine the finite coding of a learner whose representatives come
from a global well-order. The second field measures the predictions of the chosen
representative on the whole tuple, conditional on its realizing the indicated subtuple trace. -/
structure HasMeasurableTraceSelection (predict : H → X → Bool) : Prop where
  realizes : ∀ (I : Type) [Fintype I] (v : Finset I),
    MeasurableSet {x : I → X | v ∈ sampleFamily predict x}
  extension : ∀ (I K : Type) [Fintype I] [Fintype K] (e : K → I) (v : Finset K) (t : Finset I),
    MeasurableSet {x : I → X | ∃ hv : v ∈ sampleFamily predict (x ∘ e),
      (extendTrace predict x e ⟨v, hv⟩).val = t}

omit [TraceOrder H] in
lemma measurableSet_sampleTrace_eq {I : Type} [Fintype I] (predict : H → X → Bool)
    (h : H) (hm : Measurable (predict h)) (v : Finset I) :
    MeasurableSet {x : I → X | sampleTrace predict x h = v} := by
  classical
  have he : {x : I → X | sampleTrace predict x h = v} =
      ⋂ i : I, {x : I → X | predict h (x i) = decide (i ∈ v)} := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    constructor
    · intro hv i
      have hi : predict h (x i) = true ↔ i ∈ v := by rw [← mem_sampleTrace, hv]
      by_cases hn : i ∈ v
      · simp [hn, hi.mpr hn]
      · cases hp : predict h (x i) with
        | false => simp [hn]
        | true => exact (hn (hi.mp hp)).elim
    · intro heq
      ext i
      simp [heq i]
  rw [he]
  exact MeasurableSet.iInter fun i => (hm.comp (measurable_pi_apply i)) (measurableSet_singleton _)

omit [MeasurableSpace X] in
lemma canonicalRep_eq_iff {I : Type} [Fintype I] (predict : H → X → Bool) (x : I → X)
    (v : TraceSpace predict x) (g : H) :
    canonicalRep predict x v = g ↔ sampleTrace predict x g = v.val ∧
      ∀ h, TraceOrder.rel h g → sampleTrace predict x h ≠ v.val := by
  constructor
  · rintro rfl
    refine ⟨canonicalRep_trace predict x v, fun h hlt htrace => ?_⟩
    exact (TraceOrder.isWellOrder (H := H)).wf.not_lt_min
      {t | sampleTrace predict x t = v.val} htrace hlt
  · rintro ⟨htrace, hmin⟩
    exact (TraceOrder.isWellOrder (H := H)).wf.min_eq_of_forall_not_lt
      (s := {t | sampleTrace predict x t = v.val}) htrace (fun t ht hlt => hmin t hlt ht)

/-- For a countable class, the fixed well-order gives measurable finite trace coding as
soon as every prediction function is measurable. -/
theorem hasMeasurableTraceSelection_of_countable [Countable H] (predict : H → X → Bool)
    (hmeas : ∀ h, Measurable (predict h)) : HasMeasurableTraceSelection predict := by
  classical
  constructor
  · intro I _ v
    rw [show {x : I → X | v ∈ sampleFamily predict x} =
      ⋃ h : H, {x : I → X | sampleTrace predict x h = v} by
        ext x; simp [mem_sampleFamily]]
    exact MeasurableSet.iUnion fun h => measurableSet_sampleTrace_eq predict h (hmeas h) v
  · intro I K _ _ e v t
    have hsmall (h : H) : MeasurableSet {x : I → X | sampleTrace predict (x ∘ e) h = v} := by
      have hm : Measurable (fun x : I → X => x ∘ e) :=
        Measurable.of_eval fun i => measurable_pi_apply (e i)
      exact hm (measurableSet_sampleTrace_eq predict h (hmeas h) v)
    have he : {x : I → X | ∃ hv : v ∈ sampleFamily predict (x ∘ e),
        (extendTrace predict x e ⟨v, hv⟩).val = t} =
      ⋃ h : H, ({x : I → X | sampleTrace predict (x ∘ e) h = v} ∩
        (⋂ g : H, {x : I → X | TraceOrder.rel g h → sampleTrace predict (x ∘ e) g ≠ v}) ∩
        {x : I → X | sampleTrace predict x h = t}) := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Set.mem_inter_iff]
      constructor
      · intro ⟨hv, ht⟩
        let h := canonicalRep predict (x ∘ e) ⟨v,hv⟩
        have hm := (canonicalRep_eq_iff predict (x ∘ e) ⟨v,hv⟩ h).mp rfl
        exact ⟨h, ⟨hm.1, hm.2⟩, ht⟩
      · rintro ⟨h, ⟨hv, hmin⟩, ht⟩
        let hm : v ∈ sampleFamily predict (x ∘ e) := mem_sampleFamily.mpr ⟨h, hv⟩
        refine ⟨hm, ?_⟩
        change sampleTrace predict x (canonicalRep predict (x ∘ e) ⟨v, hm⟩) = t
        rw [(canonicalRep_eq_iff predict (x ∘ e) ⟨v,hm⟩ h).mpr ⟨hv,hmin⟩]
        exact ht
    rw [he]
    apply MeasurableSet.iUnion
    intro h
    apply MeasurableSet.inter _ (measurableSet_sampleTrace_eq predict h (hmeas h) t)
    apply MeasurableSet.inter (hsmall h)
    apply MeasurableSet.iInter
    intro g
    by_cases hgt : TraceOrder.rel g h
    · rw [show {x : I → X | TraceOrder.rel g h → sampleTrace predict (x ∘ e) g ≠ v} =
        ({x : I → X | sampleTrace predict (x ∘ e) g = v})ᶜ by ext x; simp [hgt]]
      exact (hsmall g).compl
    · simp [hgt]

omit [MeasurableSpace X] [TraceOrder H] in
lemma measurableSet_sampleFamily_eq_on {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]
    {predict : H → X → Bool} (x : Ω → I → X)
    (hr : ∀ v, MeasurableSet {w | v ∈ sampleFamily predict (x w)})
    (F : Finset (Finset I)) : MeasurableSet {w | sampleFamily predict (x w) = F} := by
  classical
  rw [show {w | sampleFamily predict (x w) = F} =
      ⋂ v : Finset I, {w | v ∈ sampleFamily predict (x w) ↔ v ∈ F} by
      ext w; simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.ext_iff]]
  apply MeasurableSet.iInter
  intro v
  by_cases hv : v ∈ F
  · simpa only [hv, iff_true] using hr v
  · rw [show {w | v ∈ sampleFamily predict (x w) ↔ v ∈ F} =
        ({w | v ∈ sampleFamily predict (x w)})ᶜ by ext w; simp [hv]]
    exact (hr v).compl

lemma measurableSet_sampleFamily_eq {I : Type} [Fintype I]
    {predict : H → X → Bool} (hsel : HasMeasurableTraceSelection predict) (F : Finset (Finset I)) :
    MeasurableSet {x : I → X | sampleFamily predict x = F} :=
  measurableSet_sampleFamily_eq_on id (hsel.realizes I) F

lemma measurable_of_finite_code {Ω C : Type*} [MeasurableSpace Ω] [Finite C]
    (c : Ω → C) (hm : ∀ a : C, MeasurableSet {x : Ω | c x = a})
    (f : Ω → ℝ) (hf : ∀ {x y}, c x = c y → f x = f y) : Measurable f := by
  classical
  let g (a : C) := if h : ∃ x, c x = a then f h.choose else 0
  have hg (x : Ω) : g (c x) = f x := by
    have h : ∃ y : Ω, c y = c x := ⟨x, rfl⟩
    simp only [g, dif_pos h]
    exact hf h.choose_spec
  intro s hs
  rw [show f ⁻¹' s = ⋃ a : C, {x : Ω | c x = a ∧ g a ∈ s} by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq]
    constructor
    · intro hx; exact ⟨c x, rfl, (hg x).symm ▸ hx⟩
    · rintro ⟨a, rfl, ha⟩; simpa only [hg] using ha]
  refine MeasurableSet.iUnion fun a => ?_
  by_cases h : g a ∈ s
  · simpa only [h, and_true] using hm a
  · simp [h]

private lemma integrable_of_finite_code {Ω C : Type*} [MeasurableSpace Ω] [Fintype C]
    (μ : Measure Ω) [IsFiniteMeasure μ] (c : Ω → C)
    (hm : ∀ a : C, MeasurableSet {x : Ω | c x = a}) (f : Ω → ℝ)
    (hf : ∀ {x y}, c x = c y → f x = f y) : Integrable f μ := by
  classical
  let g (a : C) := if h : ∃ x, c x = a then f h.choose else 0
  have hg (x : Ω) : g (c x) = f x := by
    have h : ∃ y : Ω, c y = c x := ⟨x, rfl⟩
    simp only [g, dif_pos h]
    exact hf h.choose_spec
  apply Integrable.of_bound (measurable_of_finite_code c hm f hf).aestronglyMeasurable
    (∑ a : C, |g a|)
  filter_upwards with x
  rw [Real.norm_eq_abs, ← hg]
  exact Finset.single_le_sum (fun a _ => abs_nonneg (g a)) (Finset.mem_univ (c x))

lemma measurableSet_fiber_prod {Ω A B : Type*} [MeasurableSpace Ω]
    {f : Ω → A} {g : Ω → B} {a : A} {b : B}
    (hf : MeasurableSet {x | f x = a}) (hg : MeasurableSet {x | g x = b}) :
    MeasurableSet {x | (f x, g x) = (a, b)} := by
  convert hf.inter hg using 1
  all_goals try (with_reducible_and_instances rfl)
  ext x
  simp

private lemma measurableSet_fiber_pi {Ω A J : Type*} [MeasurableSpace Ω] [Countable J]
    {f : Ω → J → A} {a : J → A} (h : ∀ j, MeasurableSet {x | f x j = a j}) :
    MeasurableSet {x | f x = a} := by
  convert MeasurableSet.iInter h using 1
  all_goals try (with_reducible_and_instances rfl)
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_iInter, funext_iff]

private abbrev SubsampleCode (I K : Type) :=
  Finset (Finset I) × Finset (Finset K) × (Finset K → Finset I → Bool) × (I → Bool)

private noncomputable def subsampleCode {I K : Type} [Fintype I] [Fintype K]
    (predict : H → X → Bool) (e : K → I) (z : I → X × Bool) : SubsampleCode I K := by
  classical
  let x := fun j => (z j).1
  exact (sampleFamily predict x, sampleFamily predict (x ∘ e),
    fun v t => decide (∃ hv : v ∈ sampleFamily predict (x ∘ e),
      (extendTrace predict x e ⟨v, hv⟩).val = t), fun j => (z j).2)

private lemma measurableSet_subsampleCode_on {Ω : Type*} [MeasurableSpace Ω]
    {I K : Type} [Fintype I] [Fintype K]
    {predict : H → X → Bool} (z : Ω → I → X × Bool) (mz : Measurable z) (e : K → I)
    (hfull : ∀ v, MeasurableSet {w | v ∈ sampleFamily predict (fun j => (z w j).1)})
    (hpart : ∀ v, MeasurableSet {w | v ∈ sampleFamily predict (fun j => (z w (e j)).1)})
    (hext : ∀ v t, MeasurableSet {w | ∃ hv : v ∈ sampleFamily predict (fun j => (z w (e j)).1),
      (extendTrace predict (fun j => (z w j).1) e ⟨v,hv⟩).val = t})
    (c : SubsampleCode I K) : MeasurableSet {w | subsampleCode predict e (z w) = c} := by
  classical
  rcases c with ⟨F,G,R,y⟩
  have hR (v : Finset K) (t : Finset I) :
      MeasurableSet {w | (subsampleCode predict e (z w)).2.2.1 v t = R v t} := by
    let P (w : Ω) := ∃ hv : v ∈ sampleFamily predict (fun j => (z w (e j)).1),
      (extendTrace predict (fun j => (z w j).1) e ⟨v,hv⟩).val = t
    have hp : MeasurableSet {w | P w} := hext v t
    change MeasurableSet {w | decide (P w) = R v t}
    cases hr : R v t with
    | false =>
      rw [show {w | decide (P w) = false} = ({w | P w})ᶜ by ext w; simp]
      exact hp.compl
    | true => simpa using hp
  have hy (i : I) : MeasurableSet {w | (z w i).2 = y i} :=
    (measurable_snd.comp ((measurable_pi_apply i).comp mz)) (measurableSet_singleton _)
  exact measurableSet_fiber_prod (measurableSet_sampleFamily_eq_on _ hfull F)
    (measurableSet_fiber_prod (measurableSet_sampleFamily_eq_on _ hpart G)
    (measurableSet_fiber_prod (measurableSet_fiber_pi fun v => measurableSet_fiber_pi (hR v))
      (measurableSet_fiber_pi hy)))

private lemma measurableSet_subsampleCode {I K : Type} [Fintype I] [Fintype K]
    {predict : H → X → Bool} (hsel : HasMeasurableTraceSelection predict) (e : K → I)
    (c : SubsampleCode I K) : MeasurableSet {z : I → X × Bool | subsampleCode predict e z = c} := by
  have hx : Measurable (fun z : I → X × Bool => fun j => (z j).1) :=
    Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)
  have he : Measurable (fun z : I → X × Bool => fun j => (z (e j)).1) :=
    Measurable.of_eval fun j => measurable_fst.comp (measurable_pi_apply (e j))
  exact measurableSet_subsampleCode_on id measurable_id e
    (fun v => hx (hsel.realizes I v)) (fun v => he (hsel.realizes K v))
    (fun v t => hx (hsel.extension I K e v t)) c

noncomputable def familyMass {I : Type} [Fintype I] [DecidableEq I]
    (σ : Schedule) (F : Finset (Finset I)) (y : I → Bool) (v : Finset I) : ℝ :=
  if hv : v ∈ F then
    letI : Nonempty ↥F := ⟨⟨v, hv⟩⟩
    ∫ u, optimizer (fun t : ↥F => mistakeCount y (weightDraw u) t.val) σ.temperature
      (restrictionCoeff σ) (fun k t =>
        (⟨k.2.val ∩ t.val, Finset.mem_image_of_mem _ t.property⟩ :
          ↥(traceRestriction F k.2.val))) ⟨v, hv⟩ ∂weightMeasure I
  else 0

omit [MeasurableSpace X] [TraceOrder H] in
lemma familyMass_eq {I : Type} [Fintype I] [DecidableEq I] [Nonempty H]
    (σ : Schedule) (predict : H → X → Bool) (x : I → X) (y : I → Bool) (v : TraceSpace predict x) :
    familyMass σ (sampleFamily predict x) y v.val = learnedTraceMass σ predict x y v := by
  rw [familyMass, dif_pos v.property]
  rfl

private noncomputable def marginalFromCode {I K : Type} [Fintype K] [DecidableEq K]
    (σ : Schedule) (e : K → I) (c : SubsampleCode I K) (t : Finset I) : ℝ :=
  ∑ v : Finset K, if c.2.2.1 v t then familyMass σ c.2.1 (c.2.2.2 ∘ e) v else 0

omit [MeasurableSpace X] in
private lemma marginalFromCode_eq {I K : Type} [Fintype I] [Fintype K] [DecidableEq K] [Nonempty H]
    (σ : Schedule) (predict : H → X → Bool) (z : I → X × Bool) (e : K → I)
    (t : TraceSpace predict (fun j => (z j).1)) :
    marginalFromCode σ e (subsampleCode predict e z) t.val =
      marginal (extendTrace predict (fun j => (z j).1) e)
        (learnedTraceMass σ predict ((fun j => (z j).1) ∘ e) ((fun j => (z j).2) ∘ e)) t := by
  classical
  let x := fun j => (z j).1
  let y := fun j => (z j).2
  let F := sampleFamily predict (x ∘ e)
  let f := fun v : Finset K => if ∃ hv : v ∈ F, (extendTrace predict x e ⟨v, hv⟩).val = t.val
    then familyMass σ F (y ∘ e) v else 0
  have hm (v : ↥F) : f v.val = if extendTrace predict x e v = t
      then learnedTraceMass σ predict (x ∘ e) (y ∘ e) v else 0 := by
    have he : (∃ hv : v.val ∈ F, (extendTrace predict x e ⟨v.val, hv⟩).val = t.val) ↔
        extendTrace predict x e v = t := by
      constructor
      · rintro ⟨hv, heq⟩
        exact Subtype.ext heq
      · intro heq
        exact ⟨v.property, congrArg Subtype.val heq⟩
    have hmass : familyMass σ F (y ∘ e) v.val = learnedTraceMass σ predict (x ∘ e) (y ∘ e) v :=
      familyMass_eq σ predict (x ∘ e) (y ∘ e) v
    simp only [f, he, hmass]
  unfold marginalFromCode subsampleCode
  simp only [decide_eq_true_eq]
  change (∑ v : Finset K, f v) = _
  calc
    _ = ∑ v ∈ F, f v := by
      symm
      apply Finset.sum_subset (Finset.subset_univ F)
      intro v _ hv
      simp [f, hv]
    _ = ∑ v : ↥F, f v.val := (Finset.sum_coe_sort F f).symm
    _ = _ := by
      unfold marginal
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro v hv
      by_cases h : extendTrace predict x e v = t <;> simpa [h, x, y] using hm v

private noncomputable def informationFromCode {n : ℕ} (σ : Schedule)
    (c : (Fin n → Bool) → SubsampleCode (Fin n × Bool) (Fin n)) : ℝ :=
  SteinkeZakynthinou.channelInfo (fun s (v : ↥(c (fun _ => false)).1) =>
    marginalFromCode σ (fun i => (i, s i)) (c s) v.val)

omit [MeasurableSpace X] in
private lemma informationFromCode_eq [Nonempty H] {n d : ℕ} (hd : 0 < d) (hn : d ≤ n)
    (predict : H → X → Bool) (z : Pool n X) :
    informationFromCode (schedule n d) (fun s => subsampleCode predict (fun i => (i, s i)) z) =
      poolInformation hd hn predict z := by
  unfold informationFromCode poolInformation
  congr 1
  funext s v
  exact marginalFromCode_eq _ predict z _ v

omit [MeasurableSpace X] in
/-- For fixed sample size and learner parameters, the pool information takes finitely many
values, even for an arbitrary hypothesis class. -/
theorem poolInformation_finite_range [Nonempty H] {n d : ℕ} (hd : 0 < d) (hn : d ≤ n)
    (predict : H → X → Bool) : (Set.range (poolInformation hd hn predict)).Finite := by
  classical
  refine (Set.finite_range (informationFromCode (n := n) (schedule n d))).subset ?_
  rintro a ⟨z, rfl⟩
  exact ⟨fun s => subsampleCode predict (fun i => (i, s i)) z,
    informationFromCode_eq hd hn predict z⟩

/-- The pool statistic can be tested on any measurable supersample experiment. Only
the actual selector embeddings and the traces they produce need measurable events. -/
theorem measurable_poolInformation_on [Nonempty H] {n d : ℕ} (hd : 0 < d) (hn : d ≤ n)
    {Ω : Type*} [MeasurableSpace Ω] (predict : H → X → Bool) (z : Ω → Pool n X) (mz : Measurable z)
    (hfull : ∀ v, MeasurableSet {w | v ∈ sampleFamily predict (fun j => (z w j).1)})
    (hpart : ∀ (s : Fin n → Bool) v, MeasurableSet {w |
      v ∈ sampleFamily predict (fun j => (z w (j,s j)).1)})
    (hext : ∀ (s : Fin n → Bool) v t, MeasurableSet {w | ∃ hv :
      v ∈ sampleFamily predict (fun j => (z w (j,s j)).1),
      (extendTrace predict (fun j => (z w j).1) (fun i => (i,s i)) ⟨v,hv⟩).val = t}) :
    Measurable (fun w => poolInformation hd hn predict (z w)) := by
  classical
  let c (w : Ω) (s : Fin n → Bool) := subsampleCode predict (fun i => (i,s i)) (z w)
  refine measurable_of_finite_code c (fun a => measurableSet_fiber_pi fun s =>
    measurableSet_subsampleCode_on z mz _ hfull (hpart s) (hext s) (a s)) _ ?_
  intro u v h
  rw [← informationFromCode_eq hd hn predict (z u), ← informationFromCode_eq hd hn predict (z v)]
  exact congrArg (informationFromCode (schedule n d)) h

/-- The finite conditional mutual information is measurable under the trace selection convention. -/
theorem measurable_poolInformation [Nonempty H] {n d : ℕ} (hd : 0 < d) (hn : d ≤ n)
    (predict : H → X → Bool) (hsel : HasMeasurableTraceSelection predict) :
    Measurable (poolInformation hd hn predict) := by
  classical
  let c (z : Pool n X) (s : Fin n → Bool) := subsampleCode predict (fun i => (i, s i)) z
  refine measurable_of_finite_code c (fun a => measurableSet_fiber_pi fun s =>
    measurableSet_subsampleCode hsel (fun i => (i, s i)) (a s)) _ ?_
  intro z z' h
  rw [← informationFromCode_eq hd hn predict z, ← informationFromCode_eq hd hn predict z']
  exact congrArg (informationFromCode (schedule n d)) h

/-- The pool statistic is integrable for any finite measure on the supersamples. -/
theorem integrable_poolInformation [Nonempty H] {n d : ℕ} (hd : 0 < d) (hn : d ≤ n)
    (predict : H → X → Bool) (hsel : HasMeasurableTraceSelection predict)
    (μ : Measure (Pool n X)) [IsFiniteMeasure μ] : Integrable (poolInformation hd hn predict) μ := by
  classical
  let c (z : Pool n X) (s : Fin n → Bool) := subsampleCode predict (fun i => (i, s i)) z
  refine integrable_of_finite_code μ c (fun a => measurableSet_fiber_pi fun s =>
    measurableSet_subsampleCode hsel (fun i => (i, s i)) (a s)) _ ?_
  intro z z' h
  rw [← informationFromCode_eq hd hn predict z, ← informationFromCode_eq hd hn predict z']
  exact congrArg (informationFromCode (schedule n d)) h

private noncomputable def deletionChargeFromCode {n : ℕ} (σ : Schedule)
    (i : Fin (n + 1)) (c : SubsampleCode (Fin (n + 1)) (Fin n)) : ℝ :=
  hellingerSq (fun v : ↥c.1 => marginalFromCode σ i.succAbove c v.val)
    (fun v : ↥c.1 => familyMass σ c.1 c.2.2.2 v.val)

omit [MeasurableSpace X] in
private lemma deletionChargeFromCode_eq [Nonempty H] {n : ℕ} (σ : Schedule) (predict : H → X → Bool)
    (T : Fin (n + 1) → X × Bool) (i : Fin (n + 1)) :
    deletionChargeFromCode σ i (subsampleCode predict i.succAbove T) = blockDeletionCharge σ predict T i := by
  unfold deletionChargeFromCode blockDeletionCharge
  congr 1
  · funext v
    exact marginalFromCode_eq σ predict T i.succAbove v
  · funext v
    exact familyMass_eq σ predict (fun j => (T j).1) (fun j => (T j).2) v

/-- A single-coordinate deletion charge is measurable as a statistic of the full labeled block. -/
theorem measurable_blockDeletionCharge [Nonempty H] {n : ℕ} (σ : Schedule) (predict : H → X → Bool)
    (hsel : HasMeasurableTraceSelection predict) (i : Fin (n + 1)) :
    Measurable (fun T : Fin (n + 1) → X × Bool => blockDeletionCharge σ predict T i) := by
  classical
  refine measurable_of_finite_code (subsampleCode predict i.succAbove)
    (measurableSet_subsampleCode hsel i.succAbove) _ ?_
  intro T T' h
  rw [← deletionChargeFromCode_eq σ predict T i, ← deletionChargeFromCode_eq σ predict T' i]
  exact congrArg (deletionChargeFromCode σ i) h

/-- A single-coordinate deletion charge is integrable for any finite measure on its input block. -/
theorem integrable_blockDeletionCharge [Nonempty H] {n : ℕ} (σ : Schedule) (predict : H → X → Bool)
    (hsel : HasMeasurableTraceSelection predict) (i : Fin (n + 1))
    (μ : Measure (Fin (n + 1) → X × Bool)) [IsFiniteMeasure μ] :
    Integrable (fun T => blockDeletionCharge σ predict T i) μ := by
  classical
  refine integrable_of_finite_code μ (subsampleCode predict i.succAbove)
    (measurableSet_subsampleCode hsel i.succAbove) _ ?_
  intro T T' h
  rw [← deletionChargeFromCode_eq σ predict T i, ← deletionChargeFromCode_eq σ predict T' i]
  exact congrArg (deletionChargeFromCode σ i) h

end AgnosticVC
end

-- ===== from sc/lean/Conjectures/AgnosticVC/Kernel.lean =====
section
namespace AgnosticVC

open MeasureTheory ProbabilityTheory
open scoped BigOperators

variable {H X : Type*} [MeasurableSpace H] [MeasurableSpace X] [TraceOrder H]

/-- Measurability of the coherent trace coding and of the chosen actual hypothesis in
every measurable output event on each realized trace. -/
structure HasMeasurableCanonicalRepresentatives (predict : H → X → Bool) : Prop
    extends HasMeasurableTraceSelection predict where
  representative_event : ∀ (I : Type) [Fintype I] (v : Finset I) (B : Set H),
    MeasurableSet B → MeasurableSet {x : I → X | ∃ hv : v ∈ sampleFamily predict x,
      canonicalRep predict x ⟨v, hv⟩ ∈ B}

omit [MeasurableSpace H] in
private theorem measurableSet_canonicalRep_event_of_trace_core {Ω : Type*} [MeasurableSpace Ω]
    {I : Type} [Fintype I] (predict : H → X → Bool) (C : Set H) (hC : C.Countable)
    (hinit : ∀ ⦃a b : H⦄, a ∈ C → TraceOrder.rel b a → b ∈ C)
    (hmeas : ∀ h ∈ C, Measurable (predict h))
    (hrep : ∀ (x : I → X) (v : TraceSpace predict x), canonicalRep predict x v ∈ C)
    (x : Ω → I → X) (hx : Measurable x) (v : Finset I) (E : Ω → H → Prop)
    (hE : ∀ h ∈ C, MeasurableSet {w | E w h}) :
    MeasurableSet {w : Ω | ∃ hv : v ∈ sampleFamily predict (x w),
      E w (canonicalRep predict (x w) ⟨v, hv⟩)} := by
  classical
  have := hC.to_subtype
  have htrace (h : C) : MeasurableSet {w | sampleTrace predict (x w) h.val = v} :=
    hx (measurableSet_sampleTrace_eq predict h.val (hmeas h.val h.property) v)
  have he : {w : Ω | ∃ hv : v ∈ sampleFamily predict (x w),
      E w (canonicalRep predict (x w) ⟨v, hv⟩)} =
      ⋃ h : C, ({w | sampleTrace predict (x w) h.val = v} ∩
        (⋂ g : C, {w | TraceOrder.rel g.val h.val → sampleTrace predict (x w) g.val ≠ v}) ∩
        {w | E w h.val}) := by
    ext w
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, Set.mem_inter_iff]
    constructor
    · intro ⟨hv, hEw⟩
      let h : C := ⟨canonicalRep predict (x w) ⟨v, hv⟩, hrep (x w) ⟨v, hv⟩⟩
      obtain ⟨hr, hm⟩ := (canonicalRep_eq_iff predict (x w) ⟨v, hv⟩ h.val).mp rfl
      exact ⟨h, ⟨hr, fun g => hm g.val⟩, hEw⟩
    · rintro ⟨h, ⟨hr, hm⟩, hEw⟩
      have hv : v ∈ sampleFamily predict (x w) := mem_sampleFamily.mpr ⟨h.val, hr⟩
      have hmin (g : H) (hg : TraceOrder.rel g h.val) : sampleTrace predict (x w) g ≠ v :=
        hm ⟨g, hinit h.property hg⟩ hg
      refine ⟨hv, ?_⟩
      rw [(canonicalRep_eq_iff predict (x w) ⟨v, hv⟩ h.val).mpr ⟨hr, hmin⟩]
      exact hEw
  rw [he]
  apply MeasurableSet.iUnion
  intro h
  apply MeasurableSet.inter _ (hE h.val h.property)
  apply MeasurableSet.inter (htrace h)
  apply MeasurableSet.iInter
  intro g
  by_cases hgt : TraceOrder.rel g.val h.val
  · rw [show {w | TraceOrder.rel g.val h.val → sampleTrace predict (x w) g.val ≠ v} =
      ({w | sampleTrace predict (x w) g.val = v})ᶜ by ext w; simp [hgt]]
    exact (htrace g).compl
  · simp [hgt]

/-- A countable initial segment of the chosen well-order is sufficient for measurable trace
selection if its predictors are measurable and it realizes every finite trace of the class. -/
theorem hasMeasurableCanonicalRepresentatives_of_countable_trace_core
    (predict : H → X → Bool) (C : Set H) (hC : C.Countable)
    (hinit : ∀ ⦃a b : H⦄, a ∈ C → TraceOrder.rel b a → b ∈ C)
    (hmeas : ∀ h ∈ C, Measurable (predict h))
    (hcore : ∀ (I : Type) [Fintype I] (x : I → X) (h : H),
      ∃ g ∈ C, sampleTrace predict x g = sampleTrace predict x h) :
    HasMeasurableCanonicalRepresentatives predict := by
  classical
  have := hC.to_subtype
  have hrep (I : Type) [Fintype I] (x : I → X) (v : TraceSpace predict x) :
      canonicalRep predict x v ∈ C := by
    let h := canonicalRep predict x v
    obtain ⟨g, hg, he⟩ := hcore I x h
    have htrace : sampleTrace predict x g = v.val := he.trans (canonicalRep_trace predict x v)
    have hnot : ¬TraceOrder.rel g h := fun hlt =>
      (canonicalRep_eq_iff predict x v h).mp rfl |>.2 g hlt htrace
    by_cases hlt : TraceOrder.rel h g
    · exact hinit hg hlt
    · have heq : h = g := Std.Trichotomous.trichotomous (r := TraceOrder.rel (H := H)) h g hlt hnot
      change h ∈ C
      rw [heq]
      exact hg
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro I _ v
    rw [show {x : I → X | v ∈ sampleFamily predict x} =
        ⋃ h : C, {x | sampleTrace predict x h.val = v} by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      constructor
      · intro hv
        exact ⟨⟨canonicalRep predict x ⟨v, hv⟩, hrep I x ⟨v, hv⟩⟩,
          canonicalRep_trace predict x ⟨v, hv⟩⟩
      · rintro ⟨h, hh⟩
        exact mem_sampleFamily.mpr ⟨h.val, hh⟩]
    exact MeasurableSet.iUnion fun h : C => measurableSet_sampleTrace_eq predict h.val (hmeas _ h.property) v
  · intro I K _ _ e v t
    have hx : Measurable (fun x : I → X => x ∘ e) :=
      Measurable.of_eval fun i => measurable_pi_apply (e i)
    exact measurableSet_canonicalRep_event_of_trace_core predict C hC hinit hmeas (hrep K)
      (fun x : I → X => x ∘ e) hx v (fun x h => sampleTrace predict x h = t)
      (fun h hh => measurableSet_sampleTrace_eq predict h (hmeas h hh) t)
  · intro I _ v B hB
    exact measurableSet_canonicalRep_event_of_trace_core predict C hC hinit hmeas (hrep I)
      id measurable_id v (fun _ h => h ∈ B) (fun h hh => by by_cases hn : h ∈ B <;> simp [hn])

/-- Countable classes with measurable predictors satisfy the selection convention for
every prescribed measurable structure on the output class. -/
theorem hasMeasurableCanonicalRepresentatives_of_countable [Countable H]
    (predict : H → X → Bool) (hmeas : ∀ h, Measurable (predict h)) :
    HasMeasurableCanonicalRepresentatives predict :=
  hasMeasurableCanonicalRepresentatives_of_countable_trace_core predict Set.univ Set.countable_univ
    (by intros; exact Set.mem_univ _) (fun h _ => hmeas h) (fun _ _ _ h => ⟨h, Set.mem_univ h, rfl⟩)

/-- On a countable instance domain with measurable singletons, the space of feature tuples
of each finite length is countable and has measurable singletons. Thus any chosen trace order
supplies measurable canonical representatives for any hypothesis class. -/
theorem hasMeasurableCanonicalRepresentatives_of_countable_domain
    [Countable X] [MeasurableSingletonClass X] (predict : H → X → Bool) :
    HasMeasurableCanonicalRepresentatives predict := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro I _ v
    exact (Set.to_countable _).measurableSet
  · intro I K _ _ e v t
    exact (Set.to_countable _).measurableSet
  · intro I _ v B hB
    exact (Set.to_countable _).measurableSet

private noncomputable def traceEventMass {n d : ℕ} (predict : H → X → Bool)
    (represent : ∀ x : Fin n → X, TraceSpace predict x → H)
    (B : Set H) (v : Finset (Fin n)) (z : Fin n → X × Bool) : ENNReal := by
  classical
  let x := fun i => (z i).1
  let y := fun i => (z i).2
  exact if ∃ hv : v ∈ sampleFamily predict x, represent x ⟨v, hv⟩ ∈ B
    then ENNReal.ofReal (familyMass (schedule n d) (sampleFamily predict x) y v) else 0

omit [MeasurableSpace H] [TraceOrder H] in
private lemma measurable_traceEventMass_on {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ}
    (predict : H → X → Bool) (represent : ∀ x : Fin n → X, TraceSpace predict x → H)
    (z : Ω → Fin n → X × Bool) (hz : Measurable z)
    (hreal : ∀ v : Finset (Fin n), MeasurableSet {w : Ω |
      v ∈ sampleFamily predict (fun i => (z w i).1)})
    (B : Set H) (v : Finset (Fin n))
    (hrep : MeasurableSet {w : Ω | ∃ hv : v ∈ sampleFamily predict (fun i => (z w i).1),
      represent (fun i => (z w i).1) ⟨v, hv⟩ ∈ B}) :
    Measurable (fun w : Ω => traceEventMass (d := d) predict represent B v (z w)) := by
  classical
  let x (w : Ω) := fun i => (z w i).1
  let y (w : Ω) := fun i => (z w i).2
  let c (w : Ω) := (sampleFamily predict (x w), y w)
  have my : Measurable y := Measurable.of_eval fun i =>
    measurable_snd.comp ((measurable_pi_apply i).comp hz)
  have hcode (a : Finset (Finset (Fin n)) × (Fin n → Bool)) :
      MeasurableSet {w : Ω | c w = a} := by
    rcases a with ⟨F,l⟩
    exact measurableSet_fiber_prod (measurableSet_sampleFamily_eq_on x hreal F)
      (my (measurableSet_singleton l))
  have hmass : Measurable (fun w : Ω => familyMass (schedule n d) (c w).1 (c w).2 v) :=
    measurable_of_finite_code c hcode _ (fun h =>
      congrArg (fun a => familyMass (schedule n d) a.1 a.2 v) h)
  unfold traceEventMass
  exact Measurable.ite hrep (ENNReal.measurable_ofReal.comp hmass) measurable_const

omit [MeasurableSpace X] [TraceOrder H] in
private lemma traceReadoutLearner_toMeasure_eq_traceEventMass [Nonempty H] {n d : ℕ}
    (hd : 0 < d) (hn : d ≤ n) (predict : H → X → Bool)
    (represent : ∀ x : Fin n → X, TraceSpace predict x → H) (B : Set H) (hB : MeasurableSet B)
    (z : Fin n → X × Bool) :
    (traceReadoutLearner hd hn predict z (represent (fun i => (z i).1))).toMeasure B = ∑ v, traceEventMass (d := d) predict represent B v z := by
  classical
  let x := fun i => (z i).1
  let y := fun i => (z i).2
  let F := sampleFamily predict x
  let f := fun v : Finset (Fin n) => traceEventMass (d := d) predict represent B v z
  have hZ (v : Finset (Fin n)) (hv : v ∉ F) : f v = 0 := by
    change v ∉ sampleFamily predict x at hv
    simp [f, traceEventMass, x, hv]
  have hm (u : ↥F) : f u.val = if represent x u ∈ B then
      ENNReal.ofReal (learnedTraceMass (schedule n d) predict x y u) else 0 := by
    change (if ∃ hv : u.val ∈ sampleFamily predict x, represent x ⟨u.val, hv⟩ ∈ B
      then ENNReal.ofReal (familyMass (schedule n d) (sampleFamily predict x) y u.val) else 0) = _
    have hmass := familyMass_eq (schedule n d) predict x y (show TraceSpace predict x from u)
    simp [hmass]
  unfold traceReadoutLearner
  rw [PMF.toMeasure_apply_eq_toOuterMeasure_apply _ hB, PMF.toOuterMeasure_map_apply,
    PMF.toOuterMeasure_apply, tsum_fintype]
  simp only [Set.indicator_apply, Set.mem_preimage, PMF.ofFintype_apply]
  change (∑ u : ↥F, if represent x u ∈ B then
      ENNReal.ofReal (learnedTraceMass (schedule n d) predict x y u) else 0) = ∑ v, f v
  calc
    _ = ∑ u : ↥F, f u.val := Finset.sum_congr rfl fun u _ => (hm u).symm
    _ = ∑ v ∈ F, f v := Finset.sum_coe_sort F f
    _ = _ := Finset.sum_subset (Finset.subset_univ F) fun v _ hv => hZ v hv

omit [TraceOrder H] in
/-- The output law is measurable on any labeled-row space on which trace realizability
and representative membership events are measurable. -/
theorem measurable_traceReadoutLearner_toMeasure_on [Nonempty H] {Ω : Type*} [MeasurableSpace Ω]
    {n d : ℕ} (hd : 0 < d) (hn : d ≤ n) (predict : H → X → Bool)
    (represent : ∀ x : Fin n → X, TraceSpace predict x → H)
    (z : Ω → Fin n → X × Bool) (hz : Measurable z)
    (hreal : ∀ v : Finset (Fin n), MeasurableSet {w : Ω |
      v ∈ sampleFamily predict (fun i => (z w i).1)})
    (hrep : ∀ (v : Finset (Fin n)) (B : Set H), MeasurableSet B →
      MeasurableSet {w : Ω | ∃ hv : v ∈ sampleFamily predict (fun i => (z w i).1),
        represent (fun i => (z w i).1) ⟨v, hv⟩ ∈ B}) :
    Measurable (fun w : Ω => (traceReadoutLearner hd hn predict (z w) (represent (fun i => (z w i).1))).toMeasure) := by
  classical
  apply Measure.measurable_of_measurable_coe
  intro B hB
  simp_rw [traceReadoutLearner_toMeasure_eq_traceEventMass hd hn predict represent B hB]
  exact Finset.measurable_sum _ fun v _ => measurable_traceEventMass_on predict represent z hz hreal B v
    (hrep v B hB)

/-- Measurability for the original globally ordered readout. -/
theorem measurable_properLearner_toMeasure_on [Nonempty H] {Ω : Type*} [MeasurableSpace Ω]
    {n d : ℕ} (hd : 0 < d) (hn : d ≤ n) (predict : H → X → Bool)
    (z : Ω → Fin n → X × Bool) (hz : Measurable z)
    (hreal : ∀ v : Finset (Fin n), MeasurableSet {w : Ω |
      v ∈ sampleFamily predict (fun i => (z w i).1)})
    (hrep : ∀ (v : Finset (Fin n)) (B : Set H), MeasurableSet B →
      MeasurableSet {w : Ω | ∃ hv : v ∈ sampleFamily predict (fun i => (z w i).1),
        canonicalRep predict (fun i => (z w i).1) ⟨v, hv⟩ ∈ B}) :
    Measurable (fun w : Ω => (properLearner hd hn predict (z w)).toMeasure) :=
  measurable_traceReadoutLearner_toMeasure_on hd hn predict (canonicalRep predict) z hz hreal hrep

/-- The probability law on actual returned hypotheses is a measurable measure-valued map. -/
theorem measurable_properLearner_toMeasure [Nonempty H] {n d : ℕ} (hd : 0 < d) (hn : d ≤ n)
    (predict : H → X → Bool) (hsel : HasMeasurableCanonicalRepresentatives predict) :
    Measurable (fun z : Fin n → X × Bool => (properLearner hd hn predict z).toMeasure) := by
  have hx : Measurable (fun z : Fin n → X × Bool => fun i => (z i).1) :=
    Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)
  exact measurable_properLearner_toMeasure_on hd hn predict id measurable_id
    (fun v => hx (hsel.realizes (Fin n) v))
    (fun v B hB => hx (hsel.representative_event (Fin n) v B hB))

/-- The learner viewed as a Markov kernel with actual hypotheses as its output space. -/
noncomputable def properLearnerKernel [Nonempty H] {n d : ℕ} (hd : 0 < d) (hn : d ≤ n)
    (predict : H → X → Bool) (hsel : HasMeasurableCanonicalRepresentatives predict) :
    Kernel (Fin n → X × Bool) H where
  toFun z := (properLearner hd hn predict z).toMeasure
  measurable' := measurable_properLearner_toMeasure hd hn predict hsel

instance [Nonempty H] {n d : ℕ} (hd : 0 < d) (hn : d ≤ n)
    (predict : H → X → Bool) (hsel : HasMeasurableCanonicalRepresentatives predict) :
    IsMarkovKernel (properLearnerKernel hd hn predict hsel) where
  isProbabilityMeasure z := inferInstanceAs (IsProbabilityMeasure (properLearner hd hn predict z).toMeasure)

end AgnosticVC
end

-- ===== from sc/lean/Conjectures/AgnosticVC/OriginalInformation.lean =====
section
/-! The actual joint PMF and the product of its marginals at a fixed pool. -/


open scoped BigOperators ENNReal

namespace AgnosticVC

open SteinkeZakynthinou
open SteinkeZakynthinou.Learner (selectorMean)

variable {H X : Type*} {n d : ℕ}

/-- Uniform on all selector vectors, equivalently the law of independent fair bits. -/
noncomputable def fairSelectorLaw (n : ℕ) : PMF (Selector n) :=
  PMF.ofFintype (fun _ => (Fintype.card (Selector n) : ℝ≥0∞)⁻¹) (by
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    apply ENNReal.mul_inv_cancel <;> simp)

@[simp] theorem fairSelectorLaw_apply (s : Selector n) :
    fairSelectorLaw n s = (Fintype.card (Selector n) : ℝ≥0∞)⁻¹ := rfl

/-- Every selector vector has the same probability `2⁻ⁿ`. -/
theorem fairSelectorLaw_apply_pow (s : Selector n) : fairSelectorLaw n s = ((2 : ℝ≥0∞)^n)⁻¹ := by
  rw [fairSelectorLaw_apply]
  simp [Selector]

/-- Draw the fair selector and the actual output hypothesis of the specified learner. -/
noncomputable def originalPoolJoint (A : (Fin n → X × Bool) → PMF H) (z : Pool n X) : PMF (Selector n × H) :=
  (fairSelectorLaw n).bind fun s =>
    (A (fun i => z (i, s i))).map (Prod.mk s)

@[simp] theorem originalPoolJoint_apply (A : (Fin n → X × Bool) → PMF H) (z : Pool n X) (s : Selector n) (h : H) :
    originalPoolJoint A z (s, h) =
      fairSelectorLaw n s * A (fun i => z (i, s i)) h := by
  classical
  rw [originalPoolJoint, PMF.bind_apply, tsum_eq_single s]
  · simp
  · intro t ht
    simp [Ne.symm ht]

/-- The first marginal of the actual joint law is the prescribed fair selector. -/
theorem originalPoolJoint_map_fst (A : (Fin n → X × Bool) → PMF H) (z : Pool n X) :
    (originalPoolJoint A z).map Prod.fst = fairSelectorLaw n := by
  simp only [originalPoolJoint, PMF.map_bind, PMF.map_comp]
  have he (s : Selector n) : (Prod.fst ∘ Prod.mk s : H → Selector n) = Function.const H s := rfl
  simp only [he, PMF.map_const, PMF.bind_pure]

/-- The actual marginal law of the returned hypothesis, averaging over all selectors. -/
noncomputable def originalPoolOutput (A : (Fin n → X × Bool) → PMF H) (z : Pool n X) : PMF H :=
  (originalPoolJoint A z).map Prod.snd

theorem originalPoolOutput_eq_bind (A : (Fin n → X × Bool) → PMF H) (z : Pool n X) :
    originalPoolOutput A z = (fairSelectorLaw n).bind fun s => A (fun i => z (i, s i)) := by
  simp only [originalPoolOutput, originalPoolJoint, PMF.map_bind, PMF.map_comp]
  have he (s : Selector n) : (Prod.snd ∘ Prod.mk s : H → H) = id := rfl
  simp only [he, PMF.map_id]

theorem originalPoolOutput_apply_real (A : (Fin n → X × Bool) → PMF H) (z : Pool n X) (h : H) :
    (originalPoolOutput A z h).toReal =
      selectorMean (fun s => (A (fun i => z (i, s i)) h).toReal) := by
  rw [originalPoolOutput_eq_bind, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · simp only [ENNReal.toReal_mul, fairSelectorLaw_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
      ← Finset.mul_sum, selectorMean, div_eq_inv_mul]
  · intro s _
    exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

/-- Independent sampling from the two true marginals of the original joint law. -/
noncomputable def originalPoolMarginalProduct (A : (Fin n → X × Bool) → PMF H) (z : Pool n X) : PMF (Selector n × H) :=
  ((originalPoolJoint A z).map Prod.fst).bind fun s => (originalPoolOutput A z).map (Prod.mk s)

@[simp] theorem originalPoolMarginalProduct_apply (A : (Fin n → X × Bool) → PMF H) (z : Pool n X) (s : Selector n) (h : H) :
    originalPoolMarginalProduct A z (s,h) =
      fairSelectorLaw n s * originalPoolOutput A z h := by
  classical
  rw [originalPoolMarginalProduct, originalPoolJoint_map_fst, PMF.bind_apply, tsum_eq_single s]
  · simp
  · intro t ht
    simp [Ne.symm ht]

/-- Every positive joint mass has positive mass under the product of its actual marginals. -/
theorem originalPoolJoint_support_subset (A : (Fin n → X × Bool) → PMF H) (z : Pool n X) :
    (originalPoolJoint A z).support ⊆ (originalPoolMarginalProduct A z).support := by
  rintro ⟨s,h⟩ hs
  rw [PMF.mem_support_iff, originalPoolJoint_apply, mul_ne_zero_iff] at hs
  rw [PMF.mem_support_iff, originalPoolMarginalProduct_apply, mul_ne_zero_iff]
  refine ⟨hs.1, ?_⟩
  have hm := (PMF.mem_support_map_iff Prod.snd (originalPoolJoint A z) h).2
    ⟨(s,h), by rwa [PMF.mem_support_iff, originalPoolJoint_apply, mul_ne_zero_iff], rfl⟩
  exact (PMF.mem_support_iff _ _).mp hm

/-- Every atom of the actual joint PMF uses the name of a full-pool representative. -/
theorem originalPoolJoint_supported [Nonempty H] [TraceOrder H] (hd : 0 < d) (hn : d ≤ n)
    (predict : H → X → Bool) (z : Pool n X) {sh : Selector n × H}
    (hs : sh ∈ (originalPoolJoint (properLearner hd hn predict) z).support) :
    ∃ v : TraceSpace predict (fun i => (z i).1), canonicalRep predict (fun i => (z i).1) v = sh.2 := by
  rw [PMF.mem_support_iff] at hs
  rcases sh with ⟨s,h⟩
  rw [originalPoolJoint_apply, mul_ne_zero_iff] at hs
  exact properLearner_supported hd hn predict (fun i => (z i).1) (fun i => (i,s i))
    (fun i => (z (i,s i)).2) ((PMF.mem_support_iff _ _).mpr hs.2)

/-- Mutual information as the exact discrete KL mass formula for the actual joint PMF and its
marginal product. The support inclusion above makes every nonzero summand finite. -/
noncomputable def originalPoolInformation (A : (Fin n → X × Bool) → PMF H) (z : Pool n X) : ℝ :=
  ∑' sh : Selector n × H, (originalPoolJoint A z sh).toReal *
    Real.log ((originalPoolJoint A z sh).toReal / (originalPoolMarginalProduct A z sh).toReal)

private theorem channelInfo_eq_log_ratio {A : Type*} [Fintype A] (p : Selector n → A → ℝ)
    (hp : ∀ s a, 0 ≤ p s a) :
    channelInfo p = selectorMean (fun s => ∑ a, p s a * Real.log (p s a / selectorMean (fun t => p t a))) := by
  unfold channelInfo
  rw [selectorMean_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  let q := selectorMean (fun s => p s a)
  have he (s : Selector n) : p s a * Real.log (p s a / q) = p s a * Real.log (p s a) - p s a * Real.log q := by
    by_cases h : p s a = 0
    · simp [h]
    have hq : q ≠ 0 := fun hq => h (eq_zero_of_selectorMean_eq_zero (fun t => hp t a) hq s)
    rw [Real.log_div h hq, mul_sub]
  change entropyGap (fun s => p s a) = selectorMean (fun s => p s a * Real.log (p s a / q))
  simp only [he, selectorMean_sub, selectorMean_mul_const, entropyGap, entropyTerm, q]

/-- Any common finite alphabet containing the names returned on a fixed pool
computes the exact mutual information of the whole output. -/
theorem originalPoolInformation_eq_channelInfo_of_embedding
    {V : Type*} [Fintype V] (A : (Fin n → X × Bool) → PMF H) (z : Pool n X) (rep : V ↪ H)
    (p : Selector n → V → ℝ) (hp : ∀ s v, 0 ≤ p s v)
    (hmass : ∀ (s : Selector n) v, (A (fun i => z (i,s i)) (rep v)).toReal = p s v)
    (hsupport : ∀ (s : Selector n) h, A (fun i => z (i,s i)) h ≠ 0 → ∃ v, rep v = h) :
    originalPoolInformation A z = channelInfo p := by
  symm
  classical
  let em : Selector n × V → Selector n × H := fun x => (x.1, rep x.2)
  let J := originalPoolJoint (A) z
  let Q := originalPoolMarginalProduct (A) z
  let f := fun sh : Selector n × H => (J sh).toReal * Real.log ((J sh).toReal / (Q sh).toReal)
  have he : Function.Injective em := by
    intro v w h
    have h₁ := congrArg (fun a : Selector n × H => a.1) h
    have h₂ := congrArg (fun a : Selector n × H => a.2) h
    exact Prod.ext h₁ (rep.injective h₂)
  have hf (sh : Selector n × H) (h : sh ∉ Finset.univ.image em) : f sh = 0 := by
    have hzero : J sh = 0 := by
      by_contra hnz
      have hs : A (fun i => z (i,sh.1 i)) sh.2 ≠ 0 := by
        rcases sh with ⟨s,g⟩
        change originalPoolJoint A z (s,g) ≠ 0 at hnz
        rw [originalPoolJoint_apply, mul_ne_zero_iff] at hnz
        exact hnz.2
      obtain ⟨v, hv⟩ := hsupport sh.1 sh.2 hs
      exact h (Finset.mem_image.mpr ⟨(sh.1,v), Finset.mem_univ _, Prod.ext rfl hv⟩)
    simp [f, hzero]
  let w : ℝ := (Fintype.card (Selector n) : ℝ)⁻¹
  have hw : w ≠ 0 := by unfold w; positivity
  have hR (s : Selector n) (v : V) : (J (em (s,v))).toReal = w * p s v := by
    change (originalPoolJoint (A) z (s,rep v)).toReal = _
    rw [originalPoolJoint_apply, ENNReal.toReal_mul, fairSelectorLaw_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, hmass]
  have hQ (s : Selector n) (v : V) : (Q (em (s,v))).toReal = w * selectorMean (fun t => p t v) := by
    change (originalPoolMarginalProduct (A) z (s,rep v)).toReal = _
    simp only [originalPoolMarginalProduct_apply, ENNReal.toReal_mul, fairSelectorLaw_apply, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, originalPoolOutput_apply_real, hmass, w]
  have hlog (s : Selector n) (v : V) : f (em (s,v)) = w * (p s v * Real.log (p s v / selectorMean fun t => p t v)) := by
    unfold f
    rw [hR, hQ, mul_div_mul_left _ _ hw, mul_assoc]
  change channelInfo p = ∑' sh, f sh
  rw [tsum_eq_sum (s := Finset.univ.image em) hf, Finset.sum_image (fun _ _ _ _ h => he h),
    Fintype.sum_prod_type, channelInfo_eq_log_ratio p hp]
  simp only [hlog, ← Finset.mul_sum, selectorMean, div_eq_inv_mul, w]

/-- The finite channel calculation is the discrete KL divergence of the actual hypothesis
and fair selector from the product of their actual marginal laws. -/
theorem originalPoolInformation_eq_poolInformation [Nonempty H] [TraceOrder H] (hd : 0 < d) (hn : d ≤ n)
    (predict : H → X → Bool) (z : Pool n X) :
    originalPoolInformation (properLearner hd hn predict) z = poolInformation hd hn predict z := by
  let x : Fin n × Bool → X := fun i => (z i).1
  let rep : TraceSpace predict x ↪ H := ⟨canonicalRep predict x, canonicalRep_injective predict x⟩
  apply originalPoolInformation_eq_channelInfo_of_embedding (properLearner hd hn predict) z rep
    (outputChannel hd hn predict z) (fun s v => (outputChannel_isLaw hd hn predict z s).1 v)
  · intro s v
    exact properLearner_mass hd hn predict x (fun i => (i,s i)) (fun i => (z (i,s i)).2) v
  · intro s h hs
    exact properLearner_supported hd hn predict x (fun i => (i,s i)) (fun i => (z (i,s i)).2)
      ((PMF.mem_support_iff _ _).mpr hs)

end AgnosticVC
end

-- ===== from sc/lean/Conjectures/AgnosticVC/PairedIntegral.lean =====
section
/-! An order-preserving transfer from a common-block deletion sum to the iid
selector experiment, counting both neighbors of each sample row. -/


open MeasureTheory SteinkeZakynthinou
open SteinkeZakynthinou.Learner (selectorMean)
open scoped BigOperators

namespace AgnosticVC

theorem integral_subtuple {I K Z : Type*} [Fintype I] [Fintype K] [MeasurableSpace Z]
    (D : Measure Z) [IsProbabilityMeasure D] (e : K → I) (he : Function.Injective e)
    {f : (K → Z) → ℝ} (hf : Integrable f (Measure.pi fun _ : K => D)) :
    (∫ z, f (z ∘ e) ∂Measure.pi (fun _ : I => D)) = ∫ z, f z ∂Measure.pi (fun _ : K => D) := by
  have mp := measurePreserving_subtuple D e he
  rw [← mp.map_eq] at hf ⊢
  exact (integral_map mp.measurable.aemeasurable hf.aestronglyMeasurable).symm

private theorem mean_integrable {n : ℕ} {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    (f : Selector n → Z → ℝ) (hf : ∀ s, Integrable (f s) μ) :
    Integrable (fun z => selectorMean (fun s => f s z)) μ := by
  unfold selectorMean
  exact (integrable_finsetSum _ (fun s _ => hf s)).div_const _

private theorem integral_mean {n : ℕ} {Z : Type*} [MeasurableSpace Z] {μ : Measure Z}
    (f : Selector n → Z → ℝ) (hf : ∀ s, Integrable (f s) μ) :
    (∫ z, selectorMean (fun s => f s z) ∂μ) = selectorMean (fun s => ∫ z, f s z ∂μ) := by
  unfold selectorMean
  rw [integral_div, integral_finsetSum _ (fun s _ => hf s)]

/-- All row unions have the same iid law. The two neighboring deletion positions
are counted at most twice, so even an order-dependent charge obeys this transfer. -/
theorem paired_integral_le_of_deletion_sum {Z : Type*} [MeasurableSpace Z] {n : ℕ}
    (D : Measure Z) [IsProbabilityMeasure D]
    (F : (Fin n × Bool → Z) → ℝ) (c : Fin (n+1) → (Fin (n+1) → Z) → ℝ)
    (hF : Integrable F (Measure.pi fun _ : Fin n × Bool => D))
    (hc : ∀ j, Integrable (c j) (Measure.pi fun _ : Fin (n+1) => D))
    (hc0 : ∀ j T, 0 ≤ c j T) {K : ℝ} (hK : ∀ T, ∑ j, c j T ≤ K)
    (hp : ∀ z, F z ≤ ∑ i : Fin n, selectorMean fun s =>
      2 * (c i.castSucc (z ∘ unionIndex i s) + c i.succ (z ∘ unionIndex i s))) :
    (∫ z, F z ∂Measure.pi (fun _ : Fin n × Bool => D)) ≤ 4 * K := by
  let ν := Measure.pi fun _ : Fin (n+1) => D
  let μ := Measure.pi fun _ : Fin n × Bool => D
  let a (j : Fin (n+1)) := ∫ T, c j T ∂ν
  let g (i : Fin n) (s : Selector n) (z : Fin n × Bool → Z) :=
    2 * (c i.castSucc (z ∘ unionIndex i s) + c i.succ (z ∘ unionIndex i s))
  have cInt (j : Fin (n+1)) (i : Fin n) (s : Selector n) :
      Integrable (fun z => c j (z ∘ unionIndex i s)) μ :=
    (measurePreserving_subtuple D _ (unionIndex_injective i s)).integrable_comp_of_integrable (hc j)
  have gi (i : Fin n) (s : Selector n) : Integrable (g i s) μ :=
    ((cInt i.castSucc i s).add (cInt i.succ i s)).const_mul 2
  have ig (i : Fin n) (s : Selector n) : (∫ z, g i s z ∂μ) = 2 * (a i.castSucc + a i.succ) := by
    dsimp only [g, a]
    rw [integral_const_mul, integral_add (f := fun z => c i.castSucc (z ∘ unionIndex i s))
      (g := fun z => c i.succ (z ∘ unionIndex i s)) (cInt _ _ _) (cInt _ _ _),
      integral_subtuple D _ (unionIndex_injective i s) (hc i.castSucc),
      integral_subtuple D _ (unionIndex_injective i s) (hc i.succ)]
  have hb : (∑ j, a j) ≤ K := by
    dsimp only [a]
    rw [← integral_finsetSum _ (fun j _ => hc j)]
    simpa [ν] using integral_mono (integrable_finsetSum _ (fun j _ => hc j)) (integrable_const K) hK
  calc
    (∫ z, F z ∂μ) ≤ ∫ z, ∑ i, selectorMean (fun s => g i s z) ∂μ :=
      integral_mono hF (integrable_finsetSum _ (fun i _ => mean_integrable _ (gi i))) hp
    _ = ∑ i : Fin n, 2 * (a i.castSucc + a i.succ) := by
      rw [integral_finsetSum _ (fun i _ => mean_integrable _ (gi i))]
      exact Finset.sum_congr rfl fun i _ => by rw [integral_mean _ (gi i)]; simp only [ig, selectorMean_const]
    _ ≤ 4 * K := by
      rw [← Finset.mul_sum]
      linarith [sum_adjacent_deletions_le a (fun i => integral_nonneg (hc0 i))]

end AgnosticVC
end

-- ===== from sc/lean/Conjectures/AgnosticVC/Mixtures.lean =====
section
/-! Squared Hellinger distance contracts when a shared random weight is hidden. -/


open MeasureTheory
open scoped BigOperators

namespace AgnosticVC

private theorem sqrt_affinity_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f g : Ω → ℝ} (hf : Measurable f) (hg : Measurable g)
    (hf0 : ∀ u, 0 ≤ f u) (hf1 : ∀ u, f u ≤ 1)
    (hg0 : ∀ u, 0 ≤ g u) (hg1 : ∀ u, g u ≤ 1) :
    (∫ u, Real.sqrt (f u) * Real.sqrt (g u) ∂μ) ≤
      Real.sqrt (∫ u, f u ∂μ) * Real.sqrt (∫ u, g u ∂μ) := by
  have lp (a : Ω → ℝ) (ham : Measurable a) (h1 : ∀ u, a u ≤ 1) :
      MemLp (fun u => Real.sqrt (a u)) (ENNReal.ofReal (2:ℝ)) μ := by
    apply MemLp.of_bound (Real.continuous_sqrt.measurable.comp ham).aestronglyMeasurable 1
    filter_upwards with u
    change ‖Real.sqrt (a u)‖ ≤ 1
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    simpa using Real.sqrt_le_sqrt (h1 u)
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ)
    (show (2:ℝ).HolderConjugate 2 by rw [Real.holderConjugate_iff]; norm_num)
    (Filter.Eventually.of_forall fun u => Real.sqrt_nonneg (f u))
    (Filter.Eventually.of_forall fun u => Real.sqrt_nonneg (g u)) (lp f hf hf1) (lp g hg hg1)
  rw [Real.sqrt_eq_rpow (∫ u, f u ∂μ), Real.sqrt_eq_rpow (∫ u, g u ∂μ)]
  simpa only [Real.rpow_two, Real.sq_sqrt (hf0 _), Real.sq_sqrt (hg0 _)] using h

/-- The law used to mix both channels can be continuous. -/
theorem hellingerSq_mixture_le {Ω α : Type*} [MeasurableSpace Ω] [Fintype α]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (p q : Ω → α → ℝ)
    (hp : ∀ u, IsLaw (p u)) (hq : ∀ u, IsLaw (q u))
    (mp : ∀ a, Measurable fun u => p u a) (mq : ∀ a, Measurable fun u => q u a) :
    hellingerSq (fun a => ∫ u, p u a ∂μ) (fun a => ∫ u, q u a ∂μ) ≤
      ∫ u, hellingerSq (p u) (q u) ∂μ := by
  have bounded (f : Ω → ℝ) (hf : Measurable f) (h0 : ∀ u, 0 ≤ f u) (h1 : ∀ u, f u ≤ 1) :
      Integrable f μ := Integrable.of_bound hf.aestronglyMeasurable 1
        (Filter.Eventually.of_forall fun u => (Real.norm_of_nonneg (h0 u)).le.trans (h1 u))
  have sqle (x : ℝ) (hx : x ≤ 1) : Real.sqrt x ≤ 1 := by
    simpa using Real.sqrt_le_sqrt hx
  have si (a : α) : Integrable (fun u => (Real.sqrt (p u a) - Real.sqrt (q u a))^2) μ := by
    apply bounded _ (((Real.continuous_sqrt.measurable.comp (mp a)).sub
      (Real.continuous_sqrt.measurable.comp (mq a))).pow_const 2)
      (fun u => sq_nonneg _)
    intro u
    have hx := sqle _ ((hp u).le_one a)
    have hy := sqle _ ((hq u).le_one a)
    have hm : |Real.sqrt (p u a) - Real.sqrt (q u a)| ≤ 1 :=
      abs_le.mpr ⟨by linarith [Real.sqrt_nonneg (p u a)], by linarith [Real.sqrt_nonneg (q u a)]⟩
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hm 2
  unfold hellingerSq
  rw [integral_finsetSum _ (fun a _ => si a)]
  apply Finset.sum_le_sum
  intro a _
  have pi := bounded _ (mp a) (fun u => (hp u).1 a) (fun u => (hp u).le_one a)
  have qi := bounded _ (mq a) (fun u => (hq u).1 a) (fun u => (hq u).le_one a)
  let pair := fun u => Real.sqrt (p u a) * Real.sqrt (q u a)
  have bi : Integrable pair μ := bounded pair
    ((Real.continuous_sqrt.measurable.comp (mp a)).mul (Real.continuous_sqrt.measurable.comp (mq a)))
    (fun u => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    (fun u => by
      simpa [pair] using (mul_le_mul (sqle _ ((hp u).le_one a)) (sqle _ ((hq u).le_one a))
        (Real.sqrt_nonneg _) zero_le_one))
  have hx (u : Ω) : (Real.sqrt (p u a) - Real.sqrt (q u a))^2 =
      p u a + q u a - 2 * pair u := by
    dsimp [pair]
    nlinarith [Real.sq_sqrt ((hp u).1 a), Real.sq_sqrt ((hq u).1 a)]
  simp_rw [hx]
  rw [integral_sub (f := fun u => p u a + q u a) (g := fun u => 2 * pair u) (pi.add qi) (bi.const_mul 2),
    integral_add (f := fun u => p u a) (g := fun u => q u a) pi qi, integral_const_mul]
  have h := sqrt_affinity_le (μ := μ) (mp a) (mq a) (fun u => (hp u).1 a) (fun u => (hp u).le_one a)
    (fun u => (hq u).1 a) (fun u => (hq u).le_one a)
  change (∫ u, pair u ∂μ) ≤ _ at h
  nlinarith [Real.sq_sqrt (integral_nonneg (μ := μ) fun u => (hp u).1 a),
             Real.sq_sqrt (integral_nonneg (μ := μ) fun u => (hq u).1 a)]

end AgnosticVC
end

-- ===== from sc/lean/Conjectures/AgnosticVC/DeletionCoupling.lean =====
section
/-! Couple all deletion laws by the same vector of continuous uniform weights. -/


open MeasureTheory
open scoped BigOperators

namespace AgnosticVC

variable {n : ℕ} {X H : Type*} [Nonempty H]

private theorem trace_cont {I : Type*} [Fintype I] [DecidableEq I] {σ : Schedule}
    (hτ : 0 < σ.temperature) (ha : ∀ j, 0 ≤ σ.coeff j) (predict : H → X → Bool)
    (x : I → X) (y : I → Bool) : Continuous (fun u : I → unitInterval =>
      traceLaw σ predict x y (weightDraw u)) := by
  apply (continuous_traceLaw hτ ha predict x y).comp
  unfold weightDraw
  fun_prop

theorem liftedDeletionCharge_le_shared {σ : Schedule} (hτ : 0 < σ.temperature)
    (ha : ∀ j, 0 ≤ σ.coeff j) (predict : H → X → Bool) (T : Fin (n+1) → X × Bool)
    (i : Fin (n+1))
    (lift : TraceSpace predict (Prod.fst ∘ T ∘ i.succAbove) → TraceSpace predict (Prod.fst ∘ T)) :
    liftedDeletionCharge σ predict T i lift ≤
      ∫ u, rawLiftedDeletionCharge σ predict T i lift (weightDraw u) ∂weightMeasure (Fin (n+1)) := by
  classical
  let x := fun j => (T j).1
  let y := fun j => (T j).2
  let e := i.succAbove
  let ext : TraceSpace predict (x ∘ e) → TraceSpace predict x := lift
  let ν := weightMeasure (Fin (n+1))
  let μ := weightMeasure (Fin n)
  let small := fun u : Fin n → unitInterval => traceLaw σ predict (x ∘ e) (y ∘ e) (weightDraw u)
  let p := fun u : Fin (n+1) → unitInterval => marginal ext (small (u ∘ e))
  let q := fun u : Fin (n+1) → unitInterval => traceLaw σ predict x y (weightDraw u)
  have ce : Continuous (fun u : Fin (n+1) → unitInterval => u ∘ e) :=
    continuous_pi fun j => continuous_apply (e j)
  have cs : Continuous small := trace_cont hτ ha predict (x ∘ e) (y ∘ e)
  have cp (a) : Continuous (fun u => p u a) := (continuous_marginal_apply ext a).comp (cs.comp ce)
  have cq : Continuous q := trace_cont hτ ha predict x y
  have intSmall (b) : Integrable (fun u => small u b) μ :=
    integrable_traceLaw hτ ha predict (x ∘ e) (y ∘ e) b
  have hsi (b) : Integrable (fun u => small (u ∘ e) b) ν :=
    (measurePreserving_subtuple (volume : Measure unitInterval) e
      (Fin.succAbove_right_injective (p := i))).integrable_comp_of_integrable (intSmall b)
  have massP (a) : (∫ u, p u a ∂ν) =
      marginal ext (learnedTraceMass σ predict (x ∘ e) (y ∘ e)) a := by
    dsimp only [p, marginal]
    rw [integral_finsetSum (f := fun b u => small (u ∘ e) b) _ (fun b _ => hsi b)]
    apply Finset.sum_congr rfl
    intro b _
    exact integral_subtuple (volume : Measure unitInterval) e (Fin.succAbove_right_injective (p := i)) (intSmall b)
  have H := hellingerSq_mixture_le ν p q
    (fun u => (traceLaw_isLaw σ predict (x ∘ e) (y ∘ e) _).marginal ext)
    (fun u => traceLaw_isLaw σ predict x y _)
    (fun a => (cp a).measurable) (fun a => ((continuous_apply a).comp cq).measurable)
  simp_rw [massP] at H
  exact H

theorem blockDeletionCharge_le_shared [TraceOrder H] {σ : Schedule} (hτ : 0 < σ.temperature)
    (ha : ∀ j, 0 ≤ σ.coeff j) (predict : H → X → Bool) (T : Fin (n+1) → X × Bool)
    (i : Fin (n+1)) : blockDeletionCharge σ predict T i ≤
      ∫ u, rawBlockDeletionCharge σ predict T i (weightDraw u) ∂weightMeasure (Fin (n+1)) :=
  liftedDeletionCharge_le_shared hτ ha predict T i (extendTrace predict (Prod.fst ∘ T) i.succAbove)

end AgnosticVC
end

-- ===== from sc/lean/Conjectures/AgnosticVC/OptimizerGradient.lean =====
section
open scoped BigOperators Topology

namespace AgnosticVC

variable {α β κ : Type*} [Fintype α] [Fintype κ]
variable {γ : κ → Type*} [∀ j, Fintype (γ j)]

theorem marginal_zero_of_no_preimage (r : α → β) (p : α → ℝ) {b : β}
    (hb : ¬ ∃ a, r a = b) : marginal r p b = 0 := by
  classical
  unfold marginal
  refine Finset.sum_eq_zero fun a ha => ?_
  exact False.elim (hb ⟨a, (Finset.mem_filter.mp ha).2⟩)

theorem marginal_weighted_sum [Fintype β] (r : α → β) (v : α → ℝ) (f : β → ℝ) :
    ∑ b, marginal r v b * f b = ∑ a, v a * f (r a) := by
  classical
  rw [← Finset.sum_fiberwise _ r (fun a => v a * f (r a))]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold marginal
  rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun a ha => by rw [(Finset.mem_filter.mp ha).2]

theorem marginal_line (r : α → β) (p v : α → ℝ) (t : ℝ) (b : β) :
    marginal r (fun a => p a + t * v a) b = marginal r p b + t * marginal r v b := by
  classical
  unfold marginal
  rw [Finset.sum_add_distrib, Finset.mul_sum]

/-- The loss gradient plus the derivatives of full and restricted negative entropies. -/
noncomputable def objectiveGradient (loss : α → ℝ) (τ : ℝ) (coeff : κ → ℝ)
    (restriction : ∀ j, α → γ j) (p : α → ℝ) (a : α) : ℝ :=
  loss a + τ * (Real.log (p a) + 1) +
    ∑ j, coeff j * (Real.log (marginal (restriction j) p (restriction j a)) + 1)

omit [∀ j, Fintype (γ j)] in
theorem expected_gradient_eq (loss : α → ℝ) (τ : ℝ) (coeff : κ → ℝ)
    (restriction : ∀ j, α → γ j) (p v : α → ℝ) :
    expected v (objectiveGradient loss τ coeff restriction p) = expected v loss +
      τ * expected v (fun a => Real.log (p a) + 1) +
      ∑ j, coeff j * expected v (fun a => Real.log (marginal (restriction j) p (restriction j a)) + 1) := by
  have h (f g : α → ℝ) : expected v (fun a => f a + g a) = expected v f + expected v g := by
    unfold expected
    simp only [mul_add, Finset.sum_add_distrib]
  have hc (c : ℝ) (f : α → ℝ) : expected v (fun a => c * f a) = c * expected v f := by
    unfold expected
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  unfold objectiveGradient
  rw [h, h, hc]
  congr 1
  calc
    expected v (fun a => ∑ j, coeff j * (Real.log (marginal (restriction j) p (restriction j a)) + 1)) =
        ∑ j, expected v (fun a => coeff j * (Real.log (marginal (restriction j) p (restriction j a)) + 1)) := by
      unfold expected
      rw [← Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
    _ = _ := Finset.sum_congr rfl fun j _ => hc _ _

private theorem hasDerivAt_affine (p v : ℝ) :
    HasDerivAt (fun t : ℝ => p + t * v) v 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).mul_const v).const_add p

private theorem hasDerivAt_entropy_line {p v : α → ℝ} (hp : ∀ a, 0 < p a) :
    HasDerivAt (fun t : ℝ => negEntropy (fun a => p a + t * v a))
      (∑ a, (Real.log (p a) + 1) * v a) 0 := by
  unfold negEntropy
  exact HasDerivAt.fun_sum fun a _ => by
    simpa only [Function.comp_def, zero_mul, add_zero] using
      (Real.hasDerivAt_mul_log (by simpa using (hp a).ne' : p a + 0 * v a ≠ 0)).comp 0
        (hasDerivAt_affine (p a) (v a))

private theorem hasDerivAt_marginal_entropy_line [Fintype β] (r : α → β)
    {p v : α → ℝ} (hp : ∀ a, 0 < p a) :
    HasDerivAt (fun t : ℝ => negEntropy (marginal r (fun a => p a + t * v a)))
      (∑ a, v a * (Real.log (marginal r p (r a)) + 1)) 0 := by
  rw [← marginal_weighted_sum r v (fun b => Real.log (marginal r p b) + 1)]
  simp only [negEntropy, marginal_line]
  exact HasDerivAt.fun_sum fun b _ => by
    by_cases hb : ∃ a, r a = b
    · obtain ⟨a, rfl⟩ := hb
      have hb := (marginal_pos r hp a).ne'
      simpa only [Function.comp_def, zero_mul, mul_zero, add_zero, mul_comm] using
        (Real.hasDerivAt_mul_log (by simpa using hb : marginal r p (r a) +
          0 * marginal r v (r a) ≠ 0)).comp 0
          (hasDerivAt_affine (marginal r p (r a)) (marginal r v (r a)))
    · simp only [marginal_zero_of_no_preimage r _ hb, mul_zero, add_zero, zero_mul]
      exact hasDerivAt_const _ _

theorem hasDerivAt_objective_line (loss : α → ℝ) (τ : ℝ) (coeff : κ → ℝ)
    (restriction : ∀ j, α → γ j) {p v : α → ℝ} (hp : ∀ a, 0 < p a) :
    HasDerivAt (fun t : ℝ => objective loss τ coeff restriction (fun a => p a + t * v a))
      (expected v (objectiveGradient loss τ coeff restriction p)) 0 := by
  have h₁ : HasDerivAt (fun t : ℝ => expected (fun a => p a + t * v a) loss)
      (expected v loss) 0 :=
    HasDerivAt.fun_sum fun a _ => (hasDerivAt_affine _ _).mul_const (loss a)
  have he : (∑ a, (Real.log (p a) + 1) * v a) =
      expected v (fun a => Real.log (p a) + 1) := by
    unfold expected
    exact Finset.sum_congr rfl fun a _ => mul_comm _ _
  have h₂ := ((hasDerivAt_entropy_line (v := v) hp).congr_deriv he).const_mul τ
  have h₃ := HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) =>
    (hasDerivAt_marginal_entropy_line (restriction j) (v := v) hp).const_mul (coeff j)
  refine ((h₁.add h₂).add h₃).congr_deriv ?_
  rw [expected_gradient_eq]
  rfl

/-- The gradient at a positive optimum vanishes in every zero-mass direction. -/
theorem minimizer_stationary {loss : α → ℝ} {τ : ℝ} {coeff : κ → ℝ}
    {restriction : ∀ j, α → γ j} {p : α → ℝ} (hp : IsLaw p) (hpos : ∀ a, 0 < p a)
    (hmin : ∀ q, IsLaw q → objective loss τ coeff restriction p ≤
      objective loss τ coeff restriction q) (v : α → ℝ) (hv : ∑ a, v a = 0) :
    expected v (objectiveGradient loss τ coeff restriction p) = 0 := by
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, ∀ a, 0 < p a + t * v a := by
    rw [Filter.eventually_all]
    intro a
    have hc : Continuous (fun t : ℝ => p a + t * v a) := by fun_prop
    exact hc.continuousAt.eventually_const_lt (by simpa using hpos a)
  have hlocal : IsLocalMin
      (fun t : ℝ => objective loss τ coeff restriction (fun a => p a + t * v a)) 0 := by
    filter_upwards [hnear] with t ht
    have h := hmin (fun a => p a + t * v a) ⟨fun a => (ht a).le,
      by simp [Finset.sum_add_distrib, ← Finset.mul_sum, hp.2, hv]⟩
    simpa only [zero_mul, add_zero] using h
  exact hlocal.hasDerivAt_eq_zero (hasDerivAt_objective_line loss τ coeff restriction hpos)

/-- The first-order condition also means that all gradient coordinates are equal. -/
theorem minimizer_gradient_constant {loss : α → ℝ} {τ : ℝ} {coeff : κ → ℝ}
    {restriction : ∀ j, α → γ j} {p : α → ℝ} (hp : IsLaw p) (hpos : ∀ a, 0 < p a)
    (hmin : ∀ q, IsLaw q → objective loss τ coeff restriction p ≤
      objective loss τ coeff restriction q) (a b : α) :
    objectiveGradient loss τ coeff restriction p a = objectiveGradient loss τ coeff restriction p b := by
  have h := minimizer_stationary hp hpos hmin (fun x => atom a x - atom b x)
    (by simp [Finset.sum_sub_distrib, (isLaw_atom a).2, (isLaw_atom b).2])
  simp only [expected, sub_mul, Finset.sum_sub_distrib] at h
  change expected (atom a) (objectiveGradient loss τ coeff restriction p) -
    expected (atom b) (objectiveGradient loss τ coeff restriction p) = 0 at h
  simpa only [expected_atom, sub_eq_zero] using h

/-- Finite relative entropy. This formula is used with a positive reference law. -/
noncomputable def relativeEntropy (q p : α → ℝ) : ℝ := ∑ a, q a * Real.log (q a / p a)

private theorem mul_log_bregman (x y : ℝ) (hy : y ≠ 0) :
    x * Real.log x - y * Real.log y - (x - y) * (Real.log y + 1) =
      x * Real.log (x / y) + y - x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp; ring
  · rw [Real.log_div hx hy]; ring

private theorem negEntropy_bregman {p q : α → ℝ} (hp : IsLaw p) (hq : IsLaw q)
    (hpos : ∀ a, 0 < p a) :
    negEntropy q - negEntropy p - expected (fun a => q a - p a) (fun a => Real.log (p a) + 1) =
      relativeEntropy q p := by
  unfold negEntropy expected relativeEntropy
  simp_rw [← Finset.sum_sub_distrib, mul_log_bregman _ _ (hpos _).ne',
    Finset.sum_sub_distrib, Finset.sum_add_distrib, hp.2, hq.2, add_sub_cancel_right]

private theorem marginal_bregman_nonneg [Fintype β] (r : α → β)
    {p q : α → ℝ} (hq : IsLaw q) (hpos : ∀ a, 0 < p a) :
    0 ≤ negEntropy (marginal r q) - negEntropy (marginal r p) -
      expected (fun a => q a - p a) (fun a => Real.log (marginal r p (r a)) + 1) := by
  unfold negEntropy expected
  rw [← marginal_weighted_sum r (fun a => q a - p a) (fun b => Real.log (marginal r p b) + 1),
    ← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_nonneg fun b _ => ?_
  have he : marginal r (fun a => q a - p a) b = marginal r q b - marginal r p b := by
    classical
    unfold marginal
    rw [Finset.sum_sub_distrib]
  rw [he]
  by_cases hb : ∃ a, r a = b
  · obtain ⟨a, rfl⟩ := hb
    linarith [mul_log_support ((hq.marginal r).1 (r a)) (marginal_pos r hpos a)]
  · simp [marginal_zero_of_no_preimage r _ hb]

/-- The full-entropy term contributes its entire relative entropy to the objective remainder. -/
theorem objective_bregman {loss : α → ℝ} {τ : ℝ} {coeff : κ → ℝ}
    {restriction : ∀ j, α → γ j} {p q : α → ℝ} (hc : ∀ j, 0 ≤ coeff j)
    (hp : IsLaw p) (hq : IsLaw q) (hpos : ∀ a, 0 < p a) :
    τ * relativeEntropy q p + expected (fun a => q a - p a)
      (objectiveGradient loss τ coeff restriction p) ≤
      objective loss τ coeff restriction q - objective loss τ coeff restriction p := by
  have hfull := congrArg (τ * ·) (negEntropy_bregman hp hq hpos)
  have hparts := Finset.sum_nonneg fun j (_ : j ∈ Finset.univ) =>
    mul_nonneg (hc j) (marginal_bregman_nonneg (restriction j) hq hpos)
  rw [expected_gradient_eq]
  have hl : expected (fun a => q a - p a) loss = expected q loss - expected p loss := by
    simp only [expected, sub_mul, Finset.sum_sub_distrib]
  rw [hl]
  unfold objective
  simp only [mul_sub] at hfull hparts
  simp only [Finset.sum_sub_distrib] at hparts
  linarith only [hfull, hparts]

/-- At an interior optimum the linear part vanishes on another probability law. -/
theorem minimizer_relativeEntropy_le_gap {loss : α → ℝ} {τ : ℝ} {coeff : κ → ℝ}
    {restriction : ∀ j, α → γ j} {p q : α → ℝ} (hc : ∀ j, 0 ≤ coeff j)
    (hp : IsLaw p) (hq : IsLaw q) (hpos : ∀ a, 0 < p a)
    (hmin : ∀ r, IsLaw r → objective loss τ coeff restriction p ≤
      objective loss τ coeff restriction r) :
    τ * relativeEntropy q p ≤ objective loss τ coeff restriction q -
      objective loss τ coeff restriction p := by
  have hs := minimizer_stationary hp hpos hmin (fun a => q a - p a)
    (by simp [Finset.sum_sub_distrib, hp.2, hq.2])
  simpa only [hs, add_zero] using objective_bregman (loss := loss) (τ := τ) (restriction := restriction) hc hp hq hpos

theorem relativeEntropy_nonneg {p q : α → ℝ} (hp : IsLaw p) (hq : IsLaw q)
    (hpos : ∀ a, 0 < p a) : 0 ≤ relativeEntropy q p := by
  have h := Finset.sum_nonneg fun a (_ : a ∈ Finset.univ) =>
    sub_nonneg.mpr (mul_log_support (hq.1 a) (hpos a))
  have he (a : α) : q a * Real.log (q a) -
      (p a * Real.log (p a) + (Real.log (p a) + 1) * (q a - p a)) =
      q a * Real.log (q a / p a) + p a - q a := by
    rw [← mul_log_bregman _ _ (hpos a).ne']
    ring
  simpa only [he, Finset.sum_add_distrib, Finset.sum_sub_distrib, hp.2, hq.2,
    add_sub_cancel_right, relativeEntropy] using h

/-- A positive law with constant gradient minimizes the objective. -/
theorem minimizes_of_gradient_constant {loss : α → ℝ} {τ : ℝ} {coeff : κ → ℝ}
    {restriction : ∀ j, α → γ j} {p : α → ℝ} {c : ℝ} (hτ : 0 ≤ τ)
    (hc : ∀ j, 0 ≤ coeff j) (hp : IsLaw p) (hpos : ∀ a, 0 < p a)
    (hg : ∀ a, objectiveGradient loss τ coeff restriction p a = c) (q : α → ℝ)
    (hq : IsLaw q) : objective loss τ coeff restriction p ≤ objective loss τ coeff restriction q := by
  have hb := objective_bregman (loss := loss) (τ := τ) (restriction := restriction) hc hp hq hpos
  have hs : expected (fun a => q a - p a) (objectiveGradient loss τ coeff restriction p) = 0 := by
    simp only [expected, hg, ← Finset.sum_mul, Finset.sum_sub_distrib, hp.2, hq.2, sub_self, zero_mul]
  rw [hs, add_zero] at hb
  exact sub_nonneg.mp ((mul_nonneg hτ (relativeEntropy_nonneg hp hq hpos)).trans hb)

end AgnosticVC
end

-- ===== from sc/lean/Conjectures/AgnosticVC/OptimizerSensitivity.lean =====
section
open scoped BigOperators Topology
open Filter

namespace AgnosticVC

variable {α β κ : Type*} [Fintype α] [Fintype κ]
variable {γ : κ → Type*} [∀ j, Fintype (γ j)]

/-- The Hessian of the full and restricted negative entropy in mass coordinates. -/
noncomputable def entropyHessian (τ : ℝ) (coeff : κ → ℝ) (restriction : ∀ j, α → γ j)
    (p v : α → ℝ) (a : α) : ℝ :=
  τ * (v a / p a) + ∑ j, coeff j *
    (marginal (restriction j) v (restriction j a) / marginal (restriction j) p (restriction j a))

/-- The Hessian quadratic form is the sum of nonnegative full and restricted forms. -/
theorem entropyHessian_quadratic (τ : ℝ) (coeff : κ → ℝ)
    (restriction : ∀ j, α → γ j) (p v : α → ℝ) :
    expected v (entropyHessian τ coeff restriction p v) =
      τ * (∑ a, (v a)^2 / p a) + ∑ j, coeff j *
        (∑ b, (marginal (restriction j) v b)^2 / marginal (restriction j) p b) := by
  unfold expected entropyHessian
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm (f := fun a j => v a * (coeff j *
    (marginal (restriction j) v (restriction j a) / marginal (restriction j) p (restriction j a))))]
  congr 1
  · exact Finset.sum_congr rfl fun a _ => by ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    have h := marginal_weighted_sum (restriction j) v
      (fun b => marginal (restriction j) v b / marginal (restriction j) p b)
    have he (b : γ j) : marginal (restriction j) v b *
        (marginal (restriction j) v b / marginal (restriction j) p b) =
        (marginal (restriction j) v b)^2 / marginal (restriction j) p b := by ring
    simp only [he] at h
    calc
      _ = coeff j * (∑ a, v a * (marginal (restriction j) v (restriction j a) /
            marginal (restriction j) p (restriction j a))) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
      _ = _ := by rw [← h, Finset.mul_sum]

theorem entropyHessian_lower {τ : ℝ} {coeff : κ → ℝ} (restriction : ∀ j, α → γ j)
    {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (hc : ∀ j, 0 ≤ coeff j) (v : α → ℝ) :
    τ * (∑ a, (v a)^2 / p a) ≤ expected v (entropyHessian τ coeff restriction p v) := by
  rw [entropyHessian_quadratic]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => mul_nonneg (hc j)
    (Finset.sum_nonneg fun b _ => div_nonneg (sq_nonneg _) (marginal_nonneg _ hp b)))

/-- The part of the derivative of a gradient supplied by changes in the objective. -/
noncomputable def gradientForcing (lossRate : α → ℝ) (coeffRate : κ → ℝ)
    (restriction : ∀ j, α → γ j) (p : α → ℝ) (a : α) : ℝ :=
  lossRate a + ∑ j, coeffRate j * (Real.log (marginal (restriction j) p (restriction j a)) + 1)

variable (loss lossRate : α → ℝ) (τ : ℝ) (coeff coeffRate : κ → ℝ)
variable (restriction : ∀ j, α → γ j)

/-- The stationarity map varies the parameter, multiplier and law simultaneously. -/
private noncomputable def stationarityMap (x : ℝ × ℝ × (α → ℝ)) : ℝ × ℝ × (α → ℝ) :=
  (x.1, ∑ a, x.2.2 a,
    fun a => objectiveGradient (fun a => loss a + x.1 * lossRate a) τ
      (fun j => coeff j + x.1 * coeffRate j) restriction x.2.2 a - x.2.1)

omit [∀ j, Fintype (γ j)] in
private theorem stationarityMap_contDiffAt (x : ℝ × ℝ × (α → ℝ))
    (hp : ∀ a, 0 < x.2.2 a) :
    ContDiffAt ℝ 1 (stationarityMap loss lossRate τ coeff coeffRate restriction) x := by
  classical
  apply ContDiffAt.prodMk (by fun_prop)
  apply ContDiffAt.prodMk (by fun_prop)
  rw [contDiffAt_pi]
  intro a
  unfold objectiveGradient
  have hlog : ContDiffAt ℝ 1 (fun y : ℝ × ℝ × (α → ℝ) => Real.log (y.2.2 a)) x :=
    (show ContDiffAt ℝ 1 (fun y : ℝ × ℝ × (α → ℝ) => y.2.2 a) x by fun_prop).log (hp a).ne'
  have hpart (j : κ) : ContDiffAt ℝ 1
      (fun y : ℝ × ℝ × (α → ℝ) =>
        Real.log (marginal (restriction j) y.2.2 (restriction j a))) x := by
    have hm : ContDiffAt ℝ 1 (fun y : ℝ × ℝ × (α → ℝ) =>
        marginal (restriction j) y.2.2 (restriction j a)) x := by
      unfold marginal
      fun_prop
    exact hm.log (marginal_pos (restriction j) hp a).ne'
  fun_prop

private theorem affineLine_deriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x v : E) :
    HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x

private theorem affineReal_deriv (x v : ℝ) : HasDerivAt (fun t : ℝ => x + t * v) v 0 :=
  affineLine_deriv x v

omit [∀ j, Fintype (γ j)] in
private theorem stationarityMap_line (x v : ℝ × ℝ × (α → ℝ)) (hp : ∀ a, 0 < x.2.2 a) :
    HasDerivAt (fun t : ℝ => stationarityMap loss lossRate τ coeff coeffRate restriction (x + t • v))
      (v.1, ∑ a, v.2.2 a,
        fun a => v.1 * gradientForcing lossRate coeffRate restriction x.2.2 a +
          entropyHessian τ (fun j => coeff j + x.1 * coeffRate j) restriction x.2.2 v.2.2 a - v.2.1) 0 := by
  apply HasDerivAt.prodMk (affineReal_deriv _ _)
  apply HasDerivAt.prodMk (HasDerivAt.fun_sum fun a _ => affineReal_deriv _ _)
  apply hasDerivAt_pi.mpr
  intro a
  simp only [objectiveGradient, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul, Pi.add_apply, Pi.smul_apply]
  have hl : HasDerivAt (fun t : ℝ => loss a + (x.1 + t * v.1) * lossRate a)
      (v.1 * lossRate a) 0 := ((affineReal_deriv _ _).mul_const _).const_add _
  have hf : HasDerivAt (fun t : ℝ => τ * (Real.log (x.2.2 a + t * v.2.2 a) + 1))
      (τ * (v.2.2 a / x.2.2 a)) 0 := by
    simpa only [zero_mul, add_zero] using
      (((affineReal_deriv (x.2.2 a) (v.2.2 a)).log (by simpa using (hp a).ne')).add_const 1).const_mul τ
  have hr (j : κ) : HasDerivAt (fun t : ℝ => (coeff j + (x.1 + t * v.1) * coeffRate j) *
      (Real.log (marginal (restriction j) (fun b => x.2.2 b + t * v.2.2 b) (restriction j a)) + 1))
      ((v.1 * coeffRate j) * (Real.log (marginal (restriction j) x.2.2 (restriction j a)) + 1) +
        (coeff j + x.1 * coeffRate j) * (marginal (restriction j) v.2.2 (restriction j a) /
          marginal (restriction j) x.2.2 (restriction j a))) 0 := by
    simp only [marginal_line]
    have hleft := ((affineReal_deriv x.1 v.1).mul_const (coeffRate j)).const_add (coeff j)
    have hright := ((affineReal_deriv (marginal (restriction j) x.2.2 (restriction j a))
      (marginal (restriction j) v.2.2 (restriction j a))).log
      (by simpa using (marginal_pos (restriction j) hp a).ne')).add_const 1
    convert hleft.mul hright using 1
    all_goals try (with_reducible_and_instances rfl)
    simp only [zero_mul, add_zero]
  refine (((hl.add hf).add (HasDerivAt.fun_sum fun j (_ : j ∈ Finset.univ) => hr j)).sub
    (affineReal_deriv x.2.1 v.2.1)).congr_deriv ?_
  unfold entropyHessian gradientForcing
  rw [mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  have he : (∑ j, v.1 * (coeffRate j *
        (Real.log (marginal (restriction j) x.2.2 (restriction j a)) + 1))) =
      ∑ j, v.1 * coeffRate j * (Real.log (marginal (restriction j) x.2.2 (restriction j a)) + 1) :=
    Finset.sum_congr rfl fun j _ => (mul_assoc _ _ _).symm
  rw [he]
  ring

omit [∀ j, Fintype (γ j)] in
private theorem stationarityMap_fderiv (x v : ℝ × ℝ × (α → ℝ)) (hp : ∀ a, 0 < x.2.2 a) :
    fderiv ℝ (stationarityMap loss lossRate τ coeff coeffRate restriction) x v =
      (v.1, ∑ a, v.2.2 a,
        fun a => v.1 * gradientForcing lossRate coeffRate restriction x.2.2 a +
          entropyHessian τ (fun j => coeff j + x.1 * coeffRate j) restriction x.2.2 v.2.2 a - v.2.1) := by
  have hf := (stationarityMap_contDiffAt loss lossRate τ coeff coeffRate restriction x hp).differentiableAt
    (by norm_num)
  have hg : HasFDerivAt (stationarityMap loss lossRate τ coeff coeffRate restriction)
      (fderiv ℝ (stationarityMap loss lossRate τ coeff coeffRate restriction) x) (x + (0 : ℝ) • v) := by
    simpa only [zero_smul, add_zero] using hf.hasFDerivAt
  have hd := hg.comp_hasDerivAt 0 (affineLine_deriv x v)
  exact hd.unique (stationarityMap_line loss lossRate τ coeff coeffRate restriction x v hp)

private theorem stationarityMap_fderiv_injective [Nonempty α] (x : ℝ × ℝ × (α → ℝ))
    (hp : ∀ a, 0 < x.2.2 a) (hτ : 0 < τ) (hc : ∀ j, 0 ≤ coeff j + x.1 * coeffRate j) :
    Function.Injective (fderiv ℝ (stationarityMap loss lossRate τ coeff coeffRate restriction) x) := by
  let D := fderiv ℝ (stationarityMap loss lossRate τ coeff coeffRate restriction) x
  have hk (v : ℝ × ℝ × (α → ℝ)) (hv : D v = 0) : v = 0 := by
    rw [show D v = _ from stationarityMap_fderiv loss lossRate τ coeff coeffRate restriction x v hp] at hv
    have hparam : v.1 = 0 := congrArg Prod.fst hv
    have hsum : ∑ a, v.2.2 a = 0 := congrArg (fun y : ℝ × ℝ × (α → ℝ) => y.2.1) hv
    have hgrad (a : α) : entropyHessian τ (fun j => coeff j + x.1 * coeffRate j)
        restriction x.2.2 v.2.2 a = v.2.1 := by
      have h := congrArg (fun y : ℝ × ℝ × (α → ℝ) => y.2.2 a) hv
      simpa [hparam, sub_eq_zero] using h
    have hdot : expected v.2.2 (entropyHessian τ (fun j => coeff j + x.1 * coeffRate j)
        restriction x.2.2 v.2.2) = 0 := by
      simp [expected, hgrad, ← Finset.sum_mul, hsum]
    have hlow := entropyHessian_lower (τ := τ) restriction (fun a => (hp a).le) hc v.2.2
    rw [hdot] at hlow
    have hmass (a : α) : v.2.2 a = 0 := by
      have ha : (v.2.2 a)^2 / x.2.2 a ≤ ∑ b, (v.2.2 b)^2 / x.2.2 b :=
        Finset.single_le_sum (fun b _ => div_nonneg (sq_nonneg _) (hp b).le) (Finset.mem_univ a)
      have hz := ha.trans (nonpos_of_mul_nonpos_right hlow hτ)
      have hs : (v.2.2 a)^2 ≤ 0 := by
        rwa [div_le_iff₀ (hp a), zero_mul] at hz
      nlinarith
    have hmul : v.2.1 = 0 := by
      let a : α := Classical.choice inferInstance
      have hz := hgrad a
      rw [show v.2.2 = 0 from funext hmass] at hz
      simpa [entropyHessian, marginal] using hz.symm
    exact Prod.ext hparam (Prod.ext hmul (funext hmass))
  intro y z hyz
  apply sub_eq_zero.mp
  exact hk (y - z) (by rw [map_sub, hyz, sub_self])

private theorem optimizer_regularWithinAt [Nonempty α] {s : Set ℝ} {w : ℝ} (hw : w ∈ s)
    (hτ : 0 < τ) (hc : ∀ u ∈ s, ∀ j, 0 ≤ coeff j + u * coeffRate j) :
    let p := fun u => optimizer (fun a => loss a + u * lossRate a) τ
      (fun j => coeff j + u * coeffRate j) restriction
    ContDiffWithinAt ℝ 1 p s w ∧
    ∃ v : α → ℝ, ∃ c : ℝ, HasDerivWithinAt p v s w ∧ (∑ a, v a = 0) ∧
      ∀ a, entropyHessian τ (fun j => coeff j + w * coeffRate j) restriction (p w) v a +
        gradientForcing lossRate coeffRate restriction (p w) a = c := by
  intro p
  let lw := fun a => loss a + w * lossRate a
  let cw := fun j => coeff j + w * coeffRate j
  let a₀ : α := Classical.choice inferInstance
  let c := objectiveGradient lw τ cw restriction (p w) a₀
  let x : ℝ × ℝ × (α → ℝ) := (w, c, p w)
  let F := stationarityMap loss lossRate τ coeff coeffRate restriction
  let y := fun u : ℝ => (u, (1 : ℝ), (0 : α → ℝ))
  have hp : ∀ a, 0 < p w a := optimizer_pos lw restriction hτ (hc w hw)
  have hsum : ∑ a, p w a = 1 := (optimizer_isLaw lw τ cw restriction).2
  have hs (a : α) : objectiveGradient lw τ cw restriction (p w) a = c :=
    minimizer_gradient_constant (optimizer_isLaw lw τ cw restriction) hp
      (optimizer_min lw τ cw restriction) a a₀
  have hFx : F x = y w := by
    exact Prod.ext rfl (Prod.ext hsum (funext fun a => sub_eq_zero.mpr (hs a)))
  let D := fderiv ℝ F x
  have hDinj : Function.Injective D :=
    stationarityMap_fderiv_injective loss lossRate τ coeff coeffRate restriction x hp hτ (hc w hw)
  have hDsurj : Function.Surjective D :=
    LinearMap.surjective_of_injective (f := D.toLinearMap) hDinj
  let e := (LinearEquiv.ofBijective D.toLinearMap ⟨hDinj, hDsurj⟩).toContinuousLinearEquiv
  have hcd : ContDiffAt ℝ 1 F x :=
    stationarityMap_contDiffAt loss lossRate τ coeff coeffRate restriction x hp
  have hstrict : HasStrictFDerivAt F (e : (ℝ × ℝ × (α → ℝ)) →L[ℝ] _) x :=
    hcd.hasStrictFDerivAt' (hcd.differentiableAt (by norm_num)).hasFDerivAt (by norm_num)
  have hFd : HasFDerivAt F (e : (ℝ × ℝ × (α → ℝ)) →L[ℝ] _) x := hstrict.hasFDerivAt
  have hcdInv : ContDiffAt ℝ 1 (hstrict.localInverse F e x) (y w) := by
    rw [← hFx]
    exact hcd.to_localInverse hFd (by norm_num)
  let z := fun u => hstrict.localInverse F e x (y u)
  have hzw : z w = x := by
    dsimp [z]
    rw [← hFx]
    exact hstrict.localInverse_apply_image
  have hyD : HasDerivAt y (1, 0, 0) w :=
    (hasDerivAt_id w).prodMk ((hasDerivAt_const w (1 : ℝ)).prodMk (hasDerivAt_const w (0 : α → ℝ)))
  have hzD : HasDerivAt z (e.symm (1, 0, 0)) w :=
    (hFx ▸ hstrict.to_localInverse.hasFDerivAt).comp_hasDerivAt w hyD
  have heq : (fun u => (z u).2.2) =ᶠ[𝓝[s] w] p := by
    have hFz : ∀ᶠ u in 𝓝 w, F (z u) = y u := hyD.continuousAt.tendsto.eventually (hFx ▸ hstrict.eventually_right_inverse)
    have hpos : ∀ᶠ u in 𝓝 w, ∀ a, 0 < (z u).2.2 a := by
      rw [Filter.eventually_all]
      intro a
      have hcont : ContinuousAt (fun u => (z u).2.2 a) w := by
        exact (continuous_apply a).continuousAt.comp (hzD.continuousAt.snd.snd)
      apply hcont.eventually_const_lt
      change 0 < (z w).2.2 a
      rw [hzw]
      exact hp a
    filter_upwards [hFz.filter_mono nhdsWithin_le_nhds, hpos.filter_mono nhdsWithin_le_nhds,
      self_mem_nhdsWithin] with u hu hpu hus
    have hparam : (z u).1 = u := congrArg Prod.fst hu
    have htotal : ∑ a, (z u).2.2 a = 1 := congrArg (fun y : ℝ × ℝ × (α → ℝ) => y.2.1) hu
    have hgrad (a : α) : objectiveGradient (fun a => loss a + u * lossRate a) τ
        (fun j => coeff j + u * coeffRate j) restriction (z u).2.2 a = (z u).2.1 := by
      have h := congrArg (fun y : ℝ × ℝ × (α → ℝ) => y.2.2 a) hu
      change objectiveGradient (fun a => loss a + (z u).1 * lossRate a) τ
        (fun j => coeff j + (z u).1 * coeffRate j) restriction (z u).2.2 a - (z u).2.1 = 0 at h
      rw [hparam, sub_eq_zero] at h
      exact h
    have hzu : IsLaw (z u).2.2 := ⟨fun a => (hpu a).le, htotal⟩
    have hcu := hc u hus
    exact minimizer_unique hτ hcu hzu (optimizer_isLaw _ _ _ _)
      (minimizes_of_gradient_constant hτ.le hcu hzu hpu hgrad) (optimizer_min _ _ _ _)
  let u' := e.symm (1, 0, 0)
  let π := (ContinuousLinearMap.snd ℝ ℝ (α → ℝ)).comp
    (ContinuousLinearMap.snd ℝ ℝ (ℝ × (α → ℝ)))
  have hd : HasDerivAt (fun u => (z u).2.2) u'.2.2 w :=
    π.hasFDerivAt.comp_hasDerivAt w hzD
  have hlin : D u' = (1, 0, 0) := e.apply_symm_apply _
  rw [show D u' = _ from stationarityMap_fderiv loss lossRate τ coeff coeffRate restriction x u' hp] at hlin
  have hdir : u'.1 = 1 := congrArg Prod.fst hlin
  have hcy : ContDiffAt ℝ 1 y w := by dsimp [y]; fun_prop
  have hcz : ContDiffAt ℝ 1 z w := hcdInv.comp w hcy
  have hcp : ContDiffAt ℝ 1 (fun u => (z u).2.2) w := hcz.snd.snd
  refine ⟨hcp.contDiffWithinAt.congr_of_eventuallyEq_of_mem heq.symm hw,
    u'.2.2, u'.2.1, hd.hasDerivWithinAt.congr_of_eventuallyEq_of_mem heq.symm hw,
    congrArg (fun y : ℝ × ℝ × (α → ℝ) => y.2.1) hlin, ?_⟩
  intro a
  have h := congrArg (fun y : ℝ × ℝ × (α → ℝ) => y.2.2 a) hlin
  simpa [x, hdir, add_comm, sub_eq_zero] using h

/-- An affine path of losses and restriction weights has a differentiable interior optimizer.
The derivative satisfies the differentiated optimality equation. The set `s` can be a closed
interpolation interval, so coefficients may become zero at its endpoints. -/
theorem optimizer_hasDerivWithinAt [Nonempty α] {s : Set ℝ} {w : ℝ} (hw : w ∈ s)
    (hτ : 0 < τ) (hc : ∀ u ∈ s, ∀ j, 0 ≤ coeff j + u * coeffRate j) :
    let p := fun u => optimizer (fun a => loss a + u * lossRate a) τ
      (fun j => coeff j + u * coeffRate j) restriction
    ∃ v : α → ℝ, ∃ c : ℝ, HasDerivWithinAt p v s w ∧ (∑ a, v a = 0) ∧
      ∀ a, entropyHessian τ (fun j => coeff j + w * coeffRate j) restriction (p w) v a +
        gradientForcing lossRate coeffRate restriction (p w) a = c :=
  (optimizer_regularWithinAt loss lossRate τ coeff coeffRate restriction hw hτ hc).2

/-- The optimizer varies continuously differentiably along every admissible affine path. -/
theorem optimizer_contDiffOn [Nonempty α] {s : Set ℝ} (hτ : 0 < τ)
    (hc : ∀ u ∈ s, ∀ j, 0 ≤ coeff j + u * coeffRate j) :
    ContDiffOn ℝ 1 (fun u => optimizer (fun a => loss a + u * lossRate a) τ
      (fun j => coeff j + u * coeffRate j) restriction) s :=
  fun _ hw => (optimizer_regularWithinAt loss lossRate τ coeff coeffRate restriction hw hτ hc).1

end AgnosticVC
end

-- ===== from sc/lean/Conjectures/AgnosticVC/OptimizerEnergy.lean =====
section
open scoped BigOperators Topology
open MeasureTheory Set

namespace AgnosticVC

variable {α κ : Type*} [Fintype α] [Fintype κ]
variable {γ : κ → Type*} [∀ j, Fintype (γ j)]

@[simp] theorem hellingerSq_self (p : α → ℝ) : hellingerSq p p = 0 := by simp [hellingerSq]

theorem hellingerSq_comm (p q : α → ℝ) : hellingerSq p q = hellingerSq q p := by
  exact Finset.sum_congr rfl fun a _ => by ring

/-- The score's squared norm, expressed directly in mass coordinates. -/
noncomputable def scoreEnergy (p v : α → ℝ) : ℝ := ∑ a, (v a)^2 / p a

theorem scoreEnergy_nonneg {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (v : α → ℝ) :
    0 ≤ scoreEnergy p v := Finset.sum_nonneg fun a _ => div_nonneg (sq_nonneg _) (hp a)

private theorem scoreEnergy_sqrt (p v : α → ℝ) (hp : ∀ a, 0 < p a) :
    (∑ a, (v a / (2 * √(p a)))^2) = scoreEnergy p v / 4 := by
  unfold scoreEnergy
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro a _
  rw [div_pow, mul_pow, Real.sq_sqrt (hp a).le]
  ring

private theorem integral_sq_cs {g : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hg : ContinuousOn g (Icc a b)) :
    (∫ t in a..b, g t)^2 ≤ (b - a) * ∫ t in a..b, (g t)^2 := by
  let Δ := b - a
  let c := ∫ t in a..b, g t
  have hg₂ : ContinuousOn (fun t => (g t)^2) (Icc a b) := hg.pow _
  have h₁ : IntervalIntegrable (fun t => Δ^2 * (g t)^2) volume a b :=
    (hg₂.const_mul (Δ^2)).intervalIntegrable_of_Icc hab.le
  have h₂ : IntervalIntegrable (fun t => 2 * Δ * c * g t) volume a b :=
    (hg.const_mul (2 * Δ * c)).intervalIntegrable_of_Icc hab.le
  have h₃ : IntervalIntegrable (fun _ => c^2) volume a b := intervalIntegrable_const
  have he : (∫ t in a..b, (Δ * g t - c)^2) =
      Δ^2 * (∫ t in a..b, (g t)^2) - 2 * Δ * c * c + Δ * c^2 := by
    rw [intervalIntegral.integral_congr (g := fun t => Δ^2 * (g t)^2 -
      2 * Δ * c * g t + c^2) (fun t _ => by ring)]
    rw [intervalIntegral.integral_add (h₁.sub h₂) h₃, intervalIntegral.integral_sub h₁ h₂,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, smul_eq_mul]
  have h := intervalIntegral.integral_nonneg_of_forall (μ := volume) hab.le (fun t => sq_nonneg (Δ * g t - c))
  rw [he] at h
  have he' : Δ * ((Δ * ∫ t in a..b, (g t)^2) - c^2) =
      Δ^2 * (∫ t in a..b, (g t)^2) - 2 * Δ * c * c + Δ * c^2 := by ring
  rw [← he'] at h
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (sub_pos.mpr hab))

/-- A positive differentiable probability path has squared Hellinger displacement bounded by
its integrated score energy times one fourth of the interval length. -/
theorem hellingerSq_le_integral_scoreEnergy {p v : ℝ → α → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hpos : ∀ t ∈ Icc a b, ∀ x, 0 < p t x) (hcont : ContinuousOn v (Icc a b))
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt p (v t) (Icc a b) t) :
    hellingerSq (p b) (p a) ≤ (b - a) * (∫ t in a..b, scoreEnergy (p t) (v t)) / 4 := by
  rcases hab.lt_or_eq with hab | rfl
  · have hp : ContinuousOn p (Icc a b) := fun t ht => (hd t ht).continuousWithinAt
    let speed := fun (x : α) t => v t x / (2 * √(p t x))
    have hs (x : α) : ContinuousOn (speed x) (Icc a b) := by
      refine ((continuous_apply x).comp_continuousOn hcont).div ?_ ?_
      · exact (Real.continuous_sqrt.comp_continuousOn
          ((continuous_apply x).comp_continuousOn hp)).const_mul 2
      · exact fun t ht => mul_ne_zero (by norm_num) (Real.sqrt_pos.mpr (hpos t ht x)).ne'
    have hcoord (x : α) : (√(p b x) - √(p a x))^2 ≤ (b - a) * ∫ t in a..b, (speed x t)^2 := by
      have hcd (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt (fun u => √(p u x)) (speed x t) t := by
        have hdx := (hasDerivWithinAt_pi.mp (hd t (Ioo_subset_Icc_self ht)) x).sqrt
          (hpos t (Ioo_subset_Icc_self ht) x).ne'
        exact hdx.hasDerivAt (Icc_mem_nhds ht.1 ht.2)
      have hft := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab.le
        (Real.continuous_sqrt.comp_continuousOn ((continuous_apply x).comp_continuousOn hp))
        hcd ((hs x).intervalIntegrable_of_Icc hab.le)
      change (∫ t in a..b, speed x t) = √(p b x) - √(p a x) at hft
      rw [← hft]
      exact integral_sq_cs hab (hs x)
    have hsum := Finset.sum_le_sum fun x (_ : x ∈ Finset.univ) => hcoord x
    rw [← Finset.mul_sum] at hsum
    have hswap : (∫ t in a..b, ∑ x, (speed x t)^2) = ∑ x, ∫ t in a..b, (speed x t)^2 :=
      intervalIntegral.integral_finsetSum (fun x _ => ((hs x).pow 2).intervalIntegrable_of_Icc hab.le)
    rw [← hswap] at hsum
    have he : (∫ t in a..b, ∑ x, (speed x t)^2) = (∫ t in a..b, scoreEnergy (p t) (v t)) / 4 := by
      rw [← intervalIntegral.integral_div]
      apply intervalIntegral.integral_congr
      rw [uIcc_of_le hab.le]
      exact fun t ht => scoreEnergy_sqrt _ _ (hpos t ht)
    rw [he] at hsum
    simpa [hellingerSq, mul_div_assoc] using hsum
  · simp

/-- The optimizer itself has an integrable score-energy path on each nondegenerate admissible
interval. Its derivative is the derivative within that interval, including at the endpoints. -/
theorem optimizer_hellingerSq_le_integral [Nonempty α] (loss lossRate : α → ℝ) (τ : ℝ)
    (coeff coeffRate : κ → ℝ) (restriction : ∀ j, α → γ j) {a b : ℝ}
    (hab : a < b) (hτ : 0 < τ) (hc : ∀ u ∈ Icc a b, ∀ j, 0 ≤ coeff j + u * coeffRate j) :
    let p := fun u => optimizer (fun x => loss x + u * lossRate x) τ
      (fun j => coeff j + u * coeffRate j) restriction
    let v := derivWithin p (Icc a b)
    hellingerSq (p b) (p a) ≤ (b - a) * (∫ u in a..b, scoreEnergy (p u) (v u)) / 4 := by
  intro p v
  have hpc := optimizer_contDiffOn loss lossRate τ coeff coeffRate restriction hτ hc
  have hreg := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab)).mp hpc
  refine hellingerSq_le_integral_scoreEnergy hab.le ?_ hreg.2 fun u hu => ?_
  · exact fun u hu => optimizer_pos _ restriction hτ (hc u hu)
  · exact (hreg.1 u hu).hasDerivWithinAt

/-- The density derivative of an admissible optimizer path is the unique derivative within the
whole interval and satisfies the tangent stationarity equation. -/
theorem optimizer_path_stationary [Nonempty α] (loss lossRate : α → ℝ) (τ : ℝ)
    (coeff coeffRate : κ → ℝ) (restriction : ∀ j, α → γ j) {a b u : ℝ}
    (hab : a < b) (hu : u ∈ Icc a b) (hτ : 0 < τ)
    (hc : ∀ w ∈ Icc a b, ∀ j, 0 ≤ coeff j + w * coeffRate j) :
    let p := fun w => optimizer (fun x => loss x + w * lossRate x) τ
      (fun j => coeff j + w * coeffRate j) restriction
    let v := derivWithin p (Icc a b) u
    (∑ x, v x = 0) ∧ ∃ c, ∀ x, entropyHessian τ (fun j => coeff j + u * coeffRate j)
      restriction (p u) v x + gradientForcing lossRate coeffRate restriction (p u) x = c := by
  intro p v
  obtain ⟨v', c, hd, hv, he⟩ := optimizer_hasDerivWithinAt
    loss lossRate τ coeff coeffRate restriction hu hτ hc
  have h : v = v' := hd.derivWithin (uniqueDiffOn_Icc hab u hu)
  rw [h]
  exact ⟨hv, c, he⟩

/-- The part of the loss-removal estimate with all other weights fixed. The factor `1/2` turns
integration over `[0,2]` into the mean rate over the uniform weight. -/
theorem optimizer_remove_weight_le_uniform_energy [Nonempty α] (loss lossRate : α → ℝ)
    (τ : ℝ) (coeff : κ → ℝ) (restriction : ∀ j, α → γ j)
    {u : ℝ} (hu : u ∈ Icc 0 2) (hτ : 0 < τ) (hc : ∀ j, 0 ≤ coeff j) :
    let p := fun w => optimizer (fun x => loss x + w * lossRate x) τ coeff restriction
    let v := derivWithin p (Icc 0 2)
    hellingerSq (p u) (p 0) ≤ (∫ w in (0 : ℝ)..2, scoreEnergy (p w) (v w)) / 2 := by
  intro p v
  have hlt : (0 : ℝ) < 2 := by norm_num
  have hpc : ContDiffOn ℝ 1 p (Icc 0 2) := by
    simpa only [Pi.zero_apply, mul_zero, add_zero] using optimizer_contDiffOn
      loss lossRate τ coeff 0 restriction hτ (s := Icc 0 2)
      (fun w _ j => by simpa only [Pi.zero_apply, mul_zero, add_zero] using hc j)
  have hreg := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hlt)).mp hpc
  have hpos (w : ℝ) (x : α) : 0 < p w x := optimizer_pos _ restriction hτ hc x
  let E := fun w => scoreEnergy (p w) (v w)
  have hE : ContinuousOn E (Icc 0 2) := by
    unfold E scoreEnergy
    refine continuousOn_finsetSum _ fun x _ => ?_
    exact (((continuous_apply x).comp_continuousOn hreg.2).pow 2).div
      ((continuous_apply x).comp_continuousOn hpc.continuousOn) (fun w _ => (hpos w x).ne')
  have hset : Icc 0 u ⊆ Icc 0 (2 : ℝ) := Icc_subset_Icc_right hu.2
  have hbound := hellingerSq_le_integral_scoreEnergy hu.1 (fun w _ => hpos w) (hreg.2.mono hset)
    (fun w hw => (hreg.1 w (hset hw)).hasDerivWithinAt.mono hset)
  have hincl : Icc u (2 : ℝ) ⊆ Icc 0 2 := Icc_subset_Icc_left hu.1
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    ((hE.mono hset).intervalIntegrable_of_Icc hu.1) ((hE.mono hincl).intervalIntegrable_of_Icc hu.2)
  have hnon (w : ℝ) : 0 ≤ E w := scoreEnergy_nonneg (fun x => (hpos w x).le) _
  have hle : (∫ w in (0 : ℝ)..u, E w) ≤ ∫ w in (0 : ℝ)..2, E w := by
    rw [← hadd]
    exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg_of_forall hu.2 hnon)
  have hpref := mul_le_mul hu.2 hle
    (intervalIntegral.integral_nonneg_of_forall hu.1 hnon) hlt.le
  change hellingerSq (p u) (p 0) ≤ (∫ w in (0 : ℝ)..2, E w) / 2
  change hellingerSq (p u) (p 0) ≤ (u - 0) * (∫ w in (0 : ℝ)..u, E w) / 4 at hbound
  linarith only [hbound, hpref]

/-- Cauchy–Schwarz in the probability-weighted squared norm. -/
theorem expected_sq_le_scoreEnergy_mul {p : α → ℝ} (hp : ∀ x, 0 < p x) (v f : α → ℝ) :
    (expected v f)^2 ≤ scoreEnergy p v * (∑ x, p x * (f x)^2) := by
  refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun x _ => div_nonneg (sq_nonneg _) (hp x).le)
    (fun x _ => mul_nonneg (hp x).le (sq_nonneg _)) (fun x _ => ?_)
  apply le_of_eq
  field_simp [(hp x).ne']

/-- The full entropy coefficient alone controls the score energy in terms of any centered
version of the forcing term. -/
theorem scoreEnergy_le_forcing {τ : ℝ} {coeff : κ → ℝ} (restriction : ∀ j, α → γ j)
    {p v forcing : α → ℝ} {c offset : ℝ} (hτ : 0 < τ) (hc : ∀ j, 0 ≤ coeff j)
    (hp : ∀ a, 0 < p a) (hv : ∑ a, v a = 0)
    (he : ∀ a, entropyHessian τ coeff restriction p v a + forcing a = c) :
    τ^2 * scoreEnergy p v ≤ ∑ a, p a * (forcing a - offset)^2 := by
  have hneg : expected v (fun a => forcing a - offset) =
      -expected v (entropyHessian τ coeff restriction p v) := by
    unfold expected
    have he' (a : α) : forcing a - offset = (c - offset) - entropyHessian τ coeff restriction p v a := by
      linarith [he a]
    simp only [he', mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hv, zero_mul, zero_sub, neg_zero]
  have hcs := expected_sq_le_scoreEnergy_mul hp v (fun a => forcing a - offset)
  rw [hneg, neg_sq] at hcs
  have hlow : τ * scoreEnergy p v ≤ expected v (entropyHessian τ coeff restriction p v) :=
    entropyHessian_lower restriction (fun a => (hp a).le) hc v
  have hE := scoreEnergy_nonneg (fun a => (hp a).le) v
  rcases hE.eq_or_lt with hz | hz
  · rw [← hz, mul_zero]
    exact Finset.sum_nonneg fun a _ => mul_nonneg (hp a).le (sq_nonneg _)
  · have hsq := pow_le_pow_left₀ (mul_nonneg hτ.le hz.le) hlow 2
    have aux := hsq.trans hcs
    rw [mul_pow, pow_two (scoreEnergy p v), ← mul_assoc] at aux
    exact le_of_mul_le_mul_right (by simpa only [mul_comm (scoreEnergy p v) (∑ a, p a *
      (forcing a - offset)^2)] using aux) hz

/-- A uniform squared-gradient bound controls Hellinger displacement along an affine objective
interpolation. The offset may be chosen separately for each interior law. -/
theorem optimizer_hellingerSq_le_forcing [Nonempty α] (loss lossRate : α → ℝ) (τ : ℝ)
    (coeff coeffRate : κ → ℝ) (restriction : ∀ j, α → γ j) {a b K : ℝ}
    (hab : a < b) (hτ : 0 < τ) (hc : ∀ u ∈ Icc a b, ∀ j, 0 ≤ coeff j + u * coeffRate j)
    (hF : ∀ p : α → ℝ, IsLaw p → (∀ x, 0 < p x) → ∃ c, ∑ x, p x *
      (gradientForcing lossRate coeffRate restriction p x - c)^2 ≤ K) :
    let p := fun u => optimizer (fun x => loss x + u * lossRate x) τ
      (fun j => coeff j + u * coeffRate j) restriction
    hellingerSq (p b) (p a) ≤ (b - a)^2 * K / (4 * τ^2) := by
  intro p
  let v := derivWithin p (Icc a b)
  let E := fun w => scoreEnergy (p w) (v w)
  have hpath := optimizer_hellingerSq_le_integral loss lossRate τ coeff coeffRate restriction hab hτ hc
  change hellingerSq (p b) (p a) ≤ (b - a) * (∫ w in a..b, E w) / 4 at hpath
  have hpc := optimizer_contDiffOn loss lossRate τ coeff coeffRate restriction hτ hc
  have hreg := (contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hab)).mp hpc
  have hpos (w : ℝ) (hw : w ∈ Icc a b) (x : α) : 0 < p w x :=
    optimizer_pos _ restriction hτ (hc w hw) x
  have hE : ContinuousOn E (Icc a b) := by
    unfold E scoreEnergy
    refine continuousOn_finsetSum _ fun x _ => ?_
    exact (((continuous_apply x).comp_continuousOn hreg.2).pow 2).div
      ((continuous_apply x).comp_continuousOn hpc.continuousOn) (fun w hw => (hpos w hw x).ne')
  have hle : (∫ w in a..b, E w) ≤ (b - a) * (K / τ^2) := by
    rw [← smul_eq_mul, ← intervalIntegral.integral_const]
    apply intervalIntegral.integral_mono_on hab.le (hE.intervalIntegrable_of_Icc hab.le)
      intervalIntegrable_const
    intro w hw
    obtain ⟨hv, c, he⟩ := optimizer_path_stationary loss lossRate τ coeff coeffRate restriction hab hw hτ hc
    obtain ⟨offset, hoffset⟩ := hF (p w) (optimizer_isLaw _ _ _ _) (hpos w hw)
    have hh := scoreEnergy_le_forcing restriction hτ (hc w hw) (hpos w hw) hv (offset := offset) he
    apply (le_div_iff₀ (sq_pos_of_pos hτ)).mpr
    exact (mul_comm (E w) (τ^2)) ▸ hh.trans hoffset
  calc
    _ ≤ (b - a) * (∫ w in a..b, E w) / 4 := hpath
    _ ≤ (b - a) * ((b - a) * (K / τ^2)) / 4 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hle (sub_nonneg.mpr hab.le)) (by norm_num)
    _ = _ := by ring

end AgnosticVC
end

-- ===== from sc/lean/Conjectures/AgnosticVC/OptimizerRestriction.lean =====
section
open scoped BigOperators Topology
open MeasureTheory Set

namespace AgnosticVC

variable {α β κ : Type*} [Fintype α] [Fintype β] [Fintype κ]

theorem mass_log_sq_le_four {x : ℝ} (hx : 0 ≤ x) (hx₁ : x ≤ 1) : x * (Real.log x)^2 ≤ 4 := by
  rcases hx.eq_or_lt with h | h
  · rw [← h]
    norm_num
  have hs := Real.sqrt_pos.mpr h
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hs)
  rw [Real.log_inv, Real.log_sqrt hx] at hl
  have hm := mul_le_mul_of_nonneg_left hl hs.le
  rw [mul_sub, mul_inv_cancel₀ hs.ne', mul_one] at hm
  have htop : √x * -Real.log x ≤ 2 := by nlinarith only [hm, hs.le]
  have hbot : 0 ≤ √x * -Real.log x :=
    mul_nonneg hs.le (neg_nonneg.mpr (Real.log_nonpos hx hx₁))
  have hsq := pow_le_pow_left₀ hbot htop 2
  rw [mul_pow, Real.sq_sqrt hx, neg_sq] at hsq
  norm_num at hsq
  exact hsq

omit [Fintype β] in
private theorem refined_marginal_le (r : α → β) (f : α → Bool) {p : α → ℝ}
    (hp : ∀ a, 0 ≤ p a) (b : β) (v : Bool) :
    marginal (fun a => (r a, f a)) p (b, v) ≤ marginal r p b := by
  classical
  unfold marginal
  apply Finset.sum_le_sum_of_subset_of_nonneg _ fun a _ _ => hp a
  intro a ha
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Prod.mk.injEq] at ha ⊢
  exact ha.1

/-- The squared norm of the conditional log probability from a binary refinement is uniformly
bounded, even if some refined cells are missing. -/
theorem binary_log_refinement_bound (r : α → β) (f : α → Bool) {p : α → ℝ}
    (hp : IsLaw p) (hpos : ∀ a, 0 < p a) :
    ∑ a, p a * (Real.log (marginal (fun x => (r x, f x)) p (r a, f a)) -
      Real.log (marginal r p (r a)))^2 ≤ 8 := by
  let R := fun a => (r a, f a)
  let g := fun b : β × Bool => (Real.log (marginal R p b) - Real.log (marginal r p b.1))^2
  change ∑ a, p a * g (R a) ≤ 8
  rw [← marginal_weighted_sum R p g, Fintype.sum_prod_type]
  have he (b : β) (v : Bool) : marginal R p (b, v) * g (b, v) ≤ 4 * marginal r p b := by
    by_cases h : ∃ a, R a = (b, v)
    · obtain ⟨a, ha⟩ := h
      have hr : r a = b := congrArg Prod.fst ha
      have h₁ : 0 < marginal R p (b, v) := ha ▸ marginal_pos R hpos a
      have h₂ : 0 < marginal r p b := hr ▸ marginal_pos r hpos a
      have h₃ := refined_marginal_le r f hp.1 b v
      have hb := mass_log_sq_le_four (div_nonneg h₁.le h₂.le) ((div_le_one h₂).mpr h₃)
      have hh := mul_le_mul_of_nonneg_right hb h₂.le
      rw [Real.log_div h₁.ne' h₂.ne'] at hh
      dsimp [g]
      rwa [mul_assoc, mul_comm ((Real.log (marginal R p (b, v)) -
        Real.log (marginal r p b))^2), ← mul_assoc, div_mul_cancel₀ _ h₂.ne'] at hh
    · rw [marginal_zero_of_no_preimage R p h, zero_mul]
      exact mul_nonneg (by norm_num) (marginal_nonneg r hp.1 b)
  have hsum := Finset.sum_le_sum fun b (_ : b ∈ Finset.univ) =>
    Finset.sum_le_sum fun v (_ : v ∈ Finset.univ) => he b v
  calc
    _ ≤ ∑ b : β, ∑ _ : Bool, 4 * marginal r p b := hsum
    _ = 8 := by simp [← Finset.mul_sum, (hp.marginal r).2]; norm_num

/-- Two one-bit refinements of the same restriction have a uniformly bounded squared
difference of restriction gradients. -/
theorem binary_replacement_gradient_bound (r : α → β) (f g : α → Bool) {p : α → ℝ}
    (hp : IsLaw p) (hpos : ∀ a, 0 < p a) :
    ∑ a, p a * (Real.log (marginal (fun x => (r x, f x)) p (r a, f a)) -
      Real.log (marginal (fun x => (r x, g x)) p (r a, g a)))^2 ≤ 32 := by
  have hf := binary_log_refinement_bound r f hp hpos
  have hg := binary_log_refinement_bound r g hp hpos
  have h (a : α) (x y z : ℝ) : p a * (x - y)^2 ≤
      2 * (p a * (x - z)^2) + 2 * (p a * (y - z)^2) := by
    have hh := mul_nonneg (hp.1 a) (sq_nonneg (x + y - 2 * z))
    nlinarith only [hh]
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => h a
    (Real.log (marginal (fun x => (r x, f x)) p (r a, f a)))
    (Real.log (marginal (fun x => (r x, g x)) p (r a, g a)))
    (Real.log (marginal r p (r a)))
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  linarith only [hsum, hf, hg]

/-- For nonnegative coupling weights, a pointwise bound for the weighted squared norm of each
changed gradient controls the norm of their weighted sum. -/
theorem weighted_gradient_sum_bound (weight : κ → ℝ) (gradient : κ → α → ℝ)
    {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (hw : ∀ j, 0 ≤ weight j) {K : ℝ}
    (h : ∀ j, ∑ a, p a * (gradient j a)^2 ≤ K) :
    ∑ a, p a * (∑ j, weight j * gradient j a)^2 ≤ (∑ j, weight j)^2 * K := by
  have hcs (a : α) : (∑ j, weight j * gradient j a)^2 ≤
      (∑ j, weight j) * ∑ j, weight j * (gradient j a)^2 := by
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun j _ => hw j)
      (fun j _ => mul_nonneg (hw j) (sq_nonneg _))
    intro j _
    exact le_of_eq (by ring)
  have hs := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => mul_le_mul_of_nonneg_left (hcs a) (hp a)
  have hterm (a : α) : p a * ((∑ j, weight j) * ∑ j, weight j * (gradient j a)^2) =
      (∑ j, weight j) * ∑ j, weight j * (p a * (gradient j a)^2) := by
    rw [mul_comm (p a), mul_assoc]
    congr 1
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  simp only [hterm, ← Finset.mul_sum] at hs
  rw [Finset.sum_comm] at hs
  simp only [← Finset.mul_sum] at hs
  have hn : 0 ≤ ∑ j, weight j := Finset.sum_nonneg fun j _ => hw j
  have hb := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => mul_le_mul_of_nonneg_left (h j) (hw j)
  rw [← Finset.sum_mul] at hb
  have hm := mul_le_mul_of_nonneg_left hb hn
  exact hs.trans (by simpa only [← mul_assoc, ← pow_two] using hm)

universe u

/-- Interpolate between two restrictions for each index while retaining the same loss and
full entropy. The squared norm of the weighted gradient change controls both endpoint laws. -/
theorem optimizer_replace_restrictions [Nonempty α] {γ δ : κ → Type u}
    [∀ j, Fintype (γ j)] [∀ j, Fintype (δ j)]
    (loss : α → ℝ) {τ : ℝ} (weight : κ → ℝ)
    (before : ∀ j, α → γ j) (after : ∀ j, α → δ j) (hτ : 0 < τ)
    (hw : ∀ j, 0 ≤ weight j) {K : ℝ}
    (hF : ∀ p : α → ℝ, IsLaw p → (∀ a, 0 < p a) → ∑ a, p a * (∑ j, weight j *
      (Real.log (marginal (after j) p (after j a)) -
        Real.log (marginal (before j) p (before j a))))^2 ≤ K) :
    hellingerSq (optimizer loss τ weight after) (optimizer loss τ weight before) ≤ K / (4 * τ^2) := by
  let target : κ ⊕ κ → Type _ := Sum.elim γ δ
  let (i : κ ⊕ κ) : Fintype (target i) := match i with
    | Sum.inl j => ‹∀ j, Fintype (γ j)› j
    | Sum.inr j => ‹∀ j, Fintype (δ j)› j
  let r : ∀ i, α → target i
    | Sum.inl j => before j
    | Sum.inr j => after j
  let coeff : κ ⊕ κ → ℝ := Sum.elim weight (fun _ => 0)
  let rate : κ ⊕ κ → ℝ := Sum.elim (fun j => -weight j) weight
  have hcoef (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) (i : κ ⊕ κ) : 0 ≤ coeff i + u * rate i := by
    rcases i with j | j
    · change 0 ≤ weight j + u * -weight j
      rw [show weight j + u * -weight j = (1 - u) * weight j by ring]
      exact mul_nonneg (sub_nonneg.mpr hu.2) (hw j)
    · exact add_nonneg le_rfl (mul_nonneg hu.1 (hw j))
  have hforce (p : α → ℝ) (a : α) : gradientForcing (0 : α → ℝ) rate r p a =
      ∑ j, weight j * (Real.log (marginal (after j) p (after j a)) -
        Real.log (marginal (before j) p (before j a))) := by
    simp only [gradientForcing, Pi.zero_apply, zero_add, Fintype.sum_sum_type]
    change (∑ j, -weight j * (Real.log (marginal (before j) p (before j a)) + 1)) +
      (∑ j, weight j * (Real.log (marginal (after j) p (after j a)) + 1)) = _
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h := optimizer_hellingerSq_le_forcing loss 0 τ coeff rate r
    (a := 0) (b := 1) (by norm_num) hτ hcoef
    (fun p hp hpos => ⟨0, by simpa only [hforce, sub_zero] using hF p hp hpos⟩)
  have hzero (p : α → ℝ) : objective loss τ (fun i => coeff i + (0 : ℝ) * rate i) r p =
      objective loss τ weight before p := by
    simp [objective, Fintype.sum_sum_type, coeff, r]
    rfl
  have hone (p : α → ℝ) : objective loss τ (fun i => coeff i + (1 : ℝ) * rate i) r p =
      objective loss τ weight after p := by
    simp [objective, Fintype.sum_sum_type, coeff, rate, r]
    rfl
  have hopt0 : optimizer loss τ (fun i => coeff i + (0 : ℝ) * rate i) r =
      optimizer loss τ weight before := by
    apply minimizer_unique hτ hw (optimizer_isLaw _ _ _ _) (optimizer_isLaw _ _ _ _) _
      (optimizer_min _ _ _ _)
    intro q hq
    simpa only [hzero] using optimizer_min loss τ (fun i => coeff i + (0 : ℝ) * rate i) r q hq
  have hopt1 : optimizer loss τ (fun i => coeff i + (1 : ℝ) * rate i) r =
      optimizer loss τ weight after := by
    apply minimizer_unique hτ hw (optimizer_isLaw _ _ _ _) (optimizer_isLaw _ _ _ _) _
      (optimizer_min _ _ _ _)
    intro q hq
    simpa only [hone] using optimizer_min loss τ (fun i => coeff i + (1 : ℝ) * rate i) r q hq
  simp only [one_mul] at hopt1
  simpa only [Pi.zero_apply, mul_zero, add_zero, hopt0, hopt1, sub_zero, one_pow, one_mul] using h

end AgnosticVC
end

-- ===== from sc/lean/Conjectures/AgnosticVC/OptimizerSubsetSwap.lean =====
section
open scoped BigOperators

namespace AgnosticVC

variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev SizedSubset (I : Type*) (m : ℕ) := {M : Finset I // M.card = m}

abbrev AvoidingSubset (i : I) (m : ℕ) := {M : SizedSubset I m // i ∉ M.val}

abbrev ContainingSubset (i : I) (m : ℕ) := {M : SizedSubset I m // i ∈ M.val}

/-- A subset containing the omitted index and a position available to replace it. -/
abbrev SwapBefore (i : I) (m : ℕ) := (M : ContainingSubset i m) × {j : I // j ∉ M.val.val}

/-- A subset avoiding the omitted index and a position available to swap back out. -/
abbrev SwapAfter (i : I) (m : ℕ) := (M : AvoidingSubset i m) × {j : I // j ∈ M.val.val}

omit [Fintype I] in
theorem card_insert_after_erase (M : Finset I) {i j : I} (hi : i ∈ M) (hj : j ∉ M) :
    (insert j (M.erase i)).card = M.card := by
  rw [Finset.card_insert_of_notMem (fun h => hj (Finset.mem_of_mem_erase h)), Finset.card_erase_of_mem hi]
  have h := Finset.card_pos.mpr ⟨i, hi⟩
  omega

/-- Swap the omitted index out, recording the position used to replace it. -/
def swapOut (i : I) {m : ℕ} (a : SwapBefore i m) : SwapAfter i m :=
  ⟨⟨⟨insert a.2.val (a.1.val.val.erase i), (card_insert_after_erase _ a.1.property a.2.property).trans
      a.1.val.property⟩,
    fun h => (Finset.mem_insert.mp h).elim (fun e => a.2.property (e ▸ a.1.property))
      (Finset.notMem_erase _ _)⟩,
    ⟨a.2.val, Finset.mem_insert_self _ _⟩⟩

/-- Undo the exchange by putting the omitted index back. -/
def swapIn (i : I) {m : ℕ} (a : SwapAfter i m) : SwapBefore i m :=
  ⟨⟨⟨insert i (a.1.val.val.erase a.2.val), (card_insert_after_erase _ a.2.property a.1.property).trans
      a.1.val.property⟩,
    Finset.mem_insert_self _ _⟩,
    ⟨a.2.val, fun h => (Finset.mem_insert.mp h).elim (fun e => a.1.property (by simpa only [e] using a.2.property))
      (Finset.notMem_erase _ _)⟩⟩

/-- The two descriptions of a changed subset pair count the same pairs. -/
def swapEquiv (i : I) (m : ℕ) : SwapBefore i m ≃ SwapAfter i m where
  toFun := swapOut i
  invFun := swapIn i
  left_inv a := by
    refine Sigma.subtype_ext (Subtype.ext (Subtype.ext ?_)) rfl
    change insert i ((insert a.2.val (a.1.val.val.erase i)).erase a.2.val) = a.1.val.val
    rw [Finset.erase_insert (fun h => a.2.property (Finset.mem_of_mem_erase h)), Finset.insert_erase a.1.property]
  right_inv a := by
    refine Sigma.subtype_ext (Subtype.ext (Subtype.ext ?_)) rfl
    change insert a.2.val ((insert i (a.1.val.val.erase a.2.val)).erase i) = a.1.val.val
    rw [Finset.erase_insert (fun h => a.1.property (Finset.mem_of_mem_erase h)), Finset.insert_erase a.2.property]

/-- The diagonal (unchanged) and exchanged cases of the deletion coupling. -/
abbrev SubsetSwap (i : I) (m : ℕ) := AvoidingSubset i m ⊕ SwapBefore i m

def swapSource (i : I) {m : ℕ} (k : SubsetSwap i m) : SizedSubset I m :=
  match k with
  | Sum.inl a => a.val
  | Sum.inr a => a.1.val

def swapTarget (i : I) {m : ℕ} (k : SubsetSwap i m) : AvoidingSubset i m :=
  match k with
  | Sum.inl a => a
  | Sum.inr a => (swapOut i a).1

/-- Give every original subset equal total weight, split equally among replacement choices
for the subsets that contain the omitted index. -/
noncomputable def swapWeight (i : I) {m : ℕ} (k : SubsetSwap i m) : ℝ :=
  let u := ((Fintype.card (SizedSubset I m) : ℝ))⁻¹
  match k with
  | Sum.inl _ => u
  | Sum.inr _ => u / ((Fintype.card I - m : ℕ) : ℝ)

omit [DecidableEq I] in
theorem swapWeight_nonneg (i : I) {m : ℕ} (k : SubsetSwap i m) : 0 ≤ swapWeight i k := by
  cases k <;> simp only [swapWeight] <;> positivity

private theorem sum_swapBefore_fst (i : I) {m : ℕ} (f : ContainingSubset i m → ℝ) :
    ∑ k : SwapBefore i m, f k.1 = ((Fintype.card I - m : ℕ) : ℝ) * ∑ a, f a := by
  rw [Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_subtype_compl,
    Fintype.card_coe, a.val.property]

private theorem sum_swapAfter_fst (i : I) {m : ℕ} (f : AvoidingSubset i m → ℝ) :
    ∑ k : SwapAfter i m, f k.1 = (m : ℝ) * ∑ a, f a := by
  rw [Fintype.sum_sigma, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_coe, a.val.property]

/-- The first marginal of the coupling is uniform over all subsets of the required size. -/
theorem sum_swapSource (i : I) {m : ℕ} (hm : m < Fintype.card I) (f : SizedSubset I m → ℝ) :
    ∑ k : SubsetSwap i m, swapWeight i k * f (swapSource i k) =
      (Fintype.card (SizedSubset I m) : ℝ)⁻¹ * ∑ a, f a := by
  let u := ((Fintype.card (SizedSubset I m) : ℝ))⁻¹
  let δ : ℝ := (Fintype.card I - m : ℕ)
  have hδ : 0 < δ := by
    dsimp [δ]
    exact_mod_cast Nat.sub_pos_of_lt hm
  rw [Fintype.sum_sum_type]
  change (∑ a : AvoidingSubset i m, u * f a.val) +
    (∑ k : SwapBefore i m, (u / δ) * f k.1.val) = u * ∑ a, f a
  rw [← Finset.mul_sum, ← Finset.mul_sum, sum_swapBefore_fst i (fun a => f a.val)]
  have he : (u / δ) * δ = u := div_mul_cancel₀ _ hδ.ne'
  rw [← mul_assoc, he, ← mul_add, add_comm (∑ a : AvoidingSubset i m, f a.val)]
  exact congrArg (u * ·) (Fintype.sum_subtype_add_sum_subtype (fun a : SizedSubset I m => i ∈ a.val) f)

private theorem sum_swapTarget_constant (i : I) {m : ℕ} (f : AvoidingSubset i m → ℝ) :
    ∑ k : SubsetSwap i m, swapWeight i k * f (swapTarget i k) =
      (((Fintype.card (SizedSubset I m) : ℝ))⁻¹ +
        (((Fintype.card (SizedSubset I m) : ℝ))⁻¹ / ((Fintype.card I - m : ℕ) : ℝ)) * m) *
        ∑ a, f a := by
  let u := ((Fintype.card (SizedSubset I m) : ℝ))⁻¹
  let δ : ℝ := (Fintype.card I - m : ℕ)
  rw [Fintype.sum_sum_type]
  change (∑ a : AvoidingSubset i m, u * f a) +
    (∑ k : SwapBefore i m, (u / δ) * f ((swapEquiv i m k).1)) = _
  rw [← Finset.mul_sum, ← Finset.mul_sum, (swapEquiv i m).sum_comp (fun k => f k.1), sum_swapAfter_fst]
  ring

/-- The second marginal of the coupling is uniform among the subsets avoiding the omitted row. -/
theorem sum_swapTarget (i : I) {m : ℕ} (hm : m < Fintype.card I) (f : AvoidingSubset i m → ℝ) :
    ∑ k : SubsetSwap i m, swapWeight i k * f (swapTarget i k) =
      (Fintype.card (AvoidingSubset i m) : ℝ)⁻¹ * ∑ a, f a := by
  let u := ((Fintype.card (SizedSubset I m) : ℝ))⁻¹
  let δ : ℝ := (Fintype.card I - m : ℕ)
  have hc : (Fintype.card (SizedSubset I m) : ℝ) ≠ 0 := by
    rw [Fintype.card_finset_len]
    exact_mod_cast (Nat.choose_pos hm.le).ne'
  have h := sum_swapSource i hm (fun _ => (1 : ℝ))
  have h' := sum_swapTarget_constant i (m := m) (fun _ => (1 : ℝ))
  simp only [mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hc] at h h'
  rw [h] at h'
  have hp : ((Fintype.card (AvoidingSubset i m) : ℝ)) ≠ 0 := fun he => by rw [he, mul_zero] at h'; norm_num at h'
  have he : u + (u / δ) * m = (Fintype.card (AvoidingSubset i m) : ℝ)⁻¹ := by
    apply (mul_left_inj' hp).mp
    rw [inv_mul_cancel₀ hp]
    exact h'.symm
  rw [sum_swapTarget_constant, he]

private def containingEquiv (i : I) (m : ℕ) : ContainingSubset i (m + 1) ≃
    ↥((Finset.univ.erase i).powersetCard m) where
  toFun M := ⟨M.val.val.erase i, Finset.mem_powersetCard.mpr
    ⟨fun j hj => Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hj).1, Finset.mem_univ j⟩,
      by rw [Finset.card_erase_of_mem M.property, M.val.property, Nat.add_sub_cancel]⟩⟩
  invFun M := ⟨⟨insert i M.val, by
    obtain ⟨hM, hcard⟩ := Finset.mem_powersetCard.mp M.property
    rw [Finset.card_insert_of_notMem (fun hi => Finset.notMem_erase _ _ (hM hi)), hcard]⟩,
    Finset.mem_insert_self _ _⟩
  left_inv M := Subtype.ext (Subtype.ext (Finset.insert_erase M.property))
  right_inv M := Subtype.ext (Finset.erase_insert
    (fun hi => Finset.notMem_erase _ _ ((Finset.mem_powersetCard.mp M.property).1 hi)))

/-- The changed mass of the subset coupling is exactly the fraction of subsets that contain
the omitted coordinate. -/
theorem sum_swapWeight_changed (i : I) {m : ℕ} (hm : m < Fintype.card I) :
    ∑ k : SwapBefore i m, swapWeight i (Sum.inr k) = (m : ℝ) / Fintype.card I := by
  let N := Fintype.card I
  let δ : ℝ := (N - m : ℕ)
  let u := ((Fintype.card (SizedSubset I m) : ℝ))⁻¹
  have hδ : 0 < δ := by
    dsimp [δ, N]
    exact_mod_cast Nat.sub_pos_of_lt hm
  have he : ∑ k : SwapBefore i m, swapWeight i (Sum.inr k) =
      u * (Fintype.card (ContainingSubset i m) : ℝ) := by
    change (∑ _ : SwapBefore i m, u / δ) = _
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hc := sum_swapBefore_fst i (m := m) (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hc
    rw [hc]
    change δ * (Fintype.card (ContainingSubset i m) : ℝ) * (u / δ) = _
    field_simp
  rw [he]
  cases m with
  | zero =>
    have hempty : IsEmpty (ContainingSubset i 0) := by
      refine ⟨fun M => ?_⟩
      have h := Finset.card_eq_zero.mp M.val.property
      have hi := M.property
      rw [h] at hi
      exact Finset.notMem_empty i hi
    simp
  | succ m =>
    have hn : 0 < N := Fintype.card_pos_iff.mpr ⟨i⟩
    have hc : Fintype.card (ContainingSubset i (m + 1)) = (N - 1).choose m := by
      rw [Fintype.card_congr (containingEquiv i m), Fintype.card_coe,
        Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
    have hall : Fintype.card (SizedSubset I (m + 1)) = N.choose (m + 1) := Fintype.card_finset_len _
    dsimp only [u]
    rw [hc, hall]
    have hNc : (N : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    have hMc : (N.choose (m + 1) : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hm.le).ne'
    have heN : N - 1 + 1 = N := by omega
    have relation := Nat.add_one_mul_choose_eq (N - 1) m
    rw [heN] at relation
    have relation' : (N : ℝ) * ((N - 1).choose m : ℝ) = (N.choose (m + 1) : ℝ) * ((m + 1 : ℕ) : ℝ) :=
      by exact_mod_cast relation
    rw [inv_mul_eq_div]
    apply (div_eq_div_iff hMc hNc).mpr
    linarith only [relation']

/-- Restrict a binary trace to a given set of coordinates. -/
def restrictionOn (F : Finset (Finset I)) (M : Finset I) (v : ↥F) : ↥(traceRestriction F M) :=
  ⟨M ∩ v.val, Finset.mem_image.mpr ⟨v.val, v.property, rfl⟩⟩

/-- The mass of a cell depends only on its equivalence class of full traces. -/
theorem marginal_cell_congr {α β γ : Type*} [Fintype α] (r : α → β) (s : α → γ)
    (h : ∀ a b, r a = r b ↔ s a = s b) (p : α → ℝ) (a : α) :
    marginal r p (r a) = marginal s p (s a) := by
  classical
  unfold marginal
  rw [Finset.filter_congr fun x _ => h x a]

omit [Fintype I] in
private theorem restrictionOn_insert_eq_iff (F : Finset (Finset I)) (M : Finset I) (i : I)
    (u v : ↥F) : restrictionOn F (insert i M) u = restrictionOn F (insert i M) v ↔
      (restrictionOn F M u, decide (i ∈ u.val)) = (restrictionOn F M v, decide (i ∈ v.val)) := by
  simp only [Prod.mk.injEq, Subtype.ext_iff, restrictionOn, decide_eq_decide]
  constructor
  · intro h
    have hmem (j : I) := Finset.ext_iff.mp h j
    constructor
    · ext j
      simp only [Finset.mem_inter]
      exact ⟨fun ⟨hj, hu⟩ => ⟨hj, (Finset.mem_inter.mp <|
        (hmem j).mp (Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hj, hu⟩)).2⟩,
        fun ⟨hj, hv⟩ => ⟨hj, (Finset.mem_inter.mp <|
        (hmem j).mpr (Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem hj, hv⟩)).2⟩⟩
    · simpa only [Finset.mem_inter, Finset.mem_insert_self, true_and] using hmem i
  · rintro ⟨h, hi⟩
    ext j
    by_cases hji : j = i
    · subst j
      simpa only [Finset.mem_inter, Finset.mem_insert_self, true_and] using hi
    · simp only [Finset.mem_inter, Finset.mem_insert, hji, false_or]
      simpa only [Finset.mem_inter] using Finset.ext_iff.mp h j

omit [Fintype I] in
/-- Swapping one coordinate changes the log gradient by at most 32 in squared norm under
any positive law on the full traces. -/
theorem restrictionOn_swap_gradient_bound (F : Finset (Finset I)) (M : Finset I)
    (i j : I) {p : ↥F → ℝ} (hp : IsLaw p) (hpos : ∀ a, 0 < p a) :
    ∑ a, p a * (Real.log (marginal (restrictionOn F (insert j M)) p (restrictionOn F (insert j M) a)) -
      Real.log (marginal (restrictionOn F (insert i M)) p (restrictionOn F (insert i M) a)))^2 ≤ 32 := by
  let r := restrictionOn F M
  have hi (a : ↥F) := marginal_cell_congr (restrictionOn F (insert i M))
    (fun a => (r a, decide (i ∈ a.val))) (restrictionOn_insert_eq_iff F M i) p a
  have hj (a : ↥F) := marginal_cell_congr (restrictionOn F (insert j M))
    (fun a => (r a, decide (j ∈ a.val))) (restrictionOn_insert_eq_iff F M j) p a
  simp_rw [hi, hj]
  exact binary_replacement_gradient_bound r (fun a => decide (j ∈ a.val))
    (fun a => decide (i ∈ a.val)) hp hpos

end AgnosticVC
end

-- ===== from sc/lean/Conjectures/AgnosticVC/OptimizerRestrictionDeletion.lean =====
section
open scoped BigOperators

namespace AgnosticVC

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The restrictions remaining after removing a coordinate, before collapsing the support. -/
abbrev AvoidingSampleSubset (i : I) (σ : Schedule) := (j : Fin σ.levels) × AvoidingSubset i (σ.size j)

noncomputable def avoidingRestrictionCoeff (i : I) (σ : Schedule) (k : AvoidingSampleSubset i σ) : ℝ :=
  σ.coeff k.1 / (Fintype.card (AvoidingSubset i (σ.size k.1)) : ℝ)

/-- Full-support law with every restriction drawn only among the surviving coordinates. -/
noncomputable def avoidOptimizer (F : Finset (Finset I)) [Nonempty ↥F] (i : I) (σ : Schedule)
    (loss : ↥F → ℝ) : ↥F → ℝ :=
  optimizer loss σ.temperature (avoidingRestrictionCoeff i σ)
    (fun k => restrictionOn F k.2.val.val)

private abbrev CoupledSampleSubset (i : I) (σ : Schedule) :=
  (j : Fin σ.levels) × SubsetSwap i (σ.size j)

private noncomputable def coupledCoeff (i : I) (σ : Schedule) (k : CoupledSampleSubset i σ) : ℝ :=
  σ.coeff k.1 * swapWeight i k.2

private noncomputable def coupledChangedCoeff (i : I) (σ : Schedule) (k : CoupledSampleSubset i σ) : ℝ :=
  match k.2 with
  | Sum.inl _ => 0
  | Sum.inr _ => coupledCoeff i σ k

private theorem sum_coupledChangedCoeff (i : I) (σ : Schedule)
    (hm : ∀ j, σ.size j < Fintype.card I) :
    ∑ k, coupledChangedCoeff i σ k = ∑ j, σ.coeff j * ((σ.size j : ℝ) / Fintype.card I) := by
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_sum_type]
  simp only [coupledChangedCoeff, coupledCoeff, Finset.sum_const_zero, zero_add, ← Finset.mul_sum,
    sum_swapWeight_changed i (hm j)]

private theorem coupledSource_objective (F : Finset (Finset I)) (i : I) (σ : Schedule)
    (loss p : ↥F → ℝ) (hm : ∀ j, σ.size j < Fintype.card I) :
    objective loss σ.temperature (coupledCoeff i σ)
      (fun k => restrictionOn F (swapSource i k.2).val) p =
    objective loss σ.temperature (restrictionCoeff σ)
      (fun k => restrictionOn F k.2.val) p := by
  unfold objective
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  change (∑ k : SubsetSwap i (σ.size j), σ.coeff j * swapWeight i k *
      negEntropy (marginal (restrictionOn F (swapSource i k).val) p)) =
    ∑ k : SizedSubset I (σ.size j), (σ.coeff j / (Fintype.card (SizedSubset I (σ.size j)) : ℝ)) *
      negEntropy (marginal (restrictionOn F k.val) p)
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum,
    sum_swapSource i (hm j) (fun k => negEntropy (marginal (restrictionOn F k.val) p)), div_eq_mul_inv,
    mul_assoc]

private theorem coupledTarget_objective (F : Finset (Finset I)) (i : I) (σ : Schedule)
    (loss p : ↥F → ℝ) (hm : ∀ j, σ.size j < Fintype.card I) :
    objective loss σ.temperature (coupledCoeff i σ)
      (fun k => restrictionOn F (swapTarget i k.2).val.val) p =
    objective loss σ.temperature (avoidingRestrictionCoeff i σ)
      (fun k => restrictionOn F k.2.val.val) p := by
  unfold objective
  rw [Fintype.sum_sigma, Fintype.sum_sigma]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  change (∑ k : SubsetSwap i (σ.size j), σ.coeff j * swapWeight i k *
      negEntropy (marginal (restrictionOn F (swapTarget i k).val.val) p)) =
    ∑ k : AvoidingSubset i (σ.size j), (σ.coeff j / (Fintype.card (AvoidingSubset i (σ.size j)) : ℝ)) *
      negEntropy (marginal (restrictionOn F k.val.val) p)
  simp_rw [mul_assoc]
  rw [← Finset.mul_sum, ← Finset.mul_sum,
    sum_swapTarget i (hm j) (fun k => negEntropy (marginal (restrictionOn F k.val.val) p)), div_eq_mul_inv,
    mul_assoc]

/-- The effect of excluding a row from the actual uniform restriction scheme, on unchanged full
support. The bound pays exactly the fraction of coupled subsets which need a replacement. -/
theorem optimizer_remove_restrictions (F : Finset (Finset I)) [Nonempty ↥F] (i : I) (σ : Schedule)
    (loss : ↥F → ℝ) (hτ : 0 < σ.temperature) (hc : ∀ j, 0 ≤ σ.coeff j)
    (hm : ∀ j, σ.size j < Fintype.card I) :
    hellingerSq (avoidOptimizer F i σ loss)
      (optimizer loss σ.temperature (restrictionCoeff σ) (fun k => restrictionOn F k.2.val)) ≤
      8 * ((∑ j, σ.coeff j * ((σ.size j : ℝ) / Fintype.card I)) / σ.temperature)^2 := by
  let r := fun k : CoupledSampleSubset i σ => restrictionOn F (swapSource i k.2).val
  let s := fun k : CoupledSampleSubset i σ => restrictionOn F (swapTarget i k.2).val.val
  let w := coupledCoeff i σ
  let W := ∑ j, σ.coeff j * ((σ.size j : ℝ) / Fintype.card I)
  have hw (k : CoupledSampleSubset i σ) : 0 ≤ w k := mul_nonneg (hc k.1) (swapWeight_nonneg i k.2)
  have hgrad (p : ↥F → ℝ) (hp : IsLaw p) (hpos : ∀ a, 0 < p a) :
      ∑ a, p a * (∑ k, w k * (Real.log (marginal (s k) p (s k a)) -
        Real.log (marginal (r k) p (r k a))))^2 ≤ 32 * W^2 := by
    let g := fun k a => Real.log (marginal (s k) p (s k a)) - Real.log (marginal (r k) p (r k a))
    have he (k : CoupledSampleSubset i σ) (a : ↥F) : w k * g k a = coupledChangedCoeff i σ k * g k a := by
      obtain ⟨j, k⟩ := k
      cases k with
      | inl k =>
        have hz : g ⟨j, Sum.inl k⟩ a = 0 := by
          change Real.log (marginal (restrictionOn F k.val.val) p (restrictionOn F k.val.val a)) -
            Real.log (marginal (restrictionOn F k.val.val) p (restrictionOn F k.val.val a)) = 0
          exact sub_self _
        rw [hz, mul_zero, mul_zero]
      | inr k => rfl
    have hh (k : CoupledSampleSubset i σ) : ∑ a, p a * (g k a)^2 ≤ 32 := by
      obtain ⟨j, k⟩ := k
      cases k with
      | inl k =>
        have hzero (a : ↥F) : g ⟨j, Sum.inl k⟩ a = 0 := by
          change Real.log (marginal (restrictionOn F k.val.val) p (restrictionOn F k.val.val a)) -
            Real.log (marginal (restrictionOn F k.val.val) p (restrictionOn F k.val.val a)) = 0
          exact sub_self _
        simp [hzero]
      | inr k =>
        let C := k.1.val.val.erase i
        let j' := k.2.val
        have he : insert i C = k.1.val.val := Finset.insert_erase k.1.property
        have hh := restrictionOn_swap_gradient_bound F C i j' hp hpos
        rw [he] at hh
        exact hh
    change ∑ a, p a * (∑ k, w k * g k a)^2 ≤ _
    simp_rw [he]
    have hbound := weighted_gradient_sum_bound (coupledChangedCoeff i σ) g hp.1
      (fun k => by obtain ⟨j, k⟩ := k; cases k; exacts [le_rfl, hw _]) hh
    rw [sum_coupledChangedCoeff i σ hm, mul_comm] at hbound
    exact hbound
  have h := optimizer_replace_restrictions loss w r s hτ hw hgrad
  have he₁ : optimizer loss σ.temperature w r =
      optimizer loss σ.temperature (restrictionCoeff σ) (fun k => restrictionOn F k.2.val) := by
    refine minimizer_unique (coeff := restrictionCoeff σ)
      (restriction := fun k => restrictionOn F k.2.val)
      hτ (fun k => div_nonneg (hc k.1) (by positivity))
      (optimizer_isLaw _ _ _ _) (optimizer_isLaw _ _ _ _) ?_ (optimizer_min _ _ _ _)
    intro q hq
    have hmin := optimizer_min loss σ.temperature w r q hq
    dsimp only [w, r] at hmin
    rw [coupledSource_objective F i σ loss _ hm, coupledSource_objective F i σ loss _ hm] at hmin
    exact hmin
  have he₂ : optimizer loss σ.temperature w s = avoidOptimizer F i σ loss := by
    unfold avoidOptimizer
    refine minimizer_unique (coeff := avoidingRestrictionCoeff i σ)
      (restriction := fun k => restrictionOn F k.2.val.val)
      hτ (fun k => div_nonneg (hc k.1) (by positivity))
      (optimizer_isLaw _ _ _ _) (optimizer_isLaw _ _ _ _) ?_ (optimizer_min _ _ _ _)
    intro q hq
    have hmin := optimizer_min loss σ.temperature w s q hq
    dsimp only [w, s] at hmin
    rw [coupledTarget_objective F i σ loss _ hm, coupledTarget_objective F i σ loss _ hm] at hmin
    exact hmin
  rw [he₁, he₂] at h
  convert h using 1
  all_goals try (with_reducible_and_instances rfl)
  ring

end AgnosticVC
end

-- ===== from sc/lean/Conjectures/AgnosticVC/OptimizerCollapse.lean =====
section
open scoped BigOperators

namespace AgnosticVC

variable {α β κ : Type*} [Fintype α] [Fintype β] [Fintype κ]
variable {γ : κ → Type*} [∀ j, Fintype (γ j)]

theorem marginal_comp {δ : Type*} (r : α → β) (s : β → δ) (p : α → ℝ) :
    marginal s (marginal r p) = marginal (s ∘ r) p := by
  classical
  funext c
  have h := marginal_weighted_sum r p (fun b => if s b = c then (1 : ℝ) else 0)
  simpa only [marginal, Finset.sum_filter, mul_ite, mul_one, mul_zero, Function.comp_apply] using h

/-- Number of candidates with a given coarser trace. -/
noncomputable def fiberSize (r : α → β) (b : β) : ℕ := by
  classical
  exact (Finset.univ.filter (fun a => r a = b)).card

omit [Fintype β] in
theorem fiberSize_pos (r : α → β) {b : β} (hb : ∃ a, r a = b) : 0 < fiberSize r b := by
  classical
  obtain ⟨a, ha⟩ := hb
  exact Finset.card_pos.mpr ⟨a, by simp [ha]⟩

/-- Lift a law on the coarser traces by splitting each mass equally among its extensions. -/
noncomputable def equalLift (r : α → β) (q : β → ℝ) (a : α) : ℝ :=
  q (r a) / (fiberSize r (r a) : ℝ)

omit [Fintype β] in
theorem marginal_equalLift (r : α → β) (hr : Function.Surjective r) (q : β → ℝ) :
    marginal r (equalLift r q) = q := by
  classical
  funext b
  have hc : (fiberSize r b : ℝ) ≠ 0 := by exact_mod_cast (fiberSize_pos r (hr b)).ne'
  unfold marginal
  calc
    _ = ∑ a ∈ Finset.univ.filter (fun a => r a = b), q b / (fiberSize r b : ℝ) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [equalLift, (Finset.mem_filter.mp ha).2]
    _ = q b := by
      rw [Finset.sum_const, nsmul_eq_mul]
      change (fiberSize r b : ℝ) * (q b / (fiberSize r b : ℝ)) = q b
      field_simp

theorem equalLift_isLaw (r : α → β) (hr : Function.Surjective r) {q : β → ℝ} (hq : IsLaw q) :
    IsLaw (equalLift r q) := by
  refine ⟨fun a => div_nonneg (hq.1 (r a)) (by positivity), ?_⟩
  rw [← marginal_sum r, marginal_equalLift r hr, hq.2]

omit [Fintype β] in
theorem equalLift_marginal_of_const (r : α → β) (p : α → ℝ)
    (hp : ∀ a b, r a = r b → p a = p b) : equalLift r (marginal r p) = p := by
  classical
  funext a
  have hc : (fiberSize r (r a) : ℝ) ≠ 0 := by exact_mod_cast (fiberSize_pos r ⟨a, rfl⟩).ne'
  unfold equalLift
  have h : marginal r p (r a) = (fiberSize r (r a) : ℝ) * p a := by
    unfold marginal
    calc
      _ = ∑ b ∈ Finset.univ.filter (fun b => r b = r a), p a :=
        Finset.sum_congr rfl fun b hb => hp b a (Finset.mem_filter.mp hb).2
      _ = _ := by simp [fiberSize, Finset.sum_const, nsmul_eq_mul]
  rw [h, mul_comm, mul_div_cancel_right₀ _ hc]

/-- Splitting a coarse mass over `k` equal extensions adds its mass times `log k` to entropy. -/
theorem negEntropy_equalLift (r : α → β) (hr : Function.Surjective r) (q : β → ℝ) :
    negEntropy (equalLift r q) = negEntropy q - expected q (fun b => Real.log (fiberSize r b)) := by
  classical
  unfold negEntropy expected
  rw [← Finset.sum_fiberwise Finset.univ r (fun a => equalLift r q a * Real.log (equalLift r q a)),
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hc : (fiberSize r b : ℝ) ≠ 0 := by exact_mod_cast (fiberSize_pos r (hr b)).ne'
  let k : ℝ := fiberSize r b
  calc
    _ = ∑ a ∈ Finset.univ.filter (fun a => r a = b), (q b / k) * Real.log (q b / k) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [equalLift, (Finset.mem_filter.mp ha).2]
    _ = k * ((q b / k) * Real.log (q b / k)) := by
      simp [Finset.sum_const, nsmul_eq_mul, fiberSize, k]
    _ = _ := by
      by_cases hq : q b = 0
      · simp [hq]
      · change k * ((q b / k) * Real.log (q b / k)) = q b * Real.log (q b) - q b * Real.log k
        rw [Real.log_div hq hc, ← mul_assoc]
        have he : k * (q b / k) = q b := by
          have hk : k ≠ 0 := hc
          field_simp
        rw [he, mul_sub]

omit [Fintype β] in
/-- Under a restriction scheme and loss defined on coarse traces, the full-support optimizing law
splits each coarse mass evenly on its fiber. -/
theorem optimizer_eq_equalLift [Nonempty α] (r : α → β) (loss : β → ℝ) {τ : ℝ}
    {coeff : κ → ℝ} (restriction : ∀ j, β → γ j) (hτ : 0 < τ) (hc : ∀ j, 0 ≤ coeff j) :
    let p := optimizer (loss ∘ r) τ coeff (fun j => restriction j ∘ r)
    p = equalLift r (marginal r p) := by
  intro p
  apply (equalLift_marginal_of_const r p ?_).symm
  intro a b hab
  have hp : IsLaw p := optimizer_isLaw _ _ _ _
  have hpos : ∀ x, 0 < p x := optimizer_pos _ _ hτ hc
  have he := minimizer_gradient_constant hp hpos
    (optimizer_min (loss ∘ r) τ coeff (fun j => restriction j ∘ r)) a b
  unfold objectiveGradient at he
  simp only [Function.comp_apply, hab, add_left_inj] at he
  have hh : Real.log (p a) = Real.log (p b) := by nlinarith only [he, hτ]
  exact Real.log_injOn_pos (hpos a) (hpos b) hh

/-- Evaluating the full objective on an equal lift subtracts the average log multiplicity from
the coarse objective, with the same full-entropy coefficient. -/
theorem objective_equalLift (r : α → β) (hr : Function.Surjective r) (loss : β → ℝ)
    (τ : ℝ) (coeff : κ → ℝ) (restriction : ∀ j, β → γ j) (q : β → ℝ) :
    objective (loss ∘ r) τ coeff (fun j => restriction j ∘ r) (equalLift r q) =
      objective loss τ coeff restriction q - τ * expected q (fun b => Real.log (fiberSize r b)) := by
  have hl : expected (equalLift r q) (loss ∘ r) = expected q loss := by
    simp only [expected, Function.comp_apply]
    rw [← marginal_weighted_sum r _ loss, marginal_equalLift r hr]
  unfold objective
  simp_rw [hl, negEntropy_equalLift r hr, ← marginal_comp r, marginal_equalLift r hr]
  ring

/-- Relative entropy cost of discarding redundant candidates. No bound on the size of a fiber is
needed: the penalty is the optimizing law's expected log fiber size. -/
theorem optimizer_collapse_relativeEntropy [Nonempty α] [Nonempty β]
    (r : α → β) (hr : Function.Surjective r) (loss : β → ℝ) {τ : ℝ} {coeff : κ → ℝ}
    (restriction : ∀ j, β → γ j) (hτ : 0 < τ) (hc : ∀ j, 0 ≤ coeff j) :
    let p := marginal r (optimizer (loss ∘ r) τ coeff (fun j => restriction j ∘ r))
    let q := optimizer loss τ coeff restriction
    relativeEntropy p q ≤ expected p (fun b => Real.log (fiberSize r b)) := by
  intro p q
  let full := optimizer (loss ∘ r) τ coeff (fun j => restriction j ∘ r)
  have hp : IsLaw p := (optimizer_isLaw _ _ _ _).marginal r
  have hopt := optimizer_min (loss ∘ r) τ coeff (fun j => restriction j ∘ r)
    (equalLift r q) (equalLift_isLaw r hr (optimizer_isLaw loss τ coeff restriction))
  have he : full = equalLift r p := optimizer_eq_equalLift r loss restriction hτ hc
  change objective (loss ∘ r) τ coeff (fun j => restriction j ∘ r) full ≤
    objective (loss ∘ r) τ coeff (fun j => restriction j ∘ r) (equalLift r q) at hopt
  rw [he, objective_equalLift r hr, objective_equalLift r hr] at hopt
  have hgap := minimizer_relativeEntropy_le_gap hc
    (optimizer_isLaw loss τ coeff restriction) hp
    (optimizer_pos loss restriction hτ hc) (optimizer_min loss τ coeff restriction)
  have hnon (b : β) : 0 ≤ Real.log (fiberSize r b) := Real.log_nonneg (by
    exact_mod_cast Nat.one_le_of_lt (fiberSize_pos r (hr b)))
  have hQ : 0 ≤ τ * expected q (fun b => Real.log (fiberSize r b)) :=
    mul_nonneg hτ.le (Finset.sum_nonneg fun b _ => mul_nonneg ((optimizer_isLaw loss τ coeff restriction).1 b) (hnon b))
  apply le_of_mul_le_mul_left _ hτ
  linarith only [hopt, hgap, hQ]

private theorem sqrt_sub_sq_le_relative {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) :
    (√x - √y)^2 ≤ x * Real.log (x / y) + y - x := by
  rcases hx.eq_or_lt with h | h
  · rw [← h]
    simp [Real.sq_sqrt hy.le]
  have hsx := Real.sqrt_pos.mpr h
  have hsy := Real.sqrt_pos.mpr hy
  have hl := Real.log_le_sub_one_of_pos (div_pos hsy hsx)
  rw [Real.log_div hsy.ne' hsx.ne', Real.log_sqrt hy.le, Real.log_sqrt hx] at hl
  have hm := mul_le_mul_of_nonneg_left hl (show 0 ≤ 2 * x by positivity)
  have he : (2 * x) * (√y / √x - 1) = 2 * √x * √y - 2 * x := by
    nth_rewrite 1 [← Real.sq_sqrt hx]
    field_simp [hsx.ne']
    nlinarith only [Real.sq_sqrt hx]
  rw [he] at hm
  rw [Real.log_div h.ne' hy.ne']
  nlinarith only [hm, Real.sq_sqrt hx, Real.sq_sqrt hy.le]

/-- Squared Hellinger distance is bounded by relative entropy with a positive reference law. -/
theorem hellingerSq_le_relativeEntropy {p q : α → ℝ} (hp : IsLaw p) (hq : IsLaw q)
    (hpos : ∀ a, 0 < q a) : hellingerSq p q ≤ relativeEntropy p q := by
  have h := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => sqrt_sub_sq_le_relative (hp.1 a) (hpos a)
  simpa only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hp.2, hq.2, add_sub_cancel_right,
    hellingerSq, relativeEntropy] using h

omit [Fintype α] in
/-- Pushing forward through an injection preserves the mass of each source point. -/
theorem marginal_injective_apply {s : β → α} (hs : Function.Injective s) (q : β → ℝ) (b : β) :
    marginal s q (s b) = q b := by
  classical
  unfold marginal
  refine Finset.sum_eq_single b ?_ ?_
  · exact fun c hc hcb => False.elim (hcb (hs (Finset.mem_filter.mp hc).2))
  · simp

/-- An injective relabeling preserves squared Hellinger distance. -/
theorem hellingerSq_marginal_injective (s : β → α) (hs : Function.Injective s) (p q : β → ℝ) :
    hellingerSq (marginal s p) (marginal s q) = hellingerSq p q := by
  classical
  unfold hellingerSq
  calc
    _ = ∑ a ∈ Finset.univ.image s, (√(marginal s p a) - √(marginal s q a))^2 := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun a _ ha => ?_
      have hb : ¬ ∃ b, s b = a := by
        simpa only [Finset.mem_image, Finset.mem_univ, true_and] using ha
      simp [marginal_zero_of_no_preimage s _ hb]
    _ = _ := by
      rw [Finset.sum_image (fun x _ y _ h => hs h)]
      exact Finset.sum_congr rfl fun b _ => by rw [marginal_injective_apply hs, marginal_injective_apply hs]

/-- The Hellinger cost of placing every equal-split fiber entirely on a chosen section. -/
theorem hellingerSq_equalLift_collapse (r : α → β) (s : β → α)
    (hs : Function.LeftInverse r s) {q : β → ℝ} (hq : IsLaw q) :
    hellingerSq (equalLift r q) (marginal s q) =
      ∑ b, q b * (2 - 2 / √(fiberSize r b : ℝ)) := by
  have hLift := equalLift_isLaw r hs.rightInverse.surjective hq
  have hEmbed := hq.marginal s
  have hmul (a : α) : √(equalLift r q a) * √(marginal s q a) =
      marginal s q a * (√(equalLift r q a) / √(marginal s q a)) := by
    by_cases h : marginal s q a = 0
    · simp [h]
    have hh := (Real.sqrt_pos.mpr (lt_of_le_of_ne (hEmbed.1 a) (Ne.symm h))).ne'
    field_simp [hh]
    rw [Real.sq_sqrt (hEmbed.1 a)]
  have hL (b : β) : equalLift r q (s b) = q b / (fiberSize r b : ℝ) := by simp [equalLift, hs b]
  have hsum : (∑ a, √(equalLift r q a) * √(marginal s q a)) =
      ∑ b, q b / √(fiberSize r b : ℝ) := by
    simp_rw [hmul, marginal_weighted_sum s q (fun a => √(equalLift r q a) / √(marginal s q a)),
      marginal_injective_apply hs.injective, hL]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Real.sqrt_div (hq.1 b)]
    by_cases hz : q b = 0
    · simp [hz]
    have hq' := (Real.sqrt_pos.mpr (lt_of_le_of_ne (hq.1 b) (Ne.symm hz))).ne'
    have hk : √(fiberSize r b : ℝ) ≠ 0 :=
      (Real.sqrt_pos.mpr (by exact_mod_cast fiberSize_pos r ⟨s b, hs b⟩)).ne'
    field_simp [hq', hk]
  have hsq (a : α) : (√(equalLift r q a) - √(marginal s q a))^2 =
      equalLift r q a + marginal s q a - 2 * (√(equalLift r q a) * √(marginal s q a)) := by
    nlinarith only [Real.sq_sqrt (hLift.1 a), Real.sq_sqrt (hEmbed.1 a)]
  unfold hellingerSq
  simp only [hsq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    hLift.2, hEmbed.2, hsum]
  have he (b : β) : q b * (2 / √(fiberSize r b : ℝ)) = 2 * (q b / √(fiberSize r b : ℝ)) := by ring
  simp only [mul_sub, Finset.sum_sub_distrib, he, ← Finset.sum_mul, ← Finset.mul_sum, hq.2, one_mul]
  ring

/-- Mass carried by coarser traces with two extensions. -/
noncomputable def doubleMass (r : α → β) (q : β → ℝ) : ℝ := by
  classical
  exact ∑ b ∈ Finset.univ.filter (fun b => fiberSize r b = 2), q b

theorem doubleMass_nonneg (r : α → β) {q : β → ℝ} (hq : IsLaw q) : 0 ≤ doubleMass r q :=
  Finset.sum_nonneg fun b _ => hq.1 b

theorem expected_log_fiberSize_eq_doubleMass (r : α → β) (q : β → ℝ)
    (hsize : ∀ b, fiberSize r b = 1 ∨ fiberSize r b = 2) :
    expected q (fun b => Real.log (fiberSize r b)) = Real.log 2 * doubleMass r q := by
  classical
  unfold expected doubleMass
  rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ => ?_
  rcases hsize b with h | h <;> simp [h, mul_comm]

theorem mass_le_two_mass_add_hellingerSq (p q : α → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hq : ∀ a, 0 ≤ q a) (E : Finset α) :
    (∑ a ∈ E, q a) ≤ 2 * (∑ a ∈ E, p a) + 2 * hellingerSq p q := by
  have hcoord (a : α) : q a ≤ 2 * p a + 2 * (√(p a) - √(q a))^2 := by
    nlinarith only [Real.sq_sqrt (hp a), Real.sq_sqrt (hq a),
      sq_nonneg (2 * √(p a) - √(q a))]
  have hsum := Finset.sum_le_sum fun a (_ : a ∈ E) => hcoord a
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have hh : (∑ a ∈ E, (√(p a) - √(q a))^2) ≤ hellingerSq p q :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ E) fun a _ _ => sq_nonneg _
  linarith only [hsum, hh]

theorem doubleMass_le_marked [DecidableEq α] (r : α → β) (mark : β → α) (hm : Function.LeftInverse r mark)
    {p : α → ℝ} {q : β → ℝ} (hp : IsLaw p) (hq : IsLaw q) :
    doubleMass r q ≤ 4 * (∑ a ∈ (Finset.univ.filter (fun b => fiberSize r b = 2)).image mark, p a) +
      4 * hellingerSq p (equalLift r q) := by
  classical
  let E := (Finset.univ.filter (fun b => fiberSize r b = 2)).image mark
  have hmass : (∑ a ∈ E, equalLift r q a) = doubleMass r q / 2 := by
    unfold E doubleMass
    rw [Finset.sum_image (fun x _ y _ h => hm.injective h), Finset.sum_div]
    refine Finset.sum_congr rfl fun b hb => ?_
    simp [equalLift, hm b, (Finset.mem_filter.mp hb).2]
  have hh := mass_le_two_mass_add_hellingerSq p (equalLift r q) hp.1
    (equalLift_isLaw r hm.rightInverse.surjective hq).1 E
  rw [hmass] at hh
  linarith only [hh]

/-- The optimizer comparison and fiber collapse together cost at most four times the mass of
coarse traces with two extensions. -/
theorem optimizer_collapse_hellingerSq [Nonempty α] [Nonempty β]
    (r : α → β) (s : β → α) (hs : Function.LeftInverse r s) (loss : β → ℝ) {τ : ℝ}
    {coeff : κ → ℝ} (restriction : ∀ j, β → γ j) (hτ : 0 < τ) (hc : ∀ j, 0 ≤ coeff j)
    (hsize : ∀ b, fiberSize r b = 1 ∨ fiberSize r b = 2) :
    let f := optimizer (loss ∘ r) τ coeff (fun j => restriction j ∘ r)
    let q := optimizer loss τ coeff restriction
    hellingerSq f (marginal s q) ≤ 4 * doubleMass r (marginal r f) := by
  intro f q
  let p := marginal r f
  have hp : IsLaw p := (optimizer_isLaw _ _ _ _).marginal r
  have hpos : ∀ b, 0 < q b := optimizer_pos _ _ hτ hc
  have hsmall : hellingerSq (marginal s p) (marginal s q) ≤ doubleMass r p := by
    rw [hellingerSq_marginal_injective s hs.injective]
    have h₁ := hellingerSq_le_relativeEntropy hp (optimizer_isLaw loss τ coeff restriction) hpos
    have h₂ := optimizer_collapse_relativeEntropy r hs.rightInverse.surjective loss restriction hτ hc
    have he := expected_log_fiberSize_eq_doubleMass r p hsize
    change relativeEntropy p q ≤ expected p (fun b => Real.log (fiberSize r b)) at h₂
    rw [he] at h₂
    have hl := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    have hh : Real.log 2 * doubleMass r p ≤ 1 * doubleMass r p :=
      mul_le_mul_of_nonneg_right (by linarith only [hl]) (doubleMass_nonneg r hp)
    linarith only [h₁, h₂, hh]
  have hbare : hellingerSq f (marginal s p) ≤ doubleMass r p := by
    have he : f = equalLift r p := optimizer_eq_equalLift r loss restriction hτ hc
    rw [he, hellingerSq_equalLift_collapse r s hs hp]
    classical
    unfold doubleMass
    rw [Finset.sum_filter]
    refine Finset.sum_le_sum fun b _ => ?_
    rcases hsize b with h | h
    · norm_num [h]
    · have hs₂ : 0 < √(2 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
      have hu : √(2 : ℝ) ≤ 2 := by nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), hs₂]
      have hd : 1 ≤ 2 / √(2 : ℝ) := (le_div_iff₀ hs₂).mpr (by linarith only [hu])
      simp only [h, Nat.cast_ofNat, ite_true]
      exact (mul_le_mul_of_nonneg_left (show 2 - 2 / √(2 : ℝ) ≤ 1 by linarith only [hd]) (hp.1 b)).trans_eq (mul_one _)
  have h := hellingerSq_triangle f (marginal s q) (marginal s p)
  rw [hellingerSq_comm (marginal s q) (marginal s p)] at h
  linarith only [h, hbare, hsmall]

end AgnosticVC
end

-- ===== from sc/lean/Conjectures/AgnosticVC/OptimizerDeletionFibers.lean =====
section
open scoped BigOperators

namespace AgnosticVC

variable {I : Type*} [Fintype I] [DecidableEq I]

abbrev DeletedFamily (F : Finset (Finset I)) (i : I) := traceRestriction F (Finset.univ.erase i)

theorem erase_inter_univ (i : I) (v : Finset I) : (Finset.univ.erase i) ∩ v = v.erase i := by
  ext x
  simp

/-- The trace map obtained by forgetting one coordinate. -/
def forgetTrace (F : Finset (Finset I)) (i : I) (v : ↥F) : ↥(DeletedFamily F i) :=
  ⟨v.val.erase i, Finset.mem_image.mpr ⟨v.val, v.property, erase_inter_univ i v.val⟩⟩

theorem forgetTrace_surjective (F : Finset (Finset I)) (i : I) :
    Function.Surjective (forgetTrace F i) := by
  intro s
  obtain ⟨v, hv, he⟩ := Finset.mem_image.mp s.property
  exact ⟨⟨v, hv⟩, Subtype.ext ((erase_inter_univ i v).symm.trans he)⟩

theorem notMem_deleted (F : Finset (Finset I)) (i : I) (s : ↥(DeletedFamily F i)) :
    i ∉ s.val := by
  obtain ⟨v, rfl⟩ := forgetTrace_surjective F i s
  exact Finset.notMem_erase _ _

omit [Fintype I] in
private theorem eq_or_eq_insert_of_erase {i : I} {v b : Finset I} (he : v.erase i = b) :
    v = b ∨ v = insert i b := by
  by_cases h : i ∈ v
  · exact Or.inr (by rw [← he, Finset.insert_erase h])
  · exact Or.inl (by rwa [Finset.erase_eq_self.mpr h] at he)

private theorem fiberSize_forgetTrace (F : Finset (Finset I)) (i : I) (b : ↥(DeletedFamily F i)) :
    fiberSize (forgetTrace F i) b =
      (({b.val, insert i b.val} : Finset (Finset I)).filter (fun v => v ∈ F)).card := by
  classical
  unfold fiberSize
  rw [← Finset.card_image_of_injective _ Subtype.val_injective]
  apply congrArg Finset.card
  ext v
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨eq_or_eq_insert_of_erase (congrArg Subtype.val ha), a.property⟩
  · rintro ⟨hv | hv, hF⟩
    · refine ⟨⟨v, hF⟩, Subtype.ext ?_, rfl⟩
      exact Finset.erase_eq_self.mpr (hv ▸ notMem_deleted F i b) |>.trans hv
    · refine ⟨⟨v, hF⟩, Subtype.ext ?_, rfl⟩
      change v.erase i = b.val
      rw [hv, Finset.erase_insert (notMem_deleted F i b)]

theorem fiberSize_forgetTrace_cases (F : Finset (Finset I)) (i : I) (b : ↥(DeletedFamily F i)) :
    fiberSize (forgetTrace F i) b = 1 ∨ fiberSize (forgetTrace F i) b = 2 := by
  have hp := fiberSize_pos (forgetTrace F i) (forgetTrace_surjective F i b)
  have hc : fiberSize (forgetTrace F i) b ≤ 2 := by
    rw [fiberSize_forgetTrace]
    exact (Finset.card_filter_le _ _).trans (Finset.card_le_two (a := b.val) (b := insert i b.val))
  omega

theorem fiberSize_forgetTrace_eq_two_iff (F : Finset (Finset I)) (i : I) (b : ↥(DeletedFamily F i)) :
    fiberSize (forgetTrace F i) b = 2 ↔ b.val ∈ oneInclusionEdges F i := by
  have hi := notMem_deleted F i b
  have hne : b.val ≠ insert i b.val := fun he => hi (he ▸ Finset.mem_insert_self i b.val)
  rw [fiberSize_forgetTrace, mem_oneInclusionEdges]
  simp only [hi, not_false_eq_true, true_and]
  by_cases h₀ : b.val ∈ F <;> by_cases h₁ : insert i b.val ∈ F <;>
    simp [Finset.filter_insert, Finset.filter_singleton, h₀, h₁, hne]

/-- Extend a law by zero to all binary traces, including unrealized ones. -/
noncomputable def traceMassOn (F : Finset (Finset I)) (p : ↥F → ℝ) (s : Finset I) : ℝ :=
  if h : s ∈ F then p ⟨s, h⟩ else 0

omit [Fintype I] in
@[simp] theorem traceMassOn_apply (F : Finset (Finset I)) (p : ↥F → ℝ) (v : ↥F) :
    traceMassOn F p v.val = p v := by simp [traceMassOn, v.property]

private noncomputable def markDeletionFiber (F : Finset (Finset I)) (i : I) (p : ↥F → ℝ)
    (b : ↥(DeletedFamily F i)) : ↥F := by
  classical
  by_cases hb : b.val ∈ oneInclusionEdges F i
  · have h₀ := (mem_oneInclusionEdges.mp hb).1
    have h₁ := (mem_oneInclusionEdges.mp hb).2.2
    exact if p ⟨b.val, h₀⟩ ≤ p ⟨insert i b.val, h₁⟩ then ⟨b.val, h₀⟩ else ⟨insert i b.val, h₁⟩
  · exact Classical.choose (forgetTrace_surjective F i b)

private theorem markDeletionFiber_section (F : Finset (Finset I)) (i : I) (p : ↥F → ℝ) :
    Function.LeftInverse (forgetTrace F i) (markDeletionFiber F i p) := by
  classical
  intro b
  unfold markDeletionFiber
  split
  · dsimp only
    split
    · apply Subtype.ext
      exact Finset.erase_eq_self.mpr (notMem_deleted F i b)
    · apply Subtype.ext
      exact Finset.erase_insert (notMem_deleted F i b)
  · exact Classical.choose_spec (forgetTrace_surjective F i b)

private theorem markDeletionFiber_mass (F : Finset (Finset I)) (i : I) (p : ↥F → ℝ)
    (b : ↥(DeletedFamily F i)) (hb : b.val ∈ oneInclusionEdges F i) :
    p (markDeletionFiber F i p b) = min (traceMassOn F p b.val) (traceMassOn F p (insert i b.val)) := by
  classical
  have h₀ := (mem_oneInclusionEdges.mp hb).1
  have h₁ := (mem_oneInclusionEdges.mp hb).2.2
  unfold markDeletionFiber
  simp only [dif_pos hb, traceMassOn, dif_pos h₀, dif_pos h₁]
  split
  · exact (min_eq_left ‹_›).symm
  · exact (min_eq_right (le_of_not_ge ‹_›)).symm

private theorem marked_mass_eq_edge_sum (F : Finset (Finset I)) (i : I) (p : ↥F → ℝ) :
    (∑ a ∈ (Finset.univ.filter (fun b => fiberSize (forgetTrace F i) b = 2)).image
        (markDeletionFiber F i p), p a) =
      ∑ b ∈ oneInclusionEdges F i, min (traceMassOn F p b) (traceMassOn F p (insert i b)) := by
  classical
  have hs := markDeletionFiber_section F i p
  rw [Finset.sum_image (fun x _ y _ h => hs.injective h)]
  have he : (Finset.univ.filter (fun b => fiberSize (forgetTrace F i) b = 2)).image
      Subtype.val = oneInclusionEdges F i := by
    ext b
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      fiberSize_forgetTrace_eq_two_iff]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv
    · intro hb
      obtain ⟨h₀, hi, _⟩ := mem_oneInclusionEdges.mp hb
      have hmem : b ∈ DeletedFamily F i := Finset.mem_image.mpr
        ⟨b, h₀, (erase_inter_univ i b).trans (Finset.erase_eq_self.mpr hi)⟩
      exact ⟨⟨b, hmem⟩, hb, rfl⟩
  rw [← he, Finset.sum_image (fun x _ y _ h => Subtype.val_injective h)]
  exact Finset.sum_congr rfl fun b hb => markDeletionFiber_mass F i p b
    ((fiberSize_forgetTrace_eq_two_iff F i b).mp (Finset.mem_filter.mp hb).2)

/-- After erasing one position, the mass of two-element fibers under any equal lift is controlled
by the original law's smaller endpoint masses, and the Hellinger change in reaching the lift. -/
theorem doubleMass_forgetTrace_le (F : Finset (Finset I)) (i : I) (p : ↥F → ℝ)
    (q : ↥(DeletedFamily F i) → ℝ) (hp : IsLaw p) (hq : IsLaw q) :
    doubleMass (forgetTrace F i) q ≤
      4 * (∑ b ∈ oneInclusionEdges F i, min (traceMassOn F p b) (traceMassOn F p (insert i b))) +
      4 * hellingerSq p (equalLift (forgetTrace F i) q) := by
  have h := doubleMass_le_marked (forgetTrace F i) (markDeletionFiber F i p)
    (markDeletionFiber_section F i p) hp hq
  rwa [marked_mass_eq_edge_sum F i p] at h

/-- Summing the marked mass bound over all forgotten positions adds at most four times the VC
dimension to the accumulated Hellinger error. -/
theorem sum_doubleMass_forgetTrace_le (F : Finset (Finset I)) (p : ↥F → ℝ)
    (q : ∀ i, ↥(DeletedFamily F i) → ℝ) (hp : IsLaw p) (hq : ∀ i, IsLaw (q i)) :
    ∑ i, doubleMass (forgetTrace F i) (q i) ≤ 4 * (F.vcDim : ℝ) +
      4 * ∑ i, hellingerSq p (equalLift (forgetTrace F i) (q i)) := by
  classical
  have hm := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => doubleMass_forgetTrace_le F i p (q i) hp (hq i)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hm
  have hi := weighted_oneInclusionEdges_le F Finset.univ F.vcDim (traceMassOn F p)
    (fun s _ => Finset.subset_univ s) le_rfl (fun s hs => by simpa [traceMassOn, hs] using hp.1 ⟨s, hs⟩)
  have he : ∑ s ∈ F, traceMassOn F p s = 1 := by
    rw [← F.sum_attach]
    simpa [traceMassOn] using hp.2
  rw [he, mul_one] at hi
  linarith only [hm, hi]

end AgnosticVC
end

-- ===== from sc/lean/Conjectures/AgnosticVC/OptimizerDeletion.lean =====
section
open scoped BigOperators

namespace AgnosticVC

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Restrict a deleted trace to surviving positions, using the same realized restriction values
as the full family. -/
def survivingRestriction (F : Finset (Finset I)) (i : I) (σ : Schedule)
    (k : AvoidingSampleSubset i σ) (b : ↥(DeletedFamily F i)) :
    ↥(traceRestriction F k.2.val.val) := by
  refine ⟨k.2.val.val ∩ b.val, ?_⟩
  obtain ⟨v, rfl⟩ := forgetTrace_surjective F i b
  refine Finset.mem_image.mpr ⟨v.val, v.property, ?_⟩
  ext j
  change j ∈ k.2.val.val ∩ v.val ↔ j ∈ k.2.val.val ∩ v.val.erase i
  simp only [Finset.mem_inter, Finset.mem_erase]
  exact ⟨fun ⟨hj, hv⟩ => ⟨hj, fun h => k.2.property (h ▸ hj), hv⟩, fun ⟨hj, _, hv⟩ => ⟨hj, hv⟩⟩

theorem survivingRestriction_comp (F : Finset (Finset I)) (i : I) (σ : Schedule)
    (k : AvoidingSampleSubset i σ) : survivingRestriction F i σ k ∘ forgetTrace F i =
      restrictionOn F k.2.val.val := by
  funext v
  apply Subtype.ext
  change k.2.val.val ∩ v.val.erase i = k.2.val.val ∩ v.val
  ext j
  simp only [Finset.mem_inter, Finset.mem_erase]
  exact ⟨fun ⟨hj, _, hv⟩ => ⟨hj, hv⟩, fun ⟨hj, hv⟩ => ⟨hj, fun h => k.2.property (h ▸ hj), hv⟩⟩

theorem mistakeCount_update_zero_erase (i : I) (y : I → Bool) (w : I → ℝ) (v : Finset I) :
    mistakeCount y (Function.update w i 0) (v.erase i) = mistakeCount y (Function.update w i 0) v := by
  classical
  unfold mistakeCount
  apply Finset.sum_congr rfl
  intro j _
  by_cases he : j = i
  · subst j
    simp
  · simp [Finset.mem_erase, he]

noncomputable def deletedTraceOptimizer (F : Finset (Finset I)) (i : I) [Nonempty ↥(DeletedFamily F i)]
    (σ : Schedule) (y : I → Bool) (w : I → ℝ) : ↥(DeletedFamily F i) → ℝ :=
  optimizer (fun b => mistakeCount y (Function.update w i 0) b.val) σ.temperature
    (avoidingRestrictionCoeff i σ) (survivingRestriction F i σ)

/-- The deleted objective pulled back to full traces is exactly the optimizer with zero loss
weight and restrictions avoiding the deleted row. -/
theorem avoidOptimizer_eq_pullback (F : Finset (Finset I)) [Nonempty ↥F] (i : I) (σ : Schedule)
    (y : I → Bool) (w : I → ℝ) :
    avoidOptimizer F i σ (fun v => mistakeCount y (Function.update w i 0) v.val) =
      optimizer ((fun b : ↥(DeletedFamily F i) => mistakeCount y (Function.update w i 0) b.val) ∘ forgetTrace F i)
        σ.temperature (avoidingRestrictionCoeff i σ) (fun k => survivingRestriction F i σ k ∘ forgetTrace F i) := by
  have he (v : ↥F) : mistakeCount y (Function.update w i 0) v.val =
      mistakeCount y (Function.update w i 0) (forgetTrace F i v).val :=
    (mistakeCount_update_zero_erase i y w v.val).symm
  unfold avoidOptimizer
  simp only [survivingRestriction_comp]
  rw [show (fun v : ↥F => mistakeCount y (Function.update w i 0) v.val) = _ from funext he]
  rfl

/-- The pointwise sum of deletion distances for the actual restriction scheme. The first term
that remains on the right is the sum of loss-only deletion distances. -/
theorem sum_hellingerSq_deleted_le (F : Finset (Finset I)) [Nonempty ↥F]
    [∀ i, Nonempty ↥(DeletedFamily F i)] (σ : Schedule) (y : I → Bool) (w : I → ℝ)
    (sectionRep : ∀ i, ↥(DeletedFamily F i) → ↥F)
    (hs : ∀ i, Function.LeftInverse (forgetTrace F i) (sectionRep i))
    (hτ : 0 < σ.temperature) (hc : ∀ j, 0 ≤ σ.coeff j) (hm : ∀ j, σ.size j < Fintype.card I) :
    let q := optimizer (fun v : ↥F => mistakeCount y w v.val) σ.temperature
      (restrictionCoeff σ) (fun k => restrictionOn F k.2.val)
    let r := fun i => optimizer (fun v : ↥F => mistakeCount y (Function.update w i 0) v.val) σ.temperature
      (restrictionCoeff σ) (fun k => restrictionOn F k.2.val)
    let B := 8 * ((∑ j, σ.coeff j * ((σ.size j : ℝ) / Fintype.card I)) / σ.temperature)^2
    (∑ i, hellingerSq q (marginal (sectionRep i) (deletedTraceOptimizer F i σ y w))) ≤
      32 * (F.vcDim : ℝ) + 68 * ((∑ i, hellingerSq q (r i)) + (Fintype.card I : ℝ) * B) := by
  intro q r B
  let loss' (i : I) (b : ↥(DeletedFamily F i)) := mistakeCount y (Function.update w i 0) b.val
  let f := fun i => avoidOptimizer F i σ (fun v => mistakeCount y (Function.update w i 0) v.val)
  let p := fun i => marginal (forgetTrace F i) (f i)
  let μ := fun i => doubleMass (forgetTrace F i) (p i)
  have hF (i : I) : f i = optimizer (loss' i ∘ forgetTrace F i) σ.temperature
      (avoidingRestrictionCoeff i σ) (fun k => survivingRestriction F i σ k ∘ forgetTrace F i) :=
    avoidOptimizer_eq_pullback F i σ y w
  have hci (i : I) (k : AvoidingSampleSubset i σ) : 0 ≤ avoidingRestrictionCoeff i σ k :=
    div_nonneg (hc k.1) (by positivity)
  have hE (i : I) : f i = equalLift (forgetTrace F i) (p i) := by
    change f i = equalLift (forgetTrace F i) (marginal (forgetTrace F i) (f i))
    rw [hF i]
    exact optimizer_eq_equalLift (forgetTrace F i) (loss' i) (survivingRestriction F i σ) hτ (hci i)
  have hq : IsLaw q := optimizer_isLaw _ _ _ _
  have hp (i : I) : IsLaw (p i) := (optimizer_isLaw _ _ _ _).marginal _
  have hbound := sum_doubleMass_forgetTrace_le F q p hq hp
  simp_rw [← hE] at hbound
  have hf (i : I) : hellingerSq (f i) (r i) ≤ B :=
    optimizer_remove_restrictions F i σ _ hτ hc hm
  have hcollapse (i : I) : hellingerSq (f i) (marginal (sectionRep i) (deletedTraceOptimizer F i σ y w)) ≤ 4 * μ i := by
    have he := optimizer_collapse_hellingerSq (forgetTrace F i) (sectionRep i) (hs i)
      (loss' i) (survivingRestriction F i σ) hτ (hci i) (fiberSize_forgetTrace_cases F i)
    let g := optimizer (loss' i ∘ forgetTrace F i) σ.temperature
      (avoidingRestrictionCoeff i σ) (fun k => survivingRestriction F i σ k ∘ forgetTrace F i)
    change hellingerSq g (marginal (sectionRep i) (deletedTraceOptimizer F i σ y w)) ≤
      4 * doubleMass (forgetTrace F i) (marginal (forgetTrace F i) g) at he
    have he' : g = f i := (hF i).symm
    rw [he'] at he
    exact he
  have hqr (i : I) : hellingerSq q (f i) ≤ 2 * (hellingerSq q (r i) + B) := by
    have h := hellingerSq_triangle q (f i) (r i)
    linarith only [h, hf i]
  have hres (i : I) : hellingerSq q (marginal (sectionRep i) (deletedTraceOptimizer F i σ y w)) ≤
      2 * (hellingerSq q (f i) + 4 * μ i) := by
    have h := hellingerSq_triangle q (marginal (sectionRep i) (deletedTraceOptimizer F i σ y w)) (f i)
    rw [hellingerSq_comm (marginal _ _)] at h
    linarith only [h, hcollapse i]
  have hsum₁ := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hqr i
  have hsum₂ := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hres i
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at hsum₁ hsum₂
  change ∑ i, μ i ≤ 4 * (F.vcDim : ℝ) + 4 * ∑ i, hellingerSq q (f i) at hbound
  linarith only [hsum₁, hsum₂, hbound]

end AgnosticVC
end

-- ===== from sc/lean/Conjectures/AgnosticVC/VCRenumber.lean =====
section
namespace AgnosticVC

open Finset
open scoped BigOperators

variable {n : ℕ} {H X : Type*}

lemma exists_map_succAbove (i : Fin (n + 1)) (s : Finset (Fin (n + 1))) (hi : i ∉ s) :
    ∃ t : Finset (Fin n), t.map i.succAboveEmb = s := by
  refine ⟨Finset.univ.filter (fun j => i.succAbove j ∈ s), ?_⟩
  ext j
  simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Fin.coe_succAboveEmb]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact hk
  · intro hj
    obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq (x := j) (y := i) (fun he => hi (he ▸ hj))
    exact ⟨k, hj, rfl⟩

private lemma mem_map_succAbove (i : Fin (n + 1)) (s : Finset (Fin n)) (j : Fin n) :
    i.succAbove j ∈ s.map i.succAboveEmb ↔ j ∈ s := by
  simpa only [Fin.coe_succAboveEmb] using (Finset.mem_map' (f := i.succAboveEmb) (a := j) (s := s))

lemma notMem_map_succAbove (i : Fin (n + 1)) (s : Finset (Fin n)) :
    i ∉ s.map i.succAboveEmb := by
  simp [Finset.mem_map, Fin.succAbove_ne]

/-- Numbering the surviving positions by `Fin n` preserves sizes and bijects the two
families of feature restrictions. -/
noncomputable def avoidingSubsetEquiv (i : Fin (n + 1)) (m : ℕ) :
    SizedSubset (Fin n) m ≃ AvoidingSubset i m := by
  let f (s : SizedSubset (Fin n) m) : AvoidingSubset i m :=
    ⟨⟨s.val.map i.succAboveEmb, (Finset.card_map _).trans s.property⟩,
      notMem_map_succAbove i s.val⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b h
    apply Subtype.ext
    exact Finset.map_injective _ (congrArg (fun s : AvoidingSubset i m => s.val.val) h)
  · intro s
    obtain ⟨t, ht⟩ := exists_map_succAbove i s.val.val s.property
    have hcard : t.card = m := by rw [← Finset.card_map (f := i.succAboveEmb), ht, s.val.property]
    exact ⟨⟨t, hcard⟩, Subtype.ext (Subtype.ext ht)⟩

@[simp] theorem avoidingSubsetEquiv_val (i : Fin (n + 1)) (m : ℕ) (s : SizedSubset (Fin n) m) :
    (avoidingSubsetEquiv i m s).val.val = s.val.map i.succAboveEmb := rfl

/-- Relabel every sampled restriction without changing its level. -/
noncomputable def avoidingSampleSubsetEquiv (i : Fin (n + 1)) (σ : Schedule) :
    SampleSubset (Fin n) σ ≃ AvoidingSampleSubset i σ :=
  Equiv.sigmaCongrRight fun j => avoidingSubsetEquiv i (σ.size j)

private lemma restrictionCoeff_renumber (i : Fin (n + 1)) (σ : Schedule)
    (k : SampleSubset (Fin n) σ) :
    restrictionCoeff σ k = avoidingRestrictionCoeff i σ (avoidingSampleSubsetEquiv i σ k) := by
  change σ.coeff k.1 / (Fintype.card (SizedSubset (Fin n) (σ.size k.1)) : ℝ) =
    σ.coeff k.1 / (Fintype.card (AvoidingSubset i (σ.size k.1)) : ℝ)
  rw [Fintype.card_congr (avoidingSubsetEquiv i (σ.size k.1))]

lemma sampleTrace_map_succAbove (predict : H → X → Bool) (x : Fin (n + 1) → X)
    (i : Fin (n + 1)) (h : H) :
    (sampleTrace predict (x ∘ i.succAbove) h).map i.succAboveEmb =
      (sampleTrace predict x h).erase i := by
  ext j
  by_cases hi : j = i
  · subst j
    simp
  · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hi
    simp [Fin.succAbove_ne]

/-- The realized traces on a tuple with a deleted observation, in its natural order, are
equivalent to the traces with the deleted position erased from the original coordinate type. -/
noncomputable def deletedTraceEquiv (predict : H → X → Bool) (x : Fin (n + 1) → X)
    (i : Fin (n + 1)) : TraceSpace predict (x ∘ i.succAbove) ≃ ↥(DeletedFamily (sampleFamily predict x) i) := by
  let f (v : TraceSpace predict (x ∘ i.succAbove)) : ↥(DeletedFamily (sampleFamily predict x) i) := by
    refine ⟨v.val.map i.succAboveEmb, ?_⟩
    obtain ⟨h, hh⟩ := mem_sampleFamily.mp v.property
    refine Finset.mem_image.mpr ⟨sampleTrace predict x h, sampleTrace_mem predict x h, ?_⟩
    rw [erase_inter_univ, ← hh, sampleTrace_map_succAbove]
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro a b h
    exact Subtype.ext (Finset.map_injective _ (congrArg Subtype.val h))
  · intro b
    obtain ⟨v, rfl⟩ := forgetTrace_surjective (sampleFamily predict x) i b
    obtain ⟨h, hh⟩ := mem_sampleFamily.mp v.property
    refine ⟨⟨sampleTrace predict (x ∘ i.succAbove) h, sampleTrace_mem ..⟩, Subtype.ext ?_⟩
    exact (sampleTrace_map_succAbove predict x i h).trans (congrArg (Finset.erase · i) hh)

@[simp] theorem deletedTraceEquiv_val (predict : H → X → Bool) (x : Fin (n + 1) → X)
    (i : Fin (n + 1)) (v : TraceSpace predict (x ∘ i.succAbove)) :
    (deletedTraceEquiv predict x i v).val = v.val.map i.succAboveEmb := rfl

private lemma forgetTrace_extendTrace_succAbove [TraceOrder H] (predict : H → X → Bool) (x : Fin (n + 1) → X)
    (i : Fin (n + 1)) (v : TraceSpace predict (x ∘ i.succAbove)) :
    forgetTrace (sampleFamily predict x) i (extendTrace predict x i.succAbove v) =
      deletedTraceEquiv predict x i v := by
  apply Subtype.ext
  change (sampleTrace predict x (canonicalRep predict (x ∘ i.succAbove) v)).erase i =
    v.val.map i.succAboveEmb
  rw [← sampleTrace_map_succAbove, canonicalRep_trace]

/-- The global canonical representative specifies the section of the deleted trace map. -/
noncomputable def deletedTraceSection [TraceOrder H] (predict : H → X → Bool) (x : Fin (n + 1) → X)
    (i : Fin (n + 1)) : ↥(DeletedFamily (sampleFamily predict x) i) → TraceSpace predict x :=
  extendTrace predict x i.succAbove ∘ (deletedTraceEquiv predict x i).symm

theorem deletedTraceSection_leftInverse [TraceOrder H] (predict : H → X → Bool) (x : Fin (n + 1) → X)
    (i : Fin (n + 1)) : Function.LeftInverse (forgetTrace (sampleFamily predict x) i)
      (deletedTraceSection predict x i) := by
  intro b
  unfold deletedTraceSection
  simp only [Function.comp_apply, forgetTrace_extendTrace_succAbove, Equiv.apply_symm_apply]

instance deletedTrace_nonempty [Nonempty H] (predict : H → X → Bool) (x : Fin (n + 1) → X)
    (i : Fin (n + 1)) : Nonempty ↥(DeletedFamily (sampleFamily predict x) i) :=
  Nonempty.map (deletedTraceEquiv predict x i) inferInstance

private lemma mistakeCount_map_succAbove (i : Fin (n + 1)) (y : Fin (n + 1) → Bool)
    (w : Fin (n + 1) → ℝ) (v : Finset (Fin n)) :
    mistakeCount (y ∘ i.succAbove) (w ∘ i.succAbove) v =
      mistakeCount y (Function.update w i 0) (v.map i.succAboveEmb) := by
  unfold mistakeCount
  rw [Fin.sum_univ_succAbove _ i]
  simp only [Function.update_self, ite_self, zero_add, Function.comp_apply, mem_map_succAbove,
    Function.update_of_ne (Fin.succAbove_ne _ _)]

private lemma restriction_eq_iff_renumber (predict : H → X → Bool) (x : Fin (n + 1) → X)
    (i : Fin (n + 1)) (σ : Schedule) (k : SampleSubset (Fin n) σ)
    (u v : TraceSpace predict (x ∘ i.succAbove)) :
    restrictTrace predict (x ∘ i.succAbove) σ k u = restrictTrace predict (x ∘ i.succAbove) σ k v ↔
      survivingRestriction (sampleFamily predict x) i σ (avoidingSampleSubsetEquiv i σ k)
        (deletedTraceEquiv predict x i u) =
      survivingRestriction (sampleFamily predict x) i σ (avoidingSampleSubsetEquiv i σ k)
        (deletedTraceEquiv predict x i v) := by
  rw [Subtype.ext_iff, Subtype.ext_iff]
  change k.2.val ∩ u.val = k.2.val ∩ v.val ↔
    k.2.val.map i.succAboveEmb ∩ u.val.map i.succAboveEmb =
      k.2.val.map i.succAboveEmb ∩ v.val.map i.succAboveEmb
  rw [← Finset.map_inter, ← Finset.map_inter, Finset.map_inj]

private lemma negEntropy_marginal_sum_fibers {A B : Type*} [Fintype A] [Fintype B]
    (r : A → B) (p : A → ℝ) : negEntropy (marginal r p) =
      ∑ a, p a * Real.log (marginal r p (r a)) := by
  classical
  unfold negEntropy
  calc
    _ = ∑ b : B, ∑ a ∈ Finset.univ.filter (fun a => r a = b),
        p a * Real.log (marginal r p b) := by
      apply Finset.sum_congr rfl
      intro b hb
      simp only [marginal, Finset.sum_mul]
    _ = ∑ b : B, ∑ a ∈ Finset.univ.filter (fun a => r a = b),
        p a * Real.log (marginal r p (r a)) := by
      apply Finset.sum_congr rfl
      intro b hb
      apply Finset.sum_congr rfl
      intro a ha
      rw [(Finset.mem_filter.mp ha).2]
    _ = _ := Finset.sum_fiberwise Finset.univ r _

private lemma negEntropy_marginal_renumber {A B C D : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (e : A ≃ B) (r : A → C) (s : B → D)
    (h : ∀ u v, r u = r v ↔ s (e u) = s (e v)) (p : B → ℝ) :
    negEntropy (marginal r (p ∘ e)) = negEntropy (marginal s p) := by
  classical
  have hm (v : A) : marginal r (p ∘ e) (r v) = marginal s p (s (e v)) := by
    simp only [marginal, Finset.sum_filter]
    refine Fintype.sum_equiv e _ _ (fun u => ?_)
    simp only [h u v, Function.comp_apply]
  rw [negEntropy_marginal_sum_fibers, negEntropy_marginal_sum_fibers]
  refine Fintype.sum_equiv e _ _ (fun a => ?_)
  simp only [hm a, Function.comp_apply]

private lemma law_renumber {A B : Type*} [Fintype A] [Fintype B]
    (e : A ≃ B) {p : B → ℝ} (hp : IsLaw p) : IsLaw (p ∘ e) := by
  refine ⟨fun a => hp.1 (e a), ?_⟩
  exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).trans hp.2

set_option maxHeartbeats 600000 in
private lemma deletedObjective_eq (predict : H → X → Bool) (x : Fin (n + 1) → X)
    (i : Fin (n + 1)) (σ : Schedule) (y : Fin (n + 1) → Bool) (w : Fin (n + 1) → ℝ)
    (p : ↥(DeletedFamily (sampleFamily predict x) i) → ℝ) :
    objective (fun v => mistakeCount (y ∘ i.succAbove) (w ∘ i.succAbove) v.val) σ.temperature
      (restrictionCoeff σ) (restrictTrace predict (x ∘ i.succAbove) σ) (p ∘ deletedTraceEquiv predict x i) =
    objective (fun b => mistakeCount y (Function.update w i 0) b.val) σ.temperature
      (avoidingRestrictionCoeff i σ) (survivingRestriction (sampleFamily predict x) i σ) p := by
  let e := deletedTraceEquiv predict x i
  let u := avoidingSampleSubsetEquiv i σ
  let r := restrictTrace predict (x ∘ i.succAbove) σ
  let s := survivingRestriction (sampleFamily predict x) i σ
  let l (v : TraceSpace predict (x ∘ i.succAbove)) :=
    mistakeCount (y ∘ i.succAbove) (w ∘ i.succAbove) v.val
  let L (b : ↥(DeletedFamily (sampleFamily predict x) i)) :=
    mistakeCount y (Function.update w i 0) b.val
  have hE : expected (p ∘ e) l = expected p L := by
    unfold expected
    refine Fintype.sum_equiv e _ _ (fun v => ?_)
    exact congrArg (p (e v) * ·) (mistakeCount_map_succAbove i y w v.val)
  have hN : negEntropy (p ∘ e) = negEntropy p := by
    exact Fintype.sum_equiv e _ _ (fun _ => rfl)
  have hR : (∑ k, restrictionCoeff σ k * negEntropy (marginal (r k) (p ∘ e))) =
      ∑ k, avoidingRestrictionCoeff i σ k * negEntropy (marginal (s k) p) := by
    refine Fintype.sum_equiv u _ _ (fun k => ?_)
    have h := negEntropy_marginal_renumber e (r k) (s (u k))
      (restriction_eq_iff_renumber predict x i σ k) p
    rw [h, restrictionCoeff_renumber i σ k]
  change objective l σ.temperature (restrictionCoeff σ) r (p ∘ e) =
    objective L σ.temperature (avoidingRestrictionCoeff i σ) s p
  simp only [objective, hE, hN, hR]

set_option maxHeartbeats 900000 in
/-- Renumbering the surviving positions transforms the quotient optimizer into the actual
learner's law with the original common schedule. -/
theorem traceLaw_deleted_eq [Nonempty H] (predict : H → X → Bool) (x : Fin (n + 1) → X)
    (i : Fin (n + 1)) (σ : Schedule) (y : Fin (n + 1) → Bool) (w : Fin (n + 1) → ℝ)
    (hτ : 0 < σ.temperature) (hc : ∀ j, 0 ≤ σ.coeff j) :
    traceLaw σ predict (x ∘ i.succAbove) (y ∘ i.succAbove) (w ∘ i.succAbove) =
      deletedTraceOptimizer (sampleFamily predict x) i σ y w ∘ deletedTraceEquiv predict x i := by
  let e := deletedTraceEquiv predict x i
  let t := restrictionCoeff (I := Fin n) σ
  let c := avoidingRestrictionCoeff i σ
  let r := restrictTrace predict (x ∘ i.succAbove) σ
  let s := survivingRestriction (sampleFamily predict x) i σ
  let l (v : TraceSpace predict (x ∘ i.succAbove)) :=
    mistakeCount (y ∘ i.succAbove) (w ∘ i.succAbove) v.val
  let L (b : ↥(DeletedFamily (sampleFamily predict x) i)) :=
    mistakeCount y (Function.update w i 0) b.val
  let p := optimizer L σ.temperature c s
  let objSmall := objective l σ.temperature t r
  let objLarge := objective L σ.temperature c s
  have hobj (b) : objSmall (b ∘ e) = objLarge b := deletedObjective_eq predict x i σ y w b
  change optimizer l σ.temperature t r = p ∘ e
  refine minimizer_unique (loss := l) (coeff := t) (restriction := r) hτ
    (fun k => div_nonneg (hc k.1) (Nat.cast_nonneg _)) (optimizer_isLaw _ _ _ _)
    (law_renumber e (optimizer_isLaw _ _ _ _)) (optimizer_min _ _ _ _) ?_
  intro q hq
  let b := q ∘ e.symm
  have hbe : b ∘ e = q := by funext v; simp [b]
  change objSmall (p ∘ e) ≤ objSmall q
  rw [hobj p, ← hbe, hobj b]
  exact optimizer_min L σ.temperature c s b (law_renumber e.symm hq)

/-- Renumber the short-sample trace law before pushing it through any lift. -/
theorem marginal_deletedTraceOptimizer_renumber [Nonempty H] (predict : H → X → Bool)
    (x : Fin (n + 1) → X) (i : Fin (n + 1)) (σ : Schedule) (y : Fin (n + 1) → Bool)
    (w : Fin (n + 1) → ℝ) (hτ : 0 < σ.temperature) (hc : ∀ j, 0 ≤ σ.coeff j)
    {B : Type*} (lift : TraceSpace predict (x ∘ i.succAbove) → B) :
    marginal (lift ∘ (deletedTraceEquiv predict x i).symm)
        (deletedTraceOptimizer (sampleFamily predict x) i σ y w) =
      marginal lift (traceLaw σ predict (x ∘ i.succAbove) (y ∘ i.succAbove) (w ∘ i.succAbove)) := by
  classical
  rw [traceLaw_deleted_eq predict x i σ y w hτ hc]
  funext v
  simp only [marginal, Finset.sum_filter]
  symm
  refine Fintype.sum_equiv (deletedTraceEquiv predict x i) _ _ (fun u => ?_)
  simp only [Function.comp_apply, Equiv.symm_apply_apply]

/-- The actual full-alphabet law of the learner trained with one observation removed. -/
theorem marginal_deletedTraceSection_optimizer_eq [Nonempty H] [TraceOrder H] (predict : H → X → Bool)
    (x : Fin (n + 1) → X) (i : Fin (n + 1)) (σ : Schedule) (y : Fin (n + 1) → Bool)
    (w : Fin (n + 1) → ℝ) (hτ : 0 < σ.temperature) (hc : ∀ j, 0 ≤ σ.coeff j) :
    marginal (deletedTraceSection predict x i) (deletedTraceOptimizer (sampleFamily predict x) i σ y w) =
      marginal (extendTrace predict x i.succAbove)
        (traceLaw σ predict (x ∘ i.succAbove) (y ∘ i.succAbove) (w ∘ i.succAbove)) :=
  marginal_deletedTraceOptimizer_renumber predict x i σ y w hτ hc (extendTrace predict x i.succAbove)

end AgnosticVC
end

-- ===== from sc/lean/Conjectures/AgnosticVC/OptimizerDeletionBudget.lean =====
section
open scoped BigOperators

namespace AgnosticVC

/-- The total Hellinger cost of changing the restriction scheme on a block of at least
`n` positions is at most `8d` for the schedule chosen at size `n`. -/
theorem schedule_restriction_deletion_budget {n d m : ℕ} (hd : 0 < d) (hn : d ≤ n)
    (hm : n ≤ m) :
    let σ := schedule n d
    let N : ℝ := m
    N * (8 * ((∑ j, σ.coeff j * ((σ.size j : ℝ) / N)) / σ.temperature)^2) ≤ 8 * (d : ℝ) := by
  intro σ N
  let L := (d : ℝ) * 4 ^ depth n d
  have hτ : 0 < σ.temperature := schedule_temperature_pos hd (hd.trans_le hn)
  have hN : 0 < N := Nat.cast_pos.mpr ((hd.trans_le hn).trans_le hm)
  let S := ∑ j, σ.coeff j * (σ.size j : ℝ)
  have hS : S ≤ σ.temperature * L := by
    let f := fun j : ℕ => (temperatureAt n d j - temperatureAt n d (j+1)) * ((d : ℝ) * 4 ^ j)
    have he : S = ∑ j ∈ Finset.range (depth n d + 1), f j := by
      change (∑ j : Fin (depth n d + 1), (temperatureAt n d j.val - temperatureAt n d (j.val+1)) *
        ((d * 4 ^ j.val : ℕ) : ℝ)) = _
      simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      exact Fin.sum_univ_eq_sum_range f _
    rw [he]
    have h := restriction_size_sum_le n d (depth n d + 1)
    rw [pow_succ, ← mul_assoc (d : ℝ)] at h
    change (∑ j ∈ Finset.range (depth n d + 1), f j) ≤ σ.temperature * (L * 4) / 4 at h
    linarith only [h]
  have hL : L^2 ≤ (n : ℝ) * d := by
    dsimp [L]
    exact_mod_cast last_size_sq_le hd hn
  let A := (∑ j, σ.coeff j * ((σ.size j : ℝ) / N)) / σ.temperature
  have hA : A = S / N / σ.temperature := by
    have hsum : (∑ j, σ.coeff j * ((σ.size j : ℝ) / N)) = S / N := by
      unfold S
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by ring
    unfold A
    rw [hsum]
  have hnon : 0 ≤ A := by
    unfold A
    exact div_nonneg (Finset.sum_nonneg fun j _ => mul_nonneg (schedule_coeff_nonneg n d j)
      (div_nonneg (Nat.cast_nonneg _) hN.le)) hτ.le
  have hAle : A ≤ L / N := by
    rw [hA]
    apply (div_le_iff₀ hτ).mpr
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (hS.trans_eq (mul_comm _ _)) hN.le
  calc
    N * (8 * A^2) ≤ N * (8 * (L / N)^2) := by
      gcongr
    _ = 8 * (L^2 / N) := by field_simp
    _ ≤ 8 * (d : ℝ) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply (div_le_iff₀ hN).mpr
      have hcast : (n : ℝ) ≤ N := by dsimp [N]; exact_mod_cast hm
      exact hL.trans (mul_comm (n : ℝ) (d : ℝ) ▸ mul_le_mul_of_nonneg_left hcast (Nat.cast_nonneg d))

/-- The deletion estimate at the prescribed schedule, with the restriction and redundant-trace
cost already bounded by the VC dimension parameter. -/
theorem sum_hellingerSq_schedule_deleted_le {n d m : ℕ} (hd : 0 < d) (hn : d ≤ n)
    (hm : n ≤ m + 1) (hsize : ∀ j, (schedule n d).size j < m + 1)
    (F : Finset (Finset (Fin (m + 1)))) [Nonempty ↥F] [∀ i, Nonempty ↥(DeletedFamily F i)]
    (hVC : F.vcDim ≤ d) (y : Fin (m + 1) → Bool) (w : Fin (m + 1) → ℝ)
    (sectionRep : ∀ i, ↥(DeletedFamily F i) → ↥F)
    (hs : ∀ i, Function.LeftInverse (forgetTrace F i) (sectionRep i)) :
    let σ := schedule n d
    let q := optimizer (fun v : ↥F => mistakeCount y w v.val) σ.temperature
      (restrictionCoeff σ) (fun k => restrictionOn F k.2.val)
    let r := fun i => optimizer (fun v : ↥F => mistakeCount y (Function.update w i 0) v.val) σ.temperature
      (restrictionCoeff σ) (fun k => restrictionOn F k.2.val)
    (∑ i, hellingerSq q (marginal (sectionRep i) (deletedTraceOptimizer F i σ y w))) ≤
      576 * (d : ℝ) + 68 * ∑ i, hellingerSq q (r i) := by
  intro σ q r
  have hτ := schedule_temperature_pos hd (hd.trans_le hn)
  have hc := schedule_coeff_nonneg n d
  have hsize' (j : Fin σ.levels) : σ.size j < Fintype.card (Fin (m + 1)) := by
    simpa only [Fintype.card_fin] using hsize j
  have h := sum_hellingerSq_deleted_le F σ y w sectionRep hs hτ hc hsize'
  simp only [Fintype.card_fin] at h
  have hB := schedule_restriction_deletion_budget hd hn hm
  have hV : (F.vcDim : ℝ) ≤ d := by exact_mod_cast hVC
  change (∑ i, hellingerSq q (marginal (sectionRep i) (deletedTraceOptimizer F i σ y w))) ≤
    32 * (F.vcDim : ℝ) + 68 * ((∑ i, hellingerSq q (r i)) +
      ((m + 1 : ℕ) : ℝ) * (8 * ((∑ j, σ.coeff j * ((σ.size j : ℝ) / ((m + 1 : ℕ) : ℝ))) / σ.temperature)^2)) at h
  linarith only [h, hB, hV]

end AgnosticVC
end

-- ===== from sc/lean/Conjectures/AgnosticVC/DeletionSum.lean =====
section
/-! Summing the realized deletion comparison on the actual full-block alphabet. -/


open MeasureTheory
open scoped BigOperators

namespace AgnosticVC

variable {n d m : ℕ} {X H : Type*} [Nonempty H]

theorem rawLiftedDeletion_sum_le (hd : 0 < d) (hn : d ≤ n) (hm : n ≤ m + 1)
    (hsize : ∀ j, (schedule n d).size j < m + 1) (predict : H → X → Bool)
    (hvc : HasVCDimensionAtMost predict d) (T : Fin (m+1) → X × Bool)
    (lift : ∀ i : Fin (m+1), TraceSpace predict (Prod.fst ∘ T ∘ i.succAbove) → TraceSpace predict (Prod.fst ∘ T))
    (hlift : ∀ i v, forgetTrace (sampleFamily predict (Prod.fst ∘ T)) i (lift i v) =
      deletedTraceEquiv predict (Prod.fst ∘ T) i v)
    (w : Fin (m+1) → ℝ) :
    let x := fun i => (T i).1
    let y := fun i => (T i).2
    let p := traceLaw (schedule n d) predict x y
    ∑ i, rawLiftedDeletionCharge (schedule n d) predict T i (lift i) w ≤
      576 * (d:ℝ) + 68 * ∑ i, hellingerSq (p w) (p (Function.update w i 0)) := by
  intro x y p
  let sectionRep (i : Fin (m+1)) := lift i ∘ (deletedTraceEquiv predict x i).symm
  have hs (i : Fin (m+1)) : Function.LeftInverse (forgetTrace (sampleFamily predict x) i) (sectionRep i) := by
    intro b
    exact (hlift i ((deletedTraceEquiv predict x i).symm b)).trans
      ((deletedTraceEquiv predict x i).apply_symm_apply b)
  have h := sum_hellingerSq_schedule_deleted_le hd hn hm hsize (sampleFamily predict x)
    (sampleFamily_vcDim_le hvc x) y w sectionRep hs
  dsimp only [sectionRep] at h
  simp_rw [marginal_deletedTraceOptimizer_renumber predict x _ _ y w
    (schedule_temperature_pos hd (hd.trans_le hn)) (schedule_coeff_nonneg n d)] at h
  apply le_trans _ h
  apply le_of_eq
  apply Finset.sum_congr rfl
  intro i _
  apply hellingerSq_comm

private theorem continuous_hellinger {A W : Type*} [Fintype A] [TopologicalSpace W]
    {p q : W → A → ℝ} (hp : Continuous p) (hq : Continuous q) :
    Continuous (fun u => hellingerSq (p u) (q u)) := by
  unfold hellingerSq
  exact continuous_finsetSum _ fun a _ =>
    ((Real.continuous_sqrt.comp ((continuous_apply a).comp hp)).sub
      (Real.continuous_sqrt.comp ((continuous_apply a).comp hq))).pow 2

private theorem rawLiftedDeletion_integrable (hd : 0 < d) (hn : d ≤ n) (predict : H → X → Bool)
    (T : Fin (m+1) → X × Bool) (i : Fin (m+1))
    (lift : TraceSpace predict (Prod.fst ∘ T ∘ i.succAbove) → TraceSpace predict (Prod.fst ∘ T)) :
    Integrable (fun u => rawLiftedDeletionCharge (schedule n d) predict T i lift (weightDraw u))
      (weightMeasure (Fin (m+1))) := by
  apply Continuous.integrable_of_hasCompactSupport _ (HasCompactSupport.of_compactSpace _)
  apply continuous_hellinger
  · apply continuous_pi
    intro a
    apply (continuous_marginal_apply _ _).comp
    apply (continuous_traceLaw (schedule_temperature_pos hd (hd.trans_le hn)) (schedule_coeff_nonneg n d)
      predict _ _).comp
    exact continuous_pi fun j => continuous_const.mul (continuous_subtype_val.comp (continuous_apply (i.succAbove j)))
  · apply (continuous_traceLaw (schedule_temperature_pos hd (hd.trans_le hn))
      (schedule_coeff_nonneg n d) predict _ _).comp
    unfold weightDraw
    fun_prop

theorem lifted_deletion_sum_le_of_loss_integral (hd : 0 < d) (hn : d ≤ n) (hm : n ≤ m + 1)
    (hsize : ∀ j, (schedule n d).size j < m + 1) (predict : H → X → Bool)
    (hvc : HasVCDimensionAtMost predict d) (T : Fin (m+1) → X × Bool)
    (lift : ∀ i : Fin (m+1), TraceSpace predict (Prod.fst ∘ T ∘ i.succAbove) → TraceSpace predict (Prod.fst ∘ T))
    (hlift : ∀ i v, forgetTrace (sampleFamily predict (Prod.fst ∘ T)) i (lift i v) =
      deletedTraceEquiv predict (Prod.fst ∘ T) i v)
    (hLoss : let p := traceLaw (schedule n d) predict (fun i => (T i).1) (fun i => (T i).2)
      (∫ u, ∑ i, hellingerSq (p (weightDraw u)) (p (Function.update (weightDraw u) i 0))
        ∂weightMeasure (Fin (m+1))) ≤ 64 * d) :
    ∑ i, liftedDeletionCharge (schedule n d) predict T i (lift i) ≤ 4928 * d := by
  let σ := schedule n d
  let μ := weightMeasure (Fin (m+1))
  let p := traceLaw σ predict (fun i => (T i).1) (fun i => (T i).2)
  let g := fun u : Fin (m+1) → unitInterval => ∑ i, hellingerSq (p (weightDraw u))
    (p (Function.update (weightDraw u) i 0))
  have hτ := schedule_temperature_pos hd (hd.trans_le hn)
  have hc := schedule_coeff_nonneg n d
  have cp : Continuous p := continuous_traceLaw hτ hc predict _ _
  have cw : Continuous (weightDraw (I := Fin (m+1))) := by unfold weightDraw; fun_prop
  have cg : Continuous g := by
    apply continuous_finsetSum
    intro i _
    apply continuous_hellinger (cp.comp cw)
    apply cp.comp
    apply continuous_pi
    intro j
    by_cases h : j = i
    · subst j; simpa only [Function.update_self] using (continuous_const : Continuous (fun _ : Fin (m+1) → unitInterval => (0:ℝ)))
    · simpa only [Function.update_of_ne h, Function.comp_def] using (continuous_apply j).comp cw
  have ig : Integrable g μ := cg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ u, g u ∂μ) ≤ 64 * d at hLoss
  calc
    _ ≤ ∑ i, ∫ u, rawLiftedDeletionCharge σ predict T i (lift i) (weightDraw u) ∂μ :=
      Finset.sum_le_sum fun i _ => liftedDeletionCharge_le_shared hτ hc predict T i (lift i)
    _ = ∫ u, ∑ i, rawLiftedDeletionCharge σ predict T i (lift i) (weightDraw u) ∂μ :=
      (integral_finsetSum _ (fun i _ => rawLiftedDeletion_integrable hd hn predict T i (lift i))).symm
    _ ≤ ∫ u, 576*(d:ℝ) + 68*g u ∂μ := integral_mono
      (integrable_finsetSum _ (fun i _ => rawLiftedDeletion_integrable hd hn predict T i (lift i)))
      ((integrable_const _).add (ig.const_mul 68)) (fun u => rawLiftedDeletion_sum_le hd hn hm hsize predict hvc T lift hlift _)
    _ ≤ _ := by
      rw [integral_add (f := fun _ => 576*(d:ℝ)) (g := fun u => 68*g u)
        (integrable_const _) (ig.const_mul _)]
      have hi : (∫ _ : Fin (m+1) → unitInterval, 576*(d:ℝ) ∂μ) = 576*d := by simp [μ]
      rw [hi, integral_const_mul]
      linarith

omit [Nonempty H] in
private theorem canonical_lift_forget [TraceOrder H] (predict : H → X → Bool)
    (x : Fin (m+1) → X) (i : Fin (m+1)) (v : TraceSpace predict (x ∘ i.succAbove)) :
    forgetTrace (sampleFamily predict x) i (extendTrace predict x i.succAbove v) =
      deletedTraceEquiv predict x i v := by
  simpa only [deletedTraceSection, Function.comp_apply, Equiv.symm_apply_apply] using
    deletedTraceSection_leftInverse predict x i (deletedTraceEquiv predict x i v)

theorem rawBlockDeletion_sum_le [TraceOrder H] (hd : 0 < d) (hn : d ≤ n) (hm : n ≤ m + 1)
    (hsize : ∀ j, (schedule n d).size j < m + 1) (predict : H → X → Bool)
    (hvc : HasVCDimensionAtMost predict d) (T : Fin (m+1) → X × Bool) (w : Fin (m+1) → ℝ) :
    let x := fun i => (T i).1
    let y := fun i => (T i).2
    let p := traceLaw (schedule n d) predict x y
    ∑ i, rawBlockDeletionCharge (schedule n d) predict T i w ≤
      576 * (d:ℝ) + 68 * ∑ i, hellingerSq (p w) (p (Function.update w i 0)) :=
  rawLiftedDeletion_sum_le hd hn hm hsize predict hvc T
    (fun i => extendTrace predict (Prod.fst ∘ T) i.succAbove)
    (canonical_lift_forget predict (Prod.fst ∘ T)) w

theorem deletion_sum_le_of_loss_integral [TraceOrder H] (hd : 0 < d) (hn : d ≤ n) (hm : n ≤ m + 1)
    (hsize : ∀ j, (schedule n d).size j < m + 1) (predict : H → X → Bool)
    (hvc : HasVCDimensionAtMost predict d) (T : Fin (m+1) → X × Bool)
    (hLoss : let p := traceLaw (schedule n d) predict (fun i => (T i).1) (fun i => (T i).2)
      (∫ u, ∑ i, hellingerSq (p (weightDraw u)) (p (Function.update (weightDraw u) i 0))
        ∂weightMeasure (Fin (m+1))) ≤ 64 * d) :
    ∑ i, blockDeletionCharge (schedule n d) predict T i ≤ 4928 * d :=
  lifted_deletion_sum_le_of_loss_integral hd hn hm hsize predict hvc T
    (fun i => extendTrace predict (Prod.fst ∘ T) i.succAbove)
    (canonical_lift_forget predict (Prod.fst ∘ T)) hLoss

end AgnosticVC
end

-- ===== from sc/lean/Conjectures/AgnosticVC/SelectorBound.lean =====
section
/-! Tensorize the information of the actual proper learner and average deletion
charges over iid data. -/


open MeasureTheory
open scoped BigOperators

namespace AgnosticVC

variable {I K J X H : Type*} [Fintype I] [Fintype K] [Fintype J] [Nonempty H] [TraceOrder H]

/-- Law on full-block trace representatives after training on the specified subtuple. -/
noncomputable def selectedLaw [DecidableEq K] (σ : Schedule) (predict : H → X → Bool)
    (z : I → X × Bool) (e : K → I) : TraceSpace predict (fun i => (z i).1) → ℝ :=
  marginal (extendTrace predict (fun i => (z i).1) e)
    (learnedTraceMass σ predict (fun j => (z (e j)).1) (fun j => (z (e j)).2))

theorem selectedLaw_comp [DecidableEq J] (σ : Schedule) (predict : H → X → Bool)
    (z : I → X × Bool) (e : K → I) (f : J → K) :
    selectedLaw σ predict z (e ∘ f) =
      marginal (extendTrace predict (fun i => (z i).1) e) (selectedLaw σ predict (z ∘ e) f) := by
  unfold selectedLaw
  rw [marginal_comp]
  congr 1
  funext v
  apply Subtype.ext
  change sampleTrace predict (fun i => (z i).1) _ = sampleTrace predict (fun i => (z i).1) _
  apply congrArg
  exact (canonicalRep_extendTrace predict (fun k => (z (e k)).1) f v).symm

private theorem cost_on_union {n : ℕ} (σ : Schedule) (predict : H → X → Bool)
    (z : Pool n X) (e : Fin (n+1) → Fin n × Bool) (k : Fin (n+1)) :
    hellingerSq (selectedLaw σ predict z (e ∘ k.succAbove))
      (selectedLaw σ predict z e) = blockDeletionCharge σ predict (z ∘ e) k := by
  rw [selectedLaw_comp]
  exact hellingerSq_marginal_injective _ (extendTrace_injective ..) _ _

theorem poolInformation_le_blockCharges {n d : ℕ} (hd : 0 < d) (hn : d ≤ n)
    (predict : H → X → Bool) (z : Pool n X) :
    poolInformation hd hn predict z ≤ ∑ i : Fin n, SteinkeZakynthinou.Learner.selectorMean
      (fun s => 2 * (blockDeletionCharge (schedule n d) predict (z ∘ unionIndex i s) i.castSucc +
        blockDeletionCharge (schedule n d) predict (z ∘ unionIndex i s) i.succ)) := by
  let σ := schedule n d
  let poolLaw := outputChannel hd hn predict z
  let common := fun i s => selectedLaw σ predict z (unionIndex i s)
  apply (channelInfo_le_deletionCharges poolLaw (fun s => (outputChannel_isLaw hd hn predict z s).1)
    common).trans
  apply Finset.sum_le_sum
  intro i _
  apply SteinkeZakynthinou.selectorMean_mono
  intro s
  have h₁ : unionIndex i s ∘ i.castSucc.succAbove = fun j => (j,Function.update s i true j) :=
    funext (unionIndex_skip_left i s)
  have h₂ : unionIndex i s ∘ i.succ.succAbove = fun j => (j,Function.update s i false j) :=
    funext (unionIndex_skip_right i s)
  have c₁ := cost_on_union σ predict z (unionIndex i s) i.castSucc
  have c₂ := cost_on_union σ predict z (unionIndex i s) i.succ
  rw [h₁] at c₁
  rw [h₂] at c₂
  change 2 * (hellingerSq (selectedLaw σ predict z (fun j => (j,Function.update s i false j))) _ +
    hellingerSq (selectedLaw σ predict z (fun j => (j,Function.update s i true j))) _) ≤ _
  rw [c₁,c₂,add_comm]

/-- A uniform common-block deletion bound suffices for the original iid CMI
of the concrete proper learner. Integrability is stated separately. -/
theorem cmi_le_of_blockCharges {n d : ℕ} (hd : 0 < d) (hn : d ≤ n) [MeasurableSpace X]
    (predict : H → X → Bool) (D : Measure (X × Bool)) [IsProbabilityMeasure D] {B : ℝ}
    (hf : Integrable (poolInformation hd hn predict) (Measure.pi fun _ : Fin n × Bool => D))
    (hc : ∀ i, Integrable (fun T : Fin (n+1) → X × Bool => blockDeletionCharge (schedule n d) predict T i)
      (Measure.pi fun _ : Fin (n+1) => D))
    (hcost : ∀ T : Fin (n+1) → X × Bool, ∑ i, blockDeletionCharge (schedule n d) predict T i ≤ B) :
    (∫ z, poolInformation hd hn predict z ∂Measure.pi (fun _ : Fin n × Bool => D)) ≤ 4 * B :=
  paired_integral_le_of_deletion_sum D _ _ hf hc
    (fun i T => blockDeletionCharge_nonneg (schedule n d) predict T i) hcost (poolInformation_le_blockCharges hd hn predict)

end AgnosticVC
end

-- ===== from sc/lean/Conjectures/AgnosticVC/FixedPool.lean =====
section
/-! The permutation-averaged selector bound on each fixed labeled pool, with
no measurable-space assumptions on the features or hypotheses. -/


open SteinkeZakynthinou SteinkeZakynthinou.Learner
open scoped BigOperators

namespace AgnosticVC

/-- Average a statistic over permutations of the positions in a fixed pool. -/
noncomputable def shuffleMean {I Z : Type*} [Fintype I] [DecidableEq I]
    (f : (I → Z) → ℝ) (z : I → Z) : ℝ :=
  (∑ π : Equiv.Perm I, f (z ∘ π)) / Fintype.card (Equiv.Perm I)

private theorem shuffle_mono {I Z : Type*} [Fintype I] [DecidableEq I]
    {f g : (I → Z) → ℝ} (h : ∀ z, f z ≤ g z) (z : I → Z) :
    shuffleMean f z ≤ shuffleMean g z :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun π _ => h (z ∘ π))) (by positivity)

private theorem shuffle_const {I Z : Type*} [Fintype I] [DecidableEq I] (z : I → Z) (c : ℝ) :
    shuffleMean (fun _ => c) z = c := by
  unfold shuffleMean
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

private theorem shuffle_sum {I Z A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (f : A → (I → Z) → ℝ) (z : I → Z) :
    shuffleMean (fun t => ∑ a, f a t) z = ∑ a, shuffleMean (f a) z := by
  unfold shuffleMean
  rw [← Finset.sum_div, Finset.sum_comm]

private theorem shuffle_selector {I Z : Type*} [Fintype I] [DecidableEq I] {n : ℕ}
    (f : Selector n → (I → Z) → ℝ) (z : I → Z) :
    shuffleMean (fun t => selectorMean (fun s => f s t)) z =
      selectorMean (fun s => shuffleMean (f s) z) := by
  unfold selectorMean shuffleMean
  simp only [← Finset.sum_div, Finset.sum_comm (s := (Finset.univ : Finset (Equiv.Perm I)))
    (t := (Finset.univ : Finset (Selector n)))]
  ring

private theorem shuffle_pair {I Z : Type*} [Fintype I] [DecidableEq I]
    (f g : (I → Z) → ℝ) (z : I → Z) :
    shuffleMean (fun t => 2*(f t + g t)) z = 2*(shuffleMean f z + shuffleMean g z) := by
  unfold shuffleMean
  rw [← Finset.mul_sum, Finset.sum_add_distrib]
  ring

/-- Two injections choose the same law of ordered subtuples after shuffling
a deterministic pool, even if some observations have equal values. -/
theorem shuffle_subtuple_independent {I K Z : Type*} [Fintype I] [DecidableEq I] [Finite K]
    (f : (K → Z) → ℝ) (z : I → Z) (e e' : K → I) (he : Function.Injective e)
    (he' : Function.Injective e') :
    shuffleMean (fun t => f (t ∘ e)) z = shuffleMean (fun t => f (t ∘ e')) z := by
  obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair e e' he he'
  unfold shuffleMean
  congr 1
  have hh := Equiv.sum_comp (Equiv.mulRight σ) (fun π : Equiv.Perm I => f ((z ∘ π) ∘ e))
  calc
    _ = ∑ π : Equiv.Perm I, f ((z ∘ (π * σ)) ∘ e) := hh.symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro π _
      apply congrArg f
      funext j
      change z (π (σ (e j))) = z (π (e' j))
      rw [hσ]

theorem shuffleMean_le_of_blockCharges {n d : ℕ} {X H : Type*} [Nonempty H] [TraceOrder H]
    (hd : 0 < d) (hn : d ≤ n) (predict : H → X → Bool) {B : ℝ}
    (hcost : ∀ T : Fin (n+1) → X × Bool, ∑ i, blockDeletionCharge (schedule n d) predict T i ≤ B)
    (z : Pool n X) : shuffleMean (poolInformation hd hn predict) z ≤ 4 * B := by
  let e := unionIndex (⟨0,hd.trans_le hn⟩ : Fin n) (fun _ => false)
  have he : Function.Injective e := unionIndex_injective _ _
  let c (j : Fin (n+1)) (T : Fin (n+1) → X × Bool) := blockDeletionCharge (schedule n d) predict T j
  let a (j : Fin (n+1)) := shuffleMean (fun t => c j (t ∘ e)) z
  have ha (j : Fin (n+1)) : 0 ≤ a j := div_nonneg (Finset.sum_nonneg
    (fun π _ => blockDeletionCharge_nonneg ..)) (by positivity)
  have hb : ∑ j, a j ≤ B := by
    dsimp only [a]
    rw [← shuffle_sum, ← shuffle_const z B]
    exact shuffle_mono (fun t => hcost (t ∘ e)) z
  have same (i : Fin n) (s : Selector n) (j : Fin (n+1)) :
      shuffleMean (fun t => c j (t ∘ unionIndex i s)) z = a j :=
    shuffle_subtuple_independent _ z _ e (unionIndex_injective i s) he
  calc
    _ ≤ shuffleMean (fun t : Pool n X => ∑ i : Fin n, selectorMean (fun s =>
        2 * (c i.castSucc (t ∘ unionIndex i s) + c i.succ (t ∘ unionIndex i s)))) z :=
      shuffle_mono (poolInformation_le_blockCharges hd hn predict) z
    _ = ∑ i : Fin n, 2 * (a i.castSucc + a i.succ) := by
      rw [shuffle_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [shuffle_selector]
      conv_lhs =>
        arg 1
        intro s
        rw [shuffle_pair (fun t => c i.castSucc (t ∘ unionIndex i s))
          (fun t => c i.succ (t ∘ unionIndex i s)), same, same]
      exact selectorMean_const _
    _ ≤ 4 * B := by rw [← Finset.mul_sum]; linarith [sum_adjacent_deletions_le a ha]

end AgnosticVC
end

-- ===== from sc/lean/Conjectures/AgnosticVC/ProjectionWeightFubini.lean =====
section
namespace AgnosticVC

open MeasureTheory Set
open scoped unitInterval

/-- Collapse resampling of one independently uniform coordinate by product Fubini. -/
theorem weightIntegral_le_of_coordinate_average {k : ℕ} (i : Fin (k + 1))
    {f g : (Fin (k + 1) → unitInterval) → ℝ}
    (hf : Integrable f (weightMeasure (Fin (k + 1))))
    (hg : Integrable g (weightMeasure (Fin (k + 1))))
    (h : ∀ u, f u ≤ ∫ t : unitInterval, g (Function.update u i t)) :
    (∫ u, f u ∂weightMeasure (Fin (k + 1))) ≤ ∫ u, g u ∂weightMeasure (Fin (k + 1)) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (k + 1) => unitInterval) i
  let ν := weightMeasure (Fin k)
  have mp : MeasurePreserving e.symm ((volume : Measure unitInterval).prod ν)
      (weightMeasure (Fin (k + 1))) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (k + 1) => (volume : Measure unitInterval)) i).symm e
  have hupdate (u : Fin k → unitInterval) (s t : unitInterval) :
      Function.update (e.symm (s, u)) i t = e.symm (t, u) := by
    let insert (s : unitInterval) : Fin (k + 1) → unitInterval :=
      Fin.insertNth (α := fun _ : Fin (k + 1) => unitInterval) i s u
    apply funext
    refine i.forall_iff_succAbove.mpr ⟨?_, fun j => ?_⟩
    · change Function.update (insert s) i t i = insert t i
      simp [insert]
    · change Function.update (insert s) i t (i.succAbove j) = insert t (i.succAbove j)
      simp [insert, i.succAbove_ne j]
  have hf' : Integrable (fun z => f (e.symm z)) ((volume : Measure unitInterval).prod ν) :=
    mp.integrable_comp_of_integrable hf
  have hg' : Integrable (fun z => g (e.symm z)) ((volume : Measure unitInterval).prod ν) :=
    mp.integrable_comp_of_integrable hg
  rw [← mp.integral_comp' f, ← mp.integral_comp' g, integral_prod_symm _ hf', integral_prod_symm _ hg']
  apply integral_mono_ae hf'.integral_prod_right hg'.integral_prod_right
  filter_upwards [hf'.prod_left_ae] with u hu
  have hle (s : unitInterval) : f (e.symm (s, u)) ≤ ∫ t : unitInterval, g (e.symm (t, u)) := by
    simpa only [hupdate] using h (e.symm (s, u))
  simpa only [integral_const, probReal_univ, one_smul] using
    integral_mono hu (integrable_const (∫ t : unitInterval, g (e.symm (t, u)))) hle

/-- The scaled uniform draw converts the interval integral into a uniform average. -/
theorem integral_unitInterval_scaled (f : ℝ → ℝ) :
    (∫ t : unitInterval, f (2 * (t : ℝ))) = (∫ t in (0 : ℝ)..2, f t) / 2 := by
  rw [integral_subtype measurableSet_Icc (fun x : ℝ => f (2 * x)), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (show (0 : ℝ) ≤ 1 by norm_num),
    intervalIntegral.integral_comp_mul_left _ (show (2 : ℝ) ≠ 0 by norm_num)]
  norm_num [smul_eq_mul, div_eq_mul_inv, mul_comm]

end AgnosticVC
end

-- ===== from sc/lean/Conjectures/AgnosticVC/ProjectionOverlap.lean =====
section
/-! Uniform slice averages and the overlap estimate for nested orthogonal projections. -/

namespace AgnosticVC

open scoped BigOperators InnerProductSpace
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The finite type of subsets of size `m`. -/
abbrev ProjectionSlice (α : Type*) [Fintype α] [DecidableEq α] (m : ℕ) :=
  ↥(powersetCard m (univ : Finset α))

private theorem slice_card {m : ℕ} (s : ProjectionSlice α m) :
    (s : Finset α).card = m :=
  (mem_powersetCard.mp s.property).2

private theorem slice_nonempty {m : ℕ} (h : m ≤ Fintype.card α) :
    Nonempty (ProjectionSlice α m) := by
  obtain ⟨s, hs⟩ := powersetCard_nonempty.mpr (by simpa using h : m ≤ (univ : Finset α).card)
  exact ⟨⟨s, hs⟩⟩

private def slicePerm (σ : Equiv.Perm α) (m : ℕ) :
    Equiv.Perm (ProjectionSlice α m) where
  toFun s := ⟨(s : Finset α).map σ.toEmbedding, by simp [slice_card]⟩
  invFun s := ⟨(s : Finset α).map σ.symm.toEmbedding, by simp [slice_card]⟩
  left_inv s := by
    apply Subtype.ext
    exact σ.finsetCongr.left_inv (s : Finset α)
  right_inv s := by
    apply Subtype.ext
    exact σ.finsetCongr.right_inv (s : Finset α)

private theorem slicePerm_trans {m : ℕ} (σ τ : Equiv.Perm α) (s : ProjectionSlice α m) :
    slicePerm τ m (slicePerm σ m s) = slicePerm (σ.trans τ) m s :=
  Subtype.ext (map_map _ _ _)

private theorem slicePerm_transitive {m : ℕ} (s t : ProjectionSlice α m) :
    ∃ σ : Equiv.Perm α, slicePerm σ m s = t := by
  classical
  let e : (s : Finset α) ≃ (t : Finset α) :=
    Fintype.equivOfCardEq (by simp [slice_card])
  refine ⟨e.extendSubtype, Subtype.ext ?_⟩
  apply eq_of_subset_of_card_le
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_map.mp hx
    exact e.extendSubtype_mem y hy
  · simp [slice_card]

/-- A uniform permutation of any fixed subset is uniform on its cardinality slice. -/
private theorem expect_slicePerm {V : Type*} [AddCommMonoid V] [Module ℚ≥0 V]
    {m : ℕ} (s : ProjectionSlice α m) (f : ProjectionSlice α m → V) :
    (𝔼 σ : Equiv.Perm α, f (slicePerm σ m s)) = 𝔼 t, f t := by
  let : Nonempty (ProjectionSlice α m) := ⟨s⟩
  let : Nonempty (Equiv.Perm α) := ⟨Equiv.refl α⟩
  have same (t : ProjectionSlice α m) :
      (𝔼 σ : Equiv.Perm α, f (slicePerm σ m t)) =
        𝔼 σ : Equiv.Perm α, f (slicePerm σ m s) := by
    obtain ⟨σ, rfl⟩ := slicePerm_transitive s t
    exact Fintype.expect_equiv (Equiv.mulRight σ)
      _ _ (fun τ => congrArg f (slicePerm_trans σ τ s))
  calc
    _ = 𝔼 t : ProjectionSlice α m, 𝔼 σ : Equiv.Perm α, f (slicePerm σ m t) := by
      simp_rw [same, Fintype.expect_const]
    _ = 𝔼 σ : Equiv.Perm α, 𝔼 t : ProjectionSlice α m, f (slicePerm σ m t) :=
      expect_comm _ _ _
    _ = _ := by
      have hp (σ : Equiv.Perm α) :
          (𝔼 t : ProjectionSlice α m, f (slicePerm σ m t)) = 𝔼 t, f t :=
        Fintype.expect_equiv (slicePerm σ m) _ _ (fun _ => rfl)
      simp_rw [hp, Fintype.expect_const]

private theorem realExpect_mono {ι : Type*} [Fintype ι] {f g : ι → ℝ}
    (h : ∀ i, f i ≤ g i) : (𝔼 i, f i) ≤ 𝔼 i, g i := by
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card]
  exact div_le_div_of_nonneg_right (sum_le_sum fun i _ => h i) (by positivity)

noncomputable local instance : Module ℚ≥0 E := Module.compHom E (algebraMap ℚ≥0 ℝ)

private theorem expect_inner_left {ι : Type*} [Fintype ι] (f : ι → E) (x : E) :
    (𝔼 i, ⟪f i, x⟫_ℝ) = ⟪𝔼 i, f i, x⟫_ℝ := by
  simp only [expect]
  change (_ : ℚ≥0) • (∑ i, ⟪f i, x⟫_ℝ) =
    ⟪((↑((_ : ℚ≥0)⁻¹) : ℝ)) • ∑ i, f i, x⟫_ℝ
  rw [real_inner_smul_left, sum_inner]
  rfl

private theorem expect_norm_sum_centered {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → E) (hf : (𝔼 i, f i) = 0) (k : ℕ) :
    (𝔼 u : Fin k → ι, ‖∑ i, f (u i)‖ ^ 2) = k * (𝔼 i, ‖f i‖ ^ 2) := by
  classical
  induction k with
  | zero => simp
  | succ k ih =>
    let e := Fin.consEquiv (fun _ : Fin (k + 1) => ι)
    rw [show (𝔼 u : Fin (k + 1) → ι, ‖∑ i, f (u i)‖ ^ 2) =
        𝔼 u : ι × (Fin k → ι), ‖∑ i, f (e u i)‖ ^ 2 from
      (Fintype.expect_equiv e _ _ (fun _ => rfl)).symm, ← univ_product_univ,
      expect_product' (f := fun t u => ‖∑ i, f (e (t, u) i)‖ ^ 2)]
    simp only [e, Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ,
      norm_add_sq_real, expect_add_distrib, Nat.cast_succ]
    simp_rw [Fintype.expect_const, ih]
    rw [expect_comm (f := fun x (u : Fin k → ι) => 2 * ⟪f x, ∑ i, f (u i)⟫_ℝ)]
    have hcross (u : Fin k → ι) :
        (𝔼 x, (2 * ⟪f x, ∑ i, f (u i)⟫_ℝ)) = 0 := by
      rw [← mul_expect, expect_inner_left, hf, inner_zero_left, mul_zero]
    simp_rw [hcross]
    simp
    ring

private theorem centered_second_moment {ι : Type*} [Fintype ι] [Nonempty ι]
    (f : ι → E) :
    (𝔼 i, ‖f i - (𝔼 j, f j)‖ ^ 2) ≤ 𝔼 i, ‖f i‖ ^ 2 := by
  let μ : E := 𝔼 j, f j
  change (𝔼 i, ‖f i - μ‖ ^ 2) ≤ _
  simp_rw [norm_sub_sq_real, expect_add_distrib, expect_sub_distrib]
  rw [← mul_expect, expect_inner_left, Fintype.expect_const, real_inner_self_eq_norm_sq]
  nlinarith [sq_nonneg ‖μ‖]

variable (S : Finset α → Submodule ℝ E) [∀ s, (S s).HasOrthogonalProjection]

/-- Average orthogonal projection on the prediction subspaces at one subset size. -/
noncomputable def averagedProjection (m : ℕ) : E →L[ℝ] E :=
  (Fintype.card (ProjectionSlice α m) : ℝ)⁻¹ •
    ∑ s : ProjectionSlice α m, (S (s : Finset α)).starProjection

theorem averagedProjection_apply (m : ℕ) (x : E) :
    averagedProjection S m x = 𝔼 s : ProjectionSlice α m, (S (s : Finset α)).starProjection x := by
  rw [averagedProjection, smul_apply, _root_.sum_apply, expect, card_univ]
  change _ = (↑((Fintype.card (ProjectionSlice α m) : ℚ≥0)⁻¹) : ℝ) •
    (∑ s : ProjectionSlice α m, (S (s : Finset α)).starProjection x)
  simp

theorem averagedProjection_isPositive (m : ℕ) : (averagedProjection S m).IsPositive := by
  unfold averagedProjection
  apply ContinuousLinearMap.IsPositive.smul_of_nonneg _ (inv_nonneg.mpr (Nat.cast_nonneg _))
  exact ContinuousLinearMap.isPositive_sum univ
    (fun s _ => (Submodule.isSymmetricProjection_starProjection (S (s : Finset α))).isPositive)

private theorem starProjection_form (U : Submodule ℝ E) [U.HasOrthogonalProjection] (x : E) :
    ⟪U.starProjection x, x⟫_ℝ = ‖U.starProjection x‖ ^ 2 := by
  simpa only [RCLike.re_to_real, Submodule.starProjection_apply, Submodule.norm_coe] using
    (U.re_inner_starProjection_eq_normSq x)

theorem starProjection_residual (U : Submodule ℝ E) [U.HasOrthogonalProjection] (x : E) :
    ⟪x - U.starProjection x, x⟫_ℝ = ‖x - U.starProjection x‖ ^ 2 := by
  rw [inner_sub_left, real_inner_self_eq_norm_sq, starProjection_form]
  have h := U.norm_sq_eq_add_norm_sq_starProjection x
  have hP : Uᗮ.starProjection x = x - U.starProjection x :=
    eq_sub_of_add_eq' (U.starProjection_add_starProjection_orthogonal x)
  rw [hP] at h
  linarith

private theorem starProjection_best (U : Submodule ℝ E) [U.HasOrthogonalProjection]
    (x p : E) (hp : p ∈ U) :
    ‖x - U.starProjection x‖ ^ 2 ≤ ‖x - p‖ ^ 2 := by
  have hp' : U.starProjection (x - p) = U.starProjection x - p := by
    rw [map_sub, Submodule.starProjection_eq_self_iff.mpr hp]
  have h := U.norm_sq_eq_add_norm_sq_starProjection (x - p)
  have hP : Uᗮ.starProjection (x - p) = x - U.starProjection x := by
    calc
      Uᗮ.starProjection (x - p) = (x - p) - U.starProjection (x - p) :=
        eq_sub_of_add_eq' (U.starProjection_add_starProjection_orthogonal (x - p))
      _ = _ := by rw [hp', sub_sub_sub_cancel_right]
  rw [hp', hP] at h
  nlinarith [sq_nonneg ‖U.starProjection x - p‖]

theorem averagedProjection_le_one (m : ℕ) (hm : m ≤ Fintype.card α) :
    averagedProjection S m ≤ 1 := by
  let := slice_nonempty (α := α) hm
  apply (ContinuousLinearMap.le_def _ _).mpr
  apply (ContinuousLinearMap.isPositive_iff _).mpr
  refine ⟨ContinuousLinearMap.isPositive_one.isSymmetric.sub
    (averagedProjection_isPositive S m).isSymmetric, fun x => ?_⟩
  have h : 0 ≤ (𝔼 s : ProjectionSlice α m, ‖x - (S (s : Finset α)).starProjection x‖ ^ 2) := by
    rw [← Fintype.expect_const (ι := ProjectionSlice α m) (0 : ℝ)]
    exact realExpect_mono fun _ => sq_nonneg _
  simpa only [← starProjection_residual, inner_sub_left, expect_sub_distrib,
    Fintype.expect_const, expect_inner_left, ← averagedProjection_apply, sub_apply,
    one_apply_eq_self] using h


/-- Quadratic form of the averaged residual equals the mean squared residual. -/
theorem averagedProjection_residual (m : ℕ) (hm : m ≤ Fintype.card α) (x : E) :
    ⟪(1 - averagedProjection S m) x, x⟫_ℝ =
      𝔼 t : ProjectionSlice α m, ‖x - (S (t : Finset α)).starProjection x‖ ^ 2 := by
  let : Nonempty (ProjectionSlice α m) := slice_nonempty hm
  simp_rw [← starProjection_residual, inner_sub_left, expect_sub_distrib, Fintype.expect_const,
    expect_inner_left, ← averagedProjection_apply, sub_apply, one_apply_eq_self]
  exact inner_sub_left _ _ _

/-- Ordering by subset size holds even when the projections do not commute. -/
theorem averagedProjection_mono (hS : Monotone S) {m M : ℕ}
    (hmM : m ≤ M) (hM : M ≤ Fintype.card α) :
    averagedProjection S m ≤ averagedProjection S M := by
  obtain ⟨s⟩ := slice_nonempty (α := α) (hmM.trans hM)
  obtain ⟨t, hst, ht⟩ := exists_superset_card_eq (s := (s : Finset α))
    (by simpa only [slice_card] using hmM) hM
  let t' : ProjectionSlice α M := ⟨t, mem_powersetCard.mpr ⟨subset_univ _, ht⟩⟩
  have hp (σ : Equiv.Perm α) :
    (S (slicePerm σ m s : Finset α)).starProjection ≤
      (S (slicePerm σ M t' : Finset α)).starProjection :=
    Submodule.starProjection_le_starProjection_iff.mpr (hS (map_subset_map.mpr hst))
  apply (ContinuousLinearMap.le_def _ _).mpr
  apply (ContinuousLinearMap.isPositive_iff _).mpr
  refine ⟨(averagedProjection_isPositive S M).isSymmetric.sub
    (averagedProjection_isPositive S m).isSymmetric, fun x => ?_⟩
  rw [sub_apply, inner_sub_left, sub_nonneg, averagedProjection_apply, averagedProjection_apply,
    ← expect_inner_left, ← expect_inner_left, ← expect_slicePerm s, ← expect_slicePerm t']
  apply realExpect_mono
  intro σ
  have h := ((ContinuousLinearMap.le_def _ _).mp (hp σ)).inner_nonneg_left x
  simpa [inner_sub_left, sub_nonneg] using h

/-- Overlap in quadratic-form form. Equivalently,
`K_m^(1/2) (1 - K_M) K_m^(1/2) ≤ (1/k) • 1` on the range of `K_m`. -/
theorem averagedProjection_overlap (hS : Monotone S) {m M k : ℕ}
    (hk : 0 < k) (hmM : k * m ≤ M) (hM : M ≤ Fintype.card α) (y : E) :
    ⟪(1 - averagedProjection S M) (averagedProjection S m y), averagedProjection S m y⟫_ℝ ≤
      (k : ℝ)⁻¹ * ⟪averagedProjection S m y, y⟫_ℝ := by
  classical
  let : Nonempty (ProjectionSlice α M) := slice_nonempty hM
  let : Nonempty (ProjectionSlice α m) :=
    slice_nonempty ((Nat.le_mul_of_pos_left m hk).trans (hmM.trans hM))
  let f (s : ProjectionSlice α m) : E := (S (s : Finset α)).starProjection y
  let x := averagedProjection S m y
  have hx : x = 𝔼 s, f s := averagedProjection_apply S m y
  have unionCard (u : Fin k → ProjectionSlice α m) :
      (univ.biUnion (fun i => (u i : Finset α))).card ≤ M :=
    (card_biUnion_le_card_mul _ _ m fun i _ => (slice_card (u i)).le).trans
      (by simpa using hmM)
  let pad (u : Fin k → ProjectionSlice α m) : ProjectionSlice α M :=
    ⟨(exists_superset_card_eq (unionCard u) hM).choose, mem_powersetCard.mpr
      ⟨subset_univ _, (exists_superset_card_eq (unionCard u) hM).choose_spec.2⟩⟩
  have hpad (u : Fin k → ProjectionSlice α m) (i : Fin k) :
      (u i : Finset α) ⊆ (pad u : Finset α) :=
    (subset_biUnion_of_mem (fun i => (u i : Finset α)) (mem_univ i)).trans
      (exists_superset_card_eq (unionCard u) hM).choose_spec.1
  have hbest (u : Fin k → ProjectionSlice α m) (σ : Equiv.Perm α) :
      ‖x - (S (slicePerm σ M (pad u) : Finset α)).starProjection x‖ ^ 2 ≤
        ‖(k : ℝ)⁻¹ • ∑ i, (f (slicePerm σ m (u i)) - x)‖ ^ 2 := by
    let μ : E := (k : ℝ)⁻¹ • ∑ i, f (slicePerm σ m (u i))
    have hμ : μ ∈ S (slicePerm σ M (pad u) : Finset α) := by
      apply Submodule.smul_mem
      apply Submodule.sum_mem
      intro i _
      exact hS (map_subset_map.mpr (hpad u i)) (Submodule.starProjection_apply_mem _ _)
    have heq : (k : ℝ)⁻¹ • (∑ i, (f (slicePerm σ m (u i)) - x)) = μ - x := by
      rw [sum_sub_distrib, smul_sub, sum_const, card_univ, Fintype.card_fin,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hk.ne'), one_smul]
    rw [heq, norm_sub_rev μ x]
    exact starProjection_best _ x μ hμ
  have havg : (𝔼 t : ProjectionSlice α M, ‖x - (S (t : Finset α)).starProjection x‖ ^ 2) ≤
      𝔼 u : Fin k → ProjectionSlice α m, ‖(k : ℝ)⁻¹ • ∑ i, (f (u i) - x)‖ ^ 2 := by
    calc
      _ = 𝔼 u : Fin k → ProjectionSlice α m, 𝔼 σ : Equiv.Perm α,
          ‖x - (S (slicePerm σ M (pad u) : Finset α)).starProjection x‖ ^ 2 := by
        have hp (u : Fin k → ProjectionSlice α m) :
            (𝔼 σ : Equiv.Perm α, ‖x - (S (slicePerm σ M (pad u) : Finset α)).starProjection x‖ ^ 2) =
              𝔼 t : ProjectionSlice α M, ‖x - (S (t : Finset α)).starProjection x‖ ^ 2 :=
          expect_slicePerm (pad u) (fun t => ‖x - (S (t : Finset α)).starProjection x‖ ^ 2)
        simp_rw [hp, Fintype.expect_const]
      _ ≤ 𝔼 u : Fin k → ProjectionSlice α m, 𝔼 σ : Equiv.Perm α,
          ‖(k : ℝ)⁻¹ • ∑ i, (f (slicePerm σ m (u i)) - x)‖ ^ 2 :=
        realExpect_mono fun u => realExpect_mono (hbest u)
      _ = _ := by
        rw [expect_comm]
        have hσ (σ : Equiv.Perm α) :
            (𝔼 u : Fin k → ProjectionSlice α m,
              ‖(k : ℝ)⁻¹ • ∑ i, (f (slicePerm σ m (u i)) - x)‖ ^ 2) =
            𝔼 u : Fin k → ProjectionSlice α m, ‖(k : ℝ)⁻¹ • ∑ i, (f (u i) - x)‖ ^ 2 :=
          Fintype.expect_equiv (Equiv.piCongrRight fun _ => slicePerm σ m) _ _ (fun _ => rfl)
        simp_rw [hσ, Fintype.expect_const]
  have hmom : (𝔼 s, ‖f s‖ ^ 2) = ⟪x, y⟫_ℝ := by
    simp_rw [f, ← starProjection_form, expect_inner_left, ← averagedProjection_apply]
    rfl
  have hcen : (𝔼 s : ProjectionSlice α m, (f s - x)) = 0 := by
    simp_rw [expect_sub_distrib, Fintype.expect_const, ← hx, sub_self]
  change ⟪(1 - averagedProjection S M) x, x⟫_ℝ ≤ (k : ℝ)⁻¹ * ⟪x, y⟫_ℝ
  rw [averagedProjection_residual S M hM]
  apply havg.trans
  simp_rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, ← mul_expect,
    expect_norm_sum_centered (fun s => f s - x) hcen k]
  rw [← mul_assoc, show (k : ℝ)⁻¹ ^ 2 * k = (k : ℝ)⁻¹ by
    have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    field_simp]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← hmom]
  rw [hx]
  exact centered_second_moment f

end AgnosticVC
end

-- ===== from sc/lean/Conjectures/AgnosticVC/VCVariance.lean =====
section
namespace AgnosticVC

open Finset
open scoped BigOperators

variable {α : Type*} [DecidableEq α]

/-- Mass of a particular trace under restriction to `coords`. -/
def traceMass (F : Finset (Finset α)) (p : Finset α → ℝ) (coords v : Finset α) : ℝ :=
  ∑ s ∈ F.filter (fun s => coords ∩ s = v), p s

lemma traceMass_nonneg (F : Finset (Finset α)) (p : Finset α → ℝ)
    (hp : ∀ s ∈ F, 0 ≤ p s) (coords v : Finset α) : 0 ≤ traceMass F p coords v :=
  Finset.sum_nonneg fun _ hs => hp _ (Finset.mem_filter.mp hs).1

lemma traceMass_eq_zero_of_notMem {F : Finset (Finset α)} (p : Finset α → ℝ)
    {coords v : Finset α} (hv : v ∉ traceRestriction F coords) : traceMass F p coords v = 0 := by
  unfold traceMass
  suffices F.filter (fun s => coords ∩ s = v) = ∅ by simp [this]
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro s hs
  obtain ⟨hs, rfl⟩ := Finset.mem_filter.mp hs
  exact hv (Finset.mem_image_of_mem _ (Finset.mem_filter.mp hs).1)

lemma sum_traceMass (F : Finset (Finset α)) (p : Finset α → ℝ) (coords : Finset α) :
    ∑ v ∈ traceRestriction F coords, traceMass F p coords v = ∑ s ∈ F, p s := by
  apply Finset.sum_fiberwise_of_maps_to
  intro s hs
  exact Finset.mem_image_of_mem _ hs

/-- The real-valued indicator of a positive prediction at coordinate `i`. -/
def predictionIndicator (i : α) (s : Finset α) : ℝ := if i ∈ s then 1 else 0

/-- The conditional mean of a prediction given the restriction to `coords`. -/
noncomputable def conditionalPredictionMean (F : Finset (Finset α)) (p : Finset α → ℝ)
    (coords : Finset α) (i : α) (v : Finset α) : ℝ :=
  (∑ s ∈ F.filter (fun s => coords ∩ s = v ∧ i ∈ s), p s) / traceMass F p coords v

/-- The expected conditional variance of a prediction given a set of coordinates. -/
noncomputable def conditionalPredictionVariance (F : Finset (Finset α)) (p : Finset α → ℝ)
    (coords : Finset α) (i : α) : ℝ :=
  ∑ s ∈ F, p s * (predictionIndicator i s - conditionalPredictionMean F p coords i (coords ∩ s)) ^ 2

private lemma filter_trace_partition (F : Finset (Finset α)) (coords v : Finset α) (i : α) :
    (F.filter (fun s => coords ∩ s = v)).filter (fun s => i ∈ s) =
      F.filter (fun s => coords ∩ s = v ∧ i ∈ s) := by
  ext s
  simp only [Finset.mem_filter]
  tauto

lemma conditionalPredictionVariance_eq_zero_of_mem (F : Finset (Finset α)) (p : Finset α → ℝ)
    (hp : ∀ s ∈ F, 0 ≤ p s) {coords : Finset α} {i : α} (hi : i ∈ coords) :
    conditionalPredictionVariance F p coords i = 0 := by
  apply Finset.sum_eq_zero
  intro s hs
  by_cases hs0 : p s = 0
  · simp [hs0]
  have hsum : 0 < traceMass F p coords (coords ∩ s) := by
    apply (lt_of_le_of_ne (hp s hs) (Ne.symm hs0)).trans_le
    exact Finset.single_le_sum (f := p) (fun u hu => hp u (Finset.mem_filter.mp hu).1)
      (Finset.mem_filter.mpr ⟨hs, rfl⟩)
  have hmem : ∀ t, coords ∩ t = coords ∩ s → (i ∈ t ↔ i ∈ s) := by
    intro t ht
    simpa only [Finset.mem_inter, hi, true_and] using
      (congrArg (fun w : Finset α => i ∈ w) ht).to_iff
  by_cases his : i ∈ s
  · have heq : F.filter (fun t => coords ∩ t = coords ∩ s ∧ i ∈ t) =
        F.filter (fun t => coords ∩ t = coords ∩ s) := by
      ext t
      simp only [Finset.mem_filter]
      grind
    have hm : conditionalPredictionMean F p coords i (coords ∩ s) = 1 := by
      rw [conditionalPredictionMean, heq]
      change traceMass F p coords (coords ∩ s) / traceMass F p coords (coords ∩ s) = 1
      exact div_self hsum.ne'
    simp [predictionIndicator, his, hm]
  · have heq : F.filter (fun t => coords ∩ t = coords ∩ s ∧ i ∈ t) = ∅ := by
      ext t
      simp only [Finset.mem_filter, Finset.notMem_empty, iff_false]
      grind
    simp [predictionIndicator, conditionalPredictionMean, his, heq]

private lemma extend_trace (coords s : Finset α) (i : α) :
    insert i coords ∩ s = if i ∈ s then insert i (coords ∩ s) else coords ∩ s := by
  split
  · exact Finset.insert_inter_of_mem ‹i ∈ s›
  · exact Finset.insert_inter_of_notMem ‹i ∉ s›

private lemma filter_extend_trace (F : Finset (Finset α)) {coords v : Finset α} {i : α}
    (hi : i ∉ coords) (hv : i ∉ v) :
    (F.filter (fun s => insert i coords ∩ s = v) =
        (F.filter (fun s => coords ∩ s = v)).filter (fun s => i ∉ s)) ∧
    (F.filter (fun s => insert i coords ∩ s = insert i v) =
        (F.filter (fun s => coords ∩ s = v)).filter (fun s => i ∈ s)) := by
  have hinj (s : Finset α) : insert i (coords ∩ s) = insert i v ↔ coords ∩ s = v := by
    constructor
    · intro heq
      apply_fun (·.erase i) at heq
      simpa [Finset.erase_insert, hi, hv] using heq
    · exact congrArg (insert i)
  constructor <;> ext s
  · by_cases his : i ∈ s
    · have hne : insert i (coords ∩ s) ≠ v := fun h => hv (h ▸ Finset.mem_insert_self _ _)
      simp [Finset.mem_filter, extend_trace, his, hne]
    · simp [Finset.mem_filter, extend_trace, his]
  · by_cases his : i ∈ s
    · simp [Finset.mem_filter, extend_trace, his, hinj]
    · have hne : coords ∩ s ≠ insert i v := fun h => hi (Finset.mem_inter.mp
        (h.symm ▸ Finset.mem_insert_self _ _)).1
      simp [Finset.mem_filter, extend_trace, his, hne]

private lemma bernoulliVariance (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * (0 - b / (a + b)) ^ 2 + b * (1 - b / (a + b)) ^ 2 = a * b / (a + b) := by
  by_cases h : a + b = 0
  · have ha0 : a = 0 := by linarith
    have hb0 : b = 0 := by linarith
    simp [ha0, hb0]
  · field_simp
    ring

/-- A Bernoulli prediction conditioned on a trace has one variance contribution per edge. -/
lemma conditionalPredictionVariance_eq_sum_edges (F : Finset (Finset α)) (p : Finset α → ℝ)
    (hp : ∀ s ∈ F, 0 ≤ p s) {coords : Finset α} {i : α} (hi : i ∉ coords) :
    conditionalPredictionVariance F p coords i =
      ∑ v ∈ oneInclusionEdges (traceRestriction F (insert i coords)) i,
        traceMass F p (insert i coords) v * traceMass F p (insert i coords) (insert i v) /
          (traceMass F p (insert i coords) v + traceMass F p (insert i coords) (insert i v)) := by
  let G := traceRestriction F coords
  let H := traceRestriction F (insert i coords)
  let a := traceMass F p (insert i coords)
  have hsub : oneInclusionEdges H i ⊆ G := by
    intro v hv
    obtain ⟨hv, hiv, _⟩ := mem_oneInclusionEdges.mp hv
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hv
    have his : i ∉ s := fun his => hiv (by simp [his])
    have heq : insert i coords ∩ s = coords ∩ s := by simp [his]
    exact heq.symm ▸ (Finset.mem_image_of_mem (coords ∩ ·) hs)
  change _ = ∑ v ∈ oneInclusionEdges H i, a v * a (insert i v) / (a v + a (insert i v))
  have hone : ∀ v ∈ G, i ∉ v := by
    intro v hv
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp hv
    exact fun h => hi (Finset.mem_inter.mp h).1
  have heq (v : Finset α) (hv : v ∈ G) : traceMass F p coords v = a v + a (insert i v) := by
    obtain ⟨h₀, h₁⟩ := filter_extend_trace F hi (hone v hv)
    dsimp only [a, traceMass]
    rw [h₀, h₁, add_comm]
    simpa using (Finset.sum_filter_add_sum_filter_not (s := F.filter
      (fun s => coords ∩ s = v)) (p := fun s => i ∈ s) p).symm
  have hmean (v : Finset α) (hv : v ∈ G) : conditionalPredictionMean F p coords i v =
      a (insert i v) / (a v + a (insert i v)) := by
    obtain ⟨_, h₁⟩ := filter_extend_trace F hi (hone v hv)
    rw [conditionalPredictionMean, heq v hv, ← filter_trace_partition, ← h₁]
    rfl
  have hfiber (v : Finset α) (hv : v ∈ G) :
      (∑ s ∈ F.filter (fun s => coords ∩ s = v), p s *
        (predictionIndicator i s - conditionalPredictionMean F p coords i (coords ∩ s)) ^ 2) =
        a v * a (insert i v) / (a v + a (insert i v)) := by
    obtain ⟨h₀, h₁⟩ := filter_extend_trace F hi (hone v hv)
    rw [← Finset.sum_filter_add_sum_filter_not (s := F.filter (fun s => coords ∩ s = v))
      (p := fun s => i ∉ s)]
    push Not
    let c := a (insert i v) / (a v + a (insert i v))
    have hk₀ : (∑ s ∈ (F.filter (fun s => coords ∩ s = v)).filter (fun s => i ∉ s), p s *
          (predictionIndicator i s - conditionalPredictionMean F p coords i (coords ∩ s)) ^ 2) =
        a v * (0 - c) ^ 2 := by
      rw [show a v = ∑ s ∈ F.filter (fun s => insert i coords ∩ s = v), p s from rfl,
        h₀, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s hs
      obtain ⟨⟨_, hsv⟩, his⟩ := Finset.mem_filter.mp hs |>.imp_left Finset.mem_filter.mp
      simp [predictionIndicator, his, hsv, hmean v hv, c]
    have hk₁ : (∑ s ∈ (F.filter (fun s => coords ∩ s = v)).filter (fun s => i ∈ s), p s *
          (predictionIndicator i s - conditionalPredictionMean F p coords i (coords ∩ s)) ^ 2) =
        a (insert i v) * (1 - c) ^ 2 := by
      rw [show a (insert i v) = ∑ s ∈ F.filter (fun s => insert i coords ∩ s = insert i v), p s from rfl,
        h₁, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro s hs
      obtain ⟨⟨_, hsv⟩, his⟩ := Finset.mem_filter.mp hs |>.imp_left Finset.mem_filter.mp
      simp [predictionIndicator, his, hsv, hmean v hv, c]
    rw [hk₀, hk₁]
    exact bernoulliVariance _ _ (traceMass_nonneg F p hp _ _) (traceMass_nonneg F p hp _ _)
  unfold conditionalPredictionVariance
  rw [← Finset.sum_fiberwise_of_maps_to (t := G) (fun s hs =>
    Finset.mem_image_of_mem (coords ∩ ·) hs)]
  rw [Finset.sum_congr rfl hfiber]
  symm
  apply Finset.sum_subset hsub
  intro v hv hve
  have hne : v ∉ H ∨ insert i v ∉ H := by
    simp only [mem_oneInclusionEdges, hone v hv] at hve
    tauto
  rcases hne with h | h
  · simp [a, traceMass_eq_zero_of_notMem p h]
  · simp [a, traceMass_eq_zero_of_notMem p h]

private lemma edgeVariance_le_min (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a * b / (a + b) ≤ min a b := by
  by_cases h : a + b = 0
  · simp [h, le_min ha hb]
  · have hpos : 0 < a + b := lt_of_le_of_ne (add_nonneg ha hb) (Ne.symm h)
    refine le_min ((div_le_iff₀ hpos).mpr ?_) ((div_le_iff₀ hpos).mpr ?_)
    · nlinarith only [mul_nonneg ha ha]
    · nlinarith only [mul_nonneg hb hb]

/-- On a fixed block, the sum of residual variances over all single omissions is bounded by
its trace family's VC dimension times the total mass. -/
theorem sum_omissionVariance_le (F : Finset (Finset α)) (p : Finset α → ℝ)
    (hp : ∀ s ∈ F, 0 ≤ p s) (T : Finset α) (d : ℕ) (hd : F.vcDim ≤ d) :
    ∑ i ∈ T, conditionalPredictionVariance F p (T.erase i) i ≤ (d : ℝ) * ∑ s ∈ F, p s := by
  let G := traceRestriction F T
  let q := traceMass F p T
  have hbound := weighted_oneInclusionEdges_le G T d q
    (fun v hv => by obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hv; exact Finset.inter_subset_left)
    ((traceRestriction_vcDim_le _ _).trans hd) (fun v _ => traceMass_nonneg F p hp T v)
  have hmass : ∑ v ∈ G, q v = ∑ s ∈ F, p s := sum_traceMass F p T
  rw [hmass] at hbound
  refine (Finset.sum_le_sum fun i hi => ?_).trans hbound
  rw [conditionalPredictionVariance_eq_sum_edges F p hp (Finset.notMem_erase i T),
    Finset.insert_erase hi]
  exact Finset.sum_le_sum fun v _ => edgeVariance_le_min _ _
    (traceMass_nonneg F p hp T v) (traceMass_nonneg F p hp T (insert i v))

private lemma sum_subsets_and_omissions {R : Type*} [AddCommMonoid R]
    (coords : Finset α) (m : ℕ) (f : Finset α → α → R) :
    ∑ M ∈ coords.powersetCard m, ∑ i ∈ coords \ M, f M i =
      ∑ T ∈ coords.powersetCard (m + 1), ∑ i ∈ T, f (T.erase i) i := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij' (fun x _ => ⟨insert x.2 x.1, x.2⟩)
    (fun x _ => ⟨x.1.erase x.2, x.2⟩) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    obtain ⟨⟨hsub, hcard⟩, hi, hnot⟩ := Finset.mem_sigma.mp hx |>.imp
      Finset.mem_powersetCard.mp Finset.mem_sdiff.mp
    exact Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨Finset.insert_subset hi hsub, by rw [Finset.card_insert_of_notMem hnot, hcard]⟩,
      Finset.mem_insert_self _ _⟩
  · intro y hy
    obtain ⟨⟨hsub, hcard⟩, hi⟩ := Finset.mem_sigma.mp hy |>.imp_left Finset.mem_powersetCard.mp
    exact Finset.mem_sigma.mpr ⟨Finset.mem_powersetCard.mpr
      ⟨(Finset.erase_subset _ _).trans hsub, by simp [Finset.card_erase_of_mem hi, hcard]⟩,
      Finset.mem_sdiff.mpr ⟨hsub hi, Finset.notMem_erase _ _⟩⟩
  · rintro ⟨M, i⟩ hx
    have hi := (Finset.mem_sdiff.mp (Finset.mem_sigma.mp hx).2).2
    simp [Finset.erase_insert hi]
  · rintro ⟨T, i⟩ hy
    have hi := (Finset.mem_sigma.mp hy).2
    simp [Finset.insert_erase hi]
  · intro x hx
    have hi := (Finset.mem_sdiff.mp (Finset.mem_sigma.mp hx).2).2
    simp [Finset.erase_insert hi]

/-- The mean residual variance over a uniform coordinate and an independent uniform
`m`-subset, for every nonnegative law on every finite binary trace family. -/
theorem average_conditionalPredictionVariance_le (F : Finset (Finset α)) (p : Finset α → ℝ)
    (hp : ∀ s ∈ F, 0 ≤ p s) (coords : Finset α) (m d : ℕ)
    (hm : m < coords.card) (hd : F.vcDim ≤ d) :
    (∑ M ∈ coords.powersetCard m, ∑ i ∈ coords, conditionalPredictionVariance F p M i) /
        ((coords.card : ℝ) * ((coords.powersetCard m).card : ℝ)) ≤
      (d : ℝ) * (∑ s ∈ F, p s) / (m + 1 : ℝ) := by
  let A := (d : ℝ) * (∑ s ∈ F, p s)
  have hA : 0 ≤ A := mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg hp)
  have hdrop : ∀ M ∈ coords.powersetCard m,
      ∑ i ∈ coords, conditionalPredictionVariance F p M i =
        ∑ i ∈ coords \ M, conditionalPredictionVariance F p M i := by
    intro M hM
    symm
    refine Finset.sum_subset Finset.sdiff_subset ?_
    intro i hi hnot
    have him : i ∈ M := by by_contra hn; exact hnot (Finset.mem_sdiff.mpr ⟨hi, hn⟩)
    exact conditionalPredictionVariance_eq_zero_of_mem F p hp him
  rw [Finset.sum_congr rfl hdrop, sum_subsets_and_omissions]
  have hsum : (∑ T ∈ coords.powersetCard (m + 1), ∑ i ∈ T,
      conditionalPredictionVariance F p (T.erase i) i) ≤
        ((coords.powersetCard (m + 1)).card : ℝ) * A := by
    calc
      _ ≤ ∑ T ∈ coords.powersetCard (m + 1), A :=
        Finset.sum_le_sum fun T _ => sum_omissionVariance_le F p hp T d hd
      _ = _ := by simp [nsmul_eq_mul]
  have hchoose : ((coords.powersetCard (m + 1)).card : ℝ) * (m + 1 : ℝ) =
      ((coords.powersetCard m).card : ℝ) * ((coords.card - m : ℕ) : ℝ) := by
    simp only [Finset.card_powersetCard]
    exact_mod_cast Nat.choose_succ_right_eq coords.card m
  have hN : 0 < (coords.card : ℝ) := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hm)
  have hc : 0 < ((coords.powersetCard m).card : ℝ) := by
    rw [Finset.card_powersetCard]
    exact Nat.cast_pos.mpr (Nat.choose_pos hm.le)
  have hmpos : 0 < (m + 1 : ℝ) := by linarith only [Nat.cast_nonneg (α := ℝ) m]
  apply (div_le_div_iff₀ (mul_pos hN hc) hmpos).mpr
  calc
    _ ≤ (((coords.powersetCard (m + 1)).card : ℝ) * A) * (m + 1 : ℝ) :=
      mul_le_mul_of_nonneg_right hsum hmpos.le
    _ = (A * (((coords.powersetCard m).card : ℝ))) * ((coords.card - m : ℕ) : ℝ) := by
      rw [mul_comm _ A, mul_assoc, hchoose, ← mul_assoc]
    _ ≤ (A * (((coords.powersetCard m).card : ℝ))) * (coords.card : ℝ) :=
      mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.sub_le _ _)) (mul_nonneg hA hc.le)
    _ = _ := by dsimp [A]; ring

end AgnosticVC
end

-- ===== from sc/lean/Conjectures/AgnosticVC/ProjectionConditional.lean =====
section
/-! Realization of the projection operators on a positive finite probability law. -/

namespace AgnosticVC

open Finset
open scoped BigOperators InnerProductSpace

variable {H C D : Type*} [Fintype H]

/-- Real functions embedded in Euclidean space by multiplying by the square-root density. -/
noncomputable def probabilityEmbed (p f : H → ℝ) : EuclideanSpace ℝ H :=
  WithLp.toLp 2 fun a => Real.sqrt (p a) * f a

omit [Fintype H] in
@[simp] theorem probabilityEmbed_apply (p f : H → ℝ) (a : H) :
    probabilityEmbed p f a = Real.sqrt (p a) * f a := rfl

theorem probabilityEmbed_norm_sq {p : H → ℝ} (hp : ∀ a, 0 ≤ p a) (f : H → ℝ) :
    ‖probabilityEmbed p f‖ ^ 2 = ∑ a, p a * f a ^ 2 := by
  simp only [EuclideanSpace.real_norm_sq_eq, probabilityEmbed_apply, mul_pow, Real.sq_sqrt (hp _)]

/-- The square-root-density image of functions constant on the fibers of `r`. -/
noncomputable def probabilityPartition (p : H → ℝ) (r : H → C) :
    Submodule ℝ (EuclideanSpace ℝ H) where
  carrier := {u | ∃ g : C → ℝ, u = probabilityEmbed p (g ∘ r)}
  zero_mem' := by
    refine ⟨fun _ => 0, ?_⟩
    ext a
    simp [probabilityEmbed_apply]
  add_mem' := by
    rintro _ _ ⟨f, rfl⟩ ⟨g, rfl⟩
    refine ⟨f + g, ?_⟩
    ext a
    simp [probabilityEmbed_apply, mul_add]
  smul_mem' := by
    rintro c _ ⟨f, rfl⟩
    refine ⟨c • f, ?_⟩
    ext a
    simp [probabilityEmbed_apply, mul_left_comm]

theorem probabilityPartition_mono (p : H → ℝ) {r : H → C} {s : H → D}
    (h : ∀ a b, s a = s b → r a = r b) :
    probabilityPartition p r ≤ probabilityPartition p s := by
  classical
  rintro u ⟨f, rfl⟩
  let g (b : D) := if h : ∃ a, s a = b then f (r h.choose) else 0
  refine ⟨g, ?_⟩
  ext a
  simp only [probabilityEmbed_apply, Function.comp_apply]
  congr 1
  have ha : ∃ b, s b = s a := ⟨a, rfl⟩
  rw [show g (s a) = f (r ha.choose) from dif_pos ha]
  rw [h _ _ ha.choose_spec]

variable [Fintype C]

/-- Projection onto a partition is conditional expectation under the weighted embedding. -/
theorem probabilityPartition_projection (p f : H → ℝ) (r : H → C)
    (hp : ∀ a, 0 < p a) :
    (probabilityPartition p r).starProjection (probabilityEmbed p f) =
      probabilityEmbed p (fun a => marginal r (fun b => p b * f b) (r a) / marginal r p (r a)) := by
  classical
  let avg (b : C) := marginal r (fun a => p a * f a) b / marginal r p b
  change (probabilityPartition p r).starProjection (probabilityEmbed p f) =
    probabilityEmbed p (avg ∘ r)
  have havg : probabilityEmbed p (avg ∘ r) ∈ probabilityPartition p r := ⟨avg, rfl⟩
  apply Submodule.eq_starProjection_of_mem_orthogonal havg
  intro u hu
  obtain ⟨g, rfl⟩ := hu
  rw [inner_sub_right]
  simp only [PiLp.inner_apply, RCLike.inner_apply, RCLike.conj_to_real, probabilityEmbed_apply,
    Function.comp_apply]
  have hprod (a : H) (z w : ℝ) :
      (Real.sqrt (p a) * z) * (Real.sqrt (p a) * w) = p a * z * w := by
    rw [show (Real.sqrt (p a) * z) * (Real.sqrt (p a) * w) =
      Real.sqrt (p a) ^ 2 * z * w by ring, Real.sq_sqrt (hp a).le]
  simp_rw [hprod]
  have h₁ := marginal_weighted_sum r (fun a => p a * f a) g
  have h₂ := marginal_weighted_sum r p (fun b => avg b * g b)
  simp only [← mul_assoc] at h₂
  rw [← h₁, ← h₂]
  apply sub_eq_zero.mpr
  refine sum_congr rfl fun b _ => ?_
  by_cases hb : ∃ a, r a = b
  · obtain ⟨a, rfl⟩ := hb
    have hp' := (marginal_pos r hp a).ne'
    dsimp [avg]
    field_simp
  · rw [marginal_zero_of_no_preimage r p (by simpa using hb),
       marginal_zero_of_no_preimage r _ (by simpa using hb)]; simp


omit [Fintype H] in
theorem probabilityEmbed_sub (p f g : H → ℝ) :
    probabilityEmbed p (f - g) = probabilityEmbed p f - probabilityEmbed p g := by
  ext a
  simp [mul_sub]

omit [Fintype H] [Fintype C] in
theorem probabilityEmbed_const_mem (p : H → ℝ) (r : H → C) (μ : ℝ) :
    probabilityEmbed p (fun _ => μ) ∈ probabilityPartition p r :=
  ⟨fun _ => μ, rfl⟩

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The finite restriction subspaces for a law on a trace family. -/
noncomputable def traceProjectionSubspace (F : Finset (Finset I)) (p : F → ℝ) (M : Finset I) :
    Submodule ℝ (EuclideanSpace ℝ F) :=
  probabilityPartition p (fun a : F => M ∩ a.1)

omit [Fintype I] in
theorem traceProjectionSubspace_mono (F : Finset (Finset I)) (p : F → ℝ) :
    Monotone (traceProjectionSubspace F p) := by
  intro M V hMV
  apply probabilityPartition_mono
  intro a b h
  calc
    M ∩ a.1 = M ∩ (V ∩ a.1) := by rw [← inter_assoc, inter_eq_left.mpr hMV]
    _ = M ∩ (V ∩ b.1) := congrArg (fun s => M ∩ s) h
    _ = M ∩ b.1 := by rw [← inter_assoc, inter_eq_left.mpr hMV]

/-- Extend a finite trace law by zero outside its given support. -/
noncomputable def traceLawExtension (F : Finset (Finset I)) (p : F → ℝ) (a : Finset I) : ℝ :=
  if h : a ∈ F then p ⟨a, h⟩ else 0

omit [Fintype I] in
private theorem extendTrace_sum (F : Finset (Finset I)) (p : F → ℝ) (g : Finset I → ℝ) :
    (∑ a ∈ F, traceLawExtension F p a * g a) = ∑ a : F, p a * g a.1 := by
  rw [← sum_attach F (fun a => traceLawExtension F p a * g a), univ_eq_attach]
  exact sum_congr rfl fun a _ => by rw [traceLawExtension, dif_pos a.property]

omit [Fintype I] in
private theorem traceMass_eq_marginal (F : Finset (Finset I)) (p : F → ℝ) (M v : Finset I) :
    traceMass F (traceLawExtension F p) M v = marginal (fun a : F => M ∩ a.1) p v := by
  classical
  rw [traceMass, marginal, sum_filter, sum_filter]
  have h := extendTrace_sum F p (fun a => if M ∩ a = v then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at h
  convert h using 1
  all_goals try (with_reducible_and_instances rfl)
  refine sum_congr rfl fun a _ => ?_
  by_cases hs : M ∩ a.1 = v <;> simp [hs]

omit [Fintype I] in
private theorem conditionalPredictionMean_eq_marginal (F : Finset (Finset I)) (p : F → ℝ)
    (M : Finset I) (i : I) (v : Finset I) :
    conditionalPredictionMean F (traceLawExtension F p) M i v =
      marginal (fun a : F => M ∩ a.1) (fun a : F => p a * predictionIndicator i a.1) v /
      marginal (fun a : F => M ∩ a.1) p v := by
  classical
  rw [conditionalPredictionMean, traceMass_eq_marginal]
  congr 1
  rw [marginal, sum_filter, sum_filter]
  have h := extendTrace_sum F p (fun a => if M ∩ a = v ∧ i ∈ a then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at h
  convert h using 1
  all_goals try (with_reducible_and_instances rfl)
  refine sum_congr rfl fun a _ => ?_
  by_cases hv : M ∩ a.1 = v <;> by_cases hi : i ∈ a.1 <;> simp [predictionIndicator, hv, hi]

/-- The norm of the orthogonal projection residual equals the finite conditional variance. -/
theorem traceProjection_residual (F : Finset (Finset I)) (p : F → ℝ)
    (hp : ∀ a, 0 < p a) (M : Finset I) (i : I) (μ : ℝ) :
    ‖probabilityEmbed p (fun a : F => predictionIndicator i a.1 - μ) -
        (traceProjectionSubspace F p M).starProjection
          (probabilityEmbed p (fun a : F => predictionIndicator i a.1 - μ))‖ ^ 2 =
      conditionalPredictionVariance F (traceLawExtension F p) M i := by
  let f (a : F) := predictionIndicator i a.1
  let r (a : F) := M ∩ a.1
  let g (a : F) := conditionalPredictionMean F (traceLawExtension F p) M i (r a)
  let c : F → ℝ := fun _ => μ
  have hconst : (traceProjectionSubspace F p M).starProjection (probabilityEmbed p c) =
      probabilityEmbed p c :=
    Submodule.starProjection_eq_self_iff.mpr (probabilityEmbed_const_mem p r μ)
  have hmean : (traceProjectionSubspace F p M).starProjection (probabilityEmbed p f) =
      probabilityEmbed p g := by
    rw [show traceProjectionSubspace F p M = probabilityPartition p r from rfl,
      probabilityPartition_projection p f r hp]
    congr 1
    ext a
    rw [show g a = conditionalPredictionMean F (traceLawExtension F p) M i (r a) from rfl,
      conditionalPredictionMean_eq_marginal]
  change ‖probabilityEmbed p (f - c) -
    (traceProjectionSubspace F p M).starProjection (probabilityEmbed p (f - c))‖ ^ 2 = _
  rw [probabilityEmbed_sub, map_sub, hconst, hmean, sub_sub_sub_cancel_right, ← probabilityEmbed_sub,
    probabilityEmbed_norm_sq (fun a => (hp a).le), conditionalPredictionVariance]
  exact (extendTrace_sum F p (fun a =>
    (predictionIndicator i a - conditionalPredictionMean F (traceLawExtension F p) M i (M ∩ a)) ^ 2)).symm

/-- Uniform averaged residual bound on a finite trace family. -/
theorem traceProjection_average_residual_le (F : Finset (Finset I)) (p : F → ℝ)
    (hp : ∀ a, 0 < p a) (hp1 : ∑ a, p a = 1)
    {m d : ℕ} (hm : m < Fintype.card I) (hd : F.vcDim ≤ d) (μ : I → ℝ) :
    let x (i : I) := probabilityEmbed p (fun a : F => predictionIndicator i a.1 - μ i)
    ∑ i, ⟪(1 - averagedProjection (traceProjectionSubspace F p) m) (x i), x i⟫_ℝ ≤
      Fintype.card I * ((d : ℝ) / (m + 1 : ℝ)) := by
  intro x
  have hx (i : I) :
      ⟪(1 - averagedProjection (traceProjectionSubspace F p) m) (x i), x i⟫_ℝ =
      (∑ M ∈ (univ : Finset I).powersetCard m, conditionalPredictionVariance F
        (traceLawExtension F p) M i) / (((univ : Finset I).powersetCard m).card : ℝ) := by
    rw [averagedProjection_residual _ m hm.le]
    simp_rw [x, traceProjection_residual F p hp]
    exact (Finset.expect_eq_sum_div_card (univ : Finset (ProjectionSlice I m))
      (fun M => conditionalPredictionVariance F (traceLawExtension F p) M i)).trans (by
        rw [card_univ, Fintype.card_coe]
        congr 1
        rw [univ_eq_attach]
        exact sum_attach ((univ : Finset I).powersetCard m)
          (fun M => conditionalPredictionVariance F (traceLawExtension F p) M i))
  have hq (a : Finset I) (ha : a ∈ F) : 0 ≤ traceLawExtension F p a := by
    simpa [traceLawExtension, ha] using (hp ⟨a, ha⟩).le
  have hq1 : ∑ a ∈ F, traceLawExtension F p a = 1 := by
    simpa using (extendTrace_sum F p (fun _ => 1)).trans (by simpa using hp1)
  have hb := average_conditionalPredictionVariance_le F (traceLawExtension F p) hq
    (univ : Finset I) m d (by simpa using hm) hd
  rw [hq1, mul_one, card_univ] at hb
  have hN : (Fintype.card I : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hm).ne'
  simp_rw [hx]
  rw [← sum_div, sum_comm]
  calc
    _ = (Fintype.card I : ℝ) * ((∑ M ∈ (univ : Finset I).powersetCard m, ∑ i,
          conditionalPredictionVariance F (traceLawExtension F p) M i) /
        ((Fintype.card I : ℝ) * (((univ : Finset I).powersetCard m).card : ℝ))) := by
      rw [div_mul_eq_div_div_swap, ← mul_div_assoc, mul_div_cancel_left₀ _ hN]
    _ ≤ _ := mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _)

end AgnosticVC
end

-- ===== from sc/lean/Conjectures/AgnosticVC/ProjectionInverse.lean =====
section
/-! Quadratic-form estimates for multiscale averages of orthogonal projections. -/

namespace AgnosticVC

open scoped BigOperators InnerProductSpace
open Finset

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Cauchy–Schwarz for a positive operator, including operators with a kernel. -/
theorem positiveForm_cauchySchwarz {T : E →L[ℝ] E} (hT : T.IsPositive) (x y : E) :
    ⟪T x, y⟫_ℝ ^ 2 ≤ ⟪T x, x⟫_ℝ * ⟪T y, y⟫_ℝ := by
  have hs : ⟪T y, x⟫_ℝ = ⟪T x, y⟫_ℝ :=
    (hT.inner_left_eq_inner_right y x).trans (real_inner_comm _ _)
  have h (r : ℝ) : 0 ≤ ⟪T y, y⟫_ℝ * (r * r) + (2 * ⟪T x, y⟫_ℝ) * r + ⟪T x, x⟫_ℝ := by
    have hp := hT.inner_nonneg_left (x + r • y)
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right, hs] at hp
    linarith only [hp]
  have hd := discrim_le_zero h
  unfold discrim at hd
  nlinarith only [hd]

/-- Loewner order controls the associated quadratic forms. -/
theorem projectionForm_mono {S T : E →L[ℝ] E} (h : S ≤ T) (x : E) :
    ⟪S x, x⟫_ℝ ≤ ⟪T x, x⟫_ℝ := by
  have hd := ((ContinuousLinearMap.le_def _ _).mp h).inner_nonneg_left x
  simpa [sub_apply, inner_sub_left, sub_nonneg] using hd

/-- Sandwiching an overlap estimate by positive bands. The input is the quadratic-form
version of the overlap estimate. The conclusion is the squared bilinear band bound. -/
theorem projectionBand_pair {K L P Q : E →L[ℝ] E} {c : ℝ}
    (hP : P.IsPositive) (hQ : Q.IsPositive) (hK : K.IsPositive)
    (hPK : P ≤ K) (hQL : Q ≤ L)
    (hOverlap : ∀ z, ⟪L (K z), K z⟫_ℝ ≤ c ^ 2 * ⟪K z, z⟫_ℝ)
    (x y : E) :
    ⟪P x, Q y⟫_ℝ ^ 2 ≤ c ^ 2 * (⟪P x, x⟫_ℝ * ⟪Q y, y⟫_ℝ) := by
  have h0 : 0 ≤ ⟪K (Q y), Q y⟫_ℝ := hK.inner_nonneg_left _
  have h1 : ⟪K (Q y), Q y⟫_ℝ ^ 2 ≤
      ⟪Q y, y⟫_ℝ * (c ^ 2 * ⟪K (Q y), Q y⟫_ℝ) := calc
    _ = ⟪Q y, K (Q y)⟫_ℝ ^ 2 := by rw [real_inner_comm]
    _ ≤ ⟪Q y, y⟫_ℝ * ⟪Q (K (Q y)), K (Q y)⟫_ℝ :=
      positiveForm_cauchySchwarz hQ _ _
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((projectionForm_mono hQL _).trans (hOverlap (Q y))) (hQ.inner_nonneg_left y)
  have h2 : ⟪K (Q y), Q y⟫_ℝ ≤ c ^ 2 * ⟪Q y, y⟫_ℝ := by
    by_cases hz : ⟪K (Q y), Q y⟫_ℝ = 0
    · rw [hz]
      exact mul_nonneg (sq_nonneg c) (hQ.inner_nonneg_left y)
    · apply le_of_mul_le_mul_right _ (lt_of_le_of_ne h0 (Ne.symm hz))
      convert h1 using 1 <;> first | ring | with_reducible_and_instances rfl | rfl
  exact (positiveForm_cauchySchwarz hP x (Q y)).trans <| calc
    _ ≤ ⟪P x, x⟫_ℝ * ⟪K (Q y), Q y⟫_ℝ :=
      mul_le_mul_of_nonneg_left (projectionForm_mono hPK _) (hP.inner_nonneg_left x)
    _ ≤ ⟪P x, x⟫_ℝ * (c ^ 2 * ⟪Q y, y⟫_ℝ) :=
      mul_le_mul_of_nonneg_left h2 (hP.inner_nonneg_left x)
    _ = _ := by ring

variable {ι : Type*} [Fintype ι]

/-- Finite Schur bound. The row and column bounds are uniform. -/
theorem projection_schur {w : ι → ι → ℝ} {r : ℝ}
    (hw : ∀ i j, 0 ≤ w i j)
    (hr : ∀ i, ∑ j, w i j ≤ r) (hc : ∀ j, ∑ i, w i j ≤ r)
    {u v : ι → ℝ} (hu : ∑ j, u j ^ 2 = 1) (hv : ∑ i, v i ^ 2 = 1) :
    ∑ i, ∑ j, w i j * (u j * v i) ≤ r := by
  have hle (i j : ι) :
      w i j * (u j * v i) ≤ w i j * ((u j ^ 2 + v i ^ 2) / 2) :=
    mul_le_mul_of_nonneg_left (by nlinarith [sq_nonneg (u j - v i)]) (hw i j)
  have hU : ∑ i, ∑ j, w i j * u j ^ 2 ≤ r := calc
    _ = ∑ j, (∑ i, w i j) * u j ^ 2 := by rw [sum_comm]; simp_rw [sum_mul]
    _ ≤ ∑ j, r * u j ^ 2 := sum_le_sum fun j _ =>
      mul_le_mul_of_nonneg_right (hc j) (sq_nonneg _)
    _ = _ := by rw [← mul_sum, hu, mul_one]
  have hV : ∑ i, ∑ j, w i j * v i ^ 2 ≤ r := calc
    _ = ∑ i, (∑ j, w i j) * v i ^ 2 := by simp_rw [sum_mul]
    _ ≤ ∑ i, r * v i ^ 2 := sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (hr i) (sq_nonneg _)
    _ = _ := by rw [← mul_sum, hv, mul_one]
  calc
    _ ≤ ∑ i, ∑ j, w i j * ((u j ^ 2 + v i ^ 2) / 2) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => hle i j
    _ = ((∑ i, ∑ j, w i j * u j ^ 2) + (∑ i, ∑ j, w i j * v i ^ 2)) / 2 := by
      simp_rw [← mul_div_assoc, mul_add, ← sum_div, sum_add_distrib]
    _ ≤ _ := by linarith

/-- The coefficient-weighted compression error for a positive resolution of the identity. -/
theorem projection_residual_bound
    (B : ι → E →L[ℝ] E) (b : ι → ℝ) (c : ι → ι → ℝ) (r : ℝ)
    (hB : ∀ i, (B i).IsPositive) (hpart : ∀ x, (∑ i, B i x) = x)
    (hr0 : 0 ≤ r) (hnn : ∀ i j, 0 ≤ c i j)
    (hpair : ∀ i j x y, ⟪B j x, B i y⟫_ℝ ^ 2 ≤
      c i j ^ 2 * (⟪B j x, x⟫_ℝ * ⟪B i y, y⟫_ℝ))
    (hr : ∀ i, ∑ j, |b j / b i - 1| * c i j ≤ r)
    (hc : ∀ j, ∑ i, |b j / b i - 1| * c i j ≤ r)
    (x : E) :
    ‖(∑ i, (b i)⁻¹ • B i (∑ j, b j • B j x)) - x‖ ≤ r * ‖x‖ := by
  let z : E := (∑ i, (b i)⁻¹ • B i (∑ j, b j • B j x)) - x
  change ‖z‖ ≤ _
  have hdecomp (y : E) :
      ⟪z, y⟫_ℝ = ∑ i, ∑ j, (b j / b i - 1) * ⟪B j x, B i y⟫_ℝ := by
    have hs :
        ⟪∑ i, (b i)⁻¹ • B i (∑ j, b j • B j x), y⟫_ℝ =
          ∑ i, ∑ j, (b j / b i) * ⟪B j x, B i y⟫_ℝ := by
      rw [sum_inner]
      refine sum_congr rfl fun i _ => ?_
      rw [real_inner_smul_left, (hB i).inner_left_eq_inner_right, sum_inner, mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [real_inner_smul_left, div_eq_inv_mul, mul_assoc]
    have ht : ∑ i, ∑ j, ⟪B j x, B i y⟫_ℝ = ⟪x, y⟫_ℝ := by
      simp_rw [← sum_inner, hpart]
      rw [← inner_sum, hpart]
    simp_rw [z, inner_sub_left, hs, sub_mul, one_mul, sum_sub_distrib, ht]
  by_cases hz : z = 0
  · simpa [hz] using mul_nonneg hr0 (norm_nonneg x)
  have hx : x ≠ 0 := by
    intro heq
    exact hz (by simp [z, heq])
  have hxpos := norm_pos_iff.mpr hx
  have hzpos := norm_pos_iff.mpr hz
  let u (j : ι) : ℝ := Real.sqrt ⟪B j x, x⟫_ℝ / ‖x‖
  let v (i : ι) : ℝ := Real.sqrt ⟪B i z, z⟫_ℝ / ‖z‖
  have hnorm (y : E) (hy : y ≠ 0) :
      ∑ i, (Real.sqrt ⟪B i y, y⟫_ℝ / ‖y‖) ^ 2 = 1 := by
    simp_rw [div_pow, Real.sq_sqrt ((hB _).inner_nonneg_left y)]
    rw [← sum_div, ← sum_inner, hpart, real_inner_self_eq_norm_sq,
      div_self (pow_ne_zero _ (norm_ne_zero_iff.mpr hy))]
  have hschur := projection_schur
    (fun i j => mul_nonneg (abs_nonneg (b j / b i - 1)) (hnn i j)) hr hc
    (hnorm x hx) (hnorm z hz)
  have hterm (i j : ι) : (b j / b i - 1) * ⟪B j x, B i z⟫_ℝ ≤
      (‖x‖ * ‖z‖) * ((|b j / b i - 1| * c i j) * (u j * v i)) := calc
    _ ≤ |b j / b i - 1| * |⟪B j x, B i z⟫_ℝ| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ |b j / b i - 1| * (c i j * (Real.sqrt ⟪B j x, x⟫_ℝ * Real.sqrt ⟪B i z, z⟫_ℝ)) := by
      gcongr
      apply le_of_sq_le_sq _ (mul_nonneg (hnn i j)
        (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)))
      rw [sq_abs, mul_pow, mul_pow, Real.sq_sqrt ((hB j).inner_nonneg_left x),
        Real.sq_sqrt ((hB i).inner_nonneg_left z)]
      exact hpair i j x z
    _ = _ := by dsimp [u, v]; field_simp
  have hzz : ‖z‖ ^ 2 ≤ (‖x‖ * ‖z‖) * r := calc
    _ = ⟪z, z⟫_ℝ := (real_inner_self_eq_norm_sq z).symm
    _ ≤ (‖x‖ * ‖z‖) * (∑ i, ∑ j, (|b j / b i - 1| * c i j) * (u j * v i)) := by
      rw [hdecomp, mul_sum]
      simp_rw [mul_sum]
      exact sum_le_sum fun i _ => sum_le_sum fun j _ => hterm i j
    _ ≤ _ := mul_le_mul_of_nonneg_left hschur (by positivity)
  apply le_of_mul_le_mul_right _ hzpos
  convert hzz using 1 <;> first | ring | with_reducible_and_instances rfl | rfl


/-- The inverse estimate for an arbitrary positive resolution of the identity whose
coefficient-weighted band interactions have Schur bound at most one half. -/
theorem projection_inverse_bound
    (B : ι → E →L[ℝ] E) (b : ι → ℝ) (c : ι → ι → ℝ)
    (hB : ∀ i, (B i).IsPositive) (hpart : ∀ x, (∑ i, B i x) = x)
    (hnn : ∀ i j, 0 ≤ c i j)
    (hpair : ∀ i j x y, ⟪B j x, B i y⟫_ℝ ^ 2 ≤
      c i j ^ 2 * (⟪B j x, x⟫_ℝ * ⟪B i y, y⟫_ℝ))
    (hr : ∀ i, ∑ j, |b j / b i - 1| * c i j ≤ 1 / 2)
    (hc : ∀ j, ∑ i, |b j / b i - 1| * c i j ≤ 1 / 2)
    {x z : E} (hz : (∑ j, b j • B j z) = x) :
    ‖z‖ ^ 2 ≤ 4 * ∑ j, (b j)⁻¹ ^ 2 * ⟪B j x, x⟫_ℝ := by
  let w : E := ∑ i, (b i)⁻¹ • B i x
  let M : ℝ := ∑ i, (b i)⁻¹ ^ 2 * ⟪B i x, x⟫_ℝ
  have hM : 0 ≤ M := sum_nonneg fun i _ => mul_nonneg (sq_nonneg _)
    ((hB i).inner_nonneg_left x)
  have hw : ‖w‖ ≤ Real.sqrt M := by
    by_cases h0 : w = 0
    · simp [h0, Real.sqrt_nonneg]
    have h1 : ‖w‖ ^ 2 ≤ Real.sqrt M * ‖w‖ := calc
      _ = ∑ i, (b i)⁻¹ * ⟪B i x, w⟫_ℝ := by
        rw [← real_inner_self_eq_norm_sq]
        conv_lhs => rw [show w = ∑ i, (b i)⁻¹ • B i x from rfl]
        simp only [sum_inner, real_inner_smul_left]
        rfl
      _ ≤ ∑ i, (|(b i)⁻¹| * Real.sqrt ⟪B i x, x⟫_ℝ) * Real.sqrt ⟪B i w, w⟫_ℝ := by
        refine sum_le_sum fun i _ => ?_
        have hcs : |⟪B i x, w⟫_ℝ| ≤
            Real.sqrt ⟪B i x, x⟫_ℝ * Real.sqrt ⟪B i w, w⟫_ℝ := by
          apply le_of_sq_le_sq _ (by positivity)
          rw [sq_abs, mul_pow, Real.sq_sqrt ((hB i).inner_nonneg_left x),
            Real.sq_sqrt ((hB i).inner_nonneg_left w)]
          exact positiveForm_cauchySchwarz (hB i) x w
        rw [mul_assoc]
        exact (by rw [← abs_mul]; exact le_abs_self _ : _ ≤ |(b i)⁻¹| * |⟪B i x, w⟫_ℝ|).trans
          (mul_le_mul_of_nonneg_left hcs (abs_nonneg _))
      _ ≤ _ := by
        have hcs := Real.sum_mul_le_sqrt_mul_sqrt univ
          (fun i => |(b i)⁻¹| * Real.sqrt ⟪B i x, x⟫_ℝ) (fun i => Real.sqrt ⟪B i w, w⟫_ℝ)
        simp only [mul_pow, sq_abs, Real.sq_sqrt ((hB _).inner_nonneg_left x),
          Real.sq_sqrt ((hB _).inner_nonneg_left w)] at hcs
        rw [← sum_inner, hpart, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)] at hcs
        exact hcs
    apply le_of_mul_le_mul_right _ (norm_pos_iff.mpr h0)
    simpa only [pow_two] using h1
  have he := projection_residual_bound B b c (1 / 2) hB hpart (by norm_num) hnn hpair hr hc z
  rw [hz] at he
  change ‖w - z‖ ≤ _ at he
  have htriangle : ‖z‖ ≤ ‖w‖ + ‖w - z‖ := by
    calc
      ‖z‖ = ‖w + (z - w)‖ := by congr 1; abel
      _ ≤ ‖w‖ + ‖z - w‖ := norm_add_le _ _
      _ = _ := by rw [norm_sub_rev]
  have hfinal : ‖z‖ ≤ 2 * Real.sqrt M := by linarith
  calc
    _ ≤ (2 * Real.sqrt M) ^ 2 := by gcongr
    _ = 4 * M := by rw [mul_pow, Real.sq_sqrt hM]; norm_num


/-- The weights of the geometric bands. -/
noncomputable def projectionScaleWeight (base : ℝ) (i : ℕ) : ℝ :=
  base / (21 / 20 : ℝ) ^ i

/-- Decay estimate for the interaction between two bands. -/
noncomputable def projectionScaleDecay (i j : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (max i j - min i j - 1)

private noncomputable def scaleKernel (h : ℕ) : ℝ :=
  ((21 / 20 : ℝ) ^ h - 1) * (1 / 2 : ℝ) ^ (h - 1)

private theorem scaleKernel_nonnegative (h : ℕ) : 0 ≤ scaleKernel h := by
  unfold scaleKernel
  have hρ : 1 ≤ (21 / 20 : ℝ) ^ h := one_le_pow₀ (by norm_num)
  positivity

private theorem scaleKernel_sum (n : ℕ) : ∑ h ∈ range n, scaleKernel h ≤ 4 / 19 := by
  have heq (h : ℕ) : scaleKernel h = 2 * ((21 / 40 : ℝ) ^ h - (1 / 2 : ℝ) ^ h) := by
    cases h with
    | zero => simp [scaleKernel]
    | succ h =>
      simp only [scaleKernel, Nat.succ_sub_one, pow_succ, show (21 / 40 : ℝ) = (21 / 20 : ℝ) *
        (1 / 2 : ℝ) by norm_num, mul_pow]
      ring
  simp_rw [heq, ← mul_sum, sum_sub_distrib, geom_sum_eq (show (21 / 40 : ℝ) ≠ 1 by norm_num),
    geom_sum_eq (show (1 / 2 : ℝ) ≠ 1 by norm_num)]
  have h := pow_le_pow_left₀ (show 0 ≤ (1 / 2 : ℝ) by norm_num)
    (show (1 / 2 : ℝ) ≤ 21 / 40 by norm_num) n
  have hn : 0 ≤ (21 / 40 : ℝ) ^ n := by positivity
  calc
    _ = 4 / 19 - ((80 / 19 : ℝ) * (21 / 40 : ℝ) ^ n - 4 * (1 / 2 : ℝ) ^ n) := by ring
    _ ≤ _ := by linarith only [h, hn]

private theorem scaleKernel_total {n : ℕ} (i : Fin n) :
    ∑ j : Fin n, scaleKernel (max (i : ℕ) (j : ℕ) - min (i : ℕ) (j : ℕ)) ≤ 8 / 19 := by
  classical
  let left : Finset (Fin n) := univ.filter fun j => j < i
  let right : Finset (Fin n) := univ.filter fun j => ¬j < i
  have hsplit : (∑ j : Fin n, scaleKernel (max (i : ℕ) (j : ℕ) - min (i : ℕ) (j : ℕ))) =
      (∑ j ∈ left, scaleKernel (max (i : ℕ) (j : ℕ) - min (i : ℕ) (j : ℕ))) +
      ∑ j ∈ right, scaleKernel (max (i : ℕ) (j : ℕ) - min (i : ℕ) (j : ℕ)) :=
    (sum_filter_add_sum_filter_not univ (fun j : Fin n => j < i) _).symm
  have hleft : ∑ j ∈ left, scaleKernel (max (i : ℕ) (j : ℕ) - min (i : ℕ) (j : ℕ)) ≤ 4 / 19 := by
    have hl (j : Fin n) (hj : j ∈ left) : (j : ℕ) ≤ i := (mem_filter.mp hj).2.le
    let f (j : Fin n) := (i : ℕ) - (j : ℕ)
    have him : left.image f ⊆ range n := by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
      simp only [mem_range, f]
      exact lt_of_le_of_lt (Nat.sub_le _ _) i.isLt
    have hi : Set.InjOn f left := by
      intro j hj l hl' e
      apply Fin.ext
      have hj' := hl j hj
      have hl'' := hl l hl'
      dsimp [f] at e
      omega
    calc
      _ = ∑ j ∈ left, scaleKernel (f j) := sum_congr rfl fun j hj => by
        rw [max_eq_left (hl j hj), min_eq_right (hl j hj)]
      _ = ∑ h ∈ left.image f, scaleKernel h := (sum_image hi).symm
      _ ≤ ∑ h ∈ range n, scaleKernel h :=
        sum_le_sum_of_subset_of_nonneg him fun h _ _ => scaleKernel_nonnegative h
      _ ≤ _ := scaleKernel_sum n
  have hright : ∑ j ∈ right, scaleKernel (max (i : ℕ) (j : ℕ) - min (i : ℕ) (j : ℕ)) ≤ 4 / 19 := by
    have hl (j : Fin n) (hj : j ∈ right) : (i : ℕ) ≤ j := Nat.le_of_not_gt (mem_filter.mp hj).2
    let f (j : Fin n) := (j : ℕ) - (i : ℕ)
    have him : right.image f ⊆ range n := by
      intro k hk
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hk
      simp only [mem_range, f]
      exact lt_of_le_of_lt (Nat.sub_le _ _) j.isLt
    have hi : Set.InjOn f right := by
      intro j hj l hl' e
      apply Fin.ext
      have hj' := hl j hj
      have hl'' := hl l hl'
      dsimp [f] at e
      omega
    calc
      _ = ∑ j ∈ right, scaleKernel (f j) := sum_congr rfl fun j hj => by
        rw [max_eq_right (hl j hj), min_eq_left (hl j hj)]
      _ = ∑ h ∈ right.image f, scaleKernel h := (sum_image hi).symm
      _ ≤ ∑ h ∈ range n, scaleKernel h :=
        sum_le_sum_of_subset_of_nonneg him fun h _ _ => scaleKernel_nonnegative h
      _ ≤ _ := scaleKernel_sum n
  rw [hsplit]
  linarith

private theorem scaleKernel_dominates {base : ℝ} (hb : 0 < base) (i j : ℕ) :
    |projectionScaleWeight base j / projectionScaleWeight base i - 1| * projectionScaleDecay i j ≤
      scaleKernel (max i j - min i j) := by
  let ρ : ℝ := 21 / 20
  have hρ : 1 ≤ ρ := by norm_num [ρ]
  have hρ' : ρ ≠ 0 := by positivity
  have hratio :
      projectionScaleWeight base j / projectionScaleWeight base i = ρ ^ i / ρ ^ j := by
    unfold projectionScaleWeight
    change (base / ρ ^ j) / (base / ρ ^ i) = ρ ^ i / ρ ^ j
    field_simp [hb.ne', hρ']
  rw [hratio]
  apply mul_le_mul_of_nonneg_right _ (by unfold projectionScaleDecay; positivity)
  change |ρ ^ i / ρ ^ j - 1| ≤ ρ ^ (max i j - min i j) - 1
  rcases le_total i j with hij | hji
  · rw [max_eq_right hij, min_eq_left hij]
    have he : ρ ^ j = ρ ^ i * ρ ^ (j - i) := by rw [← pow_add, Nat.add_sub_of_le hij]
    have hdiv : ρ ^ i / (ρ ^ i * ρ ^ (j - i)) = (ρ ^ (j - i))⁻¹ := by
      field_simp [hρ']
    rw [he, hdiv]
    have h : 1 ≤ ρ ^ (j - i) := one_le_pow₀ hρ
    have hpos : 0 < ρ ^ (j - i) := zero_lt_one.trans_le h
    rw [abs_of_nonpos (sub_nonpos.mpr ((inv_le_one₀ hpos).mpr h)), neg_sub]
    calc
      _ = (ρ ^ (j - i) - 1) / ρ ^ (j - i) := by field_simp
      _ ≤ _ := div_le_self (sub_nonneg.mpr h) h
  · rw [max_eq_left hji, min_eq_right hji]
    have he : ρ ^ i = ρ ^ j * ρ ^ (i - j) := by rw [← pow_add, Nat.add_sub_of_le hji]
    rw [he, mul_comm, mul_div_cancel_right₀ _ (pow_ne_zero _ hρ')]
    exact le_of_eq (abs_of_nonneg (sub_nonneg.mpr (one_le_pow₀ hρ)))

/-- The exact row and column bound for the geometric band weights. -/
theorem projectionScale_schur {n : ℕ} {base : ℝ} (hb : 0 < base) :
    (∀ i : Fin n, ∑ j : Fin n, |projectionScaleWeight base j / projectionScaleWeight base i - 1| *
      projectionScaleDecay i j ≤ 8 / 19) ∧
    (∀ j : Fin n, ∑ i : Fin n, |projectionScaleWeight base j / projectionScaleWeight base i - 1| *
      projectionScaleDecay i j ≤ 8 / 19) := by
  constructor
  · intro i
    exact (sum_le_sum fun (j : Fin n) _ => scaleKernel_dominates hb (i : ℕ) (j : ℕ)).trans (scaleKernel_total i)
  · intro j
    apply LE.le.trans (sum_le_sum fun (i : Fin n) _ => scaleKernel_dominates hb (i : ℕ) (j : ℕ))
    simpa only [max_comm, min_comm] using scaleKernel_total j

end AgnosticVC
end

-- ===== from sc/lean/Conjectures/AgnosticVC/ProjectionMultiscale.lean =====
section
/-! Application of the overlap and inverse estimates to the scales `d * 4^j`. -/

namespace AgnosticVC

open scoped BigOperators InnerProductSpace
open Finset

variable {α : Type*} [Fintype α] [DecidableEq α]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable (S : Finset α → Submodule ℝ E) [∀ s, (S s).HasOrthogonalProjection]

/-- Cumulative projection bands, extended by zero on the left and the identity on the right. -/
noncomputable def projectionScaleCumulative (d J i : ℕ) : E →L[ℝ] E :=
  if i = 0 then 0 else if i ≤ J + 1 then averagedProjection S (d * 4 ^ (i - 1)) else 1

/-- The differences of cumulative scale projections. -/
noncomputable def projectionScaleBand (d J i : ℕ) : E →L[ℝ] E :=
  projectionScaleCumulative S d J (i + 1) - projectionScaleCumulative S d J i

/-- The multiscale operator, written as a weighted sum of its positive bands. -/
noncomputable def projectionScaleOperator (d J : ℕ) (base : ℝ) : E →L[ℝ] E :=
  ∑ i : Fin (J + 2), projectionScaleWeight base i • projectionScaleBand S d J i

variable {S}

private theorem cumulative_middle {d J i : ℕ} (hi : i ≤ J) :
    projectionScaleCumulative S d J (i + 1) = averagedProjection S (d * 4 ^ i) := by
  simp [projectionScaleCumulative, Nat.succ_le_succ hi]

private theorem cumulative_last (d J : ℕ) :
    projectionScaleCumulative S d J (J + 2) = 1 := by
  simp [projectionScaleCumulative]

omit [DecidableEq α] in
private theorem scaleFits {d J : ℕ} (hN : d * 4 ^ J ≤ Fintype.card α) {i : ℕ} (hi : i ≤ J) :
    d * 4 ^ i ≤ Fintype.card α :=
  (Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by decide) hi)).trans hN

private theorem cumulative_positive (d J i : ℕ) : (projectionScaleCumulative S d J i).IsPositive := by
  unfold projectionScaleCumulative
  split_ifs
  · exact ContinuousLinearMap.isPositive_zero
  · exact averagedProjection_isPositive S _
  · exact ContinuousLinearMap.isPositive_one

private theorem cumulative_le_one {d J : ℕ} (hN : d * 4 ^ J ≤ Fintype.card α) (i : ℕ) :
    projectionScaleCumulative S d J i ≤ 1 := by
  unfold projectionScaleCumulative
  split_ifs with h₀ h
  · exact (ContinuousLinearMap.nonneg_iff_isPositive _).mpr ContinuousLinearMap.isPositive_one
  · exact averagedProjection_le_one S _ (scaleFits hN (by omega))
  · exact le_rfl

private theorem cumulative_mono {d J : ℕ} (hS : Monotone S) (hN : d * 4 ^ J ≤ Fintype.card α) :
    Monotone (projectionScaleCumulative S d J) := by
  intro i j hij
  by_cases hi : i = 0
  · simpa [projectionScaleCumulative, hi] using
      ((ContinuousLinearMap.nonneg_iff_isPositive _).mpr (cumulative_positive (S := S) d J j))
  by_cases hj : J + 1 < j
  · simpa [projectionScaleCumulative, show j ≠ 0 by omega, not_le.mpr hj] using
      cumulative_le_one (S := S) hN i
  have hi' : i - 1 ≤ j - 1 := Nat.sub_le_sub_right hij 1
  have hle : d * 4 ^ (i - 1) ≤ d * 4 ^ (j - 1) :=
    Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hi')
  simpa [projectionScaleCumulative, hi, show j ≠ 0 by omega, show i ≤ J + 1 by omega,
    show j ≤ J + 1 by omega] using averagedProjection_mono S hS hle (scaleFits hN (by omega))

theorem projectionScaleBand_positive {d J : ℕ} (hS : Monotone S)
    (hN : d * 4 ^ J ≤ Fintype.card α) (i : ℕ) :
    (projectionScaleBand S d J i).IsPositive :=
  (ContinuousLinearMap.le_def _ _).mp (cumulative_mono hS hN (Nat.le_succ i))

private theorem bands_sum (d J : ℕ) (x : E) :
    (∑ i : Fin (J + 2), projectionScaleBand S d J i x) = x := by
  simp only [projectionScaleBand, sub_apply]
  rw [Fin.sum_univ_eq_sum_range (fun i => projectionScaleCumulative S d J (i + 1) x -
    projectionScaleCumulative S d J i x),
    sum_range_sub (fun i => projectionScaleCumulative S d J i x)]
  simp [projectionScaleCumulative]

private theorem band_le_cumulative (d J i : ℕ) :
    projectionScaleBand S d J i ≤ projectionScaleCumulative S d J (i + 1) := by
  exact sub_le_self _ ((ContinuousLinearMap.nonneg_iff_isPositive _).mpr (cumulative_positive d J i))

private theorem band_le_complement_cumulative {d J : ℕ}
    (hN : d * 4 ^ J ≤ Fintype.card α) (i : ℕ) :
    projectionScaleBand S d J i ≤ 1 - projectionScaleCumulative S d J i :=
  sub_le_sub_right (cumulative_le_one hN (i + 1)) _


@[simp] theorem projectionScaleBand_zero (d J : ℕ) :
    projectionScaleBand S d J 0 = averagedProjection S d := by
  simp [projectionScaleBand, projectionScaleCumulative]

/-- A positive band is dominated by the residual of the preceding scale. -/
theorem projectionScaleBand_le_prev_residual {d J i : ℕ}
    (hN : d * 4 ^ J ≤ Fintype.card α) (hi : 0 < i) (hi' : i ≤ J + 1) :
    projectionScaleBand S d J i ≤ 1 - averagedProjection S (d * 4 ^ (i - 1)) := by
  have he : projectionScaleCumulative S d J i = averagedProjection S (d * 4 ^ (i - 1)) := by
    simp [projectionScaleCumulative, hi.ne', hi']
  rw [← he]
  exact band_le_complement_cumulative hN i

private theorem band_pair_of_lt {d J : ℕ} (hS : Monotone S)
    (hN : d * 4 ^ J ≤ Fintype.card α) {i j : Fin (J + 2)} (hij : i < j) (x y : E) :
    ⟪projectionScaleBand S d J i x, projectionScaleBand S d J j y⟫_ℝ ^ 2 ≤
      projectionScaleDecay i j ^ 2 *
        (⟪projectionScaleBand S d J i x, x⟫_ℝ * ⟪projectionScaleBand S d J j y, y⟫_ℝ) := by
  have hlt : (i : ℕ) < j := hij
  have hi : (i : ℕ) ≤ J := by have := j.isLt; omega
  have hj : (j : ℕ) - 1 ≤ J := by have := j.isLt; omega
  refine projectionBand_pair (projectionScaleBand_positive hS hN i)
    (projectionScaleBand_positive hS hN j)
    (cumulative_positive d J (i + 1)) (band_le_cumulative d J i)
    (band_le_complement_cumulative hN j) (fun z => ?_) x y
  rw [cumulative_middle hi, show (j : ℕ) = (j : ℕ) - 1 + 1 by omega,
    cumulative_middle hj]
  let k := 4 ^ ((j : ℕ) - (i : ℕ) - 1)
  have hk : 0 < k := by dsimp [k]; positivity
  have hkM : k * (d * 4 ^ (i : ℕ)) ≤ d * 4 ^ ((j : ℕ) - 1) := by
    dsimp [k]
    rw [mul_left_comm, ← pow_add]
    have he : (j : ℕ) - (i : ℕ) - 1 + (i : ℕ) = (j : ℕ) - 1 := by omega
    rw [he]
  have h := averagedProjection_overlap S hS hk hkM (scaleFits hN hj) z
  have hdec : projectionScaleDecay i j ^ 2 = (k : ℝ)⁻¹ := by
    unfold projectionScaleDecay k
    rw [max_eq_right hlt.le, min_eq_left hlt.le, ← pow_mul, Nat.cast_pow]
    simp only [Nat.cast_ofNat]
    rw [mul_comm _ 2, pow_mul]
    rw [show (1 / 2 : ℝ) ^ 2 = 4⁻¹ by norm_num, inv_pow]
  simpa only [hdec, Nat.sub_add_cancel (by omega : 1 ≤ (j : ℕ))] using h

private theorem band_pair {d J : ℕ} (hS : Monotone S)
    (hN : d * 4 ^ J ≤ Fintype.card α) (i j : Fin (J + 2)) (x y : E) :
    ⟪projectionScaleBand S d J j x, projectionScaleBand S d J i y⟫_ℝ ^ 2 ≤
      projectionScaleDecay i j ^ 2 *
        (⟪projectionScaleBand S d J j x, x⟫_ℝ * ⟪projectionScaleBand S d J i y, y⟫_ℝ) := by
  rcases lt_trichotomy j i with h | rfl | h
  · simpa only [projectionScaleDecay, max_comm, min_comm] using band_pair_of_lt hS hN h x y
  · have hB := projectionScaleBand_positive hS hN j
    have hB1 := (band_le_cumulative (S := S) d J j).trans (cumulative_le_one hN (j + 1))
    apply projectionBand_pair (K := 1) (L := 1) hB hB ContinuousLinearMap.isPositive_one hB1 hB1
    intro z
    simp [projectionScaleDecay]
  · simpa only [real_inner_comm (projectionScaleBand S d J i y), mul_comm
      ⟪projectionScaleBand S d J i y, y⟫_ℝ] using band_pair_of_lt hS hN h y x


/-- The band representation is the weighted sum of the averaged projections and full entropy. -/
theorem projectionScaleOperator_eq (d J : ℕ) (base : ℝ) :
    projectionScaleOperator S d J base =
      projectionScaleWeight base (J + 1) • (1 : E →L[ℝ] E) +
        ∑ i : Fin (J + 1),
          (projectionScaleWeight base i - projectionScaleWeight base (i + 1)) •
            averagedProjection S (d * 4 ^ (i : ℕ)) := by
  unfold projectionScaleOperator
  simp only [projectionScaleBand, smul_sub, sum_sub_distrib]
  rw [Fin.sum_univ_castSucc (f := fun i =>
    projectionScaleWeight base (i : ℕ) • projectionScaleCumulative S d J ((i : ℕ) + 1)),
    Fin.sum_univ_succ (f := fun i =>
    projectionScaleWeight base (i : ℕ) • projectionScaleCumulative S d J (i : ℕ))]
  simp only [Fin.val_castSucc, Fin.val_last, Fin.val_zero, Fin.val_succ,
    show projectionScaleCumulative S d J 0 = 0 by simp [projectionScaleCumulative],
    cumulative_last, smul_zero, zero_add, sub_smul, sum_sub_distrib]
  have heq (i : Fin (J + 1)) :
      projectionScaleCumulative S d J ((i : ℕ) + 1) = averagedProjection S (d * 4 ^ (i : ℕ)) :=
    cumulative_middle (Nat.le_of_lt_succ i.isLt)
  simp_rw [heq]
  abel

/-- The multiscale inverse estimate for projections averaged over subsets of sizes
`d, 4*d, …, 4^J*d`. This form bounds any solution of the corresponding linear system. -/
theorem projectionScale_inverse_bound {d J : ℕ} {base : ℝ} (hbase : 0 < base)
    (hS : Monotone S) (hN : d * 4 ^ J ≤ Fintype.card α) {x z : E}
    (hz : projectionScaleOperator S d J base z = x) :
    ‖z‖ ^ 2 ≤ 4 * ∑ i : Fin (J + 2),
      (projectionScaleWeight base i)⁻¹ ^ 2 * ⟪projectionScaleBand S d J i x, x⟫_ℝ := by
  have hschur := projectionScale_schur (n := J + 2) hbase
  have hz' : (∑ i : Fin (J + 2), projectionScaleWeight base i • projectionScaleBand S d J i z) = x := by
    simpa only [projectionScaleOperator, _root_.sum_apply, smul_apply] using hz
  exact projection_inverse_bound (fun i : Fin (J + 2) => projectionScaleBand S d J i)
    (fun i => projectionScaleWeight base i) (fun i j => projectionScaleDecay i j)
    (fun i => projectionScaleBand_positive hS hN i) (bands_sum d J)
    (fun i j => by unfold projectionScaleDecay; positivity) (band_pair hS hN)
    (fun i => (hschur.1 i).trans (by norm_num)) (fun j => (hschur.2 j).trans (by norm_num)) hz'


/-- The multiscale operator has a unique inverse on a finite-dimensional space. -/
theorem projectionScaleOperator_bijective [FiniteDimensional ℝ E] {d J : ℕ} {base : ℝ}
    (hbase : 0 < base) (hS : Monotone S) (hN : d * 4 ^ J ≤ Fintype.card α) :
    Function.Bijective (projectionScaleOperator S d J base) := by
  have hinj : Function.Injective (projectionScaleOperator S d J base) := by
    intro x y hxy
    have h : projectionScaleOperator S d J base (x - y) = 0 := by rw [map_sub, hxy, sub_self]
    have hz := projectionScale_inverse_bound hbase hS hN h
    simp only [map_zero, inner_zero_left, mul_zero, sum_const_zero] at hz
    exact sub_eq_zero.mp (norm_eq_zero.mp (by nlinarith [norm_nonneg (x - y)] : ‖x - y‖ = 0))
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp
    (show Function.Injective (projectionScaleOperator S d J base).toLinearMap from hinj)⟩

end AgnosticVC
end

-- ===== from sc/lean/Conjectures/AgnosticVC/ProjectionBudget.lean =====
section
/-! Summing the multiscale estimate over prediction coordinates. -/

namespace AgnosticVC

open Finset
open scoped BigOperators InnerProductSpace

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The prediction indicator centered under the given trace law, in Euclidean coordinates. -/
noncomputable def traceProjectionCentered (F : Finset (Finset I)) (p : F → ℝ) (i : I) :
    EuclideanSpace ℝ F :=
  probabilityEmbed p (fun a : F =>
    predictionIndicator i a.1 - expected p (fun a : F => predictionIndicator i a.1))

omit [Fintype I] in
theorem traceProjectionCentered_norm_sq_le (F : Finset (Finset I)) (p : F → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hp1 : ∑ a, p a = 1) (i : I) :
    ‖traceProjectionCentered F p i‖ ^ 2 ≤ 1 / 4 := by
  let f (a : F) := predictionIndicator i a.1
  let μ := expected p f
  have hf (a : F) : f a ^ 2 = f a := by
    dsimp [f, predictionIndicator]
    split <;> norm_num
  change ‖probabilityEmbed p (fun a => f a - μ)‖ ^ 2 ≤ 1 / 4
  rw [probabilityEmbed_norm_sq hp]
  have heq (a : F) : p a * (f a - μ) ^ 2 =
      p a * f a - (2 * μ) * (p a * f a) + μ ^ 2 * p a := by
    calc
      _ = p a * f a ^ 2 - (2 * μ) * (p a * f a) + μ ^ 2 * p a := by ring
      _ = _ := by rw [hf]
  simp_rw [heq, sum_add_distrib, sum_sub_distrib, ← mul_sum, hp1, mul_one]
  change μ - 2 * μ * μ + μ ^ 2 ≤ _
  nlinarith [sq_nonneg (μ - 1 / 2)]

private theorem scaleDecay_budget (n : ℕ) :
    ∑ j : Fin n, (1 / 2 : ℝ) ^ (j : ℕ) ≤ 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (1 / 2 : ℝ) ^ j),
    geom_sum_eq (show (1 / 2 : ℝ) ≠ 1 by norm_num)]
  calc
    _ = 2 - 2 * (1 / 2 : ℝ) ^ n := by ring
    _ ≤ _ := sub_le_self _ (by positivity)

/-- The sum of the quadratic forms in the inverse bound is uniformly (O(d)). -/
theorem traceProjection_budget (F : Finset (Finset I)) (p : F → ℝ)
    (hp : ∀ a, 0 < p a) (hp1 : ∑ a, p a = 1) {n d J : ℕ}
    (hd : 0 < d) (hn : 0 < n) (hdim : F.vcDim ≤ d)
    (hN : d * 4 ^ J < Fintype.card I) (hNn : Fintype.card I ≤ 2 * n) :
    let b := projectionScaleWeight (Real.sqrt ((n : ℝ) / d))
    let B := projectionScaleBand (traceProjectionSubspace F p) d J
    let x := traceProjectionCentered F p
    (∑ i : I, 4 * ∑ j : Fin (J + 2), (b j)⁻¹ ^ 2 * ⟪B j (x i), x i⟫_ℝ) ≤ 64 * d := by
  intro b B x
  let N : ℝ := Fintype.card I
  let t : ℝ := (n : ℝ) / d
  have ht : 0 < t := by dsimp [t]; positivity
  have hB (j : Fin (J + 2)) :
      (∑ i : I, ⟪B j (x i), x i⟫_ℝ) ≤ N * (4 / (4 : ℝ) ^ (j : ℕ)) := by
    by_cases h0 : (j : ℕ) = 0
    · simp only [B, h0, projectionScaleBand_zero, pow_zero, div_one]
      calc
        _ ≤ ∑ i : I, (1 / 4 : ℝ) := sum_le_sum fun i _ =>
          (projectionForm_mono (averagedProjection_le_one _ d (by
            have h4 : 1 ≤ 4 ^ J := Nat.one_le_pow _ _ (by decide)
            exact (Nat.le_mul_of_pos_right d (by omega)).trans hN.le)) (x i)).trans (by
              simpa only [one_apply_eq_self, real_inner_self_eq_norm_sq] using
                traceProjectionCentered_norm_sq_le F p (fun a => (hp a).le) hp1 i)
        _ ≤ N * 4 := by
          rw [sum_const, card_univ, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
    · let j' := (j : ℕ) - 1
      have hj' : j' ≤ J := by have := j.isLt; omega
      have hm : d * 4 ^ j' < Fintype.card I :=
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) hj')).trans_lt hN
      have hband := projectionScaleBand_le_prev_residual (S := traceProjectionSubspace F p)
        hN.le (Nat.pos_of_ne_zero h0) (show (j : ℕ) ≤ J + 1 by have := j.isLt; omega)
      calc
        _ ≤ ∑ i : I, ⟪(1 - averagedProjection (traceProjectionSubspace F p) (d * 4 ^ j'))
            (x i), x i⟫_ℝ := sum_le_sum fun i _ => projectionForm_mono hband _
        _ ≤ N * ((d : ℝ) / ((d * 4 ^ j' : ℕ) + 1 : ℝ)) :=
          traceProjection_average_residual_le F p hp hp1 hm hdim
            (fun i => expected p (fun a : F => predictionIndicator i a.1))
        _ ≤ _ := by
          have hj : (j : ℕ) = j' + 1 := by dsimp [j']; omega
          have hP : 0 < (4 : ℝ) ^ j' := by positivity
          rw [hj, pow_succ, show 4 / ((4 : ℝ) ^ j' * 4) = 1 / (4 : ℝ) ^ j' by ring]
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          push_cast
          have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
          apply (div_le_div_iff₀ (by positivity) hP).mpr
          nlinarith
  have hweight (j : Fin (J + 2)) :
      (b j)⁻¹ ^ 2 * (N * (4 / (4 : ℝ) ^ (j : ℕ))) ≤
        (4 * N / t) * (1 / 2 : ℝ) ^ (j : ℕ) := by
    have he : (b j)⁻¹ ^ 2 * (N * (4 / (4 : ℝ) ^ (j : ℕ))) =
        (4 * N / t) * (441 / 1600 : ℝ) ^ (j : ℕ) := by
      change ((Real.sqrt t / (21 / 20 : ℝ) ^ (j : ℕ))⁻¹) ^ 2 *
        (N * (4 / (4 : ℝ) ^ (j : ℕ))) = _
      rw [inv_div, div_pow, Real.sq_sqrt ht.le]
      calc
        _ = (4 * N / t) * (((21 / 20 : ℝ) ^ (j : ℕ)) ^ 2 / (4 : ℝ) ^ (j : ℕ)) := by ring
        _ = _ := by
          rw [← pow_mul, mul_comm (j : ℕ) 2, pow_mul, ← div_pow]
          norm_num
    rw [he]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
      (by positivity)
  rw [← mul_sum, sum_comm (f := fun (i : I) (j : Fin (J + 2)) =>
    (b j)⁻¹ ^ 2 * ⟪B j (x i), x i⟫_ℝ)]
  simp only [← mul_sum]
  calc
    _ ≤ 4 * ∑ j : Fin (J + 2), (4 * N / t) * (1 / 2 : ℝ) ^ (j : ℕ) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      exact sum_le_sum fun j _ =>
        (mul_le_mul_of_nonneg_left (hB j) (sq_nonneg _)).trans (hweight j)
    _ ≤ 32 * N / t := by
      rw [← mul_sum, ← mul_assoc]
      have h := mul_le_mul_of_nonneg_left (scaleDecay_budget (J + 2))
        (show 0 ≤ 4 * (4 * N / t) by positivity)
      convert h using 1 <;> first | ring | with_reducible_and_instances rfl | rfl
    _ ≤ _ := by
      have hN' : N ≤ 2 * (n : ℝ) := by
        change (Fintype.card I : ℝ) ≤ 2 * (n : ℝ)
        exact_mod_cast hNn
      apply (div_le_iff₀ ht).mpr
      have hdn : (d : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
      have he : 64 * (d : ℝ) * t = 64 * (n : ℝ) := by dsimp [t]; field_simp
      rw [he]
      linarith

end AgnosticVC
end

-- ===== from sc/lean/Conjectures/AgnosticVC/OptimizerLossDeletion.lean =====
section
open scoped BigOperators Topology
open MeasureTheory Set

namespace AgnosticVC

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The contribution of one unit of weight at a position. -/
def mistakeIndicator (y : I → Bool) (i : I) (v : Finset I) : ℝ :=
  if decide (i ∈ v) = y i then 0 else 1

theorem mistakeCount_update_affine (y : I → Bool) (w : I → ℝ) (i : I) (u : ℝ) (v : Finset I) :
    mistakeCount y (Function.update w i u) v =
      mistakeCount y (Function.update w i 0) v + u * mistakeIndicator y i v := by
  have h (t : ℝ) : mistakeCount y (Function.update w i t) v =
      (∑ j ∈ Finset.univ.erase i, if decide (j ∈ v) = y j then 0 else w j) +
        (if decide (i ∈ v) = y i then 0 else t) := by
    unfold mistakeCount
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i), Function.update_self]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  rw [h u, h 0]
  by_cases he : decide (i ∈ v) = y i <;> simp [mistakeIndicator, he]

/-- The full-support optimizer as the weight of a single example varies. -/
noncomputable def lossOnlyPath (F : Finset (Finset I)) [Nonempty ↥F] (σ : Schedule)
    (y : I → Bool) (w : I → ℝ) (i : I) (t : ℝ) : ↥F → ℝ :=
  optimizer (fun v => mistakeCount y (Function.update w i 0) v.val + t * mistakeIndicator y i v.val)
    σ.temperature (restrictionCoeff σ) (fun k => restrictionOn F k.2.val)

theorem lossOnlyPath_update (F : Finset (Finset I)) [Nonempty ↥F] (σ : Schedule)
    (y : I → Bool) (w : I → ℝ) (i : I) (t : ℝ) :
    lossOnlyPath F σ y w i t = optimizer (fun v => mistakeCount y (Function.update w i t) v.val)
      σ.temperature (restrictionCoeff σ) (fun k => restrictionOn F k.2.val) := by
  unfold lossOnlyPath
  simp_rw [mistakeCount_update_affine y w i t]

/-- The first deletion step, averaged over a fresh uniform value of the replaced weight. -/
theorem optimizer_remove_loss_le_uniform_energy (F : Finset (Finset I)) [Nonempty ↥F]
    (σ : Schedule) (y : I → Bool) (w : I → ℝ) (i : I)
    (hw : w i ∈ Icc 0 2) (hτ : 0 < σ.temperature) (hc : ∀ j, 0 ≤ σ.coeff j) :
    let r := lossOnlyPath F σ y w i
    hellingerSq (r (w i)) (r 0) ≤
      (∫ t in (0 : ℝ)..2, scoreEnergy (r t) (derivWithin r (Icc 0 2) t)) / 2 :=
  optimizer_remove_weight_le_uniform_energy _ _ _ _ _ hw hτ
    (fun k => div_nonneg (hc k.1) (by positivity))

/-- The tangent optimality equation for the loss-only deletion path. -/
theorem lossOnlyPath_stationary (F : Finset (Finset I)) [Nonempty ↥F]
    (σ : Schedule) (y : I → Bool) (w : I → ℝ) (i : I) {t : ℝ}
    (ht : t ∈ Icc 0 2) (hτ : 0 < σ.temperature) (hc : ∀ j, 0 ≤ σ.coeff j) :
    let r := lossOnlyPath F σ y w i
    let v := derivWithin r (Icc 0 2) t
    (∑ a, v a = 0) ∧ ∃ c, ∀ a,
      entropyHessian σ.temperature (restrictionCoeff σ) (fun k => restrictionOn F k.2.val)
        (r t) v a + mistakeIndicator y i a.val = c := by
  have hlt : (0 : ℝ) < 2 := by norm_num
  have hh := optimizer_path_stationary (fun a : ↥F => mistakeCount y (Function.update w i 0) a.val)
    (fun a => mistakeIndicator y i a.val) σ.temperature (restrictionCoeff σ) 0
    (fun k => restrictionOn F k.2.val) hlt ht hτ (fun u _ k => by
      simpa only [Pi.zero_apply, mul_zero, add_zero] using
        (show 0 ≤ restrictionCoeff σ k from div_nonneg (hc k.1) (by positivity)))
  unfold lossOnlyPath
  simpa only [Pi.zero_apply, mul_zero, add_zero, gradientForcing, zero_mul,
    Finset.sum_const_zero] using hh

/-- A loss-only path is continuously differentiable on the whole real line. -/
theorem contDiff_lossOnlyPath (F : Finset (Finset I)) [Nonempty ↥F] (σ : Schedule)
    (y : I → Bool) (w : I → ℝ) (i : I) (hτ : 0 < σ.temperature) (hc : ∀ j, 0 ≤ σ.coeff j) :
    ContDiff ℝ 1 (lossOnlyPath F σ y w i) := by
  rw [← contDiffOn_univ]
  unfold lossOnlyPath
  simpa only [Pi.zero_apply, mul_zero, add_zero] using optimizer_contDiffOn
    (fun a : ↥F => mistakeCount y (Function.update w i 0) a.val)
    (fun a => mistakeIndicator y i a.val) σ.temperature (restrictionCoeff σ) 0
    (fun k => restrictionOn F k.2.val) (s := Set.univ) hτ (fun u _ k => by
      simpa only [Pi.zero_apply, mul_zero, add_zero] using
        (show 0 ≤ restrictionCoeff σ k from div_nonneg (hc k.1) (by positivity)))

theorem differentiable_lossOnlyPath (F : Finset (Finset I)) [Nonempty ↥F] (σ : Schedule)
    (y : I → Bool) (w : I → ℝ) (i : I) (hτ : 0 < σ.temperature) (hc : ∀ j, 0 ≤ σ.coeff j) :
    Differentiable ℝ (lossOnlyPath F σ y w i) :=
  (contDiff_lossOnlyPath F σ y w i hτ hc).differentiable (by norm_num)

theorem derivWithin_lossOnlyPath_eq (F : Finset (Finset I)) [Nonempty ↥F] (σ : Schedule)
    (y : I → Bool) (w : I → ℝ) (i : I) {t : ℝ} (ht : t ∈ Icc 0 2)
    (hτ : 0 < σ.temperature) (hc : ∀ j, 0 ≤ σ.coeff j) :
    derivWithin (lossOnlyPath F σ y w i) (Icc 0 2) t = deriv (lossOnlyPath F σ y w i) t :=
  (differentiable_lossOnlyPath F σ y w i hτ hc t).derivWithin
    (uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 2) t ht)

end AgnosticVC
end

-- ===== from sc/lean/Conjectures/AgnosticVC/ProjectionScore.lean =====
section
/-! Identification of the multiscale operator with the entropy Hessian in score coordinates. -/

namespace AgnosticVC

open Finset
open scoped BigOperators InnerProductSpace

variable {I H X : Type*} [Fintype I] [DecidableEq I]

private def sliceEquivCard (m : ℕ) :
    ProjectionSlice I m ≃ {M : Finset I // M.card = m} where
  toFun M := ⟨M.1, (mem_powersetCard.mp M.2).2⟩
  invFun M := ⟨M.1, mem_powersetCard.mpr ⟨subset_univ _, M.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl

private theorem averagedProjection_apply_card_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (S : Finset I → Submodule ℝ E) [∀ s, (S s).HasOrthogonalProjection]
    (m : ℕ) (u : E) :
    averagedProjection S m u =
      (Fintype.card {M : Finset I // M.card = m} : ℝ)⁻¹ •
        ∑ M : {M : Finset I // M.card = m}, (S M.1).starProjection u := by
  rw [averagedProjection, smul_apply, _root_.sum_apply, Fintype.card_congr (sliceEquivCard m)]
  congr 1
  exact Fintype.sum_equiv (sliceEquivCard m) _ _ fun _ => rfl

private noncomputable def embedLinear {A : Type*} (p : A → ℝ) :
    (A → ℝ) →ₗ[ℝ] EuclideanSpace ℝ A where
  toFun := probabilityEmbed p
  map_add' f g := by
    ext a
    simp [mul_add]
  map_smul' r f := by
    ext a
    simp [mul_left_comm]

private theorem traceProjection_restrictTrace (predict : H → X → Bool) (x : I → X)
    (σ : Schedule) (q : TraceSpace predict x → ℝ) (k : SampleSubset I σ) :
    traceProjectionSubspace (sampleFamily predict x) q k.2.1 =
      probabilityPartition q (restrictTrace predict x σ k) := by
  apply le_antisymm <;> apply probabilityPartition_mono
  · intro a b h
    exact congrArg Subtype.val h
  · intro a b h
    exact Subtype.ext h

/-- The schedule Hessian acts by the multiscale projection operator after conjugation. -/
theorem traceProjection_hessian (predict : H → X → Bool) (x : I → X) (n d : ℕ)
    (p v : TraceSpace predict x → ℝ) (hp : ∀ a, 0 < p a) :
    projectionScaleOperator (traceProjectionSubspace (sampleFamily predict x) p) d (depth n d)
        (Real.sqrt ((n : ℝ) / d)) (probabilityEmbed p (fun a => v a / p a)) =
      probabilityEmbed p (entropyHessian (schedule n d).temperature
        (restrictionCoeff (schedule n d)) (restrictTrace predict x (schedule n d)) p v) := by
  let σ := schedule n d
  let q : TraceSpace predict x → ℝ := fun a => v a / p a
  let r := restrictTrace predict x σ
  let S := traceProjectionSubspace (sampleFamily predict x) p
  let L := embedLinear p
  change projectionScaleOperator S d (depth n d) _ (L q) =
    L (entropyHessian σ.temperature (restrictionCoeff σ) r p v)
  have hproj (k : SampleSubset I σ) :
      (S k.2.1).starProjection (L q) =
        L (fun a => marginal (r k) v (r k a) / marginal (r k) p (r k a)) := by
    rw [show S k.2.1 = probabilityPartition p (r k) from traceProjection_restrictTrace _ _ _ _ _]
    change (probabilityPartition p (r k)).starProjection (probabilityEmbed p q) =
      probabilityEmbed p _
    rw [probabilityPartition_projection p q (r k) hp]
    have hv : (fun a => p a * q a) = v := by
      funext a
      dsimp [q]
      field_simp [(hp a).ne']
    rw [hv]
  have hcoeff (j : Fin σ.levels) :
      projectionScaleWeight (Real.sqrt ((n : ℝ) / d)) j -
        projectionScaleWeight (Real.sqrt ((n : ℝ) / d)) (j + 1) = σ.coeff j := rfl
  have htemp : projectionScaleWeight (Real.sqrt ((n : ℝ) / d)) (depth n d + 1) =
      σ.temperature := rfl
  rw [projectionScaleOperator_eq, add_apply, smul_apply, one_apply_eq_self, _root_.sum_apply, htemp]
  simp only [smul_apply]
  have havg (j : Fin (depth n d + 1)) :
      (projectionScaleWeight (Real.sqrt ((n : ℝ) / d)) j -
        projectionScaleWeight (Real.sqrt ((n : ℝ) / d)) (j + 1)) •
        averagedProjection S (d * 4 ^ (j : ℕ)) (L q) =
        ∑ M : {M : Finset I // M.card = σ.size j},
          restrictionCoeff σ ⟨j, M⟩ •
            L (fun a => marginal (r ⟨j, M⟩) v (r ⟨j, M⟩ a) /
              marginal (r ⟨j, M⟩) p (r ⟨j, M⟩ a)) := by
    rw [hcoeff j, averagedProjection_apply_card_eq, smul_smul, smul_sum]
    apply sum_congr rfl
    intro M _
    rw [hproj ⟨j, M⟩]
    rfl
  simp_rw [havg, ← L.map_smul]
  rw [← Fintype.sum_sigma', ← map_sum L, ← L.map_add]
  congr 1
  ext a
  simp [entropyHessian, q, Finset.sum_apply]
  exact sum_congr rfl fun k _ => by cases k; rfl

/-- The square-root density sends the mass derivative to its score norm. -/
theorem traceProjection_scoreEnergy {A : Type*} [Fintype A] (p v : A → ℝ)
    (hp : ∀ a, 0 < p a) :
    ‖probabilityEmbed p (fun a => v a / p a)‖ ^ 2 = scoreEnergy p v := by
  rw [probabilityEmbed_norm_sq (fun a => (hp a).le), scoreEnergy]
  exact sum_congr rfl fun a _ => by field_simp [(hp a).ne']


private theorem expected_entropyHessian_zero {A K : Type*} [Fintype A] [Fintype K]
    {C : K → Type*} [∀ k, Fintype (C k)] (τ : ℝ) (coeff : K → ℝ)
    (r : ∀ k, A → C k) (p v : A → ℝ) (hp : ∀ a, 0 < p a) (hv : ∑ a, v a = 0) :
    expected p (entropyHessian τ coeff r p v) = 0 := by
  have hcell (k : K) : (∑ a, p a *
      (marginal (r k) v (r k a) / marginal (r k) p (r k a))) = ∑ a, v a := by
    rw [← marginal_weighted_sum (r k) p
      (fun b => marginal (r k) v b / marginal (r k) p b)]
    rw [← marginal_sum (r k) v]
    refine sum_congr rfl fun b _ => ?_
    by_cases hb : ∃ a, r k a = b
    · obtain ⟨a, rfl⟩ := hb
      field_simp [(marginal_pos (r k) hp a).ne']
    · rw [marginal_zero_of_no_preimage (r k) v hb]
      simp
  unfold expected entropyHessian
  simp only [mul_add, sum_add_distrib, mul_sum]
  have hfull (a : A) : p a * (τ * (v a / p a)) = τ * v a := by
    field_simp [(hp a).ne']
  have hswap (a : A) (k : K) : p a * (coeff k *
      (marginal (r k) v (r k a) / marginal (r k) p (r k a))) =
      coeff k * (p a * (marginal (r k) v (r k a) / marginal (r k) p (r k a))) := by ring
  simp_rw [hfull, hswap]
  rw [sum_comm (f := fun a k => coeff k *
    (p a * (marginal (r k) v (r k a) / marginal (r k) p (r k a))))]
  simp_rw [← mul_sum, hcell, hv, mul_zero, sum_const_zero, add_zero]

/-- The tangent stationarity equation conjugates to the centered forcing equation. -/
theorem traceProjection_stationary (predict : H → X → Bool) (x : I → X) (n d : ℕ)
    (p v lossRate : TraceSpace predict x → ℝ) (hp : ∀ a, 0 < p a) (hp1 : ∑ a, p a = 1)
    (hv : ∑ a, v a = 0) (c : ℝ)
    (he : ∀ a, entropyHessian (schedule n d).temperature (restrictionCoeff (schedule n d))
      (restrictTrace predict x (schedule n d)) p v a + lossRate a = c) :
    projectionScaleOperator (traceProjectionSubspace (sampleFamily predict x) p) d (depth n d)
        (Real.sqrt ((n : ℝ) / d)) (probabilityEmbed p (fun a => v a / p a)) =
      probabilityEmbed p (fun a => expected p lossRate - lossRate a) := by
  let h := entropyHessian (schedule n d).temperature (restrictionCoeff (schedule n d))
    (restrictTrace predict x (schedule n d)) p v
  have hz : expected p h = 0 := expected_entropyHessian_zero _ _ _ p v hp hv
  have hc : c = expected p lossRate := by
    have hsum := sum_congr (s₁ := (univ : Finset (TraceSpace predict x))) rfl
      (fun a _ => congrArg (fun b => p a * b) (he a))
    change (∑ a, p a * (h a + lossRate a)) = ∑ a, p a * c at hsum
    simp only [mul_add, sum_add_distrib, ← sum_mul, hp1, one_mul] at hsum
    change expected p h + expected p lossRate = c at hsum
    simpa [hz] using hsum.symm
  rw [traceProjection_hessian predict x n d p v hp]
  congr 1
  funext a
  change h a = _
  rw [← hc, eq_sub_iff_add_eq]
  exact he a

private theorem mistakeIndicator_false {I : Type*} [DecidableEq I] (y : I → Bool) (i : I)
    (h : y i = false) (a : Finset I) :
    mistakeIndicator y i a = predictionIndicator i a := by
  by_cases hi : i ∈ a <;> simp [mistakeIndicator, predictionIndicator, h, hi]

private theorem mistakeIndicator_true {I : Type*} [DecidableEq I] (y : I → Bool) (i : I)
    (h : y i = true) (a : Finset I) :
    mistakeIndicator y i a = 1 - predictionIndicator i a := by
  by_cases hi : i ∈ a <;> norm_num [mistakeIndicator, predictionIndicator, h, hi]

/-- Uniform score energy for the coordinatewise loss-removal derivatives at a common law. -/
theorem traceProjection_scoreEnergy_sum (predict : H → X → Bool) (x : I → X) (y : I → Bool)
    {n d : ℕ} (hd : 0 < d) (hn : d ≤ n)
    (hdim : (sampleFamily predict x).vcDim ≤ d)
    (hlast : d * 4 ^ depth n d < Fintype.card I) (hNn : Fintype.card I ≤ 2 * n)
    (p : TraceSpace predict x → ℝ) (hp : ∀ a, 0 < p a) (hp1 : ∑ a, p a = 1)
    (v : I → TraceSpace predict x → ℝ) (hv : ∀ i, ∑ a, v i a = 0)
    (he : ∀ i, ∃ c, ∀ a, entropyHessian (schedule n d).temperature (restrictionCoeff (schedule n d))
      (restrictTrace predict x (schedule n d)) p (v i) a + mistakeIndicator y i a.1 = c) :
    ∑ i, scoreEnergy p (v i) ≤ 64 * d := by
  let F := sampleFamily predict x
  let S := traceProjectionSubspace F p
  let J := depth n d
  let base := Real.sqrt ((n : ℝ) / d)
  let A := projectionScaleOperator S d J base
  have hbase : 0 < base := by
    have hnr : 0 < (n : ℝ) := by exact_mod_cast hd.trans_le hn
    have hdr : 0 < (d : ℝ) := by exact_mod_cast hd
    dsimp [base]
    positivity
  have hbound (i : I) : scoreEnergy p (v i) ≤
      4 * ∑ j : Fin (J + 2), (projectionScaleWeight base j)⁻¹ ^ 2 *
        ⟪projectionScaleBand S d J j (traceProjectionCentered F p i),
          traceProjectionCentered F p i⟫_ℝ := by
    let z := probabilityEmbed p (fun a => v i a / p a)
    let f (a : F) := predictionIndicator i a.1
    let μ := expected p f
    let lossRate (a : F) := mistakeIndicator y i a.1
    obtain ⟨c, hc⟩ := he i
    have hz : A z = probabilityEmbed p (fun a => expected p lossRate - lossRate a) :=
      traceProjection_stationary predict x n d p (v i) lossRate hp hp1 (hv i) c hc
    have hsolve : A z = traceProjectionCentered F p i ∨ A (-z) = traceProjectionCentered F p i := by
      by_cases hy : y i = false
      · have hl : lossRate = f := funext (fun a => mistakeIndicator_false y i hy a.1)
        rw [hl] at hz
        right
        rw [map_neg, hz]
        ext a
        simp only [probabilityEmbed_apply, PiLp.neg_apply, traceProjectionCentered]
        change -(Real.sqrt (p a) * (μ - f a)) = Real.sqrt (p a) * (f a - μ)
        ring
      · have hy' : y i = true := by cases h : y i <;> simp_all
        have hl : lossRate = fun a => 1 - f a :=
          funext (fun a => mistakeIndicator_true y i hy' a.1)
        have hμ : expected p lossRate = 1 - μ := by
          rw [hl]
          simp only [expected, mul_sub, mul_one, sum_sub_distrib, hp1, μ]
        left
        rw [hz, hμ, hl]
        congr 1
        funext a
        change 1 - μ - (1 - f a) = f a - μ
        ring
    rw [← traceProjection_scoreEnergy p (v i) hp]
    rcases hsolve with hz | hz
    · exact projectionScale_inverse_bound hbase (traceProjectionSubspace_mono F p) hlast.le hz
    · simpa only [norm_neg] using
        projectionScale_inverse_bound hbase (traceProjectionSubspace_mono F p) hlast.le hz
  exact (sum_le_sum fun i _ => hbound i).trans
    (traceProjection_budget F p hp hp1 hd (hd.trans_le hn) hdim hlast hNn)

end AgnosticVC
end

-- ===== from sc/lean/Conjectures/AgnosticVC/ProjectionWeightIntegral.lean =====
section
/-! The averaged score estimate controls the deletion of a single loss weight. -/

namespace AgnosticVC

open Finset MeasureTheory Set
open scoped BigOperators

variable {I H X : Type*} [Fintype I] [DecidableEq I] [Nonempty H]

omit [Fintype I] in
private theorem continuous_weight_update (i : I) :
    Continuous (fun z : (I → ℝ) × ℝ => Function.update z.1 i z.2) := by
  apply continuous_pi
  intro j
  by_cases hij : j = i
  · subst j
    simpa only [Function.update_self] using
      (continuous_snd : Continuous (fun z : (I → ℝ) × ℝ => z.2))
  · simp only [Function.update_of_ne hij]
    exact (continuous_apply j).comp continuous_fst

private theorem continuous_lossOnlyPath (σ : Schedule) (hτ : 0 < σ.temperature)
    (hc : ∀ j, 0 ≤ σ.coeff j) (predict : H → X → Bool) (x : I → X) (y : I → Bool) (i : I) :
    Continuous (fun z : (I → ℝ) × ℝ =>
      lossOnlyPath (sampleFamily predict x) σ y z.1 i z.2) := by
  simp_rw [lossOnlyPath_update]
  exact (continuous_traceLaw hτ hc predict x y).comp (continuous_weight_update i)

omit [Fintype I] in
private theorem weightDraw_update (u : I → unitInterval) (i : I) (t : unitInterval) :
    weightDraw (Function.update u i t) = Function.update (weightDraw u) i (2 * (t : ℝ)) := by
  funext j
  by_cases h : j = i
  · subst j
    simp [weightDraw]
  · simp [weightDraw, Function.update_of_ne h]

private theorem lossOnlyPath_resample (F : Finset (Finset I)) [Nonempty ↥F] (σ : Schedule)
    (y : I → Bool) (w : I → ℝ) (i : I) (t : ℝ) :
    lossOnlyPath F σ y (Function.update w i t) i = lossOnlyPath F σ y w i := by
  funext r
  rw [lossOnlyPath_update, lossOnlyPath_update, Function.update_idem]


private theorem measurable_scoreEnergy_path {A W : Type*} [Fintype A] [TopologicalSpace W]
    [MeasurableSpace W] [OpensMeasurableSpace W]
    (r : W → ℝ → A → ℝ) (p : W → A → ℝ) (t : W → ℝ)
    (hr : Continuous r.uncurry) (hp : Measurable p) (ht : Measurable t) :
    Measurable (fun w => scoreEnergy (p w) (deriv (r w) (t w))) := by
  have hm : Measurable (fun z : W × ℝ => deriv (r z.1) z.2) :=
    measurable_deriv_with_param hr
  have hpair : Measurable (fun w : W => (w, t w)) := measurable_id.prodMk ht
  have hd : Measurable (fun w => deriv (r w) (t w)) := hm.comp hpair
  unfold scoreEnergy
  apply Finset.measurable_sum
  intro a _
  exact (((measurable_pi_apply a).comp hd).pow_const 2).div ((measurable_pi_apply a).comp hp)

/-- Removing each loss while keeping the full restriction system costs at most `64*d` on
average over the independent weights. -/
theorem traceLaw_remove_loss_integral_le {n d m : ℕ} (hd : 0 < d) (hn : d ≤ n)
    (hlast : d * 4 ^ depth n d < m + 1) (hm : m + 1 ≤ 2 * n)
    (predict : H → X → Bool) (x : Fin (m + 1) → X) (y : Fin (m + 1) → Bool)
    (hdim : (sampleFamily predict x).vcDim ≤ d) :
    (∫ u, ∑ i : Fin (m + 1),
      hellingerSq (traceLaw (schedule n d) predict x y (weightDraw u))
        (traceLaw (schedule n d) predict x y (Function.update (weightDraw u) i 0))
      ∂weightMeasure (Fin (m + 1))) ≤ 64 * d := by
  let I := Fin (m + 1)
  let σ := schedule n d
  let F := sampleFamily predict x
  let W := I → unitInterval
  let μ := weightMeasure I
  let p (w : I → ℝ) := traceLaw σ predict x y w
  let r (w : I → ℝ) (i : I) := lossOnlyPath F σ y w i
  let v (w : I → ℝ) (i : I) := deriv (r w i) (w i)
  let g (i : I) (u : W) := scoreEnergy (p (weightDraw u)) (v (weightDraw u) i)
  let f (i : I) (u : W) := hellingerSq (p (weightDraw u))
    (p (Function.update (weightDraw u) i 0))
  let hτ : 0 < σ.temperature := schedule_temperature_pos hd (hd.trans_le hn)
  let hc (j : Fin σ.levels) : 0 ≤ σ.coeff j := schedule_coeff_nonneg n d j
  have hp (w : I → ℝ) : ∀ a, 0 < p w a :=
    optimizer_pos _ _ hτ (fun k => div_nonneg (hc k.1) (by positivity))
  have hp1 (w : I → ℝ) : ∑ a, p w a = 1 := (traceLaw_isLaw σ predict x y w).2
  have hu (u : W) (i : I) : weightDraw u i ∈ Icc (0 : ℝ) 2 := by
    have h := (u i).2
    change 2 * (u i : ℝ) ∈ Icc (0 : ℝ) 2
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hr (w : I → ℝ) (i : I) (t : ℝ) :
      r w i t = p (Function.update w i t) := lossOnlyPath_update F σ y w i t
  have hr0 (w : I → ℝ) (i : I) : r w i (w i) = p w := by
    rw [hr, Function.update_eq_self]
  have hder (w : I → ℝ) (i : I) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 2) :
      derivWithin (r w i) (Icc 0 2) t = deriv (r w i) t := by
    exact derivWithin_lossOnlyPath_eq F σ y w i ht hτ hc
  have hscore (u : W) : (∑ i, g i u) ≤ 64 * d := by
    have hs (i : I) :
        (∑ a, v (weightDraw u) i a = 0) ∧ ∃ c, ∀ a,
          entropyHessian σ.temperature (restrictionCoeff σ) (restrictTrace predict x σ)
            (p (weightDraw u)) (v (weightDraw u) i) a + mistakeIndicator y i a.1 = c := by
      have hh := lossOnlyPath_stationary F σ y (weightDraw u) i (hu u i) hτ hc
      dsimp only at hh
      rw [show derivWithin (lossOnlyPath F σ y (weightDraw u) i) (Icc 0 2) (weightDraw u i) =
          v (weightDraw u) i from hder _ _ _ (hu u i),
        show lossOnlyPath F σ y (weightDraw u) i (weightDraw u i) = p (weightDraw u) from hr0 _ _] at hh
      exact hh
    exact traceProjection_scoreEnergy_sum predict x y hd hn hdim
      (by simpa [I] using hlast) (by simpa [I] using hm) (p (weightDraw u)) (hp _) (hp1 _)
      (v (weightDraw u)) (fun i => (hs i).1) (fun i => (hs i).2)
  have cw : Continuous (weightDraw (I := I)) := by unfold weightDraw; fun_prop
  have cp : Continuous p := continuous_traceLaw hτ hc predict x y
  have hf (i : I) : Integrable (f i) μ := by
    have c0 : Continuous (fun u : W => Function.update (weightDraw u) i 0) :=
      (continuous_weight_update i).comp (cw.prodMk continuous_const)
    have cf : Continuous (f i) := by
      unfold f hellingerSq
      apply continuous_finsetSum
      intro a _
      exact ((((continuous_apply a).comp (cp.comp cw)).sqrt.sub
        ((continuous_apply a).comp (cp.comp c0)).sqrt)).pow 2
    exact cf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hg (i : I) : Integrable (g i) μ := by
    have hm (i : I) : Measurable (fun w : I → ℝ => scoreEnergy (p w) (v w i)) :=
      measurable_scoreEnergy_path (fun w t => r w i t) p (fun w => w i)
        (continuous_lossOnlyPath σ hτ hc predict x y i) cp.measurable (measurable_pi_apply i)
    have mg : Measurable (g i) := (hm i).comp (show Measurable (weightDraw : W → I → ℝ) from cw.measurable)
    apply Integrable.of_bound mg.aestronglyMeasurable (64 * d)
    filter_upwards with u
    have hnon (j : I) : 0 ≤ g j u := scoreEnergy_nonneg (fun a => (hp _ a).le) _
    rw [Real.norm_eq_abs, abs_of_nonneg (hnon i)]
    exact (single_le_sum (fun j _ => hnon j) (mem_univ i)).trans (hscore u)
  have hpoint (i : I) (u : W) :
      f i u ≤ ∫ t : unitInterval, g i (Function.update u i t) := by
    have hh := optimizer_remove_loss_le_uniform_energy F σ y (weightDraw u) i (hu u i) hτ hc
    change hellingerSq (r (weightDraw u) i (weightDraw u i)) (r (weightDraw u) i 0) ≤ _ at hh
    rw [hr0, hr] at hh
    calc
      f i u ≤ (∫ t in (0 : ℝ)..2,
          scoreEnergy (r (weightDraw u) i t) (derivWithin (r (weightDraw u) i) (Icc 0 2) t)) / 2 := hh
      _ = (∫ t in (0 : ℝ)..2,
          scoreEnergy (r (weightDraw u) i t) (deriv (r (weightDraw u) i) t)) / 2 := by
        congr 1
        apply intervalIntegral.integral_congr
        intro t ht
        change scoreEnergy (r (weightDraw u) i t) (derivWithin (r (weightDraw u) i) (Icc 0 2) t) =
          scoreEnergy (r (weightDraw u) i t) (deriv (r (weightDraw u) i) t)
        rw [hder _ _ _ (by simpa [uIcc_of_le (show (0 : ℝ) ≤ 2 by norm_num)] using ht)]
      _ = ∫ t : unitInterval,
          scoreEnergy (r (weightDraw u) i (2 * (t : ℝ))) (deriv (r (weightDraw u) i) (2 * (t : ℝ))) :=
        (integral_unitInterval_scaled _).symm
      _ = _ := by
        apply integral_congr_ae
        filter_upwards with t
        unfold g v
        rw [weightDraw_update, Function.update_self, hr]
        rw [show r (Function.update (weightDraw u) i (2 * (t : ℝ))) i = r (weightDraw u) i
          from lossOnlyPath_resample F σ y (weightDraw u) i (2 * (t : ℝ))]
  change (∫ u, ∑ i, f i u ∂μ) ≤ _
  rw [integral_finsetSum _ (fun i _ => hf i)]
  calc
    _ ≤ ∑ i, ∫ u, g i u ∂μ := sum_le_sum fun i _ =>
      weightIntegral_le_of_coordinate_average i (hf i) (hg i) (hpoint i)
    _ = ∫ u, ∑ i, g i u ∂μ := (integral_finsetSum _ (fun i _ => hg i)).symm
    _ ≤ _ := by
      simpa [μ] using integral_mono (integrable_finsetSum _ (fun i _ => hg i))
        (integrable_const (64 * (d : ℝ))) hscore

end AgnosticVC
end

-- ===== from sc/lean/Conjectures/AgnosticVC/Rates.lean =====
section
/-! Both rates of the proposed general proper learner. The permutation theorem
is purely combinatorial on arbitrary types. The iid theorem uses measurable
trace coding to form the integral of the exact finite-channel information. -/


open scoped BigOperators
open MeasureTheory

namespace AgnosticVC

variable {n d : ℕ} {X H : Type*} [Nonempty H] [TraceOrder H]

theorem blockDeletion_sum_le (hd : 0 < d) (hn : d ≤ n) (predict : H → X → Bool)
    (hvc : HasVCDimensionAtMost predict d) (T : Fin (n+1) → X × Bool) :
    ∑ i, blockDeletionCharge (schedule n d) predict T i ≤ 4928 * d :=
  deletion_sum_le_of_loss_integral hd hn (Nat.le_succ n)
    (fun j => (schedule_size_le hd hn j).trans_lt (Nat.lt_succ_self _)) predict hvc T
    (traceLaw_remove_loss_integral_le hd hn
      ((schedule_size_le hd hn (Fin.last (depth n d))).trans_lt (Nat.lt_succ_self _))
      (by have := hd.trans_le hn; omega) predict (fun i => (T i).1) (fun i => (T i).2)
      (sampleFamily_vcDim_le hvc _))

/-- For any fixed labeled pool, condition on its order when measuring information
and then average over the uniform order. No population measurability is required. -/
theorem properLearner_fixedPool_information_le (hd : 0 < d) (hn : d ≤ n) (predict : H → X → Bool)
    (hvc : HasVCDimensionAtMost predict d) (z : Pool n X) :
    shuffleMean (poolInformation hd hn predict) z ≤ 19712 * d := by
  have h := shuffleMean_le_of_blockCharges hd hn predict (blockDeletion_sum_le hd hn predict hvc) z
  linarith

/-- The information in the whole hypothesis, in nats, for any iid labeled distribution. -/
theorem properLearner_cmi_le (hd : 0 < d) (hn : d ≤ n) [MeasurableSpace X] (predict : H → X → Bool)
    (hvc : HasVCDimensionAtMost predict d) (hsel : HasMeasurableTraceSelection predict)
    (D : Measure (X × Bool)) [IsProbabilityMeasure D] :
    (∫ z, poolInformation hd hn predict z ∂Measure.pi (fun _ : Fin n × Bool => D)) ≤ 19712 * d := by
  have h := cmi_le_of_blockCharges hd hn predict D
    (integrable_poolInformation hd hn predict hsel _)
    (fun i => integrable_blockDeletionCharge (schedule n d) predict hsel i _)
    (blockDeletion_sum_le hd hn predict hvc)
  linarith

end AgnosticVC
end

-- ===== from sc/lean/Conjectures/AgnosticVC/ShuffleIntegral.lean =====
section
/-! Transfer the deterministic shuffle bound to the actual iid information. -/

namespace AgnosticVC

open MeasureTheory
open scoped BigOperators

private theorem permMean_eq_shuffleMean {I Z : Type*} [Fintype I] [DecidableEq I]
    [MeasurableSpace Z] (f : (I → Z) → ℝ) (z : I → Z) :
    permMean f z = shuffleMean f z := by
  unfold permMean shuffleMean
  congr 1
  calc
    _ = ∑ π : Equiv.Perm I, f (z ∘ (Equiv.inv (Equiv.Perm I)) π) := by
      refine Finset.sum_congr rfl fun π _ => ?_
      congr 1
      funext i
      change MeasurableEquiv.piCongrLeft (fun _ : I => Z) π z i = z (π.symm i)
      simpa only [π.apply_symm_apply] using
        MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : I => Z) π z (π.symm i)
    _ = _ := Equiv.sum_comp (Equiv.inv (Equiv.Perm I)) (fun π => f (z ∘ π))

/-- The iid information bound for the actual returned hypothesis, assuming its scalar
pool-information statistic is integrable. -/
theorem properLearner_cmi_of_integrable {n d : ℕ} {X H : Type*} [Nonempty H] [TraceOrder H]
    [MeasurableSpace X] (hd : 0 < d) (hn : d ≤ n) (predict : H → X → Bool)
    (hvc : HasVCDimensionAtMost predict d) (D : Measure (X × Bool)) [IsProbabilityMeasure D]
    (hI : Integrable (originalPoolInformation (properLearner hd hn predict))
      (Measure.pi fun _ : Fin n × Bool => D)) :
    (∫ z, originalPoolInformation (properLearner hd hn predict) z
      ∂Measure.pi (fun _ : Fin n × Bool => D)) ≤ 19712 * d := by
  apply integral_le_of_permMean_le D hI
  intro z
  rw [permMean_eq_shuffleMean, funext (originalPoolInformation_eq_poolInformation hd hn predict)]
  exact properLearner_fixedPool_information_le hd hn predict hvc z

end AgnosticVC
end

-- ===== from sc/lean/Conjectures/AgnosticVC/MeasurableInformation.lean =====
section
namespace AgnosticVC

open MeasureTheory
open scoped BigOperators

/-- The information of the full named output has finite range on the deterministic pools. -/
theorem originalPoolInformation_finite_range {H X : Type*} [Nonempty H] [TraceOrder H] {n d : ℕ}
    (hd : 0 < d) (hn : d ≤ n) (predict : H → X → Bool) :
    (Set.range (originalPoolInformation (properLearner hd hn predict))).Finite := by
  rw [show originalPoolInformation (properLearner hd hn predict) = poolInformation hd hn predict
    from funext (originalPoolInformation_eq_poolInformation hd hn predict)]
  exact poolInformation_finite_range hd hn predict

/-- For a finite measure on the pools, almost-everywhere measurability of the exact
information statistic suffices for integrability. -/
theorem integrable_originalPoolInformation_of_aemeasurable {H X : Type*} [Nonempty H] [TraceOrder H]
    [MeasurableSpace X] {n d : ℕ} (hd : 0 < d) (hn : d ≤ n) (predict : H → X → Bool)
    (μ : Measure (Pool n X)) [IsFiniteMeasure μ]
    (hm : AEMeasurable (originalPoolInformation (properLearner hd hn predict)) μ) :
    Integrable (originalPoolInformation (properLearner hd hn predict)) μ := by
  classical
  let f := originalPoolInformation (properLearner hd hn predict)
  let S := (originalPoolInformation_finite_range hd hn predict).toFinset
  apply Integrable.of_bound hm.aestronglyMeasurable (∑ v ∈ S, |v|)
  filter_upwards with z
  rw [Real.norm_eq_abs]
  have h : f z ∈ S := (originalPoolInformation_finite_range hd hn predict).mem_toFinset.mpr (Set.mem_range_self z)
  exact Finset.single_le_sum (fun v _ => abs_nonneg v) h

/-- The iid information bound uses only almost-everywhere measurability of the exact
information statistic. It follows from the permutation-averaged fixed-pool bound. -/
theorem properLearner_original_cmi_le_of_aemeasurable {H X : Type*} [Nonempty H] [TraceOrder H]
    [MeasurableSpace X] {n d : ℕ} (hd : 0 < d) (hn : d ≤ n) (predict : H → X → Bool)
    (hvc : HasVCDimensionAtMost predict d) (D : Measure (X × Bool)) [IsProbabilityMeasure D]
    (hm : AEMeasurable (originalPoolInformation (properLearner hd hn predict))
      (Measure.pi fun _ : Fin n × Bool => D)) :
    (∫ z, originalPoolInformation (properLearner hd hn predict) z
      ∂Measure.pi (fun _ : Fin n × Bool => D)) ≤ 19712 * d := by
  exact properLearner_cmi_of_integrable hd hn predict hvc D
    (integrable_originalPoolInformation_of_aemeasurable hd hn predict _ hm)

/-- An iid pool from a countably supported law inherits a countable full-measure set,
so any real-valued pool statistic is almost-everywhere measurable. -/
theorem aemeasurable_pool_of_countably_supported {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] {n : ℕ} (D : Measure (X × Bool)) [IsProbabilityMeasure D]
    {S : Set (X × Bool)} (hS : S.Countable) (hae : ∀ᵐ x ∂D, x ∈ S) (f : Pool n X → ℝ) :
    AEMeasurable f (Measure.pi fun _ : Fin n × Bool => D) := by
  classical
  let μ := Measure.pi fun _ : Fin n × Bool => D
  let T := Set.pi Set.univ (fun _ : Fin n × Bool => S)
  have hc : T.Countable := Set.countable_univ_pi fun _ => hS
  have hcoord (i : Fin n × Bool) : ∀ᵐ z ∂μ, z i ∈ S :=
    (measurePreserving_eval (fun _ : Fin n × Bool => D) i).quasiMeasurePreserving.ae hae
  have hfull : ∀ᵐ z ∂μ, z ∈ T := by
    filter_upwards [ae_all_iff.mpr hcoord] with z hz
    exact fun i _ => hz i
  have hm : Measurable (T.indicator f) := by
    apply measurable_of_measurable_on_compl_countable T hc
    have he : Tᶜ.domRestrict (T.indicator f) = fun _ => (0 : ℝ) := by
      funext z
      exact Set.indicator_of_notMem z.property _
    rw [he]
    exact measurable_const
  apply hm.aemeasurable.congr
  filter_upwards [hfull] with z hz
  exact Set.indicator_of_mem hz _

/-- The iid information inequality for countably supported labeled source laws,
with arbitrary hypothesis classes. -/
theorem properLearner_original_cmi_le_of_countably_supported {H X : Type*} [Nonempty H] [TraceOrder H]
    [MeasurableSpace X] [MeasurableSingletonClass X] {n d : ℕ}
    (hd : 0 < d) (hn : d ≤ n) (predict : H → X → Bool) (hvc : HasVCDimensionAtMost predict d)
    (D : Measure (X × Bool)) [IsProbabilityMeasure D] {S : Set (X × Bool)}
    (hS : S.Countable) (hae : ∀ᵐ x ∂D, x ∈ S) :
    (∫ z, originalPoolInformation (properLearner hd hn predict) z
      ∂Measure.pi (fun _ : Fin n × Bool => D)) ≤ 19712 * d :=
  properLearner_original_cmi_le_of_aemeasurable hd hn predict hvc D
    (aemeasurable_pool_of_countably_supported D hS hae _)

end AgnosticVC
end

-- ===== from sc/lean/Conjectures/AgnosticVC/Theorem.lean =====
section
/-! Steinke–Zakynthinou, COLT 2020, Conjecture 6. The same distribution-independent
proper learner supplies both estimates. The first statement uses arbitrary fixed pools.
The second spells out the measurable-selection convention for population sampling. -/


open scoped BigOperators
open MeasureTheory

namespace AgnosticVC

universe u v

/-- The two rates on arbitrary sets, averaging over bijections of a fixed pool of labeled positions. -/
theorem steinkeZakynthinou_fixedPool {X : Type u} {H : Type v} [Nonempty H] [TraceOrder H]
    {n d : ℕ} (hd : 0 < d) (hn : d ≤ n) (predict : H → X → Bool)
    (hvc : HasVCDimensionAtMost predict d) :
    ∃ A : (Fin n → X × Bool) → PMF H,
      (∀ z : Pool n X, shuffleMean (originalPoolInformation A) z ≤ 19712 * d) ∧
      ∀ z, (∑' h : H, (A z h).toReal * empiricalError predict z h) ≤
        (⨅ h : H, empiricalError predict z h) + 583 * Real.sqrt ((d : ℝ) / n) := by
  refine ⟨properLearner hd hn predict, ?_, properLearner_empirical_le_iInf hd hn predict hvc⟩
  intro z
  rw [show originalPoolInformation (properLearner hd hn predict) = poolInformation hd hn predict
    from funext (originalPoolInformation_eq_poolInformation hd hn predict)]
  exact properLearner_fixedPool_information_le hd hn predict hvc z

/-- Across arbitrary hypothesis sets, both guarantees hold for every iid law under which
the actual whole-output information statistic is almost everywhere measurable. Its
integrability follows in the proof. No measurable representative selection is assumed. -/
theorem steinkeZakynthinou_measurableInformation {X : Type u} {H : Type v} [Nonempty H] [TraceOrder H]
    [MeasurableSpace X] {n d : ℕ} (hd : 0 < d) (hn : d ≤ n) (predict : H → X → Bool)
    (hvc : HasVCDimensionAtMost predict d) :
    ∃ A : (Fin n → X × Bool) → PMF H,
      (∀ (D : Measure (X × Bool)) [IsProbabilityMeasure D],
        let μ := Measure.pi (fun _ : Fin n × Bool => D)
        AEMeasurable (originalPoolInformation A) μ →
          Integrable (originalPoolInformation A) μ ∧
          (∫ z, originalPoolInformation A z ∂μ) ≤ 19712 * d) ∧
      ∀ z, (∑' h : H, (A z h).toReal * empiricalError predict z h) ≤
        (⨅ h : H, empiricalError predict z h) + 583 * Real.sqrt ((d : ℝ) / n) := by
  refine ⟨properLearner hd hn predict, ?_, properLearner_empirical_le_iInf hd hn predict hvc⟩
  intro D _ μ hm
  exact ⟨integrable_originalPoolInformation_of_aemeasurable hd hn predict μ hm,
    properLearner_original_cmi_le_of_aemeasurable hd hn predict hvc D hm⟩

/-- A single absolute constant works for every dimension, sample size and class satisfying
the measurable-selection convention. The learner is chosen before the iid population law.
The information uses the complete returned hypothesis and a fair selector, in nats. -/
def AgnosticVCProblem : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ (X : Type u) (H : Type v) [MeasurableSpace X] [MeasurableSpace H]
    [Nonempty H] (order : TraceOrder H) (predict : H → X → Bool) (d n : ℕ),
    letI := order
    0 < d → d ≤ n →
    HasVCDimensionAtMost predict d → HasMeasurableCanonicalRepresentatives predict →
    ∃ A : (Fin n → X × Bool) → PMF H,
      Measurable (fun z => (A z).toMeasure) ∧
      (∀ (D : Measure (X × Bool)) [IsProbabilityMeasure D],
        Integrable (originalPoolInformation A) (Measure.pi fun _ : Fin n × Bool => D) ∧
        (∫ z, originalPoolInformation A z ∂Measure.pi (fun _ : Fin n × Bool => D)) ≤ C * d) ∧
      ∀ z, (∑' h : H, (A z h).toReal * empiricalError predict z h) ≤
        (⨅ h : H, empiricalError predict z h) + C * Real.sqrt ((d : ℝ) / n)

/-- Conjecture 6 with explicit measurable representatives. For countable measurable
classes this hypothesis is supplied by `hasMeasurableCanonicalRepresentatives_of_countable`. -/
theorem steinkeZakynthinou_conjecture6 : AgnosticVCProblem.{u,v} := by
  refine ⟨19712, by norm_num, ?_⟩
  intro X H _ _ _ order predict d n
  let : TraceOrder H := order
  intro hd hn hvc hsel
  refine ⟨properLearner hd hn predict, measurable_properLearner_toMeasure hd hn predict hsel, ?_, ?_⟩
  · intro D _
    rw [show originalPoolInformation (properLearner hd hn predict) = poolInformation hd hn predict
      from funext (originalPoolInformation_eq_poolInformation hd hn predict)]
    exact ⟨integrable_poolInformation hd hn predict hsel.toHasMeasurableTraceSelection _,
      properLearner_cmi_le hd hn predict hvc hsel.toHasMeasurableTraceSelection D⟩
  · intro z
    apply (properLearner_empirical_le_iInf hd hn predict hvc z).trans
    linarith [Real.sqrt_nonneg ((d : ℝ) / n)]

/-- Both rates for arbitrary hypothesis classes on a countable instance domain with
measurable singletons. The same proper learner works for every iid labeled distribution. -/
theorem steinkeZakynthinou_countable_domain {X : Type u} {H : Type v}
    [MeasurableSpace X] [Countable X] [MeasurableSingletonClass X]
    [MeasurableSpace H] [Nonempty H] [TraceOrder H]
    {n d : ℕ} (hd : 0 < d) (hn : d ≤ n) (predict : H → X → Bool)
    (hvc : HasVCDimensionAtMost predict d) :
    let A := properLearner hd hn predict
    Measurable (fun z => (A z).toMeasure) ∧
    (∀ (D : Measure (X × Bool)) [IsProbabilityMeasure D],
      let μ := Measure.pi (fun _ : Fin n × Bool => D)
      Integrable (originalPoolInformation A) μ ∧
      (∫ z, originalPoolInformation A z ∂μ) ≤ 19712 * d) ∧
    ∀ z, (∑' h : H, (A z h).toReal * empiricalError predict z h) ≤
      (⨅ h : H, empiricalError predict z h) + 583 * Real.sqrt ((d : ℝ) / n) := by
  intro A
  have hsel := hasMeasurableCanonicalRepresentatives_of_countable_domain predict
  refine ⟨measurable_properLearner_toMeasure hd hn predict hsel, ?_,
    properLearner_empirical_le_iInf hd hn predict hvc⟩
  intro D _ μ
  change Integrable (originalPoolInformation (properLearner hd hn predict)) μ ∧
    (∫ z, originalPoolInformation (properLearner hd hn predict) z ∂μ) ≤ _
  rw [funext (originalPoolInformation_eq_poolInformation hd hn predict)]
  exact ⟨integrable_poolInformation hd hn predict hsel.toHasMeasurableTraceSelection μ,
    properLearner_cmi_le hd hn predict hvc hsel.toHasMeasurableTraceSelection D⟩

end AgnosticVC
end

-- ===== from sc/lean/Conjectures/AgnosticVC/FixedPairing.lean =====
section
/-! Information on each fixed paired pool, using a common deleted sample for both
possible choices in each row. -/


open scoped BigOperators

namespace AgnosticVC

private theorem extendTrace_comp {I J K H X : Type*} [Fintype I] [Fintype J] [Fintype K]
    [TraceOrder H] (predict : H → X → Bool) (x : I → X) (e : J → I) (f : K → J) :
    extendTrace predict x e ∘ extendTrace predict (x ∘ e) f =
      extendTrace predict x (e ∘ f) := by
  funext v
  apply canonicalRep_injective predict x
  simp only [Function.comp_apply, canonicalRep_extendTrace]
  rfl

private theorem properLearner_fixedPairing_information_le_succ {m d : ℕ} {X H : Type*}
    [Nonempty H] [TraceOrder H] (hd : 0 < d) (hn : d ≤ m + 1) (predict : H → X → Bool)
    (hvc : HasVCDimensionAtMost predict d) (z : Pool (m + 1) X) :
    poolInformation hd hn predict z ≤ 19712 * d := by
  classical
  let n := m + 1
  let p := outputChannel hd hn predict z
  have hp s : IsLaw (p s) := outputChannel_isLaw hd hn predict z s
  change SteinkeZakynthinou.channelInfo p ≤ _
  rcases hn.eq_or_lt with hdn | hdn
  · have h := channelInfo_le_two_mul_size p (fun s => (hp s).1) (fun s => (hp s).2)
    apply h.trans
    rw [← hdn]
    linarith only [Nat.cast_nonneg (α := ℝ) d]
  let σ := schedule n d
  let x := fun k => (z k).1
  let pos (s : Fin n → Bool) (i : Fin n) := (i, s i)
  let T (s : Fin n → Bool) (i : Fin n) := z (pos s i)
  let base (s : Fin n → Bool) := learnedTraceMass σ predict (x ∘ pos s) (fun j => (T s j).2)
  let skip (i : Fin n) (s : Fin n → Bool) := pos s ∘ i.succAbove
  let deleted (i : Fin n) (s : Fin n → Bool) :=
    marginal (extendTrace predict x (skip i s))
      (learnedTraceMass σ predict (x ∘ skip i s) (fun j => (z (skip i s j)).2))
  let charge (i : Fin n) (s : Fin n → Bool) := blockDeletionCharge σ predict (T s) i
  have hlast : d * 4 ^ depth n d < n := by
    have hsq := last_size_sq_le hd hn
    have hlt : n * d < n ^ 2 := by
      rw [pow_two]
      exact Nat.mul_lt_mul_of_pos_left hdn (Nat.succ_pos m)
    exact (Nat.pow_lt_pow_iff_left (by decide : 2 ≠ 0)).mp (hsq.trans_lt hlt)
  have hsize (j : Fin σ.levels) : σ.size j < n := by
    change d * 4 ^ j.val < n
    exact (Nat.mul_le_mul_left d (Nat.pow_le_pow_right (by decide) (Nat.le_of_lt_succ j.isLt))).trans_lt hlast
  have budget (s : Fin n → Bool) : ∑ i, charge i s ≤ 4928 * d :=
    deletion_sum_le_of_loss_integral hd hn le_rfl hsize predict hvc (T s)
      (traceLaw_remove_loss_integral_le hd hn hlast (by omega) predict _ _ (sampleFamily_vcDim_le hvc _))
  have hdel (i : Fin n) (s : Fin n → Bool) (b : Bool) :
      skip i (Function.update s i b) = skip i s := by
    funext j
    change (i.succAbove j, Function.update s i b (i.succAbove j)) = (i.succAbove j, s (i.succAbove j))
    rw [Function.update_of_ne (Fin.succAbove_ne i j)]
  have hcharge (i : Fin n) (s : Fin n → Bool) : hellingerSq (p s) (deleted i s) = charge i s := by
    let g := extendTrace predict x (pos s)
    let f := extendTrace predict (x ∘ pos s) i.succAbove
    let q := learnedTraceMass σ predict (x ∘ skip i s) (fun j => (z (skip i s j)).2)
    have he : g ∘ f = extendTrace predict x (skip i s) := extendTrace_comp predict x _ _
    change hellingerSq (marginal g (base s)) (marginal (extendTrace predict x (skip i s)) q) = _
    rw [← he, ← marginal_comp, hellingerSq_marginal_injective _ (extendTrace_injective predict x _)]
    exact hellingerSq_comm _ _
  have hc (i : Fin n) (s : Fin n → Bool) (b : Bool) :
      hellingerSq (p (Function.update s i b)) (deleted i s) ≤ charge i (Function.update s i b) := by
    have he : deleted i (Function.update s i b) = deleted i s := by
      unfold deleted
      rw [hdel]
    rw [← he, hcharge]
  have h := channelInfo_le_commonDeletion p (fun s => (hp s).1) deleted charge _ budget hc
  linarith only [h]

theorem properLearner_fixedPairing_information_le {n d : ℕ} {X H : Type*}
    [Nonempty H] [TraceOrder H] (hd : 0 < d) (hn : d ≤ n) (predict : H → X → Bool)
    (hvc : HasVCDimensionAtMost predict d) (z : Pool n X) :
    poolInformation hd hn predict z ≤ 19712 * d := by
  cases n with
  | zero => exact False.elim (Nat.not_succ_le_zero _ (hd.trans_le hn))
  | succ m => exact properLearner_fixedPairing_information_le_succ hd hn predict hvc z

/-- The same proper algorithm meets both rates on every deterministic paired pool and
every training sample. This statement uses an exact finite-channel information law. -/
theorem steinkeZakynthinou_fixedPairing {X H : Type*} [Nonempty H] [TraceOrder H]
    {n d : ℕ} (hd : 0 < d) (hn : d ≤ n) (predict : H → X → Bool)
    (hvc : HasVCDimensionAtMost predict d) :
    ∃ A : (Fin n → X × Bool) → PMF H,
      (∀ z : Pool n X, originalPoolInformation A z ≤ 19712 * d) ∧
      ∀ z, (∑' h : H, (A z h).toReal * empiricalError predict z h) ≤
        (⨅ h : H, empiricalError predict z h) + 583 * Real.sqrt ((d : ℝ) / n) := by
  refine ⟨properLearner hd hn predict, ?_, properLearner_empirical_le_iInf hd hn predict hvc⟩
  intro z
  rw [originalPoolInformation_eq_poolInformation]
  exact properLearner_fixedPairing_information_le hd hn predict hvc z

private theorem originalPoolInformation_constant {X H : Type*} {n : ℕ}
    (p : PMF H) (z : Pool n X) : originalPoolInformation (fun _ => p) z = 0 := by
  have hout : originalPoolOutput (fun _ => p) z = p := by
    rw [originalPoolOutput_eq_bind, PMF.bind_const]
  unfold originalPoolInformation
  calc
    _ = ∑' _ : SteinkeZakynthinou.Selector n × H, (0 : ℝ) := by
      apply tsum_congr
      rintro ⟨s,h⟩
      rw [originalPoolJoint_apply, originalPoolMarginalProduct_apply, hout]
      simp
    _ = 0 := tsum_zero

/-- Conjecture 4.18 of Steinke and Zakynthinou's framework paper. The information
bound is the distribution-free CMI of Definition 1.1, namely the bound on the
whole named output at every fixed paired supersample. The source allows all
positive sample sizes. When `n < d`, a constant proper output suffices. -/
theorem steinkeZakynthinou_framework_conjecture418 {X H : Type*} [Nonempty H]
    {n d : ℕ} (hd : 0 < d) (hn : 0 < n) (predict : H → X → Bool)
    (hvc : HasVCDimensionAtMost predict d) :
    ∃ A : (Fin n → X × Bool) → PMF H,
      (∀ z : Pool n X, originalPoolInformation A z ≤ 19712 * d) ∧
      ∀ z, (∑' h : H, (A z h).toReal * empiricalError predict z h) ≤
        (⨅ h : H, empiricalError predict z h) + 19712 * Real.sqrt ((d : ℝ) / n) := by
  by_cases hdn : d ≤ n
  · obtain ⟨A,hi,ha⟩ := steinkeZakynthinou_fixedPairing hd hdn predict hvc
    refine ⟨A,hi,fun z => (ha z).trans ?_⟩
    linarith only [Real.sqrt_nonneg ((d : ℝ) / n)]
  classical
  let h₀ : H := Classical.ofNonempty
  refine ⟨fun _ => PMF.pure h₀, ?_, ?_⟩
  · intro z
    rw [originalPoolInformation_constant]
    positivity
  · intro z
    have ho : (∑' h : H, ((PMF.pure h₀) h).toReal * empiricalError predict z h) =
        empiricalError predict z h₀ := by
      rw [tsum_eq_single h₀]
      · simp
      · intro h hh
        simp [PMF.pure_apply, hh]
    have hmin : 0 ≤ (⨅ h : H, empiricalError predict z h) := by
      apply le_ciInf
      intro h
      rw [empiricalError_eq_zeroOne]
      exact div_nonneg (Finset.sum_nonneg fun i _ => by split <;> norm_num) (Nat.cast_nonneg n)
    have hmax : empiricalError predict z h₀ ≤ 1 := by
      rw [empiricalError_eq_zeroOne, div_le_iff₀ (Nat.cast_pos.mpr hn), one_mul]
      calc
        _ ≤ ∑ _ : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => by split <;> norm_num
        _ = n := by simp
    have hratio : (1 : ℝ) ≤ (d : ℝ) / n := (le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr (by
      rw [one_mul]
      exact_mod_cast (Nat.le_of_lt (Nat.lt_of_not_ge hdn)))
    have hsqrt : 1 ≤ Real.sqrt ((d : ℝ) / n) := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hratio
    rw [ho]
    linarith only [hmin,hmax,hsqrt]

end AgnosticVC
end

/-! ## New for this port: bridge to the platform definitions -/

namespace AgnosticVC

/-- The platform's VC bound implies the source's. -/
theorem port_vc_bridge {X H : Type*} (predict : H → X → Bool) (d : ℕ)
    (h : Prove2MeSteinkeZakynthinouFixedPairing.VCBound predict d) :
    HasVCDimensionAtMost predict d := by
  classical
  intro S hS
  apply h S
  intro labels
  obtain ⟨g, hg⟩ := hS (S.filter (fun x => labels x = true)) (Finset.filter_subset _ _)
  refine ⟨g, fun x hx => ?_⟩
  have h1 := hg x hx
  rw [Finset.mem_filter] at h1
  cases hp : predict g x <;> cases hl : labels x <;> simp_all

/-- The two empirical errors agree. -/
theorem port_empiricalError_bridge {X H : Type*} {n : ℕ} (predict : H → X → Bool)
    (z : Fin n → X × Bool) (h : H) :
    Prove2MeSteinkeZakynthinouFixedPairing.empiricalError predict z h =
      AgnosticVC.empiricalError predict z h := by
  classical
  rw [AgnosticVC.empiricalError_eq_zeroOne, Prove2MeSteinkeZakynthinouFixedPairing.empiricalError]
  congr 1
  rw [Finset.card_filter]
  push_cast
  apply Finset.sum_congr rfl
  intro i _
  by_cases hp : predict h (z i).1 = (z i).2 <;> simp [hp]

/-- On a fixed pool, if the outputs live on the image of a finite alphabet, the platform's
information value is the finite channel information. -/
theorem port_information_eq_channelInfo {X H : Type*} {n : ℕ} {V : Type*} [Fintype V]
    (A : (Fin n → X × Bool) → PMF H) (Z : Prove2MeSteinkeZakynthinouFixedPairing.Pool n X)
    (rep : V ↪ H) (p : SteinkeZakynthinou.Selector n → V → ℝ) (hp : ∀ s v, 0 ≤ p s v)
    (hmass : ∀ (s : SteinkeZakynthinou.Selector n) v, (A (fun i => Z i (s i)) (rep v)).toReal = p s v)
    (hsupport : ∀ (s : SteinkeZakynthinou.Selector n) h, A (fun i => Z i (s i)) h ≠ 0 → ∃ v, rep v = h) :
    Prove2MeSteinkeZakynthinouFixedPairing.information A Z = SteinkeZakynthinou.channelInfo p := by
  classical
  have hcard : (Fintype.card (SteinkeZakynthinou.Selector n) : ℝ) = (2 : ℝ) ^ n := by
    simp [SteinkeZakynthinou.Selector]
  have hmarg (v : V) : Prove2MeSteinkeZakynthinouFixedPairing.marginal A Z (rep v) =
      SteinkeZakynthinou.Learner.selectorMean (fun t => p t v) := by
    unfold Prove2MeSteinkeZakynthinouFixedPairing.marginal SteinkeZakynthinou.Learner.selectorMean
    rw [hcard]
    congr 1
    exact Finset.sum_congr rfl fun t _ => hmass t v
  have hinner (s : SteinkeZakynthinou.Selector n) :
      (∑' h : H, (let q := (A (Prove2MeSteinkeZakynthinouFixedPairing.sample Z s) h).toReal
        q * Real.log (q / Prove2MeSteinkeZakynthinouFixedPairing.marginal A Z h))) =
      ∑ v, p s v * Real.log (p s v / SteinkeZakynthinou.Learner.selectorMean (fun t => p t v)) := by
    rw [tsum_eq_sum (s := Finset.univ.map rep)]
    · rw [Finset.sum_map]
      apply Finset.sum_congr rfl
      intro v _
      simp only
      rw [show Prove2MeSteinkeZakynthinouFixedPairing.sample Z s = fun i => Z i (s i) from rfl,
        hmass s v, hmarg v]
    · intro h hh
      have hz : A (fun i => Z i (s i)) h = 0 := by
        by_contra hne
        obtain ⟨v, rfl⟩ := hsupport s h hne
        exact hh (Finset.mem_map_of_mem rep (Finset.mem_univ v))
      simp only
      rw [show Prove2MeSteinkeZakynthinouFixedPairing.sample Z s = fun i => Z i (s i) from rfl, hz]
      simp
  unfold Prove2MeSteinkeZakynthinouFixedPairing.information
  rw [channelInfo_eq_log_ratio p hp]
  unfold SteinkeZakynthinou.Learner.selectorMean
  rw [hcard]
  congr 1
  exact Finset.sum_congr rfl fun s _ => (hinner s).trans
    (by simp only [SteinkeZakynthinou.Learner.selectorMean, hcard])

end AgnosticVC

open Prove2MeSteinkeZakynthinouFixedPairing

open scoped BigOperators

theorem solution {X H : Type*} [Nonempty H] (n d : ℕ) (hd : 1 ≤ d) (hn : d ≤ n)
    (predict : H → X → Bool) (hvc : VCBound predict d) :
    ∃ A : Sample n X → PMF H,
      (∀ Z : Pool n X, information A Z ≤ 19712*(d : ℝ)) ∧
      ∀ z : Sample n X,
        (∑' h : H, (A z h).toReal*empiricalError predict z h) ≤
        (⨅ h : H, empiricalError predict z h)+583*Real.sqrt ((d : ℝ)/n) := by
  have hd' : 0 < d := hd
  have hvc' := AgnosticVC.port_vc_bridge predict d hvc
  let _ : AgnosticVC.TraceOrder H := AgnosticVC.TraceOrder.standard H
  refine ⟨AgnosticVC.properLearner hd' hn predict, fun Z => ?_, fun z => ?_⟩
  · let z : AgnosticVC.Pool n X := fun i => Z i.1 i.2
    let x : Fin n × Bool → X := fun i => (z i).1
    let rep : AgnosticVC.TraceSpace predict x ↪ H :=
      ⟨AgnosticVC.canonicalRep predict x, AgnosticVC.canonicalRep_injective predict x⟩
    rw [AgnosticVC.port_information_eq_channelInfo (AgnosticVC.properLearner hd' hn predict) Z rep
      (AgnosticVC.outputChannel hd' hn predict z)
      (fun s v => (AgnosticVC.outputChannel_isLaw hd' hn predict z s).1 v)]
    · exact AgnosticVC.properLearner_fixedPairing_information_le hd' hn predict hvc' z
    · intro s v
      exact AgnosticVC.properLearner_mass hd' hn predict x (fun i => (i, s i))
        (fun i => (z (i, s i)).2) v
    · intro s h hs
      exact AgnosticVC.properLearner_supported hd' hn predict x (fun i => (i, s i))
        (fun i => (z (i, s i)).2) ((PMF.mem_support_iff _ _).mpr hs)
  · simp only [AgnosticVC.port_empiricalError_bridge]
    exact AgnosticVC.properLearner_empirical_le_iInf hd' hn predict hvc' z
