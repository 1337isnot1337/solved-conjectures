import Conjectures.WeaklyDisjointOperators.Ansari
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Metrizable.CompletelyMetrizable
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Return sets, families and weak disjointness of operators

The definitions of Li, Liao and Ruan (arXiv:2512.08519v2, Section 2 and Definition 3.13), and the
standard facts used in the answers to their Questions 3.16 and 4.9: the Birkhoff transitivity
theorem, the sufficiency part of the Blow up/Collapse criterion, and the filter property of the
return sets of a weakly mixing operator.
-/

open Set Topology

namespace WeaklyDisjointOperators

/-- `X` is an infinite-dimensional separable Fréchet space over `𝕜 = ℝ` or `ℂ`: a complete,
metrizable (Hausdorff and first countable), locally convex topological vector space. Local convexity
refers to the real vector space structure of `X`. The uniform structure of a commutative topological
group is determined by its topology, so it is no additional datum. -/
class SeparableFrechetSpace (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X]
    [UniformSpace X] : Prop where
  isUniformAddGroup : IsUniformAddGroup X
  continuousSMul : ContinuousSMul 𝕜 X
  t2Space : T2Space X
  firstCountableTopology : FirstCountableTopology X
  completeSpace : CompleteSpace X
  locallyConvexSpace : @LocallyConvexSpace ℝ X _ _ _ (Module.compHom X (algebraMap ℝ 𝕜)) _
  separableSpace : TopologicalSpace.SeparableSpace X
  infiniteDimensional : ¬ FiniteDimensional 𝕜 X

section Definitions

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]

/-- The return set `N_T(U, V) = {n ∈ ℕ₀ : Tⁿ U ∩ V ≠ ∅}`. -/
def returnSet (T : X →L[𝕜] X) (U V : Set X) : Set ℕ := {n | ((T ^ n) '' U ∩ V).Nonempty}

/-- An operator is hypercyclic if some vector has a dense orbit. -/
def Hypercyclic (T : X →L[𝕜] X) : Prop := ∃ x, Dense (range fun n : ℕ => (T ^ n) x)

/-- `T` is `𝓕`-transitive if all return sets of non-empty open sets belong to `𝓕`. -/
def FTransitive (𝓕 : Set (Set ℕ)) (T : X →L[𝕜] X) : Prop :=
  ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty → returnSet T U V ∈ 𝓕

/-- Two operators are weakly disjoint if their direct sum is hypercyclic. -/
def WeaklyDisjoint {Y : Type*} [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y]
    (T : X →L[𝕜] X) (S : Y →L[𝕜] Y) : Prop := Hypercyclic (T.prodMap S)

end Definitions

/-- An operator is mildly mixing if it is weakly disjoint from every hypercyclic operator (on an
infinite-dimensional separable Fréchet space over the same field). -/
def MildlyMixing.{v, w, u} {𝕜 : Type w} [RCLike 𝕜] {X : Type u} [AddCommGroup X] [Module 𝕜 X]
    [TopologicalSpace X] (T : X →L[𝕜] X) : Prop :=
  ∀ (Y : Type v) [AddCommGroup Y] [Module 𝕜 Y] [UniformSpace Y] [SeparableFrechetSpace 𝕜 Y]
    (S : Y →L[𝕜] Y), Hypercyclic S → WeaklyDisjoint T S

/-- A (Furstenberg) family: a non-empty, upward closed collection of subsets of `ℕ₀` that does not
contain the empty set. -/
structure IsFamily (𝓕 : Set (Set ℕ)) : Prop where
  nonempty : 𝓕.Nonempty
  empty_notMem : ∅ ∉ 𝓕
  mono : ∀ A ∈ 𝓕, ∀ B, A ⊆ B → B ∈ 𝓕

/-- The dual `𝓕*`: all sets that meet every member of `𝓕`. -/
def dual (𝓕 : Set (Set ℕ)) : Set (Set ℕ) := {A | ∀ B ∈ 𝓕, (A ∩ B).Nonempty}

/-- The set `(F + i) ∩ ℕ₀` for an integer `i`. -/
def shift (F : Set ℕ) (i : ℤ) : Set ℕ := {n | ∃ m ∈ F, (n : ℤ) = m + i}

/-- `𝓕` is shift-invariant if `(F + i) ∩ ℕ₀ ∈ 𝓕` for all `F ∈ 𝓕` and `i ∈ ℤ`. -/
def ShiftInvariant (𝓕 : Set (Set ℕ)) : Prop := ∀ F ∈ 𝓕, ∀ i : ℤ, shift F i ∈ 𝓕

/-- An IP-set contains all sums over non-empty finite sets of distinct indices of some sequence in
`ℕ₀` with infinitely many non-zero terms. -/
def IsIPSet (A : Set ℕ) : Prop :=
  ∃ x : ℕ → ℕ, {i | x i ≠ 0}.Infinite ∧ ∀ s : Finset ℕ, s.Nonempty → ∑ i ∈ s, x i ∈ A

/-- The set `(F - F) ∩ ℕ₀`, where `F - F = {m - n : m ≠ n ∈ F}`. -/
def differences (F : Set ℕ) : Set ℕ := {k | ∃ m ∈ F, ∃ n ∈ F, m ≠ n ∧ (k : ℤ) = m - n}

/-- `Δ_ip`: the sets `(F - F) ∩ ℕ₀` with `F` an IP-set. -/
def DeltaIP : Set (Set ℕ) := {A | ∃ F, IsIPSet F ∧ A = differences F}

section Dynamics

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [AddCommGroup X] [Module 𝕜 X] [TopologicalSpace X]

theorem mem_returnSet {T : X →L[𝕜] X} {U V : Set X} {n : ℕ} :
    n ∈ returnSet T U V ↔ ∃ x ∈ U, (T ^ n) x ∈ V := by
  simp only [returnSet, mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, hV⟩
    exact ⟨x, hx, hV⟩
  · rintro ⟨x, hx, hV⟩
    exact ⟨_, ⟨x, hx, rfl⟩, hV⟩

theorem returnSet_mono {T : X →L[𝕜] X} {U U' V V' : Set X} (hU : U ⊆ U') (hV : V ⊆ V') :
    returnSet T U V ⊆ returnSet T U' V' := by
  intro n hn
  obtain ⟨x, hx, h⟩ := mem_returnSet.1 hn
  exact mem_returnSet.2 ⟨x, hU hx, hV h⟩

/-- Birkhoff's transitivity theorem, first half: transitivity gives a dense orbit. -/
theorem hypercyclic_of_returnSet_nonempty [BaireSpace X] [SecondCountableTopology X] [Nonempty X]
    (T : X →L[𝕜] X)
    (h : ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
      (returnSet T U V).Nonempty) : Hypercyclic T := by
  let B := TopologicalSpace.countableBasis X
  have hB := TopologicalSpace.isBasis_countableBasis X
  have hd : Dense (⋂ V : B, ⋃ n : ℕ, (T ^ n) ⁻¹' (V : Set X)) := by
    refine dense_iInter_of_isOpen (fun V => isOpen_iUnion fun n =>
      (hB.isOpen V.2).preimage (T ^ n).continuous) fun V => ?_
    rw [dense_iff_inter_open]
    intro U hU hUne
    obtain ⟨n, hn⟩ := h U V hU hUne (hB.isOpen V.2) (TopologicalSpace.nonempty_of_mem_countableBasis V.2)
    obtain ⟨x, hx, hV⟩ := mem_returnSet.1 hn
    exact ⟨x, hx, mem_iUnion.2 ⟨n, hV⟩⟩
  obtain ⟨x, hx⟩ := hd.nonempty
  refine ⟨x, hB.dense_iff.2 fun V hV _ => ?_⟩
  obtain ⟨n, hn⟩ := mem_iUnion.1 (mem_iInter.1 hx ⟨V, hV⟩)
  exact ⟨_, hn, n, rfl⟩

/-- Birkhoff's transitivity theorem, second half: a dense orbit gives transitivity. -/
theorem returnSet_nonempty_of_hypercyclic [IsTopologicalAddGroup X] [ContinuousSMul 𝕜 X] [T2Space X]
    [Nontrivial X] {T : X →L[𝕜] X} (hT : Hypercyclic T) {U V : Set X} (hU : IsOpen U)
    (hUne : U.Nonempty) (hV : IsOpen V) (hVne : V.Nonempty) : (returnSet T U V).Nonempty := by
  obtain ⟨x, hx⟩ := hT
  have : ∀ z : X, (𝓝[≠] z).NeBot := fun z => Module.punctured_nhds_neBot 𝕜 X z
  obtain ⟨_, haU, a, rfl⟩ := hx.inter_open_nonempty U hU hUne
  have hd := hx.sdiff_finite ((finite_lt_nat a).image fun n : ℕ => (T ^ n) x)
  obtain ⟨_, hnV, ⟨n, rfl⟩, hn⟩ := hd.inter_open_nonempty V hV hVne
  have han : a ≤ n := by
    by_contra hlt
    exact hn ⟨n, not_le.1 hlt, rfl⟩
  refine ⟨n - a, mem_returnSet.2 ⟨_, haU, ?_⟩⟩
  rw [← mul_apply_eq_comp, ← pow_add, Nat.sub_add_cancel han]
  exact hnV

theorem returnSet_prodMap {Y : Type*} [AddCommGroup Y] [Module 𝕜 Y] [TopologicalSpace Y]
    (T : X →L[𝕜] X) (S : Y →L[𝕜] Y) (U V : Set X) (U' V' : Set Y) :
    returnSet (T.prodMap S) (U ×ˢ U') (V ×ˢ V') = returnSet T U V ∩ returnSet S U' V' := by
  have hpow : ∀ (n : ℕ) (z : X × Y), ((T.prodMap S) ^ n) z = ((T ^ n) z.1, (S ^ n) z.2) := by
    intro n
    induction n with
    | zero => intro z; simp
    | succ n ih => intro z; rw [pow_succ, mul_apply_eq_comp, ih]; simp only [pow_succ]; rfl
  ext n
  simp only [mem_inter_iff, mem_returnSet, hpow, mem_prod, Prod.exists]
  constructor
  · rintro ⟨x, y, ⟨hx, hy⟩, hx', hy'⟩
    exact ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩
  · rintro ⟨⟨x, hx, hx'⟩, y, hy, hy'⟩
    exact ⟨x, y, ⟨hx, hy⟩, hx', hy'⟩

end Dynamics

namespace SeparableFrechetSpace

variable (𝕜 X : Type*) [RCLike 𝕜] [AddCommGroup X] [Module 𝕜 X] [UniformSpace X]
  [h : SeparableFrechetSpace 𝕜 X]
include h

theorem nontrivial : Nontrivial X := by
  by_contra hn
  rw [not_nontrivial_iff_subsingleton] at hn
  exact h.infiniteDimensional inferInstance

theorem isCompletelyPseudoMetrizableSpace :
    TopologicalSpace.IsCompletelyPseudoMetrizableSpace X := by
  have := h.isUniformAddGroup
  have := h.firstCountableTopology
  have := h.completeSpace
  have : (uniformity X).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  infer_instance

theorem secondCountableTopology : SecondCountableTopology X := by
  have := h.isUniformAddGroup
  have := h.firstCountableTopology
  have := h.separableSpace
  have : (uniformity X).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  exact UniformSpace.secondCountable_of_separable X

end SeparableFrechetSpace

section Frechet

variable {𝕜 : Type*} [RCLike 𝕜]
  {X : Type*} [AddCommGroup X] [Module 𝕜 X] [UniformSpace X] [hX : SeparableFrechetSpace 𝕜 X]
  {Y : Type*} [AddCommGroup Y] [Module 𝕜 Y] [UniformSpace Y] [hY : SeparableFrechetSpace 𝕜 Y]

/-- Birkhoff's transitivity theorem on an infinite-dimensional separable Fréchet space. -/
theorem hypercyclic_iff (T : X →L[𝕜] X) : Hypercyclic T ↔
    ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty → (returnSet T U V).Nonempty := by
  have := hX.isUniformAddGroup
  have := hX.continuousSMul
  have := hX.t2Space
  have := SeparableFrechetSpace.nontrivial 𝕜 X
  have := SeparableFrechetSpace.isCompletelyPseudoMetrizableSpace 𝕜 X
  have := SeparableFrechetSpace.secondCountableTopology 𝕜 X
  exact ⟨fun h U V hU hU' hV hV' => returnSet_nonempty_of_hypercyclic h hU hU' hV hV',
    hypercyclic_of_returnSet_nonempty T⟩

/-- Weak disjointness in terms of return sets. -/
theorem weaklyDisjoint_iff (T : X →L[𝕜] X) (S : Y →L[𝕜] Y) : WeaklyDisjoint T S ↔
    ∀ (U V : Set X) (U' V' : Set Y), IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
      IsOpen U' → U'.Nonempty → IsOpen V' → V'.Nonempty →
      (returnSet T U V ∩ returnSet S U' V').Nonempty := by
  have := hX.isUniformAddGroup
  have := hX.continuousSMul
  have := hX.t2Space
  have := SeparableFrechetSpace.nontrivial 𝕜 X
  have := SeparableFrechetSpace.isCompletelyPseudoMetrizableSpace 𝕜 X
  have := SeparableFrechetSpace.secondCountableTopology 𝕜 X
  have := hY.isUniformAddGroup
  have := hY.continuousSMul
  have := hY.t2Space
  have := SeparableFrechetSpace.isCompletelyPseudoMetrizableSpace 𝕜 Y
  have := SeparableFrechetSpace.secondCountableTopology 𝕜 Y
  constructor
  · intro h U V U' V' hU hUn hV hVn hU' hUn' hV' hVn'
    rw [← returnSet_prodMap]
    exact returnSet_nonempty_of_hypercyclic h (hU.prod hU') (hUn.prod hUn') (hV.prod hV')
      (hVn.prod hVn')
  · intro h
    refine hypercyclic_of_returnSet_nonempty _ ?_
    rintro A B hA ⟨⟨a, a'⟩, ha⟩ hB ⟨⟨b, b'⟩, hb⟩
    obtain ⟨U, U', hU, hU', haU, haU', hsA⟩ := isOpen_prod_iff.1 hA a a' ha
    obtain ⟨V, V', hV, hV', hbV, hbV', hsB⟩ := isOpen_prod_iff.1 hB b b' hb
    have := h U V U' V' hU ⟨a, haU⟩ hV ⟨b, hbV⟩ hU' ⟨a', haU'⟩ hV' ⟨b', hbV'⟩
    rw [← returnSet_prodMap] at this
    exact this.mono (returnSet_mono hsA hsB)

/-- All powers of a hypercyclic operator have dense range. -/
theorem exists_pow_mem {T : X →L[𝕜] X} (hT : Hypercyclic T) (m : ℕ) {V : Set X} (hV : IsOpen V)
    (hVne : V.Nonempty) : ((T ^ m) ⁻¹' V).Nonempty := by
  have := hX.isUniformAddGroup
  have := hX.continuousSMul
  obtain ⟨x, hx⟩ := hT
  obtain ⟨_, h, y, rfl⟩ := (denseRange_pow T hx m).inter_open_nonempty V hV hVne
  exact ⟨y, h⟩

/-- **Blow up/Collapse criterion** (sufficiency): if `N_T(U, W)` and `N_T(W, V)` always meet for
non-empty open `U, V` and open neighbourhoods `W` of `0`, then `T ⊕ T` is hypercyclic. -/
theorem weaklyMixing_of_blowup_collapse (T : X →L[𝕜] X)
    (h : ∀ U V W : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty → IsOpen W → 0 ∈ W →
      (returnSet T U W ∩ returnSet T W V).Nonempty) : WeaklyDisjoint T T := by
  have := hX.isUniformAddGroup
  have splitting : ∀ {U : Set X}, IsOpen U → U.Nonempty → ∃ U' W : Set X, IsOpen U' ∧ U'.Nonempty ∧
      IsOpen W ∧ (0 : X) ∈ W ∧ ∀ u ∈ U', ∀ w ∈ W, u + w ∈ U := by
    rintro U hU ⟨u, hu⟩
    have hc : IsOpen ((fun z : X × X => z.1 + z.2) ⁻¹' U) := hU.preimage continuous_add
    obtain ⟨U', W, hU', hW, h1, h2, h3⟩ := isOpen_prod_iff.1 hc u 0 (by simpa using hu)
    exact ⟨U', W, hU', ⟨u, h1⟩, hW, h2, fun a ha b hb => h3 (mk_mem_prod ha hb)⟩
  -- transitivity
  have htrans : ∀ U V : Set X, IsOpen U → U.Nonempty → IsOpen V → V.Nonempty →
      (returnSet T U V).Nonempty := by
    intro U V hU hUn hV hVn
    obtain ⟨U', W, hU', hUn', hW, h0, hs⟩ := splitting hU hUn
    obtain ⟨V', W', hV', hVn', hW', h0', hs'⟩ := splitting hV hVn
    obtain ⟨n, h1, h2⟩ := h U' V' (W ∩ W') hU' hUn' hV' hVn' (hW.inter hW') ⟨h0, h0'⟩
    obtain ⟨u, hu, hu'⟩ := mem_returnSet.1 h1
    obtain ⟨w, hw, hw'⟩ := mem_returnSet.1 h2
    refine ⟨n, mem_returnSet.2 ⟨u + w, hs u hu w hw.1, ?_⟩⟩
    rw [map_add, add_comm]
    exact hs' _ hw' _ hu'.2
  have hcomm : ∀ (a b : ℕ) (z : X), (T ^ a) ((T ^ b) z) = (T ^ b) ((T ^ a) z) := by
    intro a b z
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← pow_add, ← pow_add, add_comm]
  -- the case of equal first sets
  have hsame : ∀ U V₁ V₂ : Set X, IsOpen U → U.Nonempty → IsOpen V₁ → V₁.Nonempty → IsOpen V₂ →
      V₂.Nonempty → (returnSet T U V₁ ∩ returnSet T U V₂).Nonempty := by
    intro U V₁ V₂ hU hUn hV₁ hVn₁ hV₂ hVn₂
    obtain ⟨U', W, hU', hUn', hW, h0, hs⟩ := splitting hU hUn
    obtain ⟨V₁', W₁, hV₁', hVn₁', hW₁, h0₁, hs₁⟩ := splitting hV₁ hVn₁
    obtain ⟨V₂', W₂, hV₂', hVn₂', hW₂, h0₂, hs₂⟩ := splitting hV₂ hVn₂
    obtain ⟨m, hm⟩ := htrans V₁' V₂' hV₁' hVn₁' hV₂' hVn₂'
    obtain ⟨v, hv, hv'⟩ := mem_returnSet.1 hm
    have hWW := (hW.inter hW₁).inter hW₂
    obtain ⟨n, h1, h2⟩ := h U' (V₁' ∩ (T ^ m) ⁻¹' V₂')
      ((W ∩ W₁ ∩ W₂) ∩ (T ^ m) ⁻¹' (W ∩ W₁ ∩ W₂)) hU' hUn'
      (hV₁'.inter (hV₂'.preimage (T ^ m).continuous)) ⟨v, hv, hv'⟩
      (hWW.inter (hWW.preimage (T ^ m).continuous))
      ⟨⟨⟨h0, h0₁⟩, h0₂⟩, by simpa only [mem_preimage, map_zero] using ⟨⟨h0, h0₁⟩, h0₂⟩⟩
    obtain ⟨u, hu, hu'⟩ := mem_returnSet.1 h1
    obtain ⟨w, hw, hw'⟩ := mem_returnSet.1 h2
    refine ⟨n, mem_returnSet.2 ⟨u + w, hs u hu w hw.1.1.1, ?_⟩,
      mem_returnSet.2 ⟨u + (T ^ m) w, hs u hu _ hw.2.1.1, ?_⟩⟩
    · rw [map_add, add_comm]
      exact hs₁ _ hw'.1 _ hu'.1.1.2
    · rw [map_add, add_comm, hcomm]
      exact hs₂ _ hw'.2 _ hu'.1.2
  rw [weaklyDisjoint_iff]
  intro U V U' V' hU hUn hV hVn hU' hUn' hV' hVn'
  have hT := (hypercyclic_iff T).2 htrans
  obtain ⟨k, hk⟩ := htrans U U' hU hUn hU' hUn'
  obtain ⟨u, hu, hu'⟩ := mem_returnSet.1 hk
  obtain ⟨n, h1, h2⟩ := hsame (U ∩ (T ^ k) ⁻¹' U') V ((T ^ k) ⁻¹' V')
    (hU.inter (hU'.preimage (T ^ k).continuous)) ⟨u, hu, hu'⟩ hV hVn
    (hV'.preimage (T ^ k).continuous) (exists_pow_mem hT k hV' hVn')
  refine ⟨n, returnSet_mono inter_subset_left Subset.rfl h1, ?_⟩
  obtain ⟨z, hz, hz'⟩ := mem_returnSet.1 h2
  exact mem_returnSet.2 ⟨_, hz.2, by rw [hcomm]; exact hz'⟩

/-- For a weakly mixing operator the return sets are a filter base. -/
theorem exists_returnSet_subset_inter {T : X →L[𝕜] X} (hT : WeaklyDisjoint T T) {U V U' V' : Set X}
    (hU : IsOpen U) (hUn : U.Nonempty) (hV : IsOpen V) (hVn : V.Nonempty)
    (hU' : IsOpen U') (hUn' : U'.Nonempty) (hV' : IsOpen V') (hVn' : V'.Nonempty) :
    ∃ A B : Set X, IsOpen A ∧ A.Nonempty ∧ IsOpen B ∧ B.Nonempty ∧
      returnSet T A B ⊆ returnSet T U V ∩ returnSet T U' V' := by
  obtain ⟨k, h1, h2⟩ := (weaklyDisjoint_iff T T).1 hT U U' V V' hU hUn hU' hUn' hV hVn hV' hVn'
  obtain ⟨u, hu, hu'⟩ := mem_returnSet.1 h1
  obtain ⟨v, hv, hv'⟩ := mem_returnSet.1 h2
  refine ⟨U ∩ (T ^ k) ⁻¹' U', V ∩ (T ^ k) ⁻¹' V', hU.inter (hU'.preimage (T ^ k).continuous),
    ⟨u, hu, hu'⟩, hV.inter (hV'.preimage (T ^ k).continuous), ⟨v, hv, hv'⟩, fun n hn => ?_⟩
  obtain ⟨z, hz, hz'⟩ := mem_returnSet.1 hn
  refine ⟨mem_returnSet.2 ⟨z, hz.1, hz'.1⟩, mem_returnSet.2 ⟨_, hz.2, ?_⟩⟩
  rw [← mul_apply_eq_comp, ← pow_add, add_comm, pow_add]
  exact hz'.2

end Frechet

end WeaklyDisjointOperators
