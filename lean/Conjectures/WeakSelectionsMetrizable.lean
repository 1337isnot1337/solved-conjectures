import Conjectures.WeakSelectionsMetrizable.Example
import Conjectures.WeakSelectionsMetrizable.Suborderable
import Conjectures.WeakSelectionsMetrizable.Selections

/-!
# Weakly orderable metrizable spaces that are not strongly zero-dimensional

This file formalizes `results/weak-selections-metrizable/PROOF.md`.

* `theorem_1` (in `Transversal.lean`): every nonempty metrizable space `X` has, for a discrete
  space `D`, a subspace `E` of `X × D^ℕ` with `dim E = dim X` and injective projection to `D^ℕ`.
* `theorem_2`: there is a zero-dimensional metrizable space `E` that is weakly orderable, has a
  continuous weak selection and satisfies `dim E > 0`.
* `question_15`, `question_14`, `question_16`: the negative answers to three questions of Gutev.
* `question_14_general`: a zero-dimensional weakly orderable Hausdorff space with the extension
  property of Question 14 is strongly zero-dimensional.
* `WeaklyOrderable.isCWS`: a zero-dimensional weakly orderable Hausdorff space is a CWS-space.
* `remark_1`, `remark_2`, `covDim_eq_zero_of_partitions`: Remarks 1 and 2.

No published theorem is assumed. The theorem on partitions (`Dimension.lean`), the dimension bound
for subspaces of products (`Upper.lean`), a space as in Roy's theorem (`Example.lean`) and the
theorem on suborderable spaces (`Suborderable.lean`) are proved in the submodules.
-/

open Set Topology

namespace WeakSelectionsMetrizable

universe u v

/-- Zero-dimensional `T₁` spaces are totally separated. -/
theorem ZeroDim.totallySeparatedSpace {X : Type u} [TopologicalSpace X] [T1Space X]
    (h : ZeroDim X) : TotallySeparatedSpace X := by
  refine totallySeparatedSpace_iff_exists_isClopen.2 fun x y hxy => ?_
  obtain ⟨C, h1, h2, h3⟩ := zeroDim_iff.1 h x {y}ᶜ isOpen_compl_singleton hxy
  exact ⟨C, h1, h2, fun hy => h3 hy rfl⟩

/-- A space with a continuous injective map to `D^ℕ`, `D` discrete, is weakly orderable. -/
theorem weaklyOrderable_of_injective {D : Type v} [TopologicalSpace D] [DiscreteTopology D]
    {E : Type u} [TopologicalSpace E] {g : E → ℕ → D} (hg : Continuous g)
    (hi : Function.Injective g) : WeaklyOrderable E := by
  obtain ⟨o⟩ := OpenOrder.nonempty_lex D
  exact (o.comap hg hi).weaklyOrderable

/-- **Remark 1.** For every nonempty zero-dimensional metrizable space `X` there is a nonempty
zero-dimensional weakly orderable metrizable space of the same covering dimension. -/
theorem remark_1 (X : Type u) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X] [Nonempty X]
    (hX : ZeroDim X) : ∃ (E : Type u) (_ : TopologicalSpace E),
      TopologicalSpace.MetrizableSpace E ∧ Nonempty E ∧ ZeroDim E ∧ WeaklyOrderable E ∧
        covDim E = covDim X := by
  obtain ⟨D, tD, dD, E, hne, hinj, hdim⟩ := theorem_1 X
  refine ⟨E, inferInstance, inferInstance, hne.to_subtype,
    hX.of_isInducing (D := D) IsInducing.subtypeVal, ?_, hdim⟩
  exact weaklyOrderable_of_injective (D := D) (g := fun e : E => e.1.2)
    (continuous_snd.comp continuous_subtype_val)
    fun a b h => Subtype.ext (hinj a.2 b.2 h)

/-- **Theorem 2.** There is a zero-dimensional metrizable space `E` that is weakly orderable and has
`dim E > 0`. In particular `E` has a continuous weak selection. -/
theorem theorem_2 : ∃ (E : Type) (_ : TopologicalSpace E),
    TopologicalSpace.MetrizableSpace E ∧ ZeroDim E ∧ WeaklyOrderable E ∧ 0 < covDim E ∧
      ∃ σ : TwoSets E → E, IsContWeakSelection σ := by
  obtain ⟨Y, tY, mY, nY, hY, hsep⟩ := exists_zeroDim_not_separated
  obtain ⟨E, tE, mE, -, hE, hw, hdim⟩ := remark_1 Y hY
  refine ⟨E, tE, mE, hE, hw, ?_, hw.exists_weakSelection⟩
  rw [hdim, pos_iff_ne_zero]
  exact fun h => hsep (covDim_eq_zero_iff_clopen.1 h)

/-- **Question 15** of Gutev has a negative answer: a zero-dimensional metrizable space with a
continuous weak selection need not be strongly zero-dimensional. -/
theorem question_15 : ¬ ∀ (X : Type) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X],
    ZeroDim X → (∃ σ : TwoSets X → X, IsContWeakSelection σ) → covDim X = 0 := by
  intro h
  obtain ⟨E, tE, mE, hE, -, hdim, hσ⟩ := theorem_2
  exact hdim.ne' (h E hE hσ)

/-- The extension property of Question 14: for every nonempty closed `Z ⊆ X`, each continuous weak
selection for `Z` extends to a continuous weak selection for `X`. -/
def ExtensionProperty (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ Z : Set X, Z.Nonempty → IsClosed Z → ∀ σ : TwoSets Z → Z, IsContWeakSelection σ →
    ∃ σ' : TwoSets X → X, IsContWeakSelection σ' ∧
      ∀ S : TwoSets Z, σ' ⟨Subtype.val '' S.1, image_mem_twoSets S⟩ = σ S

/-- A zero-dimensional weakly orderable Hausdorff space with the extension property of
Question 14 is strongly zero-dimensional. -/
theorem question_14_general {X : Type u} [TopologicalSpace X] [T2Space X] (hX : ZeroDim X)
    (hw : WeaklyOrderable X) (hext : ExtensionProperty X) : ClopenSeparated X := by
  obtain ⟨o⟩ := hw.nonempty_openOrder
  intro A B hA hB hAB
  by_cases hu : ∃ q, q ∉ A ∪ B
  swap
  · push Not at hu
    refine ⟨A, ⟨hA, ?_⟩, Subset.rfl, hAB⟩
    have : A = Bᶜ := by
      ext x
      exact ⟨fun h h' => hAB.le_bot ⟨h, h'⟩, fun h => (hu x).resolve_right h⟩
    rw [this]; exact hB.isOpen_compl
  obtain ⟨q, hq⟩ := hu
  have hqA : q ∉ A := fun h => hq (Or.inl h)
  have hqB : q ∉ B := fun h => hq (Or.inr h)
  let Z : Set X := A ∪ (B ∪ {q})
  have hZ : IsClosed Z := hA.union (hB.union isClosed_singleton)
  have hqZ : q ∈ Z := Or.inr (Or.inr rfl)
  -- in `Z` the pieces `A`, `{q}` and `B` are clopen
  let A' : Set Z := Subtype.val ⁻¹' A
  let N' : Set Z := Subtype.val ⁻¹' (A ∪ {q})
  have hA' : IsClopen A' := by
    refine ⟨hA.preimage continuous_subtype_val, ?_⟩
    have : A' = Subtype.val ⁻¹' (B ∪ {q})ᶜ := by
      ext ⟨z, hz⟩
      refine ⟨fun h => ?_, fun h => hz.resolve_right h⟩
      rintro (h' | h')
      exacts [hAB.le_bot ⟨h, h'⟩, hqA (mem_singleton_iff.1 h' ▸ h)]
    rw [this]
    exact (hB.union isClosed_singleton).isOpen_compl.preimage continuous_subtype_val
  have hN' : IsClopen N' := by
    refine ⟨(hA.union isClosed_singleton).preimage continuous_subtype_val, ?_⟩
    have : N' = Subtype.val ⁻¹' Bᶜ := by
      ext ⟨z, hz⟩
      constructor
      · rintro (h | h) h'
        exacts [hAB.le_bot ⟨h, h'⟩, hqB (mem_singleton_iff.1 h ▸ h')]
      · intro h
        rcases hz with h' | h' | h'
        exacts [Or.inl h', absurd h' h, Or.inr h']
    rw [this]
    exact hB.isOpen_compl.preimage continuous_subtype_val
  -- a weak selection for `Z` with `A < q < B`
  let oZ : OpenOrder Z :=
    ((o.comap continuous_subtype_val Subtype.val_injective).split hN').split hA'
  obtain ⟨σ, hσ, hσo⟩ := oZ.exists_weakSelection
  obtain ⟨σ', hσ', hσσ'⟩ := hext Z ⟨q, hqZ⟩ hZ σ hσ
  have hpair : ∀ x y : Z, σ' (pair x.1 y.1) = σ (pair x y) := by
    intro x y
    rw [← hσσ']
    exact congrArg σ' (Subtype.ext (image_pair _ _ _).symm)
  have hlt : ∀ x y : Z, oZ.r x y → SelLT σ' x.1 y.1 := by
    intro x y hxy
    obtain ⟨h1, h2⟩ := (hσo x y).2 hxy
    exact ⟨fun h => h1 (Subtype.ext h), by rw [hpair, h2]⟩
  have hAq : ∀ a ∈ A, SelLT σ' a q := fun a ha =>
    hlt ⟨a, Or.inl ha⟩ ⟨q, hqZ⟩ (Or.inl ⟨ha, hqA⟩)
  have hqB' : ∀ b ∈ B, SelLT σ' q b := fun b hb => by
    have hbA : b ∉ A := fun h => hAB.le_bot ⟨h, hb⟩
    refine hlt ⟨q, hqZ⟩ ⟨b, Or.inr (Or.inl hb)⟩ (Or.inr ⟨iff_of_false hqA hbA, Or.inl
      ⟨Or.inr rfl, ?_⟩⟩)
    rintro (h | h)
    exacts [hbA h, hqB (mem_singleton_iff.1 h ▸ hb)]
  -- the points below `q`, without a small clopen neighbourhood of `q`
  obtain ⟨V, hV, hqV, hVAB⟩ := zeroDim_iff.1 hX q (A ∪ B)ᶜ (hA.union hB).isOpen_compl hq
  refine ⟨{x | SelLT σ' x q} \ V, ⟨?_, (hσ'.isOpen_lt q).sdiff hV.isClosed⟩,
    fun a ha => ⟨hAq a ha, fun h => hVAB h (Or.inl ha)⟩, disjoint_left.2 fun b hb hbB => ?_⟩
  · have : {x | SelLT σ' x q} \ V = (V ∪ {x | SelLT σ' q x})ᶜ := by
      ext x
      constructor
      · rintro ⟨h1, h2⟩ (h3 | h3)
        · exact h2 h3
        · exact h1.1 (h1.2.symm.trans ((congrArg σ' (pair_comm x q)).trans h3.2))
      · intro h
        have hxV : x ∉ V := fun h' => h (Or.inl h')
        have hxq : x ≠ q := fun e => hxV (e ▸ hqV)
        refine ⟨⟨hxq, (hσ'.1 (pair x q)).resolve_right fun h' => h (Or.inr ⟨hxq.symm, ?_⟩)⟩, hxV⟩
        rw [pair_comm]
        exact h'
    rw [this]
    exact (hV.isOpen.union (hσ'.isOpen_gt q)).isClosed_compl
  · have h1 := hqB' b hbB
    exact h1.1 (h1.2.symm.trans ((congrArg σ' (pair_comm q b)).trans hb.1.2))

/-- **Question 14** of Gutev has a negative answer: there is a zero-dimensional metrizable space
with a continuous weak selection that does not have the extension property. -/
theorem question_14 : ¬ ∀ (X : Type) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X],
    ZeroDim X → (∃ σ : TwoSets X → X, IsContWeakSelection σ) → ExtensionProperty X := by
  intro h
  obtain ⟨E, tE, mE, hE, hw, hdim, hσ⟩ := theorem_2
  exact hdim.ne' (covDim_eq_zero_iff_clopen.2 (question_14_general hE hw (h E hE hσ)))

/-- The selection topology `T_σ`, generated by the sets `{x | x <_σ q}` and `{x | q <_σ x}`. -/
@[instance_reducible]
def selTopology {X : Type u} (σ : TwoSets X → X) : TopologicalSpace X :=
  .generateFrom {s | ∃ q, s = {x | SelLT σ x q} ∨ s = {x | SelLT σ q x}}

/-- `X` is a CWS-space: its topology is the supremum (the coarsest common refinement) of the
selection topologies of a family of continuous weak selections. In the order of
`TopologicalSpace X` in Mathlib, where finer topologies are smaller, this is an infimum. -/
def IsCWS (X : Type u) [t : TopologicalSpace X] : Prop :=
  ∃ 𝒮 : Set (TwoSets X → X), (∀ σ ∈ 𝒮, IsContWeakSelection σ) ∧ t = ⨅ σ ∈ 𝒮, selTopology σ

theorem isOpen_inter_of {X : Type u} (s : TopologicalSpace X) {A B : Set X} (hA : IsOpen[s] A)
    (hB : IsOpen[s] B) : IsOpen[s] (A ∩ B) := hA.inter hB

theorem isOpen_univ_of {X : Type u} (s : TopologicalSpace X) : IsOpen[s] (univ : Set X) :=
  isOpen_univ

/-- A zero-dimensional weakly orderable Hausdorff space is a CWS-space. -/
theorem WeaklyOrderable.isCWS {X : Type u} [t : TopologicalSpace X] [T2Space X] (hX : ZeroDim X)
    (hw : WeaklyOrderable X) : IsCWS X := by
  obtain ⟨o⟩ := hw.nonempty_openOrder
  refine ⟨{σ | IsContWeakSelection σ}, fun _ h => h, le_antisymm ?_ ?_⟩
  · refine le_iInf₂ fun σ hσ => le_generateFrom ?_
    rintro _ ⟨q, rfl | rfl⟩
    exacts [IsContWeakSelection.isOpen_lt hσ q, IsContWeakSelection.isOpen_gt hσ q]
  · -- two orders in which `C` comes first and which are reversed on the complement
    have key : ∀ C : Set X, IsClopen C → ∀ q ∉ C, ∃ σ₁ σ₂ : TwoSets X → X,
        IsContWeakSelection σ₁ ∧ IsContWeakSelection σ₂ ∧
          C = {x | SelLT σ₁ x q} ∩ {x | SelLT σ₂ x q} := by
      intro C hC q hq
      obtain ⟨σ₁, h1, h1'⟩ := (o.split hC).exists_weakSelection
      obtain ⟨σ₂, h2, h2'⟩ := (o.flip.split hC).exists_weakSelection
      refine ⟨σ₁, σ₂, h1, h2, ?_⟩
      ext x
      simp only [mem_inter_iff, mem_ofPred_eq, h1', h2']
      constructor
      · exact fun h => ⟨Or.inl ⟨h, hq⟩, Or.inl ⟨h, hq⟩⟩
      · rintro ⟨h | h, h' | h'⟩
        exacts [h.1, h.1, h'.1, (o.asymm h.2 h'.2).elim]
    have hs : ∀ σ : TwoSets X → X, IsContWeakSelection σ →
        ⨅ σ ∈ {σ : TwoSets X → X | IsContWeakSelection σ}, selTopology σ ≤ selTopology σ :=
      fun σ hσ => iInf₂_le σ hσ
    refine le_of_le_of_eq (le_generateFrom fun C hC => ?_) hX.eq_generateFrom.symm
    by_cases hu : ∃ q, q ∉ C
    · obtain ⟨q, hq⟩ := hu
      obtain ⟨σ₁, σ₂, h1, h2, e⟩ := key C hC q hq
      rw [e]
      exact isOpen_inter_of _
        (hs σ₁ h1 _ (TopologicalSpace.isOpen_generateFrom_of_mem ⟨q, Or.inl rfl⟩))
        (hs σ₂ h2 _ (TopologicalSpace.isOpen_generateFrom_of_mem ⟨q, Or.inl rfl⟩))
    · push Not at hu
      rw [eq_univ_of_forall hu]
      exact isOpen_univ_of _

/-- **Question 16** of Gutev has a negative answer: a metrizable CWS-space need not be
suborderable. The example is also zero-dimensional and weakly orderable. -/
theorem question_16_example : ∃ (E : Type) (_ : TopologicalSpace E),
    TopologicalSpace.MetrizableSpace E ∧ ZeroDim E ∧ WeaklyOrderable E ∧ IsCWS E ∧
      ¬ Suborderable.{0, v} E := by
  obtain ⟨E, tE, mE, hE, hw, hdim, -⟩ := theorem_2
  have := hE.totallySeparatedSpace
  exact ⟨E, tE, mE, hE, hw, hw.isCWS hE, fun h => hdim.ne' h.covDim_eq_zero⟩

/-- **Question 16** of Gutev as a universal statement is false: not every metrizable CWS-space is
suborderable. -/
theorem question_16 : ¬ ∀ (X : Type) [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X],
    IsCWS X → Suborderable.{0, v} X := by
  intro h
  obtain ⟨E, tE, mE, -, -, hc, hs⟩ := question_16_example.{v}
  exact hs (h E hc)

/-- **Remark 2.** There is a metrizable space with a base of clopen sets and with a sequence of
clopen partitions that separates its points, which is not strongly zero-dimensional. The
partitions are the fibres of the continuous maps `p k` to discrete spaces. (By
`covDim_eq_zero_of_partitions` the members of such partitions cannot form a base.) -/
theorem remark_2 : ∃ (E : Type) (_ : TopologicalSpace E) (D : Type) (_ : TopologicalSpace D)
    (p : ℕ → E → D), TopologicalSpace.MetrizableSpace E ∧ DiscreteTopology D ∧ ZeroDim E ∧
      (∀ k, Continuous (p k)) ∧ (∀ x y, x ≠ y → ∃ k, p k x ≠ p k y) ∧ 0 < covDim E := by
  obtain ⟨Y, tY, mY, nY, hY, hsep⟩ := exists_zeroDim_not_separated
  obtain ⟨D, tD, dD, E, -, hinj, hdim⟩ := theorem_1 Y
  refine ⟨E, inferInstance, D, tD, fun k e => e.1.2 k, inferInstance, dD,
    hY.of_isInducing (D := D) IsInducing.subtypeVal,
    fun k => (continuous_apply k).comp (continuous_snd.comp continuous_subtype_val), ?_, ?_⟩
  · intro x y hxy
    by_contra hn
    push Not at hn
    exact hxy (Subtype.ext (hinj x.2 y.2 (funext hn)))
  · rw [hdim, pos_iff_ne_zero]
    exact fun h => hsep (covDim_eq_zero_iff_clopen.1 h)

/-- A `T₁` space of positive covering dimension is infinite, so the examples below
satisfy the standing convention of Gutev's survey that all spaces are infinite. -/
theorem infinite_of_covDim_pos {X : Type u} [TopologicalSpace X] [T1Space X]
    (h : 0 < covDim X) : Infinite X := by
  by_contra hn
  have : Finite X := not_infinite_iff_finite.1 hn
  have : DiscreteTopology X := inferInstance
  exact h.ne' (covDim_eq_zero_iff_clopen.2 fun A B _ _ hAB =>
    ⟨A, isClopen_discrete A, Subset.rfl, hAB⟩)

/-- One space `E` answers Questions 14, 15 and 16 simultaneously. It is infinite, as the survey
assumes for all spaces. -/
theorem single_example : ∃ (E : Type) (_ : TopologicalSpace E),
    TopologicalSpace.MetrizableSpace E ∧ Infinite E ∧ ZeroDim E ∧ WeaklyOrderable E ∧
      (∃ σ : TwoSets E → E, IsContWeakSelection σ) ∧ 0 < covDim E ∧ ¬ ExtensionProperty E ∧
      IsCWS E ∧ ¬ Suborderable.{0, v} E := by
  obtain ⟨E, tE, mE, hE, hw, hdim, hσ⟩ := theorem_2
  have := hE.totallySeparatedSpace
  exact ⟨E, tE, mE, infinite_of_covDim_pos hdim, hE, hw, hσ, hdim,
    fun h => hdim.ne' (covDim_eq_zero_iff_clopen.2 (question_14_general hE hw h)),
    hw.isCWS hE, fun h => hdim.ne' h.covDim_eq_zero⟩

end WeakSelectionsMetrizable
