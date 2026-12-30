import Conjectures.AmenableNonElementaryGroup.Glue
import Mathlib.Topology.Algebra.RestrictedProduct.TopologicalSpace

/-!
# Restricted powers

`RP I K` is the restricted power `∏'_I (G, K)` of a pair `(G, K)`: the functions `I → G` with values
in `K` at all but finitely many points, where `K ^ I` is a compact open subgroup.  It is in the class
`𝒜` if `G` is (`ClassA.rp`).
-/

namespace AmenableNonElementaryGroup

open Topology Filter RestrictedProduct

universe u

/-- A subgroup `B` is in `𝒜` if it has a homomorphism to a group in `𝒜` whose kernel lies in a
closed subgroup `N ≤ B` in `𝒜`. -/
theorem ClassA.of_hom {P Q : Type u} [Group P] [TopologicalSpace P] [TDLCSC P] [Group Q]
    [TopologicalSpace Q] {B N : Subgroup P} (hB : IsClosed (B : Set P)) (hN : IsClosed (N : Set P))
    (f : B →* Q) (hf : Continuous f) (hs : Function.Surjective f)
    (hk : ∀ b : B, f b = 1 → (b : P) ∈ N) (hNA : ClassA N) (hQ : ClassA Q) : ClassA B := by
  have := hQ.tdlcsc
  have := TDLCSC.of_isClosed hB
  have hfc : IsClosed (f.ker : Set B) := isClosed_singleton.preimage hf
  have := TDLCSC.of_isClosed hfc
  let i : f.ker →* N := (B.subtype.comp f.ker.subtype).codRestrict N fun b => hk b b.2
  refine .of_extension f hf hs (hNA.of_isClosedEmbedding i ?_) hQ
  have h1 : IsClosedEmbedding fun b : f.ker => ((b : B) : P) :=
    hB.isClosedEmbedding_subtypeVal.comp hfc.isClosedEmbedding_subtypeVal
  exact IsClosedEmbedding.of_comp_iff (g := ((↑) : N → P)) hN.isClosedEmbedding_subtypeVal |>.1 h1

/-- A subgroup is closed if its intersection with an open subgroup is closed. -/
theorem isClosed_of_inter {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    {A O : Subgroup P} (hO : IsOpen (O : Set P)) (h : IsClosed (A ∩ O : Set P)) :
    IsClosed (A : Set P) := by
  refine isClosed_of_closure_subset fun x hx => ?_
  have hn : (fun y => y⁻¹ * x) ⁻¹' (O : Set P) ∈ 𝓝 x :=
    (hO.preimage (by fun_prop)).mem_nhds (by simp [O.one_mem])
  obtain ⟨a, haO, haA⟩ := mem_closure_iff_nhds.1 hx _ hn
  have h1 : a⁻¹ * x ∈ closure (A : Set P) :=
    A.topologicalClosure.mul_mem (subset_closure (A.inv_mem haA)) hx
  have h2 : a⁻¹ * x ∈ (A ∩ O : Set P) := by
    rw [← h.closure_eq]
    exact hO.closure_inter ⟨h1, haO⟩
  simpa using A.mul_mem haA h2.1

/-- If `B = K N` with a compact set `K` and a normal subgroup `N` of `B` in `𝒜`, then `B ∈ 𝒜`. -/
theorem ClassA.of_compact_mul {P : Type u} [Group P] [TopologicalSpace P] [TDLCSC P]
    {B N : Subgroup P} (hB : IsClosed (B : Set P)) (hN : IsClosed (N : Set P))
    (hn : ∀ b ∈ B, ∀ n ∈ N, b * n * b⁻¹ ∈ N) {K : Set P} (hK : IsCompact K) (hKB : K ⊆ B)
    (h : ∀ b ∈ B, ∃ k ∈ K, k⁻¹ * b ∈ N) (hNA : ClassA N) : ClassA B := by
  have := TDLCSC.of_isClosed hB
  have hNo : (N.subgroupOf B).Normal := ⟨fun n hx b => hn b b.2 n hx⟩
  have hNc : IsClosed (N.subgroupOf B : Set B) := hN.preimage continuous_subtype_val
  have := TDLCSC.of_isClosed hNc
  refine .of_compact_quotient hNc (hNA.of_isClosedEmbedding
    ((B.subtype.comp (N.subgroupOf B).subtype).codRestrict N fun b => b.2) ?_)
    (hB.isClosedEmbedding_subtypeVal.isCompact_preimage hK) fun b => ?_
  · exact IsClosedEmbedding.of_comp_iff (g := ((↑) : N → P)) hN.isClosedEmbedding_subtypeVal |>.1
      (hB.isClosedEmbedding_subtypeVal.comp hNc.isClosedEmbedding_subtypeVal)
  · obtain ⟨k, hk, hkN⟩ := h b b.2
    exact ⟨⟨k, hKB hk⟩, hk, hkN⟩

/-- A subgroup that is the directed union of open subgroups in `𝒜`. -/
theorem ClassA.of_directed_subgroups {P ι : Type u} [Group P] [TopologicalSpace P] [TDLCSC P]
    {B : Subgroup P} (hB : IsClosed (B : Set P)) (O : ι → Subgroup P)
    (hO : ∀ i, IsOpen (O i : Set P)) (hd : Directed (· ≤ ·) O) (hu : ∀ g ∈ B, ∃ i, g ∈ O i)
    (h : ∀ i, ClassA (O i)) : ClassA B := by
  have := TDLCSC.of_isClosed hB
  refine .of_directed (fun i => (O i).subgroupOf B) (fun i => (hO i).preimage continuous_subtype_val)
    (fun a b => ?_) (fun g => hu g g.2) fun i => ?_
  · obtain ⟨c, h1, h2⟩ := hd a b
    exact ⟨c, fun x hx => h1 hx, fun x hx => h2 hx⟩
  · have hc : IsClosed (O i : Set P) := Subgroup.isClosed_of_isOpen _ (hO i)
    have hc' : IsClosed ((O i).subgroupOf B : Set B) := hc.preimage continuous_subtype_val
    have := TDLCSC.of_isClosed hc'
    refine (h i).of_isClosedEmbedding
      ((B.subtype.comp ((O i).subgroupOf B).subtype).codRestrict (O i) fun b => b.2) ?_
    exact IsClosedEmbedding.of_comp_iff (g := ((↑) : O i → P)) hc.isClosedEmbedding_subtypeVal |>.1
      (hB.isClosedEmbedding_subtypeVal.comp hc'.isClosedEmbedding_subtypeVal)

variable {I : Type u} {G : Type u} [Group G]

/-- The restricted power `∏'_I (G, K)`. -/
abbrev RP (I : Type u) (K : Subgroup G) : Type u := Πʳ _ : I, [G, K]

namespace RP

variable {K : Subgroup G}

/-- The inclusion of `K ^ I`. -/
def incl (I : Type u) (K : Subgroup G) : (I → K) →* RP I K where
  toFun := structureMap _ _ _
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem incl_apply (x : I → K) (i : I) : incl I K x i = x i := rfl

/-- The element of the restricted power with entry `g` at `i` and entries 1 elsewhere. -/
def single [DecidableEq I] (K : Subgroup G) (i : I) : G →* RP I K where
  toFun g := ⟨Pi.mulSingle (M := fun _ => G) i g, by
    refine (Set.finite_singleton i).subset fun j hj => ?_
    by_contra h
    exact hj (by
      change Pi.mulSingle (M := fun _ => G) i g j ∈ K
      rw [Pi.mulSingle_eq_of_ne h]; exact K.one_mem)⟩
  map_one' := by ext j; exact congrFun (Pi.mulSingle_one (M := fun _ => G) i) j
  map_mul' g h := by ext j; exact congrFun (Pi.mulSingle_mul (f := fun _ => G) i g h) j

@[simp] theorem single_same [DecidableEq I] (i : I) (g : G) : single K i g i = g :=
  Pi.mulSingle_eq_same (M := fun _ => G) i g

theorem single_ne [DecidableEq I] {i j : I} (h : j ≠ i) (g : G) : single K i g j = 1 :=
  Pi.mulSingle_eq_of_ne (M := fun _ => G) h g

theorem incl_mulSingle [DecidableEq I] (i : I) (k : K) :
    incl I K (Pi.mulSingle (M := fun _ : I => K) i k) = single K i k := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [single_ne h, Pi.mulSingle_eq_of_ne h]

/-- The subgroup of elements with entries in `K` outside of `E`. -/
def level (K : Subgroup G) (E : Set I) : Subgroup (RP I K) where
  carrier := {x | ∀ i ∉ E, x i ∈ K}
  one_mem' _ _ := K.one_mem
  mul_mem' hx hy i hi := K.mul_mem (hx i hi) (hy i hi)
  inv_mem' hx i hi := K.inv_mem (hx i hi)

theorem level_empty : level K (∅ : Set I) = (incl I K).range := by
  ext x
  constructor
  · exact fun h => ⟨fun i => ⟨x i, h i id⟩, rfl⟩
  · rintro ⟨y, rfl⟩ i -
    exact (y i).2

/-- The restricted power is generated by `K ^ I` and the elements with one nontrivial entry. -/
theorem closure_eq_top [DecidableEq I] :
    Subgroup.closure (Set.range (incl I K) ∪ ⋃ i, Set.range (single K i)) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  have key : ∀ (E : Finset I) (x : RP I K), x ∈ level K (E : Set I) →
      x ∈ Subgroup.closure (Set.range (incl I K) ∪ ⋃ i, Set.range (single K i)) := by
    intro E
    induction E using Finset.induction_on with
    | empty =>
      intro x hx
      rw [Finset.coe_empty, level_empty] at hx
      exact Subgroup.subset_closure (.inl hx)
    | insert i E hi ih =>
      intro x hx
      have h1 : single K i (x i)⁻¹ * x ∈ level K (E : Set I) := by
        intro j hj
        rw [mul_apply]
        by_cases h : j = i
        · subst h; simp [K.one_mem]
        · rw [single_ne h, one_mul]
          exact hx j (by simpa [h] using hj)
      have h2 := Subgroup.mul_mem _ (Subgroup.subset_closure
        (.inr (Set.mem_iUnion.2 ⟨i, x i, rfl⟩))) (ih _ h1)
      rwa [← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul] at h2
  have hx : {i | x i ∉ K}.Finite := x.2
  exact key hx.toFinset x fun i hi => by simpa using hi

section Topology

variable [TopologicalSpace G]

theorem isOpenEmbedding_incl (hK : IsOpen (K : Set G)) : IsOpenEmbedding (incl I K) :=
  isOpenEmbedding_structureMap fun _ => hK

variable [TDLCSC G]

theorem tdlcsc [Countable I] (hK : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G)) :
    TDLCSC (RP I K) := by
  classical
  have : Fact (∀ _ : I, IsOpen (K : Set G)) := ⟨fun _ => hK⟩
  have : ∀ _ : I, CompactSpace K := fun _ => isCompact_iff_compactSpace.1 hKc
  have htd : TotallyDisconnectedSpace (RP I K) :=
    ⟨isTotallyDisconnected_of_image (f := ((↑) : RP I K → I → G)) continuous_coe.continuousOn
      DFunLike.coe_injective (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
  obtain ⟨D, hD, hDd⟩ := TopologicalSpace.exists_countable_dense G
  have hsc : SecondCountableTopology (RP I K) := by
    have : SecondCountableTopology K :=
      hK.isOpenEmbedding_subtypeVal.isEmbedding.secondCountableTopology
    refine secondCountable_of_generated (incl I K) (isOpenEmbedding_incl hK)
      (C := ⋃ i, single K i '' D) (Set.countable_iUnion fun i => hD.image _) ?_
    rw [eq_top_iff, ← closure_eq_top, Subgroup.closure_le]
    rintro x (hx | hx)
    · exact Subgroup.subset_closure (.inl hx)
    · obtain ⟨i, g, rfl⟩ := Set.mem_iUnion.1 hx
      have hn : (fun x => x⁻¹ * g) ⁻¹' (K : Set G) ∈ 𝓝 g :=
        (hK.preimage (by fun_prop)).mem_nhds (by simp [K.one_mem])
      obtain ⟨c, hc, hcD⟩ := mem_closure_iff_nhds.1 (hDd g) _ hn
      have h1 : single K i (c⁻¹ * g) ∈ Set.range (incl I K) := by
        refine ⟨fun j => ⟨single K i (c⁻¹ * g) j, ?_⟩, rfl⟩
        by_cases h : j = i
        · subst h; simpa using hc
        · rw [single_ne h]; exact K.one_mem
      have h2 : single K i c ∈ ⋃ i, single K i '' D := Set.mem_iUnion.2 ⟨i, c, hcD, rfl⟩
      have := Subgroup.mul_mem _ (Subgroup.subset_closure (Set.mem_union_right
        (Set.range (incl I K)) h2)) (Subgroup.subset_closure (Set.mem_union_left _ h1))
      rwa [← map_mul, mul_inv_cancel_left] at this
  exact { }

omit [TDLCSC G] in
theorem isOpen_level (hK : IsOpen (K : Set G)) (E : Set I) :
    IsOpen (level K E : Set (RP I K)) := by
  convert isOpen_forall_imp_mem (R := fun _ : I => G) (A := fun _ => (K : Set G)) (fun _ => hK)
    (p := fun i => i ∉ E) using 1
  rfl

theorem isClosedEmbedding_single [Countable I] [DecidableEq I] (hK : IsOpen (K : Set G))
    (hKc : IsCompact (K : Set G)) (i : I) : IsClosedEmbedding (single K i) := by
  have := tdlcsc (I := I) hK hKc
  refine isClosedEmbedding_of_compactOpen (single K i) (fun g h hgh => ?_) ?_
    (K := (incl I K).range) (by simpa using (isOpenEmbedding_incl hK).isOpen_range) ?_
  · simpa using congrArg (fun x : RP I K => x i) hgh
  · have h1 : ContinuousAt (single K i ∘ ((↑) : K → G)) 1 := by
      have : single K i ∘ ((↑) : K → G) = incl I K ∘ (fun k => Pi.mulSingle (M := fun _ : I => K) i k) := by
        exact funext fun k => (incl_mulSingle i k).symm
      rw [this]
      exact ((isOpenEmbedding_incl hK).continuous.comp (continuous_mulSingle i)).continuousAt
    exact (hK.isOpenEmbedding_subtypeVal.continuousAt_iff (x := (1 : K))).1 h1
  · convert hKc
    ext g
    constructor
    · rintro ⟨x, hx⟩
      have := congrArg (fun x : RP I K => x i) hx
      simp only [incl_apply, single_same] at this
      rw [← this]
      exact (x i).2
    · intro hg
      exact ⟨Pi.mulSingle i ⟨g, hg⟩, incl_mulSingle i ⟨g, hg⟩⟩

end Topology

end RP

/-- If `G ∈ 𝒜`, then `∏'_I (G, K) ∈ 𝒜`. -/
theorem ClassA.rp [TopologicalSpace G] [Countable I] {K : Subgroup G} (h : ClassA G) (hK : IsOpen (K : Set G))
    (hKc : IsCompact (K : Set G)) : ClassA (RP I K) := by
  classical
  have := h.tdlcsc
  have := RP.tdlcsc (I := I) hK hKc
  have hcl : ∀ E : Set I, IsClosed (RP.level K E : Set (RP I K)) := fun E =>
    Subgroup.isClosed_of_isOpen _ (RP.isOpen_level hK E)
  refine .of_directed (ι := Finset I) (fun E => RP.level K (E : Set I))
    (fun E => RP.isOpen_level hK _) (fun E F => ⟨E ∪ F, ?_, ?_⟩) (fun x => ?_) fun E => ?_
  · exact fun x hx i hi => hx i fun h => hi (by simp [show i ∈ E from h])
  · exact fun x hx i hi => hx i fun h => hi (by simp [show i ∈ F from h])
  · have hx : {i | x i ∉ K}.Finite := x.2
    exact ⟨hx.toFinset, fun i hi => by simpa using hi⟩
  · induction E using Finset.induction_on with
    | empty =>
      have := TDLCSC.of_isClosed (hcl ((∅ : Finset I) : Set I))
      have : CompactSpace (RP.level K ((∅ : Finset I) : Set I)) := by
        refine isCompact_iff_compactSpace.1 ?_
        rw [Finset.coe_empty, RP.level_empty, MonoidHom.coe_range]
        have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
        exact isCompact_range (RP.isOpenEmbedding_incl hK).continuous
      exact .of_compact
    | insert i E hi ih =>
      refine .of_hom (hcl _) (hcl E) ((evalMonoidHom (fun _ : I => G) i).comp
        (RP.level K ((insert i E : Finset I) : Set I)).subtype)
        ((continuous_eval i).comp continuous_subtype_val) (fun g => ?_) (fun x hx j hj => ?_) ih h
      · refine ⟨⟨RP.single K i g, fun j hj => ?_⟩, RP.single_same (K := K) i g⟩
        rw [RP.single_ne (by rintro rfl; simp at hj)]
        exact K.one_mem
      · by_cases h : j = i
        · subst h
          rw [show (x : RP I K) j = 1 from hx]
          exact K.one_mem
        · exact x.2 j (by simpa [h] using hj)

end AmenableNonElementaryGroup
