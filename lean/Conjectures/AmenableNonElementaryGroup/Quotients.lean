import Conjectures.AmenableNonElementaryGroup.DenseNormal
import Conjectures.AmenableNonElementaryGroup.LinearGroups
import Conjectures.AmenableNonElementaryGroup.PeterWeyl
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Groups whose totally disconnected quotients are elementary

A topological group `B` is `Good` if all t.d.l.c.s.c. groups that are continuous homomorphic images of `B`
are elementary.

* `Good.of_extension`: a σ-compact locally compact group `B` with a closed normal subgroup `K` is good if `K`
  and `B/K` are good.
* `good_of_injective_compact`: a σ-compact locally compact group with an injective continuous homomorphism to
  a compact Hausdorff group is good.
-/

namespace AmenableNonElementaryGroup

open Topology Filter Pointwise

universe u

/-- All t.d.l.c.s.c. groups that are continuous homomorphic images of `B` are elementary. -/
def Good (B : Type u) [Group B] [TopologicalSpace B] : Prop :=
  ∀ (J : Type u) [Group J] [TopologicalSpace J] [TDLCSC J] (q : B →* J), Continuous q →
    Function.Surjective q → Elementary J

section Topology

variable {X Y : Type*} [Group X] [TopologicalSpace X] [IsTopologicalGroup X] [Group Y]
  [TopologicalSpace Y]

/-- A σ-compact locally compact group with a continuous injective homomorphism to a t.d.l.c.s.c. group is
itself a t.d.l.c.s.c. group. -/
theorem TDLCSC.of_injective [LocallyCompactSpace X] [SigmaCompactSpace X] [TDLCSC Y] (f : X →* Y)
    (hf : Continuous f) (hinj : Function.Injective f) : TDLCSC X := by
  have hT2 : T2Space X := .of_injective_continuous hinj hf
  have hTD : TotallyDisconnectedSpace X :=
    ⟨fun t _ ht => (((ht.image f hf.continuousOn).subsingleton).preimage hinj).anti
      (Set.subset_preimage_image f t)⟩
  obtain ⟨C, hC, hC1⟩ := exists_compact_mem_nhds (1 : X)
  have : CompactSpace C := isCompact_iff_compactSpace.1 hC
  have hC2 : SecondCountableTopology C := ((hf.comp continuous_subtype_val).isClosedEmbedding
    (hinj.comp Subtype.val_injective)).isEmbedding.secondCountableTopology
  let U : X → Set X := fun s => (fun x => s⁻¹ * x) ⁻¹' interior C
  have hU : ∀ s, IsOpen (U s) := fun s => isOpen_interior.preimage (continuous_const_mul _)
  obtain ⟨S, hS, hSU⟩ := countable_cover_nhds_of_sigmaCompact (f := U) fun s =>
    (hU s).mem_nhds (by simpa [U] using mem_interior_iff_mem_nhds.2 hC1)
  have hS' := hS.to_subtype
  have hUs : ∀ s : S, SecondCountableTopology (U s) := fun s => by
    let g : U s → C := fun x => ⟨(s : X)⁻¹ * x, interior_subset x.2⟩
    have hg : IsInducing g := by
      refine IsInducing.of_comp (g := Subtype.val) ((continuous_const.mul
        continuous_subtype_val).subtype_mk _) continuous_subtype_val ?_
      exact (Homeomorph.mulLeft (s : X)⁻¹).isInducing.comp IsInducing.subtypeVal
    exact hg.secondCountableTopology
  have : SecondCountableTopology X := TopologicalSpace.secondCountableTopology_of_countable_cover
    (U := fun s : S => U s) (fun s => hU s) (by rw [← hSU, Set.biUnion_eq_iUnion])
  exact { }

omit [IsTopologicalGroup X] in
theorem sigmaCompactSpace_quotient [SigmaCompactSpace X] (N : Subgroup X) :
    SigmaCompactSpace (X ⧸ N) := by
  rw [← isSigmaCompact_univ_iff, ← QuotientGroup.mk_surjective.range_eq]
  exact isSigmaCompact_range QuotientGroup.continuous_mk

theorem normal_component : (Subgroup.connectedComponentOfOne X).Normal := by
  refine ⟨fun n hn g => ?_⟩
  have h : (fun x => g * x * g⁻¹) '' connectedComponent 1 ⊆ connectedComponent 1 :=
    (isConnected_connectedComponent.image _ (by fun_prop :
      Continuous fun x => g * x * g⁻¹).continuousOn).isPreconnected.subset_connectedComponent
        ⟨1, mem_connectedComponent, by simp⟩
  exact h ⟨n, hn, rfl⟩

theorem exists_cg_open' [LocallyCompactSpace X] {C : Set X} (hC : IsCompact C) :
    ∃ P : Subgroup X, IsOpen (P : Set X) ∧ CG P ∧ C ⊆ P := by
  obtain ⟨D, hD, hD1⟩ := exists_compact_mem_nhds (1 : X)
  exact ⟨Subgroup.closure (C ∪ D), Subgroup.isOpen_of_mem_nhds _ (g := 1)
    (mem_of_superset hD1 (Set.subset_union_right.trans Subgroup.subset_closure)),
    cg_closure (hC.union hD), Set.subset_union_left.trans Subgroup.subset_closure⟩

theorem CG.sigmaCompactSpace (h : CG X) : SigmaCompactSpace X := by
  obtain ⟨C, hC, hCX⟩ := h
  have hK : ∀ n : ℕ, IsCompact ((C ∪ C⁻¹) ^ n) := fun n => by
    induction n with
    | zero => rw [pow_zero]; exact isCompact_singleton
    | succ n ih => rw [pow_succ]; exact ih.mul (hC.union hC.inv)
  refine ⟨⟨fun n => (C ∪ C⁻¹) ^ n, hK, Set.eq_univ_of_forall fun g => Set.mem_iUnion.2 ?_⟩⟩
  have hg : g ∈ Subgroup.closure C := by rw [hCX]; trivial
  induction hg using Subgroup.closure_induction_right with
  | one => exact ⟨0, by rw [pow_zero]; exact Set.mem_one.2 rfl⟩
  | mul_right x _ y hy ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, by rw [pow_succ]; exact Set.mul_mem_mul hn (.inl hy)⟩
  | mul_inv_cancel x _ y hy ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, by rw [pow_succ]; exact Set.mul_mem_mul hn (.inr (by simpa using hy))⟩

end Topology

/-- It suffices to consider the compactly generated open subgroups. -/
theorem elementary_of_cg {X J : Type u} [Group X] [TopologicalSpace X] [IsTopologicalGroup X]
    [LocallyCompactSpace X] [Group J] [TopologicalSpace J] [TDLCSC J] (q : X →* J)
    (hq : IsOpenQuotientMap q) (h : ∀ P : Subgroup X, IsOpen (P : Set X) → CG P → Good P) :
    Elementary J := by
  refine .directedUnion J {P : Subgroup X // IsOpen (P : Set X) ∧ CG P} (fun P => P.1.map q)
    (fun P => isOpen_map hq.isOpenMap P.2.1) ?_ (fun g => ?_) fun P => ?_
  · rintro ⟨O, hO, hOc⟩ ⟨P, hP, hPc⟩
    obtain ⟨C, hC, rfl⟩ := hOc.exists_subset
    obtain ⟨D, hD, rfl⟩ := hPc.exists_subset
    obtain ⟨T, hT, hTc, hCT⟩ := exists_cg_open' (hC.union hD)
    exact ⟨⟨T, hT, hTc⟩, Subgroup.map_mono
      ((Subgroup.closure_le _).2 (Set.subset_union_left.trans hCT)),
      Subgroup.map_mono ((Subgroup.closure_le _).2 (Set.subset_union_right.trans hCT))⟩
  · obtain ⟨x, rfl⟩ := hq.surjective g
    obtain ⟨T, hT, hTc, hCT⟩ := exists_cg_open' (isCompact_singleton (x := x))
    exact ⟨⟨T, hT, hTc⟩, x, hCT rfl, rfl⟩
  · have : TDLCSC (P.1.map q) := .of_isOpen (isOpen_map hq.isOpenMap P.2.1)
    exact h P.1 P.2.1 P.2.2 _ (q.subgroupMap P.1)
      ((hq.continuous.comp continuous_subtype_val).subtype_mk _) (q.subgroupMap_surjective P.1)

/-- Goodness passes to extensions. -/
theorem Good.of_extension {B : Type u} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [LocallyCompactSpace B] [SigmaCompactSpace B] {K : Subgroup B} [hn : K.Normal]
    (hK : IsClosed (K : Set B)) (h1 : Good K) (h2 : Good (B ⧸ K)) : Good B := by
  intro J _ _ _ q hq hqs
  have : LocallyCompactSpace K := hK.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SigmaCompactSpace K := hK.sigmaCompactSpace
  let r : K →* J := q.comp K.subtype
  have hr : Continuous r := hq.comp continuous_subtype_val
  let i : K ⧸ r.ker →* J := QuotientGroup.kerLift r
  have hi : Continuous i := QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.2 hr
  have hinj : Function.Injective i := QuotientGroup.kerLift_injective r
  have : SigmaCompactSpace (K ⧸ r.ker) := sigmaCompactSpace_quotient _
  have : TDLCSC (K ⧸ r.ker) := .of_injective i hi hinj
  have hE : Elementary (K ⧸ r.ker) :=
    h1 _ (QuotientGroup.mk' _) QuotientGroup.continuous_mk (QuotientGroup.mk'_surjective _)
  have hrange : i.range = K.map q := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨k, rfl⟩ := QuotientGroup.mk_surjective y
      exact ⟨k, k.2, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      exact ⟨QuotientGroup.mk (⟨k, hk⟩ : K), rfl⟩
  have hNn : (K.map q).Normal := hn.map q hqs
  let F : Subgroup J := (K.map q).topologicalClosure
  have hF : IsClosed (F : Set J) := (K.map q).isClosed_topologicalClosure
  have hFn : F.Normal := Subgroup.is_normal_topologicalClosure _
  have : TDLCSC F := .of_isClosed hF
  have hiF : ∀ x, i x ∈ F := fun x =>
    (K.map q).le_topologicalClosure (hrange ▸ (⟨x, rfl⟩ : i x ∈ i.range))
  let j : K ⧸ r.ker →* F := i.codRestrict F hiF
  have hFE : Elementary F := by
    refine hE.of_denseNormal j (hi.subtype_mk _) (fun x y h => hinj (congrArg Subtype.val h)) ?_ ?_
    · intro x
      rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image, ← Set.range_comp]
      change (x : J) ∈ closure (Set.range i)
      rw [← MonoidHom.coe_range, hrange]
      exact x.2
    · refine ⟨?_⟩
      rintro _ ⟨y, rfl⟩ g
      have h3 : (g : J) * i y * (g : J)⁻¹ ∈ i.range := by
        rw [hrange]
        exact hNn.conj_mem _ (hrange ▸ (⟨y, rfl⟩ : i y ∈ i.range)) g
      obtain ⟨z, hz⟩ := h3
      exact ⟨z, Subtype.ext hz⟩
  have : TDLCSC (J ⧸ F) := .quotient F hF
  refine .of_normal hF hFE (h2 _ (QuotientGroup.map K F q fun k hk =>
    (K.map q).le_topologicalClosure ⟨k, hk, rfl⟩) ?_ ?_)
  · exact QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.2 (QuotientGroup.continuous_mk.comp hq)
  · intro y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨b, rfl⟩ := hqs x
    exact ⟨QuotientGroup.mk b, rfl⟩

theorem Good.of_compact {B : Type u} [Group B] [TopologicalSpace B] [CompactSpace B] : Good B :=
  fun J _ _ _ q hq hqs => by
    have : CompactSpace J := hqs.compactSpace hq
    exact .profinite J

/-- A σ-compact locally compact group with a faithful finite-dimensional representation is good. -/
theorem good_of_linear {B : Type u} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [LocallyCompactSpace B] [SigmaCompactSpace B] {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    [NormOneClass A] [FiniteDimensional ℝ A] (φ : B →* A) (hφ : Continuous φ)
    (hinj : Function.Injective φ) : Good B := fun J _ _ _ q hq hqs => by
  have := discrete_of_linear φ hφ hinj q ⟨hqs, hq, MonoidHom.isOpenMap_of_sigmaCompact q hqs hq⟩
  exact .discrete J

section Compact

variable {Q : Type*} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q]
  [T2Space Q]

/-- A totally disconnected locally compact group with an injective continuous homomorphism to a compact
Hausdorff group is residually discrete. -/
theorem exists_open_normal {K : Type*} [Group K] [TopologicalSpace K] [TDLC K] (i : K →* Q)
    (hi : Continuous i) (hinj : Function.Injective i) {x : K} (hx : x ≠ 1) :
    ∃ N : Subgroup K, N.Normal ∧ IsOpen (N : Set K) ∧ x ∉ N := by
  obtain ⟨n, ρ, hρ, hρx⟩ := exists_rep (a := i x) fun h => hx (hinj (h.trans (map_one i).symm))
  obtain ⟨W, hW, hWV⟩ := exists_nhds_no_subgroup (ρ.comp i) (hρ.comp hi)
  obtain ⟨V, hV, -, hVW⟩ := exists_compactOpen hW
  exact ⟨(ρ.comp i).ker, inferInstance,
    Subgroup.isOpen_mono (H₁ := V) (fun v hv => MonoidHom.mem_ker.2 (hWV V hVW v hv)) hV, hρx⟩

/-- If the group is compactly generated, then it has a compact open normal subgroup. -/
theorem exists_compactOpen_normal {K : Type*} [Group K] [TopologicalSpace K] [TDLC K] (i : K →* Q)
    (hi : Continuous i) (hinj : Function.Injective i) (hK : CG K) :
    ∃ N : Subgroup K, N.Normal ∧ IsOpen (N : Set K) ∧ IsCompact (N : Set K) := by
  obtain ⟨S, hS, hSK⟩ := hK
  obtain ⟨V, hV, hVc, -⟩ := exists_compactOpen (Filter.univ_mem : Set.univ ∈ 𝓝 (1 : K))
  let T : Set K := (fun p : K × K => p.1 * p.2 * p.1⁻¹) '' ((S ∪ S⁻¹) ×ˢ (V : Set K))
  have hT : IsCompact (T \ V) :=
    (((hS.union hS.inv).prod hVc).image (by fun_prop)).diff hV
  obtain ⟨N, hN, hNo, hNT⟩ : ∃ N : Subgroup K, N.Normal ∧ IsOpen (N : Set K) ∧
      ∀ x ∈ T \ V, x ∉ N := by
    refine hT.induction_on (p := fun s => ∃ N : Subgroup K, N.Normal ∧ IsOpen (N : Set K) ∧
      ∀ x ∈ s, x ∉ N) ⟨⊤, inferInstance, isOpen_univ, by simp⟩ ?_ ?_ ?_
    · rintro s t hst ⟨N, h1, h2, h3⟩
      exact ⟨N, h1, h2, fun x hx => h3 x (hst hx)⟩
    · rintro s t ⟨N, h1, h2, h3⟩ ⟨M, h1', h2', h3'⟩
      refine ⟨N ⊓ M, inferInstance, h2.inter h2', ?_⟩
      rintro x (hx | hx) hxN
      · exact h3 x hx hxN.1
      · exact h3' x hx hxN.2
    · intro x hx
      obtain ⟨N, h1, h2, h3⟩ := exists_open_normal i hi hinj
        (fun h : x = 1 => hx.2 (h ▸ V.one_mem))
      exact ⟨(N : Set K)ᶜ, mem_nhdsWithin_of_mem_nhds
        ((Subgroup.isClosed_of_isOpen N h2).isOpen_compl.mem_nhds h3), N, h1, h2, fun _ h => h⟩
  have key : ∀ s ∈ S ∪ S⁻¹, ∀ n ∈ N ⊓ V, s * n * s⁻¹ ∈ N ⊓ V := fun s hs n hn => by
    have h1 := hN.conj_mem n hn.1 s
    refine ⟨h1, by_contra fun h2 => hNT _ ⟨⟨(s, n), ⟨hs, hn.2⟩, rfl⟩, h2⟩ h1⟩
  refine ⟨N ⊓ V, ⟨fun n hn g => ?_⟩, hNo.inter hV, ?_⟩
  · have hg : g ∈ Subgroup.closure S := by rw [hSK]; trivial
    induction hg using Subgroup.closure_induction_left generalizing n with
    | one => simpa using hn
    | mul_left x hx y _ ih =>
      have := key x (.inl hx) _ (ih n hn)
      convert this using 1; group
    | inv_mul_cancel x hx y _ ih =>
      have := key x⁻¹ (.inr (by simpa using hx)) _ (ih n hn)
      convert this using 1; group
  · exact hVc.of_isClosed_subset (Subgroup.isClosed_of_isOpen _ (hNo.inter hV)) fun x hx => hx.2

theorem good_of_injective_compact_of_tdlc {K : Type u} [Group K] [TopologicalSpace K] [TDLC K]
    [SigmaCompactSpace K] (i : K →* Q) (hi : Continuous i) (hinj : Function.Injective i) :
    Good K := by
  intro J _ _ _ q hq hqs
  refine elementary_of_cg q ⟨hqs, hq, MonoidHom.isOpenMap_of_sigmaCompact q hqs hq⟩ fun P hP hPc => ?_
  have : TDLC P := .of_isOpen hP
  have := hPc.sigmaCompactSpace
  obtain ⟨N, hN, hNo, hNc⟩ := exists_compactOpen_normal (i.comp P.subtype)
    (hi.comp continuous_subtype_val) (hinj.comp Subtype.val_injective) hPc
  have : CompactSpace N := isCompact_iff_compactSpace.1 hNc
  have : DiscreteTopology (P ⧸ N) := QuotientGroup.discreteTopology hNo
  refine .of_extension (Subgroup.isClosed_of_isOpen _ hNo) .of_compact fun L _ _ _ r hr hrs => ?_
  have hrq : IsOpenQuotientMap (r.comp (QuotientGroup.mk' N)) :=
    ⟨hrs.comp (QuotientGroup.mk'_surjective N), hr.comp QuotientGroup.continuous_mk,
      MonoidHom.isOpenMap_of_sigmaCompact _ (hrs.comp (QuotientGroup.mk'_surjective N))
        (hr.comp QuotientGroup.continuous_mk)⟩
  have : DiscreteTopology L := by
    refine discreteTopology_of_isOpen_singleton_one ?_
    convert hrq.isOpenMap N hNo
    ext x
    constructor
    · rintro rfl; exact ⟨1, N.one_mem, map_one _⟩
    · rintro ⟨n, hn, rfl⟩
      change r (n : P ⧸ N) = 1
      rw [(QuotientGroup.eq_one_iff n).2 hn, map_one]
  exact .discrete L

/-- A compact set that does not contain 1 is avoided by the kernel of a finite-dimensional
representation. -/
theorem exists_rep_avoiding {T : Set Q} (hT : IsCompact T) (h1 : (1 : Q) ∉ T) :
    ∃ (A : Type) (_ : NormedRing A) (_ : NormedAlgebra ℝ A) (_ : NormOneClass A)
      (_ : FiniteDimensional ℝ A) (ρ : Q →* A), Continuous ρ ∧ ∀ x ∈ T, ρ x ≠ 1 := by
  refine hT.induction_on (p := fun s => ∃ (A : Type) (_ : NormedRing A) (_ : NormedAlgebra ℝ A)
      (_ : NormOneClass A) (_ : FiniteDimensional ℝ A) (ρ : Q →* A), Continuous ρ ∧
        ∀ x ∈ s, ρ x ≠ 1) ⟨ℝ, inferInstance, inferInstance, inferInstance, inferInstance, 1,
          continuous_const, by simp⟩ ?_ ?_ ?_
  · rintro s t hst ⟨A, _, _, _, _, ρ, h2, h3⟩
    exact ⟨A, _, _, ‹_›, ‹_›, ρ, h2, fun x hx => h3 x (hst hx)⟩
  · rintro s t ⟨A, _, _, _, _, ρ, h2, h3⟩ ⟨A', _, _, _, _, ρ', h2', h3'⟩
    refine ⟨A × A', inferInstance, inferInstance, inferInstance, inferInstance, ρ.prod ρ',
      h2.prodMk h2', ?_⟩
    rintro x (hx | hx) h
    · exact h3 x hx (congrArg Prod.fst h)
    · exact h3' x hx (congrArg Prod.snd h)
  · intro x hx
    obtain ⟨n, ρ, hρ, hρx⟩ := exists_rep (a := x) fun h => h1 (h ▸ hx)
    exact ⟨{y | ρ y ≠ 1}, mem_nhdsWithin_of_mem_nhds ((isOpen_ne_fun hρ continuous_const).mem_nhds hρx),
      Euc n →L[ℂ] Euc n, inferInstance, inferInstance, inferInstance, inferInstance, ρ, hρ,
      fun _ h => h⟩

/-- A σ-compact locally compact group with an injective continuous homomorphism to a compact Hausdorff
group is good. -/
theorem good_of_injective_compact {B : Type u} [Group B] [TopologicalSpace B] [IsTopologicalGroup B]
    [LocallyCompactSpace B] [SigmaCompactSpace B] (i : B →* Q) (hi : Continuous i)
    (hinj : Function.Injective i) : Good B := by
  have : T2Space B := .of_injective_continuous hinj hi
  obtain ⟨D, hD, hD1⟩ := exists_compact_mem_nhds (1 : B)
  have hW1 : (1 : B) ∈ interior D := mem_interior_iff_mem_nhds.2 hD1
  obtain ⟨A, _, _, _, _, ρ, hρ, hρD⟩ := exists_rep_avoiding
    ((hD.diff isOpen_interior).image hi) (by
      rintro ⟨x, hx, hx1⟩
      rw [hinj (hx1.trans (map_one i).symm)] at hx
      exact hx.2 hW1)
  let φ : B →* A := ρ.comp i
  have hφ : Continuous φ := hρ.comp hi
  have hK : IsClosed (φ.ker : Set B) := isClosed_singleton.preimage hφ
  have : LocallyCompactSpace φ.ker := hK.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SigmaCompactSpace φ.ker := hK.sigmaCompactSpace
  refine .of_extension hK ?_ ?_
  · -- the identity component of the kernel is compact
    let C : Subgroup φ.ker := Subgroup.connectedComponentOfOne φ.ker
    have hC : IsClosed (C : Set φ.ker) := isClosed_connectedComponent
    have hCn : C.Normal := normal_component
    have hDK : ((↑) : φ.ker → B) ⁻¹' D = (↑) ⁻¹' interior D := by
      ext x
      refine ⟨fun hx => by_contra fun h => hρD _ ⟨x, ⟨hx, h⟩, rfl⟩ x.2, fun h => interior_subset (s := D) h⟩
    have hclopen : IsClopen (((↑) : φ.ker → B) ⁻¹' D) :=
      ⟨hD.isClosed.preimage continuous_subtype_val,
        hDK ▸ isOpen_interior.preimage continuous_subtype_val⟩
    have hCc : IsCompact (C : Set φ.ker) :=
      (hK.isClosedEmbedding_subtypeVal.isCompact_preimage hD).of_isClosed_subset hC
        (hclopen.connectedComponent_subset (interior_subset (s := D) hW1))
    have : CompactSpace C := isCompact_iff_compactSpace.1 hCc
    refine .of_extension hC .of_compact ?_
    -- the quotient by the component is totally disconnected and embeds into a compact group
    have hTD : TotallyDisconnectedSpace (φ.ker ⧸ C) := by
      refine totallyDisconnectedSpace_iff_connectedComponent_singleton.2 fun y => ?_
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
      have hfib : ∀ y : φ.ker ⧸ C, IsConnected ((QuotientGroup.mk : φ.ker → φ.ker ⧸ C) ⁻¹' {y}) := by
        intro y
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
        have h1 : (QuotientGroup.mk : φ.ker → φ.ker ⧸ C) ⁻¹' {QuotientGroup.mk x} =
            (fun c => x * c) '' (C : Set φ.ker) := by
          ext z
          constructor
          · intro hz
            exact ⟨x⁻¹ * z, QuotientGroup.eq.1 (Eq.symm hz), by simp⟩
          · rintro ⟨c, hc, rfl⟩
            exact (QuotientGroup.eq.2 (by simpa using hc)).symm
        rw [h1]
        exact isConnected_connectedComponent.image _ (continuous_const_mul x).continuousOn
      have h2 := QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.isCoinducing.preimage_connectedComponent hfib x
      refine Set.Subset.antisymm (fun z hz => ?_) (by rintro _ rfl; exact mem_connectedComponent)
      obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective z
      have h3 : w ∈ connectedComponent x := h2 ▸ hz
      refine (QuotientGroup.eq.2 ?_ : (x : φ.ker ⧸ C) = w).symm
      have h4 : (fun c => x⁻¹ * c) '' connectedComponent x ⊆ connectedComponent 1 :=
        (isConnected_connectedComponent.image _
          (continuous_const_mul x⁻¹).continuousOn).isPreconnected.subset_connectedComponent
            ⟨x, mem_connectedComponent, by simp⟩
      exact h4 ⟨w, h3, rfl⟩
    have : TDLC (φ.ker ⧸ C) := { }
    have : SigmaCompactSpace (φ.ker ⧸ C) := sigmaCompactSpace_quotient _
    let i' : φ.ker →* Q := i.comp φ.ker.subtype
    have hi' : Continuous i' := hi.comp continuous_subtype_val
    have hinj' : Function.Injective i' := hinj.comp Subtype.val_injective
    let R : Subgroup Q := C.map i'
    have hR : IsClosed (R : Set Q) := by
      rw [Subgroup.coe_map]; exact (hCc.image hi').isClosed
    let N : Subgroup Q := i'.range.topologicalClosure
    have hNR : N ≤ Subgroup.normalizer (R : Set Q) := by
      have h1 : ∀ g ∈ N, ∀ r ∈ R, g * r * g⁻¹ ∈ R := by
        intro g hg r hr
        have h2 : IsClosed {g : Q | g * r * g⁻¹ ∈ R} := hR.preimage (by fun_prop)
        refine closure_minimal ?_ h2 hg
        rintro _ ⟨k, rfl⟩
        obtain ⟨c, hc, rfl⟩ := hr
        exact ⟨k * c * k⁻¹, hCn.conj_mem c hc k, by simp⟩
      intro g hg
      refine Subgroup.mem_normalizer_iff.2 fun r => ⟨h1 g hg r, fun h => ?_⟩
      have := h1 _ (inv_mem hg) _ h
      convert this using 1; group
    have hNc : CompactSpace N :=
      isCompact_iff_compactSpace.1 (i'.range.isClosed_topologicalClosure.isCompact)
    let R' : Subgroup N := R.subgroupOf N
    have hR'n : R'.Normal := Subgroup.normal_subgroupOf_of_le_normalizer hNR
    have hR' : IsClosed (R' : Set N) := hR.preimage continuous_subtype_val
    let j : φ.ker →* N := i'.codRestrict N fun k => i'.range.le_topologicalClosure ⟨k, rfl⟩
    have hj : Continuous j := hi'.subtype_mk _
    refine good_of_injective_compact_of_tdlc (Q := N ⧸ R')
      (QuotientGroup.map C R' j fun c hc => ⟨c, hc, rfl⟩)
      (QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.2 (QuotientGroup.continuous_mk.comp hj)) ?_
    refine (injective_iff_map_eq_one _).2 fun y hy => ?_
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective y
    obtain ⟨c, hc, hcx⟩ := (QuotientGroup.eq_one_iff (j x)).1 hy
    exact (QuotientGroup.eq_one_iff x).2 (hinj' hcx ▸ hc)
  · have : SigmaCompactSpace (B ⧸ φ.ker) := sigmaCompactSpace_quotient _
    refine good_of_linear (QuotientGroup.lift φ.ker φ fun x hx => hx)
      (QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.2 hφ) fun x y hxy => ?_
    obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective y
    have h1 : φ x = φ y := hxy
    refine QuotientGroup.eq.2 (MonoidHom.mem_ker.2 ?_)
    rw [map_mul, ← h1, ← map_mul, inv_mul_cancel, map_one]

end Compact

end AmenableNonElementaryGroup
