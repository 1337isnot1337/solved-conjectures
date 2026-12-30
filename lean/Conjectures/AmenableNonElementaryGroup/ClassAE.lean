import Conjectures.AmenableNonElementaryGroup.Quotients

/-!
# Proposition 2

The class `AE` is the smallest class of locally compact groups that contains the compact groups and the
discrete amenable groups and is closed under closed subgroups, Hausdorff quotients, directed unions of open
subgroups and extensions.  `proposition_2`: every t.d.l.c.s.c. group in `AE` is elementary.

The induction shows that every σ-compact locally compact group with an injective continuous homomorphism to a
group in `AE` is `Good`.
-/

namespace AmenableNonElementaryGroup

open Topology Filter

universe u

/-- The class `𝒜ℰ`.  All groups in it are locally compact Hausdorff topological groups. -/
inductive AE : ∀ (L : Type u) [Group L] [TopologicalSpace L], Prop
  | compact (L : Type u) [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [T2Space L]
      [CompactSpace L] : AE L
  | discrete (L : Type u) [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [DiscreteTopology L] :
      Amenable L → AE L
  | closedSubgroup (H L : Type u) [Group H] [TopologicalSpace H] [Group L] [TopologicalSpace L]
      [IsTopologicalGroup H] (i : H →* L) (hi : IsClosedEmbedding i) : AE L → AE H
  | quotient (L Q : Type u) [Group L] [TopologicalSpace L] [Group Q] [TopologicalSpace Q]
      [IsTopologicalGroup Q] [T2Space Q] (q : L →* Q) (hq : IsOpenQuotientMap q) : AE L → AE Q
  | directedUnion (L ι : Type u) [Group L] [TopologicalSpace L] [IsTopologicalGroup L] [T2Space L]
      [LocallyCompactSpace L] (O : ι → Subgroup L) (hO : ∀ i, IsOpen (O i : Set L))
      (hd : Directed (· ≤ ·) O) (hu : ∀ g, ∃ i, g ∈ O i) : (∀ i, AE (O i)) → AE L
  | extension (N L Q : Type u) [Group N] [TopologicalSpace N] [Group L] [TopologicalSpace L]
      [Group Q] [TopologicalSpace Q] [IsTopologicalGroup L] [T2Space L] [LocallyCompactSpace L]
      (i : N →* L) (q : L →* Q) (hi : IsClosedEmbedding i) (hq : IsOpenQuotientMap q)
      (hiq : i.range = q.ker) : AE N → AE Q → AE L

/-- Every σ-compact locally compact group with an injective continuous homomorphism to `L` is good. -/
def Fine (L : Type u) [Group L] [TopologicalSpace L] : Prop :=
  ∀ (B : Type u) [Group B] [TopologicalSpace B] [IsTopologicalGroup B] [LocallyCompactSpace B]
    [SigmaCompactSpace B] (i : B →* L), Continuous i → Function.Injective i → Good B

variable {L Q N : Type u} [Group L] [TopologicalSpace L] [Group Q] [TopologicalSpace Q] [Group N]
  [TopologicalSpace N]

theorem Fine.of_discrete [DiscreteTopology L] : Fine L := by
  intro B _ _ _ _ _ i hi hinj J _ _ _ q hq hqs
  have : DiscreteTopology B := .of_continuous_injective hi hinj
  have hqo := MonoidHom.isOpenMap_of_sigmaCompact q hqs hq
  have : DiscreteTopology J := by
    refine discreteTopology_of_isOpen_singleton_one ?_
    have := hqo _ (isOpen_discrete ({1} : Set B))
    rwa [Set.image_singleton, map_one] at this
  exact .discrete J

theorem Fine.of_injective (h : Fine L) (i : N →* L) (hi : Continuous i)
    (hinj : Function.Injective i) : Fine N :=
  fun B _ _ _ _ _ j hj hjinj => h B (i.comp j) (hi.comp hj) (hinj.comp hjinj)

theorem Fine.of_quotient [IsTopologicalGroup L] [LocallyCompactSpace L] [T2Space Q] (h : Fine L)
    (p : L →* Q) (hp : IsOpenQuotientMap p) : Fine Q := by
  intro B _ _ _ _ _ i hi hinj J _ _ _ q hq hqs
  -- the fibre product of `B` and `L` over `Q`
  let E : Subgroup (B × L) := (i.comp (MonoidHom.fst B L)).eqLocus (p.comp (MonoidHom.snd B L))
  have hE : IsClosed (E : Set (B × L)) :=
    isClosed_eq (hi.comp continuous_fst) (hp.continuous.comp continuous_snd)
  have : LocallyCompactSpace E := hE.isClosedEmbedding_subtypeVal.locallyCompactSpace
  let r : E →* B := (MonoidHom.fst B L).comp E.subtype
  have hr : Continuous r := continuous_fst.comp continuous_subtype_val
  have hrs : Function.Surjective r := fun b => by
    obtain ⟨l, hl⟩ := hp.surjective (i b)
    exact ⟨⟨(b, l), hl.symm⟩, rfl⟩
  have hro : IsOpenMap r := by
    refine IsOpenMap.of_nhds_le fun x => ?_
    intro T hT
    obtain ⟨S, hS, hST⟩ := (mem_nhds_subtype _ _ _).1 (mem_map.1 hT)
    obtain ⟨S₁, hS₁, S₂, hS₂, hSS⟩ := mem_nhds_prod_iff.1 hS
    have h1 : p '' S₂ ∈ 𝓝 (i x.1.1) := by
      rw [show i x.1.1 = p x.1.2 from x.2]
      exact hp.isOpenMap.image_mem_nhds hS₂
    filter_upwards [hS₁, hi.continuousAt.preimage_mem_nhds h1] with b hb ⟨l, hl, hlb⟩
    exact hST (a := ⟨(b, l), hlb.symm⟩) (hSS ⟨hb, hl⟩)
  have hqo : IsOpenQuotientMap q := ⟨hqs, hq, MonoidHom.isOpenMap_of_sigmaCompact q hqs hq⟩
  refine elementary_of_cg (q.comp r) (hqo.comp ⟨hrs, hr, hro⟩) fun P hP hPc => ?_
  have : LocallyCompactSpace P := hP.isOpenEmbedding_subtypeVal.locallyCompactSpace
  have := hPc.sigmaCompactSpace
  refine h P ((MonoidHom.snd B L).comp (E.subtype.comp P.subtype))
    (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)) ?_
  rintro ⟨⟨⟨b, l⟩, hx⟩, hxP⟩ ⟨⟨⟨b', l'⟩, hy⟩, hyP⟩ hxy
  obtain rfl : l = l' := hxy
  have hx' : i b = p l := hx
  have hy' : i b' = p l := hy
  obtain rfl := hinj (hx'.trans hy'.symm)
  rfl

theorem Fine.of_directed {ι : Type u} (O : ι → Subgroup L) (hO : ∀ i, IsOpen (O i : Set L))
    (hd : Directed (· ≤ ·) O) (hu : ∀ g, ∃ i, g ∈ O i) (h : ∀ i, Fine (O i)) : Fine L := by
  intro B _ _ _ _ _ i hi hinj J _ _ _ q hq hqs
  have hqo := MonoidHom.isOpenMap_of_sigmaCompact q hqs hq
  have hP : ∀ j, IsOpen ((O j).comap i : Set B) := fun j => (hO j).preimage hi
  refine .directedUnion J ι (fun j => ((O j).comap i).map q) (fun j => isOpen_map hqo (hP j))
    (fun j k => ?_) (fun g => ?_) fun j => ?_
  · obtain ⟨m, hj, hk⟩ := hd j k
    exact ⟨m, Subgroup.map_mono (Subgroup.comap_mono hj), Subgroup.map_mono (Subgroup.comap_mono hk)⟩
  · obtain ⟨b, rfl⟩ := hqs g
    obtain ⟨j, hj⟩ := hu (i b)
    exact ⟨j, b, hj, rfl⟩
  · have hc := Subgroup.isClosed_of_isOpen _ (hP j)
    have : LocallyCompactSpace ((O j).comap i) := hc.isClosedEmbedding_subtypeVal.locallyCompactSpace
    have : SigmaCompactSpace ((O j).comap i) := hc.sigmaCompactSpace
    have : TDLCSC (((O j).comap i).map q) := .of_isOpen (isOpen_map hqo (hP j))
    refine h j ((O j).comap i) ((i.comp ((O j).comap i).subtype).codRestrict (O j) fun x => x.2)
      ((hi.comp continuous_subtype_val).subtype_mk _)
      (fun x y hxy => Subtype.ext (hinj (congrArg Subtype.val hxy))) _ (q.subgroupMap _)
      ((hq.comp continuous_subtype_val).subtype_mk _) (q.subgroupMap_surjective _)

theorem Fine.of_extension [T2Space Q] (j : N →* L) (p : L →* Q) (hj : IsClosedEmbedding j)
    (hp : Continuous p) (hjp : j.range = p.ker) (h1 : Fine N) (h2 : Fine Q) : Fine L := by
  intro B _ _ _ _ _ i hi hinj
  let f : B →* Q := p.comp i
  have hf : Continuous f := hp.comp hi
  have hK : IsClosed (f.ker : Set B) := isClosed_singleton.preimage hf
  have : LocallyCompactSpace f.ker := hK.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SigmaCompactSpace f.ker := hK.sigmaCompactSpace
  have := sigmaCompactSpace_quotient f.ker
  refine .of_extension hK ?_ (h2 _ (QuotientGroup.kerLift f)
    (QuotientGroup.isOpenQuotientMap_mk.isQuotientMap.continuous_iff.2 hf)
      (QuotientGroup.kerLift_injective f))
  have hr : ∀ x : f.ker, i x ∈ j.range := fun x => hjp ▸ (x.2 : p (i x) = 1)
  let e : N ≃* j.range := MonoidHom.ofInjective hj.injective
  let k : f.ker →* N := e.symm.toMonoidHom.comp ((i.comp f.ker.subtype).codRestrict j.range hr)
  have hk : ∀ x, j (k x) = i x := fun x => congrArg Subtype.val (e.apply_symm_apply ⟨i x, hr x⟩)
  refine h1 _ k (hj.isInducing.continuous_iff.2 ?_) fun x y hxy => ?_
  · rw [show j ∘ k = fun x : f.ker => i x from funext hk]
    exact hi.comp continuous_subtype_val
  · exact Subtype.ext (hinj (by rw [← hk, ← hk, hxy]))

/-- The groups in `𝒜ℰ` are locally compact Hausdorff groups with the property `Fine`. -/
theorem AE.fine (h : AE L) : (IsTopologicalGroup L ∧ LocallyCompactSpace L ∧ T2Space L) ∧ Fine L := by
  induction h with
  | compact L =>
    exact ⟨⟨inferInstance, inferInstance, inferInstance⟩,
      fun B _ _ _ _ _ i hi hinj => good_of_injective_compact i hi hinj⟩
  | discrete L _ => exact ⟨⟨inferInstance, inferInstance, inferInstance⟩, .of_discrete⟩
  | closedSubgroup H L i hi _ ih =>
    obtain ⟨⟨_, _, _⟩, ih⟩ := ih
    exact ⟨⟨inferInstance, hi.locallyCompactSpace, hi.isEmbedding.t2Space⟩,
      ih.of_injective i hi.continuous hi.injective⟩
  | quotient L Q q hq _ ih =>
    obtain ⟨⟨_, _, _⟩, ih⟩ := ih
    exact ⟨⟨inferInstance, hq.locallyCompactSpace, inferInstance⟩, ih.of_quotient q hq⟩
  | directedUnion L ι O hO hd hu _ ih =>
    exact ⟨⟨inferInstance, inferInstance, inferInstance⟩, .of_directed O hO hd hu fun i => (ih i).2⟩
  | extension N L Q i q hi hq hiq _ _ ih1 ih2 =>
    obtain ⟨⟨_, _, _⟩, ih2⟩ := ih2
    exact ⟨⟨inferInstance, inferInstance, inferInstance⟩,
      .of_extension i q hi hq.continuous hiq ih1.2 ih2⟩

/-- **Proposition 2.** Every t.d.l.c.s.c. group in `𝒜ℰ` is elementary. -/
theorem proposition_2 (G : Type u) [Group G] [TopologicalSpace G] [TDLCSC G] (h : AE G) :
    Elementary G :=
  h.fine.2 G (MonoidHom.id G) continuous_id Function.injective_id G (MonoidHom.id G) continuous_id
    Function.surjective_id

end AmenableNonElementaryGroup
