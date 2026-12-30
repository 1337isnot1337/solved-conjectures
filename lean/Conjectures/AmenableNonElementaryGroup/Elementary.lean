import Conjectures.AmenableNonElementaryGroup.Rank
import Mathlib.SetTheory.Cardinal.Regular

/-!
# Elementary groups

`Elementary G` is Wesolek's class: the smallest class of totally disconnected locally compact second
countable groups that contains the profinite and the discrete groups and is closed under
extensions, closed subgroups, Hausdorff quotients and directed unions of open subgroups.
`elementary_iff_ranked` says that a t.d.l.c.s.c. group is elementary if and only if it has a
decomposition rank.  The rank is `xi G`.  The four facts of Section 2 of the written proof are
`xi_eq_iSup_add_one` and `xi_res_lt` (R1), `xi_le_of_injective` and `xi_le_of_quotient` (R2),
`Elementary.of_injective` (E1), and `Elementary.of_denseNormal` (E2, in the file `DenseNormal`).
-/

namespace AmenableNonElementaryGroup

open Topology Pointwise Ordinal

universe u

/-- Wesolek's class of elementary groups. -/
inductive Elementary : ∀ (G : Type u) [Group G] [TopologicalSpace G], Prop
  | profinite (G : Type u) [Group G] [TopologicalSpace G] [TDLCSC G] [CompactSpace G] : Elementary G
  | discrete (G : Type u) [Group G] [TopologicalSpace G] [TDLCSC G] [DiscreteTopology G] :
      Elementary G
  | extension (N G Q : Type u) [Group N] [TopologicalSpace N] [Group G] [TopologicalSpace G]
      [Group Q] [TopologicalSpace Q] [TDLCSC G] (i : N →* G) (q : G →* Q)
      (hi : IsClosedEmbedding i) (hq : IsOpenQuotientMap q) (hiq : i.range = q.ker) :
      Elementary N → Elementary Q → Elementary G
  | closedSubgroup (H G : Type u) [Group H] [TopologicalSpace H] [Group G] [TopologicalSpace G]
      [TDLCSC H] (i : H →* G) (hi : IsClosedEmbedding i) : Elementary G → Elementary H
  | quotient (G Q : Type u) [Group G] [TopologicalSpace G] [Group Q] [TopologicalSpace Q]
      [TDLCSC Q] (q : G →* Q) (hq : IsOpenQuotientMap q) : Elementary G → Elementary Q
  | directedUnion (G ι : Type u) [Group G] [TopologicalSpace G] [TDLCSC G] (O : ι → Subgroup G)
      (hO : ∀ i, IsOpen (O i : Set G)) (hd : Directed (· ≤ ·) O) (hu : ∀ g, ∃ i, g ∈ O i) :
      (∀ i, Elementary (O i)) → Elementary G

section

variable {G H Q : Type u} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [Group Q] [TopologicalSpace Q] {α β : Ordinal.{u}}

theorem Elementary.tdlcsc (h : Elementary G) : TDLCSC G := by
  cases h <;> assumption

theorem Elementary.ranked (h : Elementary G) : Ranked G := by
  induction h with
  | profinite G => exact ranked_of_compact
  | discrete G => exact ranked_of_discrete
  | extension N G Q i q hi hq hiq hN hQ ihN ihQ =>
    have := hN.tdlcsc
    have := hQ.tdlcsc
    refine Ranked.of_ker q hq.continuous ihQ ?_
    obtain ⟨g, hg, hg'⟩ := exists_lift i hi.isInducing hi.injective q.ker.subtype
      continuous_subtype_val (fun x => by
        have : (x : G) ∈ i.range := by rw [hiq]; exact x.2
        exact this)
    refine ihN.of_injective g hg fun x y hxy => Subtype.ext ?_
    exact (hg' x).symm.trans ((congrArg i hxy).trans (hg' y))
  | closedSubgroup H G i hi hG ih =>
    have := hG.tdlcsc
    exact ih.of_injective i hi.continuous hi.injective
  | quotient G Q q hq hG ih =>
    have := hG.tdlcsc
    exact ih.of_quotient q hq
  | directedUnion G ι O hO hd hu h ih => exact Ranked.of_directed O hO hd hu ih

theorem Elementary.of_normal [TDLCSC G] {N : Subgroup G} [N.Normal] (hN : IsClosed (N : Set G))
    (h : Elementary N) (hq : Elementary (G ⧸ N)) : Elementary G :=
  .extension N G (G ⧸ N) N.subtype (QuotientGroup.mk' N) hN.isClosedEmbedding_subtypeVal
    (isOpenQuotientMap_mk N) (by rw [Subgroup.range_subtype, QuotientGroup.ker_mk']) h hq

theorem Elementary.of_mulEquiv (h : Elementary G) (e : H ≃* G) (he : Continuous e)
    (he' : Continuous e.symm) : Elementary H := by
  have := h.tdlcsc
  let e' : H ≃ₜ G := { e.toEquiv with continuous_toFun := he, continuous_invFun := he' }
  have hi : IsClosedEmbedding e.toMonoidHom := e'.isClosedEmbedding
  have : IsTopologicalGroup H :=
    hi.isInducing.isTopologicalGroup e.toMonoidHom
  have := TDLCSC.of_isClosedEmbedding e.toMonoidHom hi
  exact .closedSubgroup H G e.toMonoidHom hi h

/-- A closed normal subgroup of finite "covolume": the quotient is compact. -/
theorem Elementary.of_compact_quotient [TDLCSC G] {N : Subgroup G} [N.Normal]
    (hN : IsClosed (N : Set G)) (h : Elementary N) {K : Set G} (hK : IsCompact K)
    (hKN : ∀ g : G, ∃ k ∈ K, k⁻¹ * g ∈ N) : Elementary G := by
  have := TDLCSC.quotient N hN
  have : CompactSpace (G ⧸ N) := by
    refine ⟨?_⟩
    convert hK.image (QuotientGroup.continuous_mk (N := N))
    symm
    rw [Set.eq_univ_iff_forall]
    intro x
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨k, hk, hkg⟩ := hKN g
    exact ⟨k, hk, QuotientGroup.eq.2 hkg⟩
  exact .of_normal hN h (.profinite _)

theorem Elementary.of_discrete_quotient [TDLCSC G] {N : Subgroup G} [N.Normal]
    (hN : IsOpen (N : Set G)) (h : Elementary N) : Elementary G := by
  have hc := N.isClosed_of_isOpen hN
  have := TDLCSC.quotient N hc
  have : DiscreteTopology (G ⧸ N) := QuotientGroup.discreteTopology hN
  exact .of_normal hc h (.discrete _)

theorem Ranked.elementary [TDLCSC G] (h : Ranked G) : Elementary G := by
  obtain ⟨α, hα⟩ := h
  induction α using WellFoundedLT.induction generalizing G with
  | _ α ih =>
  by_cases hn : Nontrivial G
  · obtain ⟨β, hβ, hG⟩ := (rankLE_iff.1 hα).2 hn
    let ι := {O : Subgroup G // IsOpen (O : Set G) ∧ CG O}
    refine .directedUnion G ι (fun O => O.1) (fun O => O.2.1) ?_ ?_ ?_
    · rintro ⟨O, hO, hOc⟩ ⟨P, hP, hPc⟩
      obtain ⟨C, hC, rfl⟩ := hOc.exists_subset
      obtain ⟨D, hD, rfl⟩ := hPc.exists_subset
      obtain ⟨T, hT, hTc, hCT⟩ := exists_cg_open (hC.union hD)
      exact ⟨⟨T, hT, hTc⟩, (Subgroup.closure_le _).2 (Set.subset_union_left.trans hCT),
        (Subgroup.closure_le _).2 (Set.subset_union_right.trans hCT)⟩
    · intro g
      obtain ⟨T, hT, hTc, hCT⟩ := exists_cg_open (isCompact_singleton (x := g))
      exact ⟨⟨T, hT, hTc⟩, hCT rfl⟩
    · rintro ⟨O, hO, hOc⟩
      have := TDLCSC.of_isOpen hO
      have hR : Elementary (Res O) := ih β hβ (hG O hO hOc)
      change Elementary O
      obtain ⟨U, hU, hUc, -⟩ := exists_compactOpen (Filter.univ_mem : Set.univ ∈ 𝓝 (1 : O))
      obtain ⟨M, hM, hMo, hMU⟩ := exists_normal_le_mul_res hOc hU hUc
      refine .of_discrete_quotient hMo ?_
      have := TDLCSC.of_isOpen hMo
      have hRM : Res O ≤ M := fun x hx => mem_res.1 hx M hM hMo
      have h1 : Elementary ((Res O).subgroupOf M) := by
        refine hR.of_mulEquiv (Subgroup.subgroupOfEquivOfLe hRM) ?_ ?_
        · exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        · exact (continuous_subtype_val.subtype_mk _).subtype_mk _
      refine .of_compact_quotient (K := (↑) ⁻¹' (U : Set O))
        (res_closed.preimage continuous_subtype_val) h1 ?_ ?_
      · exact (M.isClosed_of_isOpen hMo).isClosedEmbedding_subtypeVal.isCompact_preimage hUc
      · intro m
        obtain ⟨u, hu, r, hr, h⟩ := hMU m m.2
        have hum : u ∈ M := (M.mul_mem_cancel_right (hRM hr)).1 (h ▸ m.2)
        refine ⟨⟨u, hum⟩, hu, ?_⟩
        rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, h]
        simpa using hr
  · have := not_nontrivial_iff_subsingleton.1 hn
    exact .profinite G

/-- A t.d.l.c.s.c. group is elementary if and only if it has a decomposition rank. -/
theorem elementary_iff_ranked [TDLCSC G] : Elementary G ↔ Ranked G :=
  ⟨Elementary.ranked, Ranked.elementary⟩

/-- (E1) -/
theorem Elementary.of_injective [TDLCSC H] (h : Elementary G) (ψ : H →* G) (hψ : Continuous ψ)
    (hinj : Function.Injective ψ) : Elementary H :=
  have := h.tdlcsc
  (h.ranked.of_injective ψ hψ hinj).elementary

/-! ### The rank as an ordinal -/

/-- The decomposition rank.  For a group without a rank, the value is 0. -/
noncomputable def xi (G : Type u) [Group G] [TopologicalSpace G] : Ordinal.{u} :=
  sInf {α | RankLE α G}

theorem xi_le_of (h : RankLE α G) : xi G ≤ α := csInf_le' (s := {α | RankLE α G}) h

theorem Ranked.rankLE_xi (h : Ranked G) : RankLE (xi G) G := csInf_mem (s := {α | RankLE α G}) h

theorem xi_of_subsingleton [Subsingleton G] : xi G = 1 :=
  le_antisymm (xi_le_of (RankLE.of_subsingleton le_rfl))
    (Ranked.rankLE_xi ⟨1, RankLE.of_subsingleton le_rfl⟩).one_le

/-- (R2) for continuous injective homomorphisms, in particular for closed subgroups. -/
theorem xi_le_of_injective [TDLC G] (h : Ranked G) (ψ : H →* G) (hψ : Continuous ψ)
    (hinj : Function.Injective ψ) : xi H ≤ xi G :=
  xi_le_of (h.rankLE_xi.of_injective ψ hψ hinj)

/-- (R2) for quotients. -/
theorem xi_le_of_quotient [TDLC G] [IsTopologicalGroup Q] [T2Space Q] (h : Ranked G) (q : G →* Q)
    (hq : IsOpenQuotientMap q) : xi Q ≤ xi G :=
  xi_le_of (h.rankLE_xi.of_quotient q hq)

/-- (R1), second part. -/
theorem xi_res_lt [Nontrivial G] (h : Ranked G) {O : Subgroup G} (hO : IsOpen (O : Set G))
    (hOc : CG O) : xi (Res O) < xi G := by
  obtain ⟨β, hβ, h'⟩ := (rankLE_iff.1 h.rankLE_xi).2 ‹_›
  exact (xi_le_of (h' O hO hOc)).trans_lt hβ

theorem CG.exists_le_of_directed {ι : Type*} {O : ι → Subgroup G} (hO : ∀ i, IsOpen (O i : Set G))
    (hd : Directed (· ≤ ·) O) (hu : ∀ g, ∃ i, g ∈ O i) {P : Subgroup G} (hP : CG P) :
    ∃ i, P ≤ O i := by
  obtain ⟨C, hC, hCP⟩ := hP.exists_subset
  have : Nonempty ι := ⟨(hu 1).choose⟩
  obtain ⟨i, hi⟩ := hC.elim_directed_cover (fun i => (O i : Set G)) hO
    (fun g _ => Set.mem_iUnion.2 (hu g)) hd
  exact ⟨i, by rwa [← hCP, Subgroup.closure_le]⟩

theorem rankLE_res_mono [TDLC G] {O P : Subgroup G} (hP : IsOpen (P : Set G)) (hOP : O ≤ P)
    (h : RankLE α (Res P)) : RankLE α (Res O) := by
  have := TDLC.of_isOpen hP
  refine h.of_injective (((Subgroup.inclusion hOP).comp (Res O).subtype).codRestrict _
    fun x => res_map (ψ := Subgroup.inclusion hOP) (continuous_inclusion hOP) x.2) ?_ ?_
  · exact ((continuous_inclusion hOP).comp continuous_subtype_val).subtype_mk _
  · intro x y hxy
    exact Subtype.ext (Subgroup.inclusion_injective hOP (congrArg (fun z : Res P => (z : P)) hxy))

/-- If `Res (O i)` has rank at most `β` for an exhausting sequence, then `G` has rank at most
`β + 1`. -/
theorem rankLE_add_one [TDLC G] {O : ℕ → Subgroup G} (hO : ∀ i, IsOpen (O i : Set G))
    (hm : Monotone O) (hu : ∀ g, ∃ i, g ∈ O i) (h : ∀ i, RankLE β (Res (O i))) :
    RankLE (β + 1) G := by
  refine rankLE_iff.2 ⟨le_add_self, fun _ => ⟨β, Order.lt_add_one_iff.2 le_rfl, ?_⟩⟩
  intro P _ hPc
  obtain ⟨i, hi⟩ := hPc.exists_le_of_directed hO hm.directed_le hu
  exact rankLE_res_mono (hO i) hi (h i)

theorem Ranked.res [TDLC G] (h : Ranked G) {O : Subgroup G} : Ranked (Res O) :=
  h.of_injective (O.subtype.comp (Res O).subtype)
    (continuous_subtype_val.comp continuous_subtype_val)
    (Subtype.val_injective.comp Subtype.val_injective)

/-- (R1) -/
theorem xi_eq_iSup_add_one [TDLC G] [Nontrivial G] (h : Ranked G) {O : ℕ → Subgroup G}
    (hO : ∀ i, IsOpen (O i : Set G)) (hOc : ∀ i, CG (O i)) (hm : Monotone O)
    (hu : ∀ g, ∃ i, g ∈ O i) : xi G = (⨆ i, xi (Res (O i))) + 1 := by
  refine le_antisymm (xi_le_of (rankLE_add_one hO hm hu fun i =>
    h.res.rankLE_xi.mono (Ordinal.le_iSup (fun i => xi (Res (O i))) i))) ?_
  obtain ⟨β, hβ, h'⟩ := (rankLE_iff.1 h.rankLE_xi).2 ‹_›
  refine (Order.add_one_le_iff.2 ?_)
  exact (Ordinal.iSup_le fun i => xi_le_of (h' (O i) (hO i) (hOc i))).trans_lt hβ

/-- A t.d.l.c.s.c. group is the union of an increasing sequence of compactly generated open
subgroups. -/
theorem exists_cg_sequence (G : Type u) [Group G] [TopologicalSpace G] [TDLCSC G] :
    ∃ O : ℕ → Subgroup G, (∀ i, IsOpen (O i : Set G)) ∧ (∀ i, CG (O i)) ∧ Monotone O ∧
      ∀ g, ∃ i, g ∈ O i := by
  obtain ⟨U, hU, hUc, -⟩ := exists_compactOpen (Filter.univ_mem : Set.univ ∈ 𝓝 (1 : G))
  let d := TopologicalSpace.denseSeq G
  refine ⟨fun n => Subgroup.closure (d '' Set.Iic n ∪ U), fun i => ?_, fun i => ?_, ?_, fun g => ?_⟩
  · exact Subgroup.isOpen_mono (H₁ := U) (fun x hx => Subgroup.subset_closure (Or.inr hx)) hU
  · exact cg_closure (((Set.finite_Iic i).image d).isCompact.union hUc)
  · exact fun i j hij => Subgroup.closure_mono
      (Set.union_subset_union_left _ (Set.image_mono (Set.Iic_subset_Iic.2 hij)))
  · obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq G).exists_mem_open
      (hU.preimage (show Continuous fun x : G => x⁻¹ * g by fun_prop)) ⟨g, by simp [U.one_mem]⟩
    refine ⟨n, ?_⟩
    have h1 : d n ∈ Subgroup.closure (d '' Set.Iic n ∪ U) :=
      Subgroup.subset_closure (Or.inl ⟨n, Set.mem_Iic.2 le_rfl, rfl⟩)
    have h2 : (d n)⁻¹ * g ∈ Subgroup.closure (d '' Set.Iic n ∪ U) :=
      Subgroup.subset_closure (Or.inr hn)
    simpa using Subgroup.mul_mem _ h1 h2

/-- The decomposition rank of a t.d.l.c.s.c. group is a countable ordinal. -/
theorem xi_lt_omega_one [TDLCSC G] (h : Ranked G) : xi G < ω₁ := by
  obtain ⟨α, hα⟩ := h
  suffices ∃ γ < ω₁, RankLE γ G by
    obtain ⟨γ, hγ, h⟩ := this
    exact (xi_le_of h).trans_lt hγ
  induction α using WellFoundedLT.induction generalizing G with
  | _ α ih =>
  by_cases hn : Nontrivial G
  · obtain ⟨β, hβ, hG⟩ := (rankLE_iff.1 hα).2 hn
    obtain ⟨O, hO, hOc, hm, hu⟩ := exists_cg_sequence G
    have := fun i => TDLCSC.of_isOpen (hO i)
    choose γ hγ hγ' using fun i => ih β hβ (hG (O i) (hO i) (hOc i))
    refine ⟨(⨆ i, γ i) + 1, ?_, rankLE_add_one hO hm hu fun i => (hγ' i).mono
      (Ordinal.le_iSup γ i)⟩
    exact (Cardinal.isSuccLimit_omega 1) |>.add_one_lt (Ordinal.iSup_lt_omega_one hγ)
  · have := not_nontrivial_iff_subsingleton.1 hn
    exact ⟨1, Ordinal.one_lt_omega0.trans omega0_lt_omega_one, RankLE.of_subsingleton le_rfl⟩

end

end AmenableNonElementaryGroup
