import Conjectures.AmenableNonElementaryGroup.Elementary
import Mathlib.Algebra.Group.PUnit

/-!
# Wesolek's definition of elementary groups

`WesolekElementary` is the definition of the class `𝓔` in Section 1 of the written proof.  It has fewer
closure properties than `AmenableNonElementaryGroup.Elementary`: the quotient of an extension is profinite or
discrete, unions are increasing sequences, and closed subgroups and quotients are not mentioned.
`elementary_iff_wesolek` shows that both definitions give the same class.  This contains (E1).
-/

namespace SimpleElementaryGroupsRank

open Topology AmenableNonElementaryGroup

universe u

/-- The smallest class of t.d.l.c.s.c. groups that contains the profinite and the discrete groups and is
closed under extensions by profinite and by discrete groups and under increasing unions of sequences of open
subgroups. -/
inductive WesolekElementary : ∀ (G : Type u) [Group G] [TopologicalSpace G], Prop
  | profinite (G : Type u) [Group G] [TopologicalSpace G] [TDLCSC G] [CompactSpace G] :
      WesolekElementary G
  | discrete (G : Type u) [Group G] [TopologicalSpace G] [TDLCSC G] [DiscreteTopology G] :
      WesolekElementary G
  | extension (N G Q : Type u) [Group N] [TopologicalSpace N] [Group G] [TopologicalSpace G]
      [Group Q] [TopologicalSpace Q] [TDLCSC G] [TDLCSC Q] (i : N →* G) (q : G →* Q)
      (hi : IsClosedEmbedding i) (hq : IsOpenQuotientMap q) (hiq : i.range = q.ker)
      (hQ : CompactSpace Q ∨ DiscreteTopology Q) : WesolekElementary N → WesolekElementary G
  | increasingUnion (G : Type u) [Group G] [TopologicalSpace G] [TDLCSC G] (O : ℕ → Subgroup G)
      (hO : ∀ n, IsOpen (O n : Set G)) (hm : Monotone O) (hu : ∀ g, ∃ n, g ∈ O n) :
      (∀ n, WesolekElementary (O n)) → WesolekElementary G

variable {G H : Type u} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

theorem WesolekElementary.elementary (h : WesolekElementary G) : Elementary G := by
  induction h with
  | profinite G => exact .profinite G
  | discrete G => exact .discrete G
  | extension N G Q i q hi hq hiq hQ _ ih =>
    refine .extension N G Q i q hi hq hiq ih ?_
    rcases hQ with hQ | hQ
    exacts [.profinite Q, .discrete Q]
  | increasingUnion G O hO hm hu _ ih =>
    exact (Ranked.of_directed O hO hm.directed_le hu fun n => (ih n).ranked).elementary

theorem WesolekElementary.of_normal [TDLCSC G] {N : Subgroup G} [N.Normal] (hN : IsClosed (N : Set G))
    (h : WesolekElementary N) (hq : CompactSpace (G ⧸ N) ∨ DiscreteTopology (G ⧸ N)) :
    WesolekElementary G :=
  have := TDLCSC.quotient N hN
  .extension N G (G ⧸ N) N.subtype (QuotientGroup.mk' N) hN.isClosedEmbedding_subtypeVal
    (isOpenQuotientMap_mk N) (by rw [Subgroup.range_subtype, QuotientGroup.ker_mk']) hq h

theorem WesolekElementary.of_mulEquiv [TDLCSC G] (h : WesolekElementary H) (e : H ≃* G)
    (he : Continuous e) (he' : Continuous e.symm) : WesolekElementary G := by
  let e' : H ≃ₜ G := { e.toEquiv with continuous_toFun := he, continuous_invFun := he' }
  have : TDLCSC PUnit.{u + 1} := { }
  refine .extension H G PUnit e.toMonoidHom 1 e'.isClosedEmbedding
    ⟨fun _ => ⟨1, rfl⟩, continuous_const, fun _ _ => isOpen_discrete _⟩ ?_ (.inl inferInstance) h
  rw [MonoidHom.ker_one]
  exact MonoidHom.range_eq_top.2 e.surjective

theorem wesolek_of_ranked [TDLCSC G] (h : Ranked G) : WesolekElementary G := by
  obtain ⟨α, hα⟩ := h
  induction α using WellFoundedLT.induction generalizing G with
  | _ α ih =>
  by_cases hn : Nontrivial G
  · obtain ⟨β, hβ, hG⟩ := (rankLE_iff.1 hα).2 hn
    obtain ⟨O, hO, hOc, hm, hu⟩ := exists_cg_sequence G
    refine .increasingUnion G O hO hm hu fun n => ?_
    have := TDLCSC.of_isOpen (hO n)
    have hR : WesolekElementary (Res (O n)) := ih β hβ (hG _ (hO n) (hOc n))
    -- `O n` has an open normal subgroup `M` such that `M / Res (O n)` is compact
    obtain ⟨U, hU, hUc, -⟩ := exists_compactOpen (Filter.univ_mem : Set.univ ∈ 𝓝 (1 : O n))
    obtain ⟨M, hM, hMo, hMU⟩ := exists_normal_le_mul_res (hOc n) hU hUc
    refine .of_normal (M.isClosed_of_isOpen hMo) ?_ (.inr (QuotientGroup.discreteTopology hMo))
    have := TDLCSC.of_isOpen hMo
    have hRM : Res (O n) ≤ M := fun x hx => mem_res.1 hx M hM hMo
    have hc : IsClosed ((Res (O n)).subgroupOf M : Set M) := res_closed.preimage continuous_subtype_val
    have := TDLCSC.of_isClosed hc
    refine .of_normal (N := (Res (O n)).subgroupOf M) hc ?_ (.inl ⟨?_⟩)
    · refine hR.of_mulEquiv (Subgroup.subgroupOfEquivOfLe hRM).symm ?_ ?_
      · exact (continuous_subtype_val.subtype_mk _).subtype_mk _
      · exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
    · have hK : IsCompact ((↑) ⁻¹' (U : Set (O n)) : Set M) :=
        (M.isClosed_of_isOpen hMo).isClosedEmbedding_subtypeVal.isCompact_preimage hUc
      convert hK.image (QuotientGroup.continuous_mk (N := (Res (O n)).subgroupOf M))
      symm
      rw [Set.eq_univ_iff_forall]
      intro x
      obtain ⟨m, rfl⟩ := QuotientGroup.mk_surjective x
      obtain ⟨u, hu, r, hr, h⟩ := hMU m m.2
      have hum : u ∈ M := (M.mul_mem_cancel_right (hRM hr)).1 (h ▸ m.2)
      refine ⟨⟨u, hum⟩, hu, QuotientGroup.eq.2 ?_⟩
      rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, h]
      simpa using hr
  · have := not_nontrivial_iff_subsingleton.1 hn
    exact .profinite G

/-- The two definitions of elementary groups agree. -/
theorem elementary_iff_wesolek : Elementary G ↔ WesolekElementary G :=
  ⟨fun h => have := h.tdlcsc; wesolek_of_ranked h.ranked, WesolekElementary.elementary⟩

end SimpleElementaryGroupsRank
