import Conjectures.AmenableNonElementaryGroup.Boundedness
import Conjectures.AmenableNonElementaryGroup.ClassAE

/-!
# An amenable locally compact group that is not elementary

This module formalizes the written proof in `results/amenable-non-elementary-group/PROOF.md`.

* `theorem_1` (in `Boundedness`): for every prime `p` there is a compactly generated amenable t.d.l.c.s.c.
  group that has a pro-`p` compact open subgroup and is not elementary.
* `proposition_2` (in `ClassAE`): every t.d.l.c.s.c. group in the class `𝒜ℰ` is elementary.
* `problem_9_6_negative`: not every amenable t.d.l.c.s.c. group is elementary.
* `kourovka_19_107_negative`: not every amenable locally compact group is in `𝒜ℰ`.
* `corollary_3`: either Problem 9.2 of Caprace and Monod has a negative answer, or for every prime `p` the
  class `𝒮` contains an amenable group with a pro-`p` compact open subgroup.
-/

namespace AmenableNonElementaryGroup

open Topology

/-- The answer to Problem 9.6 of Caprace and Monod is negative. -/
theorem problem_9_6_negative :
    ¬ ∀ (G : Type) [Group G] [TopologicalSpace G] [TDLCSC G], Amenable G → Elementary G := by
  intro h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨G, _, _, _, -, hG, -, hE⟩ := theorem_1 2
  exact hE (h G hG)

/-- The answer to Problem 19.107 of the Kourovka Notebook is negative. -/
theorem kourovka_19_107_negative :
    ¬ ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
      [T2Space G], Amenable G → AE G :=
  fun h => problem_9_6_negative fun G _ _ _ hG => proposition_2 G (h G hG)

/-- A topological group is topologically simple if it is nontrivial and has no closed normal subgroups other
than the trivial subgroup and the whole group. -/
def TopologicallySimple (S : Type*) [Group S] [TopologicalSpace S] : Prop :=
  Nontrivial S ∧ ∀ N : Subgroup S, N.Normal → IsClosed (N : Set S) → N = ⊥ ∨ N = ⊤

/-- The class `𝒮` of non-discrete, compactly generated, topologically simple t.d.l.c. groups. -/
structure ClassS (S : Type*) [Group S] [TopologicalSpace S] : Prop where
  tdlc : TDLC S
  not_discrete : ¬ DiscreteTopology S
  cg : CG S
  simple : TopologicallySimple S

/-- The positive answer to Problem 9.2 of Caprace and Monod: every non-elementary t.d.l.c.s.c. group `G` has
closed subgroups `K ⊴ H` with `H/K ∈ 𝒮`. -/
def Problem92 : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [TDLCSC G], ¬ Elementary G →
    ∃ (H : Subgroup G) (K : Subgroup H) (_ : K.Normal), IsClosed (H : Set G) ∧
      IsClosed (K : Set H) ∧ ClassS (H ⧸ K)

/-- **Corollary 3.** Either Problem 9.2 has a negative answer, or for every prime `p` the class `𝒮` contains
an amenable group with a pro-`p` compact open subgroup. -/
theorem corollary_3 :
    ¬ Problem92 ∨ ∀ p : ℕ, p.Prime → ∃ (S : Type) (_ : Group S) (_ : TopologicalSpace S)
      (_ : IsTopologicalGroup S), ClassS S ∧ Amenable S ∧
        ∃ V : Subgroup S, IsOpen (V : Set S) ∧ IsCompact (V : Set S) ∧ ProP p V := by
  refine or_iff_not_imp_left.2 fun h p hp => ?_
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨G, _, _, _, -, hG, ⟨V, hV, -, hVp⟩, hE⟩ := theorem_1 p
  obtain ⟨H, K, _, hH, hK, hS⟩ := not_not.1 h G hE
  have : TDLCSC H := .of_isClosed hH
  have := hS.tdlc
  have hq := isOpenQuotientMap_mk K
  refine ⟨H ⧸ K, _, _, inferInstance, hS, (hG.subgroup hH).of_quotient _ hq, ?_⟩
  -- a pro-`p` compact open subgroup of `H` and its image in `H ⧸ K`
  let W : Subgroup H := V.subgroupOf H
  have hW : IsOpen (W : Set H) := hV.preimage continuous_subtype_val
  have : TDLC V := .of_isOpen hV
  have : TDLC W := .of_isOpen hW
  have hWp : ProP p W := by
    refine hVp.of_isClosedEmbedding ((H.subtype.comp W.subtype).codRestrict V fun x => x.2)
      (.of_comp IsEmbedding.subtypeVal (hH.isClosedEmbedding_subtypeVal.comp ?_))
    exact (Subgroup.isClosed_of_isOpen _ hW).isClosedEmbedding_subtypeVal
  have hWK : IsOpen (W.map (QuotientGroup.mk' K) : Set (H ⧸ K)) := isOpen_map hq.isOpenMap hW
  have hp' : ProP p (W.map (QuotientGroup.mk' K)) :=
    hWp.of_surjective ((QuotientGroup.mk' K).subgroupMap W)
      ((hq.continuous.comp continuous_subtype_val).subtype_mk _)
      ((QuotientGroup.mk' K).subgroupMap_surjective W)
  exact ⟨_, hWK, isCompact_iff_compactSpace.2 hp'.compact, hp'⟩

open Topology


/-- A group with a continuous injective homomorphism to a ranked group in another universe is ranked. -/
theorem RankLE.ranked_of_injective {α : Ordinal.{u}} {G : Type u} [Group G] [TopologicalSpace G]
    [TDLC G] (h : RankLE α G) {H : Type v} [Group H] [TopologicalSpace H] (ψ : H →* G)
    (hψ : Continuous ψ) (hinj : Function.Injective ψ) : Ranked H := by
  induction α using WellFoundedLT.induction generalizing G H with
  | _ α ih =>
  refine ranked_iff.2 fun hn O hO hOc => ?_
  obtain ⟨β, hβ, hG⟩ := (rankLE_iff.1 h).2 hinj.nontrivial
  obtain ⟨C, hC, hCO⟩ := hOc.exists_subset
  obtain ⟨P, hP, hPc, hCP⟩ := exists_cg_open (hC.image hψ)
  have hOP : ∀ x ∈ O, ψ x ∈ P := by
    have : O ≤ P.comap ψ := by
      rw [← hCO, Subgroup.closure_le]
      exact fun x hx => hCP ⟨x, hx, rfl⟩
    exact this
  let f : O →* P := (ψ.comp O.subtype).codRestrict P fun x => hOP x x.2
  have hf : Continuous f := (hψ.comp continuous_subtype_val).subtype_mk _
  have : TDLC P := TDLC.of_isOpen hP
  refine ih β hβ (hG P hP hPc)
    ((f.comp (Res O).subtype).codRestrict (Res P) fun x => res_map hf x.2)
    ((hf.comp continuous_subtype_val).subtype_mk _) fun x y hxy => ?_
  have : ψ x = ψ y := congrArg (fun z : Res P => ((z : P) : G)) hxy
  exact Subtype.ext (Subtype.ext (hinj this))

/-- (E1) for groups in different universes. -/
theorem Elementary.of_injective' {G : Type u} [Group G] [TopologicalSpace G] (h : Elementary G)
    {H : Type v} [Group H] [TopologicalSpace H] [TDLCSC H] (ψ : H →* G) (hψ : Continuous ψ)
    (hinj : Function.Injective ψ) : Elementary H :=
  have := h.tdlcsc
  have ⟨_, hα⟩ := h.ranked
  (hα.ranked_of_injective ψ hψ hinj).elementary

/-- Theorem 1 in every universe. -/
theorem theorem_1_universe (p : ℕ) [Fact p.Prime] :
    ∃ (G : Type u) (_ : Group G) (_ : TopologicalSpace G) (_ : TDLCSC G), CG G ∧ Amenable G ∧
      (∃ V : Subgroup G, IsOpen (V : Set G) ∧ IsCompact (V : Set G) ∧ ProP p V) ∧
        ¬ Elementary G := by
  obtain ⟨G, _, _, _, hc, ha, ⟨V, hV, hVc, hVp⟩, hE⟩ := theorem_1 p
  let d : ULift.{u} G →* G := MulEquiv.ulift.toMonoidHom
  let e : G →* ULift.{u} G := MulEquiv.ulift.symm.toMonoidHom
  have hd : IsClosedEmbedding d := Homeomorph.ulift.isClosedEmbedding
  have he : Continuous e := Homeomorph.ulift.symm.continuous
  have : IsTopologicalGroup (ULift.{u} G) := hd.isInducing.isTopologicalGroup d
  have : TDLCSC (ULift.{u} G) := .of_isClosedEmbedding d hd
  have hV' : IsClosed (V.comap d : Set (ULift.{u} G)) := (V.isClosed_of_isOpen hV).preimage hd.continuous
  have : TDLC V := .of_isOpen hV
  refine ⟨ULift.{u} G, _, _, inferInstance, hc.of_surjective e he fun x => ⟨x.down, rfl⟩,
    ha.of_isClosedEmbedding d hd, ⟨V.comap d, hV.preimage hd.continuous, hd.isCompact_preimage hVc, ?_⟩,
    fun h => hE (h.of_injective' e he fun x y h => congrArg ULift.down h)⟩
  refine hVp.of_isClosedEmbedding ((d.comp (V.comap d).subtype).codRestrict V fun x => x.2) ?_
  exact .of_comp IsEmbedding.subtypeVal (hd.comp hV'.isClosedEmbedding_subtypeVal)

/-- The negative answer to Problem 9.6 in every universe. -/
theorem problem_9_6_negative_universe :
    ¬ ∀ (G : Type u) [Group G] [TopologicalSpace G] [TDLCSC G], Amenable G → Elementary G := by
  intro h
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨G, _, _, _, -, hG, -, hE⟩ := theorem_1_universe.{u} 2
  exact hE (h G hG)

/-- The negative answer to Problem 19.107 in every universe. -/
theorem kourovka_19_107_negative_universe :
    ¬ ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
      [T2Space G], Amenable G → AE G :=
  fun h => problem_9_6_negative_universe fun G _ _ _ hG => proposition_2 G (h G hG)

end AmenableNonElementaryGroup
