import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Algebra.Group.Pointwise
import Mathlib.Topology.Separation.Regular
import Mathlib.Tactic.Group

/-!
# Totally disconnected locally compact groups

`TDLC G` and `TDLCSC G` say that `G` is a totally disconnected locally compact Hausdorff group, and
that it is also second countable.  `CG G` says that `G` is compactly generated and `Res G` is the
intersection of all open normal subgroups.  The file proves the facts about `Res` on which the
theory of the decomposition rank rests: `res_quotient_le` (the residual of a quotient of a compactly
generated group is the closure of the image of the residual) and `res_cocompact` (the residual does
not change when a normal subgroup is extended by a compact open subgroup).
-/

namespace AmenableNonElementaryGroup

open Topology Pointwise

universe u v

/-- A totally disconnected locally compact Hausdorff group. -/
class TDLC (G : Type u) [Group G] [TopologicalSpace G] : Prop extends
  IsTopologicalGroup G, LocallyCompactSpace G, T2Space G, TotallyDisconnectedSpace G

/-- A totally disconnected locally compact second countable Hausdorff group. -/
class TDLCSC (G : Type u) [Group G] [TopologicalSpace G] : Prop extends
  TDLC G, SecondCountableTopology G

/-- A topological group is compactly generated if some compact subset generates it. -/
def CG (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  ∃ C : Set G, IsCompact C ∧ Subgroup.closure C = ⊤

/-- The intersection of all open normal subgroups. -/
def Res (G : Type u) [Group G] [TopologicalSpace G] : Subgroup G :=
  sInf {N | N.Normal ∧ IsOpen (N : Set G)}

section Basic

variable {G : Type u} [Group G] [TopologicalSpace G]
variable {H : Type v} [Group H] [TopologicalSpace H]

theorem mem_res {g : G} : g ∈ Res G ↔ ∀ N : Subgroup G, N.Normal → IsOpen (N : Set G) → g ∈ N := by
  simp [Res, Subgroup.mem_sInf]

instance res_normal : (Res G).Normal :=
  ⟨fun n hn g => mem_res.2 fun N hN ho => hN.conj_mem n (mem_res.1 hn N hN ho) g⟩

theorem res_closed [IsTopologicalGroup G] : IsClosed (Res G : Set G) := by
  rw [Res, Subgroup.coe_sInf]
  exact isClosed_biInter fun N hN => Subgroup.isClosed_of_isOpen N hN.2

theorem res_map {ψ : H →* G} (hψ : Continuous ψ) {h : H} (hh : h ∈ Res H) : ψ h ∈ Res G :=
  mem_res.2 fun N hN ho => mem_res.1 hh (N.comap ψ) (hN.comap ψ) (ho.preimage hψ)

theorem exists_compactOpen [TDLC G] {W : Set G} (hW : W ∈ 𝓝 (1 : G)) :
    ∃ U : Subgroup G, IsOpen (U : Set G) ∧ IsCompact (U : Set G) ∧ (U : Set G) ⊆ W := by
  obtain ⟨K, hK, hKW, hKc⟩ := local_compact_nhds hW
  obtain ⟨C, ⟨hC, h1⟩, hCK⟩ := (nhds_basis_isClopen (1 : G)).mem_iff.1 hK
  have hCc : IsCompact C := hKc.of_isClosed_subset hC.isClosed hCK
  obtain ⟨V, hV, hCV⟩ := compact_open_separated_mul_right hCc hC.isOpen (subset_refl C)
  let U : Subgroup G := Subgroup.closure (V ∩ V⁻¹)
  have hVV : V ∩ V⁻¹ ∈ 𝓝 (1 : G) := Filter.inter_mem hV (inv_mem_nhds_one G hV)
  have hU : IsOpen (U : Set G) :=
    U.isOpen_of_mem_nhds (g := 1) (Filter.mem_of_superset hVV Subgroup.subset_closure)
  have key : ∀ z ∈ U, ∀ c ∈ C, c * z⁻¹ ∈ C ∧ c * z ∈ C := by
    intro z hz
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hz
    · exact fun x hx c hc => ⟨hCV (Set.mul_mem_mul hc hx.2), hCV (Set.mul_mem_mul hc hx.1)⟩
    · simp
    · intro x y _ _ hx hy c hc
      rw [mul_inv_rev, ← mul_assoc, ← mul_assoc]
      exact ⟨(hx _ (hy _ hc).1).1, (hy _ (hx _ hc).2).2⟩
    · intro x _ h c hc
      rw [inv_inv]
      exact ⟨(h c hc).2, (h c hc).1⟩
  have hUC : (U : Set G) ⊆ C := fun g hg => by simpa using (key g hg 1 h1).2
  exact ⟨U, hU, hCc.of_isClosed_subset (U.isClosed_of_isOpen hU) hUC, hUC.trans (hCK.trans hKW)⟩

theorem cg_closure {C : Set G} (hC : IsCompact C) : CG (Subgroup.closure C) := by
  refine ⟨((↑) : Subgroup.closure C → G) ⁻¹' C, ?_, Subgroup.closure_closure_coe_preimage⟩
  refine IsInducing.subtypeVal.isCompact_preimage' hC ?_
  rw [Subtype.range_coe]
  exact Subgroup.subset_closure

theorem CG.exists_subset {O : Subgroup G} (hO : CG O) :
    ∃ C : Set G, IsCompact C ∧ Subgroup.closure C = O := by
  obtain ⟨C, hC, h⟩ := hO
  refine ⟨(↑) '' C, hC.image continuous_subtype_val, ?_⟩
  have := MonoidHom.map_closure O.subtype C
  rw [h, ← MonoidHom.range_eq_map, Subgroup.range_subtype] at this
  exact this.symm

theorem CG.of_surjective (h : CG G) (q : G →* H) (hq : Continuous q) (hs : Function.Surjective q) :
    CG H := by
  obtain ⟨C, hC, hg⟩ := h
  exact ⟨q '' C, hC.image hq, by
    rw [← MonoidHom.map_closure, hg, ← MonoidHom.range_eq_map, MonoidHom.range_eq_top.2 hs]⟩

theorem CG.of_compact [CompactSpace G] : CG G := ⟨Set.univ, isCompact_univ, by simp⟩

/-- Every compact set lies in a compactly generated open subgroup. -/
theorem exists_cg_open [TDLC G] {C : Set G} (hC : IsCompact C) :
    ∃ P : Subgroup G, IsOpen (P : Set G) ∧ CG P ∧ C ⊆ P := by
  obtain ⟨U, hU, hUc, -⟩ := exists_compactOpen (Filter.univ_mem : Set.univ ∈ 𝓝 (1 : G))
  refine ⟨Subgroup.closure (C ∪ U), ?_, cg_closure (hC.union hUc),
    Set.subset_union_left.trans Subgroup.subset_closure⟩
  exact Subgroup.isOpen_mono (H₁ := U)
    (fun x hx => Subgroup.subset_closure (Or.inr hx)) hU

end Basic

section Instances

variable {G : Type u} [Group G] [TopologicalSpace G] {H : Type v} [Group H] [TopologicalSpace H]

theorem TDLC.of_isClosed [TDLC G] {A : Subgroup G} (hA : IsClosed (A : Set G)) : TDLC A :=
  { toLocallyCompactSpace := hA.isClosedEmbedding_subtypeVal.locallyCompactSpace }

theorem TDLCSC.of_isClosed [TDLCSC G] {A : Subgroup G} (hA : IsClosed (A : Set G)) : TDLCSC A :=
  { toTDLC := TDLC.of_isClosed hA
    toSecondCountableTopology := TopologicalSpace.Subtype.secondCountableTopology _ }

theorem TDLCSC.of_isOpen [TDLCSC G] {A : Subgroup G} (hA : IsOpen (A : Set G)) : TDLCSC A :=
  TDLCSC.of_isClosed (A.isClosed_of_isOpen hA)

theorem TDLC.of_isOpen [TDLC G] {A : Subgroup G} (hA : IsOpen (A : Set G)) : TDLC A :=
  TDLC.of_isClosed (A.isClosed_of_isOpen hA)

instance [TDLC G] : TDLC (Res G) := TDLC.of_isClosed res_closed
instance [TDLCSC G] : TDLCSC (Res G) := TDLCSC.of_isClosed res_closed

theorem TDLCSC.of_isClosedEmbedding [IsTopologicalGroup H] [TDLCSC G] (i : H →* G)
    (hi : IsClosedEmbedding i) : TDLCSC H :=
  { toLocallyCompactSpace := hi.locallyCompactSpace
    toT2Space := hi.isEmbedding.t2Space
    toTotallyDisconnectedSpace :=
      ⟨hi.isEmbedding.isTotallyDisconnected (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩
    toSecondCountableTopology := hi.isEmbedding.secondCountableTopology }

theorem totallyDisconnected_of_subgroups [IsTopologicalGroup G] [T2Space G]
    (h : ∀ W ∈ 𝓝 (1 : G), ∃ U : Subgroup G, IsOpen (U : Set G) ∧ (U : Set G) ⊆ W) :
    TotallyDisconnectedSpace G := by
  suffices TotallySeparatedSpace G from inferInstance
  rw [totallySeparatedSpace_iff_exists_isClopen]
  intro x y hxy
  have h1 : {x⁻¹ * y}ᶜ ∈ 𝓝 (1 : G) :=
    isOpen_compl_singleton.mem_nhds fun h => hxy (by simpa using (inv_mul_eq_one.1 h.symm))
  obtain ⟨U, hU, hUW⟩ := h _ h1
  have hUc : IsClopen (U : Set G) := ⟨U.isClosed_of_isOpen hU, hU⟩
  exact ⟨(fun z => x⁻¹ * z) ⁻¹' U, IsClopen.preimage hUc (continuous_const_mul _),
    by simp [U.one_mem], fun hy => hUW hy rfl⟩

theorem isOpen_map {q : G →* H} (hq : IsOpenMap q) {U : Subgroup G} (hU : IsOpen (U : Set G)) :
    IsOpen (U.map q : Set H) := by
  rw [Subgroup.coe_map]; exact hq _ hU

/-- A Hausdorff quotient of a totally disconnected locally compact group is again one. -/
theorem TDLC.of_quotient [TDLC G] [IsTopologicalGroup H] [T2Space H] (q : G →* H)
    (hq : IsOpenQuotientMap q) : TDLC H :=
  { toLocallyCompactSpace := hq.locallyCompactSpace
    toTotallyDisconnectedSpace := totallyDisconnected_of_subgroups fun W hW => by
      have : q ⁻¹' W ∈ 𝓝 (1 : G) := hq.continuous.continuousAt.preimage_mem_nhds (by simpa using hW)
      obtain ⟨U, hU, -, hUW⟩ := exists_compactOpen this
      refine ⟨U.map q, isOpen_map hq.isOpenMap hU, ?_⟩
      rintro _ ⟨u, hu, rfl⟩
      exact hUW hu }

theorem TDLCSC.of_quotient [TDLCSC G] [IsTopologicalGroup H] [T2Space H] (q : G →* H)
    (hq : IsOpenQuotientMap q) : TDLCSC H :=
  { toTDLC := TDLC.of_quotient q hq
    toSecondCountableTopology := hq.secondCountableTopology }

theorem isOpenQuotientMap_mk [IsTopologicalGroup G] (N : Subgroup G) [N.Normal] :
    IsOpenQuotientMap (QuotientGroup.mk' N) :=
  ⟨QuotientGroup.mk'_surjective N, QuotientGroup.continuous_mk, QuotientGroup.isOpenMap_coe⟩

theorem TDLCSC.quotient [TDLCSC G] (N : Subgroup G) [N.Normal] (hN : IsClosed (N : Set G)) :
    TDLCSC (G ⧸ N) :=
  have : IsClosed (N : Set G) := hN
  have : T2Space (G ⧸ N) := inferInstance
  TDLCSC.of_quotient (QuotientGroup.mk' N) (isOpenQuotientMap_mk N)

end Instances

section Residual

variable {G : Type u} [Group G] [TopologicalSpace G] {H : Type v} [Group H] [TopologicalSpace H]

/-- In a profinite group the open normal subgroups intersect trivially. -/
theorem res_eq_bot_of_compact [TDLC G] [CompactSpace G] : Res G = ⊥ := by
  rw [eq_bot_iff]
  intro g hg
  by_contra h
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (x := g)) (fun h' => h h'.symm)
  exact hN (mem_res.1 hg N.toSubgroup inferInstance N.isOpen') rfl

theorem res_eq_bot_of_discrete [DiscreteTopology G] : Res G = ⊥ := by
  rw [eq_bot_iff]
  exact fun g hg => mem_res.1 hg ⊥ inferInstance (isOpen_discrete _)

/-- An open normal subgroup inside `U ⬝ Res G`, for a compactly generated group `G`. -/
theorem exists_normal_le_mul_res [TDLC G] (hG : CG G) {U : Subgroup G} (hU : IsOpen (U : Set G))
    (hUc : IsCompact (U : Set G)) :
    ∃ M : Subgroup G, M.Normal ∧ IsOpen (M : Set G) ∧ ∀ m ∈ M, ∃ u ∈ U, ∃ r ∈ Res G, m = u * r := by
  obtain ⟨S, hS, hSg⟩ := hG
  let UR : Subgroup G := U ⊔ Res G
  have hUR : IsOpen (UR : Set G) := Subgroup.isOpen_mono le_sup_left hU
  have memUR : ∀ x ∈ UR, ∃ u ∈ U, ∃ r ∈ Res G, u * r = x := fun x hx =>
    Subgroup.mem_sup_of_normal_right.1 hx
  let C : Set G := (fun p : G × G => p.1 * p.2 * p.1⁻¹) '' ((S ∪ S⁻¹) ×ˢ (U : Set G))
  have hC : IsCompact C := ((hS.union hS.inv).prod hUc).image (by fun_prop)
  let ι := {N : Subgroup G // N.Normal ∧ IsOpen (N : Set G)}
  have : Nonempty ι := ⟨⊤, inferInstance, isOpen_univ⟩
  obtain ⟨⟨N, hN, hNo⟩, hNC⟩ : ∃ N : ι, C ∩ (UR : Set G)ᶜ ∩ (N.1 : Set G) = ∅ := by
    simp_rw [← Set.disjoint_iff_inter_eq_empty]
    refine IsCompact.elim_directed_family_closed (hC.inter_right hUR.isClosed_compl)
      (fun N : ι => (N.1 : Set G)) (fun N => N.1.isClosed_of_isOpen N.2.2) ?_ ?_
    · rw [Set.disjoint_iff_inter_eq_empty, Set.eq_empty_iff_forall_notMem]
      rintro x ⟨⟨-, hx⟩, hx'⟩
      refine hx (Subgroup.mem_sup_right (mem_res.2 fun N hN ho => ?_))
      exact Set.mem_iInter.1 hx' ⟨N, hN, ho⟩
    · intro N N'
      have := N.2.1
      have := N'.2.1
      exact ⟨⟨N.1 ⊓ N'.1, inferInstance, N.2.2.inter N'.2.2⟩, Set.inter_subset_left,
        Set.inter_subset_right⟩
  have hRN : Res G ≤ N := fun r hr => mem_res.1 hr N hN hNo
  have conj : ∀ s ∈ S ∪ S⁻¹, ∀ x ∈ N ⊓ UR, s * x * s⁻¹ ∈ N ⊓ UR := by
    rintro s hs x ⟨hxN, hx⟩
    refine ⟨hN.conj_mem x hxN s, ?_⟩
    obtain ⟨u, hu, r, hr, rfl⟩ := memUR x hx
    have huN : u ∈ N := (N.mul_mem_cancel_right (hRN hr)).1 hxN
    have h1 : s * u * s⁻¹ ∈ UR := by
      by_contra h
      have : s * u * s⁻¹ ∈ C ∩ (UR : Set G)ᶜ ∩ (N : Set G) :=
        ⟨⟨⟨(s, u), ⟨hs, hu⟩, rfl⟩, h⟩, hN.conj_mem u huN s⟩
      rw [hNC] at this
      exact this
    have h2 : s * r * s⁻¹ ∈ UR := Subgroup.mem_sup_right (res_normal.conj_mem r hr s)
    have := UR.mul_mem h1 h2
    have e : s * (u * r) * s⁻¹ = s * u * s⁻¹ * (s * r * s⁻¹) := by group
    exact e ▸ this
  have hall : ∀ g : G, (∀ x ∈ N ⊓ UR, g * x * g⁻¹ ∈ N ⊓ UR) ∧ ∀ x ∈ N ⊓ UR, g⁻¹ * x * g ∈ N ⊓ UR := by
    intro g
    have hg : g ∈ Subgroup.closure S := by rw [hSg]; trivial
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
    · intro s hs
      refine ⟨conj s (Or.inl hs), fun x hx => ?_⟩
      simpa using conj s⁻¹ (Or.inr (Set.inv_mem_inv.2 hs)) x hx
    · simp
    · rintro a b - - ⟨ha, ha'⟩ ⟨hb, hb'⟩
      refine ⟨fun x hx => ?_, fun x hx => ?_⟩
      · simpa [mul_assoc] using ha _ (hb x hx)
      · simpa [mul_assoc] using hb' _ (ha' x hx)
    · rintro a - ⟨ha, ha'⟩
      exact ⟨fun x hx => by simpa using ha' x hx, fun x hx => by simpa using ha x hx⟩
  refine ⟨N ⊓ UR, ⟨fun x hx g => (hall g).1 x hx⟩, hNo.inter hUR, ?_⟩
  rintro m ⟨-, hm⟩
  obtain ⟨u, hu, r, hr, h⟩ := memUR m hm
  exact ⟨u, hu, r, hr, h.symm⟩

/-- The residual of a quotient of a compactly generated group lies in the closure of the image of
the residual. -/
theorem res_quotient_le [TDLC G] (hG : CG G) [IsTopologicalGroup H] (q : G →* H)
    (hq : IsOpenQuotientMap q) {h : H} (hh : h ∈ Res H) :
    h ∈ closure (q '' (Res G : Set G)) := by
  rw [mem_closure_iff_nhds]
  intro W hW
  have : (fun x => (q x)⁻¹ * h) ⁻¹' W ∈ 𝓝 (1 : G) := by
    refine ContinuousAt.preimage_mem_nhds ?_ (by simpa using hW)
    exact ((hq.continuous.inv).mul continuous_const).continuousAt
  obtain ⟨U, hU, hUc, hUW⟩ := exists_compactOpen this
  obtain ⟨M, hM, hMo, hMU⟩ := exists_normal_le_mul_res hG hU hUc
  have := hM.map q hq.surjective
  obtain ⟨m, hm, rfl⟩ := mem_res.1 hh (M.map q) this (isOpen_map hq.isOpenMap hMo)
  obtain ⟨u, hu, r, hr, rfl⟩ := hMU m hm
  have h1 := hUW hu
  simp only [Set.mem_preimage, map_mul, inv_mul_cancel_left] at h1
  exact ⟨q r, h1, r, hr, rfl⟩

/-- Let `G = R U` with a closed normal subgroup `R` and a compact open subgroup `U`.  Every compactly
generated open subgroup `O` of `G` has its residual in the residual of a compactly generated open
subgroup `A` of `R`. -/
theorem res_cocompact [TDLC G] {R : Subgroup G} (hRn : R.Normal) (hR : IsClosed (R : Set G))
    {U : Subgroup G} (hU : IsOpen (U : Set G)) (hUc : IsCompact (U : Set G))
    (hRU : ∀ g : G, ∃ r ∈ R, r⁻¹ * g ∈ U) {O : Subgroup G} (hO : CG O) :
    ∃ A : Subgroup R, IsOpen (A : Set R) ∧ CG A ∧
      ∀ x : O, x ∈ Res O → ∃ y : A, y ∈ Res A ∧ ((y : R) : G) = x := by
  obtain ⟨C, hC, hCO⟩ := hO.exists_subset
  choose ρ hρR hρU using hRU
  -- finitely many cosets of `U` with representatives in `R` cover `C`
  obtain ⟨F, hF⟩ : ∃ F : Finset G, C ⊆ ⋃ g ∈ F, {x | (ρ g)⁻¹ * x ∈ U} :=
    hC.elim_finite_subcover (fun g => {x | (ρ g)⁻¹ * x ∈ U})
      (fun g => hU.preimage (continuous_const_mul _))
      (fun x _ => Set.mem_iUnion.2 ⟨x, hρU x⟩) |>.imp fun F h => by simpa using h
  let K : Set G := (fun p : G × G => p.1 * p.2 * p.1⁻¹) '' ((U : Set G) ×ˢ (ρ '' F)) ∪
    ((U : Set G) ∩ R)
  have hK : IsCompact K :=
    ((hUc.prod (F.finite_toSet.image ρ).isCompact).image (by fun_prop)).union (hUc.inter_right hR)
  have hKR : K ⊆ R := by
    rintro _ (⟨⟨u, _⟩, ⟨-, g, -, rfl⟩, rfl⟩ | hx)
    · exact hRn.conj_mem _ (hρR g) u
    · exact hx.2
  let A' : Subgroup G := Subgroup.closure K
  have hA'R : A' ≤ R := (Subgroup.closure_le _).2 hKR
  have hUA : ∀ u ∈ U, ∀ a ∈ A', u * a * u⁻¹ ∈ A' := by
    intro u hu a ha
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ ha
    · rintro _ (⟨⟨v, x⟩, ⟨hv, hx⟩, rfl⟩ | hx)
      · refine Subgroup.subset_closure (Or.inl ⟨(u * v, x), ⟨U.mul_mem hu hv, hx⟩, ?_⟩)
        simp [mul_assoc]
      · exact Subgroup.subset_closure
          (Or.inr ⟨U.mul_mem (U.mul_mem hu hx.1) (U.inv_mem hu), hRn.conj_mem _ hx.2 u⟩)
    · simp
    · intro x y _ _ hx hy
      have := A'.mul_mem hx hy
      rwa [show u * x * u⁻¹ * (u * y * u⁻¹) = u * (x * y) * u⁻¹ by group] at this
    · intro x _ hx
      have := A'.inv_mem hx
      rwa [show (u * x * u⁻¹)⁻¹ = u * x⁻¹ * u⁻¹ by group] at this
  have hUR : ∀ x ∈ U, x ∈ R → x ∈ A' := fun x hx hx' => Subgroup.subset_closure (Or.inr ⟨hx, hx'⟩)
  -- the open subgroup `O' = A' U`
  let O' : Subgroup G :=
    { carrier := {x | ∃ a ∈ A', a⁻¹ * x ∈ U}
      one_mem' := ⟨1, A'.one_mem, by simp [U.one_mem]⟩
      mul_mem' := by
        rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
        refine ⟨a * ((a⁻¹ * x) * b * (a⁻¹ * x)⁻¹), A'.mul_mem ha (hUA _ hx b hb), ?_⟩
        have := U.mul_mem hx hy
        rwa [show a⁻¹ * x * (b⁻¹ * y) = (a * ((a⁻¹ * x) * b * (a⁻¹ * x)⁻¹))⁻¹ * (x * y) by
          group] at this
      inv_mem' := by
        rintro x ⟨a, ha, hx⟩
        have hx' := U.inv_mem hx
        refine ⟨(a⁻¹ * x)⁻¹ * a⁻¹ * (a⁻¹ * x)⁻¹⁻¹, hUA _ hx' _ (A'.inv_mem ha), ?_⟩
        rwa [show (a⁻¹ * x)⁻¹ = ((a⁻¹ * x)⁻¹ * a⁻¹ * (a⁻¹ * x)⁻¹⁻¹)⁻¹ * x⁻¹ by group] at hx' }
  have hUO' : U ≤ O' := fun u hu => ⟨1, A'.one_mem, by simpa using hu⟩
  have hAO' : A' ≤ O' := fun a ha => ⟨a, ha, by simp [U.one_mem]⟩
  have hOO' : O ≤ O' := by
    rw [← hCO, Subgroup.closure_le]
    intro x hx
    obtain ⟨g, hg, hx⟩ : ∃ g ∈ F, (ρ g)⁻¹ * x ∈ U := by simpa using hF hx
    exact ⟨ρ g, Subgroup.subset_closure (Or.inl ⟨(1, ρ g), ⟨U.one_mem, g, hg, rfl⟩, by simp⟩), hx⟩
  refine ⟨A'.subgroupOf R, ?_, ?_, fun x hx => ?_⟩
  · refine Subgroup.isOpen_mono (H₁ := U.subgroupOf R) (fun y hy => hUR y hy y.2)
      (hU.preimage continuous_subtype_val)
  · exact (cg_closure hK).of_surjective (Subgroup.subgroupOfEquivOfLe hA'R).symm.toMonoidHom
      (by
        refine Continuous.subtype_mk (Continuous.subtype_mk continuous_subtype_val _) _)
      (Subgroup.subgroupOfEquivOfLe hA'R).symm.surjective
  -- the residual
  have hx' : Subgroup.inclusion hOO' x ∈ Res O' :=
    res_map (ψ := Subgroup.inclusion hOO') (continuous_inclusion hOO') hx
  suffices key : ∀ N : Subgroup (A'.subgroupOf R), N.Normal →
      IsOpen (N : Set (A'.subgroupOf R)) → ∃ y ∈ N, ((y : R) : G) = x by
    obtain ⟨y, -, hy⟩ := key ⊤ inferInstance isOpen_univ
    refine ⟨y, mem_res.2 fun N hN hNo => ?_, hy⟩
    obtain ⟨y', hy', h⟩ := key N hN hNo
    rwa [show y = y' from Subtype.ext (Subtype.ext (hy.trans h.symm))]
  intro N hN hNo
  -- `N^U`, as a subgroup of `G`
  let j : A'.subgroupOf R →* G := R.subtype.comp (A'.subgroupOf R).subtype
  have hj : Function.Injective j := Subtype.val_injective.comp Subtype.val_injective
  let N₁ : Subgroup G := N.map j
  have hN₁A : N₁ ≤ A' := by rintro _ ⟨y, -, rfl⟩; exact y.2
  have hN₁n : ∀ a ∈ A', ∀ n ∈ N₁, a * n * a⁻¹ ∈ N₁ := by
    rintro a ha _ ⟨y, hy, rfl⟩
    exact ⟨⟨⟨a, hA'R ha⟩, ha⟩ * y * ⟨⟨a, hA'R ha⟩, ha⟩⁻¹, hN.conj_mem y hy _, rfl⟩
  let M : Subgroup G := ⨅ u : U, N₁.comap (MulAut.conj (u : G)).toMonoidHom
  have memM : ∀ x, x ∈ M ↔ ∀ u ∈ U, u * x * u⁻¹ ∈ N₁ := by
    intro x
    simp [M, Subgroup.mem_iInf]
  have hMN : M ≤ N₁ := fun x hx => by simpa using (memM x).1 hx 1 U.one_mem
  have hMU : ∀ u ∈ U, ∀ m ∈ M, u * m * u⁻¹ ∈ M := fun u hu m hm => (memM _).2 fun v hv => by
    have := (memM m).1 hm (v * u) (U.mul_mem hv hu)
    rwa [show v * (u * m * u⁻¹) * v⁻¹ = v * u * m * (v * u)⁻¹ by group]
  have hMA : ∀ a ∈ A', ∀ m ∈ M, a * m * a⁻¹ ∈ M := fun a ha m hm => (memM _).2 fun v hv => by
    have := hN₁n _ (hUA v hv a ha) _ ((memM m).1 hm v hv)
    rwa [show v * (a * m * a⁻¹) * v⁻¹ = v * a * v⁻¹ * (v * m * v⁻¹) * (v * a * v⁻¹)⁻¹ by group]
  -- a small open subgroup `V`, normal in `U`, that meets `R` inside `M`
  obtain ⟨V, hVo, hVU, hVn, hVM⟩ : ∃ V : Subgroup G, IsOpen (V : Set G) ∧ V ≤ U ∧
      (∀ u ∈ U, ∀ v ∈ V, u * v * u⁻¹ ∈ V) ∧ ∀ v ∈ V, v ∈ R → v ∈ M := by
    obtain ⟨W₀, hW₀, hW₀'⟩ := isOpen_induced_iff.1 hNo
    obtain ⟨W, hW, hWW⟩ := isOpen_induced_iff.1 hW₀
    have h1W : (1 : G) ∈ W := by
      have h1 : (1 : R) ∈ W₀ := by
        have : (1 : A'.subgroupOf R) ∈ Subtype.val ⁻¹' W₀ := by rw [hW₀']; exact N.one_mem
        exact this
      rw [← hWW] at h1
      exact h1
    have : CompactSpace U := isCompact_iff_compactSpace.1 hUc
    obtain ⟨V, hV⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (G := U) (hW.preimage continuous_subtype_val) h1W
    have hVN : ∀ v : U, v ∈ V → (v : G) ∈ R → (v : G) ∈ N₁ := by
      intro v hv hvR
      have hvA : (v : G) ∈ A' := hUR v v.2 hvR
      refine ⟨⟨⟨v, hvR⟩, hvA⟩, ?_, rfl⟩
      have : (⟨⟨v, hvR⟩, hvA⟩ : A'.subgroupOf R) ∈ Subtype.val ⁻¹' W₀ := by
        rw [← hWW]
        exact hV hv
      rwa [hW₀'] at this
    refine ⟨V.toSubgroup.map U.subtype, ?_, ?_, ?_, ?_⟩
    · rw [Subgroup.coe_map]
      exact hU.isOpenMap_subtype_val _ V.isOpen'
    · rintro _ ⟨v, -, rfl⟩
      exact v.2
    · rintro u hu _ ⟨v, hv, rfl⟩
      exact ⟨⟨u, hu⟩ * v * ⟨u, hu⟩⁻¹, V.isNormal'.conj_mem v hv _, rfl⟩
    · rintro _ ⟨v, hv, rfl⟩ hvR
      exact (memM _).2 fun u hu => hVN (⟨u, hu⟩ * v * ⟨u, hu⟩⁻¹) (V.isNormal'.conj_mem v hv _)
        (hRn.conj_mem _ hvR u)
  have hMc : IsClosed (M : Set G) := by
    have ho : IsOpen (M.subgroupOf R : Set R) :=
      Subgroup.isOpen_mono (H₁ := V.subgroupOf R) (fun y hy => hVM y hy y.2)
        (hVo.preimage continuous_subtype_val)
    have hcl : IsClosed (M.subgroupOf R : Set R) := Subgroup.isClosed_of_isOpen _ ho
    have := hR.isClosedMap_subtype_val _ hcl
    convert this using 1
    ext y
    constructor
    · exact fun hy => ⟨⟨y, hA'R (hN₁A (hMN hy))⟩, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact hy
  -- it suffices that `x ∈ V₁ M` for all small `V₁`
  suffices hxM : (x : G) ∈ M by
    obtain ⟨y, hy, h⟩ := hMN hxM
    exact ⟨y, hy, h⟩
  rw [← SetLike.mem_coe, ← hMc.closure_eq, mem_closure_iff_nhds]
  intro W hW
  have hW1 : (fun v => v⁻¹ * (x : G)) ⁻¹' W ∈ 𝓝 (1 : G) :=
    ContinuousAt.preimage_mem_nhds (by fun_prop) (by simpa using hW)
  -- the subgroup `V₁`, normal in `U`
  obtain ⟨V₁, hV₁o, hV₁V, hV₁n, hV₁W⟩ : ∃ V₁ : Subgroup G, IsOpen (V₁ : Set G) ∧ V₁ ≤ V ∧
      (∀ u ∈ U, ∀ v ∈ V₁, u * v * u⁻¹ ∈ V₁) ∧ ∀ v ∈ V₁, v⁻¹ * (x : G) ∈ W := by
    have : CompactSpace U := isCompact_iff_compactSpace.1 hUc
    obtain ⟨W', hW'W, hW', h1W'⟩ := mem_nhds_iff.1 (Filter.inter_mem hW1 (hVo.mem_nhds V.one_mem))
    obtain ⟨V₁, hV₁⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (G := U) (hW'.preimage continuous_subtype_val) h1W'
    refine ⟨V₁.toSubgroup.map U.subtype, ?_, ?_, ?_, ?_⟩
    · rw [Subgroup.coe_map]
      exact hU.isOpenMap_subtype_val _ V₁.isOpen'
    · rintro _ ⟨v, hv, rfl⟩
      exact (hW'W (hV₁ hv)).2
    · rintro u hu _ ⟨v, hv, rfl⟩
      exact ⟨⟨u, hu⟩ * v * ⟨u, hu⟩⁻¹, V₁.isNormal'.conj_mem v hv _, rfl⟩
    · rintro _ ⟨v, hv, rfl⟩
      exact (hW'W (hV₁ hv)).1
  have hVA : ∀ v ∈ V, ∀ a ∈ A', v * a * v⁻¹ ∈ A' := fun v hv => hUA v (hVU hv)
  -- the centralizer of `A' / M` in `V₁`
  let D : Subgroup G :=
    { carrier := {v | v ∈ V₁ ∧ ∀ a ∈ A', v * a * v⁻¹ * a⁻¹ ∈ M}
      one_mem' := ⟨V₁.one_mem, by simp [M.one_mem]⟩
      mul_mem' := by
        rintro v w ⟨hv, hv'⟩ ⟨hw, hw'⟩
        refine ⟨V₁.mul_mem hv hw, fun a ha => ?_⟩
        have := M.mul_mem (hv' _ (hVA w (hV₁V hw) a ha)) (hw' a ha)
        rwa [show v * (w * a * w⁻¹) * v⁻¹ * (w * a * w⁻¹)⁻¹ * (w * a * w⁻¹ * a⁻¹) =
          v * w * a * (v * w)⁻¹ * a⁻¹ by group] at this
      inv_mem' := by
        rintro v ⟨hv, hv'⟩
        refine ⟨V₁.inv_mem hv, fun a ha => ?_⟩
        have := M.inv_mem (hv' _ (hVA _ (V.inv_mem (hV₁V hv)) a ha))
        rwa [show (v * (v⁻¹ * a * v⁻¹⁻¹) * v⁻¹ * (v⁻¹ * a * v⁻¹⁻¹)⁻¹)⁻¹ =
          v⁻¹ * a * v⁻¹⁻¹ * a⁻¹ by group] at this }
  have hDo : IsOpen (D : Set G) := by
    refine D.isOpen_of_mem_nhds (g := 1) ?_
    have h1 : ∀ᶠ v in 𝓝 (1 : G), ∀ a ∈ K, v * a * v⁻¹ * a⁻¹ ∈ V := by
      refine hK.eventually_forall_of_forall_eventually fun a _ => ?_
      have : ContinuousAt (fun p : G × G => p.1 * p.2 * p.1⁻¹ * p.2⁻¹) (1, a) := by fun_prop
      exact this.preimage_mem_nhds (by simpa using hVo.mem_nhds V.one_mem)
    filter_upwards [h1, hV₁o.mem_nhds V₁.one_mem] with v hv hv₁
    refine ⟨hv₁, fun a ha => ?_⟩
    refine Subgroup.closure_induction ?_ ?_ ?_ ?_ ha
    · exact fun a ha => hVM _ (hv a ha)
        (R.mul_mem (hRn.conj_mem _ (hKR ha) v) (R.inv_mem (hKR ha)))
    · simp [M.one_mem]
    · intro a b ha _ iha ihb
      have := M.mul_mem iha (hMA a ha _ ihb)
      rwa [show v * a * v⁻¹ * a⁻¹ * (a * (v * b * v⁻¹ * b⁻¹) * a⁻¹) =
        v * (a * b) * v⁻¹ * (a * b)⁻¹ by group] at this
    · intro a ha iha
      have := hMA _ (A'.inv_mem ha) _ (M.inv_mem iha)
      rwa [show a⁻¹ * (v * a * v⁻¹ * a⁻¹)⁻¹ * a⁻¹⁻¹ = v * a⁻¹ * v⁻¹ * a⁻¹⁻¹ by group] at this
  -- `D M` is an open normal subgroup of `O'`
  have hVMc : ∀ v ∈ U, ∀ m ∈ M, v⁻¹ * m * v ∈ M := fun v hv m hm => by
    simpa using hMU _ (U.inv_mem hv) m hm
  let E : Subgroup O' :=
    { carrier := {x | ∃ d ∈ D, d⁻¹ * (x : G) ∈ M}
      one_mem' := ⟨1, D.one_mem, by simp [M.one_mem]⟩
      mul_mem' := by
        rintro x y ⟨d, hd, hx⟩ ⟨e, he, hy⟩
        refine ⟨d * e, D.mul_mem hd he, ?_⟩
        have := M.mul_mem (hVMc e (hVU (hV₁V he.1)) _ hx) hy
        rwa [show e⁻¹ * (d⁻¹ * (x : G)) * e * (e⁻¹ * y) = (d * e)⁻¹ * ((x * y : O') : G) by
          rw [Subgroup.coe_mul]; group] at this
      inv_mem' := by
        rintro x ⟨d, hd, hx⟩
        refine ⟨d⁻¹, D.inv_mem hd, ?_⟩
        have := hMU d (hVU (hV₁V hd.1)) _ (M.inv_mem hx)
        rwa [show d * (d⁻¹ * (x : G))⁻¹ * d⁻¹ = d⁻¹⁻¹ * ((x⁻¹ : O') : G) by
          rw [Subgroup.coe_inv]; group] at this }
  have hEn : E.Normal := by
    refine ⟨fun x hx g => ?_⟩
    have hA1 : ∀ a ∈ A', ∀ x : G, (∃ d ∈ D, d⁻¹ * x ∈ M) → ∃ d ∈ D, d⁻¹ * (a * x * a⁻¹) ∈ M := by
      rintro a ha x ⟨d, hd, hx⟩
      refine ⟨d, hd, ?_⟩
      have h1 := hVMc d (hVU (hV₁V hd.1)) _ (M.inv_mem (hd.2 a ha))
      have := M.mul_mem h1 (hMA a ha _ hx)
      rwa [show d⁻¹ * (d * a * d⁻¹ * a⁻¹)⁻¹ * d * (a * (d⁻¹ * x) * a⁻¹) = d⁻¹ * (a * x * a⁻¹) by
        group] at this
    have hU1 : ∀ u ∈ U, ∀ x : G, (∃ d ∈ D, d⁻¹ * x ∈ M) → ∃ d ∈ D, d⁻¹ * (u * x * u⁻¹) ∈ M := by
      rintro u hu x ⟨d, hd, hx⟩
      refine ⟨u * d * u⁻¹, ⟨hV₁n u hu d hd.1, fun a ha => ?_⟩, ?_⟩
      · have h1 := hUA _ (U.inv_mem hu) a ha
        have := hMU u hu _ (hd.2 _ h1)
        rwa [show u * (d * (u⁻¹ * a * u⁻¹⁻¹) * d⁻¹ * (u⁻¹ * a * u⁻¹⁻¹)⁻¹) * u⁻¹ =
          u * d * u⁻¹ * a * (u * d * u⁻¹)⁻¹ * a⁻¹ by group] at this
      · have := hMU u hu _ hx
        rwa [show u * (d⁻¹ * x) * u⁻¹ = (u * d * u⁻¹)⁻¹ * (u * x * u⁻¹) by group] at this
    obtain ⟨a, ha, hu⟩ := g.2
    have := hA1 a ha _ (hU1 _ hu _ hx)
    rwa [show a * (a⁻¹ * (g : G) * x * (a⁻¹ * (g : G))⁻¹) * a⁻¹ = ((g * x * g⁻¹ : O') : G) by
      simp only [Subgroup.coe_mul, Subgroup.coe_inv]; group] at this
  have hEo : IsOpen (E : Set O') :=
    Subgroup.isOpen_mono (H₁ := D.subgroupOf O')
      (fun y hy => ⟨y, hy, by simp [M.one_mem]⟩) (hDo.preimage continuous_subtype_val)
  obtain ⟨d, hd, hdx⟩ := mem_res.1 hx' E hEn hEo
  exact ⟨d⁻¹ * x, hV₁W d hd.1, hdx⟩

end Residual

end AmenableNonElementaryGroup
