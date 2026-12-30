import Conjectures.AmenableNonElementaryGroup.RestrictedPower
import Conjectures.ElementarySelfChiefFactor.ChiefFactors
import Conjectures.ElementarySelfChiefFactor.NormalSubgroups

/-!
# Restricted powers of the wreath power

`P = RP J U` is the local direct product of copies of a group `G` with respect to a compact open subgroup `U`.
The file contains the parts of the proof of the Theorem that concern `P`.

* `single_mem_dense`: the coordinate subgroups generate a dense subgroup.
* `IsChiefFactor.map_single`: a chief factor of `G` gives a chief factor of `P` in every coordinate.
* `not_isComponent` and `not_semisimpleType`: if `G` is the wreath power `NN Λ D`, then `P` has no components, so
  it is not of semisimple type.
-/

namespace ElementarySelfChiefFactor

open Set Topology Filter SimpleElementaryGroupsRank
open AmenableNonElementaryGroup hiding map_mul

universe u

section General

variable {G : Type u} [Group G] {J : Type u} [DecidableEq J] {U : Subgroup G}

theorem conj_single (p : RP J U) (j : J) (g : G) :
    p * RP.single U j g * p⁻¹ = RP.single U j (p j * g * (p j)⁻¹) := by
  ext i
  change p i * RP.single U j g i * (p i)⁻¹ = _
  by_cases h : i = j
  · subst h; rw [RP.single_same, RP.single_same]
  · rw [RP.single_ne h, RP.single_ne h, mul_one, mul_inv_cancel]

theorem single_injective (j : J) : Function.Injective (RP.single U j) := fun a b h => by
  simpa using congrArg (fun x : RP J U => x j) h

/-- The image of a normal subgroup of `G` in a coordinate of the local direct product is normal. -/
theorem normal_map_single {R : Subgroup G} (hR : R.Normal) (j : J) : (R.map (RP.single U j)).Normal := by
  refine ⟨?_⟩
  rintro _ ⟨r, hr, rfl⟩ p
  rw [conj_single]
  exact ⟨_, hR.conj_mem r hr _, rfl⟩

variable [TopologicalSpace G]

/-- The coordinate subgroups generate a dense subgroup of the local direct product. -/
theorem eq_top_of_single_mem (hU : IsOpen (U : Set G)) {S : Subgroup (RP J U)} (hS : IsClosed (S : Set (RP J U)))
    (h : ∀ j g, RP.single U j g ∈ S) : S = ⊤ := by
  rw [eq_top_iff, ← RP.closure_eq_top, Subgroup.closure_le]
  rintro x (⟨y, rfl⟩ | hx)
  · let t : Finset J → J → U := fun F j => if j ∈ F then y j else 1
    have ht : Tendsto t atTop (𝓝 y) := by
      refine tendsto_pi_nhds.2 fun j => tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop {j}] with F hF
      exact (ite_eq_left (hF (Finset.mem_singleton_self j))).symm
    refine hS.mem_of_tendsto (((RP.isOpenEmbedding_incl hU).continuous.tendsto y).comp ht)
      (Eventually.of_forall fun F => ?_)
    change RP.incl J U (t F) ∈ S
    induction F using Finset.induction_on with
    | empty =>
      rw [show t ∅ = 1 from funext fun j => ite_eq_right (Finset.notMem_empty j), map_one]
      exact one_mem _
    | insert i F hi ih =>
      have h1 : t (insert i F) = Pi.mulSingle (M := fun _ : J => U) i (y i) * t F := by
        funext j
        by_cases hj : j = i
        · subst hj
          simp [t, hi]
        · simp [t, hj]
      rw [h1, map_mul, RP.incl_mulSingle]
      exact mul_mem (h _ _) ih
  · obtain ⟨j, g, rfl⟩ := mem_iUnion.1 hx
    exact h j g

/-- A chief factor of `G` gives a chief factor of the local direct product in every coordinate, and the two factors
are isomorphic. -/
theorem IsChiefFactor.map_single [TDLCSC G] [Countable J] (hU : IsOpen (U : Set G)) (hUc : IsCompact (U : Set G))
    {K L : Subgroup G} [hL : L.Normal] (h : IsChiefFactor K L) (j : J) [hL' : (L.map (RP.single U j)).Normal] :
    IsChiefFactor (K.map (RP.single U j)) (L.map (RP.single U j)) ∧
      Nonempty (Factor K L ≃ₜ* Factor (K.map (RP.single U j)) (L.map (RP.single U j))) := by
  have hs := RP.isClosedEmbedding_single (I := J) hU hUc j
  have hi := single_injective (U := U) j
  constructor
  · refine ⟨normal_map_single h.normal_K j, hL', hs.isClosedMap _ h.isClosed_K, hs.isClosedMap _ h.isClosed_L,
      (Subgroup.map_lt_map_iff_of_injective hi).2 h.lt, fun M hM hMc h1 h2 => ?_⟩
    have h3 : (M.comap (RP.single U j)).map (RP.single U j) = M :=
      Subgroup.map_comap_eq_self (h2.trans (Subgroup.map_le_range _ _))
    rcases h.eq_or_eq (M.comap (RP.single U j)) (hM.comap _) (hMc.preimage hs.continuous)
      (Subgroup.map_le_iff_le_comap.1 h1) (by
        rw [← Subgroup.map_le_map_iff_of_injective hi, h3]; exact h2) with h4 | h4
    · left; rw [← h4, h3]
    · right; rw [← h4, h3]
  · have := RP.tdlcsc (I := J) hU hUc
    let f₀ : K →* K.map (RP.single U j) := (RP.single U j).subgroupMap K
    have hf₀ : IsHomeomorph f₀ := by
      have h1 : IsEmbedding f₀ := by
        refine IsEmbedding.of_comp_iff IsEmbedding.subtypeVal |>.1 ?_
        exact hs.isEmbedding.comp IsEmbedding.subtypeVal
      exact isHomeomorph_iff_isEmbedding_surjective.2 ⟨h1, (RP.single U j).subgroupMap_surjective K⟩
    let f : K →* Factor (K.map (RP.single U j)) (L.map (RP.single U j)) := (QuotientGroup.mk' _).comp f₀
    have hf : IsOpenQuotientMap f :=
      (isOpenQuotientMap_mk _).comp ⟨hf₀.surjective, hf₀.continuous, hf₀.isOpenMap⟩
    obtain ⟨e, -⟩ := nonempty_quotientIso (N := L.subgroupOf K) f hf (by
      ext k
      rw [MonoidHom.mem_ker]
      change (k : G) ∈ L ↔ (QuotientGroup.mk (f₀ k) : Factor _ _) = 1
      rw [QuotientGroup.eq_one_iff]
      exact (Subgroup.mem_map_iff_mem hi).symm)
    exact ⟨e⟩

end General

section Wreath

variable {H : Type u} [Group H] [TopologicalSpace H] [TDLCSC H] {Λ : Type} [LinearOrder Λ] [Countable Λ]
  [NoMinOrder Λ] {D : Base H} [D.CompactOpen] (hp : TopPerfect H) {J : Type u} [Countable J]
  {U : Subgroup (NN Λ D)} (hU : IsOpen (U : Set (NN Λ D))) (hUc : IsCompact (U : Set (NN Λ D)))
include hp hU hUc

/-- The local direct product of copies of the wreath power `N` has no components. -/
theorem not_isComponent [Nonempty Λ] [IsTopologicalGroup (RP J U)] (M : Subgroup (RP J U)) : ¬ IsComponent M := by
  classical
  intro hM
  have := RP.tdlcsc (I := J) hU hUc
  let N : Subgroup (RP J U) := closedNormalClosure M
  have hNc : IsClosed (N : Set (RP J U)) := Subgroup.isClosed_topologicalClosure _
  have hNn : N.Normal := Subgroup.is_normal_topologicalClosure _
  have hMN : M ≤ N := Subgroup.subset_normalClosure.trans (Subgroup.le_topologicalClosure _)
  have hn : ∀ x ∈ M, ∀ y ∈ N, y * x * y⁻¹ ∈ M := fun x hx y hy =>
    (Subgroup.normal_subgroupOf_iff hMN).1 hM.normal x y hx hy
  -- `M` has a nontrivial entry at some `j`
  obtain ⟨c, hc, j, hcj⟩ : ∃ c ∈ M, ∃ j, c j ≠ 1 := by
    by_contra hno
    push Not at hno
    have h1 : ∀ x : M, x = 1 := fun x => Subtype.ext (DFunLike.ext _ _ fun j => hno x x.2 j)
    obtain ⟨a, b, hab⟩ := hM.nonAbelian
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
    exact hab (by rw [h1 a, h1 b])
  let s : NN Λ D →* RP J U := RP.single U j
  have hs : IsClosedEmbedding s := RP.isClosedEmbedding_single hU hUc j
  have hsi : Function.Injective s := single_injective j
  have hrn : s.range.Normal := by
    rw [MonoidHom.range_eq_map]; exact normal_map_single inferInstance j
  have hrc : IsClosed (s.range : Set (RP J U)) := by rw [MonoidHom.coe_range]; exact hs.isClosed_range
  let S : Subgroup (NN Λ D) := N.comap s
  have hS : S.Normal := hNn.comap _
  have hSc : IsClosed (S : Set (NN Λ D)) := hNc.preimage hs.continuous
  have hcomm : ∀ (p : RP J U) (h : NN Λ D), p * s h * p⁻¹ * (s h)⁻¹ = s (p j * h * (p j)⁻¹ * h⁻¹) := fun p h => by
    rw [conj_single]
    exact (congrArg _ (map_inv s h).symm).trans (map_mul s _ _).symm
  have hSe : ∃ y ∈ S, y ≠ 1 := by
    by_contra hno
    push Not at hno
    refine hcj (Subgroup.mem_bot.1 (center_eq_bot (Λ := Λ) (D := D) hp ▸ Subgroup.mem_center_iff.2 fun h => ?_))
    have h1 : s (c j * h * (c j)⁻¹ * h⁻¹) ∈ N := by
      rw [← hcomm, mul_assoc, mul_assoc]
      refine N.mul_mem (hMN hc) ?_
      rw [← mul_assoc]
      exact hNn.conj_mem _ (N.inv_mem (hMN hc)) _
    have h2 := hno _ h1
    rw [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h2
    exact h2.symm
  have hS1 : S ≠ ⊥ := fun h => by
    obtain ⟨y, hy, hy1⟩ := hSe
    exact hy1 (by rwa [h, Subgroup.mem_bot] at hy)
  -- so `M` meets the coordinate subgroup in a subgroup that is not central in `N`
  have hMe : ∃ x, s x ∈ M ∧ x ≠ 1 := by
    by_contra hno
    push Not at hno
    refine hcj (eq_one_of_commute hp hS hSc hS1 fun h hh => ?_)
    have h1 : s (c j * h * (c j)⁻¹ * h⁻¹) ∈ M := by
      rw [← hcomm, mul_assoc, mul_assoc]
      refine M.mul_mem hc ?_
      rw [← mul_assoc]
      exact hn _ (M.inv_mem hc) _ hh
    have h2 := hno _ h1
    rwa [mul_inv_eq_one, mul_inv_eq_iff_eq_mul] at h2
  obtain ⟨x, hx, hx1⟩ := hMe
  have hMr : M ≤ s.range := by
    by_contra hle
    refine hx1 (eq_one_of_commute hp hS hSc hS1 fun y hy => ?_)
    have h1 := hM.central (M ⊓ s.range) (hM.isClosed.inter hrc)
      ((Subgroup.normal_subgroupOf_iff (inf_le_left.trans hMN)).2 fun a b ha hb =>
        ⟨hn a ha.1 b hb, hrn.conj_mem a ha.2 b⟩)
      (lt_of_le_of_ne inf_le_left fun h => hle (inf_eq_left.1 h)) (s x) ⟨hx, x, rfl⟩ (s y) hy
    rw [← map_mul, ← map_mul] at h1
    exact hsi h1
  have hNr : N ≤ s.range :=
    Subgroup.topologicalClosure_minimal _ (Subgroup.normalClosure_le_normal hMr) hrc
  -- now `M` is a subgroup of the wreath power
  obtain ⟨K, hK, hKM, hKn, a, ha, b, hb, hab⟩ := no_component hp hS hSc (M := M.comap s)
    (Subgroup.comap_mono hMN) (hM.isClosed.preimage hs.continuous)
    (fun h => hx1 (by
      have h1 : x ∈ M.comap s := hx
      rwa [h, Subgroup.mem_bot] at h1))
    fun x hx y hy => by
      have h1 := hn _ hx _ hy
      rwa [← map_mul, ← map_inv, ← map_mul] at h1
  have hMs : (M.comap s).map s = M := Subgroup.map_comap_eq_self hMr
  have hKM' : K.map s < M := by
    have h1 := (Subgroup.map_lt_map_iff_of_injective hsi).2 hKM
    rwa [hMs] at h1
  have h1 := hM.central (K.map s) (hs.isClosedMap _ hK)
    ((Subgroup.normal_subgroupOf_iff (hKM'.le.trans hMN)).2 (by
      rintro _ y ⟨k, hk, rfl⟩ hy
      obtain ⟨y, rfl⟩ := hNr hy
      rw [← map_mul, ← map_inv, ← map_mul]
      exact ⟨_, hKn k hk y hy, rfl⟩)) hKM' (s a) ⟨a, ha, rfl⟩ (s b) hb
  rw [← map_mul, ← map_mul] at h1
  exact hab (hsi h1)

/-- The local direct product of copies of the wreath power is not of semisimple type. -/
theorem not_semisimpleType [Nonempty J] [Nonempty Λ] [IsTopologicalGroup (RP J U)] : ¬ SemisimpleType (RP J U) := by
  classical
  intro h
  have := RP.tdlcsc (I := J) hU hUc
  have : IsEmpty {M : Subgroup (RP J U) // IsComponent M} := ⟨fun M => not_isComponent hp hU hUc M.1 M.2⟩
  rw [SemisimpleType, iSup_of_empty] at h
  have := nontrivial_of_base D
  obtain ⟨a, ha⟩ := exists_ne (1 : H)
  have h1 := h (RP.single U (Classical.arbitrary J) (NN.sg (.mk' (Classical.arbitrary Λ) 0) a))
  rw [Subgroup.coe_bot, closure_singleton] at h1
  exact ha (NN.sg_injective _ ((single_injective _ (h1.trans (map_one _).symm)).trans (map_one _).symm))

end Wreath

end ElementarySelfChiefFactor
