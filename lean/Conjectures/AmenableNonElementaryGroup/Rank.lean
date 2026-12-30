import Conjectures.AmenableNonElementaryGroup.Groups
import Mathlib.SetTheory.Ordinal.Family
import Mathlib.Topology.Algebra.ContinuousMonoidHom

/-!
# The decomposition rank

`RankLE α G` says that the decomposition rank of `G` is at most `α`.  It is defined by recursion:
the trivial group has rank 1, and a nontrivial group has rank at most `α` if there is `β < α` such
that `Res O` has rank at most `β` for all compactly generated open subgroups `O`.  The file proves
that the rank does not increase under continuous injective homomorphisms, Hausdorff quotients and
extensions by compact groups, and that the class `Ranked` of all groups with a rank is closed under
extensions and directed unions of open subgroups.
-/

namespace AmenableNonElementaryGroup

open Topology Pointwise

universe u

/-- `RankLE α G`: the decomposition rank of `G` is at most `α`. -/
def RankLE (α : Ordinal.{u}) (G : Type u) [Group G] [TopologicalSpace G] : Prop :=
  1 ≤ α ∧ (Nontrivial G → ∃ β, ∃ _ : β < α, ∀ O : Subgroup G, IsOpen (O : Set G) → CG O →
    RankLE β (Res O))
termination_by α

theorem rankLE_iff {α : Ordinal.{u}} {G : Type u} [Group G] [TopologicalSpace G] :
    RankLE α G ↔ 1 ≤ α ∧ (Nontrivial G → ∃ β < α, ∀ O : Subgroup G, IsOpen (O : Set G) → CG O →
      RankLE β (Res O)) := by
  rw [RankLE]
  simp only [exists_prop]

/-- A topological group is ranked if it has a decomposition rank. -/
def Ranked (G : Type u) [Group G] [TopologicalSpace G] : Prop := ∃ α : Ordinal.{u}, RankLE α G

section

variable {G H Q : Type u} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
  [Group Q] [TopologicalSpace Q] {α β : Ordinal.{u}}

theorem RankLE.one_le (h : RankLE α G) : 1 ≤ α := (rankLE_iff.1 h).1

theorem RankLE.of_subsingleton [Subsingleton G] (h : 1 ≤ α) : RankLE α G :=
  rankLE_iff.2 ⟨h, fun hn => absurd hn (not_nontrivial G)⟩

theorem RankLE.mono (h : RankLE α G) (hαβ : α ≤ β) : RankLE β G :=
  rankLE_iff.2 ⟨h.one_le.trans hαβ, fun hn =>
    let ⟨γ, hγ, h'⟩ := (rankLE_iff.1 h).2 hn
    ⟨γ, hγ.trans_le hαβ, h'⟩⟩

/-- A continuous homomorphism whose image lies in the image of an inducing injective homomorphism
lifts to a continuous homomorphism. -/
theorem exists_lift {G H K : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]
    [Group K] [TopologicalSpace K]
    (i : K →* G) (hi : IsInducing i) (hinj : Function.Injective i) (f : H →* G)
    (hf : Continuous f) (h : ∀ x, ∃ y, i y = f x) :
    ∃ g : H →* K, Continuous g ∧ ∀ x, i (g x) = f x := by
  choose g hg using h
  refine ⟨⟨⟨g, hinj (by rw [hg, map_one, map_one])⟩,
    fun x y => hinj (by simp only [map_mul, hg])⟩, ?_, hg⟩
  rw [hi.continuous_iff]
  exact hf.congr fun x => (hg x).symm

/-- The rank does not increase when we pass to a group that maps injectively. -/
theorem RankLE.of_injective [TDLC G] (h : RankLE α G) (ψ : H →* G) (hψ : Continuous ψ)
    (hinj : Function.Injective ψ) : RankLE α H := by
  induction α using WellFoundedLT.induction generalizing G H with
  | _ α ih =>
  refine rankLE_iff.2 ⟨h.one_le, fun hn => ?_⟩
  obtain ⟨β, hβ, hG⟩ := (rankLE_iff.1 h).2 hinj.nontrivial
  refine ⟨β, hβ, fun O hO hOc => ?_⟩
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

theorem Ranked.of_injective [TDLC G] (h : Ranked G) (ψ : H →* G) (hψ : Continuous ψ)
    (hinj : Function.Injective ψ) : Ranked H :=
  h.imp fun _ h => h.of_injective ψ hψ hinj

theorem ranked_iff : Ranked G ↔
    (Nontrivial G → ∀ O : Subgroup G, IsOpen (O : Set G) → CG O → Ranked (Res O)) := by
  constructor
  · rintro ⟨α, h⟩ hn O hO hOc
    obtain ⟨β, -, h'⟩ := (rankLE_iff.1 h).2 hn
    exact ⟨β, h' O hO hOc⟩
  · intro h
    by_cases hn : Nontrivial G
    · choose r hr using h hn
      let ι := {O : Subgroup G // IsOpen (O : Set G) ∧ CG O}
      let s : ι → Ordinal.{u} := fun O => r O.1 O.2.1 O.2.2
      refine ⟨max 1 ((⨆ O, s O) + 1), rankLE_iff.2 ⟨le_max_left _ _, fun _ => ⟨⨆ O, s O, ?_, ?_⟩⟩⟩
      · exact lt_max_of_lt_right (Order.lt_add_one_iff.2 le_rfl)
      · exact fun O hO hOc => (hr O hO hOc).mono
          (Ordinal.le_iSup s (⟨O, hO, hOc⟩ : ι))
    · have := not_nontrivial_iff_subsingleton.1 hn
      exact ⟨1, RankLE.of_subsingleton le_rfl⟩

theorem ranked_of_res_eq_bot (h : ∀ O : Subgroup G, IsOpen (O : Set G) → CG O → Res O = ⊥) :
    Ranked G :=
  ranked_iff.2 fun _ O hO hOc => ⟨1, by
    rw [h O hO hOc]
    exact RankLE.of_subsingleton le_rfl⟩

theorem ranked_of_compact [TDLC G] [CompactSpace G] : Ranked G :=
  ranked_of_res_eq_bot fun O hO _ =>
    have : CompactSpace O := isCompact_iff_compactSpace.1 (O.isClosed_of_isOpen hO).isCompact
    have := TDLC.of_isOpen hO
    res_eq_bot_of_compact

theorem ranked_of_discrete [DiscreteTopology G] : Ranked G :=
  ranked_of_res_eq_bot fun _ _ _ => res_eq_bot_of_discrete

/-- An extension by a compact group does not increase the rank. -/
theorem RankLE.of_cocompact [TDLC G] {R : Subgroup G} [Nontrivial R] (hRn : R.Normal)
    (hR : IsClosed (R : Set G)) {U : Subgroup G} (hU : IsOpen (U : Set G))
    (hUc : IsCompact (U : Set G)) (hRU : ∀ g : G, ∃ r ∈ R, r⁻¹ * g ∈ U) (h : RankLE α R) :
    RankLE α G := by
  refine rankLE_iff.2 ⟨h.one_le, fun _ => ?_⟩
  obtain ⟨β, hβ, h'⟩ := (rankLE_iff.1 h).2 ‹_›
  refine ⟨β, hβ, fun O hO hOc => ?_⟩
  obtain ⟨A, hA, hAc, hres⟩ := res_cocompact hRn hR hU hUc hRU hOc
  have : TDLC R := TDLC.of_isClosed hR
  have : TDLC A := TDLC.of_isOpen hA
  obtain ⟨g, hg, hg'⟩ := exists_lift
    ((R.subtype.comp A.subtype).comp (Res A).subtype)
    (IsInducing.subtypeVal.comp (IsInducing.subtypeVal.comp IsInducing.subtypeVal))
    (Subtype.val_injective.comp (Subtype.val_injective.comp Subtype.val_injective))
    (O.subtype.comp (Res O).subtype) (continuous_subtype_val.comp continuous_subtype_val)
    (fun x => let ⟨y, hy, hxy⟩ := hres x x.2; ⟨⟨y, hy⟩, hxy⟩)
  refine (h' A hA hAc).of_injective g hg fun x y hxy => ?_
  have := (hg' x).symm.trans ((congrArg _ hxy).trans (hg' y))
  exact Subtype.ext (Subtype.ext this)

theorem isOpenQuotientMap_subgroupMap {q : G →* Q} (hq : IsOpenQuotientMap q) {T : Subgroup G}
    (hT : IsOpen (T : Set G)) : IsOpenQuotientMap (q.subgroupMap T) := by
  refine ⟨q.subgroupMap_surjective T, (hq.continuous.comp continuous_subtype_val).subtype_mk _, ?_⟩
  intro W hW
  refine isOpen_induced_iff.2 ⟨q '' ((↑) '' W), hq.isOpenMap _ (hT.isOpenMap_subtype_val _ hW), ?_⟩
  ext ⟨y, hy⟩
  constructor
  · rintro ⟨_, ⟨t, ht, rfl⟩, h⟩
    exact ⟨t, ht, Subtype.ext h⟩
  · rintro ⟨t, ht, h⟩
    exact ⟨t, ⟨t, ht, rfl⟩, congrArg Subtype.val h⟩

/-- A compactly generated open subgroup of a quotient is the image of one. -/
theorem exists_cg_map_eq [TDLC G] [IsTopologicalGroup Q] {q : G →* Q} (hq : IsOpenQuotientMap q)
    {O : Subgroup Q} (hO : IsOpen (O : Set Q)) (hOc : CG O) :
    ∃ P : Subgroup G, IsOpen (P : Set G) ∧ CG P ∧ P.map q = O := by
  obtain ⟨C, hC, hCO⟩ := hOc.exists_subset
  obtain ⟨W, hW, hWc, hWO⟩ := exists_compactOpen
    ((hO.preimage hq.continuous).mem_nhds (by simp [O.one_mem]) : q ⁻¹' O ∈ 𝓝 (1 : G))
  obtain ⟨F, hF⟩ := hC.elim_finite_subcover (fun g : G => {x | (q g)⁻¹ * x ∈ W.map q})
    (fun g => (isOpen_map hq.isOpenMap hW).preimage (continuous_const_mul _))
    (fun x _ => by
      obtain ⟨g, rfl⟩ := hq.surjective x
      exact Set.mem_iUnion.2 ⟨g, by simpa using ⟨1, W.one_mem, map_one q⟩⟩)
  let F' : Set G := {g | g ∈ F ∧ q g ∈ O}
  have hF' : F'.Finite := F.finite_toSet.subset fun g hg => hg.1
  refine ⟨Subgroup.closure (F' ∪ W), Subgroup.isOpen_mono (H₁ := W)
    (fun x hx => Subgroup.subset_closure (Or.inr hx)) hW, cg_closure (hF'.isCompact.union hWc),
    le_antisymm ?_ ?_⟩
  · rw [Subgroup.map_le_iff_le_comap, Subgroup.closure_le]
    rintro x (hx | hx)
    · exact hx.2
    · exact hWO hx
  · rw [← hCO, Subgroup.closure_le]
    intro x hx
    obtain ⟨g, hg, w, hw, hgw⟩ : ∃ g ∈ F, ∃ w ∈ W, q w = (q g)⁻¹ * x := by
      simpa using hF hx
    have hgO : q g ∈ O := by
      have hx' : x ∈ O := hCO ▸ Subgroup.subset_closure hx
      have := O.mul_mem hx' (O.inv_mem (show q w ∈ O from hWO hw))
      rwa [hgw, show x * ((q g)⁻¹ * x)⁻¹ = q g by group] at this
    exact ⟨g * w, Subgroup.mul_mem _ (Subgroup.subset_closure (Or.inl ⟨hg, hgO⟩))
      (Subgroup.subset_closure (Or.inr hw)), by rw [map_mul, hgw]; group⟩

/-- The rank does not increase under Hausdorff quotients. -/
theorem RankLE.of_quotient [TDLC G] [IsTopologicalGroup Q] [T2Space Q] (h : RankLE α G) (q : G →* Q)
    (hq : IsOpenQuotientMap q) : RankLE α Q := by
  induction α using WellFoundedLT.induction generalizing G Q with
  | _ α ih =>
  refine rankLE_iff.2 ⟨h.one_le, fun hn => ?_⟩
  obtain ⟨β, hβ, hG⟩ := (rankLE_iff.1 h).2 hq.surjective.nontrivial
  refine ⟨β, hβ, fun O hO hOc => ?_⟩
  obtain ⟨P, hP, hPc, rfl⟩ := exists_cg_map_eq hq hO hOc
  have hR := hG P hP hPc
  have := TDLC.of_isOpen hP
  let q' : P →* P.map q := q.subgroupMap P
  have hq' : IsOpenQuotientMap q' := isOpenQuotientMap_subgroupMap hq hP
  have hcl := fun h => res_quotient_le hPc q' hq' (h := h)
  by_cases ht : Nontrivial (Res P)
  · obtain ⟨U, hU, hUc, -⟩ := exists_compactOpen (Filter.univ_mem : Set.univ ∈ 𝓝 (1 : P))
    let T : Subgroup P := Res P ⊔ U
    have hT : IsOpen (T : Set P) := Subgroup.isOpen_mono le_sup_right hU
    have := TDLC.of_isOpen hT
    have hRT : Res P ≤ T := le_sup_left
    -- the rank of `T`
    have hT' : RankLE β T := by
      have hn' : Nontrivial ((Res P).subgroupOf T) :=
        (Subgroup.subgroupOfEquivOfLe hRT).symm.injective.nontrivial
      refine RankLE.of_cocompact (R := (Res P).subgroupOf T) (U := U.subgroupOf T) inferInstance
        (res_closed.preimage continuous_subtype_val) (hU.preimage continuous_subtype_val) ?_ ?_ ?_
      · refine IsInducing.subtypeVal.isCompact_preimage' hUc ?_
        rw [Subtype.range_coe]
        exact fun x hx => (le_sup_right : U ≤ T) hx
      · intro g
        obtain ⟨r, hr, u, hu, h⟩ := Subgroup.mem_sup_of_normal_left.1 g.2
        refine ⟨⟨r, hRT hr⟩, hr, ?_⟩
        rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, ← h]
        simpa using hu
      · refine hR.of_injective ((T.subtype.comp (Subgroup.subtype _)).codRestrict (Res P)
          fun x => x.2) ?_ ?_
        · exact (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
        · intro x y hxy
          exact Subtype.ext (Subtype.ext (congrArg (fun z : Res P => (z : P)) hxy))
    have hT'' : IsOpen (T.map q' : Set (P.map q)) := isOpen_map hq'.isOpenMap hT
    have h1 := ih β hβ hT' (q'.subgroupMap T) (isOpenQuotientMap_subgroupMap hq' hT)
    have hle : Res (P.map q) ≤ T.map q' := by
      intro x hx
      refine (Subgroup.isClosed_of_isOpen _ hT'').closure_subset_iff.2 ?_ (hcl x hx)
      rintro _ ⟨r, hr, rfl⟩
      exact ⟨r, hRT hr, rfl⟩
    have : TDLC Q := TDLC.of_quotient q hq
    have : TDLC (P.map q) := TDLC.of_isOpen hO
    have : TDLC (T.map q') := TDLC.of_isOpen hT''
    exact h1.of_injective (Subgroup.inclusion hle) (continuous_inclusion hle)
      (Subgroup.inclusion_injective hle)
  · have hs := not_nontrivial_iff_subsingleton.1 ht
    have hbot : Res P = ⊥ := Subgroup.eq_bot_of_subsingleton _
    have hbot' : Res (P.map q) = ⊥ := by
      refine eq_bot_iff.2 fun x hx => ?_
      have := hcl x hx
      rw [hbot] at this
      simpa using this
    rw [hbot']
    exact RankLE.of_subsingleton hR.one_le

/-- A group with a continuous homomorphism to a ranked group is ranked if the kernel is ranked. -/
theorem Ranked.of_ker [TDLC G] [TDLC Q] (q : G →* Q) (hq : Continuous q) (hQ : Ranked Q)
    (hker : Ranked q.ker) : Ranked G := by
  obtain ⟨α, hα⟩ := hQ
  induction α using WellFoundedLT.induction generalizing G Q with
  | _ α ih =>
  have : TDLC q.ker := TDLC.of_isClosed (isClosed_singleton.preimage hq)
  by_cases hn : Nontrivial Q
  · obtain ⟨β, hβ, hQ⟩ := (rankLE_iff.1 hα).2 hn
    refine ranked_iff.2 fun _ O hO hOc => ?_
    obtain ⟨C, hC, hCO⟩ := hOc.exists_subset
    obtain ⟨P, hP, hPc, hCP⟩ := exists_cg_open (hC.image hq)
    have hOP : O ≤ P.comap q := by
      rw [← hCO, Subgroup.closure_le]
      exact fun x hx => hCP ⟨x, hx, rfl⟩
    let f : O →* P := (q.comp O.subtype).codRestrict P fun x => hOP x.2
    have hf : Continuous f := (hq.comp continuous_subtype_val).subtype_mk _
    have := TDLC.of_isOpen hP
    have := TDLC.of_isOpen hO
    let f' : Res O →* Res P := (f.comp (Res O).subtype).codRestrict _ fun x => res_map hf x.2
    have hf' : Continuous f' := (hf.comp continuous_subtype_val).subtype_mk _
    refine ih β hβ f' hf' (hker.of_injective (((O.subtype.comp (Res O).subtype).comp
      f'.ker.subtype).codRestrict _ fun x => ?_) ?_ ?_) (hQ P hP hPc)
    · exact congrArg (fun z : Res P => ((z : P) : Q)) x.2
    · exact (continuous_subtype_val.comp
        (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
    · intro x y hxy
      exact Subtype.ext (Subtype.ext (Subtype.ext (congrArg (fun z : q.ker => (z : G)) hxy)))
  · have := not_nontrivial_iff_subsingleton.1 hn
    exact hker.of_injective ((MonoidHom.id G).codRestrict _ fun x => Subsingleton.elim _ _)
      (continuous_id.subtype_mk _) fun x y hxy => congrArg Subtype.val hxy

theorem Ranked.of_quotient [TDLC G] [IsTopologicalGroup Q] [T2Space Q] (h : Ranked G) (q : G →* Q)
    (hq : IsOpenQuotientMap q) : Ranked Q := h.imp fun _ h => h.of_quotient q hq

/-- A directed union of ranked open subgroups is ranked. -/
theorem Ranked.of_directed [TDLC G] {ι : Type*} (O : ι → Subgroup G)
    (hO : ∀ i, IsOpen (O i : Set G)) (hd : Directed (· ≤ ·) O) (hu : ∀ g, ∃ i, g ∈ O i)
    (h : ∀ i, Ranked (O i)) : Ranked G := by
  refine ranked_iff.2 fun _ P hP hPc => ?_
  obtain ⟨C, hC, hCP⟩ := hPc.exists_subset
  have : Nonempty ι := ⟨(hu 1).choose⟩
  obtain ⟨i, hi⟩ := hC.elim_directed_cover (fun i => (O i : Set G)) hO
    (fun g _ => Set.mem_iUnion.2 (hu g)) hd
  have hPi : P ≤ O i := by rwa [← hCP, Subgroup.closure_le]
  have := TDLC.of_isOpen (hO i)
  exact (h i).of_injective ((Subgroup.inclusion hPi).comp (Res P).subtype)
    ((continuous_inclusion hPi).comp continuous_subtype_val)
    ((Subgroup.inclusion_injective hPi).comp Subtype.val_injective)

end

end AmenableNonElementaryGroup
