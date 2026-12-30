import Conjectures.AmenableNonElementaryGroup.RestrictedPower
import Conjectures.SimpleElementaryGroupsRank.Semidirect
import Conjectures.SimpleElementaryGroupsRank.Wreath
import Mathlib.Data.Finsupp.Encodable

/-!
# The wreath power along a linear order: topology

Let `H` be a t.d.l.c.s.c. group and let `U` be compact and open.  The subgroup `W` of all elements of `N`
with labels in `U` carries the product topology of `U ^ I`, and `N` carries the unique group topology for
which `W` is an open subgroup.  This file proves that `N` is a t.d.l.c.s.c. group, that it is elementary if
`H` is (Lemma 3), and that the subgroups `H^[i]` generate a dense subgroup (Lemma 4 (2)).
-/

namespace SimpleElementaryGroupsRank

open Set Topology Filter AmenableNonElementaryGroup

universe u

/-- The subgroup `U` is compact and open. -/
class Base.CompactOpen {H : Type u} [Group H] [TopologicalSpace H] (D : Base H) : Prop where
  isOpen : IsOpen (D.U : Set H)
  isCompact : IsCompact (D.U : Set H)

variable {H : Type u} [Group H] [TopologicalSpace H] [TDLCSC H] {Λ : Type} [LinearOrder Λ]
  {D : Base H} [D.CompactOpen]

section Z

omit [LinearOrder Λ]

/-- The point stabilisers in `Z` are open. -/
theorem Base.isOpen_stabilizer (z : D.Z) : IsOpen (MulAction.stabilizer H z : Set H) := by
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq H D.o z
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  have h1 : (fun h => g⁻¹ * h * g) ⁻¹' (D.U : Set H) ∈ 𝓝 (1 : H) :=
    (Base.CompactOpen.isOpen.preimage (by fun_prop)).mem_nhds (by simp [D.U.one_mem])
  filter_upwards [h1] with h hh
  have := D.fix _ hh
  change h • g • D.o = g • D.o
  rwa [mul_smul, mul_smul, inv_smul_eq_iff] at this

theorem Base.eventually_smul (z : D.Z) (h₀ : H) : ∀ᶠ h in 𝓝 h₀, h • z = h₀ • z := by
  have h1 : (fun h => h₀⁻¹ * h) ⁻¹' (MulAction.stabilizer H z : Set H) ∈ 𝓝 h₀ :=
    ((D.isOpen_stabilizer z).preimage (by fun_prop)).mem_nhds (by simp)
  filter_upwards [h1] with h hh
  have hh : (h₀⁻¹ * h) • z = z := hh
  rwa [mul_smul, inv_smul_eq_iff] at hh

variable (D) in
theorem Base.countable : Countable D.Z := by
  have h1 : DiscreteTopology (H ⧸ MulAction.stabilizer H D.o) :=
    QuotientGroup.discreteTopology (D.isOpen_stabilizer D.o)
  have h2 : Countable (H ⧸ MulAction.stabilizer H D.o) :=
    TopologicalSpace.separableSpace_iff_countable.1 inferInstance
  refine Function.Surjective.countable (f := MulAction.ofQuotientStabilizer H D.o) fun z => ?_
  obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq H D.o z
  exact ⟨g, rfl⟩

instance [Countable Λ] : Countable (Om Λ D) := by
  classical
  have := D.countable
  let _ : Zero D.Z := ⟨D.o⟩
  let f : Om Λ D → (Λ →₀ D.Z) := fun z => ⟨z.fin.toFinset, z.val, fun l => by simp; rfl⟩
  refine Function.Injective.countable (f := f) fun z w h => Om.ext fun l => ?_
  exact DFunLike.congr_fun h l

end Z

instance [Countable Λ] : Countable (Idx Λ D) :=
  Function.Injective.countable (f := fun i : Idx Λ D => (i.lev, i.s)) fun i j h => by
    cases i; cases j; simp_all

namespace NN

/-! ### The profinite group `W` -/

variable (Λ D) in
/-- The group `W`, as a type of its own. -/
def Wt : Type u := wU Λ D

noncomputable instance : Group (Wt Λ D) := inferInstanceAs (Group (wU Λ D))

variable (Λ D) in
/-- The inclusion `W → N`. -/
noncomputable def kap : Wt Λ D →* NN Λ D := (wU Λ D).subtype

omit [TopologicalSpace H] [TDLCSC H] [D.CompactOpen] in
theorem kap_injective : Function.Injective (kap Λ D) := Subtype.val_injective

omit [TopologicalSpace H] [TDLCSC H] [D.CompactOpen] in
theorem kap_mem (w : Wt Λ D) (i : Idx Λ D) : kap Λ D w i ∈ D.U := w.2 i

omit [TopologicalSpace H] [TDLCSC H] [D.CompactOpen] in
theorem mem_range_kap {g : NN Λ D} : g ∈ (kap Λ D).range ↔ ∀ i, g i ∈ D.U :=
  ⟨by rintro ⟨w, rfl⟩; exact kap_mem w, fun h => ⟨⟨g, h⟩, rfl⟩⟩

/-- The set `W` is the product `U ^ I`. -/
noncomputable def wEquiv : Wt Λ D ≃ (Idx Λ D → D.U) where
  toFun w i := ⟨kap Λ D w i, kap_mem w i⟩
  invFun f := ⟨⟨fun i => f i, by simp⟩, fun i => (f i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- `W` carries the product topology of `U ^ I`. -/
noncomputable instance : TopologicalSpace (Wt Λ D) := .induced wEquiv inferInstance

/-- `W` is homeomorphic to `U ^ I`. -/
noncomputable def wHomeo : Wt Λ D ≃ₜ (Idx Λ D → D.U) := wEquiv.toHomeomorphOfIsInducing ⟨rfl⟩

omit [TDLCSC H] [D.CompactOpen] in
theorem continuous_lab (i : Idx Λ D) : Continuous fun w : Wt Λ D => kap Λ D w i :=
  continuous_subtype_val.comp ((continuous_apply i).comp wHomeo.continuous)

omit [TDLCSC H] [D.CompactOpen] in
theorem continuousAt_wt {X : Type*} [TopologicalSpace X] {f : X → Wt Λ D} {x : X}
    (h : ∀ i, ContinuousAt (fun x => kap Λ D (f x) i) x) : ContinuousAt f x := by
  refine wHomeo.isInducing.continuousAt_iff.2 (continuousAt_pi.2 fun i => ?_)
  exact IsInducing.subtypeVal.continuousAt_iff.2 (h i)

/-- `w ↦ w z` is locally constant. -/
theorem eventually_smul (z : Om Λ D) (w₀ : Wt Λ D) :
    ∀ᶠ w in 𝓝 w₀, kap Λ D w • z = kap Λ D w₀ • z := by
  have h1 : ∀ᶠ w in 𝓝 w₀, ∀ l ∈ {l | z l ≠ D.o},
      kap Λ D w (.mk' l z) • z l = kap Λ D w₀ (.mk' l z) • z l :=
    (eventually_all_finite z.fin).2 fun l _ =>
      (continuous_lab _).continuousAt.eventually (Base.eventually_smul (z l) _)
  filter_upwards [h1] with w hw
  ext l
  rw [smul_apply, smul_apply]
  by_cases hl : z l = D.o
  · rw [hl, D.fix _ (kap_mem _ _), D.fix _ (kap_mem _ _)]
  · exact hw l hl

/-- `w ↦ w i` is locally constant. -/
theorem eventually_smul_idx (i : Idx Λ D) (w₀ : Wt Λ D) :
    ∀ᶠ w in 𝓝 w₀, kap Λ D w • i = kap Λ D w₀ • i := by
  filter_upwards [eventually_smul i.s w₀] with w hw
  rw [← Idx.mk'_self i, smul_mk', smul_mk', hw]

instance : IsTopologicalGroup (Wt Λ D) where
  continuous_mul := by
    refine continuous_iff_continuousAt.2 fun ⟨a, b⟩ => continuousAt_wt fun i => ?_
    have h1 : ContinuousAt (fun p : Wt Λ D × Wt Λ D =>
        kap Λ D p.1 (kap Λ D b • i) * kap Λ D p.2 i) (a, b) :=
      (((continuous_lab _).comp continuous_fst).mul
        ((continuous_lab _).comp continuous_snd)).continuousAt
    refine h1.congr ?_
    filter_upwards [continuousAt_snd.eventually (eventually_smul_idx i b)] with p hp
    rw [map_mul, mul_apply, hp]
  continuous_inv := by
    refine continuous_iff_continuousAt.2 fun a => continuousAt_wt fun i => ?_
    have h1 : ContinuousAt (fun p : Wt Λ D => (kap Λ D p ((kap Λ D a)⁻¹ • i))⁻¹) a :=
      (continuous_lab _).inv.continuousAt
    refine h1.congr ?_
    filter_upwards [eventually_smul_idx ((kap Λ D a)⁻¹ • i) a] with p hp
    rw [map_inv, inv_apply]
    congr 2
    rw [smul_inv_smul] at hp
    rw [inv_smul_eq_iff.2 hp.symm]

instance : CompactSpace D.U := isCompact_iff_compactSpace.1 Base.CompactOpen.isCompact

instance : CompactSpace (Wt Λ D) := wHomeo.symm.compactSpace

instance [Countable Λ] : TDLCSC (Wt Λ D) := by
  have : T2Space (Wt Λ D) := wHomeo.isEmbedding.t2Space
  have : TotallyDisconnectedSpace (Wt Λ D) := wHomeo.isEmbedding.isTotallyDisconnected_range.1
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  have : SecondCountableTopology D.U := IsEmbedding.subtypeVal.secondCountableTopology
  have : SecondCountableTopology (Wt Λ D) := wHomeo.isEmbedding.secondCountableTopology
  exact { }

/-! ### The topology of `N` -/

/-- Conjugation by `g ∈ N` is defined and continuous near 1 on `W`. -/
theorem conjNear_kap (g : NN Λ D) : ConjNear (kap Λ D) g := by
  classical
  let c : Wt Λ D → Wt Λ D := fun w =>
    if h : g * kap Λ D w * g⁻¹ ∈ wU Λ D then ⟨_, h⟩ else 1
  have h1 : ∀ᶠ w in 𝓝 (1 : Wt Λ D), g * kap Λ D w * g⁻¹ ∈ wU Λ D := by
    have h2 : ∀ᶠ w in 𝓝 (1 : Wt Λ D), ∀ i ∈ {i | g i ∉ D.U}, kap Λ D w • i = i ∧
        g i * kap Λ D w i * (g i)⁻¹ ∈ D.U := by
      refine (eventually_all_finite g.fin).2 fun i _ => .and ?_ ?_
      · simpa using eventually_smul_idx i 1
      · have h3 : Continuous fun w : Wt Λ D => g i * kap Λ D w i * (g i)⁻¹ :=
          (continuous_const.mul (continuous_lab i)).mul continuous_const
        exact (Base.CompactOpen.isOpen.preimage h3).mem_nhds (by simp [D.U.one_mem])
    filter_upwards [h2] with w hw j
    obtain ⟨i, rfl⟩ := MulAction.surjective g j
    change (g * kap Λ D w * g⁻¹) (g • i) ∈ D.U
    rw [conj_apply]
    by_cases hi : g i ∈ D.U
    · refine D.U.mul_mem (D.U.mul_mem ?_ (kap_mem _ _)) (D.U.inv_mem hi)
      by_contra h
      have h3 := (hw _ h).1
      rw [smul_left_cancel_iff] at h3
      exact h (by rwa [h3])
    · rw [(hw i hi).1]
      exact (hw i hi).2
  have h2 : ∀ w, g * kap Λ D w * g⁻¹ ∈ wU Λ D → kap Λ D (c w) = g * kap Λ D w * g⁻¹ :=
    fun w h => by
      have : c w = ⟨_, h⟩ := dite_eq_left h
      rw [this]; rfl
  have hc1 : c 1 = 1 := by
    refine kap_injective ?_
    rw [h2 1 (by rw [map_one, mul_one, mul_inv_cancel]; exact one_mem _)]
    simp
  have hc : ContinuousAt c 1 := by
    refine continuousAt_wt fun j => ?_
    obtain ⟨i, rfl⟩ := MulAction.surjective g j
    have h3 : Continuous fun w : Wt Λ D => g i * kap Λ D w i * (g i)⁻¹ :=
      (continuous_const.mul (continuous_lab i)).mul continuous_const
    refine h3.continuousAt.congr ?_
    filter_upwards [h1, eventually_smul_idx i 1] with w hw hw'
    rw [h2 w hw, conj_apply, hw', map_one, one_smul]
  intro V hV
  rw [ContinuousAt, hc1] at hc
  filter_upwards [hc hV, h1] with w hw hw'
  exact ⟨c w, hw, h2 w hw'⟩

/-- `N` is generated by `W` and a countable set. -/
theorem exists_countable_generating [Countable Λ] : ∃ C : Set (NN Λ D), C.Countable ∧
    Subgroup.closure (range (kap Λ D) ∪ C) = ⊤ := by
  classical
  obtain ⟨S, hS, hSd⟩ := TopologicalSpace.exists_countable_dense H
  refine ⟨⋃ i, sg i '' S, countable_iUnion fun i => hS.image _, eq_top_iff.2 fun g _ => ?_⟩
  obtain ⟨w, hw, c, hc, rfl⟩ := exists_mul_sg D.U g g.fin
  have hW : ∀ w ∈ wU Λ D, w ∈ Subgroup.closure (range (kap Λ D) ∪ ⋃ i, sg i '' S) := fun w hw =>
    Subgroup.subset_closure (.inl ⟨⟨w, hw⟩, rfl⟩)
  refine mul_mem (hW w hw) ((iSup_le fun i => ?_ :
    ⨆ i : Idx Λ D, (sg i).range ≤ Subgroup.closure (range (kap Λ D) ∪ ⋃ i, sg i '' S)) hc)
  rintro _ ⟨h, rfl⟩
  have hn : (fun x => x⁻¹ * h) ⁻¹' (D.U : Set H) ∈ 𝓝 h :=
    (Base.CompactOpen.isOpen.preimage (by fun_prop)).mem_nhds (by simp [D.U.one_mem])
  obtain ⟨d, hd, hdS⟩ := mem_closure_iff_nhds.1 (hSd h) _ hn
  have h1 : sg i (d⁻¹ * h) ∈ wU Λ D := fun j => by
    by_cases hj : j = i
    · rw [hj, sg_same]; exact hd
    · rw [sg_ne hj]; exact D.U.one_mem
  have h2 := mul_mem (Subgroup.subset_closure (.inr (mem_iUnion.2 ⟨i, d, hdS, rfl⟩)) :
    sg i d ∈ Subgroup.closure (range (kap Λ D) ∪ ⋃ i, sg i '' S)) (hW _ h1)
  rwa [← map_mul, mul_inv_cancel_left] at h2

theorem exists_topology [Countable Λ] :
    ∃ _ : TopologicalSpace (NN Λ D), TDLCSC (NN Λ D) ∧ IsOpenEmbedding (kap Λ D) := by
  obtain ⟨C, hC, hC'⟩ := exists_countable_generating (Λ := Λ) (D := D)
  exact exists_glue (kap Λ D) kap_injective hC hC' fun s _ => ⟨conjNear_kap s, conjNear_kap s⁻¹⟩

variable [Countable Λ]

/-- The topology of `N`. -/
noncomputable instance : TopologicalSpace (NN Λ D) := exists_topology.choose

/-- `N` is a t.d.l.c.s.c. group. -/
instance : TDLCSC (NN Λ D) := exists_topology.choose_spec.1

/-- `W`, with the product topology of `U ^ I`, is an open subgroup of `N`. -/
theorem isOpenEmbedding_kap : IsOpenEmbedding (kap Λ D) := exists_topology.choose_spec.2

/-- The topology of `N` is the only group topology for which `W` is an open subgroup with the product
topology. -/
theorem topology_unique (σ : TopologicalSpace (NN Λ D)) (h : @IsTopologicalGroup _ σ _)
    (h' : @IsOpenEmbedding _ _ _ σ (kap Λ D)) : σ = instTopologicalSpace := by
  refine IsTopologicalGroup.ext h inferInstance ?_
  have h1 : ∀ _ : TopologicalSpace (NN Λ D), IsOpenEmbedding (kap Λ D) →
      𝓝 (kap Λ D 1) = map (kap Λ D) (𝓝 1) := fun _ h => (h.map_nhds_eq 1).symm
  rw [← map_one (kap Λ D)]
  exact (h1 σ h').trans (h1 _ isOpenEmbedding_kap).symm

theorem nhds_one : 𝓝 (1 : NN Λ D) = map (kap Λ D) (𝓝 1) := by
  rw [← map_one (kap Λ D), isOpenEmbedding_kap.map_nhds_eq]

theorem isOpen_of_wU_le {V : Subgroup (NN Λ D)} (h : wU Λ D ≤ V) : IsOpen (V : Set (NN Λ D)) := by
  refine Subgroup.isOpen_mono h ?_
  have := isOpenEmbedding_kap (Λ := Λ) (D := D) |>.isOpen_range
  convert this
  ext g
  exact mem_range_kap.symm

theorem isCompact_wU : IsCompact (wU Λ D : Set (NN Λ D)) := by
  convert isCompact_range (isOpenEmbedding_kap (Λ := Λ) (D := D)).continuous
  ext g
  exact mem_range_kap.symm

/-- The point stabilisers in `Ω` are open. -/
theorem isOpen_stabilizer (z : Om Λ D) : IsOpen (MulAction.stabilizer (NN Λ D) z : Set (NN Λ D)) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  rw [nhds_one, mem_map]
  filter_upwards [eventually_smul z 1] with w hw
  simpa using hw

/-- The point stabilisers in `I` are open. -/
theorem isOpen_stabilizer_idx (i : Idx Λ D) :
    IsOpen (MulAction.stabilizer (NN Λ D) i : Set (NN Λ D)) := by
  refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
  rw [nhds_one, mem_map]
  filter_upwards [eventually_smul_idx i 1] with w hw
  simpa using hw

/-- `H → H^[i]` is a topological isomorphism onto a closed subgroup. -/
theorem isClosedEmbedding_sg (i : Idx Λ D) : IsClosedEmbedding (sg i) := by
  have hU : ∀ h, sg i h ∈ wU Λ D ↔ h ∈ D.U := by
    refine fun h => ⟨fun hh => by simpa only [sg_same] using hh i, fun hh j => ?_⟩
    by_cases hj : j = i
    · rw [hj, sg_same]; exact hh
    · rw [sg_ne hj]; exact D.U.one_mem
  refine isClosedEmbedding_of_compactOpen (sg i) (sg_injective i) ?_ (isOpen_of_wU_le le_rfl) ?_
  · let f : D.U → Wt Λ D := fun h => ⟨sg i h, (hU h).2 h.2⟩
    have hf : ContinuousAt f 1 := continuousAt_wt fun j => by
      by_cases hj : j = i
      · subst hj
        exact continuous_subtype_val.continuousAt.congr (.of_forall fun h => (sg_same j h.1).symm)
      · exact continuousAt_const.congr (.of_forall fun h => (sg_ne hj h.1).symm)
    have h1 : ContinuousAt (sg i ∘ ((↑) : D.U → H)) 1 :=
      isOpenEmbedding_kap.continuous.continuousAt.comp hf
    exact ((Base.CompactOpen.isOpen (D := D)).isOpenEmbedding_subtypeVal.continuousAt_iff
      (x := (1 : D.U))).1 h1
  · convert (Base.CompactOpen.isCompact (D := D))
    ext h
    exact hU h

/-- **Lemma 4 (2).** The subgroups `H^[i]` generate a dense subgroup of `N`. -/
theorem dense_iSup_sg : Dense ((⨆ i : Idx Λ D, (sg i).range : Subgroup (NN Λ D)) : Set (NN Λ D)) := by
  classical
  let S : Subgroup (NN Λ D) := ⨆ i : Idx Λ D, (sg i).range
  have hW : wU Λ D ≤ S.topologicalClosure := by
    intro g hg
    refine mem_closure_iff_nhds.2 fun V hV => ?_
    let w : Wt Λ D := ⟨g, hg⟩
    have h1 : kap Λ D ⁻¹' V ∈ 𝓝 w :=
      isOpenEmbedding_kap.continuous.continuousAt.preimage_mem_nhds hV
    -- the elements that have the labels of `g` on a finite set
    let t : Finset (Idx Λ D) → Wt Λ D := fun F => wEquiv.symm fun i => if i ∈ F then wEquiv w i else 1
    have ht : Tendsto t atTop (𝓝 w) := by
      rw [wHomeo.isInducing.tendsto_nhds_iff, tendsto_pi_nhds]
      intro i
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop {i}] with F hF
      change _ = if i ∈ F then _ else _
      rw [ite_eq_left (hF (by simp))]
      rfl
    obtain ⟨F, hF⟩ := (ht.eventually_mem h1).exists
    refine ⟨kap Λ D (t F), hF, ?_⟩
    have h2 : {i | kap Λ D (t F) i ∉ (⊥ : Subgroup H)}.Finite := F.finite_toSet.subset fun i hi => by
      by_contra h
      refine hi ?_
      change ((if i ∈ F then _ else 1 : D.U) : H) = 1
      rw [ite_eq_right (show i ∉ F from h)]
      rfl
    obtain ⟨v, hv, c, hc, h3⟩ := exists_mul_sg ⊥ _ h2
    rw [h3, show v = 1 from ext fun i => hv i, one_mul]
    exact hc
  have : S.topologicalClosure = ⊤ := by
    refine eq_top_iff.2 fun g _ => ?_
    obtain ⟨w, hw, c, hc, rfl⟩ := exists_mul_sg D.U g g.fin
    exact mul_mem (hW hw) (Subgroup.le_topologicalClosure _ hc)
  rw [dense_iff_closure_eq, ← Subgroup.topologicalClosure_coe, this]
  rfl

theorem continuous_of_wt {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (f : NN Λ D →* G) (h : ContinuousAt (fun w => f (kap Λ D w)) 1) : Continuous f := by
  refine continuous_of_continuousAt_one f ?_
  rw [ContinuousAt, nhds_one, tendsto_map'_iff]
  rw [ContinuousAt, map_one, map_one] at h
  rwa [map_one]

theorem continuous_above (l : Λ) : Continuous (above l : NN Λ D →* NN Λ D) := by
  refine continuous_of_wt _ ?_
  have h1 : ∀ w : Wt Λ D, above l (kap Λ D w) ∈ wU Λ D := fun w i => by
    rw [above_apply]
    split_ifs
    exacts [kap_mem _ _, D.U.one_mem]
  let f : Wt Λ D → Wt Λ D := fun w => ⟨_, h1 w⟩
  have h2 : ContinuousAt f 1 := continuousAt_wt fun i => by
    change ContinuousAt (fun w => above l (kap Λ D w) i) 1
    simp only [above_apply]
    split_ifs
    exacts [(continuous_lab i).continuousAt, continuousAt_const]
  exact isOpenEmbedding_kap.continuous.continuousAt.comp h2

end NN

/-! ### Lemma 3 -/

section Ranked

/-- The restricted power of an elementary group is ranked. -/
theorem ranked_rp {I : Type u} [Countable I] {K : Subgroup H} (h : Ranked H)
    (hK : IsOpen (K : Set H)) (hKc : IsCompact (K : Set H)) : Ranked (RP I K) := by
  classical
  have := RP.tdlcsc (I := I) hK hKc
  have ho : ∀ E : Set I, TDLC (RP.level K E) := fun E => .of_isOpen (RP.isOpen_level hK E)
  refine .of_directed (ι := Finset I) (fun E => RP.level K (E : Set I))
    (fun E => RP.isOpen_level hK _) (fun E F => ⟨E ∪ F, ?_, ?_⟩) (fun x => ?_) fun E => ?_
  · exact fun x hx i hi => hx i fun h => hi (by simp [show i ∈ E from h])
  · exact fun x hx i hi => hx i fun h => hi (by simp [show i ∈ F from h])
  · have hx : {i | x i ∉ K}.Finite := x.2
    exact ⟨hx.toFinset, fun i hi => by simpa using hi⟩
  · induction E using Finset.induction_on with
    | empty =>
      have : CompactSpace (RP.level K ((∅ : Finset I) : Set I)) := by
        refine isCompact_iff_compactSpace.1 ?_
        rw [Finset.coe_empty, RP.level_empty, MonoidHom.coe_range]
        have : CompactSpace K := isCompact_iff_compactSpace.1 hKc
        exact isCompact_range (RP.isOpenEmbedding_incl hK).continuous
      exact ranked_of_compact
    | insert i E hi ih =>
      let f : RP.level K ((insert i E : Finset I) : Set I) →* H :=
        (RestrictedProduct.evalMonoidHom (fun _ : I => H) i).comp (Subgroup.subtype _)
      refine .of_ker f ((RestrictedProduct.continuous_eval i).comp continuous_subtype_val) h ?_
      have hmem : ∀ x : f.ker, (x.1.1 : RP I K) ∈ RP.level K (E : Set I) := fun x j hj => by
        by_cases h : j = i
        · subst h
          rw [show (x.1.1 : RP I K) j = 1 from x.2]
          exact K.one_mem
        · exact x.1.2 j (by simpa [h] using hj)
      exact ih.of_injective (((Subgroup.subtype _).comp f.ker.subtype).codRestrict _ hmem)
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)
        fun x y hxy => Subtype.ext (Subtype.ext
          (congrArg (fun z : RP.level K (E : Set I) => (z : RP I K)) hxy))

namespace NN

variable [Countable Λ]

theorem ranked_of_le_wU {T : Subgroup (NN Λ D)} (h : T ≤ wU Λ D) : Ranked T := by
  obtain ⟨f, hf, hf'⟩ := exists_lift (kap Λ D) isOpenEmbedding_kap.isInducing kap_injective T.subtype
    continuous_subtype_val fun x => ⟨⟨x, h x.2⟩, rfl⟩
  exact (ranked_of_compact (G := Wt Λ D)).of_injective f hf fun x y hxy => Subtype.ext
    ((hf' x).symm.trans ((congrArg _ hxy).trans (hf' y)))

/-- The labels at the level `a`, as an element of the restricted power. -/
noncomputable def labRP (a : Λ) (g : NN Λ D) : RP (Idx Λ D) D.U := by
  classical
  exact ⟨fun i => if i.lev = a then g i else 1, g.fin.subset fun i hi h => hi (by
    change (if i.lev = a then g i else 1) ∈ D.U
    split_ifs
    exacts [h, D.U.one_mem])⟩

open Classical in
omit [TopologicalSpace H] [TDLCSC H] [D.CompactOpen] [Countable Λ] in
theorem labRP_apply (a : Λ) (g : NN Λ D) (i : Idx Λ D) :
    labRP a g i = if i.lev = a then g i else 1 := rfl

theorem continuousAt_labRP (a : Λ) : ContinuousAt (labRP a : NN Λ D → _) 1 := by
  classical
  have h1 : Continuous fun w : Wt Λ D => RP.incl (Idx Λ D) D.U fun i =>
      if i.lev = a then wEquiv w i else 1 := by
    refine (RP.isOpenEmbedding_incl Base.CompactOpen.isOpen).continuous.comp ?_
    refine continuous_pi fun i => ?_
    split_ifs
    exacts [(continuous_apply i).comp wHomeo.continuous, continuous_const]
  have h2 : ∀ w : Wt Λ D, labRP a (kap Λ D w) = RP.incl (Idx Λ D) D.U fun i =>
      if i.lev = a then wEquiv w i else 1 := fun w => by
    ext i
    rw [labRP_apply, RP.incl_apply]
    split_ifs <;> rfl
  have h3 := h1.continuousAt (x := 1)
  rw [ContinuousAt] at h3 ⊢
  rw [nhds_one, tendsto_map'_iff]
  simp only [← h2, map_one] at h3
  exact h3

/-- The groups `N_Φ` are elementary. -/
theorem ranked_level (hH : Ranked H) (F : Finset Λ) :
    Ranked (lv (fun l => if l ∈ F then ⊤ else D.U) : Subgroup (NN Λ D)) := by
  induction F using Finset.induction_on_min with
  | empty => exact ranked_of_le_wU fun g hg i => by simpa using hg i
  | insert a F ha ih =>
    have hop : ∀ F : Finset Λ, IsOpen ((lv fun l => if l ∈ F then ⊤ else D.U :
        Subgroup (NN Λ D)) : Set (NN Λ D)) := fun F => isOpen_of_wU_le fun g hg i => by
      change g i ∈ if i.lev ∈ F then ⊤ else D.U
      split_ifs
      exacts [trivial, hg i]
    have := TDLC.of_isOpen (hop F)
    have := TDLC.of_isOpen (hop (insert a F))
    let f : (lv fun l => if l ∈ insert a F then ⊤ else D.U : Subgroup (NN Λ D)) →*
        (lv fun l => if l ∈ F then ⊤ else D.U : Subgroup (NN Λ D)) :=
      ((above a).comp (Subgroup.subtype _)).codRestrict _ fun g i => by
        change above a g.1 i ∈ if i.lev ∈ F then ⊤ else D.U
        rw [above_apply]
        have h1 : g.1 i ∈ if i.lev ∈ insert a F then ⊤ else D.U := g.2 i
        by_cases hi : a < i.lev
        · rw [ite_eq_left hi]
          simpa [hi.ne'] using h1
        · rw [ite_eq_right hi]
          exact one_mem _
    refine ih.of_ker f (((continuous_above a).comp continuous_subtype_val).subtype_mk _) ?_
    have hf : IsClosed (f.ker : Set (lv fun l => if l ∈ insert a F then ⊤ else D.U :
        Subgroup (NN Λ D))) :=
      isClosed_singleton.preimage (((continuous_above a).comp continuous_subtype_val).subtype_mk _)
    have := TDLC.of_isClosed hf
    have hker : ∀ (g : f.ker) (i : Idx Λ D), a < i.lev → g.1.1 i = 1 := by
      intro g i hi
      have h1 : above a g.1.1 = 1 := congrArg Subtype.val g.2
      have h2 := above_apply a g.1.1 i
      rwa [h1, ite_eq_left hi, one_apply, eq_comm] at h2
    let ψ : f.ker →* RP (Idx Λ D) D.U :=
      { toFun := fun g => labRP a g.1.1
        map_one' := by
          ext i; rw [labRP_apply]; exact ite_self _
        map_mul' := fun g h => by
          ext i
          rw [RestrictedProduct.mul_apply, labRP_apply, labRP_apply, labRP_apply]
          by_cases hi : i.lev = a
          · rw [ite_eq_left hi, ite_eq_left hi, ite_eq_left hi]
            change (g.1.1 * h.1.1) i = _
            rw [mul_apply, smul_eq_self fun k hk => hker h _ (hi ▸ hk)]
          · rw [ite_eq_right hi, ite_eq_right hi, ite_eq_right hi, one_mul] }
    have := RP.tdlcsc (I := Idx Λ D) (K := D.U) Base.CompactOpen.isOpen Base.CompactOpen.isCompact
    have hψ : Continuous ψ := by
      refine continuous_of_continuousAt_one ψ ?_
      have h1 : ContinuousAt (labRP a) (1 : f.ker).1.1 := continuousAt_labRP a
      exact h1.comp (f := fun g : f.ker => g.1.1)
        (continuous_subtype_val.comp continuous_subtype_val).continuousAt
    refine .of_ker ψ hψ (ranked_rp hH Base.CompactOpen.isOpen Base.CompactOpen.isCompact) ?_
    -- the kernel of `ψ` lies in `W`
    have hmem : ∀ g : ψ.ker, g.1.1.1 ∈ wU Λ D := by
      intro g i
      rcases lt_trichotomy a i.lev with hi | hi | hi
      · rw [hker g.1 i hi]; exact D.U.one_mem
      · have h1 : labRP a g.1.1.1 i = 1 := by
          rw [show labRP a g.1.1.1 = 1 from g.2]; rfl
        rw [labRP_apply, ite_eq_left hi.symm] at h1
        rw [h1]; exact D.U.one_mem
      · have h1 : g.1.1.1 i ∈ if i.lev ∈ insert a F then ⊤ else D.U := g.1.1.2 i
        rwa [ite_eq_right] at h1
        rw [Finset.mem_insert, not_or]
        exact ⟨hi.ne, fun h => lt_asymm hi (ha _ h)⟩
    have := TDLC.of_isOpen (isOpen_of_wU_le (Λ := Λ) (D := D) le_rfl)
    exact (ranked_of_le_wU (Λ := Λ) (D := D) le_rfl).of_injective
      (((Subgroup.subtype _).comp ((Subgroup.subtype _).comp ψ.ker.subtype)).codRestrict _ hmem)
      ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _)
      fun x y hxy => Subtype.ext (Subtype.ext (Subtype.ext
        (congrArg (fun z : wU Λ D => (z : NN Λ D)) hxy)))

/-- **Lemma 3.** If `H` is elementary, then `N` is elementary. -/
theorem lemma_3 (hH : Elementary H) : Elementary (NN Λ D) := by
  classical
  refine Ranked.elementary (.of_directed (ι := Finset Λ)
    (fun F => lv fun l => if l ∈ F then ⊤ else D.U) (fun F => isOpen_of_wU_le fun g hg i => ?_)
    (fun E F => ⟨E ∪ F, fun g hg i => ?_, fun g hg i => ?_⟩) (fun g => ?_) (ranked_level hH.ranked))
  · change g i ∈ if i.lev ∈ F then ⊤ else D.U
    split_ifs
    exacts [trivial, hg i]
  · have h1 : g i ∈ if i.lev ∈ E then ⊤ else D.U := hg i
    change g i ∈ if i.lev ∈ E ∪ F then ⊤ else D.U
    split_ifs with h
    · trivial
    · rwa [ite_eq_right fun h' => h (Finset.mem_union_left _ h')] at h1
  · have h1 : g i ∈ if i.lev ∈ F then ⊤ else D.U := hg i
    change g i ∈ if i.lev ∈ E ∪ F then ⊤ else D.U
    split_ifs with h
    · trivial
    · rwa [ite_eq_right fun h' => h (Finset.mem_union_right _ h')] at h1
  · refine ⟨(g.fin.image Idx.lev).toFinset, fun i => ?_⟩
    change g i ∈ if i.lev ∈ (g.fin.image Idx.lev).toFinset then ⊤ else D.U
    split_ifs with h
    · trivial
    · by_contra h'
      exact h ((g.fin.image Idx.lev).mem_toFinset.2 ⟨i, h', rfl⟩)

end NN

end Ranked

end SimpleElementaryGroupsRank
