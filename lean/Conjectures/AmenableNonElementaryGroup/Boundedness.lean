import Conjectures.AmenableNonElementaryGroup.BorelSets
import Conjectures.AmenableNonElementaryGroup.KunenMartin
import Conjectures.AmenableNonElementaryGroup.LargeRank
import Mathlib.Algebra.Group.Action.Sigma

/-!
# Theorem 1

If all groups in `𝓜` were elementary, then their decomposition ranks would be bounded by a countable
ordinal, by the Kunen–Martin theorem for the relation `≺`.  This contradicts Proposition 8, so there is an
amenable group that is not elementary (`theorem_1`).
-/

namespace AmenableNonElementaryGroup

open Topology Filter MeasureTheory Ordinal

/-- Every t.d.l.c.s.c. group is isomorphic to a closed subgroup of `Sym(ℕ)`. -/
theorem exists_embedding (G : Type) [Group G] [TopologicalSpace G] [TDLCSC G] :
    ∃ i : G →* PermN, IsClosedEmbedding i := by
  obtain ⟨W, hW⟩ := (𝓝 (1 : G)).exists_antitone_basis
  choose K hK hKc hKW using fun n => exists_compactOpen (hW.1.mem_of_mem (i := n) trivial)
  have hd : ∀ n, DiscreteTopology (G ⧸ K n) := fun n => QuotientGroup.discreteTopology (hK n)
  have : ∀ n, Countable (G ⧸ K n) := fun n => countable_of_Lindelof_of_discrete
  let X := Σ n, G ⧸ K n
  have : Infinite X := .of_injective (fun n : ℕ => (⟨n, ((1 : G) : G ⧸ K n)⟩ : X)) fun m n h =>
    congrArg Sigma.fst h
  obtain ⟨e⟩ : Nonempty (X ≃ ℕ) := nonempty_equiv_of_countable
  let i : G →* PermN := (e.permCongrHom).toMonoidHom.comp (MulAction.toPermHom G X)
  have hi : ∀ g n (x : G ⧸ K n), i g (e ⟨n, x⟩) = e ⟨n, g • x⟩ := fun g n x => by
    change e (g • (e.symm (e ⟨n, x⟩))) = _
    rw [Equiv.symm_apply_apply]; rfl
  have hi1 : ∀ g n (h : G), i g (e ⟨n, (h : G ⧸ K n)⟩) = e ⟨n, (h : G ⧸ K n)⟩ ↔
      h⁻¹ * g * h ∈ K n := fun g n h => by
    rw [hi, e.injective.eq_iff, Sigma.mk.injEq]
    simp only [heq_eq_eq, true_and]
    rw [eq_comm, mul_assoc]
    exact QuotientGroup.eq
  have hinj : Function.Injective i := by
    refine (injective_iff_map_eq_one i).2 fun g hg => ?_
    by_contra hne
    obtain ⟨n, hn⟩ := hW.1.mem_iff.1 (isOpen_ne.mem_nhds (Ne.symm hne) : {x | x ≠ g} ∈ 𝓝 (1 : G))
    have h1 := (hi1 g n 1).1 (by rw [hg]; rfl)
    exact hn.2 (hKW n (by simpa using h1)) rfl
  refine ⟨i, isClosedEmbedding_of_compactOpen i hinj ?_ (K := St ⊤ [e ⟨0, ((1 : G) : G ⧸ K 0)⟩]) ?_ ?_⟩
  · intro V hV
    rw [map_one] at hV
    obtain ⟨b, hb⟩ := PermN.mem_nhds_iff.1 hV
    have h1 : ∀ᶠ g : G in 𝓝 1, ∀ x ∈ {x | x ∈ b}, i g x = x := by
      refine (eventually_all_finite b.finite_toSet).2 fun x _ => ?_
      obtain ⟨⟨n, y⟩, rfl⟩ := e.surjective x
      obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective y
      have h2 : Continuous fun g : G => h⁻¹ * g * h := by fun_prop
      filter_upwards [(h2.continuousAt (x := 1)).preimage_mem_nhds
        ((hK n).mem_nhds (by simp [(K n).one_mem]))] with g hg
      exact (hi1 g n h).2 hg
    refine mem_map.2 ?_
    filter_upwards [h1] with g hg
    exact hb _ (List.map_inj_left.2 hg)
  · convert isOpen_map_eq [e ⟨0, ((1 : G) : G ⧸ K 0)⟩] [e ⟨0, ((1 : G) : G ⧸ K 0)⟩] using 1
    ext g
    exact ⟨fun h => h.2, fun h => ⟨trivial, h⟩⟩
  · convert hKc 0
    ext g
    have := hi1 g 0 1
    simp only [inv_one, one_mul, mul_one] at this
    change i g ∈ St ⊤ _ ↔ g ∈ K 0
    rw [← this, mem_St]
    simp

variable {p : ℕ}

theorem MSet.tdlcsc {M : ClosedSub} (h : M ∈ MSet p) : TDLCSC M.1 := by
  obtain ⟨-, V, hV, hVp⟩ := h
  have hVc : IsCompact (V : Set M.1) := isCompact_iff_compactSpace.2 hVp.compact
  have : LocallyCompactSpace M.1 :=
    hVc.locallyCompactSpace_of_mem_nhds_of_group (hV.mem_nhds V.one_mem)
  have : SecondCountableTopology M.1 := TopologicalSpace.Subtype.secondCountableTopology _
  exact { }

/-- The set `𝓜` is closed under closed subgroups. -/
theorem MSet.of_le {M A : ClosedSub} (h : M ∈ MSet p) (hA : A.1 ≤ M.1) : A ∈ MSet p := by
  have := MSet.tdlcsc h
  have hi : IsClosedEmbedding (Subgroup.inclusion hA) :=
    .of_comp IsEmbedding.subtypeVal A.2.isClosedEmbedding_subtypeVal
  have : TDLCSC A.1 := .of_isClosedEmbedding _ hi
  refine ⟨h.1.of_isClosedEmbedding _ hi, (exists_proP_iff A.2).2 ?_⟩
  obtain ⟨a, ha⟩ := (exists_proP_iff M.2).1 h.2
  have := ha.compact
  have : TDLC (St M.1 a) := { }
  exact ⟨a, ha.of_isClosedEmbedding (Subgroup.inclusion (St_mono hA a))
    (.of_comp IsEmbedding.subtypeVal (isClosed_St A.2 a).isClosedEmbedding_subtypeVal)⟩

/-- Every amenable t.d.l.c.s.c. group with a pro-`p` compact open subgroup is isomorphic to a group
in `𝓜`. -/
theorem MSet.exists_embedding {G : Type} [Group G] [TopologicalSpace G] [TDLCSC G]
    (hG : Amenable G) {V : Subgroup G} (hV : IsOpen (V : Set G)) (hVp : ProP p V) :
    ∃ M ∈ MSet p, ∃ i : G →* M.1, Continuous i ∧ Function.Injective i := by
  obtain ⟨i, hi⟩ := AmenableNonElementaryGroup.exists_embedding G
  have hM : IsClosed (i.range : Set PermN) := by simpa using hi.isClosed_range
  let e : G ≃* i.range := MonoidHom.ofInjective hi.injective
  have he : Continuous e := hi.continuous.subtype_mk _
  have he' : Continuous e.symm := by
    refine hi.isInducing.continuous_iff.2 ?_
    convert continuous_subtype_val (p := (· ∈ i.range)) using 1
    funext x
    exact congrArg Subtype.val (e.apply_symm_apply x)
  let φ : i.range →* G := e.symm.toMonoidHom
  have hφ : IsClosedEmbedding φ :=
    (Homeomorph.mk e.symm.toEquiv he' he).isClosedEmbedding
  have : TDLCSC i.range := .of_isClosedEmbedding φ hφ
  refine ⟨⟨i.range, hM⟩, ⟨hG.of_isClosedEmbedding φ hφ, V.comap φ, hV.preimage he', ?_⟩,
    e.toMonoidHom, he, e.injective⟩
  have := hVp.compact
  have : TDLC V := { }
  refine hVp.of_isClosedEmbedding ((φ.comp (V.comap φ).subtype).codRestrict V fun x => x.2)
    (.of_comp IsEmbedding.subtypeVal (hφ.comp ?_))
  exact ((Subgroup.isClosed_of_isOpen _ hV).preimage he').isClosedEmbedding_subtypeVal

/-- (R1) and (R2) for the relation `≺`. -/
theorem Prec.xi_lt {M' M : Subgroup PermN} [TDLCSC M] (hM : Ranked M) (h : Prec M' M) :
    xi M' < xi M := by
  obtain ⟨hne, O, hOM, hO, hOc, hR⟩ := h
  let O' := O.subgroupOf M
  have hO' : TDLCSC O' := .of_isOpen hO
  have := TDLCSC.of_isClosed (res_closed (G := O'))
  have hOc' : CG O' := hOc.of_surjective (Subgroup.subgroupOfEquivOfLe hOM).symm.toMonoidHom
    ((continuous_subtype_val.subtype_mk _).subtype_mk _)
    (Subgroup.subgroupOfEquivOfLe hOM).symm.surjective
  have hM' : ∀ g ∈ M', ∃ hg : g ∈ O, (⟨g, hg⟩ : O) ∈ Res O := by
    intro g hg
    obtain ⟨g', hg', rfl⟩ := hR hg
    exact ⟨g'.2, hg'⟩
  have : Nontrivial M := by
    obtain ⟨⟨g, hg⟩, hg1⟩ := Subgroup.ne_bot_iff_exists_ne_one.1 hne
    exact ⟨⟨g, hOM (hM' g hg).1⟩, 1, fun h => hg1 (Subtype.ext (by
      have h1 : g = 1 := congrArg (fun z : M => (z : PermN)) h
      exact h1))⟩
  let φ : O →* O' := (Subgroup.subgroupOfEquivOfLe hOM).symm.toMonoidHom
  have hφ : Continuous φ := (continuous_subtype_val.subtype_mk _).subtype_mk _
  let ψ : M' →* O' := φ.comp (Subgroup.inclusion fun g hg => (hM' g hg).1)
  have hψ : Continuous ψ := hφ.comp (continuous_subtype_val.subtype_mk _)
  let χ : M' →* Res O' := ψ.codRestrict _ fun g => res_map hφ (hM' g g.2).2
  have hRr : Ranked (Res O') := (hM.of_injective O'.subtype continuous_subtype_val
    Subtype.val_injective).of_injective (Res O').subtype continuous_subtype_val Subtype.val_injective
  refine (xi_le_of_injective hRr χ (hψ.subtype_mk _) fun x y hxy => ?_).trans_lt (xi_res_lt hM hO hOc')
  exact Subtype.ext (congrArg (fun z : Res O' => ((z.1.1.1 : PermN))) hxy)

/-- The relation `≺` on `𝓜` as a relation on `𝒞`. -/
def PrecM (p : ℕ) (M' M : ClosedSub) : Prop := M' ∈ MSet p ∧ M ∈ MSet p ∧ Prec M'.1 M.1

theorem wellFounded_precM (h : ∀ M ∈ MSet p, Elementary M.1) : WellFounded (PrecM p) := by
  refine Subrelation.wf (r := InvImage (· < ·) fun M : ClosedSub => xi M.1) ?_
    (InvImage.wf _ wellFounded_lt)
  rintro M' M ⟨-, hM, hMM⟩
  have := MSet.tdlcsc hM
  exact hMM.xi_lt (h M hM).ranked

/-- The inequality `ξ(M) ≤ ρ(M) + 2`. -/
theorem xi_le_rank [WellFounded (PrecM p)] (h : ∀ M ∈ MSet p, Elementary M.1) (M : ClosedSub)
    (hM : M ∈ MSet p) : xi M.1 ≤ WellFounded.rank (PrecM p) M + 2 := by
  refine WellFounded.induction (r := PrecM p) ‹_›
    (C := fun M => M ∈ MSet p → xi M.1 ≤ WellFounded.rank (PrecM p) M + 2) M (fun M ih hM => ?_) hM
  have := MSet.tdlcsc hM
  rcases subsingleton_or_nontrivial M.1 with hs | hn
  · rw [xi_of_subsingleton]
    exact one_le_two.trans le_add_self
  obtain ⟨O, hO, hOc, hm, hu⟩ := exists_cg_sequence M.1
  rw [xi_eq_iSup_add_one (h M hM).ranked hO hOc hm hu, show (2 : Ordinal) = 1 + 1 from
    one_add_one_eq_two.symm, ← add_assoc]
  gcongr
  refine Ordinal.iSup_le fun i => ?_
  -- `R = Res (O i)` as a subgroup of `Sym(ℕ)`
  let O' : Subgroup PermN := (O i).map M.1.subtype
  let φ : O i →* O' := (M.1.subtype.comp (O i).subtype).codRestrict O' fun g => ⟨g, g.2, rfl⟩
  have hφ : Continuous φ := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  have hφs : Function.Surjective φ := by
    rintro ⟨_, g, hg, rfl⟩
    exact ⟨⟨g, hg⟩, rfl⟩
  let j : Res (O i) →* PermN := M.1.subtype.comp ((O i).subtype.comp (Res (O i)).subtype)
  have hOi : TDLCSC (O i) := .of_isOpen (hO i)
  have hj : IsClosedEmbedding j := M.2.isClosedEmbedding_subtypeVal.comp
    ((Subgroup.isClosed_of_isOpen _ (hO i)).isClosedEmbedding_subtypeVal.comp
      res_closed.isClosedEmbedding_subtypeVal)
  let R : ClosedSub := ⟨j.range, by simpa using hj.isClosed_range⟩
  have hRM : R.1 ≤ M.1 := by rintro _ ⟨g, rfl⟩; exact g.1.1.2
  have hRm : R ∈ MSet p := MSet.of_le hM hRM
  have := MSet.tdlcsc hRm
  have hle : xi (Res (O i)) ≤ xi R.1 := xi_le_of_injective (h R hRm).ranked j.rangeRestrict
    (hj.continuous.subtype_mk _) fun x y hxy =>
      hj.injective (show j x = j y from congrArg (fun z : j.range => (z : PermN)) hxy)
  by_cases hR : R.1 = ⊥
  · have : Subsingleton (Res (O i)) := ⟨fun x y => hj.injective (by
      have h1 : ∀ x, j x = 1 := fun x => by
        have : j x ∈ R.1 := ⟨x, rfl⟩
        rwa [hR, Subgroup.mem_bot] at this
      rw [h1, h1])⟩
    rw [xi_of_subsingleton]
    exact le_add_self
  · have hprec : PrecM p R M := by
      refine ⟨hRm, hM, hR, O', ?_, ?_, (hOc i).of_surjective φ hφ hφs, ?_⟩
      · rintro _ ⟨g, -, rfl⟩; exact g.2
      · convert hO i
        ext g
        exact ⟨fun ⟨k, hk, hkg⟩ => by rwa [← Subtype.ext hkg], fun hg => ⟨g, hg, rfl⟩⟩
      · rintro _ ⟨g, rfl⟩
        exact ⟨φ g.1, res_map hφ g.2, rfl⟩
    refine (hle.trans (ih R hprec hRm)).trans ?_
    have h1 := Order.add_one_le_of_lt (WellFounded.rank_lt_of_rel hprec)
    rw [show (2 : Ordinal) = 1 + 1 from one_add_one_eq_two.symm, ← add_assoc]
    gcongr

/-- **Theorem 1.** For every prime `p` there is a compactly generated amenable t.d.l.c.s.c. group that has a
pro-`p` compact open subgroup and is not elementary. -/
theorem theorem_1 (p : ℕ) [Fact p.Prime] :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : TDLCSC G), CG G ∧ Amenable G ∧
      (∃ V : Subgroup G, IsOpen (V : Set G) ∧ IsCompact (V : Set G) ∧ ProP p V) ∧
        ¬ Elementary G := by
  obtain ⟨M, hM, hMe⟩ : ∃ M ∈ MSet p, ¬ Elementary M.1 := by
    by_contra! h
    have := wellFounded_precM h
    let _ := upgradeStandardBorel ClosedSub
    obtain ⟨γ, hγ, hr⟩ := kunen_martin (PrecM p) (lemma_10 p)
    have h3 : γ + 3 < ω₁ := by
      have := fun o (ho : o < ω₁) => (Cardinal.isSuccLimit_omega 1).add_one_lt ho
      have h4 := this _ (this _ (this _ hγ))
      convert h4 using 1
      rw [add_assoc, add_assoc]
      norm_num
    obtain ⟨G, _, _, K, hG, -, hK, hKp, hle⟩ := proposition_8 p (γ + 3) h3
    have := hG.tdlcsc
    obtain ⟨M, hM, i, hi, hinj⟩ := MSet.exists_embedding hG.amenable hK hKp
    have := MSet.tdlcsc hM
    have h5 : γ + 3 ≤ γ + 2 := hle.trans ((xi_le_of_injective (h M hM).ranked i hi hinj).trans
      ((xi_le_rank h M hM).trans (by gcongr; exact hr M)))
    have h6 : (3 : Ordinal.{0}) ≤ 2 := (add_le_add_iff_left γ).1 h5
    exact absurd h6 (not_le.2 (by exact_mod_cast (by norm_num : (2 : ℕ) < 3)))
  have := MSet.tdlcsc hM
  obtain ⟨O, hO, hOc, hm, hu⟩ := exists_cg_sequence M.1
  obtain ⟨i, hi⟩ : ∃ i, ¬ Elementary (O i) := by
    by_contra! h
    exact hMe (.directedUnion M.1 ℕ O hO hm.directed_le hu h)
  have hOT : TDLCSC (O i) := .of_isOpen (hO i)
  have hOcl := Subgroup.isClosed_of_isOpen _ (hO i)
  refine ⟨O i, _, _, hOT, hOc i, hM.1.subgroup hOcl, ?_, hi⟩
  obtain ⟨-, V, hV, hVp⟩ := hM
  have := hVp.compact
  have : TDLC V := { }
  have hVO : ProP p (V.subgroupOf (O i)) := by
    refine hVp.of_isClosedEmbedding (((O i).subtype.comp (V.subgroupOf (O i)).subtype).codRestrict V
      fun x => x.2) (.of_comp IsEmbedding.subtypeVal (hOcl.isClosedEmbedding_subtypeVal.comp ?_))
    exact ((Subgroup.isClosed_of_isOpen _ hV).preimage
      continuous_subtype_val).isClosedEmbedding_subtypeVal
  exact ⟨V.subgroupOf (O i), hV.preimage continuous_subtype_val,
    isCompact_iff_compactSpace.2 hVO.compact, hVO⟩

end AmenableNonElementaryGroup
