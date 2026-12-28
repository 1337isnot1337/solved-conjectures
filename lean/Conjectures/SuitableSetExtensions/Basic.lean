import Conjectures.BohrSuitableSets.Countable
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.Metrizable.Basic

/-!
# The four classes, lifting a suitable set, and metrizable groups

`IsSuitable` is reused from `BohrSuitableSets.Countable`: `S` is discrete, `S ∪ {1}` is closed and
`S` generates a dense subgroup. This file defines the four classes of groups in Problem 3.1,
proves Lemma 2 (`isSuitable_lift`, `closure_lift`) and shows that every metrizable group has a
suitable set (`inS_of_firstCountable`), a theorem of Comfort, Morris, Robbie, Svetlichny and Tkačenko.
-/

universe u

open Set Filter Topology Pointwise

namespace SuitableSetExtensions

export BohrSuitableSets (IsSuitable)

section Classes

variable (G : Type u) [Group G] [TopologicalSpace G]

/-- `G` has a suitable set. -/
def InS : Prop := ∃ S : Set G, IsSuitable S

/-- `G` has a suitable set that is closed in `G`. -/
def InSc : Prop := ∃ S : Set G, IsSuitable S ∧ IsClosed S

/-- `G` has a suitable set that generates `G` algebraically. -/
def InSg : Prop := ∃ S : Set G, IsSuitable S ∧ Subgroup.closure S = ⊤

/-- `G` has a closed suitable set that generates `G` algebraically. -/
def InScg : Prop := ∃ S : Set G, IsSuitable S ∧ IsClosed S ∧ Subgroup.closure S = ⊤

end Classes

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- For a suitable set, every `g ≠ 1` has a neighborhood with no point of `S` other than `g`. -/
theorem _root_.BohrSuitableSets.IsSuitable.isolate {S : Set G} (hS : IsSuitable S) {g : G}
    (hg : g ≠ 1) : ∃ V ∈ 𝓝 g, ∀ s ∈ S, s ∈ V → s = g := by
  by_cases hgS : g ∈ S
  · obtain ⟨U, hU, hUS⟩ := discreteTopology_subtype_iff'.1 hS.1 g hgS
    have hgU : g ∈ U := (hUS.symm ▸ mem_singleton g : g ∈ U ∩ S).1
    exact ⟨U, hU.mem_nhds hgU, fun s hs hsU => by
      have : s ∈ U ∩ S := ⟨hsU, hs⟩
      rwa [hUS] at this⟩
  · refine ⟨(S ∪ {1})ᶜ, hS.2.1.isOpen_compl.mem_nhds ?_, fun s hs hsU => (hsU (.inl hs)).elim⟩
    rintro (h | h)
    exacts [hgS h, hg h]

/-- The converse of `IsSuitable.isolate` for a set without `1`. -/
theorem isSuitable_of_isolate [T2Space G] {S : Set G} (h1 : (1 : G) ∉ S)
    (h : ∀ g ≠ 1, ∃ V ∈ 𝓝 g, ∀ s ∈ S, s ∈ V → s = g)
    (hS : Dense (Subgroup.closure S : Set G)) : IsSuitable S :=
  BohrSuitableSets.isSuitable_of_locally_finite h1 (fun g hg => by
    obtain ⟨V, hV, hVS⟩ := h g hg
    exact ⟨V, hV, (finite_singleton g).subset fun s hs => hVS s hs.2 hs.1⟩) hS

omit [TopologicalSpace G] in
theorem closure_diff_one (S : Set G) : Subgroup.closure (S \ {1}) = Subgroup.closure S :=
  Subgroup.closure_sdiff_one S

/-- A suitable set stays suitable without the neutral element. -/
theorem _root_.BohrSuitableSets.IsSuitable.diff_one [T2Space G] {S : Set G} (hS : IsSuitable S) :
    IsSuitable (S \ {1}) :=
  isSuitable_of_isolate (by simp) (fun g hg => by
    obtain ⟨V, hV, h⟩ := hS.isolate hg
    exact ⟨V, hV, fun s hs => h s hs.1⟩) (by rw [closure_diff_one]; exact hS.2.2)

/-- A suitable set without `1` is closed if some neighborhood of `1` does not meet it. -/
theorem isClosed_of_isolate {S : Set G} (hS : IsSuitable S)
    (h : ∃ V ∈ 𝓝 (1 : G), Disjoint V S) : IsClosed S := by
  obtain ⟨V, hV, hVS⟩ := h
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro g hg
  by_cases hg1 : g = 1
  · subst hg1
    exact mem_of_superset hV fun x hx hxS => hVS.le_bot ⟨hx, hxS⟩
  · filter_upwards [hS.2.1.isOpen_compl.mem_nhds (by simpa [hg1] using hg)] with x hx hxS
    exact hx (.inl hxS)

/-- A closed suitable set stays closed without the neutral element. -/
theorem isClosed_diff_one {S : Set G} (hS : IsSuitable S) (hc : IsClosed S) :
    IsClosed (S \ {1}) := by
  by_cases h1 : (1 : G) ∈ S
  · obtain ⟨U, hU, hUS⟩ := discreteTopology_subtype_iff'.1 hS.1 1 h1
    have : S \ {1} = S ∩ Uᶜ := by
      ext x
      constructor
      · rintro ⟨hx, hx1⟩
        exact ⟨hx, fun hxU => hx1 (hUS ▸ (⟨hxU, hx⟩ : x ∈ U ∩ S))⟩
      · rintro ⟨hx, hxU⟩
        refine ⟨hx, fun hx1 => hxU ?_⟩
        rw [mem_singleton_iff.1 hx1]
        exact (hUS.symm ▸ mem_singleton (1 : G) : (1 : G) ∈ U ∩ S).1
    rw [this]
    exact hc.inter hU.isClosed_compl
  · rwa [sdiff_singleton_eq_self h1]

section Lift

variable [IsTopologicalGroup G] {N : Subgroup G} [N.Normal]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The algebraic part of Lemma 2. -/
theorem closure_lift {S₀ : Set (G ⧸ N)} {T : Set N} {σ : G ⧸ N → G}
    (hσ : ∀ z ∈ S₀, (σ z : G ⧸ N) = z) (h0 : Subgroup.closure S₀ = ⊤)
    (hT : Subgroup.closure T = ⊤) :
    Subgroup.closure (σ '' S₀ ∪ Subtype.val '' T) = ⊤ := by
  set L := Subgroup.closure (σ '' S₀ ∪ Subtype.val '' T)
  have hN : N ≤ L := by
    have : (Subgroup.closure T).map N.subtype ≤ L := by
      rw [MonoidHom.map_closure]
      exact Subgroup.closure_mono subset_union_right
    rwa [hT, ← MonoidHom.range_eq_map, Subgroup.range_subtype] at this
  have hM : L.map (QuotientGroup.mk' N) = ⊤ := by
    rw [eq_top_iff, ← h0, Subgroup.closure_le]
    intro z hz
    exact ⟨σ z, Subgroup.subset_closure (.inl ⟨z, hz, rfl⟩), hσ z hz⟩
  have := Subgroup.comap_map_eq (QuotientGroup.mk' N) L
  rw [hM, Subgroup.comap_top, QuotientGroup.ker_mk', sup_eq_left.2 hN] at this
  exact this.symm

/-- **Lemma 2.** If `σ` lifts a suitable set `S₀ ∌ 1` of `G ⧸ N` and `σ(z) → 1` as `z → 1` in `S₀`,
then the union of `σ(S₀)` and a suitable set `T ∌ 1` of `N` is suitable for `G`. -/
theorem isSuitable_lift [T2Space G] (hN : IsClosed (N : Set G)) {S₀ : Set (G ⧸ N)} {T : Set N}
    {σ : G ⧸ N → G} (hS : IsSuitable S₀) (hS1 : (1 : G ⧸ N) ∉ S₀) (hT : IsSuitable T)
    (hT1 : (1 : N) ∉ T) (hσ : ∀ z ∈ S₀, (σ z : G ⧸ N) = z)
    (hlim : Tendsto σ (𝓝[S₀] 1) (𝓝 1)) : IsSuitable (σ '' S₀ ∪ Subtype.val '' T) := by
  refine isSuitable_of_isolate ?_ ?_ ?_
  · rintro (⟨z, hz, h⟩ | ⟨t, ht, h⟩)
    · exact hS1 (by rw [← hσ z hz, h] at hz; exact hz)
    · exact hT1 (by rwa [show t = 1 from Subtype.ext h] at ht)
  · intro g hg
    have h1 : ∃ V ∈ 𝓝 g, ∀ s ∈ Subtype.val '' T, s ∈ V → s = g := by
      by_cases hgN : g ∈ N
      · obtain ⟨V, hV, h⟩ := hT.isolate (g := ⟨g, hgN⟩) fun h => hg (congrArg Subtype.val h)
        obtain ⟨W, hW, hWV⟩ := mem_nhds_subtype _ _ _ |>.1 hV
        refine ⟨W, hW, ?_⟩
        rintro _ ⟨t, ht, rfl⟩ htW
        exact congrArg Subtype.val (h t ht (hWV htW))
      · refine ⟨(N : Set G)ᶜ, hN.isOpen_compl.mem_nhds hgN, ?_⟩
        rintro _ ⟨t, ht, rfl⟩ htW
        exact (htW t.2).elim
    have h2 : ∃ V ∈ 𝓝 g, ∀ s ∈ σ '' S₀, s ∈ V → s = g := by
      by_cases hx : (g : G ⧸ N) = 1
      · obtain ⟨A, B, hA, hB, hgA, hB1, hAB⟩ := t2_separation hg
        have h3 := mem_nhdsWithin_iff_exists_mem_nhds_inter.1 (hlim (hB.mem_nhds hB1))
        obtain ⟨O, hO, hOS⟩ := h3
        refine ⟨A ∩ (QuotientGroup.mk : G → G ⧸ N) ⁻¹' O, inter_mem (hA.mem_nhds hgA)
          (QuotientGroup.continuous_mk.continuousAt.preimage_mem_nhds (by rwa [hx])), ?_⟩
        rintro _ ⟨z, hz, rfl⟩ ⟨h4, h5⟩
        rw [mem_preimage, hσ z hz] at h5
        exact (hAB.le_bot ⟨h4, hOS ⟨h5, hz⟩⟩).elim
      · obtain ⟨V, hV, h⟩ := hS.isolate hx
        have hV' := QuotientGroup.continuous_mk.continuousAt.preimage_mem_nhds hV
        by_cases he : σ (g : G ⧸ N) = g
        · refine ⟨_, hV', ?_⟩
          rintro _ ⟨z, hz, rfl⟩ h4
          rw [mem_preimage, hσ z hz] at h4
          rw [h z hz h4, he]
        · refine ⟨_, inter_mem hV' (isOpen_compl_singleton.mem_nhds (Ne.symm he)), ?_⟩
          rintro _ ⟨z, hz, rfl⟩ ⟨h4, h5⟩
          rw [mem_preimage, hσ z hz] at h4
          exact (h5 (by rw [h z hz h4]; rfl)).elim
    obtain ⟨V, hV, hV'⟩ := h1
    obtain ⟨W, hW, hW'⟩ := h2
    refine ⟨V ∩ W, inter_mem hV hW, ?_⟩
    rintro s (hs | hs) hsV
    exacts [hW' s hs hsV.2, hV' s hs hsV.1]
  · set L := (Subgroup.closure (σ '' S₀ ∪ Subtype.val '' T)).topologicalClosure with hL
    have hLc : IsClosed (L : Set G) := Subgroup.isClosed_topologicalClosure _
    have hsub : σ '' S₀ ∪ Subtype.val '' T ⊆ L :=
      Subgroup.subset_closure.trans (Subgroup.le_topologicalClosure _)
    have hNL : N ≤ L := by
      have h1 : Subgroup.closure T ≤ L.comap N.subtype :=
        (Subgroup.closure_le _).2 fun t ht => hsub (.inr ⟨t, ht, rfl⟩)
      have h2 : IsClosed ((L.comap N.subtype : Subgroup N) : Set N) :=
        hLc.preimage continuous_subtype_val
      intro x hx
      exact h2.closure_subset_iff.2 h1 (hT.2.2 ⟨x, hx⟩)
    have hpre : (L.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) = L := by
      rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk', sup_eq_left.2 hNL]
    have hMc : IsClosed ((L.map (QuotientGroup.mk' N) : Subgroup (G ⧸ N)) : Set (G ⧸ N)) := by
      rw [← (QuotientGroup.isQuotientMap_mk (N := N)).isClosed_preimage]
      have : ((L.map (QuotientGroup.mk' N)).comap (QuotientGroup.mk' N) : Set G) = L := by
        rw [hpre]
      exact (congrArg IsClosed this).mpr hLc
    have hM : L.map (QuotientGroup.mk' N) = ⊤ := by
      refine eq_top_iff.2 fun x _ => ?_
      refine hMc.closure_subset_iff.2 (?_ : (Subgroup.closure S₀ : Set (G ⧸ N)) ⊆ _) (hS.2.2 x)
      refine (Subgroup.closure_le _).2 fun z hz => ?_
      exact ⟨σ z, hsub (.inl ⟨z, hz, rfl⟩), hσ z hz⟩
    rw [hM, Subgroup.comap_top] at hpre
    intro x
    have : x ∈ L := hpre ▸ Subgroup.mem_top x
    exact this

/-- Lemma 2 in the form in which Theorems 2 and 3 use it. -/
theorem extension_of_lift [T2Space G] (hN : IsClosed (N : Set G)) (hNS : InS N)
    (h : ∀ S₀ : Set (G ⧸ N), IsSuitable S₀ → (1 : G ⧸ N) ∉ S₀ →
      ∃ σ : G ⧸ N → G, (∀ z ∈ S₀, (σ z : G ⧸ N) = z) ∧ Tendsto σ (𝓝[S₀] 1) (𝓝 1)) :
    (InS (G ⧸ N) → InS G) ∧ (InSg N → InSg (G ⧸ N) → InSg G) := by
  have := hN
  constructor
  · rintro ⟨S, hS⟩
    obtain ⟨T, hT⟩ := hNS
    obtain ⟨σ, h1, h2⟩ := h _ hS.diff_one (by simp)
    exact ⟨_, isSuitable_lift hN hS.diff_one (by simp) hT.diff_one (by simp) h1 h2⟩
  · rintro ⟨T, hT, hTg⟩ ⟨S, hS, hSg⟩
    obtain ⟨σ, h1, h2⟩ := h _ hS.diff_one (by simp)
    exact ⟨_, isSuitable_lift hN hS.diff_one (by simp) hT.diff_one (by simp) h1 h2,
      closure_lift h1 (by rwa [closure_diff_one]) (by rwa [closure_diff_one])⟩

/-- Theorem 3.11 (b) of Tkachenko's survey
and the corresponding case of the sentence after it: the classes defined by closed
suitable sets are closed under extensions. -/
theorem extension_closed [T2Space G] (hN : IsClosed (N : Set G)) :
    (InSc N → InSc (G ⧸ N) → InSc G) ∧ (InScg N → InScg (G ⧸ N) → InScg G) := by
  have := hN
  let σ : G ⧸ N → G := Quotient.out
  have hσ (z : G ⧸ N) : (σ z : G ⧸ N) = z := Quotient.out_eq z
  have key (T : Set N) (S : Set (G ⧸ N)) (hT : IsSuitable T) (hTc : IsClosed T)
      (hS : IsSuitable S) (hSc : IsClosed S) :
      IsSuitable (σ '' (S \ {1}) ∪ Subtype.val '' (T \ {1})) ∧
        IsClosed (σ '' (S \ {1}) ∪ Subtype.val '' (T \ {1}) : Set G) := by
    have hSc' := isClosed_diff_one hS hSc
    have hTc' := isClosed_diff_one hT hTc
    have h1 : IsSuitable (σ '' (S \ {1}) ∪ Subtype.val '' (T \ {1}) : Set G) := by
      refine isSuitable_lift hN hS.diff_one (by simp) hT.diff_one (by simp)
        (fun z _ => hσ z) ?_
      rw [show 𝓝[S \ {1}] (1 : G ⧸ N) = ⊥ by
        rw [← notMem_closure_iff_nhdsWithin_eq_bot, hSc'.closure_eq]; simp]
      exact tendsto_bot
    refine ⟨h1, isClosed_of_isolate h1 ⟨(QuotientGroup.mk : G → G ⧸ N) ⁻¹' (S \ {1})ᶜ ∩
      (Subtype.val '' (T \ {1}))ᶜ, inter_mem ?_ ?_, ?_⟩⟩
    · exact QuotientGroup.continuous_mk.continuousAt.preimage_mem_nhds
        (hSc'.isOpen_compl.mem_nhds (by simp))
    · exact (hN.isClosedMap_subtype_val _ hTc').isOpen_compl.mem_nhds (by simp)
    · rw [Set.disjoint_left]
      rintro _ ⟨h2, h3⟩ (⟨z, hz, rfl⟩ | h)
      · exact h2 (by rwa [hσ z])
      · exact h3 h
  constructor
  · rintro ⟨T, hT, hTc⟩ ⟨S, hS, hSc⟩
    exact ⟨_, key T S hT hTc hS hSc⟩
  · rintro ⟨T, hT, hTc, hTg⟩ ⟨S, hS, hSc, hSg⟩
    exact ⟨_, (key T S hT hTc hS hSc).1, (key T S hT hTc hS hSc).2,
      closure_lift (fun z _ => hσ z) (by rwa [closure_diff_one])
        (by rwa [closure_diff_one])⟩

end Lift

/-- Every first countable Hausdorff group, and so every metrizable group, has a suitable set. -/
theorem inS_of_firstCountable [IsTopologicalGroup G] [T2Space G] [FirstCountableTopology G] :
    InS G := by
  obtain ⟨U, hUn, hUa, hUb, hUs⟩ : ∃ U : ℕ → Set G, (∀ n, U n ∈ 𝓝 1) ∧ Antitone U ∧
      (∀ V ∈ 𝓝 (1 : G), ∃ n, U n ⊆ V) ∧ ∀ n, ∀ x ∈ U n, x⁻¹ ∈ U n := by
    obtain ⟨U, hU⟩ := (𝓝 (1 : G)).exists_antitone_basis
    refine ⟨fun n => U n ∩ (U n)⁻¹, fun n => ?_, fun m n h x hx => ⟨hU.2 h hx.1, hU.2 h hx.2⟩,
      fun V hV => ?_, fun n x hx => ⟨hx.2, by simpa using hx.1⟩⟩
    · exact inter_mem (hU.1.mem_of_mem trivial)
        (inv_mem_nhds_one G (hU.1.mem_of_mem trivial))
    · obtain ⟨m, -, hm⟩ := hU.1.mem_iff.1 hV
      exact ⟨m, inter_subset_left.trans hm⟩
  let A : ℕ → Set G := fun n => Nat.casesOn n univ U
  -- a maximal separated subset of `A n`
  have hex n : ∃ S ⊆ A n, (∀ s ∈ S, ∀ t ∈ S, s⁻¹ * t ∈ U n → s = t) ∧
      ∀ x ∈ A n, ∃ s ∈ S, s⁻¹ * x ∈ U n := by
    obtain ⟨S, hS⟩ := zorn_subset {S : Set G | S ⊆ A n ∧ ∀ s ∈ S, ∀ t ∈ S, s⁻¹ * t ∈ U n → s = t}
      (by
        intro c hc hch
        refine ⟨⋃₀ c, ⟨sUnion_subset fun s hs => (hc hs).1, ?_⟩, fun s => subset_sUnion_of_mem⟩
        rintro s ⟨a, ha, hsa⟩ t ⟨b, hb, htb⟩ h
        rcases hch.total ha hb with hab | hab
        · exact (hc hb).2 s (hab hsa) t htb h
        · exact (hc ha).2 s hsa t (hab htb) h)
    refine ⟨S, hS.prop.1, hS.prop.2, fun x hx => ?_⟩
    by_contra hcon
    push Not at hcon
    have h1 : insert x S ∈ {S : Set G | S ⊆ A n ∧ ∀ s ∈ S, ∀ t ∈ S, s⁻¹ * t ∈ U n → s = t} := by
      refine ⟨insert_subset hx hS.prop.1, ?_⟩
      rintro s (rfl | hs) t (rfl | ht) h
      · rfl
      · exact (hcon t ht (by simpa using hUs n _ h)).elim
      · exact (hcon s hs h).elim
      · exact hS.prop.2 s hs t ht h
    have h2 : x ∈ S := hS.2 h1 (subset_insert _ _) (mem_insert _ _)
    exact hcon x h2 (by simpa using mem_of_mem_nhds (hUn n))
  choose S hSA hSs hSm using hex
  refine ⟨(⋃ n, S n) \ {1}, BohrSuitableSets.isSuitable_of_locally_finite (by simp) ?_ ?_⟩
  · intro g hg
    -- every point has a neighborhood with at most one point of `S n`
    have h1 n : ∃ V ∈ 𝓝 g, (V ∩ S n).Subsingleton := by
      have hc : Tendsto (fun p : G × G => p.1⁻¹ * p.2) (𝓝 g ×ˢ 𝓝 g) (𝓝 1) := by
        have : ContinuousAt (fun p : G × G => p.1⁻¹ * p.2) (g, g) := by fun_prop
        simpa [ContinuousAt, nhds_prod_eq] using this
      obtain ⟨V, hV, W, hW, hVW⟩ := mem_prod_iff.1 (hc (hUn n))
      refine ⟨V ∩ W, inter_mem hV hW, fun s hs t ht => hSs n s hs.2 t ht.2 ?_⟩
      exact hVW (mk_mem_prod hs.1.1 ht.1.2)
    choose V hV hVS using h1
    obtain ⟨A', B', hA', hB', hgA, hB1, hAB⟩ := t2_separation hg
    obtain ⟨m, hm⟩ := hUb _ (hB'.mem_nhds hB1)
    refine ⟨A' ∩ ⋂ n ∈ Iic m, V n, inter_mem (hA'.mem_nhds hgA)
      ((biInter_mem (finite_Iic m)).2 fun n _ => hV n), ?_⟩
    refine ((finite_Iic m).biUnion fun n _ => (hVS n).finite).subset ?_
    rintro x ⟨⟨hx, hxV⟩, hxS, -⟩
    obtain ⟨n, hn⟩ := mem_iUnion.1 hxS
    have hnm : n ≤ m := by
      by_contra hlt
      obtain ⟨j, rfl⟩ : ∃ j, n = j + 1 := ⟨n - 1, by omega⟩
      exact hAB.le_bot ⟨hx, hm (hUa (by omega : m ≤ j) (hSA _ hn))⟩
    exact mem_biUnion (x := n) hnm ⟨mem_iInter₂.1 hxV n hnm, hn⟩
  · rw [closure_diff_one]
    set L := Subgroup.closure (⋃ n, S n)
    have hSL n : S n ⊆ L := (subset_iUnion S n).trans Subgroup.subset_closure
    have step (x : G) : ∀ n, ∃ l ∈ L, l⁻¹ * x ∈ A n := by
      intro n
      induction n with
      | zero => exact ⟨1, L.one_mem, trivial⟩
      | succ n ih =>
        obtain ⟨l, hl, hlx⟩ := ih
        obtain ⟨s, hs, hsx⟩ := hSm n _ hlx
        exact ⟨l * s, L.mul_mem hl (hSL n hs), by simpa [mul_assoc] using hsx⟩
    intro x
    rw [mem_closure_iff_nhds]
    intro V hV
    have hc : Tendsto (fun u : G => x * u⁻¹) (𝓝 1) (𝓝 x) := by
      have : ContinuousAt (fun u : G => x * u⁻¹) 1 := by fun_prop
      simpa [ContinuousAt] using this
    obtain ⟨n, hn⟩ := hUb _ (hc hV)
    obtain ⟨l, hl, hlx⟩ := step x (n + 1)
    exact ⟨l, by simpa using hn hlx, hl⟩

end SuitableSetExtensions
