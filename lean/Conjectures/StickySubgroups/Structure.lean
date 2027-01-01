import Conjectures.StickySubgroups.Simplicity
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.ClosedSubgroup

/-!
# Lemma 7(c), the class `𝒮`, and Theorem 2(1)
-/

namespace StickySubgroups

open Filter Topology

/-- The class `𝒮`: the t.d.l.c. groups that are non-discrete, compactly generated and topologically
simple. -/
structure InS (G : Type) [Group G] [TopologicalSpace G] : Prop where
  isTopologicalGroup : IsTopologicalGroup G
  t2 : T2Space G
  totallyDisconnected : TotallyDisconnectedSpace G
  locallyCompact : LocallyCompactSpace G
  nondiscrete : ¬DiscreteTopology G
  compactlyGenerated : ∃ K : Set G, IsCompact K ∧ Subgroup.closure K = ⊤
  nontrivial : Nontrivial G
  topologicallySimple : ∀ N : Subgroup G, N.Normal → IsClosed (N : Set G) → N = ⊥ ∨ N = ⊤

/-- Generators of a group of permutations, as generators of the group type. -/
theorem closure_lift {Ω : Type} {K V : Subgroup (Equiv.Perm Ω)} (hV : V ≤ K)
    {T : Set (Equiv.Perm Ω)} (hT : T ⊆ K)
    (h : K ≤ Subgroup.closure ((V : Set (Equiv.Perm Ω)) ∪ T)) :
    Subgroup.closure ((stab K V ∅ : Set K) ∪ Subtype.val ⁻¹' T) = ⊤ := by
  refine Subgroup.map_injective K.subtype_injective ?_
  rw [MonoidHom.map_closure, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  have e : K.subtype '' ((stab K V ∅ : Set K) ∪ Subtype.val ⁻¹' T) =
      (V : Set (Equiv.Perm Ω)) ∪ T := by
    ext g
    constructor
    · rintro ⟨g, h | h, rfl⟩
      · exact .inl h.1
      · exact .inr h
    · rintro (h | h)
      · exact ⟨⟨g, hV h⟩, .inl ⟨h, by simp⟩, rfl⟩
      · exact ⟨⟨g, hT h⟩, .inr h, rfl⟩
  rw [e]
  refine le_antisymm ((Subgroup.closure_le _).2 ?_) h
  exact Set.union_subset hV hT

theorem compactlyGenerated_of {Ω : Type} {K V : Subgroup (Equiv.Perm Ω)} (h : Adm K V)
    (hc : @IsCompact K (topo h) (stab K V ∅ : Set K)) {T : Set K} (hT : T.Finite)
    (hg : Subgroup.closure ((stab K V ∅ : Set K) ∪ T) = ⊤) :
    ∃ C : Set K, @IsCompact K (topo h) C ∧ Subgroup.closure C = ⊤ := by
  let := topo h
  exact ⟨_, hc.union hT.isCompact, hg⟩

namespace Data

variable {p : ℕ} [Fact p.Prime] (D : Data p)

/-! ### Lemma 7(c) -/

theorem exists_gens_H : ∃ T : Set (Equiv.Perm D.Word), T.Finite ∧ T ⊆ D.H ∧
    D.H ≤ Subgroup.closure ((D.W0 : Set (Equiv.Perm D.Word)) ∪ T) := by
  obtain ⟨F, hF⟩ := D.gen_fin
  have hFk : ∀ a ∈ F, D.κ a = 1 := fun a ha => by
    have : a ∈ D.κ.ker := by rw [hF]; exact Subgroup.subset_closure (.inr ha)
    exact this
  refine ⟨D.bin.shortSwaps ∪ {D.tau [.inr 0] [.inl D.o]} ∪ D.qx [] '' F,
    (D.bin.finite_shortSwaps.union (Set.finite_singleton _)).union (F.finite_toSet.image _), ?_, ?_⟩
  · rintro g ((h | h) | ⟨a, ha, rfl⟩)
    · refine D.V_le_H ?_
      exact D.bin.closure_shortSwaps.le (Subgroup.subset_closure h)
    · rw [Set.mem_singleton_iff.1 h]; exact D.tau_mem_H' _ _
    · exact D.qx_mem_H (D.c_eq_zero.2 (hFk a ha)) _
  · set T := D.bin.shortSwaps ∪ {D.tau [.inr 0] [.inl D.o]} ∪ D.qx [] '' F
    rw [← D.lemma7a, Subgroup.closure_le]
    have hsub : ∀ t ∈ T, t ∈ Subgroup.closure ((D.W0 : Set (Equiv.Perm D.Word)) ∪ T) := fun t ht =>
      Subgroup.subset_closure (.inr ht)
    rintro g (((h | h) | h) | ⟨a, ha, rfl⟩)
    · exact Subgroup.subset_closure (.inl h)
    · have h' : D.V ≤ Subgroup.closure ((D.W0 : Set (Equiv.Perm D.Word)) ∪ T) := by
        rw [V, ← D.bin.closure_shortSwaps, Subgroup.closure_le]
        exact fun t ht => hsub t (.inl (.inl ht))
      exact h' h
    · exact hsub _ (.inl (.inr h))
    · have h' : D.κ.ker ≤ (Subgroup.closure ((D.W0 : Set (Equiv.Perm D.Word)) ∪ T)).comap
          (D.qx []) := by
        rw [hF, Subgroup.closure_le]
        rintro b (hb | hb)
        · exact Subgroup.subset_closure (.inl (D.qroot_mem_W0 hb))
        · exact hsub _ (.inr ⟨b, hb, rfl⟩)
      exact h' ha

theorem exists_gens_S : ∃ T : Set (Equiv.Perm D.Word), T.Finite ∧ T ⊆ D.S ∧
    D.S ≤ Subgroup.closure ((D.W0 : Set (Equiv.Perm D.Word)) ∪ T) := by
  obtain ⟨T, hT, h1, h2⟩ := D.exists_gens_H
  refine ⟨T ∪ {D.z [.inr 0]}, hT.union (Set.finite_singleton _),
    Set.union_subset (h1.trans D.H_le_S) (Set.singleton_subset_iff.2 (D.z_mem_S _)), ?_⟩
  rw [← D.lemma7b_S, Subgroup.closure_le]
  rintro g (h | h)
  · exact Subgroup.closure_mono (Set.union_subset_union_right _ Set.subset_union_left) (h2 h)
  · exact Subgroup.subset_closure (.inr (.inr h))

theorem exists_gens_G : ∃ T : Set (Equiv.Perm D.Word), T.Finite ∧ T ⊆ D.G ∧
    D.G ≤ Subgroup.closure ((D.W : Set (Equiv.Perm D.Word)) ∪ T) := by
  obtain ⟨T, hT, h1, h2⟩ := D.exists_gens_S
  refine ⟨T, hT, h1.trans D.S_le_G, ?_⟩
  rw [← D.lemma7b_G, Subgroup.closure_le]
  rintro g (h | h)
  · exact Subgroup.closure_mono (Set.union_subset_union_left _ D.W0_le_W) (h2 h)
  · exact Subgroup.subset_closure (.inl h)

theorem W0_le_S : D.W0 ≤ D.S := D.W0_le_H.trans D.H_le_S

theorem finite_lift {K : Subgroup (Equiv.Perm D.Word)} {T : Set (Equiv.Perm D.Word)}
    (hT : T.Finite) : (Subtype.val ⁻¹' T : Set K).Finite :=
  hT.preimage Subtype.val_injective.injOn

/-- **Lemma 7(c)**: compact generation. -/
theorem lemma7c_H : ∃ K : Set D.H, IsCompact K ∧ Subgroup.closure K = ⊤ := by
  obtain ⟨T, hT, h1, h2⟩ := D.exists_gens_H
  exact compactlyGenerated_of D.admH D.isCompact_W0H (D.finite_lift hT)
    (closure_lift D.W0_le_H h1 h2)

theorem lemma7c_S : ∃ K : Set D.S, IsCompact K ∧ Subgroup.closure K = ⊤ := by
  obtain ⟨T, hT, h1, h2⟩ := D.exists_gens_S
  exact compactlyGenerated_of D.admS D.isCompact_W0S (D.finite_lift hT)
    (closure_lift D.W0_le_S h1 h2)

theorem lemma7c_G : ∃ K : Set D.G, IsCompact K ∧ Subgroup.closure K = ⊤ := by
  obtain ⟨T, hT, h1, h2⟩ := D.exists_gens_G
  exact compactlyGenerated_of D.admG D.isCompact_WG (D.finite_lift hT) (closure_lift D.W_le_G h1 h2)

/-- **Lemma 7(c)**: second countability. -/
instance : SecondCountableTopology D.H := by
  obtain ⟨T, hT, h1, h2⟩ := D.exists_gens_H
  exact secondCountable D.admH _ (D.finite_lift hT) (closure_lift D.W0_le_H h1 h2)

instance : SecondCountableTopology D.S := by
  obtain ⟨T, hT, h1, h2⟩ := D.exists_gens_S
  exact secondCountable D.admS _ (D.finite_lift hT) (closure_lift D.W0_le_S h1 h2)

instance : SecondCountableTopology D.G := by
  obtain ⟨T, hT, h1, h2⟩ := D.exists_gens_G
  exact secondCountable D.admG _ (D.finite_lift hT) (closure_lift D.W_le_G h1 h2)

/-! ### The profinite group `W` -/

/-- `W` as a subgroup of `G`. -/
def WG : Subgroup D.G := D.W.subgroupOf D.G

theorem stab_empty {Γ V : Subgroup (Equiv.Perm D.Word)} : stab Γ V ∅ = V.subgroupOf Γ := by
  ext s; simp [mem_stab, Subgroup.mem_subgroupOf]

theorem isOpen_WG : IsOpen (D.WG : Set D.G) := by
  rw [WG, ← D.stab_empty]; exact isOpen_stab D.admG ∅

theorem isCompact_WG' : IsCompact (D.WG : Set D.G) := by
  rw [WG, ← D.stab_empty]; exact D.isCompact_WG

instance : CompactSpace D.WG := isCompact_iff_compactSpace.1 D.isCompact_WG'

/-- The permutation of the words given by an element of `W`. -/
def pm : D.WG →* Equiv.Perm D.Word := D.G.subtype.comp D.WG.subtype

theorem pm_mem (s : D.WG) : D.pm s ∈ D.W := s.2

theorem pm_injective : Function.Injective D.pm :=
  Subtype.val_injective.comp Subtype.val_injective

/-- An element of `W`, as an element of the group `W`. -/
def mkW (s : Equiv.Perm D.Word) (hs : s ∈ D.W) : D.WG := ⟨⟨s, D.W_le_G hs⟩, hs⟩

@[simp] theorem pm_mkW (s : Equiv.Perm D.Word) (hs : s ∈ D.W) : D.pm (D.mkW s hs) = s := rfl

/-- The pointwise stabilisers of finite sets of words are a basis of neighbourhoods of `1`. -/
theorem nhds_one_WG : (𝓝 (1 : D.WG)).HasBasis (fun _ : Finset D.Word => True)
    fun F => {s | ∀ x ∈ F, D.pm s x = x} := by
  have h := (nhds_one D.admG).comap (Subtype.val : D.WG → D.G)
  have e : 𝓝 (1 : D.WG) = comap Subtype.val (𝓝 (1 : D.G)) := nhds_subtype _ _
  rw [e]
  refine h.congr (fun _ => Iff.rfl) fun F _ => ?_
  ext s
  exact ⟨fun h => h.2, fun h => ⟨s.2, h⟩⟩

theorem isLocallyConstant_pm (x : D.Word) : IsLocallyConstant fun s : D.WG => D.pm s x :=
  (isLocallyConstant_apply D.admG x).comp_continuous continuous_subtype_val

/-- `W` is homeomorphic to the compact space of its labels. -/
noncomputable def labelsHomeo : D.labelsW ≃ₜ D.WG :=
  have : CompactSpace D.labelsW := isCompact_iff_compactSpace.1 D.isCompact_labelsW
  Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective
    (fun m => D.mkW (D.wp m.1) ⟨_, D.isW_of_labels m.2⟩)
    ⟨fun m m' h => Subtype.ext (by
      have h1 : D.wp m.1 = D.wp m'.1 := congrArg D.pm h
      have h2 := (D.isW_of_labels m.2).lab D
      rw [h1] at h2
      exact (h2.unique D ((D.isW_of_labels m'.2).lab D)).1), fun s => by
      have h := D.isW_of_mem (D.pm_mem s)
      exact ⟨⟨_, h.mem, fun x => Multiplicative.toAdd.injective (h.const x)⟩,
        D.pm_injective (h.eq_wp D).symm⟩⟩) <| by
    refine Continuous.subtype_mk ?_ _
    refine continuous_of_locallyConstant D.admG _ (fun m => ⟨_, D.isW_of_labels m.2⟩) fun x => ?_
    exact D.isLocallyConstant_walk x (fun m : D.labelsW => m.1)
      fun v => (continuous_apply v).comp continuous_subtype_val

theorem pm_labelsHomeo (m : D.labelsW) : D.pm (D.labelsHomeo m) = D.wp m.1 := rfl

/-- The homomorphism `s ↦ c_s` from `W` to `ℤ_p`. -/
noncomputable def cW : D.WG →* Multiplicative ℤ_[p] where
  toFun s := Multiplicative.ofAdd (D.cg (D.pm s) [])
  map_one' := by rw [map_one, D.cg_one]; rfl
  map_mul' s t := by
    rw [map_mul, D.cg_mul (D.W_le_G (D.pm_mem s)) (D.W_le_G (D.pm_mem t)),
      D.cg_const (D.pm_mem s)]; rfl

theorem cW_apply (s : D.WG) : D.cW s = Multiplicative.ofAdd (D.cg (D.pm s) []) := rfl

theorem continuous_cW : Continuous D.cW := by
  have h : Continuous (D.cW ∘ D.labelsHomeo) := by
    have e : D.cW ∘ D.labelsHomeo = fun m => D.κ (m.1 []) := by
      funext m
      rw [Function.comp_apply, cW_apply, pm_labelsHomeo, D.cg_eq ((D.isW_of_labels m.2).lab D)]
      rfl
    rw [e]
    exact D.κ_cont.comp ((continuous_apply []).comp continuous_subtype_val)
  exact (D.labelsHomeo.comp_continuous_iff').1 h

theorem surjective_cW : Function.Surjective D.cW := fun a => by
  obtain ⟨s, hs, h⟩ := D.exists_mem_W a.toAdd
  exact ⟨D.mkW s hs, by rw [cW_apply, pm_mkW, h]; rfl⟩

/-- `W₀` as a subgroup of `W`. -/
noncomputable def W0W : Subgroup D.WG := D.cW.ker

theorem mem_W0W {s : D.WG} : s ∈ D.W0W ↔ D.pm s ∈ D.W0 := by
  rw [D.mem_W0 (D.pm_mem s)]
  exact Iff.rfl

instance : D.W0W.Normal := inferInstanceAs D.cW.ker.Normal

theorem isClosed_W0W : IsClosed (D.W0W : Set D.WG) := isClosed_singleton.preimage D.continuous_cW

/-- `W / W₀ ≅ ℤ_p` as topological groups. -/
noncomputable def quotientW : (D.WG ⧸ D.W0W) ≃ₜ* Multiplicative ℤ_[p] :=
  let e : (D.WG ⧸ D.W0W) ≃* Multiplicative ℤ_[p] :=
    QuotientGroup.quotientKerEquivOfSurjective D.cW D.surjective_cW
  have he : Continuous e := D.continuous_cW.quotient_lift _
  { e with
    continuous_toFun := he
    continuous_invFun := (Continuous.homeoOfEquivCompactToT2 (f := e.toEquiv) he).symm.continuous }

/-! ### Small elements of `W₀` -/

theorem isW_copy {s : Equiv.Perm D.Word} {m} (hs : D.IsW s m) (h0 : ∀ x, m x ∈ D.P0) (x : D.Word) :
    D.IsW (D.copy x s) (D.copyM x m) ∧ ∀ v, D.copyM x m v ∈ D.P0 := by
  have hP : ∀ v, D.copyM x m v ∈ D.P0 := fun v => by
    by_cases h : x <+: v
    · simp only [copyM, h, ite_true]; exact h0 _
    · simp only [copyM, h, ite_false]; exact one_mem _
  refine ⟨⟨?_, fun v => (hP v).1, fun v => ?_, fun v i => ?_⟩, hP⟩
  · by_cases hx : x = []
    · subst hx; exact D.copy_self [] hs.root
    · exact D.copy_off (by simpa using hx) s
  · rw [(D.c_eq_zero).2 (hP v).2, (D.c_eq_zero).2 (hP []).2]
  · by_cases h1 : x <+: v
    · obtain ⟨w, rfl⟩ := h1
      rw [List.append_assoc, copy_append, hs.eq, copy_append, copyM_append, List.append_assoc]
    · have e : D.copyM x m v = 1 := by simp [copyM, h1]
      rw [D.copy_off h1, e, map_one, Equiv.Perm.one_apply]
      by_cases h2 : x <+: v ++ [i]
      · rw [← (List.prefix_concat_iff.1 h2).resolve_right h1, D.copy_self x hs.root]
      · exact D.copy_off h2 s

theorem qx_mem_W0 {a : D.A} (ha : a ∈ D.P0) (x : D.Word) : D.qx x a ∈ D.W0 := by
  have hm : ∀ v, D.rootM a v ∈ D.P0 := fun v => by
    cases v
    · exact ha
    · exact one_mem _
  have h := D.isW_copy (D.isW_wp (fun v => (hm v).1) fun v => by
    rw [(D.c_eq_zero).2 (hm v).2, (D.c_eq_zero).2 (hm []).2]) hm x
  have e := h.1.eq_wp D
  change D.copy x (D.wp (D.rootM a)) ∈ D.W0
  rw [e]
  exact D.wp_mem_W0 h.2

/-- There is an element of `P₀` that moves a point of `B`. -/
theorem exists_P0_move : ∃ a ∈ D.P0, ∃ b : D.B, a • b ≠ b := by
  obtain ⟨a, ha, h1⟩ := D.P0.bot_or_exists_ne_one.resolve_left D.P0_ne
  by_contra c
  push Not at c
  exact h1 (D.rigid a (Set.finite_empty.subset fun b hb => (hb (c a ha b)).elim))

theorem infinite_W0 : Infinite D.W0 := by
  obtain ⟨a, ha, b, hb⟩ := D.exists_P0_move
  refine Infinite.of_injective (fun n : ℕ => (⟨D.qx [.inr n] a, D.qx_mem_W0 ha _⟩ : D.W0)) ?_
  intro n m h
  by_contra hnm
  have h1 : D.qx [.inr n] a [.inr n, .inl b] = D.qx [.inr m] a [.inr n, .inl b] :=
    congrArg (fun s : D.W0 => (s : Equiv.Perm D.Word) [.inr n, .inl b]) h
  rw [show ([.inr n, .inl b] : D.Word) = [.inr n] ++ .inl b :: [] from rfl, qx_append,
    D.qx_off] at h1
  · simp at h1; exact hb h1
  · simpa using Ne.symm hnm

instance : Infinite D.W0W := by
  have := D.infinite_W0
  refine Infinite.of_injective (fun s : D.W0 => (⟨D.mkW s s.2.1, D.mem_W0W.2 s.2⟩ : D.W0W)) ?_
  intro s t h
  exact Subtype.ext (congrArg (fun s : D.W0W => D.pm s) h)

/-! ### `W₀` as a subgroup of `S` -/

theorem isOpen_W0S : IsOpen ((D.W0.subgroupOf D.S : Subgroup D.S) : Set D.S) := by
  rw [← D.stab_empty]; exact isOpen_stab D.admS ∅

theorem isCompact_W0S' : IsCompact ((D.W0.subgroupOf D.S : Subgroup D.S) : Set D.S) := by
  rw [← D.stab_empty]; exact D.isCompact_W0S

/-- The subgroup `W₀` of `S` is isomorphic as a topological group to the subgroup `W₀` of `W`. -/
noncomputable def W0SEquiv : D.W0.subgroupOf D.S ≃ₜ* D.W0W :=
  let e : D.W0.subgroupOf D.S ≃* D.W0W :=
    { toFun := fun s => ⟨D.mkW s.1.1 s.2.1, D.mem_W0W.2 s.2⟩
      invFun := fun s => ⟨⟨D.pm s.1, D.W0_le_S (D.mem_W0W.1 s.2)⟩, D.mem_W0W.1 s.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl }
  have he : Continuous e :=
    ((D.continuous_S_G.comp continuous_subtype_val).subtype_mk _).subtype_mk _
  have : CompactSpace (D.W0.subgroupOf D.S) := isCompact_iff_compactSpace.1 D.isCompact_W0S'
  { e with
    continuous_toFun := he
    continuous_invFun := he.continuous_symm_of_equiv_compact_to_t2 (f := e.toEquiv) }

theorem not_discrete {Γ V : Subgroup (Equiv.Perm D.Word)} (h : Adm Γ V)
    (hc : @IsCompact Γ (topo h) (stab Γ V ∅ : Set Γ)) (h0 : D.W0 ≤ Γ) (h1 : D.W0 ≤ V) :
    ¬@DiscreteTopology Γ (topo h) := by
  let := topo h
  intro hd
  have hf := hc.finite_of_discrete
  have := D.infinite_W0
  have hinj : Function.Injective fun s : D.W0 => (⟨⟨s, h0 s.2⟩, h1 s.2, by simp⟩ : stab Γ V ∅) :=
    fun s t e => Subtype.ext (congrArg (fun u : stab Γ V ∅ => ((u : Γ) : Equiv.Perm D.Word)) e)
  have := Infinite.of_injective _ hinj
  exact Set.not_infinite.2 hf (Set.infinite_coe_iff.1 this)

/-! ### The subgroup `S` of `G` -/

/-- `S` as a subgroup of `G`. -/
def SG : Subgroup D.G := D.S.subgroupOf D.G

/-- The group `ℤ_p / ℤ`. -/
abbrev ZpModZ (p : ℕ) [Fact p.Prime] : Type := ℤ_[p] ⧸ (Int.castAddHom ℤ_[p]).range

/-- The homomorphism `g ↦ c_g(∅) + ℤ`. -/
noncomputable def cG : D.G →* Multiplicative (ZpModZ p) where
  toFun g := Multiplicative.ofAdd (QuotientAddGroup.mk (D.cg g []))
  map_one' := by rw [Subgroup.coe_one, D.cg_one]; rfl
  map_mul' g h := by
    rw [Subgroup.coe_mul, D.cg_mul g.2 h.2, ← ofAdd_add, ← QuotientAddGroup.mk_add]
    congr 1
    rw [QuotientAddGroup.eq]
    obtain ⟨k, hk⟩ := D.cg_int g.2 [] ((h : Equiv.Perm D.Word) [])
    exact ⟨k, by change (k : ℤ_[p]) = _; rw [← hk]; ring⟩

theorem ker_cG : D.cG.ker = D.SG := by
  ext g
  have h : g ∈ D.cG.ker ↔ ∃ k : ℤ, (k : ℤ_[p]) = D.cg g [] := by
    change (QuotientAddGroup.mk (D.cg g []) : ZpModZ p) = 0 ↔ _
    rw [QuotientAddGroup.eq_zero_iff]; rfl
  rw [h]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨g.2, fun x => ?_⟩
    obtain ⟨l, hl⟩ := D.cg_int g.2 x []
    exact ⟨l + k, by push_cast; rw [← hl, hk, sub_add_cancel]; rfl⟩
  · intro h
    obtain ⟨k, hk⟩ := h.2 []
    exact ⟨k, hk.symm⟩

instance : D.SG.Normal := D.ker_cG ▸ inferInstance

theorem surjective_cG : Function.Surjective D.cG := fun a => by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective (Multiplicative.toAdd a)
  obtain ⟨s, hs, h⟩ := D.exists_mem_W a
  refine ⟨⟨s, D.W_le_G hs⟩, ?_⟩
  change Multiplicative.ofAdd (QuotientAddGroup.mk (D.cg s [])) = _
  rw [h]; rfl

/-- `G / S ≅ ℤ_p / ℤ`. -/
noncomputable def quotientG : (D.G ⧸ D.SG) ≃* Multiplicative (ZpModZ p) :=
  (QuotientGroup.quotientMulEquivOfEq D.ker_cG.symm).trans
    (QuotientGroup.quotientKerEquivOfSurjective D.cG D.surjective_cG)

/-- `S ∩ W` is dense in `W`. -/
theorem dense_S_W : Dense ((D.SG.subgroupOf D.WG : Subgroup D.WG) : Set D.WG) := by
  set M := (D.SG.subgroupOf D.WG).topologicalClosure with hM
  have hMc : IsClosed (M : Set D.WG) := Subgroup.isClosed_topologicalClosure _
  have h0 : D.cW.ker ≤ M := fun s hs => Subgroup.le_topologicalClosure _
    (D.H_le_S (D.W0_le_H (D.mem_W0W.1 hs)))
  have h1 : M.map D.cW = ⊤ := by
    have hc : IsClosed ((M.map D.cW : Subgroup _) : Set (Multiplicative ℤ_[p])) :=
      (hMc.isCompact.image D.continuous_cW).isClosed
    have hd : DenseRange (Multiplicative.ofAdd ∘ (Int.cast : ℤ → ℤ_[p])) :=
      PadicInt.denseRange_intCast
    have hle : Set.range (Multiplicative.ofAdd ∘ (Int.cast : ℤ → ℤ_[p])) ⊆
        ((M.map D.cW : Subgroup _) : Set (Multiplicative ℤ_[p])) := by
      rintro _ ⟨k, rfl⟩
      have hk := D.zroot_zpow_mem k
      refine ⟨D.mkW _ hk.1, Subgroup.le_topologicalClosure _ hk.2, ?_⟩
      rw [cW_apply, pm_mkW, D.cg_zroot_zpow]; rfl
    refine (Subgroup.eq_top_iff' _).2 fun a => ?_
    exact hc.closure_subset_iff.2 hle (hd a)
  have h2 : M = ⊤ := by
    refine (Subgroup.eq_top_iff' _).2 fun s => ?_
    obtain ⟨t, ht, e⟩ : D.cW s ∈ M.map D.cW := by rw [h1]; trivial
    have h3 : t⁻¹ * s ∈ D.cW.ker := by rw [MonoidHom.mem_ker, map_mul, map_inv, e, inv_mul_cancel]
    have := mul_mem ht (h0 h3)
    rwa [mul_inv_cancel_left] at this
  intro s
  have : s ∈ M := by rw [h2]; trivial
  exact this

/-- `S` is dense in `G`. -/
theorem dense_S : Dense (D.SG : Set D.G) := by
  have h : D.SG.topologicalClosure = ⊤ := by
    refine (Subgroup.eq_top_iff' _).2 fun g => ?_
    obtain ⟨s, hs, hg⟩ := D.exists_S_mul_W g.2
    have h1 : (⟨g * s⁻¹, D.S_le_G hg⟩ : D.G) ∈ D.SG.topologicalClosure :=
      Subgroup.le_topologicalClosure _ hg
    have h2 : (D.mkW s hs : D.G) ∈ D.SG.topologicalClosure := by
      have := map_mem_closure continuous_subtype_val (D.dense_S_W (D.mkW s hs))
        (t := (D.SG : Set D.G)) fun _ h => h
      exact this
    have h3 := mul_mem h1 h2
    have e : (⟨g * s⁻¹, D.S_le_G hg⟩ : D.G) * (D.mkW s hs : D.G) = g :=
      Subtype.ext (inv_mul_cancel_right (g : Equiv.Perm D.Word) s)
    rwa [e] at h3
  intro g
  have : g ∈ D.SG.topologicalClosure := by rw [h]; trivial
  exact this

/-- `G` belongs to the class `𝒮`. -/
theorem inS_G : InS D.G where
  isTopologicalGroup := inferInstance
  t2 := inferInstance
  totallyDisconnected := inferInstance
  locallyCompact := inferInstance
  nondiscrete := D.not_discrete D.admG D.isCompact_WG (D.W0_le_W.trans D.W_le_G) D.W0_le_W
  compactlyGenerated := D.lemma7c_G
  nontrivial := ⟨⟨⟨D.rho, D.H_le_G (D.V_le_H D.rho_mem)⟩, 1,
    fun h => D.rho_ne_one (congrArg Subtype.val h)⟩⟩
  topologicallySimple N hN hc := by
    by_cases h : N = ⊥
    · exact .inl h
    · refine .inr ((Subgroup.eq_top_iff' _).2 fun g => ?_)
      exact hc.closure_subset_iff.2 (D.proposition10_G N h) (D.dense_S g)

/-- `S`, with `W₀` open, belongs to the class `𝒮`. -/
theorem inS_S : InS D.S where
  isTopologicalGroup := inferInstance
  t2 := inferInstance
  totallyDisconnected := inferInstance
  locallyCompact := inferInstance
  nondiscrete := D.not_discrete D.admS D.isCompact_W0S D.W0_le_S le_rfl
  compactlyGenerated := D.lemma7c_S
  nontrivial := D.proposition10_S.toNontrivial
  topologicallySimple N _ _ := D.proposition10_S.eq_bot_or_eq_top_of_normal N

end Data

end StickySubgroups
