import Conjectures.FreeProPCommensuratorRank.Topology
import Conjectures.JustInfiniteDenseNormalSubgroup

/-!
# Types of hereditarily just infinite profinite groups

The definitions of Section 1 of the written proof, following Barnea, Ershov and Weigel (BEW),
*Abstract commensurators of profinite groups*, and proofs of the results of that paper which the
written proof uses.

* `Comm G` (imported) is the group of isomorphisms between open subgroups of `G`, up to agreement
  on an open subgroup, with the topology in which the images of the open subgroups of `G` are a
  basis of neighbourhoods of 1 (the strong topology).  `emb : G →* Comm G` is given by conjugation.
* `virtualCenter L` is the subgroup of all elements whose centralizer is open.
* `Onc L` is the intersection of the open normal subgroups of `L`.
* `ProDiscreteType`, `SimpleType`, `MysteriousType` are the three types.
* An envelope of `G` is a homomorphism `η : G →* L` that is an open embedding, and `envMap` is the
  canonical homomorphism `L →* Comm G`.
* `virtuallyProcyclic_iff` is Proposition 5.1, `trichotomy` is Theorem 5.4 and
  `simpleType_of_envelope` is Proposition 5.5 of BEW.
-/

namespace JustInfiniteCommensuratorTypes

open FreeProPPerfectAutomorphisms FreeProPPerfectAutomorphisms.LocalIso FreeProPCommensuratorRank
  JustInfiniteDenseNormalSubgroup Topology

/-! ### Definitions for topological groups -/

section Defs

variable (L : Type*) [Group L] [TopologicalSpace L]

/-- The intersection of all open normal subgroups. -/
def Onc : Subgroup L := sInf {N | N.Normal ∧ IsOpen (N : Set L)}

/-- A topological group is topologically simple if it is nontrivial and has no closed normal
subgroups except the trivial ones. -/
def TopologicallySimple : Prop :=
  Nontrivial L ∧ ∀ N : Subgroup L, N.Normal → IsClosed (N : Set L) → N = ⊥ ∨ N = ⊤

/-- A topological group is virtually procyclic if some element generates an open subgroup
topologically.  For profinite groups this is what "virtually cyclic" means. -/
def VirtuallyProcyclic [IsTopologicalGroup L] : Prop :=
  ∃ g : L, IsOpen ((Subgroup.zpowers g).topologicalClosure : Set L)

/-- The virtual centre: the elements whose centralizer is open. -/
def virtualCenter [IsTopologicalGroup L] : Subgroup L where
  carrier := {g | IsOpen (Subgroup.centralizer {g} : Set L)}
  one_mem' := by
    have : Subgroup.centralizer {(1 : L)} = ⊤ := by
      ext x; simp [Subgroup.mem_centralizer_singleton_iff]
    change IsOpen _
    rw [this]
    exact isOpen_univ
  mul_mem' {a b} ha hb := by
    refine Subgroup.isOpen_mono (H₁ := Subgroup.centralizer {a} ⊓ Subgroup.centralizer {b}) ?_
      (ha.inter hb)
    rintro x ⟨h1, h2⟩
    replace h1 : x ∈ Subgroup.centralizer {a} := h1
    replace h2 : x ∈ Subgroup.centralizer {b} := h2
    rw [ Subgroup.mem_centralizer_singleton_iff] at h1 h2
    rw [Subgroup.mem_centralizer_singleton_iff, ← mul_assoc, h1, mul_assoc, h2, mul_assoc]
  inv_mem' {a} ha := by
    refine Subgroup.isOpen_mono (H₁ := Subgroup.centralizer {a}) (fun x h => ?_) ha
    rw [Subgroup.mem_centralizer_singleton_iff] at h ⊢
    rw [mul_inv_eq_iff_eq_mul, mul_assoc, h, inv_mul_cancel_left]

end Defs

section General

variable {L : Type*} [Group L] [TopologicalSpace L]

theorem Onc_le {N : Subgroup L} (h : N.Normal) (ho : IsOpen (N : Set L)) : Onc L ≤ N :=
  sInf_le ⟨h, ho⟩

theorem le_Onc {K : Subgroup L} (h : ∀ N : Subgroup L, N.Normal → IsOpen (N : Set L) → K ≤ N) :
    K ≤ Onc L := le_sInf fun N hN => h N hN.1 hN.2

variable (L) in
theorem Onc_normal : (Onc L).Normal :=
  ⟨fun x hx g => Subgroup.mem_sInf.2 fun N hN =>
    hN.1.conj_mem x (Subgroup.mem_sInf.1 hx N hN) g⟩

variable [IsTopologicalGroup L]

variable (L) in
theorem isClosed_Onc : IsClosed (Onc L : Set L) := by
  rw [Onc, Subgroup.coe_sInf]
  exact isClosed_biInter fun N hN => N.isClosed_of_isOpen hN.2

theorem mem_virtualCenter_iff {g : L} : g ∈ virtualCenter L ↔
    ∃ U : Subgroup L, IsOpen (U : Set L) ∧ ∀ u ∈ U, g * u = u * g := by
  constructor
  · exact fun h => ⟨_, h, fun u hu => (Subgroup.mem_centralizer_singleton_iff.1 hu).symm⟩
  · rintro ⟨U, hU, h⟩
    exact Subgroup.isOpen_mono (H₁ := U)
      (fun u hu => Subgroup.mem_centralizer_singleton_iff.2 (h u hu).symm) hU

theorem virtualCenter_eq_bot_iff : virtualCenter L = ⊥ ↔
    ∀ (g : L) (U : Subgroup L), IsOpen (U : Set L) → (∀ u ∈ U, g * u = u * g) → g = 1 := by
  rw [Subgroup.eq_bot_iff_forall]
  constructor
  · exact fun h g U hU hg => h g (mem_virtualCenter_iff.2 ⟨U, hU, hg⟩)
  · intro h g hg
    obtain ⟨U, hU, h1⟩ := mem_virtualCenter_iff.1 hg
    exact h g U hU h1

variable (L) in
theorem virtualCenter_normal : (virtualCenter L).Normal := by
  refine ⟨fun x hx g => ?_⟩
  obtain ⟨U, hU, h⟩ := mem_virtualCenter_iff.1 hx
  refine mem_virtualCenter_iff.2 ⟨U.comap (MulAut.conj g⁻¹).toMonoidHom,
    hU.preimage (((continuous_const.mul continuous_id).mul continuous_const)), fun u hu => ?_⟩
  have h1 : x * (g⁻¹ * u * g⁻¹⁻¹) = (g⁻¹ * u * g⁻¹⁻¹) * x := h _ hu
  calc g * x * g⁻¹ * u = g * (x * (g⁻¹ * u * g⁻¹⁻¹)) * g⁻¹ := by group
    _ = u * (g * x * g⁻¹) := by rw [h1]; group

/-- A nontrivial closed subgroup of a hereditarily just infinite group is open if it is normalized
by an open subgroup that contains it. -/
theorem isOpen_of_hereditarily {G : Type*} [Group G] [TopologicalSpace G]
    (h : HereditarilyJustInfinite G) {O M : Subgroup G} (hO : IsOpen (O : Set G))
    (hM : IsClosed (M : Set G)) (h1 : M ≠ ⊥) (hMO : M ≤ O)
    (hn : ∀ o ∈ O, ∀ m ∈ M, o * m * o⁻¹ ∈ M) : IsOpen (M : Set G) := by
  have h2 := (h O hO).2 (M.subgroupOf O) ⟨fun m hm o => hn o o.2 m hm⟩
    (hM.preimage continuous_subtype_val) fun h0 => h1 (by
      rw [Subgroup.subgroupOf_eq_bot] at h0
      exact h0.eq_bot_of_le hMO)
  have h3 := hO.isOpenMap_subtype_val _ h2
  convert h3 using 1
  ext x
  exact ⟨fun hx => ⟨⟨x, hMO hx⟩, hx, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact hy⟩

/-- If `K` is a normal subgroup of `L`, then `Onc K` is a normal subgroup of `L`. -/
theorem Onc_map_normal {K : Subgroup L} (hK : K.Normal) : ((Onc K).map K.subtype).Normal := by
  refine ⟨?_⟩
  rintro _ ⟨x, hx, rfl⟩ g
  refine ⟨⟨g * x * g⁻¹, hK.conj_mem x x.2 g⟩, Subgroup.mem_sInf.2 fun N hN => ?_, rfl⟩
  -- conjugation by `g` on `K`
  let c : K →* K := ((MulAut.conj g).toMonoidHom.comp K.subtype).codRestrict K
    fun k => hK.conj_mem k k.2 g
  have hc : Continuous c :=
    ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
  exact Subgroup.mem_sInf.1 hx (N.comap c) ⟨hN.1.comap c, hN.2.preimage hc⟩

end General

/-! ### The three types -/

section Types

variable (G : Type) [Group G] [TopologicalSpace G] [Profin G]

/-- Pro-discrete type: the open normal subgroups of the commensurator have trivial intersection. -/
def ProDiscreteType : Prop := virtualCenter G = ⊥ ∧ Onc (Comm G) = ⊥

/-- Simple type: `Onc (Comm G)` is open and topologically simple. -/
def SimpleType : Prop :=
  virtualCenter G = ⊥ ∧ IsOpen (Onc (Comm G) : Set (Comm G)) ∧ TopologicallySimple (Onc (Comm G))

/-- Mysterious type: `Onc (Comm G)` is nontrivial, and its open normal subgroups have trivial
intersection. -/
def MysteriousType : Prop :=
  virtualCenter G = ⊥ ∧ Onc (Comm G) ≠ ⊥ ∧ Onc (Onc (Comm G)) = ⊥

end Types

/-! ### Proposition 5.1 of BEW -/

section Procyclic

variable {G : Type} [Group G] [TopologicalSpace G] [Profin G]

theorem exists_openNormal_le' {U : Subgroup G} (hU : IsOpen (U : Set G)) :
    ∃ N : Subgroup G, N.Normal ∧ IsOpen (N : Set G) ∧ N ≤ U := by
  obtain ⟨N, hN⟩ := exists_openNormal_le hU U.one_mem
  exact ⟨N.toSubgroup, N.isNormal', N.isOpen', hN⟩

/-- **Proposition 5.1** of BEW: a hereditarily just infinite profinite group is virtually procyclic
if and only if some nontrivial element centralizes an open subgroup. -/
theorem virtuallyProcyclic_iff (h : HereditarilyJustInfinite G) :
    VirtuallyProcyclic G ↔ virtualCenter G ≠ ⊥ := by
  have hinf : Infinite G := h.justInfinite.1
  constructor
  · rintro ⟨g, hg⟩ h0
    have hcomm := (Subgroup.zpowers g).isMulCommutative_topologicalClosure
    have hg1 : g = 1 := virtualCenter_eq_bot_iff.1 h0 g _ hg fun u hu =>
      congrArg Subtype.val (hcomm.is_comm.comm
        (⟨g, Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers g)⟩ :
          (Subgroup.zpowers g).topologicalClosure) ⟨u, hu⟩)
    have hopen : IsOpen ((⊥ : Subgroup G) : Set G) := by
      convert hg
      rw [hg1, Subgroup.zpowers_one_eq_bot]
      exact (SetLike.coe_injective (isClosed_singleton (x := (1 : G))).closure_eq).symm
    have : Finite (G ⧸ (⊥ : Subgroup G)) := Subgroup.quotient_finite_of_isOpen _ hopen
    exact not_finite_iff_infinite.2 hinf
      (Finite.of_equiv _ (QuotientGroup.quotientBot (G := G)).toEquiv)
  · intro h0
    obtain ⟨g, hg, hg1⟩ := (Subgroup.ne_bot_iff_exists_ne_one.1 h0).elim
      fun a ha => (⟨a.1, a.2, fun h => ha (Subtype.ext h)⟩ : ∃ d ∈ virtualCenter G, d ≠ 1)
    obtain ⟨V, hV, hgV⟩ := mem_virtualCenter_iff.1 hg
    obtain ⟨U, hUn, hU, hUV⟩ := exists_openNormal_le' hV
    -- the centralizer of `U` is open
    have hZ : IsOpen (Subgroup.centralizer (U : Set G) : Set G) :=
      h.justInfinite.2 _ inferInstance (Set.isClosed_centralizer _) fun hb => hg1 (by
        have : g ∈ Subgroup.centralizer (U : Set G) :=
          Subgroup.mem_centralizer_iff.2 fun u hu => (hgV u (hUV hu)).symm
        rwa [hb, Subgroup.mem_bot] at this)
    let A := U ⊓ Subgroup.centralizer (U : Set G)
    have hA : IsOpen (A : Set G) := hU.inter hZ
    have hAinf : Infinite A := (h A hA).1
    obtain ⟨a, ha⟩ := exists_ne (1 : A)
    refine ⟨a, isOpen_of_hereditarily h hA (Subgroup.isClosed_topologicalClosure _) ?_ ?_ ?_⟩
    · intro hb
      have := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers (a : G))
      rw [hb, Subgroup.mem_bot] at this
      exact ha (Subtype.ext this)
    · exact Subgroup.topologicalClosure_minimal _ (by simp) (A.isClosed_of_isOpen hA)
    · intro o ho m hm
      have h1 : (Subgroup.zpowers (a : G)).topologicalClosure ≤ A :=
        Subgroup.topologicalClosure_minimal _ (by simp) (A.isClosed_of_isOpen hA)
      have h2 : o * m = m * o := (Subgroup.mem_centralizer_iff.1 (h1 hm).2 o ho.1)
      rwa [h2, mul_inv_cancel_right]

end Procyclic

/-! ### Envelopes -/

section Envelope

variable {G : Type} [Group G] [TopologicalSpace G] [Profin G]
  {L : Type} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]

omit [Profin G] in
/-- `l` acts on `G` as an isomorphism between open subgroups. -/
theorem exists_envIso {η : G →* L} (hη : IsOpenEmbedding η) (l : L) :
    ∃ φ : LocalIso G, ∀ u v, φ.Rel u v ↔ l * η u * l⁻¹ = η v := by
  let ηc : G →ₜ* L := ⟨η, hη.continuous⟩
  let V : Subgroup G := (η.range.comap (MulAut.conj l).toMonoidHom).comap η
  have hV : IsOpen (V : Set G) := by
    have h1 : IsOpen (η.range : Set L) := hη.isOpen_range
    exact h1.preimage ((continuous_const.mul hη.continuous).mul continuous_const)
  let c : V →ₜ* ηc.toMonoidHom.range :=
    { toFun := fun v => ⟨l * η v * l⁻¹, v.2⟩
      map_one' := Subtype.ext (by simp)
      map_mul' := fun a b => Subtype.ext (by simp)
      continuous_toFun := ((continuous_const.mul (hη.continuous.comp continuous_subtype_val)).mul
        continuous_const).subtype_mk _ }
  let f : V →ₜ* G := ((embEquiv (j := ηc) hη).symm : ηc.toMonoidHom.range →ₜ* G).comp c
  have hf : ∀ v, η (f v) = l * η v * l⁻¹ := fun v =>
    congrArg Subtype.val ((embEquiv (j := ηc) hη).apply_symm_apply (c v))
  have hfo : IsOpenEmbedding f := by
    refine IsOpenEmbedding.of_comp f hη ?_
    have : η ∘ f = ((Homeomorph.mulLeft l).trans (Homeomorph.mulRight l⁻¹)) ∘ η ∘ incl V :=
      funext hf
    rw [this]
    exact (Homeomorph.isOpenEmbedding _).comp (hη.comp (isOpenEmbedding_incl hV))
  refine ⟨span (isOpenEmbedding_incl hV) hfo, fun u v => (span_rel _ _).trans ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨w, rfl, rfl⟩
    exact (hf w).symm
  · exact ⟨⟨u, ⟨v, h.symm⟩⟩, rfl, hη.injective ((hf _).trans h)⟩

/-- The isomorphism between open subgroups of `G` that is induced by conjugation by `l`. -/
noncomputable def envIso {η : G →* L} (hη : IsOpenEmbedding η) (l : L) : LocalIso G :=
  (exists_envIso hη l).choose

omit [Profin G] in
theorem envIso_rel {η : G →* L} (hη : IsOpenEmbedding η) {l : L} {u v : G} :
    (envIso hη l).Rel u v ↔ l * η u * l⁻¹ = η v := (exists_envIso hη l).choose_spec u v

/-- The canonical homomorphism from an envelope of `G` to `Comm G` (BEW, Proposition 3.3): `l` is
mapped to the class of the conjugation by `l`. -/
noncomputable def envMap {η : G →* L} (hη : IsOpenEmbedding η) : L →* Comm G where
  toFun l := commOf (envIso hη l)
  map_one' := commOf_eq fun u v h => (ofAut_one_rel _).2 ⟨trivial, by
    rw [envIso_rel] at h
    exact hη.injective (by simpa using h)⟩
  map_mul' a b := by
    refine (Quotient.sound (equiv_of_rel fun u v h => ?_)).symm
    obtain ⟨w, h1, h2⟩ := comp_rel.1 h
    rw [envIso_rel] at h1 h2 ⊢
    rw [← h2, ← h1]
    group

theorem envMap_apply {η : G →* L} (hη : IsOpenEmbedding η) (g : G) :
    envMap hη (η g) = emb g :=
  commOf_eq fun u v h => by
    rw [envIso_rel] at h
    exact conjIso_rel.2 (hη.injective (by simpa using h))

omit [Profin G] in
theorem envMap_eq_one {η : G →* L} (hη : IsOpenEmbedding η) {l : L} (h : envMap hη l = 1) :
    l ∈ virtualCenter L := by
  obtain ⟨W, hW, h⟩ := Quotient.exact h
  refine mem_virtualCenter_iff.2 ⟨W.map η, hη.isOpenMap _ hW, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨v, h1, h2⟩ := h u hu
  obtain rfl := ((ofAut_one_rel _).1 h2).2
  exact mul_inv_eq_iff_eq_mul.1 ((envIso_rel hη).1 h1)

omit [Profin G] in
theorem envMap_injective {η : G →* L} (hη : IsOpenEmbedding η) (hz : virtualCenter L = ⊥) :
    Function.Injective (envMap hη) :=
  (injective_iff_map_eq_one _).2 fun l hl => by
    have := envMap_eq_one hη hl
    rwa [hz, Subgroup.mem_bot] at this

theorem continuous_envMap {η : G →* L} (hη : IsOpenEmbedding η) : Continuous (envMap hη) := by
  refine continuous_of_continuousAt_one _ ?_
  rw [ContinuousAt, map_one]
  refine hasBasis_nhds_one.tendsto_right_iff.2 fun U hU => ?_
  refine Filter.eventually_of_mem ((hη.isOpenMap _ hU).mem_nhds ⟨1, U.one_mem, map_one η⟩) ?_
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨u, hu, (envMap_apply hη u).symm⟩

theorem isOpenMap_envMap {η : G →* L} (hη : IsOpenEmbedding η) : IsOpenMap (envMap hη) := by
  rw [IsTopologicalGroup.isOpenMap_iff_nhds_one]
  intro s hs
  rw [Filter.mem_map] at hs
  have h1 : η ⁻¹' (envMap hη ⁻¹' s) ∈ 𝓝 (1 : G) :=
    hη.continuous.continuousAt (by rwa [map_one])
  obtain ⟨t, ht, hto, h1t⟩ := mem_nhds_iff.1 h1
  obtain ⟨N, hN⟩ := exists_openNormal_le hto h1t
  refine hasBasis_nhds_one.mem_iff.2 ⟨N.toSubgroup, N.isOpen', ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  rw [← envMap_apply hη]
  exact ht (hN hu)

/-- An envelope with trivial virtual centre is an open subgroup of `Comm G`. -/
theorem isOpenEmbedding_envMap {η : G →* L} (hη : IsOpenEmbedding η) (hz : virtualCenter L = ⊥) :
    IsOpenEmbedding (envMap hη) :=
  .of_continuous_injective_isOpenMap (continuous_envMap hη) (envMap_injective hη hz)
    (isOpenMap_envMap hη)

theorem t2Space_of_envelope {η : G →* L} (hη : IsOpenEmbedding η) : T2Space L := by
  refine IsTopologicalGroup.t2Space_of_one_sep fun l hl => ?_
  by_cases h : l ∈ η.range
  · obtain ⟨g, rfl⟩ := h
    have hg : g ≠ 1 := by rintro rfl; exact hl (map_one _)
    refine ⟨_, (hη.isOpenMap _ (isOpen_compl_singleton (x := g))).mem_nhds
      ⟨1, hg.symm, map_one η⟩, ?_⟩
    rintro ⟨g', hg', h⟩
    exact hg' (hη.injective h)
  · exact ⟨_, (hη.isOpen_range).mem_nhds ⟨1, map_one η⟩, h⟩

/-- An envelope of a profinite group is locally compact. -/
theorem locallyCompactSpace_of_envelope {η : G →* L} (hη : IsOpenEmbedding η) :
    LocallyCompactSpace L :=
  (isCompact_range hη.continuous).locallyCompactSpace_of_mem_nhds_of_group (x := 1)
    (hη.isOpen_range.mem_nhds ⟨1, map_one η⟩)

/-- An envelope of a profinite group is totally disconnected. -/
theorem totallyDisconnectedSpace_of_envelope {η : G →* L} (hη : IsOpenEmbedding η) :
    TotallyDisconnectedSpace L := by
  have := t2Space_of_envelope hη
  suffices TotallySeparatedSpace L from inferInstance
  refine totallySeparatedSpace_iff_exists_isClopen.2 fun x y hxy => ?_
  -- an open subgroup that does not contain `x⁻¹ * y`
  obtain ⟨N, hN⟩ := exists_openNormal_le (G := G) (W := η ⁻¹' {x⁻¹ * y}ᶜ)
    (isOpen_compl_singleton.preimage hη.continuous) (by
      simpa [eq_comm, inv_mul_eq_one] using hxy)
  let V : Subgroup L := N.toSubgroup.map η
  have hV : IsOpen (V : Set L) := hη.isOpenMap _ N.isOpen'
  refine ⟨(x⁻¹ * ·) ⁻¹' V, ⟨(V.isClosed_of_isOpen hV).preimage (continuous_const_mul _),
    hV.preimage (continuous_const_mul _)⟩, by simp [V.one_mem], ?_⟩
  rintro ⟨n, hn, h⟩
  exact hN hn h

omit [Profin G] in
/-- A nontrivial closed subgroup of an envelope of a hereditarily just infinite group is open if it
is normalized by an open subgroup.  (Compare BEW, Proposition 5.3.) -/
theorem isOpen_of_normalized [Profin G] {η : G →* L} (hη : IsOpenEmbedding η)
    (hz : virtualCenter L = ⊥)
    (h : HereditarilyJustInfinite G) {K N : Subgroup L} (hK : IsOpen (K : Set L))
    (hN : IsClosed (N : Set L)) (h1 : N ≠ ⊥) (hn : ∀ k ∈ K, ∀ n ∈ N, k * n * k⁻¹ ∈ N) :
    IsOpen (N : Set L) := by
  let O := K.comap η
  have hO : IsOpen (O : Set G) := hK.preimage hη.continuous
  let M := N.comap η ⊓ O
  have hM : IsClosed (M : Set G) :=
    (hN.preimage hη.continuous).inter (O.isClosed_of_isOpen hO)
  have hM1 : M ≠ ⊥ := by
    intro hb
    obtain ⟨n, hnN, hn1⟩ := (Subgroup.ne_bot_iff_exists_ne_one.1 h1).elim
      fun a ha => (⟨a.1, a.2, fun h => ha (Subtype.ext h)⟩ : ∃ d ∈ N, d ≠ 1)
    have hOo : IsOpen (O.map η : Set L) := hη.isOpenMap _ hO
    have hW : IsOpen (((fun g : L => n * g * n⁻¹ * g⁻¹) ∘ η) ⁻¹' (O.map η : Set L)) :=
      hOo.preimage (((continuous_const.mul continuous_id).mul continuous_const).mul
        continuous_inv |>.comp hη.continuous)
    obtain ⟨V, hV⟩ := exists_openNormal_le (hW.inter hO) ⟨⟨1, O.one_mem, by simp⟩, O.one_mem⟩
    refine hn1 (virtualCenter_eq_bot_iff.1 hz n (V.toSubgroup.map η)
      (hη.isOpenMap _ V.isOpen') ?_)
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨⟨w, hw, hw'⟩, hvO⟩ := hV hv
    have hw' : η w = n * η v * n⁻¹ * (η v)⁻¹ := hw'
    have hwN : η w ∈ N := by
      rw [hw', mul_assoc n, mul_assoc n]
      exact N.mul_mem hnN (hn _ hvO _ (N.inv_mem hnN))
    have hwM : w ∈ M := ⟨hwN, hw⟩
    rw [hb, Subgroup.mem_bot] at hwM
    rw [hwM, map_one] at hw'
    exact mul_inv_eq_iff_eq_mul.1 (mul_inv_eq_one.1 hw'.symm)
  have hMo : IsOpen (M : Set G) := isOpen_of_hereditarily h hO hM hM1 inf_le_right
    fun o ho m hm => ⟨by
      change η (o * m * o⁻¹) ∈ N
      rw [map_mul, map_mul, map_inv]
      exact hn _ ho _ hm.1, O.mul_mem (O.mul_mem ho hm.2) (O.inv_mem ho)⟩
  refine Subgroup.isOpen_mono (H₁ := M.map η) ?_ (hη.isOpenMap _ hMo)
  rintro _ ⟨m, hm, rfl⟩
  exact hm.1

/-- A topologically simple envelope has trivial virtual centre. -/
theorem virtualCenter_eq_bot_of_simple {η : G →* L} (hη : IsOpenEmbedding η) [Nontrivial G]
    (hz : virtualCenter G = ⊥) (hL : TopologicallySimple L) : virtualCenter L = ⊥ := by
  have := t2Space_of_envelope hη
  have h1 : ∀ g, η g ∈ virtualCenter L → g = 1 := fun g hg => by
    obtain ⟨U, hU, h⟩ := mem_virtualCenter_iff.1 hg
    exact virtualCenter_eq_bot_iff.1 hz g (U.comap η) (hU.preimage hη.continuous) fun u hu =>
      hη.injective (by simpa using h _ hu)
  have hd : DiscreteTopology (virtualCenter L) := by
    refine discreteTopology_of_isOpen_singleton_one ?_
    have h2 : IsOpen (Subtype.val ⁻¹' (Set.range η) : Set (virtualCenter L)) :=
      hη.isOpen_range.preimage continuous_subtype_val
    convert h2
    ext ⟨x, hx⟩
    constructor
    · intro h
      exact ⟨1, by rw [map_one]; exact (congrArg Subtype.val h).symm⟩
    · rintro ⟨g, rfl⟩
      exact Subtype.ext (by change η g = 1; rw [h1 g hx, map_one])
  refine (hL.2 _ (virtualCenter_normal L) Subgroup.isClosed_of_discreteTopology).resolve_right ?_
  intro ht
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  exact hg (h1 g (ht ▸ Subgroup.mem_top _))

end Envelope

/-! ### The commensurator of a group with trivial virtual centre -/

section Commensurator

variable {G : Type} [Group G] [TopologicalSpace G] [Profin G]

theorem emb_injective' (hz : virtualCenter G = ⊥) : Function.Injective (emb : G →* Comm G) := by
  refine (injective_iff_map_eq_one _).2 fun u hu => ?_
  obtain ⟨W, hW, h⟩ := Quotient.exact hu
  refine virtualCenter_eq_bot_iff.1 hz u W hW fun w hw => ?_
  obtain ⟨v, h1, h2⟩ := h w hw
  obtain rfl := ((ofAut_one_rel _).1 h2).2
  exact mul_inv_eq_iff_eq_mul.1 (conjIso_rel.1 h1)

/-- BEW, Proposition 3.2(c), in terms of elements. -/
theorem eq_one_of_commute (hz : virtualCenter G = ⊥) {U : Subgroup G} (hU : IsOpen (U : Set G))
    {c : Comm G} (h : ∀ u ∈ U, c * emb u = emb u * c) : c = 1 := by
  obtain ⟨φ, rfl⟩ := commOf_surjective c
  refine commOf_eq_one (hU.inter φ.isOpen_src) (U := U ⊓ φ.src) fun u hu => ?_
  obtain ⟨v, hv⟩ := exists_rel φ hu.2
  have h1 := conj_emb φ hv
  rw [h u hu.1, mul_inv_cancel_right] at h1
  rwa [← emb_injective' hz h1] at hv

theorem virtualCenter_comm (hz : virtualCenter G = ⊥) : virtualCenter (Comm G) = ⊥ :=
  virtualCenter_eq_bot_iff.2 fun _ U hU h =>
    eq_one_of_commute hz (U := U.comap emb) (hU.preimage continuous_emb)
      fun _ hu => h _ hu

theorem isOpenEmbedding_emb' (hz : virtualCenter G = ⊥) :
    IsOpenEmbedding (emb : G →* Comm G) := by
  refine .of_continuous_injective_isOpenMap continuous_emb (emb_injective' hz) ?_
  rw [IsTopologicalGroup.isOpenMap_iff_nhds_one]
  intro s hs
  obtain ⟨t, ht, hto, h1t⟩ := mem_nhds_iff.1 (Filter.mem_map.1 hs)
  obtain ⟨N, hN⟩ := exists_openNormal_le hto h1t
  refine hasBasis_nhds_one.mem_iff.2 ⟨N.toSubgroup, N.isOpen', ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  exact ht (hN hu)

variable (h : HereditarilyJustInfinite G) (hz : virtualCenter G = ⊥)

include h hz

theorem not_isOpen_bot : ¬ IsOpen ((⊥ : Subgroup (Comm G)) : Set (Comm G)) := by
  intro h0
  have h1 : IsOpen ((⊥ : Subgroup G) : Set G) := by
    convert h0.preimage continuous_emb
    ext x
    exact ⟨fun h => by rw [Subgroup.mem_bot.1 h]; exact map_one _,
      fun h => emb_injective' hz ((show emb x = 1 from h).trans (map_one _).symm)⟩
  have hinf : Infinite G := h.justInfinite.1
  have : Finite (G ⧸ (⊥ : Subgroup G)) := Subgroup.quotient_finite_of_isOpen _ h1
  exact not_finite_iff_infinite.2 hinf
    (Finite.of_equiv _ (QuotientGroup.quotientBot (G := G)).toEquiv)

/-- If `Onc (Onc (Comm G))` is not trivial, then `G` has simple type. -/
theorem simpleType_of_ne (h2 : Onc (Onc (Comm G)) ≠ ⊥) : SimpleType G := by
  have he := isOpenEmbedding_emb' hz
  have hzC := virtualCenter_comm hz
  set K := Onc (Comm G) with hKdef
  have hKn : K.Normal := Onc_normal _
  have hKc : IsClosed (K : Set (Comm G)) := isClosed_Onc _
  have hK1 : K ≠ ⊥ := fun hb => h2 (by
    refine (Subgroup.eq_bot_iff_forall _).2 fun x _ => Subtype.ext ?_
    exact Subgroup.mem_bot.1 (hb.le x.2))
  have hKo : IsOpen (K : Set (Comm G)) := isOpen_of_normalized he hzC h (K := ⊤) isOpen_univ hKc
    hK1 fun k _ n hn => hKn.conj_mem n hn k
  have hOn : ((Onc K).map K.subtype).Normal := Onc_map_normal hKn
  have hOo : IsOpen (((Onc K).map K.subtype : Subgroup (Comm G)) : Set (Comm G)) := by
    refine isOpen_of_normalized he hzC h (K := ⊤) isOpen_univ ?_ ?_ fun k _ n hn =>
      hOn.conj_mem n hn k
    · exact hKc.isClosedMap_subtype_val _ (isClosed_Onc K)
    · rwa [Ne, Subgroup.map_eq_bot_iff_of_injective _ K.subtype_injective]
  have hOt : Onc K = ⊤ := by
    refine eq_top_iff.2 fun x _ => ?_
    obtain ⟨y, hy, hyx⟩ := Onc_le hOn hOo x.2
    exact (Subtype.ext hyx : y = x) ▸ hy
  refine ⟨hz, hKo, (Subgroup.nontrivial_iff_ne_bot K).2 hK1, fun N hNn hNc => ?_⟩
  refine or_iff_not_imp_left.2 fun hN1 => ?_
  have hNo : IsOpen ((N.map K.subtype : Subgroup (Comm G)) : Set (Comm G)) := by
    refine isOpen_of_normalized he hzC h (K := K) hKo (hKc.isClosedMap_subtype_val _ hNc) ?_ ?_
    · rwa [Ne, Subgroup.map_eq_bot_iff_of_injective _ K.subtype_injective]
    · rintro k hk _ ⟨n, hn, rfl⟩
      exact ⟨⟨k, hk⟩ * n * ⟨k, hk⟩⁻¹, hNn.conj_mem n hn _, rfl⟩
  have hNo' : IsOpen (N : Set K) := by
    convert hNo.preimage continuous_subtype_val
    rw [Subgroup.coe_map]
    exact (Set.preimage_image_eq _ Subtype.val_injective).symm
  exact eq_top_iff.2 (hOt ▸ Onc_le hNn hNo')

theorem not_simple_of_onc (h2 : Onc (Onc (Comm G)) = ⊥) : ¬ SimpleType G := by
  rintro ⟨-, ho, hn, hs⟩
  -- the only open normal subgroup is the whole group
  have h3 : Onc (Onc (Comm G)) = ⊤ := by
    refine eq_top_iff.2 (le_Onc fun N hNn hNo => ?_)
    refine ((hs N hNn (N.isClosed_of_isOpen hNo)).resolve_left ?_).ge
    rintro rfl
    refine not_isOpen_bot h hz ?_
    convert ho.isOpenMap_subtype_val _ hNo
    ext x
    exact ⟨fun hx => ⟨1, rfl, (Subgroup.mem_bot.1 hx).symm⟩, by
      rintro ⟨y, hy, rfl⟩
      exact congrArg Subtype.val (Subgroup.mem_bot.1 hy)⟩
  exact bot_ne_top (h2.symm.trans h3)

/-- **Theorem 5.4** of BEW: a hereditarily just infinite profinite group with trivial virtual centre
has at least one of the three types. -/
theorem trichotomy : ProDiscreteType G ∨ SimpleType G ∨ MysteriousType G := by
  by_cases h1 : Onc (Comm G) = ⊥
  · exact Or.inl ⟨hz, h1⟩
  by_cases h2 : Onc (Onc (Comm G)) = ⊥
  · exact Or.inr (Or.inr ⟨hz, h1, h2⟩)
  · exact Or.inr (Or.inl (simpleType_of_ne h hz h2))

/-- **Theorem 5.4** of BEW, second part: no two of the three types occur together. -/
theorem types_disjoint : ¬ (ProDiscreteType G ∧ SimpleType G) ∧
    ¬ (ProDiscreteType G ∧ MysteriousType G) ∧ ¬ (SimpleType G ∧ MysteriousType G) := by
  refine ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => h2.2.1 h1.2,
    fun ⟨h1, h2⟩ => not_simple_of_onc h hz h2.2.2 h1⟩
  have := h2.2.1
  rw [h1.2] at this
  exact not_isOpen_bot h hz this

omit h hz in
/-- A topologically simple envelope is mapped into `Onc (Comm G)`. -/
theorem range_envMap_le {L : Type} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    (h : HereditarilyJustInfinite G) (hz : virtualCenter G = ⊥) {η : G →* L}
    (hη : IsOpenEmbedding η) (hL : TopologicallySimple L) {K : Subgroup (Comm G)}
    (hK : (envMap hη).range ≤ K) (N : Subgroup K) (hNn : N.Normal) (hNo : IsOpen (N : Set K)) :
    (envMap hη).range ≤ N.map K.subtype := by
  have hinf : Infinite G := h.justInfinite.1
  have hzL := virtualCenter_eq_bot_of_simple hη hz hL
  let f : L →* K := (envMap hη).codRestrict K fun l => hK ⟨l, rfl⟩
  have hf : Continuous f := (continuous_envMap hη).subtype_mk _
  have h1 : IsOpen ((N.comap f : Subgroup L) : Set L) := hNo.preimage hf
  have h2 : N.comap f = ⊤ := by
    refine (hL.2 _ (hNn.comap f) (Subgroup.isClosed_of_isOpen _ h1)).resolve_left fun hb => ?_
    rw [hb] at h1
    have h3 : IsOpen ((⊥ : Subgroup G) : Set G) := by
      convert h1.preimage hη.continuous
      ext x
      exact ⟨fun h => by rw [Subgroup.mem_bot.1 h]; exact map_one _,
        fun h => hη.injective ((show η x = 1 from h).trans (map_one _).symm)⟩
    have : Finite (G ⧸ (⊥ : Subgroup G)) := Subgroup.quotient_finite_of_isOpen _ h3
    exact not_finite_iff_infinite.2 hinf
      (Finite.of_equiv _ (QuotientGroup.quotientBot (G := G)).toEquiv)
  rintro _ ⟨l, rfl⟩
  exact ⟨f l, (h2 ▸ Subgroup.mem_top l : l ∈ N.comap f), rfl⟩

/-- A topologically simple envelope is contained in `Onc (Comm G)`. -/
theorem range_envMap_le_Onc {L : Type} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    {η : G →* L} (hη : IsOpenEmbedding η) (hL : TopologicallySimple L) :
    (envMap hη).range ≤ Onc (Comm G) := by
  refine le_Onc fun N hNn hNo => ?_
  have h1 := range_envMap_le h hz hη hL (K := ⊤) le_top (N.subgroupOf ⊤) (hNn.subgroupOf ⊤)
    (hNo.preimage continuous_subtype_val)
  intro x hx
  obtain ⟨y, hy, rfl⟩ := h1 hx
  exact hy

/-- **Proposition 5.5** of BEW: a hereditarily just infinite profinite group with a topologically
simple envelope has simple type. -/
theorem simpleType_of_envelope {L : Type} [Group L] [TopologicalSpace L] [IsTopologicalGroup L]
    {η : G →* L} (hη : IsOpenEmbedding η) (hL : TopologicallySimple L) : SimpleType G := by
  have hinf : Infinite G := h.justInfinite.1
  refine simpleType_of_ne h hz fun hb => ?_
  have hle := range_envMap_le_Onc h hz hη hL
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have hg1 : emb g ≠ 1 := fun h => hg (emb_injective' hz (h.trans (map_one _).symm))
  have hgK : emb g ∈ Onc (Comm G) := hle ⟨η g, envMap_apply hη g⟩
  have : (⟨emb g, hgK⟩ : Onc (Comm G)) ∈ Onc (Onc (Comm G)) := Subgroup.mem_sInf.2 fun N hN => by
    obtain ⟨y, hy, hy'⟩ := range_envMap_le h hz hη hL hle N hN.1 hN.2 ⟨η g, envMap_apply hη g⟩
    exact (Subtype.ext hy' : y = ⟨emb g, hgK⟩) ▸ hy
  rw [hb, Subgroup.mem_bot] at this
  exact hg1 (congrArg Subtype.val this)

end Commensurator

end JustInfiniteCommensuratorTypes
