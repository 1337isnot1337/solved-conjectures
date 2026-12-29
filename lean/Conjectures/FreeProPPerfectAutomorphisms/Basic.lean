import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Sylow
import Mathlib.Topology.Algebra.ClopenNhdofOne
import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.ClosedSubgroup
import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Instances.ZMod

/-!
# Pro-p groups

`Profin G` says that the topological group `G` is profinite, `ProP p G` that it is a pro-`p` group.
`IsFreeProP p x` says that the family `x` is a basis of a free pro-`p` group, by the universal
property.  This file proves the basic facts: a proper closed subgroup of a pro-`p` group is killed
by a non-zero homomorphism to `ℤ/p`, and a family that generates topologically and has the lifting
property for finite `p`-groups is a basis.
-/

namespace FreeProPPerfectAutomorphisms

/-- A profinite group: a compact, Hausdorff, totally disconnected topological group. -/
class Profin (G : Type) [Group G] [TopologicalSpace G] : Prop extends
  IsTopologicalGroup G, CompactSpace G, T2Space G, TotallyDisconnectedSpace G

/-- A pro-`p` group: a profinite group whose quotients by open normal subgroups are `p`-groups. -/
structure ProP (p : ℕ) (G : Type) [Group G] [TopologicalSpace G] : Prop extends Profin G where
  isPGroup : ∀ N : OpenNormalSubgroup G, IsPGroup p (G ⧸ N.toSubgroup)

/-- `x` is a basis of the free pro-`p` group `F`: every map from the index set to a pro-`p` group
`H` extends uniquely to a continuous homomorphism `F → H`.  (We only use finite index sets, where
no convergence condition on the map is needed.) -/
structure IsFreeProP (p : ℕ) {ι F : Type} [Group F] [TopologicalSpace F] (x : ι → F) : Prop where
  proP : ProP p F
  lift : ∀ (H : Type) [Group H] [TopologicalSpace H], ProP p H → ∀ f : ι → H,
    ∃! φ : F →ₜ* H, ∀ i, φ (x i) = f i

variable {p : ℕ} {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

theorem exists_openNormal_le [Profin G] {W : Set G} (hW : IsOpen W) (h1 : (1 : G) ∈ W) :
    ∃ N : OpenNormalSubgroup G, (N : Set G) ⊆ W :=
  ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hW h1

/-- A finite discrete `p`-group is pro-`p`. -/
theorem ProP.of_finite [Finite G] [DiscreteTopology G] (h : IsPGroup p G) : ProP p G :=
  { (⟨⟩ : Profin G) with
    isPGroup := fun N => h.to_quotient N.toSubgroup }

/-- The open normal kernel of a continuous homomorphism to a discrete group. -/
def kerOpen (φ : G →ₜ* H) [DiscreteTopology H] : OpenNormalSubgroup G :=
  { φ.toMonoidHom.ker with
    isOpen' := (isOpen_discrete ({1} : Set H)).preimage φ.continuous_toFun
    isNormal' := MonoidHom.normal_ker φ.toMonoidHom }

theorem continuous_of_ker_open [IsTopologicalGroup G] [DiscreteTopology H] {χ : G →* H}
    (h : IsOpen (χ.ker : Set G)) : Continuous χ := by
  have : IsTopologicalGroup H := {
    continuous_mul := continuous_of_discreteTopology
    continuous_inv := continuous_of_discreteTopology }
  refine continuous_of_continuousAt_one χ ?_
  rw [ContinuousAt, map_one, nhds_discrete H, Filter.tendsto_pure]
  exact Filter.eventually_of_mem (h.mem_nhds χ.ker.one_mem) fun g hg => hg

/-- Quotient map by an open normal subgroup. -/
def mkOpen (N : OpenNormalSubgroup G) : G →ₜ* G ⧸ N.toSubgroup :=
  { QuotientGroup.mk' N.toSubgroup with continuous_toFun := continuous_quot_mk }

theorem mkOpen_eq_one (N : OpenNormalSubgroup G) (g : G) :
    mkOpen N g = 1 ↔ g ∈ N.toSubgroup := QuotientGroup.eq_one_iff g

/-- To check that a profinite group is pro-`p`, a separating family of open normal subgroups with
`p`-group quotients, closed under finite intersections, is enough. -/
theorem ProP.of_basis [Profin G]
    (h : ∀ W : Set G, IsOpen W → (1 : G) ∈ W →
      ∃ N : Subgroup G, (N : Set G) ⊆ W ∧ ∀ g : G, ∃ k : ℕ, g ^ p ^ k ∈ N) : ProP p G :=
  { ‹Profin G› with
    isPGroup := fun N g => by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective g
      obtain ⟨M, hM, hg⟩ := h N N.isOpen' N.toSubgroup.one_mem
      obtain ⟨k, hk⟩ := hg g
      refine ⟨k, ?_⟩
      rw [← QuotientGroup.mk_pow]
      exact (QuotientGroup.eq_one_iff _).2 (hM hk) }

theorem ProP.exists_pow_mem (hG : ProP p G) {N : Subgroup G} (hN : IsOpen (N : Set G)) (g : G) :
    ∃ k : ℕ, g ^ p ^ k ∈ N := by
  have := hG.toProfin
  obtain ⟨M, hM⟩ := exists_openNormal_le hN N.one_mem
  obtain ⟨k, hk⟩ := hG.isPGroup M (g : G ⧸ M.toSubgroup)
  refine ⟨k, hM ?_⟩
  rw [← QuotientGroup.mk_pow] at hk
  exact (QuotientGroup.eq_one_iff _).1 hk

/-- A profinite group that embeds continuously into a pro-`p` group is pro-`p`. -/
theorem ProP.of_injective [Profin G] (hH : ProP p H) (j : G →ₜ* H) (hj : Function.Injective j) :
    ProP p G := by
  have := hH.toProfin
  refine ProP.of_basis fun W hW h1 => ?_
  have hc : IsClosed (j '' Wᶜ) :=
    (hW.isClosed_compl.isCompact.image j.continuous_toFun).isClosed
  have h1' : (1 : H) ∈ (j '' Wᶜ)ᶜ := by
    rintro ⟨g, hg, h⟩
    rw [← map_one j] at h
    exact hg (hj h ▸ h1)
  obtain ⟨N, hN⟩ := exists_openNormal_le hc.isOpen_compl h1'
  refine ⟨N.toSubgroup.comap j.toMonoidHom, fun g hg => ?_, fun g => ?_⟩
  · by_contra h
    exact hN hg ⟨g, h, rfl⟩
  · obtain ⟨k, hk⟩ := hH.exists_pow_mem N.isOpen' (j g)
    exact ⟨k, by simpa [Subgroup.mem_comap] using hk⟩

/-- An open subgroup of a profinite group is profinite. -/
theorem Profin.of_isClosed [Profin G] {U : Subgroup G} (hU : IsClosed (U : Set G)) : Profin U :=
  { toCompactSpace := isCompact_iff_compactSpace.1 hU.isCompact }

theorem Profin.of_isOpen [Profin G] {U : Subgroup G} (hU : IsOpen (U : Set G)) : Profin U :=
  Profin.of_isClosed (U.isClosed_of_isOpen hU)

/-- The inclusion of a subgroup as a continuous homomorphism. -/
def incl (U : Subgroup G) : U →ₜ* G := { U.subtype with continuous_toFun := continuous_subtype_val }

@[simp] theorem incl_apply (U : Subgroup G) (u : U) : incl U u = u := rfl

theorem ProP.of_isOpen (hG : ProP p G) {U : Subgroup G} (hU : IsOpen (U : Set G)) : ProP p U := by
  have := hG.toProfin
  have := Profin.of_isOpen hU
  exact hG.of_injective (incl U) Subtype.val_injective

theorem ProP.congr (hG : ProP p G) (e : G ≃ₜ* H) : ProP p H := by
  have := hG.toProfin
  have : Profin H :=
    { continuous_mul := by
        have : (fun q : H × H => q.1 * q.2) =
            fun q => e (e.symm q.1 * e.symm q.2) := by ext; simp
        rw [this]
        fun_prop
      continuous_inv := by
        have : (fun q : H => q⁻¹) = fun q => e (e.symm q)⁻¹ := by ext; simp
        rw [this]
        fun_prop
      isCompact_univ := e.toHomeomorph.compactSpace.isCompact_univ
      t2 := e.toHomeomorph.t2Space.t2
      isTotallyDisconnected_univ :=
        e.toHomeomorph.totallyDisconnectedSpace.isTotallyDisconnected_univ }
  exact hG.of_injective (e.symm : H →ₜ* G) e.symm.injective

/-! ### Topological generation -/

/-- `x` generates a dense subgroup. -/
def Generates {ι : Type} (x : ι → G) : Prop :=
  ∀ T : Subgroup G, IsClosed (T : Set G) → (∀ i, x i ∈ T) → T = ⊤

/-- The closed subgroup on which two continuous homomorphisms agree. -/
theorem Generates.hom_ext [T2Space H] {ι : Type} {x : ι → G} (hx : Generates x)
    {φ ψ : G →ₜ* H} (h : ∀ i, φ (x i) = ψ (x i)) : φ = ψ := by
  have := hx (φ.toMonoidHom.eqLocus ψ.toMonoidHom)
    (isClosed_eq φ.continuous_toFun ψ.continuous_toFun) h
  ext g
  have hg : g ∈ φ.toMonoidHom.eqLocus ψ.toMonoidHom := this ▸ Subgroup.mem_top g
  exact hg

theorem Generates.of_isTopologicallyGenerated [IsTopologicalGroup G] {ι : Type} {x : ι → G}
    (h : (Subgroup.closure (Set.range x)).topologicalClosure = ⊤) : Generates x := by
  intro T hT hx
  rw [eq_top_iff, ← h]
  refine Subgroup.topologicalClosure_minimal _ ?_ hT
  rw [Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  exact hx i

/-! ### Homomorphisms to `ℤ/p` -/

variable [hp : Fact p.Prime]

instance : DiscreteTopology (Multiplicative (ZMod p)) := inferInstanceAs (DiscreteTopology (ZMod p))
instance : Finite (Multiplicative (ZMod p)) := inferInstanceAs (Finite (ZMod p))

omit hp in
theorem isPGroup_zmod : IsPGroup p (Multiplicative (ZMod p)) :=
  IsPGroup.of_card (n := 1) ((Nat.card_zmod p).trans (pow_one p).symm)

theorem proP_zmod : ProP p (Multiplicative (ZMod p)) := ProP.of_finite isPGroup_zmod

/-- A subgroup of index `p` is the kernel of a surjection to `ℤ/p`. -/
theorem exists_hom_of_index {Q : Type} [Group Q] {K : Subgroup Q} [K.Normal] (hK : K.index = p) :
    ∃ χ : Q →* Multiplicative (ZMod p), χ.ker = K ∧ Function.Surjective χ := by
  have h1 : Nat.card (Q ⧸ K) = p := hK
  have h2 : Nat.card (Multiplicative (ZMod p)) = p := Nat.card_zmod p
  refine ⟨(mulEquivOfPrimeCardEq h1 h2).toMonoidHom.comp (QuotientGroup.mk' K), ?_, ?_⟩
  · ext g; simp
  · exact (mulEquivOfPrimeCardEq h1 h2).surjective.comp (QuotientGroup.mk'_surjective K)

theorem exists_index_of_isPGroup {Q : Type} [Group Q] [Finite Q] (hQ : IsPGroup p Q)
    {K : Subgroup Q} (hK : K ≠ ⊤) : ∃ M : Subgroup Q, K ≤ M ∧ M.index = p := by
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hQ
  obtain ⟨a, ha⟩ := IsPGroup.iff_card.1 (hQ.to_subgroup K)
  have hlt : a < n := by
    by_contra h
    refine hK (Subgroup.eq_top_of_le_card K ?_)
    rw [hn, ha]
    exact Nat.pow_le_pow_right hp.1.pos (not_lt.1 h)
  obtain ⟨M, hM, hKM⟩ := Sylow.exists_subgroup_card_pow_prime_le p
    (hn ▸ pow_dvd_pow p (Nat.sub_le n 1)) K ha (Nat.le_sub_one_of_lt hlt)
  refine ⟨M, hKM, ?_⟩
  have h1 := M.card_mul_index
  rw [hM, hn] at h1
  have h2 : p ^ n = p ^ (n - 1) * p := by rw [← pow_succ]; congr 1; omega
  rw [h2] at h1
  exact Nat.eq_of_mul_eq_mul_left (pow_pos hp.1.pos _) h1

theorem normal_of_index_of_isPGroup {Q : Type} [Group Q] [Finite Q] (hQ : IsPGroup p Q)
    {M : Subgroup Q} (hM : M.index = p) : M.Normal := by
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hQ
  refine Subgroup.normal_of_index_eq_minFac_card ?_
  have : n ≠ 0 := by
    rintro rfl
    have h1 := M.index_dvd_card
    rw [hM, hn, pow_zero, Nat.dvd_one] at h1
    exact hp.1.one_lt.ne' h1
  rw [hM, hn, hp.1.pow_minFac this]

/-- An open subgroup of index `p` in a pro-`p` group is normal. -/
theorem ProP.normal_of_index (hG : ProP p G) {M : Subgroup G} (ho : IsOpen (M : Set G))
    (hM : M.index = p) : M.Normal := by
  have := hG.toProfin
  obtain ⟨N, hN⟩ := exists_openNormal_le ho M.one_mem
  have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen'
  have h1 : (M.map (QuotientGroup.mk' N.toSubgroup)).comap (QuotientGroup.mk' N.toSubgroup) = M := by
    rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk']
    exact sup_eq_left.2 hN
  have h2 : (M.map (QuotientGroup.mk' N.toSubgroup)).index = p := by
    rw [← hM]
    conv_rhs => rw [← h1]
    exact (Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _)).symm
  have := normal_of_index_of_isPGroup (hG.isPGroup N) h2
  rw [← h1]
  infer_instance

/-- An intermediate subgroup of index `p` above a proper closed subgroup. -/
theorem ProP.exists_index (hG : ProP p G) {T : Subgroup G} (hT : IsClosed (T : Set G))
    (h : T ≠ ⊤) : ∃ M : Subgroup G, T ≤ M ∧ IsOpen (M : Set G) ∧ M.index = p := by
  have := hG.toProfin
  obtain ⟨g, hg⟩ : ∃ g, g ∉ T := by
    by_contra h'
    push Not at h'
    exact h (eq_top_iff.2 fun g _ => h' g)
  have h1 := ProfiniteGrp.closedSubgroup_eq_sInf_open (⟨T, hT⟩ : ClosedSubgroup G)
  have h2 : g ∉ sInf {N : Subgroup G | IsOpen (N : Set G) ∧ T ≤ N} := by
    intro h2; exact hg (h1 ▸ h2 : g ∈ ((⟨T, hT⟩ : ClosedSubgroup G) : Subgroup G))
  simp only [Subgroup.mem_sInf, Set.mem_ofPred_eq, not_forall] at h2
  obtain ⟨K, ⟨hKo, hTK⟩, hgK⟩ := h2
  obtain ⟨N, hN⟩ := exists_openNormal_le hKo K.one_mem
  have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen'
  have h3 : K.map (QuotientGroup.mk' N.toSubgroup) ≠ ⊤ := by
    intro h3
    have h4 : (K.map (QuotientGroup.mk' N.toSubgroup)).comap (QuotientGroup.mk' N.toSubgroup) = K := by
      rw [Subgroup.comap_map_eq, QuotientGroup.ker_mk']
      exact sup_eq_left.2 hN
    rw [h3, Subgroup.comap_top] at h4
    exact hgK (h4 ▸ Subgroup.mem_top g)
  obtain ⟨M, hKM, hM⟩ := exists_index_of_isPGroup (hG.isPGroup N) h3
  refine ⟨M.comap (QuotientGroup.mk' N.toSubgroup), ?_, ?_, ?_⟩
  · exact hTK.trans (Subgroup.map_le_iff_le_comap.1 hKM)
  · refine Subgroup.isOpen_mono (H₁ := N.toSubgroup) (fun n hn => ?_) N.isOpen'
    rw [Subgroup.mem_comap, QuotientGroup.mk'_apply, (QuotientGroup.eq_one_iff n).2 hn]
    exact M.one_mem
  · rw [Subgroup.index_comap_of_surjective _ (QuotientGroup.mk'_surjective _), hM]

/-- An open subgroup of index `p` is the kernel of a continuous surjection to `ℤ/p`. -/
theorem ProP.exists_hom (hG : ProP p G) {M : Subgroup G} (ho : IsOpen (M : Set G))
    (hM : M.index = p) :
    ∃ χ : G →ₜ* Multiplicative (ZMod p), (∀ g, χ g = 1 ↔ g ∈ M) ∧ Function.Surjective χ := by
  have := hG.toProfin
  have := hG.normal_of_index ho hM
  obtain ⟨χ, h1, h2⟩ := exists_hom_of_index hM
  refine ⟨⟨χ, continuous_of_ker_open (h1 ▸ ho)⟩, fun g => ?_, h2⟩
  have h3 : g ∈ χ.ker ↔ g ∈ M := by rw [h1]
  exact h3

/-! ### Free pro-p groups -/

theorem IsFreeProP.generates {ι : Type} {x : ι → G} (hx : IsFreeProP p x) : Generates x := by
  intro T hT hxT
  by_contra h
  obtain ⟨M, hTM, hMo, hM⟩ := hx.proP.exists_index hT h
  obtain ⟨χ, h1, h2⟩ := hx.proP.exists_hom hMo hM
  have h3 : χ = 1 := (hx.lift _ proP_zmod 1).unique (fun i => (h1 _).2 (hTM (hxT i))) fun i => rfl
  obtain ⟨g, hg⟩ := h2 (Multiplicative.ofAdd 1)
  rw [h3] at hg
  have : (1 : ZMod p) = 0 := congrArg Multiplicative.toAdd hg.symm
  exact one_ne_zero this

omit hp in
/-- The lifting property for finite `p`-groups suffices. -/
theorem IsFreeProP.of_finite {ι : Type} {x : ι → G} (hG : ProP p G) (hx : Generates x)
    (h : ∀ (P : Type) [Group P] [Finite P] [TopologicalSpace P] [DiscreteTopology P],
      IsPGroup p P → ∀ f : ι → P, ∃ φ : G →ₜ* P, ∀ i, φ (x i) = f i) : IsFreeProP p x := by
  refine ⟨hG, fun H _ _ hH f => ?_⟩
  have := hG.toProfin
  have := hH.toProfin
  let R : Subgroup (G × H) := (Subgroup.closure (Set.range fun i => (x i, f i))).topologicalClosure
  have hRc : IsClosed (R : Set (G × H)) := Subgroup.isClosed_topologicalClosure _
  have hxR : ∀ i, (x i, f i) ∈ R := fun i =>
    Subgroup.le_topologicalClosure _ (Subgroup.subset_closure ⟨i, rfl⟩)
  have hRmin : ∀ T : Subgroup (G × H), IsClosed (T : Set (G × H)) → (∀ i, (x i, f i) ∈ T) →
      R ≤ T := by
    intro T hT hT'
    refine Subgroup.topologicalClosure_minimal _ ?_ hT
    rw [Subgroup.closure_le]
    rintro _ ⟨i, rfl⟩
    exact hT' i
  have hcR : CompactSpace R := isCompact_iff_compactSpace.1 hRc.isCompact
  let q : R →* G := (MonoidHom.fst G H).comp R.subtype
  have hq : Continuous q := continuous_fst.comp continuous_subtype_val
  have hsurj : Function.Surjective q := by
    rw [← MonoidHom.range_eq_top]
    refine hx _ ?_ fun i => ⟨⟨_, hxR i⟩, rfl⟩
    rw [MonoidHom.coe_range]
    exact (isCompact_range hq).isClosed
  have hinj : Function.Injective q := by
    rw [injective_iff_map_eq_one]
    rintro ⟨⟨g, y⟩, hy⟩ (rfl : g = 1)
    by_contra hne
    have hy1 : y ≠ 1 := fun h => hne (by subst h; rfl)
    obtain ⟨N, hN⟩ := exists_openNormal_le (isOpen_compl_singleton (x := y)) hy1.symm
    have := N.toSubgroup.quotient_finite_of_isOpen N.isOpen'
    have : DiscreteTopology (H ⧸ N.toSubgroup) :=
      inferInstanceAs (DiscreteTopology (H ⧸ N.toOpenSubgroup.toSubgroup))
    obtain ⟨φ, hφ⟩ := h _ (hH.isPGroup N) fun i => mkOpen N (f i)
    have h1 := hRmin ((φ.comp (ContinuousMonoidHom.fst G H)).toMonoidHom.eqLocus
      ((mkOpen N).comp (ContinuousMonoidHom.snd G H)).toMonoidHom)
      (isClosed_eq (φ.comp (ContinuousMonoidHom.fst G H)).continuous_toFun
        ((mkOpen N).comp (ContinuousMonoidHom.snd G H)).continuous_toFun) hφ hy
    have h2 : φ 1 = mkOpen N y := h1
    rw [map_one] at h2
    exact hN ((mkOpen_eq_one N y).1 h2.symm) rfl
  let e : R ≃* G := MulEquiv.ofBijective q ⟨hinj, hsurj⟩
  have he : Continuous e.symm :=
    (hq.homeoOfEquivCompactToT2 (f := e.toEquiv)).symm.continuous
  let φ : G →ₜ* H :=
    { ((MonoidHom.snd G H).comp R.subtype).comp e.symm.toMonoidHom with
      continuous_toFun := (continuous_snd.comp continuous_subtype_val).comp he }
  refine ⟨φ, fun i => ?_, fun ψ hψ => hx.hom_ext fun i => ?_⟩
  · have : e.symm (x i) = ⟨_, hxR i⟩ := by
      rw [MulEquiv.symm_apply_eq]; rfl
    change ((e.symm (x i)).1).2 = f i
    rw [this]
  · rw [hψ i]
    have : e.symm (x i) = ⟨_, hxR i⟩ := by
      rw [MulEquiv.symm_apply_eq]; rfl
    change f i = ((e.symm (x i)).1).2
    rw [this]

end FreeProPPerfectAutomorphisms
