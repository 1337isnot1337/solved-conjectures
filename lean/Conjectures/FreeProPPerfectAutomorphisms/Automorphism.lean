import Conjectures.FreeProPPerfectAutomorphisms.Adapted
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Topology.CompactOpen
import Mathlib.Topology.Instances.Matrix

/-!
# Automorphism groups and the Frattini subgroup

* the topology of the automorphism group of a topological group, and its description for profinite
  groups by congruences (`hasBasis_nhds_one_aut`);
* `SAut U p`, the group of automorphisms of determinant 1;
* `Phi U`, the Frattini subgroup, and the restriction `resPhi : Aut(U) → Aut(Φ(U))`.
-/

namespace FreeProPPerfectAutomorphisms

open Topology

variable {U : Type} [Group U] [TopologicalSpace U]

section AutTopology

/-- The underlying continuous map of an automorphism. -/
def autMap (α : U ≃ₜ* U) : C(U, U) := ⟨α, α.continuous_toFun⟩

/-- The topology of the automorphism group: the coarsest one for which `α ↦ α` and `α ↦ α⁻¹` are
continuous for the compact-open topology.  For profinite `U` it is the congruence topology, see
`hasBasis_nhds_one_aut`. -/
scoped instance autTopology : TopologicalSpace (U ≃ₜ* U) :=
  TopologicalSpace.induced (fun α => (autMap α, autMap α⁻¹)) inferInstance

theorem continuous_autMap : Continuous (autMap : (U ≃ₜ* U) → C(U, U)) :=
  by
  have h : Continuous fun α : U ≃ₜ* U => (autMap α, autMap α⁻¹) := continuous_induced_dom
  exact continuous_fst.comp h

theorem continuous_autMap_inv : Continuous fun α : U ≃ₜ* U => autMap α⁻¹ :=
  by
  have h : Continuous fun α : U ≃ₜ* U => (autMap α, autMap α⁻¹) := continuous_induced_dom
  exact continuous_snd.comp h

theorem continuous_aut_apply (u : U) : Continuous fun α : U ≃ₜ* U => α u :=
  (continuous_eval_const (F := C(U, U)) u).comp continuous_autMap

scoped instance [LocallyCompactSpace U] : IsTopologicalGroup (U ≃ₜ* U) where
  continuous_mul := continuous_induced_rng.2 <| by
    refine Continuous.prodMk ?_ ?_
    · exact (ContinuousMap.continuous_comp' (X := U) (Y := U) (Z := U)).comp
        ((continuous_autMap.comp continuous_snd).prodMk (continuous_autMap.comp continuous_fst))
    · exact (ContinuousMap.continuous_comp' (X := U) (Y := U) (Z := U)).comp
        ((continuous_autMap_inv.comp continuous_fst).prodMk
          (continuous_autMap_inv.comp continuous_snd))
  continuous_inv := continuous_induced_rng.2 (continuous_autMap_inv.prodMk continuous_autMap)

/-- For a profinite group the automorphisms that are the identity modulo `N`, for the open normal
subgroups `N`, form a basis of neighbourhoods of the identity. -/
theorem hasBasis_nhds_one_aut [Profin U] :
    (𝓝 (1 : U ≃ₜ* U)).HasBasis (fun _ : OpenNormalSubgroup U => True)
      fun N => {α | ∀ u, α u * u⁻¹ ∈ N.toSubgroup} := by
  have hsep : ∀ K O : Set U, IsCompact K → IsOpen O → K ⊆ O →
      ∃ N : OpenNormalSubgroup U, ∀ u ∈ K, ∀ v, v * u⁻¹ ∈ N.toSubgroup → v ∈ O := by
    intro K O hK hO hKO
    obtain ⟨W, hW, hWK⟩ := compact_open_separated_mul_left hK hO hKO
    obtain ⟨N, hN⟩ := exists_openNormal_le isOpen_interior (mem_interior_iff_mem_nhds.2 hW)
    refine ⟨N, fun u hu v hv => hWK ?_⟩
    exact ⟨v * u⁻¹, interior_subset (hN hv), u, hu, inv_mul_cancel_right v u⟩
  have hopen : ∀ N : OpenNormalSubgroup U,
      {α : U ≃ₜ* U | ∀ u, α u * u⁻¹ ∈ N.toSubgroup} ∈ 𝓝 (1 : U ≃ₜ* U) := by
    intro N
    have hfin := N.toSubgroup.quotient_finite_of_isOpen N.isOpen'
    let C : U ⧸ N.toSubgroup → Set U := fun q => {u | (u : U ⧸ N.toSubgroup) = q}
    have hd : DiscreteTopology (U ⧸ N.toSubgroup) :=
      inferInstanceAs (DiscreteTopology (U ⧸ N.toOpenSubgroup.toSubgroup))
    have hC : ∀ q, IsClopen (C q) := fun q =>
      (isClopen_discrete ({q} : Set (U ⧸ N.toSubgroup))).preimage continuous_quot_mk
    have h1 : IsOpen {α : U ≃ₜ* U | ∀ q, Set.MapsTo α (C q) (C q)} := by
      rw [Set.ofPred_forall]
      exact isOpen_iInter_of_finite fun q =>
        (ContinuousMap.isOpen_setOfPred_mapsTo (hC q).1.isCompact (hC q).2).preimage continuous_autMap
    refine Filter.mem_of_superset (h1.mem_nhds fun q u hu => hu) fun α hα u => ?_
    have h2 : ((α u : U) : U ⧸ N.toSubgroup) = u := hα u rfl
    have h3 := QuotientGroup.eq.1 h2.symm
    have h4 := N.isNormal'.conj_mem _ h3 u
    simpa [mul_assoc] using h4
  have hB : (⨅ N : OpenNormalSubgroup U,
      Filter.principal {α : U ≃ₜ* U | ∀ u, α u * u⁻¹ ∈ N.toSubgroup}).HasBasis
      (fun _ : OpenNormalSubgroup U => True)
      fun N => {α | ∀ u, α u * u⁻¹ ∈ N.toSubgroup} := by
    have : Nonempty (OpenNormalSubgroup U) :=
      ⟨(exists_openNormal_le (G := U) isOpen_univ trivial).choose⟩
    refine Filter.hasBasis_iInf_principal fun N M => ⟨N ⊓ M, ?_, ?_⟩
    · exact fun α hα u => (hα u).1
    · exact fun α hα u => (hα u).2
  have heq : 𝓝 (1 : U ≃ₜ* U) = ⨅ N : OpenNormalSubgroup U,
      Filter.principal {α : U ≃ₜ* U | ∀ u, α u * u⁻¹ ∈ N.toSubgroup} := by
    refine le_antisymm (le_iInf fun N => Filter.le_principal_iff.2 (hopen N)) ?_
    rw [nhds_induced, ← Filter.tendsto_iff_comap]
    refine Filter.Tendsto.prodMk_nhds ?_ ?_
    · rw [ContinuousMap.tendsto_nhds_compactOpen]
      intro K hK O hO hKO
      obtain ⟨N, hN⟩ := hsep K O hK hO hKO
      refine Filter.mem_of_superset (hB.mem_of_mem (i := N) trivial) fun α hα u hu => ?_
      exact hN u hu _ (hα u)
    · rw [ContinuousMap.tendsto_nhds_compactOpen]
      intro K hK O hO hKO
      obtain ⟨N, hN⟩ := hsep K O hK hO hKO
      refine Filter.mem_of_superset (hB.mem_of_mem (i := N) trivial) fun α hα u hu => ?_
      have h1 := N.toSubgroup.inv_mem (hα (α.symm u))
      rw [mul_inv_rev, inv_inv, α.apply_symm_apply] at h1
      exact hN u hu _ h1
  rw [heq]
  exact hB

end AutTopology

/-! ### The determinant is continuous -/

variable {p : ℕ} [hp : Fact p.Prime]

/-- A homomorphism to `Aut(U)` that is continuous at every element of `U` gives a continuous
determinant. -/
theorem continuous_detHom_comp {A : Type} [Group A] [TopologicalSpace A] [ContinuousInv A]
    {κ : Type} [Finite κ] {x : κ → U} (hx : IsFreeProP p x) (k : Type) [CommRing k]
    [TopologicalSpace k] [IsTopologicalRing k] [Coef p k] (g : A →* (U ≃ₜ* U))
    (hg : ∀ u, Continuous fun a => g a u) : Continuous fun a => detHom U k (g a) := by
  classical
  have := Fintype.ofFinite κ
  have h1 : Continuous fun a => (detHom U k (g a) : k) := by
    simp only [hx.detHom_eq_matrix]
    refine Continuous.matrix_det (continuous_matrix fun i j => ?_)
    exact (hx.coord.symm (Pi.single j (1 : k))).2.1.comp (hg (x i))
  refine Units.continuous_iff.2 ⟨h1, ?_⟩
  have h2 : (fun a => (((detHom U k (g a))⁻¹ : kˣ) : k)) = fun a => (detHom U k (g a⁻¹) : k) := by
    ext a; rw [map_inv, map_inv]
  change Continuous fun a => (((detHom U k (g a))⁻¹ : kˣ) : k)
  rw [h2]
  exact h1.comp continuous_inv

/-- The determinant is continuous on the automorphism group. -/
theorem continuous_detHom {κ : Type} [Finite κ] {x : κ → U} (hx : IsFreeProP p x) (k : Type)
    [CommRing k] [TopologicalSpace k] [IsTopologicalRing k] [Coef p k] :
    Continuous (detHom U k) := by
  have := hx.proP.toProfin
  exact continuous_detHom_comp hx k (MonoidHom.id _) continuous_aut_apply

variable (U p) in
/-- `SAut(U)`: the automorphisms with determinant 1 on the abelianization. -/
noncomputable def SAut : Subgroup (U ≃ₜ* U) := (detHom U ℤ_[p]).ker

theorem mem_SAut {α : U ≃ₜ* U} : α ∈ SAut U p ↔ detHom U ℤ_[p] α = 1 := Iff.rfl

/-! ### The Frattini subgroup -/

variable (U) in
/-- The Frattini subgroup of a profinite group: the intersection of the maximal open subgroups. -/
def Phi : Subgroup U := ⨅ M ∈ {M : Subgroup U | IsOpen (M : Set U) ∧ IsCoatom M}, M

theorem mem_Phi {u : U} : u ∈ Phi U ↔ ∀ M : Subgroup U, IsOpen (M : Set U) → IsCoatom M → u ∈ M := by
  simp only [Phi, Subgroup.mem_iInf, Set.mem_ofPred_eq, and_imp]

theorem aut_mem_Phi (α : U ≃ₜ* U) {u : U} (hu : u ∈ Phi U) : α u ∈ Phi U := by
  rw [mem_Phi] at hu ⊢
  intro M hMo hM
  refine hu (M.comap (α : U ≃* U).toMonoidHom) (hMo.preimage α.continuous_toFun) ?_
  exact ((α : U ≃* U).comapSubgroup.isCoatom_iff M).2 hM

/-- Restriction of automorphisms to the Frattini subgroup. -/
def resPhi : (U ≃ₜ* U) →* (Phi U ≃ₜ* Phi U) where
  toFun α :=
    { toFun := fun u => ⟨α u, aut_mem_Phi α u.2⟩
      invFun := fun u => ⟨α.symm u, aut_mem_Phi α.symm u.2⟩
      left_inv := fun _ => Subtype.ext (α.symm_apply_apply _)
      right_inv := fun _ => Subtype.ext (α.apply_symm_apply _)
      map_mul' := fun _ _ => Subtype.ext (map_mul α _ _)
      continuous_toFun := (α.continuous_toFun.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (α.continuous_invFun.comp continuous_subtype_val).subtype_mk _ }
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp] theorem resPhi_apply (α : U ≃ₜ* U) (u : Phi U) : (resPhi α u : U) = α u := rfl

omit [TopologicalSpace U] in
/-- A subgroup of index `p` is a maximal subgroup. -/
theorem isCoatom_of_index {M : Subgroup U} (hM : M.index = p) : IsCoatom M := by
  refine ⟨fun h => ?_, fun K hK => ?_⟩
  · rw [h, Subgroup.index_top] at hM
    exact hp.1.one_lt.ne hM
  · have h1 := Subgroup.relIndex_mul_index hK.le
    rw [hM] at h1
    rcases (Nat.dvd_prime hp.1).1 (Dvd.intro_left _ h1) with h | h
    · exact Subgroup.index_eq_one.1 h
    · rw [h] at h1
      have h2 : M.relIndex K = 1 := Nat.eq_of_mul_eq_mul_right hp.1.pos (h1.trans (one_mul p).symm)
      exact absurd (Subgroup.relIndex_eq_one.1 h2) hK.not_ge

/-- In a pro-`p` group the Frattini subgroup is the common kernel of the homomorphisms to
`ℤ/p`. -/
theorem ProP.mem_Phi_iff (hU : ProP p U) {u : U} :
    u ∈ Phi U ↔ ∀ f : CHom U (ZMod p), f.1 u = 0 := by
  have := hU.toProfin
  rw [mem_Phi]
  constructor
  · intro h f
    by_cases hf : f = 0
    · rw [hf]; rfl
    let K := (CHom.toHom f).toMonoidHom.ker
    have hKo : IsOpen (K : Set U) := (kerOpen (CHom.toHom f)).isOpen'
    have hK : K ≠ ⊤ := fun hK => hf (CHom.ext fun v => by
      have : v ∈ K := hK ▸ Subgroup.mem_top v
      exact this)
    obtain ⟨M, hKM, hMo, hM⟩ := hU.exists_index (Subgroup.isClosed_of_isOpen _ hKo) hK
    have hidx : K.index ∣ p := by
      have h1 : K.index = Nat.card (CHom.toHom f).toMonoidHom.range := Subgroup.index_ker _
      rw [h1]
      have h2 := Subgroup.card_subgroup_dvd_card (CHom.toHom f).toMonoidHom.range
      rwa [show Nat.card (Multiplicative (ZMod p)) = p from Nat.card_zmod p] at h2
    have hK2 : K.index = p :=
      ((Nat.dvd_prime hp.1).1 hidx).resolve_left fun h => hK (Subgroup.index_eq_one.1 h)
    exact h K hKo (isCoatom_of_index hK2)
  · intro h M hMo hM
    obtain ⟨M', hMM', hMo', hM'⟩ := hU.exists_index (Subgroup.isClosed_of_isOpen _ hMo) hM.1
    have h1 : M' = M := (hM.le_iff.1 hMM').resolve_left (isCoatom_of_index hM').1
    subst h1
    obtain ⟨χ, h2, -⟩ := hU.exists_hom hMo hM'
    exact (h2 u).1 (h (CHom.ofHom χ))

end FreeProPPerfectAutomorphisms
