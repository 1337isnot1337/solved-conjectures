import Conjectures.FreeProPPerfectAutomorphisms.Automorphism
import Mathlib.GroupTheory.Subgroup.Center
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Algebra.IsUniformGroup.Basic
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.Polish
import Mathlib.Topology.Metrizable.ContinuousMap

/-!
# The group `Aut(S)` and inner automorphisms

The topology of `Aut(S)` is the Braconnier topology `autTopology`: the coarsest topology for which
`α ↦ α` and `α ↦ α⁻¹` are continuous for the compact-open topology.

* `polishSpace_aut`: `Aut(S)` is a Polish space if `S` is a second countable locally compact
  Hausdorff group.
* `tendsto_aut`: a criterion for the convergence to 1 in `Aut(S)`.
* `not_isClosed_Inn`: `Inn(S)` is not closed in `Aut(S)` if there is a sequence `s_m` outside a
  neighbourhood of 1 such that `Ad(s_m) → 1`, and the centre of `S` is trivial.
-/

namespace InnerAutomorphismsNotClosed

open Filter Topology
open FreeProPPerfectAutomorphisms

variable {S : Type} [Group S] [TopologicalSpace S]

section Inner

variable [IsTopologicalGroup S]

variable (S) in
/-- The homomorphism `Ad : S → Aut(S)`. -/
def Ad : S →* (S ≃ₜ* S) where
  toFun g :=
    { MulAut.conj g with
      continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
      continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const }
  map_one' := ContinuousMulEquiv.ext fun x => (by simp : (1 : S) * x * 1⁻¹ = x)
  map_mul' g h := ContinuousMulEquiv.ext fun x =>
    (by group : g * h * x * (g * h)⁻¹ = g * (h * x * h⁻¹) * g⁻¹)

theorem Ad_apply (g x : S) : Ad S g x = g * x * g⁻¹ := rfl

variable (S) in
/-- The group `Inn(S)` of inner automorphisms. -/
def Inn : Subgroup (S ≃ₜ* S) := (Ad S).range

/-- `Inn(S)` is a normal subgroup of `Aut(S)`. -/
instance normal_Inn : (Inn S).Normal := ⟨by
  rintro _ ⟨g, rfl⟩ α
  refine ⟨α g, ContinuousMulEquiv.ext fun x => ?_⟩
  change α g * x * (α g)⁻¹ = α (g * α.symm x * g⁻¹)
  rw [map_mul, map_mul, map_inv, ContinuousMulEquiv.apply_symm_apply]⟩

theorem Ad_injective (hc : Subgroup.center S = ⊥) : Function.Injective (Ad S) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  rw [← Subgroup.mem_bot, ← hc, Subgroup.mem_center_iff]
  intro x
  have h : g * x * g⁻¹ = x := DFunLike.congr_fun hg x
  exact (mul_inv_eq_iff_eq_mul.1 h).symm

theorem continuous_Ad : Continuous (Ad S) := by
  refine continuous_induced_rng.2 (Continuous.prodMk ?_ ?_)
  · exact ContinuousMap.continuous_of_continuous_uncurry _
      ((continuous_fst.mul continuous_snd).mul continuous_fst.inv)
  · refine ContinuousMap.continuous_of_continuous_uncurry _ ?_
    have h : Continuous fun q : S × S => q.1⁻¹ * q.2 * q.1 :=
      (continuous_fst.inv.mul continuous_snd).mul continuous_fst
    refine h.congr fun q => ?_
    change _ = (Ad S q.1)⁻¹ q.2
    rw [← map_inv, Ad_apply, inv_inv]

end Inner

/-- A criterion for convergence to 1 in the Braconnier topology. -/
theorem tendsto_aut {ι : Type} {l : Filter ι} {f : ι → (S ≃ₜ* S)}
    (h1 : ∀ s, Tendsto (fun q : ι × S => f q.1 q.2) (l ×ˢ 𝓝 s) (𝓝 s))
    (h2 : ∀ s, Tendsto (fun q : ι × S => (f q.1)⁻¹ q.2) (l ×ˢ 𝓝 s) (𝓝 s)) :
    Tendsto f l (𝓝 1) := by
  have key : ∀ g : ι → C(S, S), (∀ s, Tendsto (fun q : ι × S => g q.1 q.2) (l ×ˢ 𝓝 s) (𝓝 s)) →
      Tendsto g l (𝓝 (ContinuousMap.id S)) := fun g hg => by
    rw [ContinuousMap.tendsto_nhds_compactOpen]
    intro K hK U hU hKU
    refine hK.induction_on (p := fun T => ∀ᶠ a in l, Set.MapsTo (g a) T U) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun _ => Set.mapsTo_empty _ _
    · exact fun _ _ hst h => h.mono fun _ ha => ha.mono_left hst
    · intro _ _ h h'
      filter_upwards [h, h'] with a ha hb
      exact ha.union hb
    · intro s hs
      obtain ⟨A, hA, V, hV, hAV⟩ := mem_prod_iff.1 (hg s (hU.mem_nhds (hKU hs)))
      exact ⟨V, mem_nhdsWithin_of_mem_nhds hV, mem_of_superset hA fun a ha v hv =>
        hAV (show (a, v) ∈ A ×ˢ V from ⟨ha, hv⟩)⟩
  rw [nhds_induced, tendsto_comap_iff]
  exact (key _ h1).prodMk_nhds (key _ h2)

/-- A second countable locally compact Hausdorff group is a Polish space. -/
theorem polishSpace_of_locallyCompact [IsTopologicalGroup S] [T2Space S] [LocallyCompactSpace S]
    [SecondCountableTopology S] : PolishSpace S := by
  let _ := IsTopologicalGroup.rightUniformSpace S
  have : IsRightUniformGroup S := ⟨rfl⟩
  have h1 : CompleteSpace S := IsRightUniformGroup.completeSpace_of_weaklyLocallyCompactSpace S
  have h2 : (uniformity S).IsCountablyGenerated := by
    rw [IsRightUniformGroup.uniformity_eq]
    infer_instance
  exact {}

/-- `Aut(S)` is a Polish space if `S` is a second countable locally compact Hausdorff group. -/
theorem polishSpace_aut [IsTopologicalGroup S] [T2Space S] [LocallyCompactSpace S]
    [SecondCountableTopology S] : PolishSpace (S ≃ₜ* S) := by
  have h0 : PolishSpace S := polishSpace_of_locallyCompact
  have h1 : PolishSpace C(S, S) := by
    let _ := TopologicalSpace.upgradeIsCompletelyMetrizable S
    exact {}
  let f : (S ≃ₜ* S) → C(S, S) × C(S, S) := fun α => (autMap α, autMap α⁻¹)
  have hf : IsClosedEmbedding f := by
    refine ⟨⟨⟨rfl⟩, fun α β h => ContinuousMulEquiv.ext fun x =>
      DFunLike.congr_fun (congrArg Prod.fst h) x⟩, ?_⟩
    have h2 : Set.range f = {q | (∀ x y, q.1 (x * y) = q.1 x * q.1 y) ∧ (∀ x, q.2 (q.1 x) = x) ∧
        ∀ x, q.1 (q.2 x) = x} := by
      ext q
      constructor
      · rintro ⟨α, rfl⟩
        exact ⟨map_mul α, α.symm_apply_apply, α.apply_symm_apply⟩
      · rintro ⟨h3, h4, h5⟩
        exact ⟨{ toFun := q.1, invFun := q.2, left_inv := h4, right_inv := h5, map_mul' := h3
                 continuous_toFun := q.1.continuous, continuous_invFun := q.2.continuous }, rfl⟩
    have he1 : ∀ x, Continuous fun q : C(S, S) × C(S, S) => q.1 x := fun x =>
      (continuous_eval_const x).comp continuous_fst
    have he2 : ∀ x, Continuous fun q : C(S, S) × C(S, S) => q.2 x := fun x =>
      (continuous_eval_const x).comp continuous_snd
    have hev : Continuous fun q : C(S, S) × S => q.1 q.2 := continuous_eval
    rw [h2]
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine ((isClosed_iInter fun x => isClosed_iInter fun y =>
      isClosed_eq (he1 _) ((he1 x).mul (he1 y))).inter ((isClosed_iInter fun x =>
        isClosed_eq (hev.comp (continuous_snd.prodMk (he1 x))) continuous_const).inter
        (isClosed_iInter fun x =>
          isClosed_eq (hev.comp (continuous_fst.prodMk (he2 x))) continuous_const)))
  exact hf.polishSpace

/-- `Inn(S)` is not closed in `Aut(S)` if `S` has trivial centre and there are elements `s_m` outside a
neighbourhood of 1 such that `Ad(s_m)` converges to 1. -/
theorem not_isClosed_Inn [IsTopologicalGroup S] [T2Space S] [LocallyCompactSpace S]
    [SecondCountableTopology S] (hc : Subgroup.center S = ⊥) {s : ℕ → S}
    (hs : Tendsto (fun m => Ad S (s m)) atTop (𝓝 1)) {W : Set S} (hW : W ∈ 𝓝 1) (hsW : ∀ m, s m ∉ W) :
    ¬IsClosed (Inn S : Set (S ≃ₜ* S)) := by
  intro hcl
  have h0 : PolishSpace (S ≃ₜ* S) := polishSpace_aut
  have h1 : PolishSpace (Inn S) := hcl.polishSpace
  let f : S →* Inn S := (Ad S).rangeRestrict
  have hf : IsOpenMap f := MonoidHom.isOpenMap_of_sigmaCompact f (Ad S).rangeRestrict_surjective
    (continuous_Ad.subtype_mk _)
  have h2 : f '' W ∈ 𝓝 (1 : Inn S) := by
    have := hf.image_mem_nhds hW
    rwa [map_one] at this
  have h3 : Tendsto (fun m => f (s m)) atTop (𝓝 1) :=
    tendsto_subtype_rng.2 hs
  obtain ⟨m, w, hw, h4⟩ := (h3.eventually h2).exists
  exact hsW m (Ad_injective hc (congrArg Subtype.val h4) ▸ hw)

end InnerAutomorphismsNotClosed
