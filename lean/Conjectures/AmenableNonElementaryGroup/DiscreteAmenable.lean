import Conjectures.AmenableNonElementaryGroup.ProP

/-!
# Discrete amenable groups

`DAm G` says that the group `G` is amenable as a discrete group.  The file derives the closure
properties from those for topological groups and gives a criterion for a homomorphism to split off a
discrete amenable quotient (`ClassA.of_discrete_quotient`).
-/

namespace AmenableNonElementaryGroup

open Topology Filter

universe u v

/-- The group `G` is amenable as a discrete group. -/
def DAm (G : Type*) [Group G] : Prop := HasInvMean G G

variable {G : Type u} [Group G] {H : Type v} [Group H]

theorem dAm_iff [TopologicalSpace G] [DiscreteTopology G] [IsTopologicalGroup G] :
    DAm G ↔ Amenable G := by
  rw [amenable_iff (U := ⊥) (isOpen_discrete _) (by simp)]
  constructor
  · exact fun h => HasInvMean.map h (fun g => (g : G ⧸ (⊥ : Subgroup G))) fun _ _ => rfl
  · exact fun h => HasInvMean.map h
      (Quotient.lift id fun a b hab => by
        have h : a⁻¹ * b ∈ (⊥ : Subgroup G) := QuotientGroup.leftRel_apply.1 hab
        exact inv_mul_eq_one.1 h) fun g x => by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
      rfl

theorem DAm.of_comm (h : ∀ a b : G, a * b = b * a) : DAm G := hasInvMean_of_comm h

theorem DAm.of_injective (h : DAm H) (f : G →* H) (hf : Function.Injective f) : DAm G := by
  let _ : TopologicalSpace G := ⊥
  let _ : TopologicalSpace H := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : DiscreteTopology H := ⟨rfl⟩
  exact dAm_iff.2 ((dAm_iff.1 h).of_isClosedEmbedding f
    (.of_continuous_injective_isClosedMap continuous_of_discreteTopology hf
      fun _ _ => isClosed_discrete _))

/-- An extension of discrete amenable groups. -/
theorem DAm.of_hom (h : DAm H) (f : G →* H) (hf : DAm f.ker) : DAm G := by
  let _ : TopologicalSpace G := ⊥
  let _ : TopologicalSpace H := ⊥
  have : DiscreteTopology G := ⟨rfl⟩
  have : DiscreteTopology H := ⟨rfl⟩
  have h1 : DAm f.range := h.of_injective f.range.subtype Subtype.val_injective
  refine dAm_iff.2 (Amenable.of_extension f.rangeRestrict
    ⟨f.rangeRestrict_surjective, continuous_of_discreteTopology, fun _ _ => isOpen_discrete _⟩ ?_
    (dAm_iff.1 h1))
  rw [MonoidHom.ker_rangeRestrict]
  exact dAm_iff.1 hf

/-- A t.d.l.c.s.c. group is in `𝒜` if it has a homomorphism to a countable discrete amenable group
whose kernel is open and is the image of a group in `𝒜`. -/
theorem ClassA.of_discrete_quotient {P A Q : Type u} [Group P] [TopologicalSpace P] [TDLCSC P]
    [Group A] [TopologicalSpace A] [Group Q] [Countable Q] (hA : ClassA A) (hQ : DAm Q)
    (f : P →* Q) (hf : Function.Surjective f) (i : A →* P) (hi : Continuous i)
    (hfi : i.range = f.ker) (ho : IsOpen (f.ker : Set P)) : ClassA P := by
  have := hA.tdlcsc
  let _ : TopologicalSpace Q := ⊥
  have : DiscreteTopology Q := ⟨rfl⟩
  have hfc : Continuous f := by
    refine continuous_of_continuousAt_one f ?_
    rw [ContinuousAt, map_one, nhds_discrete Q, tendsto_pure]
    exact ho.mem_nhds f.ker.one_mem
  refine .of_extension f hfc hf ?_ (.of_discrete (dAm_iff.1 hQ))
  have := TDLCSC.of_isOpen ho
  have hik : ∀ a, i a ∈ f.ker := fun a => by rw [← hfi]; exact ⟨a, rfl⟩
  refine hA.of_quotient (i.codRestrict f.ker hik)
    (isOpenQuotientMap_of_surjective _ (hi.subtype_mk _) fun x => ?_)
  obtain ⟨a, ha⟩ : (x : P) ∈ i.range := by rw [hfi]; exact x.2
  exact ⟨a, Subtype.ext ha⟩

end AmenableNonElementaryGroup
