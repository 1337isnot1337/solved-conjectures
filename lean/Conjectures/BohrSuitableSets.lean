import Conjectures.BohrSuitableSets.Functions
import Mathlib.GroupTheory.SpecificGroups.Alternating.Centralizer
import Mathlib.SetTheory.Cardinal.Continuum

/-!
# Suitable sets, Bohr topologies and groups of small cardinality

This file formalizes `results/bohr-suitable-sets/proof.md`. A subset `S` of a topological group is
suitable (`IsSuitable`) if it is discrete, `S ∪ {1}` is closed and `S` generates a dense subgroup.

* `theorem_1`: there is a zero-dimensional compact space `K` of cardinality `ℵ₁` such that for
  every nontrivial finite discrete group `F` the group `Cp K F` of continuous functions, with the
  topology of pointwise convergence, has cardinality `ℵ₁` and no suitable set.
* `theorem_2` (in `BohrSuitableSets.Bohr`): for a zero-dimensional compact space `K` and a finite
  perfect group `F` this topology is the Bohr topology of the discrete group.
* `corollary_1` and `problem_5_3_false`: the negative answer to Problem 5.3 of Tkachenko's survey.
* `corollary_2`: every Hausdorff topological group with fewer than `𝔠` elements has a suitable set
  if and only if the continuum hypothesis holds (Problem 1.2 of the survey).

No published theorem is assumed. The theorem on countable groups which is quoted in the paper is
`exists_isSuitable_of_countable`, and the part of the Peter–Weyl theorem which is needed is
`exists_finiteDimensional_ker_subset`.

The compact groups in the definition of the Bohr topology range over a universe. The theorems hold
for every universe `max u v`, where `u` is the universe of the group.
-/

universe u v

open Set Cardinal Topology

namespace BohrSuitableSets

/-- **Theorem 1.** There is a zero-dimensional compact space `K` of cardinality `ℵ₁` such that for
every finite group `F ≠ {1}` the group `C_p(K, F)` has cardinality `ℵ₁` and no suitable set. -/
theorem theorem_1 : ∃ (K : Type) (_ : TopologicalSpace K), CompactSpace K ∧ T2Space K ∧
    TotallyDisconnectedSpace K ∧ #K = ℵ₁ ∧
      ∀ (F : Type u) [Group F] [TopologicalSpace F] [DiscreteTopology F] [Finite F] [Nontrivial F],
        #(Cp K F) = ℵ₁ ∧ ¬ ∃ S : Set (Cp K F), IsSuitable S :=
  ⟨LadderSpace, inferInstance, inferInstance, inferInstance, inferInstance, LadderSpace.mk_eq,
    fun _ _ _ _ _ _ => ⟨LadderSpace.mk_Cp, LadderSpace.not_exists_isSuitable⟩⟩

/-- The alternating group `A₅` is perfect. -/
theorem isPerfect_alternatingGroup_five : Group.IsPerfect (alternatingGroup (Fin 5)) := by
  exact Group.isPerfect_def.2 (commutator_alternatingGroup_eq_top (by simp))

/-- **Corollary 1.** There is a group `H` of cardinality `ℵ₁` such that the discrete group `H` is
maximally almost periodic, that is, its Bohr topology is Hausdorff, and `H` has no suitable set
in its Bohr topology. -/
theorem corollary_1 : ∃ (H : Type u) (_ : Group H), #H = ℵ₁ ∧
    @T2Space H (@bohrTopology.{u, max u v} H _ ⊥) ∧
      ¬ ∃ S : Set H, @IsSuitable H _ (@bohrTopology.{u, max u v} H _ ⊥) S := by
  let : TopologicalSpace (ULift.{u} (alternatingGroup (Fin 5))) := ⊥
  have : DiscreteTopology (ULift.{u} (alternatingGroup (Fin 5))) := ⟨rfl⟩
  have := isPerfect_alternatingGroup_five
  let e : alternatingGroup (Fin 5) →* ULift.{u} (alternatingGroup (Fin 5)) :=
    MulEquiv.ulift.symm.toMonoidHom
  have : Group.IsPerfect (ULift.{u} (alternatingGroup (Fin 5))) :=
    Group.IsPerfect.ofSurjective (f := e) fun x => ⟨x.down, rfl⟩
  refine ⟨Cp LadderSpace (ULift.{u} (alternatingGroup (Fin 5))), inferInstance,
    LadderSpace.mk_Cp, ?_⟩
  rw [theorem_2.{0, u, v}]
  exact ⟨inferInstance, LadderSpace.not_exists_isSuitable⟩

/-- The answer to Problem 5.3 of the survey is negative: it is not true that `H⁺` has a suitable
set for every locally compact maximally almost periodic group `H`. -/
theorem problem_5_3_false : ¬ ∀ (H : Type u) [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [LocallyCompactSpace H] [T2Space H],
    @T2Space H (bohrTopology.{u, max u v} H) →
      ∃ S : Set H, @IsSuitable H _ (bohrTopology.{u, max u v} H) S := by
  intro h
  obtain ⟨H, _, -, h1, h2⟩ := corollary_1.{u, v}
  let : TopologicalSpace H := ⊥
  have : DiscreteTopology H := ⟨rfl⟩
  exact h2 (h H h1)

/-- **Corollary 2.** Every Hausdorff topological group of cardinality less than `𝔠` has a suitable
set if and only if the continuum hypothesis holds. -/
theorem corollary_2 : (∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G], #G < 𝔠 → ∃ S : Set G, IsSuitable S) ↔ (ℵ₁ : Cardinal.{u}) = 𝔠 := by
  refine ⟨fun h => ?_, fun h G _ _ _ _ hG => ?_⟩
  · by_contra hne
    let : TopologicalSpace (ULift.{u} (alternatingGroup (Fin 5))) := ⊥
    have : DiscreteTopology (ULift.{u} (alternatingGroup (Fin 5))) := ⟨rfl⟩
    refine LadderSpace.not_exists_isSuitable (F := ULift.{u} (alternatingGroup (Fin 5)))
      (h _ ?_)
    rw [LadderSpace.mk_Cp]
    exact lt_of_le_of_ne aleph_one_le_continuum hne
  · have : Countable G := by
      rw [← mk_le_aleph0_iff, ← Order.lt_succ_iff, succ_aleph0, h]
      exact hG
    exact exists_isSuitable_of_countable

/-- Every finitely generated subgroup of `C(K, F)` is finite if `F` is finite. -/
theorem finite_closure {K : Type u} {F : Type v} [TopologicalSpace K] [Group F]
    [TopologicalSpace F] [DiscreteTopology F] [Finite F] {S : Set (Cp K F)} (hS : S.Finite) :
    Finite (Subgroup.closure S) := by
  have := hS.to_subtype
  let θ : ((S → F) → F) →* Cp K F :=
    { toFun := fun w => ⟨fun x => w fun s => s.1.1 x,
        (continuous_of_discreteTopology (f := w)).comp (continuous_pi fun s => s.1.2)⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have h : Subgroup.closure S ≤ θ.range :=
    (Subgroup.closure_le _).2 fun s hs => ⟨fun w => w ⟨s, hs⟩, rfl⟩
  have : Finite θ.range := (finite_range θ).to_subtype
  exact Finite.of_injective _ (Subgroup.inclusion_injective h)

/-- The Bohr topology is a group topology, as required in the survey. -/
theorem isTopologicalGroup_bohrTopology (H : Type u) [Group H] [TopologicalSpace H] :
    @IsTopologicalGroup H (bohrTopology.{u, v} H) _ := by
  unfold bohrTopology
  refine isTopologicalGroup_iInf fun _ => ?_
  iterate 7 refine isTopologicalGroup_iInf fun _ => ?_
  exact isTopologicalGroup_induced _

/-- The Bohr topology is weaker than the original topology. -/
theorem le_bohrTopology (H : Type u) [Group H] [t : TopologicalSpace H] :
    t ≤ bohrTopology.{u, v} H := by
  unfold bohrTopology
  simp only [le_iInf_iff]
  intro C _ _ _ _ _ f hf
  exact continuous_iff_le_induced.1 hf

/-- The Bohr topology of a compact Hausdorff group is its original topology. -/
theorem bohrTopology_eq_of_compact (H : Type u) [Group H] [t : TopologicalSpace H]
    [IsTopologicalGroup H] [CompactSpace H] [T2Space H] : bohrTopology.{u, u} H = t :=
  le_antisymm (continuous_id_iff_le.1 (continuous_bohrTopology (MonoidHom.id H) continuous_id))
    (le_bohrTopology H)

/-- An indiscrete group with at least three elements has no suitable set. So the Hausdorff
condition in `corollary_2` is necessary. -/
theorem not_exists_isSuitable_of_indiscrete {G : Type u} [Group G] [TopologicalSpace G]
    [IndiscreteTopology G] (h : 2 < ENat.card G) : ¬ ∃ S : Set G, IsSuitable S := by
  rintro ⟨S, h1, h2, -⟩
  have hu : S ∪ {1} = Set.univ :=
    ((IndiscreteTopology.isClosed_iff _).1 h2).resolve_left
      (Set.nonempty_iff_ne_empty.1 ⟨1, .inr rfl⟩)
  have hs : S.Subsingleton := by
    intro x hx y hy
    obtain ⟨U, hU, hUS⟩ := (discreteTopology_subtype_iff'.1 h1) x hx
    have hxU : x ∈ U := (hUS.symm.subset rfl).1
    have hU' : U = Set.univ :=
      ((IndiscreteTopology.isOpen_iff _).1 hU).resolve_left
        (Set.nonempty_iff_ne_empty.1 ⟨x, hxU⟩)
    exact (hUS.subset ⟨hU' ▸ Set.mem_univ y, hy⟩ : y = x).symm
  refine h.not_ge ?_
  rw [← Set.encard_univ, ← hu]
  refine (Set.encard_union_le _ _).trans ?_
  rw [Set.encard_singleton, ← one_add_one_eq_two]
  exact add_le_add_left (Set.encard_le_one_iff_subsingleton.2 hs) 1

end BohrSuitableSets
