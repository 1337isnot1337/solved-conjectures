import Mathlib.Topology.Algebra.ContinuousMonoidHom
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.DiscreteSubset

/-!
# Suitable sets and `ω`-bounded spaces

`IsSuitable` is the definition of Hofmann and Morris for a topological group, written additively.
In an `ω`-bounded group every neighborhood of `0` contains all but finitely many points of a
suitable set (`IsSuitable.finite_diff`), and there is a converse (`isSuitable_of_finite_diff`).
-/

universe u v

open Set Filter Topology

namespace OmegaBoundedSuitableSets

/-- A subset `S` of a topological group is suitable if it is discrete, `S ∪ {0}` is closed and
`S` generates a dense subgroup. -/
def IsSuitable {G : Type u} [AddGroup G] [TopologicalSpace G] (S : Set G) : Prop :=
  DiscreteTopology S ∧ IsClosed (S ∪ {0}) ∧ Dense (AddSubgroup.closure S : Set G)

/-- A space is `ω`-bounded if every countable subset has compact closure. -/
def OmegaBounded (X : Type u) [TopologicalSpace X] : Prop :=
  ∀ C : Set X, C.Countable → IsCompact (closure C)

/-- Products of `ω`-bounded spaces are `ω`-bounded. -/
theorem OmegaBounded.pi {ι : Type v} {X : ι → Type u} [∀ i, TopologicalSpace (X i)]
    (h : ∀ i, OmegaBounded (X i)) : OmegaBounded (∀ i, X i) := by
  intro C hC
  refine (isCompact_univ_pi fun i => h i _ (hC.image fun x => x i)).of_isClosed_subset
    isClosed_closure ?_
  refine closure_minimal (fun x hx i _ => subset_closure ⟨x, hx, rfl⟩) ?_
  exact isClosed_set_pi fun i _ => isClosed_closure

section

variable {G : Type u} [AddGroup G] [TopologicalSpace G] {S : Set G}

/-- In an `ω`-bounded group, every open neighborhood of `0` contains all but finitely many
elements of a suitable set. -/
theorem IsSuitable.finite_diff (hS : IsSuitable S) (hG : OmegaBounded G) {V : Set G}
    (hV : IsOpen V) (h0 : (0 : G) ∈ V) : (S \ V).Finite := by
  by_contra hinf
  have hinf : (S \ V).Infinite := hinf
  obtain ⟨C, hCS, hC, hCi⟩ := hinf.exists_subset_countable_infinite
  have h1 : closure C ⊆ S := by
    have h2 : closure C ⊆ (S ∪ {0}) ∩ Vᶜ :=
      closure_minimal (fun x hx => ⟨.inl (hCS hx).1, (hCS hx).2⟩)
        (hS.2.1.inter hV.isClosed_compl)
    intro x hx
    rcases (h2 hx).1 with h | h
    · exact h
    · exact absurd (h ▸ h0) (h2 hx).2
  have h2 : DiscreteTopology (closure C) := by
    have := hS.1
    exact DiscreteTopology.of_subset this h1
  exact hCi (((hG C hC).finite (isDiscrete_iff_discreteTopology.2 h2)).subset subset_closure)

/-- A set of nonzero elements that generates a dense subgroup is suitable if every open
neighborhood of `0` contains all but finitely many of its elements. -/
theorem isSuitable_of_finite_diff [T2Space G] (h0 : (0 : G) ∉ S)
    (hS : ∀ V : Set G, IsOpen V → (0 : G) ∈ V → (S \ V).Finite)
    (hd : Dense (AddSubgroup.closure S : Set G)) : IsSuitable S := by
  -- Every nonzero point has a neighborhood that contains no other point of `S`.
  have key (x : G) (hx : x ≠ 0) : ∃ U, IsOpen U ∧ x ∈ U ∧ (0 : G) ∉ U ∧ ∀ y ∈ S, y ∈ U → y = x := by
    obtain ⟨U, V, hU, hV, hxU, h0V, hUV⟩ := t2_separation hx
    have hf : ((S \ V) \ {x}).Finite := (hS V hV h0V).subset sdiff_subset
    refine ⟨U \ ((S \ V) \ {x}), hU.sdiff hf.isClosed, ⟨hxU, fun h => h.2 rfl⟩,
      fun h => hUV.le_bot ⟨h.1, h0V⟩, fun y hy hyU => ?_⟩
    by_contra hne
    exact hyU.2 ⟨⟨hy, fun h => hUV.le_bot ⟨hyU.1, h⟩⟩, hne⟩
  refine ⟨?_, ?_, hd⟩
  · rw [discreteTopology_subtype_iff']
    intro x hx
    obtain ⟨U, hU, hxU, -, h⟩ := key x fun h => h0 (h ▸ hx)
    exact ⟨U, hU, Subset.antisymm (fun y hy => h y hy.2 hy.1) (by rintro _ rfl; exact ⟨hxU, hx⟩)⟩
  · rw [← isOpen_compl_iff, isOpen_iff_forall_mem_open]
    intro x hx
    obtain ⟨U, hU, hxU, h0U, h⟩ := key x fun h => hx (.inr h)
    refine ⟨U, ?_, hU, hxU⟩
    rintro y hyU (hy | rfl)
    · exact hx (.inl (h y hy hyU ▸ hy))
    · exact h0U hyU

/-- Topological isomorphisms preserve suitable sets. -/
theorem IsSuitable.image {H : Type v} [AddGroup H] [TopologicalSpace H] (hS : IsSuitable S)
    (φ : G ≃ₜ+ H) : IsSuitable (φ '' S) := by
  refine ⟨?_, ?_, ?_⟩
  · have := hS.1
    exact (φ.toHomeomorph.image S).symm.isEmbedding.discreteTopology
  · have h := φ.toHomeomorph.isClosedMap _ hS.2.1
    rw [image_union, image_singleton] at h
    have h0 : φ.toHomeomorph 0 = 0 := map_zero φ
    rwa [h0] at h
  · have h := φ.toHomeomorph.surjective.denseRange.dense_image φ.toHomeomorph.continuous hS.2.2
    refine h.mono ?_
    rintro _ ⟨x, hx, rfl⟩
    have h1 := AddSubgroup.mem_map_of_mem (φ : G ≃+ H).toAddMonoidHom hx
    rwa [AddMonoidHom.map_closure] at h1

end

end OmegaBoundedSuitableSets
