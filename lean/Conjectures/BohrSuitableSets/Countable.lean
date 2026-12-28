import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.Topology.DiscreteSubset
import Mathlib.Basic.Countable.Basic

/-!
# Suitable sets, and countable groups

`IsSuitable` is the definition of Hofmann and Morris. The theorem of Comfort, Morris, Robbie,
Svetlichny and Tkačenko that every countable Hausdorff group has a suitable set is proved here
(`exists_isSuitable_of_countable`). The set which is constructed even generates the whole group.
-/

universe u

open Set Filter Topology Pointwise

namespace BohrSuitableSets

/-- A subset `S` of a topological group is suitable if it is discrete, `S ∪ {1}` is closed
and `S` generates a dense subgroup. -/
def IsSuitable {G : Type u} [Group G] [TopologicalSpace G] (S : Set G) : Prop :=
  DiscreteTopology S ∧ IsClosed (S ∪ {1}) ∧ Dense (Subgroup.closure S : Set G)

section

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- A set `S` with `1 ∉ S` which generates a dense subgroup is suitable if every point other than
`1` has a neighborhood with only finitely many points of `S`. -/
theorem isSuitable_of_locally_finite [T2Space G] {S : Set G} (h1 : (1 : G) ∉ S)
    (h : ∀ g ≠ 1, ∃ V ∈ 𝓝 g, (V ∩ S).Finite) (hS : Dense (Subgroup.closure S : Set G)) :
    IsSuitable S := by
  have key (g : G) (hg : g ≠ 1) : ∃ V ∈ 𝓝 g, V ∩ S ⊆ {g} := by
    obtain ⟨V, hV, hf⟩ := h g hg
    refine ⟨V ∩ ((V ∩ S) \ {g})ᶜ, inter_mem hV ?_, ?_⟩
    · exact (hf.subset sdiff_subset).isClosed.isOpen_compl.mem_nhds (by simp)
    · rintro x ⟨⟨hx, hx'⟩, hxS⟩
      by_contra hne
      exact hx' ⟨⟨hx, hxS⟩, hne⟩
  refine ⟨?_, ?_, hS⟩
  · rw [discreteTopology_subtype_iff']
    intro g hg
    obtain ⟨V, hV, hVS⟩ := key g fun h => h1 (h ▸ hg)
    obtain ⟨U, hUV, hU, hgU⟩ := mem_nhds_iff.1 hV
    exact ⟨U, hU, (inter_subset_inter_left _ hUV).trans hVS |>.antisymm
      (singleton_subset_iff.2 ⟨hgU, hg⟩)⟩
  · rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro g hg
    simp only [mem_compl_iff, mem_union, mem_singleton_iff, not_or] at hg
    obtain ⟨V, hV, hVS⟩ := key g hg.2
    filter_upwards [hV, isOpen_compl_singleton.mem_nhds hg.2] with x hx hx1 hxS
    rcases hxS with hxS | hxS
    · exact hg.1 (hVS ⟨hx, hxS⟩ ▸ hxS)
    · exact hx1 hxS

/-- Every countable Hausdorff group has a suitable set. -/
theorem exists_isSuitable_of_countable [IsTopologicalGroup G] [T2Space G] [Countable G] :
    ∃ S : Set G, IsSuitable S := by
  obtain ⟨g, hg⟩ := exists_surjective_nat G
  have hsep (j : ℕ) : ∃ A B : Set G, IsOpen A ∧ IsOpen B ∧ (g j ≠ 1 → g j ∈ A) ∧ 1 ∈ B ∧
      Disjoint A B := by
    by_cases h : g j = 1
    · exact ⟨∅, univ, isOpen_empty, isOpen_univ, fun h' => (h' h).elim, mem_univ _,
        empty_disjoint _⟩
    · obtain ⟨A, B, hA, hB, h1, h2, h3⟩ := t2_separation h
      exact ⟨A, B, hA, hB, fun _ => h1, h2, h3⟩
  choose A B hA hB hgA h1B hAB using hsep
  let W : ℕ → Set G := fun j => ⋂ i ∈ Iic j, B i
  let V : ℕ → Set G := fun j => A j ∩ g j • W j
  have hW j : IsOpen (W j) := (finite_Iic j).isOpen_biInter fun i _ => hB i
  have hV j : IsOpen (V j) := (hA j).inter ((hW j).smul _)
  have hgV j (hj : g j ≠ 1) : g j ∈ V j :=
    ⟨hgA j hj, 1, mem_iInter₂.2 fun i _ => h1B i, by simp⟩
  have hWV {i j : ℕ} (hij : i ≤ j) {x : G} (hx : x ∈ W j) : x ∉ V i := fun h =>
    (hAB i).notMem_of_mem_left h.1 (mem_iInter₂.1 hx i hij)
  -- divide by `g j` as long as the element is in some `V j` with `j < n`
  have step (n : ℕ) (H : Subgroup G) (hH : ∀ j < n, g j ∈ H) :
      ∀ k m : ℕ, n = m + k → ∀ x : G, (∀ j < m, x ∉ V j) →
        ∃ v : G, (∀ j < n, v ∉ V j) ∧ ∃ h ∈ H, x = h * v := by
    intro k
    induction k with
    | zero => exact fun m hm x hx => ⟨x, by simpa [hm] using hx, 1, H.one_mem, by simp⟩
    | succ k ih =>
      intro m hm x hx
      by_cases hxm : x ∈ V m
      · obtain ⟨w, hw, hwx⟩ := hxm.2
        obtain ⟨v, hv, h, hh, he⟩ := ih (m + 1) (by omega) w
          fun j hj => hWV (Nat.lt_succ_iff.1 hj) hw
        refine ⟨v, hv, g m * h, H.mul_mem (hH m (by omega)) hh, ?_⟩
        rw [mul_assoc, ← he]
        exact hwx.symm
      · refine ih (m + 1) (by omega) x fun j hj => ?_
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with h | h
        · exact hx j h
        · exact h ▸ hxm
  have step' (n : ℕ) : ∃ v : G, (∀ j < n, v ∉ V j) ∧
      ∃ h ∈ Subgroup.closure (g '' Iio n), g n = h * v :=
    step n _ (fun j hj => Subgroup.subset_closure (mem_image_of_mem g hj)) n 0 (by simp) _
      (by simp)
  choose v hv h hh hgv using step'
  have hgen : ∀ n, g n ∈ Subgroup.closure (range v \ {1}) := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      rw [hgv n]
      refine Subgroup.mul_mem _ ((Subgroup.closure_le _).2 ?_ (hh n)) ?_
      · rintro _ ⟨j, hj, rfl⟩
        exact ih j hj
      · by_cases h1 : v n = 1
        · rw [h1]; exact Subgroup.one_mem _
        · exact Subgroup.subset_closure ⟨⟨n, rfl⟩, h1⟩
  refine ⟨range v \ {1}, isSuitable_of_locally_finite (by simp) (fun x hx => ?_) ?_⟩
  · obtain ⟨j, rfl⟩ := hg x
    refine ⟨V j, (hV j).mem_nhds (hgV j hx), ((finite_Iic j).image v).subset ?_⟩
    rintro _ ⟨hx, ⟨n, rfl⟩, -⟩
    exact ⟨n, not_lt.1 fun hjn => hv n j hjn hx, rfl⟩
  · refine (dense_univ (X := G)).mono fun x _ => ?_
    obtain ⟨j, rfl⟩ := hg x
    exact hgen j

end

end BohrSuitableSets
