import BoyerForts

/-!
# Zero forcing and the fort characterization

This identifies the fort count with the complement of the zero forcing
coefficient of Boyer et al. (https://arxiv.org/abs/1801.08910).

The characterization is classical. See Brimkov, Fast and Hicks,
*Computational Approaches for Zero Forcing and Related Problems*, proof
of Theorem 8 (https://arxiv.org/pdf/1704.02065#page=16). They attribute
the notion of a fort to Fast and Hicks.
-/

namespace Boyer
open Finset
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- One blue vertex turns its unique white neighbour blue. -/
def Force (S T : Finset V) : Prop :=
  ∃ u ∈ S, ∃ v ∉ S, G.neighborFinset u \ S = {v} ∧ T = insert v S

/-- A finite sequence of forces, possibly empty, colours all vertices. -/
def ZeroForcing (S : Finset V) : Prop :=
  Relation.ReflTransGen (Force G) S univ

/-- The number of zero forcing sets of size k. -/
noncomputable def z (k : ℕ) : ℕ :=
  ((powersetCard k univ).filter (ZeroForcing G)).card

private theorem force_preserves_disjoint {F S T : Finset V} (hf : IsFort G F)
    (h : Disjoint S F) (step : Force G S T) : Disjoint T F := by
  obtain ⟨u, hu, v, _, huv, rfl⟩ := step
  refine disjoint_insert_left.mpr ⟨?_, h⟩
  intro hv
  apply hf.2 u (disjoint_left.mp h hu)
  refine card_eq_one.mpr ⟨v, Subset.antisymm ?_ ?_⟩
  · intro w hw
    rw [← huv]
    obtain ⟨hwu, hwf⟩ := mem_inter.mp hw
    exact mem_sdiff.mpr ⟨hwu, disjoint_left.mp h.symm hwf⟩
  · have hmem : v ∈ G.neighborFinset u \ S := by rw [huv]; exact mem_singleton_self v
    exact singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_sdiff.mp hmem).1, hv⟩)

private theorem reachable_subset {S T : Finset V}
    (steps : Relation.ReflTransGen (Force G) S T) : S ⊆ T := by
  induction steps with
  | refl => exact Subset.rfl
  | tail _ step ih =>
    obtain ⟨_, _, v, _, _, rfl⟩ := step
    exact ih.trans (subset_insert v _)

/-- An initial blue set forces the graph exactly when it meets every fort. -/
theorem zeroForcing_iff_not_blocked (S : Finset V) :
    ZeroForcing G S ↔ ¬ Blocked G S := by
  constructor
  · rintro steps ⟨F, hf, h⟩
    have avoid : ∀ T, Relation.ReflTransGen (Force G) S T → Disjoint T F := by
      intro T ht
      induction ht with
      | refl => exact h
      | tail _ step ih => exact force_preserves_disjoint G hf ih step
    obtain ⟨v, hv⟩ := hf.1
    exact disjoint_left.mp (avoid univ steps) (mem_univ v) hv
  · intro h
    -- A largest reachable blue set admits no further force.
    let reachable := univ.filter (Relation.ReflTransGen (Force G) S)
    have hs : S ∈ reachable := mem_filter.mpr ⟨mem_univ S, .refl⟩
    obtain ⟨T, ht, hmax⟩ := exists_max_image reachable card ⟨S, hs⟩
    have steps := (mem_filter.mp ht).2
    by_cases hT : T = univ
    · rw [hT] at steps
      exact steps
    -- The remaining white vertices would form a disjoint fort.
    exfalso
    refine h ⟨Tᶜ, ⟨?_, ?_⟩, ?_⟩
    · obtain ⟨v, hv⟩ := not_forall.mp (mt eq_univ_iff_forall.mpr hT)
      exact ⟨v, mem_compl.mpr hv⟩
    · intro u hu hone
      rw [← sdiff_eq_inter_compl] at hone
      obtain ⟨v, hv⟩ := card_eq_one.mp hone
      have hmem : v ∈ G.neighborFinset u \ T := by rw [hv]; exact mem_singleton_self v
      have hwhite := (mem_sdiff.mp hmem).2
      have step : Force G T (insert v T) := ⟨u, notMem_compl.mp hu, v, hwhite, hv, rfl⟩
      have hle := hmax (insert v T) (mem_filter.mpr ⟨mem_univ _, steps.tail step⟩)
      rw [card_insert_of_notMem hwhite] at hle
      exact Nat.not_succ_le_self _ hle
    · exact disjoint_left.mpr fun _ hv => notMem_compl.mpr (reachable_subset G steps hv)

/-- At every size the forcing sets and fort-blocked sets partition all choices. -/
theorem z_add_blocked (k : ℕ) :
    z G k + (blockedSets G k).card = (Fintype.card V).choose k := by
  have h : (powersetCard k univ).filter (ZeroForcing G) =
      (powersetCard k univ).filter (fun S => ¬ Blocked G S) :=
    filter_congr fun S _ => zeroForcing_iff_not_blocked G S
  unfold z blockedSets
  rw [h, add_comm, card_filter_add_card_filter_not, card_powersetCard, card_univ]

end Boyer
