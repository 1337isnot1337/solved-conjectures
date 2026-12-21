module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/RemoteGraph.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsGraph
public import Conjectures.Erdos66GraphExponential

/-! The directed multiplicity table and its simple graph have the same
weighted count. For the star estimate it suffices to dominate the two
one-vertex sums by the corresponding counts with multiplicities. -/

@[expose] public section

open Finset
open scoped Classical

noncomputable section

namespace Erdos66.BipartiteLabels

variable {α β V : Type*} (A : BipartiteLabels α β V) (m : α → β → ℕ) (p : V → ℝ)

theorem graphMean_le (hp : ∀ v ∈ A.vertices, 0 ≤ p v) :
    graphMean (A.edges m) p ≤
      ∑ a ∈ A.left, ∑ b ∈ A.right, p (A.l a) * p (A.r b) * m a b := by
  rw [← A.weightedMean m p]
  refine sum_le_sum fun e he ↦ ?_
  refine le_mul_of_one_le_right
    (prod_nonneg fun v hv ↦ hp v ((A.twoGraph m).contained e he hv)) ?_
  obtain ⟨a, ha, b, hb, hm, rfl⟩ := (A.mem_edges m).mp he
  rw [A.weight_pair m ha hb]
  exact_mod_cast (show 1 ≤ m a b from hm)

theorem neighborMass_left {a : α} (ha : a ∈ A.left) :
    neighborMass (A.edges m) p (A.l a) =
      ∑ b ∈ A.right with 0 < m a b, p (A.r b) := by
  rw [neighborMass, incidentEdges, sum_filter, A.sum_edges m, sum_eq_single_of_mem a ha]
  · rw [sum_filter]
    refine sum_congr rfl fun b hb ↦ ?_
    have hn : A.l a ∉ ({A.r b} : Finset V) := fun h ↦ A.sep a ha b hb (mem_singleton.mp h)
    simp [erase_insert hn]
  · intro x hx hne
    refine sum_eq_zero fun b hb ↦ ?_
    have h₁ : A.l a ≠ A.l x := fun h ↦ hne (A.l_inj hx ha h.symm)
    simp [h₁, A.sep a ha b hb]

theorem neighborMass_right {b : β} (hb : b ∈ A.right) :
    neighborMass (A.edges m) p (A.r b) =
      ∑ a ∈ A.left with 0 < m a b, p (A.l a) := by
  rw [neighborMass, incidentEdges, sum_filter, A.sum_edges m, sum_comm,
    sum_eq_single_of_mem b hb]
  · rw [sum_filter]
    refine sum_congr rfl fun a ha ↦ ?_
    have hn : A.r b ∉ ({A.l a} : Finset V) := fun h ↦ (A.sep a ha b hb).symm (mem_singleton.mp h)
    rw [pair_comm (A.l a) (A.r b)]
    simp [erase_insert hn]
  · intro y hy hne
    refine sum_eq_zero fun a ha ↦ ?_
    have h₁ : A.r b ≠ A.r y := fun h ↦ hne (A.r_inj hy hb h.symm)
    simp [h₁, (A.sep a ha b hb).symm]

theorem neighborMass_le (hp : ∀ v ∈ A.vertices, 0 ≤ p v) {Δ : ℝ} (hΔ : 0 ≤ Δ)
    (hL : ∀ a ∈ A.left, (∑ b ∈ A.right, p (A.r b) * m a b) ≤ Δ)
    (hR : ∀ b ∈ A.right, (∑ a ∈ A.left, p (A.l a) * m a b) ≤ Δ) (v : V) :
    neighborMass (A.edges m) p v ≤ Δ := by
  by_cases hv : v ∈ A.vertices
  · rcases mem_union.mp hv with hl | hr
    · obtain ⟨a, ha, rfl⟩ := mem_image.mp hl
      rw [A.neighborMass_left m p ha, sum_filter]
      refine le_trans (sum_le_sum ?_) (hL a ha)
      intro b hb
      have hn := hp _ (A.r_mem hb)
      split_ifs with h
      · exact le_mul_of_one_le_right hn (by exact_mod_cast (show 1 ≤ m a b from h))
      · exact mul_nonneg hn (Nat.cast_nonneg _)
    · obtain ⟨b, hb, rfl⟩ := mem_image.mp hr
      rw [A.neighborMass_right m p hb, sum_filter]
      refine le_trans (sum_le_sum ?_) (hR b hb)
      intro a ha
      have hn := hp _ (A.l_mem ha)
      split_ifs with h
      · exact le_mul_of_one_le_right hn (by exact_mod_cast (show 1 ≤ m a b from h))
      · exact mul_nonneg hn (Nat.cast_nonneg _)
  · have hz : incidentEdges (A.edges m) v = ∅ := by
      exact filter_eq_empty_iff.mpr fun e he hve ↦ hv ((A.twoGraph m).contained e he hve)
    rw [neighborMass, hz, sum_empty]
    exact hΔ

end Erdos66.BipartiteLabels
