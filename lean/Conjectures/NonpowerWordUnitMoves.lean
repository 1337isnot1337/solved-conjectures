import Conjectures.NonpowerWordEditSums

/-! The unit-mass face is preserved by both moves. All selected
indices are allowed, including indices carrying zero weight. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {x : ℕ → ℝ} {i j : ℕ}

theorem massPartition.sub (h : massPartition x) : subPartition x :=
  ⟨h.1,h.2.1,fun m => (h.2.2.summable.sum_le_tsum (range m) fun i _ => h.1 i).trans_eq h.2.2.tsum_eq⟩

theorem split_unit (h : massPartition x) (i : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    massPartition (rankSplit i x u) := by
  have hd := antitone_delete h.2.1 i
  have hn : ∀ k, 0 ≤ rankDelete i x k := fun _ => h.1 _
  have hs := sum_insert hn hd (sum_delete h.1 h.2.2 i)
    (sub_nonneg.mpr (mul_le_of_le_one_left (h.1 i) hu.2))
  have hm := sum_insert (insert_nonneg hn _) (antitone_insert hd _) hs (mul_nonneg hu.1 (h.1 i))
  rw [show (1 - x i + (x i - u * x i) + u * x i) = 1 by ring] at hm
  exact ⟨insert_nonneg (insert_nonneg hn _) _,antitone_insert (antitone_insert hd _) _,hm⟩

theorem merge_unit (h : massPartition x) (hij : i ≠ j) :
    massPartition (rankMerge i j x) := by
  have hn : ∀ k, 0 ≤ rankDelete (max i j) x k := fun _ => h.1 _
  have hd := antitone_delete (antitone_delete h.2.1 (max i j)) (min i j)
  have hp : ∀ k, 0 ≤ rankDelete (min i j) (rankDelete (max i j) x) k := fun _ => hn _
  have hs := sum_delete hn (sum_delete h.1 h.2.2 (max i j)) (min i j)
  have hm := sum_insert hp hd hs (add_nonneg (h.1 i) (h.1 j))
  refine ⟨insert_nonneg hp _,antitone_insert hd _,?_⟩
  have he : (1 - x (max i j) - rankDelete (max i j) x (min i j) + (x i + x j)) = 1 := by
    rw [rankDelete,ite_eq_left (show min i j < max i j by omega)]
    rcases le_total i j with hl|hl
    · rw [max_eq_right hl,min_eq_left hl]
      ring
    rw [max_eq_left hl,min_eq_right hl]
    ring
  rw [he] at hm
  exact hm

theorem measurable_massPartition : MeasurableSet {x | massPartition x} := by
  have he : {x | massPartition x} = {x | subPartition x} ∩ {x | rankMass x = 1} := by
    ext x
    constructor
    · intro h
      exact ⟨massPartition.sub h,h.2.2.tsum_eq⟩
    rintro ⟨hs,he⟩
    change rankMass x = 1 at he
    refine ⟨hs.1,hs.2.1,?_⟩
    rw [← he]
    exact (subPartition_sum hs).1.hasSum
  rw [he]
  exact closed_subPartition.measurableSet.inter
    ((Measurable.tsum fun i => measurable_pi_apply i) (measurableSet_singleton 1))

end
end FerayNonpower
