import Conjectures.EightCyclePathAcross

namespace EightCycle
open Finset
open scoped Classical
noncomputable section

variable {X : Type} {G H : SimpleGraph X} {A B S T : Finset X}
  {u v w x y z a b c d e : X} {n m k : ℕ} {δ : ℝ}

namespace Path

variable {L R : X → X} {P Q : X → X → Prop}

/-- If some path meets every other one at a common first or last
neighbor, at least half the paths share one fixed side. Otherwise
each path has its own internally disjoint partner. -/
theorem Layer.bound [Fintype X] (h : Layer G A B S L R)
    (ha : Tip G A S L a) (hw : Tip G A S R w) (ne : a ≠ w) :
    Prize G ((S.card:ℝ)/4) := by
  by_cases away : ∀ x ∈ S, ∃ y ∈ S, L x ≠ L y ∧ R x ≠ R y
  · exact (h.across ha hw ne away).mono (by linarith [Nat.cast_nonneg (α:=ℝ) S.card])
  push Not at away
  obtain ⟨x,_,near⟩ := away
  let Y := S.filter fun y => L x = L y
  let Z := S.filter fun y => R x = R y
  have sub : S ⊆ Y ∪ Z := by
    intro y hy
    by_cases e : L x = L y
    · exact mem_union_left _ (mem_filter.mpr ⟨hy,e⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hy,near y hy e⟩)
  have size : (S.card:ℝ) ≤ Y.card + (Z.card:ℝ) := by
    exact_mod_cast (card_le_card sub).trans (card_union_le _ _)
  rcases le_total (Y.card:ℝ) (Z.card:ℝ) with le|le
  · have hz : Z ⊆ S := filter_subset _ _
    have eq : Constant R Z := fun _ h₁ _ h₂ =>
      (mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2
    exact ((h.rev.shrink hz).shared eq (ha.shrink hz)).mono (by linarith)
  have hy : Y ⊆ S := filter_subset _ _
  have eq : Constant L Y := fun _ h₁ _ h₂ =>
    (mem_filter.mp h₁).2.symm.trans (mem_filter.mp h₂).2
  exact ((h.shrink hy).shared eq (hw.shrink hy)).mono (by linarith)

end Path
end
end EightCycle
