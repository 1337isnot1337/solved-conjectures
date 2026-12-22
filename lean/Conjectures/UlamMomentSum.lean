import Conjectures.UlamMomentPlace
import Conjectures.UlamMomentBudget

namespace Ulam.Moment
open Finset Function Real Filter
open scoped Classical
noncomputable section

variable {n r K : ℕ} {U V W β D : ℝ}

theorem weight_nn (hu : 0 ≤ U) (hv : 0 ≤ V) (hw : 0 ≤ W) (p : Pattern r) :
    0 ≤ weight U V W p := by unfold weight; positivity

theorem all_patterns (r : ℕ) (hu : 0 ≤ U) (hv : 0 ≤ V) (hw : 0 ≤ W) :
    H₀ r U V W ≤ (1 + r*U + 2*r*V + r^2*W)^r := by
  have pos (z : Option (Fin r) × Option (Fin r)) : 0 ≤ cost U V W z := by
    rcases z with ⟨_|i,_|j⟩ <;> simp [cost,hv]
    split <;> assumption
  calc
    _ ≤ ∑ p : Pattern r, weight U V W p :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ => weight_nn hu hv hw p
    _ = (∑ z : Option (Fin r) × Option (Fin r), cost U V W z)^r := by
      rw [Fintype.sum_pow]
      exact sum_congr rfl fun p _ => weight_product p
    _ ≤ _ := pow_le_pow_left₀ (sum_nonneg fun z _ => pos z) (cost_sum r U V W hw) r

def blank (r : ℕ) : Pattern r := fun _ => (none,none)

theorem nonblank (p : Pattern r) (h : p ≠ blank r) :
    0 < copies p ∨ 0 < singles p + crosses p := by
  obtain ⟨i,w⟩ := Function.ne_iff.mp h
  have s (z : single p i) : 0 < singles p :=
    card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ i,z⟩⟩
  rcases e : p i with ⟨_|x,_|y⟩
  · exact (w e).elim
  · right
    have := s (by simp [single,e])
    omega
  · right
    have := s (by simp [single,e])
    omega
  by_cases eq : x = y
  · subst x
    exact Or.inl (card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ i,⟨y,e⟩⟩⟩)
  have a : 0 < crosses p :=
    card_pos.mpr ⟨i,mem_filter.mpr ⟨mem_univ i,⟨x,y,eq,e⟩⟩⟩
  omega

theorem magnify (D U V W : ℝ) (p : Pattern r) :
    weight U (D*V) (D*W) p = D^(singles p + crosses p)*weight U V W p := by
  rw [weight,weight,pow_add,mul_pow,mul_pow]
  ring

end
end Ulam.Moment
