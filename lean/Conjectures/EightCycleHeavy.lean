import Conjectures.EightCycleTrim

namespace EightCycle
open Finset
noncomputable section

open scoped Classical

variable {α β γ : Type*} {G H : SimpleGraph α}
  {a b c d e f g h i j p q r s t u v w x y z : α}
  {A B C P S T U V X Y Z : Finset α} {m n k l D L K N : ℕ}
variable {d₀ N₀ δ ℓ : ℝ}

def heavy (G : SimpleGraph α) (A B : Finset α) (w : α) (ℓ : ℝ) :=
  (A.erase w).filter fun u => ℓ ≤ deg G B u

theorem at_hub (G : SimpleGraph α) (w : α) (ha : d₀ ≤ deg G A b) :
    d₀ - 1 ≤ deg G (A.erase w) b := by
  have h : (nbr G A b).erase w ⊆ nbr G (A.erase w) b := by
    intro x hx
    obtain ⟨he,hx⟩ := mem_erase.mp hx
    exact mem_nbr.mpr ⟨mem_erase.mpr ⟨he,(mem_nbr.mp hx).1⟩,(mem_nbr.mp hx).2⟩
  have hv : ((nbr G A b).card : ℝ) ≤ ((nbr G (A.erase w) b).card : ℝ) + 1 := by
    have ht := size_mono h
    by_cases hb : w ∈ nbr G A b
    · linarith only [ht,size_erase hb]
    · rw [erase_eq_of_notMem hb] at ht
      linarith only [ht]
  unfold deg at *
  linarith only [ha,hv]

theorem mass [Fintype α] (w : α) (hl : 0 ≤ ℓ)
    (hr : ∀ b ∈ B, d₀ ≤ deg G A b) :
    (B.card : ℝ) * (d₀-1) ≤ vol G (heavy G A B w ℓ) B + Fintype.card α * ℓ := by
  have ht : (B.card : ℝ) * (d₀-1) ≤ vol G (A.erase w) B := by
    rw [vol_swap]
    simpa only [vol,sum_const,nsmul_eq_mul] using
      (sum_le_sum (s:=B) fun b hb => at_hub G w (hr b hb))
  apply ht.trans
  unfold vol heavy
  rw [← sum_filter_add_sum_filter_not (A.erase w) (fun u => ℓ ≤ deg G B u) (deg G B)]
  refine add_le_add le_rfl ?_
  let C := (A.erase w).filter fun u => ¬ℓ ≤ deg G B u
  calc
    _ ≤ ∑ _ ∈ C, ℓ := sum_le_sum fun _ h => (lt_of_not_ge (mem_filter.mp h).2).le
    _ = (C.card : ℝ) * ℓ := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (size_bound C) hl

end
end EightCycle
