import Conjectures.PCFBlockDefs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Summing missing degrees over a neighborhood includes the
diagonal. Bounding it by Q costs one more a²Q². -/

namespace PCF
open Finset
noncomputable section

variable {V C : Type} [DecidableEq V] [DecidableEq C]

variable {N : V → Finset V} {A : V → Finset C} {Q : ℕ} {a : ℝ} {x y z : V}

theorem count_missing (N : V → Finset V) (x : V) :
    ∑ y ∈ N x, ((N x \ N y).card:ℝ) ≤ ((gaps N x).card:ℝ) + (N x).card := by
  let L := ((N x) ×ˢ (N x)).filter (fun p => p.2 ∉ N p.1)
  have sub : L ⊆ gaps N x ∪ (N x).diag := by
    intro p hp
    obtain ⟨hs,hn⟩ := mem_filter.mp hp
    obtain ⟨hy,hz⟩ := mem_product.mp hs
    by_cases h : p.1 = p.2
    · exact mem_union_right _ (mem_diag.mpr ⟨hy,h⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_offDiag.mpr ⟨hy,hz,h⟩,hn⟩)
  have eq : ∑ y ∈ N x, (N x \ N y).card = L.card := by
    unfold L
    rw [card_filter,sum_product]
    apply sum_congr rfl
    intro y _
    rw [show N x \ N y = (N x).filter (fun z => z ∉ N y) by ext; simp,card_filter]
  have lim := (card_le_card sub).trans (card_union_le _ _)
  rw [diag_card,← eq] at lim
  exact_mod_cast lim

theorem Rigid.charges (h : Rigid N A Q a x) (hd : (N x).card ≤ Q)
    (big : 1 ≤ a^2*Q) :
    ∑ y ∈ N x, (((N x \ N y).card:ℝ) + ((A y \ A x).card:ℝ)) ≤
      (13/4)*a^2*(Q:ℝ)^2 := by
  rw [sum_add_distrib]
  have hp := h.lists
  unfold deficit at hp
  have he : ((N x).card:ℝ) ≤ Q := by exact_mod_cast hd
  linarith only [he,h.missing,hp,count_missing N x,mul_le_mul_of_nonneg_right big (Nat.cast_nonneg Q)]

end
end PCF
