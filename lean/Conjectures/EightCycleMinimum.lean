import Conjectures.EightCycleDense

namespace EightCycle
open Finset
noncomputable section

open scoped Classical

variable {α β γ : Type*} {G H : SimpleGraph α}
  {a b c d e f g h i j p q r s t u v w x y z : α}
  {A B C P S T U V X Y Z : Finset α} {m n k l D L K N : ℕ}

variable {d₀ : ℝ}

theorem Best.balance (h : Best G A B) (hx : x ∈ A) : deg G A x ≤ deg G B x := by
  have h' : x ∉ B := disjoint_left.mp h.1 hx
  have he : Disjoint (A.erase x) (insert x B) := by
    refine disjoint_left.mpr fun y hy he => ?_
    obtain ⟨hne,hya⟩ := mem_erase.mp hy
    exact (mem_insert.mp he).elim hne (disjoint_left.mp h.1 hya)
  have hu : A.erase x ∪ insert x B = A ∪ B := by
    ext y
    by_cases ht : y=x <;> simp [ht,hx]
  have hm := h.2 _ _ he hu
  rw [vol_swap,vol_insert G h',deg_self,vol_swap G B] at hm
  linarith only [hm,vol_erase G hx B]

theorem Best.minimum (h : Best G A B) (hv : ∀ x ∈ A ∪ B, 2*d₀ ≤ deg G (A ∪ B) x)
    (hx : x ∈ A) : d₀ ≤ deg G B x := by
  have he := hv x (mem_union_left _ hx)
  rw [deg_union G h.1] at he
  linarith only [he,h.balance hx]

structure Sides (G : SimpleGraph α) (A B : Finset α) (d₀ : ℝ) : Prop where
  sep : Disjoint A B
  live : A.Nonempty
  big : B.card ≤ A.card
  left : ∀ x ∈ A, d₀ ≤ deg G B x
  right : ∀ x ∈ B, d₀ ≤ deg G A x

theorem sides [Fintype α] (G : SimpleGraph α) (hn : 0 < Fintype.card α)
    (he : 2*d₀ * Fintype.card α ≤ edges G) : ∃ A B, Sides G A B d₀ := by
  obtain ⟨V,hv,hd⟩ := dense G hn he
  obtain ⟨A,B,h,rfl,hb⟩ := max_cut G V
  have ha : A.Nonempty := by
    apply card_pos.mp
    have ht := card_pos.mpr hv
    rw [card_union_of_disjoint h.1] at ht
    omega
  refine ⟨A,B,h.1,ha,hb,fun _ hx => h.minimum hd hx,fun _ hx => h.swap.minimum ?_ hx⟩
  rwa [union_comm]

end
end EightCycle
