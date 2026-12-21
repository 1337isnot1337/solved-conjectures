import Conjectures.EightCycleVolume

namespace EightCycle
open Finset
noncomputable section

open scoped Classical

variable {α β γ : Type*} {G H : SimpleGraph α}
  {a b c d e f g h i j p q r s t u v w x y z : α}
  {A B C P S T U V X Y Z : Finset α} {m n k l D L K N : ℕ}

variable [Fintype α] {d₀ : ℝ}

/-- Maximize the excess over the requested density among nonempty sets.
The empty set has excess zero, so it cannot improve on the maximum. -/
theorem dense (G : SimpleGraph α) (hn : 0 < Fintype.card α)
    (he : d₀ * Fintype.card α ≤ edges G) :
    ∃ V : Finset α, V.Nonempty ∧ ∀ x ∈ V, d₀ ≤ deg G V x := by
  let f (S : Finset α) := vol G S S - 2*d₀*S.card
  let C := (univ : Finset (Finset α)).filter Finset.Nonempty
  have hu : (univ : Finset α) ∈ C :=
    mem_filter.mpr ⟨mem_univ _,card_pos.mp (by rwa [card_univ])⟩
  obtain ⟨V,hv,hm⟩ := C.exists_max_image f ⟨_,hu⟩
  have h0 : 0 ≤ f V := by
    apply le_trans _ (hm _ hu)
    unfold f
    rw [card_univ]
    unfold edges at he
    linarith
  have ht (S : Finset α) : f S ≤ f V := by
    by_cases h : S.Nonempty
    · exact hm S (mem_filter.mpr ⟨mem_univ _,h⟩)
    rwa [not_nonempty_iff_eq_empty.mp h,show f ∅ = 0 by simp [f,vol]]
  refine ⟨V,(mem_filter.mp hv).2,fun x hx => ?_⟩
  have h := ht (V.erase x)
  unfold f at h
  rw [← size_erase hx] at h
  linarith only [h,vol_delete G hx]

def Best (G : SimpleGraph α) (A B : Finset α) :=
  Disjoint A B ∧ ∀ U V : Finset α, Disjoint U V → U ∪ V = A ∪ B →
    vol G U V ≤ vol G A B

omit [Fintype α] in
theorem Best.swap (h : Best G A B) : Best G B A := by
  refine ⟨h.1.symm,fun U V hd hu => ?_⟩
  rw [vol_swap G B]
  exact h.2 U V hd (hu.trans (union_comm _ _))

theorem max_cut (G : SimpleGraph α) (V : Finset α) :
    ∃ A B, Best G A B ∧ A ∪ B = V ∧ B.card ≤ A.card := by
  let C := (univ : Finset (Finset α × Finset α)).filter fun p =>
    Disjoint p.1 p.2 ∧ p.1 ∪ p.2 = V
  have h0 : (V,∅) ∈ C := by simp [C]
  obtain ⟨⟨A,B⟩,hv,hm⟩ := C.exists_max_image (fun p => vol G p.1 p.2) ⟨_,h0⟩
  obtain ⟨hd,hu⟩ : Disjoint A B ∧ A ∪ B = V := (mem_filter.mp hv).2
  have hb : Best G A B :=
    ⟨hd,fun U W h₁ h₂ => hm (U,W) (mem_filter.mpr ⟨mem_univ _,h₁,h₂.trans hu⟩)⟩
  rcases le_total B.card A.card with h|h
  · exact ⟨A,B,hb,hu,h⟩
  · exact ⟨B,A,hb.swap,(union_comm _ _).trans hu,h⟩

end
end EightCycle
