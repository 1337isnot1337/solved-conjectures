import Conjectures.PCFFlexTrial
import Conjectures.PCFBlockDefs

/-! Conditions on the first colors and schedule for a specified test
and the disjoint blocks it meets. -/

namespace PCF
open Finset Real
noncomputable section

variable {V C : Type} [DecidableEq V] [DecidableEq C] {R : ℕ}

structure Fine (N : V → Finset V) (A : V → Finset C) (I : Finset V) (B : V → Finset V)
    (f : V → Option C) (σ : V → Fin R) (Q : ℕ) (a α ε : ℝ) (T : Finset V) : Prop where
  test : Scheduled f σ T T.card (ε^2)
  inside : ∀ x ∈ T, Initial N A f σ Q a α ε x
  outside : Scheduled f σ (T \ I.biUnion B) T.card (ε^2)
  covered : Scheduled f σ (T ∩ I.biUnion B) T.card (ε^2)
  first : ((proposers f T).card:ℝ) ≤ 2*α*T.card
  singles : α/4*T.card ≤ ((PCF.singles f T).card:ℝ)
  group : ∀ j ∈ I, (T ∩ B j).Nonempty → Scheduled f σ (B j) Q (ε^2) ∧
    ((proposers f (B j)).card:ℝ) ≤ 4*α*Q ∧ ∀ x ∈ B j, Initial N A f σ Q a α ε x

namespace Fine

def selected (I : Finset V) (B : V → Finset V) (T : Finset V) :=
  I.filter fun j => (T ∩ B j).Nonempty

theorem selected_card {N : V → Finset V} {A : V → Finset C} {I : Finset V}
    {B : V → Finset V} {Q : ℕ} {a : ℝ} (h : Blocks N A Q a I B) (T : Finset V) :
    (selected I B T).card ≤ T.card := by
  classical
  let J := selected I B T
  by_cases hJ : J.Nonempty
  case neg => exact le_trans (le_of_eq (card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hJ))) (Nat.zero_le _)
  have : Nonempty V := ⟨hJ.choose⟩
  have witness : ∀ i ∈ J, ∃ x, x ∈ T ∧ x ∈ B i := by
    intro i hi
    obtain ⟨x,hx⟩ := (mem_filter.mp hi).2
    exact ⟨x,mem_inter.mp hx⟩
  choose! x hx using witness
  refine card_le_card_of_injOn x (fun i hi => (hx i hi).1) ?_
  intro i hi j hj e
  by_contra ne
  exact disjoint_left.mp (h.disjoint i (mem_filter.mp hi).1 j (mem_filter.mp hj).1 ne)
    (hx i hi).2 (e.symm ▸ (hx j hj).2)

end Fine
end
end PCF
