import Conjectures.PCFFirstDefs

/-! A core uses the neighborhood and list of its center x. The
final block can include vertices outside the core. Its reference
list is always A x, whether or not x belongs to the block. -/

namespace PCF
open Finset
noncomputable section

variable {V C : Type} [DecidableEq V] [DecidableEq C]

def core (N : V → Finset V) (A : V → Finset C) (Q : ℕ) (a : ℝ) (x : V) : Finset V := by
  classical
  exact (N x).filter fun y =>
    (1-2*a)*Q ≤ ((N y ∩ N x).card:ℝ) ∧ ((A y \ A x).card:ℝ) ≤ a*Q

structure BlockAt (N : V → Finset V) (A : V → Finset C) (Q : ℕ) (a : ℝ)
    (x : V) (S : Finset V) : Prop where
  size : (S.card:ℝ) ≤ (1+7*a)*Q
  lists : ∀ z ∈ S, ((A z \ A x).card:ℝ) ≤ 2*a*Q
  inside : ∀ z ∈ S, (1-8*a)*Q ≤ ((N z ∩ S).card:ℝ)
  outside : ∀ z ∈ S, ((N z \ S).card:ℝ) ≤ 8*a*Q
  missing : ∀ z ∈ S, ((S \ N z).card:ℝ) ≤ 15*a*Q

structure Blocks (N : V → Finset V) (A : V → Finset C) (Q : ℕ) (a : ℝ)
    (I : Finset V) (B : V → Finset V) : Prop where
  block : ∀ x ∈ I, BlockAt N A Q a x (B x)
  disjoint : ∀ x ∈ I, ∀ y ∈ I, x ≠ y → Disjoint (B x) (B y)
  cover : ∀ z, Rigid N A Q a z → ∃ x ∈ I, z ∈ B x

variable {N : V → Finset V} {A : V → Finset C} {Q : ℕ} {a : ℝ} {x y z : V}

theorem mem_core : y ∈ core N A Q a x ↔ y ∈ N x ∧
    (1-2*a)*Q ≤ ((N y ∩ N x).card:ℝ) ∧ ((A y \ A x).card:ℝ) ≤ a*Q := by
  classical
  simp only [core,mem_filter]

theorem core_subset : core N A Q a x ⊆ N x := fun _ h => (mem_core.mp h).1

theorem sdiff_size (S T : Finset V) :
    ((S \ T).card:ℝ) + (S ∩ T).card = S.card := by
  exact_mod_cast (show (S \ T).card + (S ∩ T).card = S.card by
    rw [card_sdiff, inter_comm T S]
    exact Nat.sub_add_cancel (card_le_card inter_subset_left))

theorem meet_size (X Y Z : Finset V) :
    ((X ∩ Y).card:ℝ) + (Y ∩ Z).card ≤ (X ∩ Z).card + (Y.card:ℝ) := by
  have hu : (X ∩ Y) ∪ (Y ∩ Z) ⊆ Y := union_subset inter_subset_right inter_subset_left
  have hi : (X ∩ Y) ∩ (Y ∩ Z) ⊆ X ∩ Z := by
    intro z hz
    simp only [mem_inter] at hz ⊢
    exact ⟨hz.1.1,hz.2.2⟩
  have eq := card_inter_add_card_union (X ∩ Y) (Y ∩ Z)
  exact_mod_cast eq.symm.le.trans (Nat.add_le_add (card_le_card hi) (card_le_card hu))

end
end PCF
