import Conjectures.EightCyclePruning

namespace EightCycle.Copies
open Finset
noncomputable section

open scoped Classical
open Function
variable {I J F S U V : Type*} {m n k q D B r t : ℕ}


variable [Fintype U] [Nonempty U] {A : Finset V}

def options (R : V → U → Prop) (x : V) := univ.filter (R x)

def agrees (R : V → U → Prop) (A : Finset V) (y : U) := A.filter fun x => R x y

omit [Nonempty U] in
theorem count_options (R : V → U → Prop) (A : Finset V) :
    ∑ x ∈ A, (options R x).card = ∑ y, (agrees R A y).card := by
  simp only [options,agrees,card_filter]
  rw [sum_comm]

theorem common_choice (R : V → U → Prop)
    (h : ∀ x ∈ A, Fintype.card U ≤ B * (options R x).card) :
    ∃ y : U, A.card ≤ B * (agrees R A y).card := by
  obtain ⟨y,_,hy⟩ := univ.exists_max_image (fun z => (agrees R A z).card) univ_nonempty
  refine ⟨y,?_⟩
  apply le_of_mul_le_mul_right _ (Fintype.card_pos (α:=U))
  calc
    _ = ∑ _ ∈ A, Fintype.card U := by simp
    _ ≤ ∑ x ∈ A, B * (options R x).card := sum_le_sum h
    _ = B * ∑ z, (agrees R A z).card := by rw [← mul_sum,count_options]
    _ ≤ B * ∑ _ : U, (agrees R A y).card :=
      Nat.mul_le_mul_left _ (sum_le_sum hy)
    _ = _ := by simp only [sum_const,smul_eq_mul,card_univ];ring

theorem all_choices (R : J → V → U → Prop)
    (h : ∀ j x, x ∈ A → Fintype.card U ≤ B * (options (R j) x).card)
    (T : Finset J) :
    ∃ (u : J → U) (Y : Finset V), Y ⊆ A ∧ (∀ j ∈ T, ∀ x ∈ Y, R j x (u j)) ∧
      A.card ≤ B^T.card * Y.card := by
  induction T using Finset.induction_on with
  | empty => exact ⟨fun _ => Classical.arbitrary _,A,Subset.rfl,by simp,by simp⟩
  | @insert j T hj ih =>
    obtain ⟨u,Y,hy,ha,hb⟩ := ih
    obtain ⟨v,hv⟩ := common_choice (A:=Y) (R j) (fun x hx => h j x (hy hx))
    refine ⟨update u j v,agrees (R j) Y v,(filter_subset _ _).trans hy,?_,?_⟩
    · intro i hi x hx
      obtain ⟨hx,hr⟩ := mem_filter.mp hx
      rcases mem_insert.mp hi with rfl|h'
      · rwa [update_self]
      · rw [update_of_ne (show i ≠ j from fun he => hj (he ▸ h'))]
        exact ha i h' x hx
    · rw [card_insert_of_notMem hj,pow_succ,mul_assoc]
      exact hb.trans (Nat.mul_le_mul_left _ hv)

end
end EightCycle.Copies
