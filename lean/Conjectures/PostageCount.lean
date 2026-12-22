import Conjectures.PostageSeed

namespace Postage.Place
open Finset
noncomputable section

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  {p q : I → Prop} {r : J → Prop} {b n m : ℕ}

open scoped Classical

def hits (p : I → Prop) := univ.filter p
def num (p : I → Prop) : ℕ := (hits p).card
def bit (p : Prop) : ℕ := if p then 1 else 0

@[simp] theorem mem_hits {i : I} : i ∈ hits p ↔ p i := by simp [hits]

theorem num_sum (p : I → Prop) : num p = ∑ i, bit (p i) := by
  simp [num,hits,bit]

theorem num_card (p : I → Prop) : num p = Fintype.card {i // p i} := by
  simp [num,hits,Fintype.card_subtype]

theorem num_upper (p : I → Prop) : num p ≤ Fintype.card I := card_le_univ _

theorem num_mono (h : ∀ i, p i → q i) : num p ≤ num q :=
  card_le_card (fun i hi => mem_hits.mpr (h i (mem_hits.mp hi)))

theorem num_congr (h : ∀ i, p i ↔ q i) : num p = num q :=
  congrArg _ (funext fun i => propext (h i))

theorem num_pair (p : I × J → Prop) : num p = ∑ i, num (fun j => p (i,j)) := by
  simp only [num_sum,Fintype.sum_prod_type]

theorem num_comm (p : I → J → Prop) :
    ∑ i, num (p i) = ∑ j, num (fun i => p i j) := by
  simp only [num_sum]
  rw [sum_comm]

theorem num_none (h : ∀ i, ¬p i) : num p = 0 := by simp [num,hits,h]

theorem num_eq (p : I → Prop) : num p + num (fun i => ¬p i) = Fintype.card I := by
  rw [num,num,hits,hits,card_filter_add_card_filter_not,card_univ]

theorem num_or (p q : I → Prop) : num (fun i => p i ∨ q i) ≤ num p + num q := by
  rw [num_sum,num_sum,num_sum,← sum_add_distrib]
  apply sum_le_sum
  intro i _
  by_cases hp : p i <;> simp [bit,hp]

theorem num_ex (f : I → J → Prop) :
    num (fun i => ∃ j, f i j) ≤ ∑ j, num (fun i => f i j) := by
  rw [← num_comm f,num_sum]
  apply sum_le_sum
  intro i _
  unfold bit
  split
  · rename_i h
    obtain ⟨j,hj⟩ := h
    exact card_pos.mpr ⟨j,mem_hits.mpr hj⟩
  exact Nat.zero_le _

theorem sum_max {f : I → ℕ} (hf : ∀ i, f i ≤ b) : ∑ i, f i ≤ Fintype.card I*b := by
  simpa using sum_le_sum (s:=univ) (fun i _ => hf i)

theorem num_one (hp : ∀ i, p i → ∀ j, p j → i = j) : num p ≤ 1 := by
  apply card_le_one.mpr
  exact fun i hi j hj => hp i (mem_hits.mp hi) j (mem_hits.mp hj)

end
end Postage.Place
