import Conjectures.PostageCount

namespace Postage.Place
open Finset
noncomputable section

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  {p q : I → Prop} {r : J → Prop} {b n m : ℕ}

open scoped Classical

theorem num_inj (f : I → J) (hf : ∀ i, p i → r (f i))
    (hi : ∀ i, p i → ∀ j, p j → f i = f j → i = j) : num p ≤ num r := by
  rw [num_card,num_card]
  apply Fintype.card_le_of_injective (fun i : {i // p i} => (⟨f i.val,hf i.val i.property⟩ :
    {j // r j}))
  exact fun i j h => Subtype.ext (hi i.val i.property j.val j.property (congrArg Subtype.val h))

theorem num_inj_card (f : I → J)
    (hi : ∀ i, p i → ∀ j, p j → f i = f j → i = j) : num p ≤ Fintype.card J :=
  (num_inj (r:=fun _ => True) f (fun _ _ => True.intro) hi).trans (num_upper _)

theorem num_fixed (p : I → Prop) (f : I → J) :
    num p = ∑ j, num (fun i => p i ∧ f i = j) := by
  rw [← num_comm (fun i j => p i ∧ f i = j),num_sum]
  apply sum_congr rfl
  intro i _
  by_cases hi : p i <;> simp [num_sum,bit,hi]

theorem num_on (f : I → ℕ) (p : I → Prop) (b : ℕ)
    (h₁ : ∀ i, f i ≤ b) (h₂ : ∀ i, ¬p i → f i = 0) :
    ∑ i, f i ≤ num p * b := by
  rw [num_sum,sum_mul]
  apply sum_le_sum
  intro i _
  by_cases hp : p i
  · simpa [bit,hp] using h₁ i
  simp [bit,hp,h₂ i hp]

omit [Fintype J] in
theorem num_union (s : Finset J) (f : I → J → Prop)
    (h : ∀ i, p i → ∃ j ∈ s, f i j) :
    num p ≤ ∑ j ∈ s, num (fun i => f i j) := by
  simp only [num_sum]
  rw [sum_comm (s:=s)]
  apply sum_le_sum
  intro i _
  by_cases hi : p i
  · obtain ⟨j,hj,hf⟩ := h i hi
    have hh := single_le_sum (f:=fun j => bit (f i j)) (fun _ _ => Nat.zero_le _) hj
    simpa only [bit,hi,hf,ite_true] using hh
  simp [bit,hi]

omit [Fintype J] in
theorem union_cost (s : Finset J) (f : I → J → Prop)
    (h : ∀ i, p i → ∃ j ∈ s, f i j)
    (hc : ∀ j ∈ s, n * num (fun i => f i j) ≤ b) : n*num p ≤ s.card*b := by
  refine (Nat.mul_le_mul_left n (num_union s f h)).trans ?_
  rw [mul_sum]
  simpa using sum_le_sum hc

theorem reindex (p : I → Prop) (g : I → J → Prop)
    (f : I × J → I × J) (hf : Function.Bijective f)
    (he : ∀ i j, p (f (i,j)).1 ↔ g i j) :
    num p * Fintype.card J = ∑ i, num (g i) := by
  have hh := Equiv.sum_comp (Equiv.ofBijective f hf) (fun z : I × J => bit (p z.1))
  simp only [Fintype.sum_prod_type,Equiv.ofBijective_apply,he] at hh
  simp only [num_sum]
  rw [hh]
  simp [mul_sum,mul_comm]

end
end Postage.Place
