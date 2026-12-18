import Conjectures.PostageTally

namespace Postage.Place
open Finset
noncomputable section

variable {I J K L : Type} [Fintype I] [Fintype J] [Fintype K] [Fintype L]
  {p q : I → Prop} {r : J → Prop} {b n m : ℕ}


theorem num_and (p : I → Prop) (r : J → Prop) :
    num (fun a : I × J => p a.1 ∧ r a.2) = num p * num r := by
  rw [num_pair,num_sum p,sum_mul]
  apply sum_congr rfl
  intro i _
  by_cases hp : p i
  · simp [hp,bit]
  simp [hp,bit,num,hits]

theorem square_hist (f : I → J) :
    (∑ j, num (fun i => f i = j)^2) = ∑ i, num (fun k => f k = f i) := by
  let P := fun a : I × I => f a.2 = f a.1
  have ht := num_fixed P (fun a => f a.1)
  rw [num_pair] at ht
  refine Eq.trans ?_ ht.symm
  apply sum_congr rfl
  intro j _
  rw [sq,← num_and]
  apply num_congr
  intro a
  exact ⟨fun h => ⟨h.2.trans h.1.symm,h.1⟩,fun h => ⟨h.2,h.1.trans h.2⟩⟩

theorem square_clean (p : I → Prop) (f : I → J) :
    (∑ j, num (fun i => p i ∧ f i = j)^2) ≤ ∑ i, num (fun k => f k = f i) := by
  rw [← square_hist]
  exact sum_le_sum (fun _ _ => Nat.pow_le_pow_left (num_mono (fun _ h => h.2)) _)

end
end Postage.Place
