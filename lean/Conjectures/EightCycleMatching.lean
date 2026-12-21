import Conjectures.EightCycleReplace

namespace EightCycle.Shifts
open Finset
noncomputable section

open scoped Classical
open Function
variable {C K F X Y U V M : Type*} {b n m k l D R L p q r t : ℕ}

variable [Fintype C] [Fintype X] [DecidableEq C] [Nonempty X]

theorem matching_bound {E : X × X → Prop} (he : p * #(event E) ≤ 2 * (Fintype.card X)^2)
    {S : Finset (C × C)} (hm : Matching S) :
    p^S.card * #(event (constraints E S)) ≤ 2^S.card * Fintype.card (C → X) := by
  induction S using Finset.induction_on with
  | empty => simpa using card_le_univ (event (constraints E (∅ : Finset (C × C))))
  | @insert a S ha ih =>
    have hb := change_pair E ha hm
    have ht := ih (hm.sub (subset_insert _ _))
    rw [card_insert_of_notMem ha,pow_succ,pow_succ]
    apply le_of_mul_le_mul_right _ (show 0 < (Fintype.card X)^2 by positivity)
    calc
      _ = p^S.card * p * (#(event (constraints E (insert a S))) * (Fintype.card X)^2) := by ring
      _ ≤ p^S.card * p * (#(event (constraints E S)) * #(event E)) :=
        Nat.mul_le_mul_left _ hb
      _ = p^S.card * #(event (constraints E S)) * (p * #(event E)) := by ring
      _ ≤ 2^S.card * Fintype.card (C → X) * (2*(Fintype.card X)^2) := Nat.mul_le_mul ht he
      _ = _ := by ring

def repeats (a : C × C) (f : C → X) := a.1 ≠ a.2 ∧ f a.1 = f a.2

omit [Nonempty X] in
theorem repeat_bound (a : C × C) :
    Fintype.card X * #(event (repeats (X:=X) a)) ≤ Fintype.card (C → X) := by
  let g : X × (C → X) → C → X := fun w => update w.2 a.2 w.1
  have hg : Set.InjOn g (↑((univ : Finset X) ×ˢ event (repeats (X:=X) a)) : Set _) := by
    rintro ⟨x,f⟩ hx ⟨y,f'⟩ hy he
    obtain ⟨hne,hf⟩ := mem_event.mp (mem_product.mp hx).2
    obtain ⟨_,hf'⟩ := mem_event.mp (mem_product.mp hy).2
    change update f a.2 x = update f' a.2 y at he
    have h1 := congrFun he a.1
    simp only [update_of_ne hne] at h1
    apply Prod.ext
    · simpa only [update_self] using congrFun he a.2
    · funext i
      by_cases hi : i = a.2
      · subst i
        exact hf.symm.trans (h1.trans hf')
      · simpa only [update_of_ne hi] using congrFun he i
  simpa only [card_product,card_univ] using card_le_card_of_injOn g (fun _ _ => mem_univ _) hg

end
end EightCycle.Shifts
