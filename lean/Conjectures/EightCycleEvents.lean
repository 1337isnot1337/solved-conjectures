import Conjectures.EightCycleVolume
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Choose.Bounds

namespace EightCycle.Shifts
open Finset
noncomputable section

open scoped Classical
open Function
variable {C K F X Y U V M : Type*} {b n m k l D R L p q r t : ℕ}

def event [Fintype X] (P : X → Prop) := univ.filter P

@[simp] theorem mem_event [Fintype X] {P : X → Prop} {x : X} : x ∈ event P ↔ P x := by
  simp [event]

theorem event_prod [Fintype X] [Fintype Y] (P : X → Y → Prop) :
    (event fun e : X × Y => P e.1 e.2).card = ∑ x, (event (P x)).card := by
  simp only [event,card_filter,Fintype.sum_prod_type]

theorem event_cases [Fintype X] {P : X → Prop} {A : Finset X} (h : ∀ x, P x → x ∈ A) :
    (event P).card ≤ A.card :=
  card_le_card fun x hx => h x (mem_event.mp hx)

theorem union_bound [Fintype X] {P : X → Prop} (A : Finset Y)
    (bad : Y → X → Prop) (h : ∀ x, P x → ∃ y ∈ A, bad y x)
    (hv : ∀ y ∈ A, L * (event (bad y)).card ≤ n) :
    L * (event P).card ≤ A.card * n := by
  have ht : (event P).card ≤ (A.biUnion fun y => event (bad y)).card := by
    refine event_cases fun x hx => ?_
    obtain ⟨y,hy,he⟩ := h x hx
    exact mem_biUnion.mpr ⟨y,hy,mem_event.mpr he⟩
  calc
    _ ≤ L * ∑ y ∈ A, (event (bad y)).card := Nat.mul_le_mul_left _ (ht.trans card_biUnion_le)
    _ ≤ _ := by rw [mul_sum];simpa only [sum_const,smul_eq_mul] using sum_le_sum hv

theorem avoid [Fintype X] {P Q : X → Prop}
    (hP : 2*(event P).card ≤ Fintype.card X)
    (hQ : 2*(event Q).card < Fintype.card X) : ∃ x, ¬P x ∧ ¬Q x := by
  by_contra! h
  have hu : (univ : Finset X) ⊆ event P ∪ event Q := by
    intro x _
    by_cases hp : P x
    · exact mem_union_left _ (mem_event.mpr hp)
    · exact mem_union_right _ (mem_event.mpr (h x hp))
  have ht := (card_le_card hu).trans (card_union_le _ _)
  rw [card_univ] at ht
  omega

def conflicts (a b : C × C) :=
  a.1 = b.1 ∨ a.1 = b.2 ∨ a.2 = b.1 ∨ a.2 = b.2

def Matching (S : Finset (C × C)) :=
  (∀ a ∈ S, a.1 ≠ a.2) ∧ ∀ a ∈ S, ∀ b ∈ S, conflicts a b → a = b

theorem Matching.sub {S T : Finset (C × C)} (h : Matching S) (h' : T ⊆ S) : Matching T :=
  ⟨fun _ ht => h.1 _ (h' ht), fun _ ht _ hu => h.2 _ (h' ht) _ (h' hu)⟩

end
end EightCycle.Shifts
