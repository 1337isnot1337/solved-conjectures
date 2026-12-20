import Conjectures.YanPengPlaceDefs
import Conjectures.YanPengCorePair
import Conjectures.YanPengBalanceDefs

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t n m q : ℕ} {G P : Graph V} {U W e : Finset V}
  {F : Graph (Fin t)} {a b : Fin t} {x y : V} {c : V → Fin q}

namespace Place

def slots (a b : Fin t) := ((univ : Finset (Fin t)).erase a).erase b

theorem mem_slots {i : Fin t} : i ∈ slots a b ↔ i ≠ a ∧ i ≠ b := by
  simp [slots,and_comm]

theorem slots_card (ne : a ≠ b) : (slots a b).card = t-2 := by
  simp [slots,card_erase_of_mem,Ne.symm ne,Nat.sub_sub]

def fixed (a : Fin t) (x y : V) (i : Fin t) := if i = a then x else y

abbrev Box (V : Type) (a b : Fin t) (m : ℕ) := slots a b × Fin m → V

structure Allowed (r n : ℕ) (G : Graph V) (W e : Finset V) (c : V → Fin q)
    (x y : V) (A : Box V a b m) : Prop where
  injective : Function.Injective A
  unique : ∀ i j, c (A i) = c (A j) → i.1 = j.1
  inside : ∀ i, A i ∈ W
  avoid : ∀ i, A i ∉ e
  color : ∀ i, c (A i) ≠ c y
  left : ∀ i, Strong r t n G x (A i)
  right : ∀ i, Strong r t n G y (A i)

variable {A : Box V a b m}

def place (A : Box V a b m) (x y : V) (ω : Draw (slots a b) m) :=
  sample A (fixed a x y) ω

omit [DecidableEq V] in
theorem place_a (ω : Draw (slots a b) m) : place A x y ω a = x := by
  simp [place,sample,mem_slots,fixed]

omit [DecidableEq V] in
theorem place_b (ne : a ≠ b) (ω : Draw (slots a b) m) : place A x y ω b = y := by
  simp [place,sample,mem_slots,fixed,Ne.symm ne]

omit [DecidableEq V] in
theorem place_slot (ω : Draw (slots a b) m) {i : Fin t} (hi : i ∈ slots a b) :
    place A x y ω i = A (ω.1 ⟨i,hi⟩,ω.2 ⟨i,hi⟩) := sample_mem ω hi

theorem cases_slot (i a b : Fin t) : i = a ∨ i = b ∨ i ∈ slots a b := by
  by_cases h : i = a <;> by_cases g : i = b <;> simp [h,g,mem_slots]

end Place

end
end YanPengSparsePerfection.Turan
