import Conjectures.PostageGuard
import Conjectures.PostageGeneric
import Mathlib.Logic.Equiv.Fintype

namespace Postage.Signed
open Finset
noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] {h : ℕ}
  {a : Fin h ↪ T} {o : Fin h} {v w : T} {A B : Finset T}

structure Pair (T : Type) where
  l : T
  r : T
  ne : l ≠ r

variable {P : Pair T}

abbrev Slot (T : Type) := Option (Option (Finset T × Option T))
abbrev Cell (h : ℕ) (T : Type) := Fin h × Slot T
abbrev Keys (T : Type) := T × Slot T
abbrev Data (h : ℕ) (T : Type) := Keys T × Cell h T → ℤ

def aux (A : Finset T) : Slot T := some (some (A,none))
def low (o : Fin h) : Cell h T := (o,none)
def prime (o : Fin h) : Cell h T := (o,some none)
def side (o : Fin h) (A : Finset T) (v : T) : Cell h T :=
  (o,some (some (A,some v)))
def labels (a : Fin h ↪ T) := univ.image a

omit [Fintype T] in
@[simp] theorem mem_labels : v ∈ labels a ↔ ∃ i, a i = v := by simp [labels]

omit [Fintype T] in
theorem inside (a : Fin h ↪ T) (i : Fin h) : a i ∈ labels a :=
  mem_labels.mpr ⟨i,rfl⟩

omit [Fintype T] in
@[simp] theorem size_labels (a : Fin h ↪ T) : (labels a).card = h := by
  rw [labels,card_image_of_injective _ a.injective,card_univ,Fintype.card_fin]

def Pair.both (P : Pair T) (A : Finset T) := P.l ∈ A ∧ P.r ∈ A
def Pair.usable (P : Pair T) (h : ℕ) (A : Finset T) := A.card = h ∧ ¬ P.both A
def Pair.special (P : Pair T) (v : T) := v = P.l ∨ v = P.r

instance (P : Pair T) (A : Finset T) : Decidable (P.both A) := by
  unfold Pair.both
  infer_instance

instance (P : Pair T) (A : Finset T) (h : ℕ) : Decidable (P.usable h A) := by
  unfold Pair.usable
  infer_instance

instance (P : Pair T) (v : T) : Decidable (P.special v) := by
  unfold Pair.special
  infer_instance

def Pair.pivot (P : Pair T) (A : Finset T) : T :=
  if h : A.Nonempty then h.choose else P.l

omit [Fintype T] [DecidableEq T] in
theorem Pair.pivot_mem (P : Pair T) (hv : v ∈ A) : P.pivot A ∈ A := by
  have hn : A.Nonempty := ⟨v,hv⟩
  simpa [pivot,hn] using hn.choose_spec

omit [Fintype T] in
theorem Pair.missing (hA : P.usable h A) (ha : A ≠ labels a) : ∃ v ∈ A, v ∉ labels a := by
  by_contra! h
  exact ha (eq_of_subset_of_card_le (fun i hi => h i hi) (by rw [size_labels,hA.1]))

end
end Postage.Signed
