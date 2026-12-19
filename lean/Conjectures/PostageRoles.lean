import Conjectures.PostagePair

namespace Postage.Signed
open Finset
noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] {h : ℕ}
  {a : Fin h ↪ T} {o : Fin h} {v w : T} {A B : Finset T}

variable {P : Pair T} {t : Slot T} {r : Cell h T}

inductive Duty (T : Type)
  | plain
  | tag
  | assist (A : Finset T)
  deriving DecidableEq

def duty (P : Pair T) (h : ℕ) (v : T) : Slot T → Duty T
  | none => if P.special v then .tag else .plain
  | some (some (A,none)) => if P.usable h A ∧ v ∈ A then .assist A else .plain
  | _ => .plain

omit [Fintype T] in
theorem tag_iff : duty P h v t = .tag ↔ t = none ∧ P.special v := by
  rcases t with _|(_|⟨C,_|w⟩) <;> simp [duty]
  split <;> simp_all

omit [Fintype T] in
theorem assist_iff :
    duty P h v t = .assist A ↔ t = aux A ∧ P.usable h A ∧ v ∈ A := by
  rcases t with _|(_|⟨C,_|w⟩) <;> simp [duty,aux] <;> split <;> simp_all <;> rintro rfl <;> assumption

def key (a : Fin h ↪ T) (j : Cell h T) : Keys T := (a j.1,j.2)

omit [Fintype T] [DecidableEq T] in
theorem key_inj (a : Fin h ↪ T) : Function.Injective (key a) := by
  rintro ⟨i,t⟩ ⟨j,u⟩ h
  exact Prod.ext (a.injective (Prod.mk.inj h).1) (Prod.mk.inj h).2

def kind (P : Pair T) (a : Fin h ↪ T) (j : Cell h T) := duty P h (a j.1) j.2

omit [Fintype T] in
theorem tag_same {i j : Cell h T}
    (hi : kind P a i = .tag) (hj : kind P a j = .tag)
    (hv : a i.1 = a j.1) : i = j :=
  Prod.ext (a.injective hv) ((tag_iff.mp hi).1.trans (tag_iff.mp hj).1.symm)

omit [Fintype T] in
theorem assist_same {i j : Cell h T}
    (hi : kind P a i = .assist A) (hj : kind P a j = .assist A)
    (hv : a i.1 = a j.1) : i = j :=
  Prod.ext (a.injective hv) ((assist_iff.mp hi).1.trans (assist_iff.mp hj).1.symm)

omit [Fintype T] in
theorem solo {i j : Cell h T} (hi : kind P a i = .tag) (hj : kind P a j = .tag)
    (ha : ¬P.both (labels a)) : i = j := by
  apply tag_same hi hj
  have hu := inside a i.1
  have hv := inside a j.1
  rcases (tag_iff.mp hi).2 with h|h <;> rcases (tag_iff.mp hj).2 with k|k
  · exact h.trans k.symm
  · exact (ha ⟨h ▸ hu,k ▸ hv⟩).elim
  · exact (ha ⟨k ▸ hv,h ▸ hu⟩).elim
  exact h.trans k.symm

end
end Postage.Signed
