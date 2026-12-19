import Conjectures.PostageRoles

namespace Postage.Signed
open Finset
noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] {h : ℕ}
  {a : Fin h ↪ T} {o : Fin h} {v w : T} {A B : Finset T}

variable {P : Pair T} {t : Slot T} {r : Cell h T}

variable {i j : Cell h T}

def gap (P : Pair T) (a : Fin h ↪ T) (A : Finset T) :=
  P.pivot (A \ labels a)

def tagRow (P : Pair T) (o : Fin h) (a : Fin h ↪ T) (v : T) : Cell h T :=
  if P.both (labels a) ∧ v = P.l then low o else prime o

def posRow (P : Pair T) (o : Fin h) (A : Finset T) (v : T) :=
  if v = P.pivot A then low o else side o A v

def auxRow (P : Pair T) (o : Fin h) (a : Fin h ↪ T) (A : Finset T) (v : T) :=
  if A = labels a then posRow P o A v
  else side o A (if v = P.pivot A then gap P a A else v)

def aim (P : Pair T) (o : Fin h) (a : Fin h ↪ T) (i : Cell h T) : Cell h T :=
  match kind P a i with
  | .tag => tagRow P o a (a i.1)
  | .assist A => auxRow P o a A (a i.1)
  | .plain => prime o

def gone (P : Pair T) (a : Fin h ↪ T) (j : Cell h T) :=
  match kind P a j with
  | .tag => P.both (labels a)
  | .assist A => A = labels a
  | .plain => False

instance (P : Pair T) (a : Fin h ↪ T) (j : Cell h T) : Decidable (gone P a j) := by
  unfold gone
  cases kind P a j <;> dsimp <;> infer_instance

def buried (P : Pair T) (o : Fin h) (a : Fin h ↪ T) (r : Cell h T) :=
  ∃ j, gone P a j ∧ aim P o a j = r

instance (P : Pair T) (o : Fin h) (a : Fin h ↪ T) (r : Cell h T) :
    Decidable (buried P o a r) := by
  unfold buried
  infer_instance

omit [Fintype T] in
theorem gap_ok (P : Pair T) (hA : P.usable h A) (ha : A ≠ labels a) :
    gap P a A ∈ A ∧ gap P a A ∉ labels a := by
  obtain ⟨w,hw,hw'⟩ := Pair.missing hA ha
  exact mem_sdiff.mp (P.pivot_mem (mem_sdiff.mpr ⟨hw,hw'⟩))

omit [Fintype T] in
theorem posRow_inj (P : Pair T) (o : Fin h) (A : Finset T) :
    Function.Injective (posRow P o A) := by
  intro v w h
  unfold posRow at h
  split at h <;> split at h <;> simp_all [low,side]

omit [Fintype T] in
theorem aux_same (hi : kind P a i = .assist A) (hj : kind P a j = .assist B)
    (he : auxRow P o a A (a i.1) = auxRow P o a B (a j.1)) : i = j := by
  have hA := (assist_iff.mp hi).2.1
  have e : A = B := by
    unfold auxRow posRow at he
    split at he <;> split at he <;> simp_all [side,low] <;>
      split at he <;> simp_all <;> split at he <;> simp_all
  subst B
  apply assist_same hi hj
  by_cases ha : A = labels a
  · exact posRow_inj P o A (by simpa [auxRow,ha] using he)
  have hw := (gap_ok P hA ha).2
  have hx := inside a i.1
  have hy := inside a j.1
  simp only [auxRow,ha,ite_false,side,Prod.mk.injEq,Option.some.injEq,true_and] at he
  split at he <;> split at he <;> grind

end
end Postage.Signed
