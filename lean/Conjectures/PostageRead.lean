import Conjectures.PostageFree

namespace Postage.Signed
open Finset
noncomputable section

variable {T : Type} [Fintype T] [DecidableEq T] {h : ℕ}
  {a : Fin h ↪ T} {o : Fin h} {v w : T} {A B : Finset T}

variable {P : Pair T} {t : Slot T} {r : Cell h T}

variable {i j : Cell h T}

variable {f : Data h T} {σ : Equiv.Perm (Cell h T)}

variable {n p H D : ℕ} {ℓ : Fin n → ℤ}

abbrev Digit (T : Type) (n : ℕ) := Slot T → Fin n
abbrev Word (h : ℕ) (T : Type) (n : ℕ) := Fin h → Digit T n

def digit (x : Word h T n) (j : Cell h T) := x j.1 j.2

def orient (P : Pair T) (v : T) (b : ℤ) : ℤ := if v = P.l then b else -b

def help (P : Pair T) (o : Fin h) (A : Finset T) (v : T) (r : Cell h T) : ℤ :=
  if v = P.pivot A then dot (low o) r + stripe P o A r else dot (side o A v) r

def read (P : Pair T) (o : Fin h) (f : Data h T) (ℓ : Fin n → ℤ)
    (v : T) (t : Slot T) (k : Fin n) (r : Cell h T) : ℤ :=
  match duty P h v t with
  | .plain => f ((v,t),r) * k.val
  | .tag => dot (low o) r * orient P v (ℓ k) + dot (prime o) r * orient P v k.val
  | .assist A => help P o A v r * k.val

def signal (P : Pair T) (o : Fin h) (f : Data h T) (ℓ : Fin n → ℤ)
    (a : Fin h ↪ T) (x : Word h T n) (r i : Cell h T) :=
  read P o f ℓ (a i.1) i.2 (digit x i) r

def showDigit (P : Pair T) (a : Fin h ↪ T) (x : Word h T n) (i : Cell h T) : ℤ :=
  if gone P a i then 0
  else if kind P a i = .tag then orient P (a i.1) (digit x i).val else (digit x i).val

omit [Fintype T] in
theorem uncover {x y : Word h T n} (hi : ¬gone P a i)
    (he : showDigit P a x i = showDigit P a y i) : digit x i = digit y i := by
  simp only [showDigit,hi,ite_false,orient] at he
  apply Fin.ext
  split at he
  · split at he <;> simpa using he
  exact Int.ofNat_inj.mp he

omit [Fintype T] in
theorem view_tight (P : Pair T) (a : Fin h ↪ T) (x y : Word h T n) (i : Cell h T) :
    tight n (showDigit P a x i) (showDigit P a y i) := by
  have ht := tight.nat (digit x i).isLt (digit y i).isLt
  unfold showDigit orient
  split
  · exact tight.self (Nat.zero_lt_of_lt (digit x i).isLt) _
  split
  · split
    · exact ht
    exact ht.neg
  exact ht

end
end Postage.Signed
