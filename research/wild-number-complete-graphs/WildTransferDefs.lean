import WildRootStarts
import WildExtensions

/-! # Assignments for extending a productive six-set -/

namespace WildFour.Factorization.Rooted.Transfer
open Finset WildExtensions

def blanks (es : List ℕ) : ℕ := (es.filter (· == 0)).length

def price (r : Row) (es : List ℕ) : ℕ :=
  (r.fees.map fun (i,e,w) => if es[i]?.getD 0 == e then w else 0).sum

def Admissible (r : Row) (es : List ℕ) : Prop :=
  List.Forall₂ (fun i e => e ∈ choices r i) vertices es ∧
  ∀ e ∈ edges, (es.filter (· == e)).length ≤ 1

def Cheap (r : Row) (opt : Option ℕ) (es : List ℕ) : Prop :=
  match opt with
  | none => blanks es ≤ 2 ∧ r.target ≤ 5 ∧ price r es + (2 - blanks es) * r.unused < r.target
  | some n => blanks es = n ∧ n ≤ 1

def splits : List ℕ := [14,22,26,28,38,42,44,50,52,56]

def fresh (i e : ℕ) : ℕ := if e == 0 then 0 else (64 ||| i ||| e)

def supports (r : Row) (es : List ℕ) : List ℕ :=
  [r.first.1 ||| r.first.2, r.second.1 ||| r.second.2] ++
    (vertices.zip es).map fun (i,e) => fresh i e

def joint (a b e : ℕ) : Bool :=
  e &&& 1 == 0 && twoOrMore (e &&& a) && twoOrMore (e &&& b)

def Win (r : Row) (es : List ℕ) : Prop :=
  ∃ a ∈ splits, let b := 126 ^^^ a;
                 (∀ e ∈ supports r es, e ≠ a + 1 ∧ e ≠ b + 1) ∧
                 ((supports r es).filter fun e => e &&& 1 != 0).length +
                   3 * ((supports r es).filter (joint a b)).length ≤ 10

def bits (e : ℕ) : Finset ℕ :=
  (64 :: vertices).toFinset.filter fun i => e &&& i ≠ 0

def thin (p : Pairing) : Row := ⟨p, (0,0), 1, 0, []⟩

def Standard (d : ℕ) (r : Row) : Prop :=
  (d = 0 ∧ r = thin (0,0)) ∨
  (d = 1 ∧ (r = thin (3,12) ∨ r = thin (6,24))) ∨
  (d = 2 ∧ r ∈ rows)

variable {V C : Type*} [DecidableEq V]

def decode (f : ℕ → V) (e : ℕ) : Finset V := (bits e).image f

def lab (f : ℕ → V) (x : V) (i : ℕ) : V := if i = 64 then x else f i

variable [Fintype C] (F : Factorization V C) (z : V) (U : Finset V)

/-- The labelling places the old doubled colours in one of the tabulated rows.
Only single old colours can contribute the other edges. -/
structure Model (d : ℕ) (r : Row) (f : ℕ → V) (a b : C) : Prop where
  standard : Standard d r
  size : (F.doubles U).card = d
  root : f 1 = z
  inj : Set.InjOn f (↑vertices.toFinset)
  image : vertices.toFinset.image f = U
  old : ∀ c, c ∈ F.doubles U ↔ (1 ≤ d ∧ c = a) ∨ (2 ≤ d ∧ c = b)
  diff : 2 ≤ d → a ≠ b
  fst : 1 ≤ d → F.ends U a = decode f (r.first.1 ||| r.first.2)
  snd : 2 ≤ d → F.ends U b = decode f (r.second.1 ||| r.second.2)
  avoid : ∀ c e, e ∈ edges → F.ends U c = decode f e →
    e ≠ r.first.1 ∧ e ≠ r.first.2 ∧ e ≠ r.second.1 ∧ e ≠ r.second.2

def Accounts (T : Finset V) (f : ℕ → V) (r : Row) (es : List ℕ) : Prop :=
  ∀ p : Finset V → Bool, p ∅ = false →
    ((F.doubles T).filter (fun c => p (F.ends T c))).card ≤
      ((supports r es).filter (fun e => p (decode f e))).length

variable [Fintype V]

noncomputable def valid : Finset V := by
  classical
  exact (univ \ U).filter fun x => F.NoTriple (insert x U)

end WildFour.Factorization.Rooted.Transfer
