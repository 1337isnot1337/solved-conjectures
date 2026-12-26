import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A one-factorization via its edge colours and the mate of each vertex in
each matching. The colour on the diagonal is ignored. -/

namespace WildThree
open Finset

structure Factorization (V C : Type*) where
  colour : V → V → C
  symm : ∀ x y, colour x y = colour y x
  mate : C → V → V
  ne : ∀ c x, mate c x ≠ x
  edge : ∀ c x y, x ≠ y → (colour x y = c ↔ mate c x = y)

namespace Factorization

variable {V C : Type*} (F : Factorization V C)

theorem mate_colour (c : C) (x : V) : F.colour x (F.mate c x) = c :=
  (F.edge c _ _ (F.ne c x).symm).mpr rfl

theorem invol (c : C) (x : V) : F.mate c (F.mate c x) = x :=
  (F.edge c _ _ (F.ne c x)).mp ((F.symm _ _).trans (F.mate_colour c x))

theorem mate_inj (c : C) : Function.Injective (F.mate c) :=
  (show Function.Involutive (F.mate c) from F.invol c).injective

theorem colour_inj {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z)
    (h : F.colour x y = F.colour x z) : y = z :=
  ((F.edge _ _ _ hxy).mp h).symm.trans ((F.edge _ _ _ hxz).mp rfl)

variable [DecidableEq V]

/-- Endpoints of the matching edges entirely inside the set. -/
def ends (U : Finset V) (c : C) : Finset V := U.filter fun x => F.mate c x ∈ U

/-- No colour contributes three edges. -/
def NoTriple (U : Finset V) : Prop :=
  ∀ c, (F.ends U c).card = 0 ∨ (F.ends U c).card = 2 ∨ (F.ends U c).card = 4

variable [Fintype C]

def doubles (U : Finset V) : Finset C := univ.filter fun c => (F.ends U c).card = 4

def missing (U : Finset V) : Finset C := univ.filter fun c => (F.ends U c).card = 0

def Core (T : Finset V) : Prop := T.card = 6 ∧ F.NoTriple T ∧ (F.doubles T).card = 2

def Base (p : V) (U : Finset V) (n : ℕ) : Prop :=
  p ∉ U ∧ U.card = 7 ∧ F.NoTriple U ∧ (F.doubles U).card = n ∧
    ∃ x ∈ U, F.Core (U.erase x)

end Factorization
end WildThree
