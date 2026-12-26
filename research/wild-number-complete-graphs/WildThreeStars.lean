import WildThreeMass

/-!
# Exterior stars of a seven-set

Each spoke records its colour on one vertex of the base. The exceptional
flag marks a centre that we do not require to be a losing deletion.
-/
namespace WildThree
open Finset

structure Star {V : Type*} (U : Finset V) (C : Type*) where
  exceptional : Bool
  spoke : U → C

variable {V C : Type*} {U : Finset V}

def Star.used [DecidableEq C] (s : Star U C) : Finset C := univ.image s.spoke

def Star.e (s : Star U C) : ℕ := s.exceptional.toNat

def target (forced : Bool) (n : ℕ) (i : Fin 3) : ℕ :=
  if n = 6 then if i = 0 then (if forced then 6 else 7) else 0
  else if i = 0 then 2 else if i = 1 then 4 else 9

namespace Factorization

variable [DecidableEq V] (F : Factorization V C)

def star (E : Finset V) (U : Finset V) (x : V) : Star U C :=
  ⟨decide (x ∈ E), fun u => F.colour x u⟩

variable [Fintype C] [DecidableEq C]

def hits (s : Star U C) : ℕ := #((F.doubles U).filter fun c => c ∈ s.used)

def carries (s : Star U C) : ℕ := #((F.missing U).filter fun c => c ∈ s.used)

def absent (n : ℕ) (s : Star U C) : Prop := n = 7 ∧ F.carries s = 0

/-- The two possible forms of the six spokes to the old core when an
exceptional vertex must be added to the core. -/
def Types (s : Star U C) : Prop :=
  (F.hits s = 0 ∧ F.carries s = 0) ∨ (F.hits s = 1 ∧ F.carries s = 2)

/-- The roles retained by the search. In the forced case we omit
the other exceptional vertex. -/
def Role (forced : Bool) (n : ℕ) (s : Star U C) : Prop :=
  if n = 6 then F.hits s + s.e ≤ 2 ∧ (forced = true → s.e = 0)
  else (s.e = 0 ∧ (F.hits s ≤ 2 ∨ (F.hits s = 3 ∧ F.carries s = 1))) ∨
       (s.e = 1 ∧ F.hits s ≤ 1)

/-- Truncate nonpositive values. On retained stars all three differences
are nonnegative without truncation. -/
def weight (forced : Bool) (n : ℕ) (s : Star U C) (i : Fin 3) : ℕ :=
  let r := F.hits s
  let e := s.e
  let c := F.carries s
  if n = 6 then if i = 0 then 3 - (r + (if forced then 3 else 1)*e) else 0
  else if i = 0 then 2 + c - (r + e)
  else if i = 1 then 3 - (r + e)
  else 3 + c - (r + 2*e)

end Factorization
end WildThree
