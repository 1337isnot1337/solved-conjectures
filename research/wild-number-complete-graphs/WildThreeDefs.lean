import WildFourDefs
import Mathlib.Data.Nat.Choose.Basic

/-!
# Three teams of seven at order 21

Complete a minimum proper colouring with a root vertex. Omitting the root
makes the colour missing at its partner fix that point. The seed and the
six other rows use only the 21 ordinary points.
-/

namespace WildFour.Factorization
open Finset

variable {V C : Type*}

structure ThreeTeams (z : V) (A B D : Finset V) [DecidableEq V] : Prop where
  sizeA : A.card = 7
  sizeB : B.card = 7
  sizeD : D.card = 7
  ab : Disjoint A B
  ad : Disjoint A D
  bd : Disjoint B D
  cover : ∀ x, x ≠ z ↔ x ∈ A ∪ B ∪ D

variable (F : Factorization V C)

/-- No vertex of the seed is missed by the colour of its opposite edge. -/
def CleanThree (z a b d : V) : Prop :=
  F.colour z a ≠ F.colour b d ∧ F.colour z b ≠ F.colour a d ∧
    F.colour z d ≠ F.colour a b

variable [DecidableEq V]

def oddMate (z : V) (c : C) (x : V) : V :=
  if F.mate c x = z then x else F.mate c x

def ThreeClosed (z : V) (c : C) (U : Finset V) : Prop :=
  ∀ x ∈ U, F.oddMate z c x ∈ U

/-- Counts of unexposed matching edges and of unmatched residual vertices. -/
structure ThreeProfile where
  aa : ℕ
  bb : ℕ
  dd : ℕ
  ab : ℕ
  ad : ℕ
  bd : ℕ
  a : ℕ
  b : ℕ
  d : ℕ

def between (A B : Finset V) (c : C) : Finset V :=
  A.filter fun x => F.mate c x ∈ B

namespace ThreeProfile

def words (L : ThreeProfile) : List (ℕ × ℕ × ℕ) :=
  List.replicate L.aa (2,0,0) ++ List.replicate L.bb (0,2,0) ++
  List.replicate L.dd (0,0,2) ++ List.replicate L.ab (1,1,0) ++
  List.replicate L.ad (1,0,1) ++ List.replicate L.bd (0,1,1) ++
  List.replicate L.a (1,0,0) ++ List.replicate L.b (0,1,0) ++
  List.replicate L.d (0,0,1)

/-- Number of sublists of a fixed total vector, with positions distinguished. -/
def countWeights : List (ℕ × ℕ × ℕ) → ℕ × ℕ × ℕ → ℕ
  | [], t => if t = 0 then 1 else 0
  | a :: s, t => countWeights s t + if a ≤ t then countWeights s (t - a) else 0

def coeff (L : ThreeProfile) (p q r : ℕ) : ℕ :=
  countWeights L.words (p,q,r)

end ThreeProfile
end WildFour.Factorization

/-!
## Counting closed sides of a filling

For a fixed choice of x,y,z rows of each of the three types, a closed
side has team counts (2*x+y, 2*y+z, 2*z+x). The slot factor counts
permutations realizing the selected subset of one team.
-/

namespace WildFour.Factorization.ThreeProfile
open Finset

def slots (k : ℕ) : ℕ := k.factorial * (6-k).factorial

def price (L : ThreeProfile) : ℕ :=
  ∑ x ∈ range 3, ∑ y ∈ range 3, ∑ z ∈ range 3,
    if x+y+z = 0 then 0 else
      (Nat.choose 2 x * Nat.choose 2 y * Nat.choose 2 z) *
      L.coeff (2*x+y) (2*y+z) (2*z+x) * (slots (2*x+y)*slots (2*y+z)*slots (2*z+x))

def regA (u v : ℕ) : ThreeProfile := ⟨2+u,0,0,0,0,5+v,1-u,0,0⟩
def regB (u v : ℕ) : ThreeProfile := ⟨0,2+u,0,0,5+v,0,0,1-u,0⟩
def regD (u v : ℕ) : ThreeProfile := ⟨0,0,2+u,5+v,0,0,0,0,1-u⟩

def excE (m k : ℕ) : ThreeProfile := ⟨m,3-m-k,0,0,5-2*m,2*m+k,0,0,0⟩
def excF (m k : ℕ) : ThreeProfile := ⟨3-m,m+k-1,0,0,2*m,5-2*m-k,0,1,0⟩

end WildFour.Factorization.ThreeProfile

/-! ## Counts of the residual matching on three sets of ordinary points -/

namespace WildFour.Factorization
open Finset

variable {V C : Type*} [DecidableEq V] (F : Factorization V C)

/-- Internal pairs contribute two endpoints. Cross pairs are counted
at just one end. A point paired with the root contributes a singleton. -/
structure ProfileMatches (z : V) (A B D : Finset V) (c : C) (L : ThreeProfile) : Prop where
  aa : (F.ends A c).card = 2 * L.aa
  bb : (F.ends B c).card = 2 * L.bb
  dd : (F.ends D c).card = 2 * L.dd
  ab : (F.between A B c).card = L.ab
  ad : (F.between A D c).card = L.ad
  bd : (F.between B D c).card = L.bd
  a : (if F.mate c z ∈ A then 1 else 0) = L.a
  b : (if F.mate c z ∈ B then 1 else 0) = L.b
  d : (if F.mate c z ∈ D then 1 else 0) = L.d

end WildFour.Factorization

/-!
## Lower bounds on completions of each seed

Each admissible seed is given its own guaranteed number of completions.
Prices count labelled fillings, at most 512 per resulting partition.
-/

namespace WildFour.Factorization
open Finset
variable {V C : Type*} [DecidableEq V] [Fintype C] (F : Factorization V C)

def ThreePaid (z : V) (A B D : Finset V) (n : ℕ) : Prop :=
  ∃ L : C → ThreeProfile, (∑ c, (L c).price) + 512*n ≤ 373248000 ∧
    ∀ c, F.ProfileMatches z A B D c (L c)

/-- The first two coordinates of a seed are always in A and B in that
order. The two possible local orders refer to the six remaining rows. -/
def ThreeRun (z : V) (A B D : Finset V) (n : ℕ) : Prop :=
  ∃ S : Finset (V × V × V), ∃ cost : V × V × V → ℕ,
    (n ≤ ∑ p ∈ S, cost p) ∧ ∀ p ∈ S,
    p.1 ∈ A ∧ p.2.1 ∈ B ∧ p.2.2 ∈ D ∧
    (F.ThreePaid z (A.erase p.1) (B.erase p.2.1) (D.erase p.2.2) (cost p) ∨
      F.ThreePaid z (B.erase p.2.1) (A.erase p.1) (D.erase p.2.2) (cost p))

end WildFour.Factorization
