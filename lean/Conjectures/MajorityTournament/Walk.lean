module

public import Conjectures.MajorityTournament.Transfer

/-!
# Reading external triples away from a vertex

Read the triples to each side from nearest to farthest. Retain the number of
wins, the statistic 2b + 5f, and the prize on the arcs that were read.
-/

@[expose] public section

namespace MajorityTournament.Charge

structure Pattern where
  p0 : Bool
  p1 : Bool
  p2 : Bool

def Pattern.k (p : Pattern) := p.p0.toNat + p.p1.toNat + p.p2.toNat

def Pattern.q (p : Pattern) := if p.k = 3 then 5 else if p.k = 2 then 2 else 0

def Pattern.price (p : Pattern) (W : ℕ → ℕ → ℕ) (x j : ℕ) :=
  p.p0.toNat * W x (3*j) + p.p1.toNat * W x (3*j+1) + p.p2.toNat * W x (3*j+2)

def steps (x : ℕ) (left : Bool) := if left then x/3 else 27 - x/3

def block (x : ℕ) (left : Bool) (t : ℕ) :=
  if left then x/3 - 1 - t else x/3 + 1 + t

def wantL (x c : ℕ) (tie : Bool) (t g : ℕ) (p : Pattern) : Prop :=
  let w := (if x%3 = 2 then c else x%3) + g
  let l := x%3 + 3*t + (if tie then 0 else 1)
  l+1 ≤ 2*(w+p.p2.toNat) ∧ l+2 ≤ 2*(w+p.p2.toNat+p.p1.toNat) ∧ l+3 ≤ 2*(w+p.k)

def wantR (x c t g : ℕ) (p : Pattern) : Prop :=
  let w := (if x%3 = 0 then c else 0) + g
  let l := 2 - x%3 + 3*t
  2*(w+p.p0.toNat) ≤ l+1 ∧ 2*(w+p.p0.toNat+p.p1.toNat) ≤ l+2 ∧ 2*(w+p.k) ≤ l+3

inductive Walk (W : ℕ → ℕ → ℕ) (x c : ℕ) (tie left : Bool) :
    ℕ → ℕ → ℕ → ℕ → Prop
  | start : Walk W x c tie left 0 0 0 0
  | step {t g q v} (p : Pattern) : Walk W x c tie left t g q v →
      (if left then wantL x c tie t g p else wantR x c t g p) →
      Walk W x c tie left (t+1) (g+p.k) (q+p.q) (v+p.price W x (block x left t))

end MajorityTournament.Charge
