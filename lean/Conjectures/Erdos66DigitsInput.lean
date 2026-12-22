module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/DigitsInput.lean
-- Import paths adapted for the shared package.

public import Conjectures.Erdos66DigitsRelabel
public import Conjectures.Erdos66RecordTail

/-! Interface of the two-stage concentration estimate. Endpoints are
measured in columns of common length q. The sampling periods d and e
may be different divisors of q. -/

@[expose] public section
open Finset Real
open scoped Classical
noncomputable section

namespace Erdos66.Digit

namespace Tile
variable {q : ℕ}

def scale (A : Tile q) := (#A.D : ℝ) / √(q : ℝ)
def density (A : Tile q) := (#A.D : ℝ) / q

structure Controlled (A B : Tile q) (ε P : ℝ) (z r : ℕ) : Prop where
  profile : (A.table B).Profile ε z r
  degree : (A.table B).Degree (P*B.scale) (P*A.scale)
  left : 1 ≤ A.scale
  right : 1 ≤ B.scale
  bound : 1 ≤ P

end Tile

structure NearData (V : Type*) (q : ℕ) where
  A : Tile q
  B : Tile q
  map : ColumnMaps (Fin q) (Fin q) V
  d : ℕ
  e : ℕ
  a : ℕ
  b : ℕ
  i : ℕ
  j : ℕ

namespace NearData

variable {V : Type*} {q : ℕ}
variable (N : NearData V q)

def left (C : Finset V) := cut (fun x ↦ if x%q ∈ N.A.D then
  ColumnMaps.selected C (N.map.left (x/q) (N.A.τ (x%q))) else 0) (q*N.a) (q*N.b)

def right (C : Finset V) := cut (fun x ↦ if x%q ∈ N.B.D then
  ColumnMaps.selected C (N.map.right (x/q) (N.B.τ (x%q))) else 0) (q*N.i) (q*N.j)

def error (c : ℝ) (C : Finset V) (n : ℕ) :=
  |conv (N.left C) (N.right C) n -
    conv (cut (weight c) (q*N.a) (q*N.b)) (cut (weight c) (q*N.i) (q*N.j)) n|

def Self (P : ℝ) : Prop :=
  N.A = N.B ∧ N.d = N.e ∧ N.a = N.i ∧ N.b = N.j ∧ N.map.left = N.map.right ∧
    (N.A.table N.B).LocalBound Eq P

structure Sampling (c : ℝ) (S : Finset V) (p : V → ℝ) : Prop where
  prob : ∀ v ∈ S, p v ∈ Set.Icc (0:ℝ) 1
  left_dvd : N.d ∣ q
  right_dvd : N.e ∣ q
  mem_left : ∀ a ∈ Ico N.a N.b, ∀ u, N.map.left a u ∈ S
  mem_right : ∀ b ∈ Ico N.i N.j, ∀ v, N.map.right b v ∈ S
  encodes : N.map.Encodes (N.A.table N.B) (Ico N.a N.b) (Ico N.i N.j) p
    (sample c N.d N.A.density) (sample c N.e N.B.density)
  upper_left : ∀ a ∈ Ico N.a N.b, ∀ u, ∃ x < q,
    p (N.map.left a u) ≤ sample c N.d N.A.density (x+q*a)
  upper_right : ∀ b ∈ Ico N.i N.j, ∀ v, ∃ y < q,
    p (N.map.right b v) ≤ sample c N.e N.B.density (y+q*b)

structure Sized (D : ℕ) (L P ε W : ℝ) (z r κ : ℕ) : Prop where
  data : N.A.Controlled N.B ε P z r
  shape : N.Self P ∨ N.b ≤ N.i
  positions : z ≤ 16*D
  tol_nonneg : 0 ≤ ε
  tol : ε ≤ exp (-((2:ℝ)^(512*D)))
  step_low : L ≤ 64 * D * W
  step_high : D * W ≤ 64 * L
  start : W ≤ log κ
  left : κ ≤ N.a
  right : κ ≤ N.i
  columns : log ((N.b:ℝ)+N.j+2) ≤ 64*W
  records : log r ≤ 64*W
  length : log (2*((q:ℝ)*N.b+q*N.j+q+2)) ≤ 64*L

end NearData
end Erdos66.Digit
