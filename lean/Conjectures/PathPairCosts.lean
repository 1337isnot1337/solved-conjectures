import Conjectures.PathPairPrices

namespace PathPair.Price
open Finset Real
open scoped Classical
noncomputable section

def ν (δ : ℝ) := δ^2/32

structure Enough (δ : ℝ) (r M D n m x y : ℕ) : Prop where
  pos : 0 < δ
  unit : δ ≤ 1
  length : 0 < r
  row : (n:ℝ)*2^r * exp (-(ν δ)*δ*r*r) ≤ exp (-(ν δ)*r)
  union : 3*((M:ℝ)+1)^m*2^n * exp (-(ν δ)*r*δ*n) ≤ 1/4
  meanX : 8*(n:ℝ)*r ≤ D*(x:ℝ)
  meanY : 8*(n:ℝ)*r ≤ D*(y:ℝ)
  trimX : 2*(x:ℝ)*exp (-(D:ℝ)/4) ≤ δ*n/8
  trimY : 2*(y:ℝ)*exp (-(D:ℝ)/4) ≤ δ*n/8

variable {I P A : Type}

/-- A skipped pair uses no resources. -/
def route (R : P → A → Finset I) (p : P) (a : Option A) : Finset I :=
  match a with
  | none => ∅
  | some l => R p l

def fee (a : Option A) : ℝ := if a = none then 1 else 0

def charge (R : P → A → Finset I) (w : I → ℝ) (p : P) (a : Option A) :=
  fee a + ∑ i ∈ route R p a, w i

def load [DecidableEq I] (R : P → A → Finset I) (S : Finset P)
    (f : P → Option A) (i : I) : ℕ :=
  (S.filter fun p => i ∈ route R p (f p)).card

def expense [Fintype I] [DecidableEq I] (t : ℝ) (C : I → ℕ)
    (R : P → A → Finset I) (S : Finset P) (f : P → Option A) :=
  (∑ p ∈ S, fee (f p)) + ∑ i, potential t (C i) (load R S f i)

end
end PathPair.Price
