import Conjectures.ErdosFaudreeOrdmanFiveSlack

/-! The three endpoint choices for a high neighbor. The first
uses no slack. The last is available only when the demand is
at most the second lower bound on the diagonal penalty. -/

namespace ErdosFaudreeOrdmanRectangle.Five.High
noncomputable section

inductive Shape | small | big | extra
deriving DecidableEq

def lower (s : ℝ) := (1+s)/2 - 1/3

def start (s t : ℝ) := max (max s (lower s)) (max t (lower t))

def finish (s t : ℝ) := 1 + (s+t)/2

def pay (s t h : ℝ) := max ((s+t)/2) (1+s+t-h)

structure Good (s R : ℝ) : Prop where
  lo : 2/1000 ≤ s
  hi : s ≤ 1
  pos : 0 < R
  bound : R^2 ≤ s*(1+s)

def valid (s R : ℝ) (a : Shape) : Prop := a = .extra → R ≤ lower s

def small (s R h : ℝ) := R^2 / min h (1+s)

def big (s R h : ℝ) := R * Real.sqrt ((1+s) / min h (1+s))

def value (s R h : ℝ) (a : Shape) := if a = .small then small s R h else big s R h

def slack (s R h : ℝ) : Shape → ℝ
  | .small => 0
  | .big => min (1+s - big s R h) (3/2 * big s R h)
  | .extra => Real.sqrt ((1+s)*lower s) - big s R h

def fits (A D n b w c z : ℝ) : Prop :=
  Real.sqrt b * Real.sqrt c ≤ A*n + D * (Real.sqrt w * Real.sqrt z)

def check (s R t T A D h : ℝ) (a b : Shape) : Prop :=
  fits A D (pay s t h) (value s R h a) (slack s R h a)
    (value t T h b) (slack t T h b)

end
end ErdosFaudreeOrdmanRectangle.Five.High
