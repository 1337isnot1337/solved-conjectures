import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Basic.Real.Basic

/-! Normalized values for a binary tree of triples with optional stops. -/

namespace LiuMubayiNonjump.Canopy
noncomputable section

def g : ℝ := 1/15
def A (t : ℝ) := g - 1/10 * (max (t-1/5) 0)^2
def H (t : ℝ) := 5/12*t*(1-t)^2
def V (t : ℝ) := 3*t*(1-t)^2/8 + g*(1-t)^3/4
def L (t : ℝ) := 3*t*(1-t)^2/8 + 3*(1-t)^3/256
def joinVal (t a b u v x y : ℝ) := t*(a*b+a^2*u*(1-u)+b^2*v*(1-v))+a^3*x+b^3*y

end
end LiuMubayiNonjump.Canopy
