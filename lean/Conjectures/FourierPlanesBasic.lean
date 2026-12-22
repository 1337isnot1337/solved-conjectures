import Conjectures.FourierPairsMain
import Conjectures.FourierEnergyBound

/-! Candidate pairs for the selection of four-term relations. A bad
direction has a representation through a point of excessive energy. -/

namespace FourierDim.Planes
open Finset Energy
open scoped Classical
noncomputable section

variable {G : Type} [AddCommGroup G] [DecidableEq G]

def high (S : Finset G) (s u : ℝ) := S.filter fun a => s^u < E S a

def heavy (S : Finset G) (s : ℝ) (a : G) :=
  ((S.erase a).filter fun x => s^(0.494:ℝ) ≤ r S (a+x)).image (fun x => a+x)

def large (S : Finset G) (s : ℝ) (a : G) :=
  (S.erase a).filter fun b => s^(0.0015:ℝ) < r S (a+b)

def starts (S : Finset G) (s : ℝ) := S \ high S s 1.00125

def unwanted (S : Finset G) (s : ℝ) :=
  (high S s 1.00425 ×ˢ S).image fun p => p.1+p.2

def cost (S : Finset G) (s : ℝ) :=
  (S ×ˢ S).filter fun p => (r S (p.1+p.2):ℝ) ≤ s^(0.0015:ℝ) ∧ p.1+p.2 ∈ unwanted S s

variable [Fintype G]

def choices (S : Finset G) (s : ℝ) (f : G → ℝ) (a : G) :=
  (S.erase a \ Pairs.covered (heavy S s a) a f) \ large S s a

def candidates (S : Finset G) (s : ℝ) (f : G → ℝ) :=
  (starts S s ×ˢ S).filter fun p => p.2 ∈ choices S s f p.1

end
end FourierDim.Planes
