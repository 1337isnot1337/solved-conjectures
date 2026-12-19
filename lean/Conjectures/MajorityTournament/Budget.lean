module

public import Conjectures.MajorityTournament.CostBase
public import Conjectures.MajorityTournament.Transfer

/-! # The per-vertex budgets for the expectation argument -/

@[expose] public section

noncomputable section
namespace MajorityTournament.Charge
open Finset Lane

def internal (G : ℕ → ℕ → Prop) (x : ℕ) := (slots G x (x/3)).card

def earlyCost (m : ℕ) (G : ℕ → ℕ → Prop) (x : ℕ) :=
  digit (early (internal G x) (min (deg (range (3*m)) G x - internal G x) 81))
    (min (2 * freq m G x 2 + 5 * freq m G x 3) 135)

def laterCost (G : ℕ → ℕ → Prop) (x : ℕ) :=
  digit (late (internal G x)) (x/3)

def paid (m : ℕ) (G : ℕ → ℕ → Prop) (x : ℕ) :=
  if x < 84 then earlyCost m G x else laterCost G x

end MajorityTournament.Charge
