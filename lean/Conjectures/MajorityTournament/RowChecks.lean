module

public import Conjectures.MajorityTournament.Dynamic
public import Conjectures.MajorityTournament.WeightData

/-!
# The nine cases for each weighted triple

Transitive triples have internal win counts (0,1,2). Cyclic triples have
counts (1,1,1), and in this case the third vertex has a tight left prefix.
-/

@[expose] public section

namespace MajorityTournament.Charge

def runRow (x c : ℕ) (tie : Bool) : Bool :=
  verify weights transfers x c tie (ceiling x c)

def both (x c : ℕ) := runRow x c false && runRow x c true

def runBlock (i : ℕ) :=
  both (3*i) 0 && both (3*i+1) 1 && both (3*i+2) 2 &&
    both (3*i) 1 && runRow (3*i+2) 1 true

def Rows (l h : ℕ) := ∀ i, l ≤ i → i < h → runBlock i = true

theorem row_join {l m h : ℕ} (a : Rows l m) (b : Rows m h) : Rows l h := by
  intro i hi hj
  by_cases e : i < m
  · exact a i hi e
  · exact b i (by omega) hj

theorem row_one {l : ℕ} (a : runBlock l = true) : Rows l (l+1) := by
  intro i hi hj
  rwa [show i = l by omega]

end MajorityTournament.Charge
