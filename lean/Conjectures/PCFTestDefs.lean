import Conjectures.PCFDrawBundle
import Conjectures.PCFFirstLaw
import Conjectures.PCFEraseGood

namespace PCF
open Finset
open scoped Classical
noncomputable section

variable {V C W : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {N : V → Finset V} {A : V → Finset C} {B : Finset (Finset V)} {S : Finset V}
  {draw : V → W → Option C} {R r J : ℕ} {u v : V → Bundle V C W R} {x y : V}

def resultColor (N : V → Finset V) (A : V → Finset C) (draw : V → W → Option C)
    (r : ℕ) (u : V → Bundle V C W R) :=
  stage N A (keep N (proposals draw (fun x => (u x).1)))
    (fun x => (u x).2.1) (fun x => (u x).2.2) r

def badTest (N : V → Finset V) (A : V → Finset C) (B : Finset (Finset V))
    (draw : V → W → Option C) (r J : ℕ) (ε : ℝ) (S : Finset V) (u : V → Bundle V C W R) :=
  ¬ (Sufficient (uniformMask A draw R J) u (resultColor N A draw r u) S ε ∧
    ¬ overload B (uniformMask A draw R J) S ε u)

end
end PCF
