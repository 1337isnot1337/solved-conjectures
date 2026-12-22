import Conjectures.Erdos1032Word
import Mathlib.Data.Fintype.Option

namespace Erdos1032
open Finset Function
open scoped Classical
noncomputable section

abbrev Job := Option (Option Bool)
abbrev Batch (k : ℕ) := (Family × Job) × Fin (k+1)
abbrev Items {k : ℕ} (b : Batch k) := Word b.2.val
abbrev Gate (k : ℕ) := Σ b : Batch k, Items b

/-- A whole depth of nodes, or of subdivisions of one orientation, uses
one common exclusion. Extra second outputs at smaller depths are unused. -/
def node : Job := none
def aux : Job := some none
def cut (r : Bool) : Job := some (some r)

def shape (f : Family) (j : Job) : Box :=
  match j with
  | none => ((f.v,false), f.i, f.p, f.z)
  | some none => ((f.v,false), f.i, f.p, f.w)
  | some (some _) => ((f.v,true), f.i+1, f.p+1, f.z)

def kind {k : ℕ} (b : Batch k) : Box := shape b.1.1 b.1.2

end
end Erdos1032
