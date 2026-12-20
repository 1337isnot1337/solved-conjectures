import Conjectures.CliqueFreePackingSharpWeights
import Conjectures.CliqueFreePackingSharpMoments
import Conjectures.CliqueFreePackingSharpConcentration

/-!
# Provisional resource tests for the triangle-free packing

Conflict tests always use proposal flags. Resource tests use either
those same flags or the accepted flags. The resource whose statistics
are being tested is omitted at the first endpoint.
-/

namespace CliqueFreePacking.Sharp
open Finset Sampling Drift
open scoped Classical
noncomputable section

variable {I : Type}

def retain (q : I → ℝ) (S : Finset I) (ω : I → Bool) :=
  clear S ω / (1-∑ i ∈ S, q i)

def flag (q : I → ℝ) (N : I → Finset I) (i : I) (ω : I → Bool) :=
  clear (N i) ω / idleMass q (N i)

variable {B V : Type} [Fintype B] [Fintype V] {k : ℕ}
    (N : Cell B k V → Finset (Cell B k V)) (q : Cell B k V → ℝ)
    (D : B → Board k V) (f : Weights B k V) (a : Rates)
    (b : B) (z : Fin k ⊕ V) (M mark : Cell B k V → ℝ)

def rateAt := ∑ i ∈ line D b z, q i

def opposite (i : Cell B k V) :=
  Sum.elim (fun _ => colSet D i) (fun _ => rowSet D i) z

def cellRetained (i : Cell B k V) (ω ω' : Cell B k V → Bool) :=
  flag q N i ω * retain q (rowSet D i) ω' * retain q (colSet D i) ω'

def testRetained (i : Cell B k V) (ω ω' : Cell B k V → Bool) :=
  flag q N i ω * retain q (opposite D z i) ω'

def cellFlag (i : Cell B k V) (ω : Cell B k V → Bool) := cellRetained N q D i ω ω

def testFlag (i : Cell B k V) (ω : Cell B k V → Bool) := testRetained N q D z i ω ω

def scores (test cell : Cell B k V → ℝ) : Stats :=
  let y := fun i => f.x i * M i * cell i
  let w := fun i => f.u b z i * M i * test i
  let H := fun i => ∑ j ∈ N i, y j
  let S := line D b z
  ⟨∑ i ∈ S, w i,
   ∑ i ∈ S, w i * H i,
   ∑ i ∈ S, w i * (f.counter i + mark i),
   ∑ i ∈ S, w i * ∑ j ∈ N i, y j * (a.K - f.counter j - mark j),
   ∑ i ∈ S, w i * penalty a.R₀ (H i)⟩

def retained (ω ω' : Cell B k V → Bool) : Stats :=
  scores N D f a b z M mark (fun i => testRetained N q D z i ω ω')
    (fun i => cellRetained N q D i ω ω')

def provisional (ω : Cell B k V → Bool) : Stats :=
  retained N q D f a b z M mark ω ω

def rowFlag (ω : Cell B k V → Bool) :=
  ∑ r ∈ (D b).rows, retain q (line D b (.inl r)) ω / (k*f.πr b r)

end
end CliqueFreePacking.Sharp
