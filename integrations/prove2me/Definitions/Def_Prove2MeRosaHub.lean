import Mathlib

open scoped Classical
open Filter Topology

namespace Prove2MeRosaHub

def triangleEdges (p : ℕ → ℕ) (i : ℕ) : Finset (ℕ × ℕ) :=
  {(p i, 2*i+1), (p i, 2*i+2), (2*i+1, 2*i+2)}

def edges (p : ℕ → ℕ) (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range n).biUnion (triangleEdges p)

def goalSet (n : ℕ) : Finset ℕ :=
  insert (if n % 4 < 2 then 3*n else 3*n+1) (Finset.Ico 1 (3*n))

end Prove2MeRosaHub
