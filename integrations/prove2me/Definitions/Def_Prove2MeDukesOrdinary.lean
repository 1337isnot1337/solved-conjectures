import Mathlib

open scoped Classical
open Filter Topology

namespace Prove2MeDukesOrdinary

def invs {n : ℕ} (w : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2 ∧ w p.2 < w p.1).card

noncomputable def count (n k : ℕ) : ℕ :=
  (Finset.univ.filter fun w : Equiv.Perm (Fin n) =>
    (∀ i, w (w i) = i) ∧ invs w = k).card

end Prove2MeDukesOrdinary
