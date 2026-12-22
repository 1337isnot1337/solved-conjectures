import Mathlib

open scoped Classical

namespace Prove2MeHallTenenbaum

def blockMin (k n : ℕ) (hk : 0 < k) : ℕ :=
  (Finset.range k).inf' ⟨0, Finset.mem_range.mpr hk⟩
    (fun j => (n+j).divisors.card)

end Prove2MeHallTenenbaum
