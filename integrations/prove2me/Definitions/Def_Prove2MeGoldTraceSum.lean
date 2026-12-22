import Mathlib

open scoped Classical

namespace Prove2MeGoldTraceSum

noncomputable def goldSum (F : Type*) [Field F] [Fintype F] (n k : ℕ) : ℤ :=
  ∑ x ∈ (Finset.univ : Finset F).erase 0,
    if (∑ j ∈ Finset.range n, (x^(2^k+1 : ℕ) + x⁻¹)^(2^j : ℕ)) = 0
    then (1 : ℤ) else -1

end Prove2MeGoldTraceSum
