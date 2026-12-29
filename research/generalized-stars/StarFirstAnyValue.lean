import StarFirstAnyDefs

/-!
# Formula for the four relation counts

For b ≥ 3 and c ≥ 2, use the larger of three unconditional terms
and a fourth term for odd b with c = b.
-/

namespace Stars.FirstAny

def bound (r n b c A B : ℕ) : ℕ :=
  max (max (n^(r-b-1) * (A*B)^(b+1)) (n^(r-2) * A^2))
    (max (n^b * B^c) (if c = b ∧ Odd b then n^b * (A*B) * B^(b-1) else 0))

end Stars.FirstAny
