import SuffixSmallerBounds
import SuffixSmallerBoundsLower

/-!
# Relation and Turán bounds for long suffixes

Combine the upper estimate with the polynomial suffix construction
and the existing comparison of the two finite maxima.
-/

namespace Stars.Smaller
open Finset

variable {r n a b : ℕ} {d : ℕ → ℕ}

variable (pos : ∀ k ∈ Ico 1 r, 0 < d k) (ab : a < b)
    (active : ∀ k, k ∈ [a,b] ↔ 1 ≤ k ∧ k < r ∧ 1 < d k)
    (small : blockProduct d a r ≤ n) (late : r-a ≤ a+1)
include pos ab active late

variable (long : 3*(b-a)+2 ≤ r-a)
    (growth : LongGrowth r n a b d)
include long growth

/-- The long-suffix criterion gives equality over a suitable field. -/
theorem long_exact (K : Type*) [Field K] [Fintype K] (enough : r ≤ Fintype.card K)
    (eq : n = Fintype.card K * blockProduct d a r) :
    relationMaximum r n d = n^a * blockProduct d a r ^ (r-a) :=
  let ha := (active a).mp List.mem_cons_self
  let small : blockProduct d a r ≤ n :=
    (Nat.le_mul_of_pos_left _ Fintype.card_pos).trans_eq eq.symm
  le_antisymm (long_upper pos ab active small late long growth)
    (suffix_field_lower ha.1 ha.2.1 ha.2.2 K enough eq)

include small

/-- Both finite bounds for a general long suffix. -/
theorem long_bounds :
    n^a * blockProduct d a r ^ (r-a) ≤ (2*r)^a * relationMaximum r n d ∧
    relationMaximum r n d ≤ n^a * blockProduct d a r ^ (r-a) :=
  let ha := (active a).mp List.mem_cons_self
  ⟨suffix_maximum_lower pos ha.1 ha.2.1 ha.2.2 small,
    long_upper pos ab active small late long growth⟩

/-- The long-suffix estimates for the forbidden star. -/
theorem long_stars (room : r ≤ n) :
    n^a * blockProduct d a r ^ (r-a) ≤
      (2*r)^a * (realizationFactor r * starMaximum r n d) ∧
    starMaximum r n d ≤ upperFactor r * (n^a * blockProduct d a r ^ (r-a)) :=
  let ha := (active a).mp List.mem_cons_self
  suffix_stars_of_upper pos ha.1 ha.2.1 ha.2.2 small room
    (long_upper pos ab active small late long growth)

end Stars.Smaller
