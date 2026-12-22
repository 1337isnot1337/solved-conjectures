import Conjectures.ABSSFlowMoment

/-! The second moment controls rectangles with few columns. -/

namespace ABSS.Flow
open Finset
open scoped Classical
noncomputable section

open CliqueFreePacking

variable {V : Type} {X I A J : Finset V} {w : V → V → ℝ}

private theorem scalar {a t m u z : ℝ}
    (ha : 0 ≤ a) (ht : 0 ≤ t) (hm : 0 ≤ m)
    (au : a ≤ u) (tu : t ≤ u) (tm : 2*t ≤ m)
    (bound : z^2 ≤ a * (t * (t*m + m^2/100))) : z ≤ 3/4 * m * u := by
  have hu := ha.trans au
  have h : t*m + m^2/100 ≤ 51/100*m^2 := by
    linarith [mul_le_mul_of_nonneg_right tm hm]
  have q : z^2 ≤ (3/4 * m * u)^2 := calc
    _ ≤ _ := bound
    _ ≤ u * (u * (51/100*m^2)) := by gcongr
    _ ≤ _ := by nlinarith [sq_nonneg (u*m)]
  exact le_of_sq_le_sq q (by positivity)

theorem ratio (excess : ∀ i ∈ I, ∑ j ∈ I, max ((∑ x ∈ X, w x i * w x j)-(X.card:ℝ)) 0 ≤
      (X.card:ℝ)^2/100)
    (rows : A ⊆ X) (cols : J ⊆ I) {u : ℕ} (au : A.card ≤ u)
    (tu : J.card ≤ u) (tm : 2*J.card ≤ X.card) :
    mass w A J ≤ 3/4 * (X.card:ℝ) * u :=
  scalar (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    (by exact_mod_cast au) (by exact_mod_cast tu) (by exact_mod_cast tm) (moment excess rows cols)

end
end ABSS.Flow
