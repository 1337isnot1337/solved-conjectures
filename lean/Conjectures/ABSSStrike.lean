import Conjectures.ABSSLaw
import Conjectures.ABSSProbSurvive

namespace ABSS
open Finset Function
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V}

/- We only need the first two Bonferroni inequalities. In particular
the rescaling of a weight may use the linearized hazard. -/
omit [Fintype V] [DecidableEq V] in
theorem prod_slack (u : V → ℝ) (h : ∀ z, 0 ≤ u z ∧ u z ≤ 1) (A : Finset V) :
    let m := ∑ z ∈ A, u z
    let p := ∏ z ∈ A, (1-u z)
    1-m ≤ p ∧ p ≤ 1-m+m^2 := by
  dsimp only
  induction A using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [prod_insert ha,sum_insert ha]
    have n := sum_nonneg (s:=s) fun z _ => (h z).1
    have l := sub_nonneg.mpr (h a).2
    have p := mul_nonneg (h a).1 n
    constructor
    · nlinarith only [p,mul_le_mul_of_nonneg_left ih.1 l]
    · have k := mul_nonneg (h a).1 (sq_nonneg (∑ z ∈ s, u z))
      linarith only [mul_le_mul_of_nonneg_left ih.2 l,p,k,sq_nonneg (u a)]

def clear (P : V → V → ℝ) (θ : ℝ) (E : Cell V → Prop) :=
  ∏ z, (1 - chance (prop P θ z) (hit P E z))

variable {P : V → V → ℝ} {θ : ℝ}

omit [DecidableEq V] in
theorem clear_bounds (hp : ∀ z o, 0 ≤ prop P θ z o) (E : Cell V → Prop) :
    1 - θ * risk P E ≤ clear P θ E ∧
    clear P θ E ≤ 1 - θ*risk P E + (θ*risk P E)^2 := by
  rw [← hits_total]
  exact prod_slack (fun z => chance (prop P θ z) (hit P E z))
    (fun z => ⟨chance_nonneg (hp z) _,chance_le_one (hp z) (prop_sum _ _ _) _⟩) univ

omit [DecidableEq V] in
theorem clear_nonneg (hp : ∀ z o, 0 ≤ prop P θ z o) (E : Cell V → Prop) :
    0 ≤ clear P θ E :=
  prod_nonneg fun z _ => sub_nonneg.mpr (chance_le_one (hp z) (prop_sum _ _ _) _)

end
end ABSS
