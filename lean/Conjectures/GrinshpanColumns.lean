import Conjectures.GrinshpanRecurrence

namespace Grinshpan
open Finset
noncomputable section

open PowerSeries
open scoped Classical

variable {P p j k l m n a b : ℕ}
  {f g u v : PowerSeries ℂ} {F G U V : PowerSeries ℝ}

def First (f g : PowerSeries ℂ) (F G : PowerSeries ℝ) (P : ℕ) :=
  ∀ l, 1 ≤ l → l ≤ P → Major (remainder f g l 1) (remainder F G l 1)

/-- A bound for the first column for all degrees through P implies the
same bound for every column. -/
theorem columns (hf : Major f F) (hg0 : constantCoeff g = 0)
    (hG0 : constantCoeff G = 0) (hG : ∀ i, twisted G i = coeff i U)
    (hu : Major g U) (h1 : First f g F G P) (hk : 0 < k) (hp : k ≤ P) :
    Major (remainder f g P k) (remainder F G P k) := by
  induction k,hk using Nat.le_induction generalizing P with
  | base => exact h1 P hp le_rfl
  | succ k hk ih =>
    have hk' : k < P := hp
    rw [recurrence f hg0 hk',recurrence F hG0 hk']
    refine ((major_X.pow _).mul (h1 _ (by omega) (by omega))).add ?_
    refine major_sum fun i hi => ?_
    have hi' := mem_range.mp hi
    have htw : ‖twisted g i‖ ≤ twisted G i := by
      rw [hG,twisted,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
      exact hu i
    exact ((hf.pow _).scale htw).mul
      (ih (fun l hl hl' => h1 l hl (le_trans hl' (Nat.sub_le _ _))) (by omega))

end
end Grinshpan
