import Conjectures.ABSSProbIndep
import Conjectures.ABSSProbUnion

namespace ABSS.Reject
open Finset Real
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] [Fintype V]

def fair (_ : V) (_ : Bool) := (1:ℝ)/2

omit [Fintype V] [DecidableEq V] in
theorem fair_sum (z : V) : ∑ s, fair z s = 1 := by
  simp [fair]

omit [DecidableEq V] in
theorem fair_pos : ∀ r : V → Bool, 0 ≤ law fair r :=
  law_nonneg (fun _ _ => by unfold fair; norm_num)

theorem fair_total : ∑ r : V → Bool, law fair r = 1 := law_sum fair_sum

theorem fair_split (j k : V) (ne : k ≠ j) :
    chance (law fair) (fun r => r j = true ∧ r k = false) = 1/4 := by
  rw [law_independent fair_sum {j} (fun r => r j = true) (fun r => r k = false)
    (fun _ _ eq => by rw [eq j (by simp)]) (fun _ _ eq => by rw [eq k (by simpa using ne)])]
  rw [law_coord fair_sum j (fun b => b = true),law_coord fair_sum k (fun b => b = false)]
  simp [chance_eq,avg,fair]
  norm_num

end
end ABSS.Reject
