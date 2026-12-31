import WildCyclePlans

/-!
# All three lower bounds on the failure counts are attained

Use both steps 1 and 2 at all centres. At zero use the forward
three-cycle at each of these steps.
-/

namespace WildExchange.Cycles.Build
open Finset WildFour Cyclic

private def rotate : Equiv.Perm Layer where
  toFun j := j+1
  invFun j := j-1
  left_inv := by intro j; simp
  right_inv := by intro j; simp

def both : Plan := (fun _ => 3,fun i => if i.val < 2 then rotate else Equiv.refl _)

private def losses (P : Line) := univ.filter fun c => mapTest P (mate both c)

private theorem check (P : Line) : bad (palette both) P = losses P := by
  ext c
  simp only [mem_bad,losses,mem_filter,mem_univ,true_and,← failedTest_iff]
  rfl

set_option maxHeartbeats 16000000

theorem tight :
    (bad (palette both) initial).card = 7 ∧
    (bad (palette both) (change initial s)).card = 2 ∧
    (bad (palette both) (change initial t)).card = 5 ∧
    bad (palette both) result = ∅ := by
  refine ⟨?_,?_,?_,wins _ (fits both)⟩ <;> rw [check] <;> decide +kernel

end WildExchange.Cycles.Build
