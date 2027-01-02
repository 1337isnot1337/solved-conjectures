import Conjectures.ChromaticTuranSecondLayer.Swaps

/-!
# Improving exchanges that involve blocks with three exceptional vertices
-/

namespace ChromaticTuranSecondLayer

/-- Q0, Q14 to Q1, Q1. -/
lemma better_Q0_Q14 : Better 3 3 ![0, 0, 0, 0] ![1, 0, 0, 1]
    ![1, 0, 0, 0] ![1, 0, 0, 0] 3 :=
  better_of_check (a := ![2, -8, 12, -8, 2, 0]) (by norm_num) (by decide +kernel) (by decide +kernel)
    fun _ => pos_a

/-- Q0, D1 to Q1, D0. -/
lemma better_Q0_D1 : Better 3 2 ![0, 0, 0, 0] ![1, 0, 0, 0]
    ![1, 0, 0, 0] ![0, 0, 0, 0] 2 :=
  better_of_check (a := ![4, -12, 12, -4, 0, 0]) (by norm_num) (by decide +kernel) (by decide +kernel)
    fun _ => pos_f

/-- Q0, D13 to Q1, D1. -/
lemma better_Q0_D13 : Better 3 2 ![0, 0, 0, 0] ![1, 0, 1, 0]
    ![1, 0, 0, 0] ![1, 0, 0, 0] 2 :=
  better_of_check (a := ![4, -12, 12, -4, 0, 0]) (by norm_num) (by decide +kernel) (by decide +kernel)
    fun _ => pos_f

/-- Q1, D1 to Q14, D0. -/
lemma better_Q1_D1 : Better 3 2 ![1, 0, 0, 0] ![1, 0, 0, 0]
    ![1, 0, 0, 1] ![0, 0, 0, 0] 2 :=
  better_of_check (a := ![4, -12, 12, -4, 0, 0]) (by norm_num) (by decide +kernel) (by decide +kernel)
    fun _ => pos_f

/-- Q1, D13 to Q14, D1. -/
lemma better_Q1_D13 : Better 3 2 ![1, 0, 0, 0] ![1, 0, 1, 0]
    ![1, 0, 0, 1] ![1, 0, 0, 0] 2 :=
  better_of_check (a := ![4, -12, 12, -4, 0, 0]) (by norm_num) (by decide +kernel) (by decide +kernel)
    fun _ => pos_f

/-- Q14, D123 to Q124, D13. -/
lemma better_Q14_D123 : Better 3 2 ![1, 0, 0, 1] ![1, 1, 1, 0]
    ![1, 1, 0, 1] ![1, 0, 1, 0] 2 :=
  better_of_check (a := ![6, -18, 20, -10, 2, 0]) (by norm_num) (by decide +kernel) (by decide +kernel)
    fun _ => pos_g

/-- Q124, Q124 to Q1234, Q14. -/
lemma better_Q124_Q124 : Better 3 3 ![1, 1, 0, 1] ![1, 1, 0, 1]
    ![1, 1, 1, 1] ![1, 0, 0, 1] 2 :=
  better_of_check (a := ![2, -8, 12, -8, 2, 0]) (by norm_num) (by decide +kernel) (by decide +kernel)
    fun _ => pos_a

/-- Q124, D123 to Q1234, D13. -/
lemma better_Q124_D123 : Better 3 2 ![1, 1, 0, 1] ![1, 1, 1, 0]
    ![1, 1, 1, 1] ![1, 0, 1, 0] 2 :=
  better_of_check (a := ![8, -26, 32, -18, 4, 0]) (by norm_num) (by decide +kernel) (by decide +kernel)
    fun _ => pos_h

end ChromaticTuranSecondLayer
