import Conjectures.EightCycleDuplicate

namespace EightCycle
open Finset
open scoped Classical
noncomputable section

variable {X Y : Type} {G : SimpleGraph X} {H : SimpleGraph Y} {i j k l n m h : ℕ}

namespace Repeat

theorem order {v d t E : ℕ} (pos : 0 < v) (hv : v ≤ n) (ht : 0 < t)
    (dense : v*d ≤ t*E) (hm : 2*t*m ≤ n*d) : m ≤ (n/v)*E := by
  have lt : n < (n/v+1)*v := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self _)
  have one : 1 ≤ n/v := (Nat.le_div_iff_mul_le pos).mpr (by simpa)
  have size : n ≤ 2*(n/v)*v :=
    lt.le.trans (Nat.mul_le_mul_right _ (by omega))
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 2*t by omega)
  calc
    _ ≤ n*d := hm
    _ ≤ (2*(n/v)*v)*d := Nat.mul_le_mul_right _ size
    _ = (2*(n/v))*(v*d) := by rw [mul_assoc]
    _ ≤ (2*(n/v))*(t*E) := Nat.mul_le_mul_left _ dense
    _ = _ := by ring

theorem padded [Fintype X] (G : SimpleGraph X) (n : ℕ) :
    ∃ k l, Fintype.card (Site X k l) = n ∧
      (n/Fintype.card X)*G.edgeFinset.card ≤ (bank G k l).edgeFinset.card := by
  let v := Fintype.card X
  refine ⟨n/v,n-(n/v)*v,?_,copies_count _ _ _⟩
  rw [copies_size]
  exact Nat.add_sub_of_le (Nat.div_mul_le_self n v)

end Repeat

end
end EightCycle
