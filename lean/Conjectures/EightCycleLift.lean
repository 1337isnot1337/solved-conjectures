import Conjectures.EightCycleCodes

namespace EightCycle.Copies
open Finset
noncomputable section

open scoped Classical
open Function
variable {u p b n k l : ℕ} {I J F : Type*}


variable [Fintype J] {X Y : J → Vector k u}

def channel (X Y : J → Vector k u) (i : Option (Fin k)) (a : Digits k) :=
  ∑ j, weight (X j) i * code (Y j) a

theorem channel_small (hu : 0 < u) (hp : Fintype.card J * u^(k+1) < p)
    (X Y : J → Vector k u) (i : Option (Fin k)) (a : Digits k) : channel X Y i a < p := by
  apply lt_of_le_of_lt _ hp
  calc
    _ ≤ ∑ _ : J, u^(k+1) := by
      refine sum_le_sum fun j _ => ?_
      rw [pow_succ]
      have hw : weight (X j) i ≤ u^k := by
        cases i with
        | none => exact Nat.one_le_iff_ne_zero.mpr (pow_ne_zero _ (Nat.ne_of_gt hu))
        | some i => exact (X j i).isLt.le
      exact Nat.mul_le_mul hw (code_lt hu _ _).le
    _ = _ := by simp

variable [Fact p.Prime]

theorem lift_probe (hu : 0 < u) (hp : Fintype.card J * u^(k+1) < p)
    (h : act (probe p X) (encode p Y) = act (probe p X) (encode p X))
    (i : Option (Fin k)) (a : Digits k) : channel X Y i a = channel X X i a := by
  have he : (channel X Y i a : ZMod p) = (channel X X i a : ZMod p) := by
    simp only [channel,Nat.cast_sum,Nat.cast_mul]
    exact congrFun h (i,a)
  have hv := congrArg ZMod.val he
  rwa [ZMod.val_natCast_of_lt (channel_small hu hp _ _ _ _),
    ZMod.val_natCast_of_lt (channel_small hu hp _ _ _ _)] at hv

omit [Fact p.Prime] in
theorem unpack (hu : 0 < u) {a b : J → ℕ} (ha : ∀ j, a j < u^l) (hb : ∀ j, b j < u^l)
    (v : J → ℕ)
    (h : ∀ i : Fin l, ∑ j, v j * digit u (a j) i.val = ∑ j, v j * digit u (b j) i.val) :
    ∑ j, v j * a j = ∑ j, v j * b j := by
  have expand (c : J → ℕ) (hc : ∀ j, c j < u^l) :
      ∑ i : Fin l, u^i.val * ∑ j, v j * digit u (c j) i.val = ∑ j, v j * c j := by
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    simp only [mul_left_comm (u^_ : ℕ) (v j),← mul_sum,reassemble hu (hc j)]
  rw [← expand a ha,← expand b hb]
  exact sum_congr rfl fun i _ => congrArg (u^i.val * ·) (h i)

end
end EightCycle.Copies
