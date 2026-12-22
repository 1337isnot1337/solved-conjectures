import Conjectures.EightCycleQuadCount
import Conjectures.PCFProbTail
import Conjectures.PCFProbLocal
import Mathlib.Analysis.Complex.ExponentialBounds

namespace EightCycle.Boundary.Random
open Finset PCF
open scoped Classical
noncomputable section

variable {A B : Type}

def draw (C t : ℕ) (w : A × B → Fin ((t^64)^2)) (a : A) (b : B) :=
  (w (a,b)).val < C

variable {C t : ℕ}

theorem atom [NeZero t] (hc : C ≤ (t^64)^2) :
    prob (fun i : Fin ((t^64)^2) => i.val < C) = (C:ℝ)/((t:ℝ)^64)^2 := by
  let e : {i : Fin ((t^64)^2) // i.val < C} ≃ Fin C :=
    ⟨fun i => ⟨i.val.val,i.property⟩, fun i =>
      ⟨⟨i.val,i.isLt.trans_le hc⟩,i.isLt⟩, fun _ => rfl, fun _ => rfl⟩
  have h := Fintype.card_congr e
  rw [Fintype.card_subtype,Fintype.card_fin] at h
  have eq : prob (fun i : Fin ((t^64)^2) => i.val < C) =
      avg (fun i : Fin ((t^64)^2) => if i.val < C then 1 else 0) := by
    unfold prob
    congr 1
    funext i
    by_cases hi : i.val < C <;> simp [hi]
  rw [eq,avg_eq,← sum_filter,sum_const,nsmul_eq_mul,mul_one,h,
    Fintype.card_fin,Nat.cast_pow,Nat.cast_pow,inv_mul_eq_div]

theorem room (ht : 1 ≤ t) (hc : C ≤ t) : C ≤ (t^64)^2 := by
  rw [← pow_mul]
  refine hc.trans ?_
  simpa only [pow_one] using Nat.pow_le_pow_right ht (by decide : 1 ≤ 64*2)

end
end EightCycle.Boundary.Random
