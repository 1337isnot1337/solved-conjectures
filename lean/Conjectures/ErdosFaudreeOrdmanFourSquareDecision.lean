import Conjectures.ErdosFaudreeOrdmanFourSquareRules

/-! Meaning of the numerical tests for outside rows. -/

namespace ErdosFaudreeOrdmanRectangle.Four.Cycle
open Finset Lift
noncomputable section

def SingleTest (leaf : Bool) (e : Cross) (rate : ℕ) :=
  ∃ T : Tree, T.test (singleRows leaf e) (singleGoal leaf) rate axes = true

def PairTest (leaf : Bool) (floor : ℕ) (e : Cross) (rate : ℕ) :=
  ∃ T : Tree, T.test (pairRows leaf floor e) (pairGoal leaf) rate axes = true

variable {B : Board} {U V v : Vec} {m p : ℝ} {leaf : Bool} {floor rate : ℕ} {e : Cross}

theorem gains_value (hv : Equilibrium B v m) (U : Vec) :
    weight v (gains U) = 20*(7*weight v U-1) := by
  calc
    _ = ∑ j, 20*(7*(v j*U j)-v j) := sum_congr rfl fun j _ => by unfold gains; ring
    _ = _ := by rw [← mul_sum,sum_sub_distrib,← mul_sum,hv.one,weight]

theorem SingleTest.bound (t : SingleTest leaf e rate) (g : Good B) (hv : Equilibrium B v m)
    (h : Outside B U leaf) (a : Trigger B e) :
    weight v U ≤ 1/7 + ((rate:ℝ)-9)/20 * (1/7-m) := by
  obtain ⟨_,pass⟩ := t
  have b := Tree.correct hv (single_ok (V:=0) (p:=0) g h a) (single_eval h)
    (fun _ => by linarith only [square_max g hv]) (initial_span hv.nn) pass
  rw [gains_value hv] at b
  linarith only [b]

theorem PairTest.bound (t : PairTest leaf floor e rate) (g : Good B) (hv : Equilibrium B v m)
    (h : Together B U V p leaf floor) (a : Trigger B e) :
    weight v U + weight v V ≤ 2/7 + ((rate:ℝ)-9)/20 * (1/7-m) := by
  obtain ⟨_,pass⟩ := t
  have b := Tree.correct hv (pair_ok g h a) (pair_eval h)
    (fun _ => by linarith only [square_max g hv]) (initial_span hv.nn) pass
  have sum : weight v (gains U + gains V) = weight v (gains U) + weight v (gains V) := by
    simp [weight,mul_add,sum_add_distrib]
  rw [sum,gains_value hv,gains_value hv] at b
  linarith only [b]

end
end ErdosFaudreeOrdmanRectangle.Four.Cycle
