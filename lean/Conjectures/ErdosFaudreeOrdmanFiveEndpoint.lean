import Conjectures.ErdosFaudreeOrdmanFiveChoice

/-! The four tests at the center penalty 1+(s+t)/2, with the
strongest admissible second slack selected on each side. -/

namespace ErdosFaudreeOrdmanRectangle.Five.High
noncomputable section

def reply (k : Kind) (s : ℝ) := k.high ((1+s)/2)

def endpoint (s R t T A D : ℝ) : Prop :=
  let h := finish s t
  let p := A*((s+t)/2)
  Real.sqrt (small s R h) * Real.sqrt (small t T h) ≤ p ∧
  Real.sqrt (small s R h) * Real.sqrt (big t T h) ≤ p ∧
  Real.sqrt (big s R h) * Real.sqrt (small t T h) ≤ p ∧
  Real.sqrt (big s R h) * Real.sqrt (big t T h) ≤ p +
    D * (Real.sqrt (bonus s R h) * Real.sqrt (bonus t T h))

def Critical (k l : Kind) (cost error : ℕ) : Prop :=
  ∀ (s t : ℝ), Good s (reply k s) → Good t (reply l t) →
    endpoint s (reply k s) t (reply l t) ((cost:ℝ)/1000) ((error:ℝ)/1000)

structure Tests : Prop where
  gen15 : Critical .two .two 1530 200
  gen19 : Critical .two .two 1930 80
  gen20 : Critical .two .two 2050 25
  mix15 : Critical .two .triple 1530 265
  tri19 : Critical .triple .triple 1930 150

variable {s R t T A D : ℝ} {a b : Shape}

theorem finish_pay (s t : ℝ) : pay s t (finish s t) = (s+t)/2 := by
  unfold pay finish
  rw [max_eq_left (by linarith)]

theorem endpoint.checks (e : endpoint s R t T A D)
    (ha : selected s R (finish s t) a) (hb : selected t T (finish s t) b) :
    check s R t T A D (finish s t) a b := by
  unfold check fits
  rw [finish_pay]
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · simpa [value,slack] using e.1
  · rw [pick_value,slack,Real.sqrt_zero,zero_mul,mul_zero,add_zero]
    exact e.2.1
  · rw [pick_value,slack,Real.sqrt_zero,mul_zero,mul_zero,add_zero]
    exact e.2.2.1
  rw [pick_value,pick_value]
  exact e.2.2.2

theorem endpoint.swap (e : endpoint s R t T A D) : endpoint t T s R A D := by
  have h : finish t s = finish s t := by unfold finish; rw [add_comm t]
  simp only [endpoint,h,add_comm t s]
  exact ⟨(mul_comm _ _).trans_le e.1,(mul_comm _ _).trans_le e.2.2.1,
    (mul_comm _ _).trans_le e.2.1,by
      rw [mul_comm (Real.sqrt (big t T _)),mul_comm (Real.sqrt (bonus t T _))]
      exact e.2.2.2⟩

theorem endpoint.mono (e : endpoint s R t T A D) {B : ℝ} (h : A ≤ B) (p : 0 ≤ s+t) :
    endpoint s R t T B D := by
  have le := mul_le_mul_of_nonneg_right h (show 0 ≤ (s+t)/2 by positivity)
  exact ⟨e.1.trans le,e.2.1.trans le,e.2.2.1.trans le,e.2.2.2.trans (add_le_add_left le _)⟩

end
end ErdosFaudreeOrdmanRectangle.Five.High
