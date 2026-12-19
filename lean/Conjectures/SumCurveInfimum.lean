import Conjectures.SumCurveMass

namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}
open Rohrbach

/-- A probability vector extended by zero. -/
structure Law (n : ℕ) (w : ℕ → ℝ) : Prop extends Profile n w where
  length : 0 < n
  mass : total n w = 1

def Caps (n : ℕ) (w : ℕ → ℝ) (a : ℝ) :=
  ∀ s, (n:ℝ)*Rohrbach.square w s ≤ a

def bounds : Set ℝ := {a | ∃ n w, Law n w ∧ Caps n w a}

def height := sInf bounds

theorem unit_law : Law 1 (fun i => if i=0 then 1 else 0) := by
  refine ⟨⟨fun i => by split <;> norm_num,?_⟩,by decide,by simp [total]⟩
  intro i hi
  simp [show i ≠ 0 by omega]

theorem first_bound : 1 ∈ bounds := by
  refine ⟨1,_,unit_law,fun s => ?_⟩
  by_cases h : s=0
  · simp [h,Rohrbach.square]
  rw [unit_law.toProfile.last (by omega : 2*1 ≤ s+1)]
  simp

theorem Law.area (h : Law n w) : total (2*n) (Rohrbach.square w) = 1 := by
  rw [h.toProfile.total_square,h.mass,one_pow]

theorem average_le (ha : a ∈ bounds) : 1/2 ≤ a := by
  obtain ⟨n,w,h,hb⟩ := ha
  have hl := sum_le_sum (s:=range (2*n)) (fun i _ => hb i)
  rw [← mul_sum,← total,h.area,sum_const,card_range,nsmul_eq_mul] at hl
  push_cast at hl
  have := h.length
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < (n:ℝ))).mp
  linarith only [hl]

theorem height_le (ha : a ∈ bounds) : height ≤ a := csInf_le ⟨1/2,fun _ => average_le⟩ ha

theorem height_pos : 0 < height := by
  have h : 1/2 ≤ height := le_csInf ⟨_,first_bound⟩ (fun _ => average_le)
  linarith

def threshold := Real.sqrt (2/height)

theorem threshold_pos : 0 < threshold :=
  Real.sqrt_pos_of_pos (div_pos (by norm_num) height_pos)

theorem threshold_sq : threshold^2 = 2/height :=
  Real.sq_sqrt (div_nonneg (by norm_num) height_pos.le)

end
end SumCurve
