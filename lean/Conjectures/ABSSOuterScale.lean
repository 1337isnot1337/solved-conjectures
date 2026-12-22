import Conjectures.ABSSOuterOrder

/-! A single constant handles both degree ranges. -/

namespace ABSS.Outer
open Finset
open scoped Classical
noncomputable section

open Real Filter SimpleGraph

def Enough (d : ℝ) : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (F H : SimpleGraph V),
    F.CliqueFree 3 ∨ H.CliqueFree 3 → d^(1.8:ℝ) ≤ Fintype.card V →
    (F.maxDegree:ℝ) ≤ d → (H.maxDegree:ℝ) ≤ ((10:ℝ)^13)⁻¹*log d/d*Fintype.card V →
    Packs F.Adj H.Adj

def Suitable (C : ℝ) : Prop :=
  ∀ {n D d : ℝ}, 0 ≤ n → 1 ≤ d → d ≤ D → C*D*d/log (2+d) ≤ n →
    2+2*D*d < n ∨ (Enough d ∧ d^(1.8:ℝ) ≤ n ∧ D ≤ ((10:ℝ)^13)⁻¹*log d/d*n)

theorem envelope (done : Nibble) : ∃ C : ℝ, 0 < C ∧ Suitable C := by
  obtain ⟨t,good⟩ := eventually_atTop.1 ((oriented done).and log_scale)
  let C := max ((10:ℝ)^14) (5*log (2+t))
  have large : (10:ℝ)^14 ≤ C := le_max_left _ _
  refine ⟨C, (by norm_num : (0:ℝ) < 10^14).trans_le large, ?_⟩
  intro n D d nn one big size
  by_cases small : d ≤ t
  · exact Or.inl (room small (le_max_right _ _) one big size)
  obtain ⟨ok,hlog,len⟩ := good d (le_of_not_ge small)
  have dp := zero_lt_one.trans_le one
  have Dp := dp.trans_le big
  have size' := (div_le_iff₀ (logpos one)).mp size
  have cD := mul_le_mul_of_nonneg_right large (mul_nonneg Dp.le dp.le)
  refine Or.inr ⟨ok,?_,?_⟩
  · apply le_of_mul_le_mul_right _ (logpos one)
    linarith only [len,size',cD,mul_le_mul_of_nonneg_right big dp.le,
      mul_nonneg Dp.le dp.le]
  · rw [div_mul_eq_mul_div, le_div_iff₀ dp]
    linarith only [size',cD,mul_le_mul_of_nonneg_left hlog nn,mul_nonneg Dp.le dp.le]

end
end ABSS.Outer
