import Conjectures.ErdosFaudreeOrdmanPacking

/-! The ordinary capped inequality applied to the masses xᵢ√rᵢ
already implies the weighted cap. The difference is a sum of squares
with coefficients proportional to one minus the capped score. -/

namespace ErdosFaudreeOrdmanRectangle
open Finset Matching
open scoped Classical
noncomputable section

def halfSum (a b : ℝ) := (Real.sqrt a + Real.sqrt b)^2 / 2

namespace Dual

variable {I C : Type} [Fintype I] {S : C → Finset I} {Y : I → I → ℝ}
    {x r : I → ℝ}

theorem capped_homogeneous (h : Dual S Y) (hx : ∀ i, 0 ≤ x i) :
    bilinear x (cut Y) x ≤ (∑ i, x i)^2 / 2 := by
  have hu : On univ x := ⟨hx,fun i _ => mem_univ i⟩
  have hn : bilinear (Matching.norm x) (cut Y) (Matching.norm x) ≤ 1/2 := by
    rcases hu.norm_law with hl|hl
    · exact capped (fun _ _ => le_min zero_le_one (mul_nonneg (by norm_num) (le_max_left _ _)))
        (fun _ _ => min_le_left _ _) (fun i j => by simp only [cut,h.sym i j])
        (fun i => by simp [cut,max_eq_left (h.diagonal i)]) h.clique_cap hl.nn hl.one
    simp [hl,bilinear]
  have hm := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hn hu.total) hu.total
  rw [← bscale',← bscale,hu.recover] at hm
  linarith only [hm]

private theorem pair (a b w : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hw : w ≤ 1) :
    halfSum a b * w + Real.sqrt a * Real.sqrt b ≤
      (a+b)/2 + 2*(Real.sqrt a * Real.sqrt b * w) := by
  unfold halfSum
  rw [add_sq,Real.sq_sqrt ha,Real.sq_sqrt hb]
  have q := sq_nonneg (Real.sqrt a-Real.sqrt b)
  rw [sub_sq,Real.sq_sqrt ha,Real.sq_sqrt hb] at q
  linarith only [mul_nonneg q (sub_nonneg.mpr hw)]

theorem weighted_cap (h : Dual S Y) (hx : ∀ i, 0 ≤ x i) (sx : ∑ i, x i = 1)
    (hr : ∀ i, 0 ≤ r i) :
    bilinear x (fun i j => halfSum (r i) (r j) * cut Y i j) x ≤ ∑ i, r i * x i := by
  let d (i : I) := x i * Real.sqrt (r i)
  have cap := h.capped_homogeneous (x:=d) (fun i => mul_nonneg (hx i) (Real.sqrt_nonneg _))
  have sum : bilinear x (fun i j => (r i+r j)/2) x = ∑ i, r i * x i := by
    calc
      _ = ∑ i, ∑ j, ((r i*x i)*x j/2 + x i*(r j*x j)/2) := by
        simp only [bilinear,mul_sum]
        exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      _ = _ := by
        simp only [sum_add_distrib,← sum_div,← mul_sum,sx,mul_one,← sum_mul,one_mul]
        ring
  have key : bilinear x (fun i j => halfSum (r i) (r j) * cut Y i j) x + (∑ i, d i)^2 ≤
      bilinear x (fun i j => (r i+r j)/2) x + 2 * bilinear d (cut Y) d := by
    rw [pow_two,sum_mul]
    simp only [bilinear,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    unfold d
    linarith only [mul_le_mul_of_nonneg_left (pair (r i) (r j) (cut Y i j)
      (hr i) (hr j) (min_le_left _ _)) (mul_nonneg (hx i) (hx j))]
  linarith only [sum,key,cap]

end Dual
end
end ErdosFaudreeOrdmanRectangle
