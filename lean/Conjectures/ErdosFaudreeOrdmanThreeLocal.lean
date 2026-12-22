import Conjectures.ErdosFaudreeOrdmanThreeCosts
import Conjectures.ErdosFaudreeOrdmanSlopeEnd

namespace ErdosFaudreeOrdmanRectangle.Three
open Finset Matching
noncomputable section

open Lift Packing
variable {Y : Mask → Mask → ℝ} {x : Mask → ℝ}

theorem local_form (h : Dual (masks 3) Y) (c : Fin 3)
    (hx : On (masks 3 c) x) : bilinear x (localScore Y) x ≤ 0 := by
  have cl : Clique (masks 3) (masks 3 c) := fun _ hi _ hj => ⟨c,hi,hj⟩
  have star := single h cl hx {c}
  rw [← added h c hx] at star
  have slope := h.slope_two hx.nn (fun i j hi hj => cl i (hx.mem i hi) j (hx.mem j hj))
  have eq : bilinear x (localScore Y) x =
      31/32 * (bilinear x Y x + 12/31 * bilinear x (edgeTerm Y) x) +
      1/32 * bilinear x (fun i j => Y i j + max 0 (Y i j - 5858/10000)) x := by
    simp only [bilinear,localScore,surcharge,mul_sum,← sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  linarith only [eq,star,slope]

theorem all_form (h : Dual (masks 3) Y) (hx : ∀ i, 0 ≤ x i) :
    bilinear x (allScore Y) x ≤ 0 := by
  have labels : (∑ c, bilinear (fun i => x i * label i c) (localScore Y)
      (fun i => x i * label i c)) ≤ 0 :=
    sum_nonpos fun c _ => local_form h c (label_on hx c)
  rw [gram_sum] at labels
  have rest := h.slope_two (x:=fun i => x i * extra i)
    (fun i => mul_nonneg (hx i) (extra_nn i))
    (fun i j hi hj => extra_clique i j (pos_of_mul_pos_right hi (hx i))
      (pos_of_mul_pos_right hj (hx j)))
  refine le_trans (le_of_eq ?_) (add_nonpos labels rest)
  simp only [bilinear,allScore,surcharge,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem three_bound (h : Dual (masks 3) Y) (hx : ∀ i, 0 ≤ x i) (sx : ∑ i, x i = 1) :
    bilinear x Y x / 2 ≤ 3/56 := by
  have hc : bilinear x (cut Y) x ≤ 1/2 :=
    capped (fun _ _ => le_min zero_le_one (mul_nonneg (by norm_num) (le_max_left _ _)))
      (fun _ _ => min_le_left _ _) (fun i j => by simp only [cut,h.sym i j])
      (fun i => by simp [cut,max_eq_left (h.diagonal i)]) h.clique_cap hx sx
  have est : bilinear x Y x - 3/14 * bilinear x (cut Y) x ≤ bilinear x (allScore Y) x := by
    simp only [bilinear,mul_sum,← sum_sub_distrib]
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    linarith only [mul_le_mul_of_nonneg_left (cost_pair h i j) (mul_nonneg (hx i) (hx j))]
  linarith only [hc,est,all_form h hx]

end
end ErdosFaudreeOrdmanRectangle.Three
