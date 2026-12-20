import Conjectures.ErdosFaudreeOrdmanFiveMixedCheck

/-!
# Lower bounding the product across a mixed rectangle

After clipping at 2q, the product is a concave quadratic up
to the join and then increasing. The left endpoint and the
clipped join suffice for the lower bound.
-/

namespace ErdosFaudreeOrdmanRectangle.Five.Mixed
open Grid Real
noncomputable section

variable {a b c d z : ℕ} {q h : ℝ}

theorem minimum_mono : Monotone minimum := by
  intro x y xy
  exact max_le_max (by linarith) (by linarith)

theorem val_floor (ha : topQ ≤ a) : val (floorH a) = minimum (val a) := by
  unfold topQ at ha
  have u : Q ≤ 2*a := by unfold Q; omega
  have v : Q/3 ≤ a := by unfold Q; omega
  rw [floorH,val_max,val_sub _ _ u,val_sub _ _ v,val_Q,val_mul]
  norm_num [minimum,val,Q]

theorem val_lower (ha : topQ ≤ a) : val (lowerH a c) = max (val c) (minimum (val a)) := by
  rw [lowerH,val_max,val_floor ha]

theorem minimum_nn (ha : topQ ≤ a) : 0 ≤ minimum (val a) := by
  rw [← val_floor ha]
  exact val_nn _

theorem val_join (ha : topQ ≤ a) :
    val (4*a-Q-floorH a) = 4*val a-1-minimum (val a) := by
  have u : Q ≤ 4*a := by unfold topQ at ha; unfold Q; omega
  have v : floorH a ≤ 4*a-Q := by unfold topQ at ha; unfold floorH Q; omega
  rw [val_sub _ _ v,val_sub _ _ u,val_Q,val_mul,val_floor ha]
  norm_num

private theorem val_trunc (a b : ℕ) : val (a-b) = max 0 (val a - val b) := by
  rcases le_total b a with h|h
  · rw [val_sub _ _ h,max_eq_right (sub_nonneg.mpr (val_le.mpr h))]
  rw [Nat.sub_eq_zero_of_le h,max_eq_left (sub_nonpos.mpr (val_le.mpr h))]
  simp [val]

def curve (q h : ℝ) := h*max (minimum q) (4*q-1-h)

theorem eval_le (ha : topQ ≤ a) (e : z^2 ≤ evalProd a b) :
    val z ^ 2 ≤ curve (val a) (val b) := by
  have u : Q ≤ 4*a := by unfold topQ at ha; unfold Q; omega
  have h := val_le.mpr e
  rw [evalProd,val_mul,val_max,val_floor ha,val_trunc,val_sub _ _ u,val_mul,val_Q,
    ← max_assoc,max_eq_left (minimum_nn ha)] at h
  push_cast at h
  unfold curve
  unfold val at h ⊢
  push_cast at h
  have hp := q_pos
  field_simp at h ⊢
  exact h

private theorem held {l r m x z : ℝ} (hm : 0 ≤ m) (lo : l ≤ x) (hi : x ≤ r)
    (a : z ≤ l*max m (4*q-1-l))
    (b : z ≤ max l (min r (4*q-1-m))*max m (4*q-1-max l (min r (4*q-1-m)))) :
    z ≤ x * max m (4*q-1-x) := by
  let t := max l (min r (4*q-1-m))
  change z ≤ t*max m (4*q-1-t) at b
  rcases le_total (4*q-1-m) x with after|before
  · have tx : t ≤ x := max_le lo ((min_le_right _ _).trans after)
    have tj : 4*q-1-m ≤ t := (le_min (after.trans hi) le_rfl).trans (le_max_right _ _)
    rw [max_eq_left (by linarith : 4*q-1-t ≤ m)] at b
    rw [max_eq_left (by linarith : 4*q-1-x ≤ m)]
    exact b.trans (mul_le_mul_of_nonneg_right tx hm)
  have xt : x ≤ t := (le_min hi before).trans (le_max_right _ _)
  have jt : t ≤ 4*q-1-m := max_le (lo.trans before) (min_le_right _ _)
  rw [max_eq_right (by linarith : m ≤ 4*q-1-l)] at a
  rw [max_eq_right (by linarith : m ≤ 4*q-1-t)] at b
  rw [max_eq_right (by linarith : m ≤ 4*q-1-x)]
  rcases le_total (l+x) (4*q-1) with inc|dec
  · linarith only [a,mul_nonneg (sub_nonneg.mpr lo) (sub_nonneg.mpr inc)]
  linarith only [b,mul_nonneg (sub_nonneg.mpr xt)
    (show 0 ≤ x+t-(4*q-1) by linarith only [lo,xt,dec])]

theorem clipped (q h : ℝ) : product q h = curve q (min h (2*q)) := by
  unfold curve product
  rcases le_total h (2*q) with low|high
  · rw [min_eq_left low]
  have e : 2*q-1 ≤ minimum q := le_max_left _ _
  rw [min_eq_right high,max_eq_left (by linarith : 4*q-1-h ≤ minimum q),
    max_eq_left (by linarith : 4*q-1-2*q ≤ minimum q)]

theorem product_lower (ha : topQ ≤ a) (left : val a ≤ q) (lo : val c ≤ h)
    (hi : h ≤ val d) (checked : z^2 ≤ lowerProd a c d) :
    val z ≤ √(product q h) := by
  have nh := (val_nn c).trans lo
  have positive := val_nn a
  have nn : 0 ≤ product q h := mul_nonneg (le_min nh (by linarith))
    (le_trans ((minimum_nn ha).trans (minimum_mono left)) (le_max_left _ _))
  rw [le_sqrt (val_nn z) nn]
  have mono : product (val a) h ≤ product q h := by
    exact mul_le_mul (min_le_min le_rfl (by linarith))
      (max_le_max (minimum_mono left) (by linarith)) ((minimum_nn ha).trans (le_max_left _ _))
      (le_min nh (by linarith))
  refine le_trans ?_ mono
  rw [clipped]
  have bound := le_min_iff.mp checked
  have l := eval_le ha bound.1
  have j := eval_le ha (le_min_iff.mp bound.2).2
  simp only [val_min,val_mul,val_max,val_join ha,Nat.cast_ofNat] at l j
  exact held (minimum_nn ha) (min_le_min lo le_rfl) (min_le_min hi le_rfl) l j

end

end ErdosFaudreeOrdmanRectangle.Five.Mixed
