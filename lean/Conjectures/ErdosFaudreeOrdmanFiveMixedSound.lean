import Conjectures.ErdosFaudreeOrdmanFiveMixedProduct
import Conjectures.ErdosFaudreeOrdmanFiveMixedMaximum

/-!
# Soundness of a mixed leaf

Transfer the two integer inequalities to a real point of a
checked rectangle satisfying the lower bound on its penalty.
-/

namespace ErdosFaudreeOrdmanRectangle.Five.Mixed
open Grid Real
noncomputable section

variable {k : Kind} {a b c d v z r g : ℕ} {q h : ℝ}

theorem val_err (k : Kind) : error k = (err k : ℝ)/1000 := by
  cases k <;> norm_num [error,err]

theorem small_real (ok : smallOK k a d c r g) :
    val r*(42/1000)^2*val (min (2*capU a) (capW a d)) ≤
      error k ^ 2 * val g * val c * (3/10 - (42/1000)^2) := by
  have checked := (Nat.cast_le (α:=ℝ)).mpr ok
  have cut : cost^2 ≤ beta*Q := by decide
  push_cast [Nat.cast_sub cut] at checked
  rw [← val_cost,← show val beta = 3/10 by norm_num [val,beta,Q],val_err]
  unfold val
  push_cast
  have := q_pos
  field_simp
  linarith only [checked]

theorem large_real (lo : baseH ≤ c) (ok : largeOK k a d c r g v) :
    val r*val (upperMin a d v) ≤
      error k ^ 2 * val g * (val c - 42/1000 * (501/1000)) := by
  have checked := (Nat.cast_le (α:=ℝ)).mpr ok
  have cut : cost*topQ ≤ c*Q := (by decide : cost*topQ ≤ baseH*Q).trans (Nat.mul_le_mul_right _ lo)
  push_cast [Nat.cast_sub cut] at checked
  rw [← val_cost,← val_topQ,val_err]
  unfold val
  have := q_pos
  field_simp
  linarith only [checked]

theorem capU_le (ha : a ≤ Q) (lo : val a ≤ q) : 1-q ≤ val (capU a) := by
  rw [capU,val_sub _ _ ha,val_Q]
  linarith

theorem capW_le (lo : val a ≤ q) (hi : h ≤ val d) (minq : 2*q-1 ≤ h) :
    (1-2*q+h)/2 ≤ val (capW a d) := by
  have hp := q_pos
  have e : 2*a ≤ d+Q := by
    rw [← val_le,val_mul,val,val]
    push_cast
    unfold val at lo hi
    field_simp at lo hi ⊢
    linarith only [lo,hi,mul_le_mul_of_nonneg_right minq hp.le]
  rw [capW,val,le_div_iff₀ hp]
  apply up_mono (by norm_num : 0 < 2)
  push_cast [Nat.cast_sub e]
  unfold val at lo hi
  rw [div_le_iff₀ hp] at lo
  rw [le_div_iff₀ hp] at hi
  linarith only [lo,hi]

theorem lower_reward (k : Kind) (hq : 501/1000 ≤ q) : 0 ≤ k.high q := by
  refine le_trans ?_ (high_mono k hq)
  cases k <;> norm_num [Kind.high,Kind.init,Kind.mid]

theorem upper_reward (k : Kind) (lo : topQ ≤ b) (hi : b ≤ Q) (upper : q ≤ val b) :
    k.high q ≤ val (reward k (2*b-Q)) := by
  have low : 6000000 ≤ 2*b-Q := by unfold topQ at lo; unfold Q; omega
  have high : 2*b-Q ≤ Q := by omega
  have e : Q ≤ 2*b := by unfold topQ at lo; unfold Q; omega
  have z : (1 + ((2*b-Q : ℕ):ℝ)/Q)/2 = val b := by
    have hp := q_pos
    rw [Nat.cast_sub e,Nat.cast_mul,Nat.cast_ofNat,val]
    field_simp
    ring
  have h := (reward_bounds k _ low high).2
  rw [z,mul_comm] at h
  exact (high_mono k upper).trans ((le_div_iff₀ q_pos).mpr h)

theorem upper_minimum (ha : a ≤ Q) (hb : 0 < b) (lo : val a ≤ q) (up : q ≤ val b)
    (low : val c ≤ h) (hi : h ≤ val d) (minq : 2*q-1 ≤ h) (qh : q ≤ 1)
    (qp : 0 < q) (hv : 0 < lowerV b c) :
    min (maximum (1-q) (scale q h)) (maximum ((1-2*q+h)/2) (4*scale q h)) ≤
      val (upperMin a d (lowerV b c)) := by
  have vv := (scale_grid (h:=c) hb).trans (scale_le qp (val_nn c) up low)
  have vp := val_pos hv
  rw [upperMin,val_min]
  refine min_le_min ((maximum_mono (by linarith) (capU_le ha lo) vp vv).trans (upperT_le _ _ hv)) ?_
  have vv' : val (4*lowerV b c) ≤ 4*scale q h := by
    rw [val_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left vv (by norm_num)
  have p : 0 < 4*lowerV b c := by omega
  exact (maximum_mono (by linarith) (capW_le lo hi minq) (val_pos p) vv').trans (upperT_le _ _ p)

def Bounds (k : Kind) (q h : ℝ) :=
  0 < gap k q h ∧
  k.high q * (42/1000)^2 * min (2*(1-q)) ((1-2*q+h)/2) ≤
    error k ^ 2 * gap k q h * h * (3/10 - (42/1000)^2) ∧
  k.high q * min (maximum (1-q) (scale q h))
      (maximum ((1-2*q+h)/2) (4*scale q h)) ≤
    error k ^ 2 * gap k q h * (h - 42/1000 * (501/1000))

theorem sound (ok : test k z a b c d = true) (ha : topQ ≤ a) (hb : b ≤ Q)
    (hc : baseH ≤ c) (lo : val a ≤ q) (hi : q ≤ val b)
    (low : val c ≤ h) (high : h ≤ val d) (hm : minimum q ≤ h) :
    Bounds k q h := by
  have ab := val_le.mp (lo.trans hi)
  have ht := ha.trans ab
  have bp : 0 < b := lt_of_lt_of_le (by decide : 0 < topQ) ht
  have hq := (val_le.mpr ha).trans lo
  have qh := hi.trans (val_le.mpr hb)
  rw [val_topQ] at hq
  rw [val_Q] at qh
  have minq : 2*q-1 ≤ h := (le_max_left _ _).trans hm
  let H := lowerH a c
  let R := reward k (2*b-Q)
  have height : val H ≤ h := by
    rw [val_lower ha]
    exact max_le low ((minimum_mono lo).trans hm)
  have hH : baseH ≤ H := hc.trans (le_max_left _ _)
  have h0 := val_le.mpr hH
  rw [val_baseH] at h0
  obtain ⟨prod,lt,pos,s,l⟩ := test_spec ok (val_le.mp (height.trans high))
  have hr : k.high q ≤ val R := upper_reward k ht hb hi
  have hr0 := lower_reward k hq
  have gap_bound : val (z-R) ≤ gap k q h := by
    rw [gap,val_sub _ _ lt.le]
    exact sub_le_sub (product_lower ha lo height high prod) hr
  have gp := val_pos (Nat.sub_pos_of_lt lt)
  change 0 < val (z-R) at gp
  have gpos := gp.trans_le gap_bound
  have gap_pay := mul_le_mul_of_nonneg_left gap_bound (sq_nonneg (error k))
  refine ⟨gpos,?_,?_⟩
  · have up : min (2*(1-q)) ((1-2*q+h)/2) ≤ val (min (2*capU a) (capW a d)) := by
      rw [val_min,val_mul,Nat.cast_ofNat]
      exact min_le_min (mul_le_mul_of_nonneg_left (capU_le (ab.trans hb) lo)
        (by norm_num)) (capW_le lo high minq)
    refine le_trans ?_ ((small_real s).trans ?_)
    · exact (mul_le_mul_of_nonneg_left up (by positivity)).trans
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hr (sq_nonneg _)) (val_nn _))
    exact mul_le_mul_of_nonneg_right (mul_le_mul gap_pay height (val_nn H)
      (mul_nonneg (sq_nonneg _) gpos.le)) (by norm_num)
  have up := upper_minimum (ab.trans hb) bp lo hi height high minq qh (by linarith) pos
  refine le_trans ?_ ((large_real hH l).trans ?_)
  · exact (mul_le_mul_of_nonneg_left up hr0).trans (mul_le_mul_of_nonneg_right hr (val_nn _))
  exact mul_le_mul gap_pay (sub_le_sub height le_rfl) (by linarith)
    (mul_nonneg (sq_nonneg _) gpos.le)

end

end ErdosFaudreeOrdmanRectangle.Five.Mixed
