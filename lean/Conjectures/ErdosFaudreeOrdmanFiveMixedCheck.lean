import Conjectures.ErdosFaudreeOrdmanFiveMixedData
import Conjectures.ErdosFaudreeOrdmanFiveReward
import Conjectures.ErdosFaudreeOrdmanFiveTree

/-!
# Integer leaf tests for a high and a low demand

All grid arithmetic is on natural numbers. The leaf supplies
a lower bound z for the square root in the gap. The checker
verifies the square directly.
-/

namespace ErdosFaudreeOrdmanRectangle.Five.Mixed
open Grid

def topQ : ℕ := 1503000000
def baseH : ℕ := 500000000
def cost : ℕ := 126000000
def beta : ℕ := 900000000

def err (k : Kind) : ℕ := if k = .triple then 150 else 265

def floorH (a : ℕ) := max (2*a-Q) (a-Q/3)

def lowerH (a c : ℕ) := max c (floorH a)

def evalProd (a h : ℕ) := h * max (floorH a) (4*a-Q-h)

def lowerProd (a h d : ℕ) :=
  let left := min h (2*a)
  let right := min d (2*a)
  let join := 4*a-Q-floorH a
  min (evalProd a left) (min (evalProd a right) (evalProd a (max left (min right join))))

def capU (a : ℕ) := Q-a
def capW (a d : ℕ) := up (d+Q-2*a) 2

def lowerV (b h : ℕ) := 153^2*h*Q/(40000*b)

def upperT (u v : ℕ) :=
  if cost*Q ≤ 4*u*v then up (cost*u) Q
  else up ((cost*Q+4*u*v)^2) (16*v*Q^2)

def upperMin (a d v : ℕ) := min (upperT (capU a) v) (upperT (capW a d) (4*v))

def smallOK (k : Kind) (a d h r g : ℕ) :=
  r*cost^2*min (2*capU a) (capW a d)*1000000 ≤
    err k^2*g*h*(beta*Q-cost^2)

def largeOK (k : Kind) (a d h r g v : ℕ) :=
  r*upperMin a d v*Q*1000000 ≤ err k^2*g*(h*Q-cost*topQ)

instance (k : Kind) (a d h r g : ℕ) : Decidable (smallOK k a d h r g) := by
  unfold smallOK
  infer_instance

instance (k : Kind) (a d h r g v : ℕ) : Decidable (largeOK k a d h r g v) := by
  unfold largeOK
  infer_instance

def test (k : Kind) (z a b c d : ℕ) : Bool :=
  let h := lowerH a c
  let r := reward k (2*b-Q)
  let v := lowerV b h
  decide (d < h) || (decide (z^2 ≤ lowerProd a h d) && decide (r < z) &&
    decide (0 < v) && decide (smallOK k a d h r (z-r)) &&
      decide (largeOK k a d h r (z-r) v))

theorem test_spec {k : Kind} {z a b c d : ℕ}
    (ok : test k z a b c d = true) (hd : lowerH a c ≤ d) :
    let h := lowerH a c
    let r := reward k (2*b-Q)
    let v := lowerV b h
    z^2 ≤ lowerProd a h d ∧ r < z ∧ 0 < v ∧ smallOK k a d h r (z-r) ∧
      largeOK k a d h r (z-r) v := by
  simpa only [test,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq,
    not_lt.mpr hd,false_or,and_assoc] using ok

noncomputable def val (a : ℕ) := (a:ℝ)/Q

theorem val_nn (a : ℕ) : 0 ≤ val a := div_nonneg (Nat.cast_nonneg _) q_pos.le

theorem val_pos {a : ℕ} (ha : 0 < a) : 0 < val a :=
  div_pos (by exact_mod_cast ha) q_pos

theorem val_le {a b : ℕ} : val a ≤ val b ↔ a ≤ b := by
  rw [val,val,div_le_div_iff_of_pos_right q_pos,Nat.cast_le]

theorem val_min (a b : ℕ) : val (min a b) = min (val a) (val b) := by
  rcases le_total a b with h|h
  · rw [min_eq_left h,min_eq_left (val_le.mpr h)]
  rw [min_eq_right h,min_eq_right (val_le.mpr h)]

theorem val_max (a b : ℕ) : val (max a b) = max (val a) (val b) := by
  rcases le_total a b with h|h
  · rw [max_eq_right h,max_eq_right (val_le.mpr h)]
  rw [max_eq_left h,max_eq_left (val_le.mpr h)]

theorem val_sub (a b : ℕ) (h : b ≤ a) : val (a-b) = val a - val b := by
  rw [val,val,val,Nat.cast_sub h,sub_div]

theorem val_mul (n a : ℕ) : val (n*a) = (n:ℝ)*val a := by
  rw [val,val,Nat.cast_mul,mul_div_assoc]

theorem val_Q : val Q = 1 := div_self q_ne

theorem val_topQ : val topQ = 501/1000 := by norm_num [val,topQ,Q]
theorem val_baseH : val baseH = 1/6 := by norm_num [val,baseH,Q]
theorem val_cost : val cost = 42/1000 := by norm_num [val,cost,Q]

end ErdosFaudreeOrdmanRectangle.Five.Mixed
