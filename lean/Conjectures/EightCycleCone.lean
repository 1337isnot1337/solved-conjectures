import Conjectures.EightCycleReflect

namespace EightCycle.Base
open Finset
noncomputable section

open scoped Classical
open Function
variable {C K F X Y U V M : Type*} {b n m k l D R L p q r t : ℕ}
variable {Z : Type*} {x y z : Z} {i j h : C} {l₁ l₂ : List C}

def cone (a : ℤ) (v : ℤ × ℤ) := 2*|v.2-a*v.1| < |v.1|

theorem cones {a b : ℤ} {v : ℤ × ℤ} (h : cone a v) (hn : a ≠ b) :
    |v.1| < 2*|v.2-b*v.1| := by
  have ht := abs_sub (v.2-b*v.1) (v.2-a*v.1)
  rw [sub_sub_sub_cancel_left,← sub_mul,abs_mul] at ht
  have hs := mul_le_mul_of_nonneg_right (Int.one_le_abs (sub_ne_zero.mpr hn)) (abs_nonneg v.1)
  rw [one_mul] at hs
  unfold cone at h
  omega

theorem enters (a : ℤ) (v : ℤ × ℤ) (h : |v.1| < 2*|v.2-a*v.1|) :
    cone a (reflect a v) := by
  let d := v.2-a*v.1
  let w := v.1+6*d
  have hs := abs_sub w v.1
  have ht : w-v.1 = 6*d := add_sub_cancel_left _ _
  rw [ht,abs_mul,abs_of_pos (by decide : (0 : ℤ) < 6)] at hs
  change 2*|(a*w-d)-a*w| < |w|
  rw [sub_right_comm,sub_self,zero_sub,abs_neg]
  have hd := abs_nonneg d
  change |v.1| < 2*|d| at h
  omega

def ray {n : ℕ} : List (Fin n) → ℤ × ℤ
  | [] => (0,1)
  | i::l => reflect i.val (ray l)

theorem ray_cone (i : Fin n) (l : List (Fin n)) (h : Good (i::l)) : cone i.val (ray (i::l)) := by
  induction l generalizing i with
  | nil => simp [cone,ray,reflect]
  | cons j l ih =>
    rw [Good] at h
    apply enters
    apply cones (ih j h.2)
    exact_mod_cast (show j.val ≠ i.val from fun he => h.1 (Fin.ext he.symm))

theorem ray_ne (i : Fin n) (l : List (Fin n)) (h : Good (i::l)) : ray (i::l) ≠ ray ([] : List (Fin n)) := by
  intro he
  have hc := ray_cone i l h
  rw [he] at hc
  simp [cone,ray] at hc

theorem ray_head {i j : Fin n} {a b : List (Fin n)} (ha : Good (i::a)) (hb : Good (j::b))
    (he : ray (i::a) = ray (j::b)) : i = j := by
  by_contra h
  have h' : (i.val : ℤ) ≠ j.val := by exact_mod_cast (show i.val ≠ j.val from mt Fin.ext h)
  have ht := cones (ray_cone i a ha) h'
  rw [he] at ht
  exact (ray_cone j b hb).not_ge ht.le

theorem ray_inj {a b : List (Fin n)} (ha : Good a) (hb : Good b)
    (he : ray a = ray b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons j b => exact (ray_ne j b hb he.symm).elim
  | cons i a ih =>
    cases b with
    | nil => exact (ray_ne i a ha he).elim
    | cons j b =>
      obtain rfl := ray_head ha hb he
      exact congrArg (List.cons i) (ih ha.tail hb.tail ((invol (i.val : ℤ)).injective he))

end
end EightCycle.Base
