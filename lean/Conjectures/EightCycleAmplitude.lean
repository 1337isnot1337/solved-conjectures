import Conjectures.EightCycleCone

namespace EightCycle.Base
open Finset
noncomputable section

open scoped Classical
open Function
variable {C K F X Y U V M : Type*} {b n m k l D R L p q r t : ℕ}
variable {Z : Type*} {x y z : Z} {i j h : C} {l₁ l₂ : List C}

def amp (n : ℕ) := 8*(n+1)^2

theorem reflect_bound (i : Fin n) (v : ℤ × ℤ) {B : ℤ}
    (hx : |v.1| ≤ B) (hy : |v.2| ≤ B) :
    |(reflect (i.val : ℤ) v).1| ≤ (amp n : ℤ)*B ∧
    |(reflect (i.val : ℤ) v).2| ≤ (amp n : ℤ)*B := by
  have hb := (abs_nonneg _).trans hx
  have hi : |(i.val : ℤ)| ≤ n := by
    rw [abs_of_nonneg (by positivity : (0 : ℤ) ≤ i.val)]
    exact_mod_cast i.isLt.le
  let d := v.2-(i.val : ℤ)*v.1
  let u := v.1+6*d
  have hd : |d| ≤ (n+1 : ℤ)*B := by
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,add_mul,one_mul,add_comm _ B]
    exact add_le_add hy (mul_le_mul hi hx (abs_nonneg _) (by positivity))
  have hu : |u| ≤ 7*((n+1 : ℤ)*B) := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_of_pos (by decide : (0 : ℤ) < 6)]
    have ht := mul_nonneg (Int.natCast_nonneg n) hb
    linarith
  change |u| ≤ _ ∧ |(i.val : ℤ)*u-d| ≤ _
  simp only [amp,Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_ofNat,Nat.cast_one]
  have ht := mul_nonneg (Int.natCast_nonneg n) hb
  have hq := mul_nonneg (sq_nonneg (n : ℤ)) hb
  constructor
  · linarith
  · apply (abs_sub _ _).trans
    rw [abs_mul]
    have hs := mul_le_mul hi hu (abs_nonneg _) (Int.natCast_nonneg n)
    linarith

def scale (n : ℕ) := amp n ^ 8
def modulus (n : ℕ) := 2*scale n + 1

theorem short_bound (a : List (Fin n)) (ha : a.length ≤ 8) :
    |(ray a).1| ≤ (scale n : ℤ) ∧ |(ray a).2| ≤ (scale n : ℤ) := by
  have hs (b : List (Fin n)) :
      |(ray b).1| ≤ (amp n : ℤ)^b.length ∧ |(ray b).2| ≤ (amp n : ℤ)^b.length := by
    induction b with
    | nil => simp [ray]
    | cons i l ih =>
      rw [ray,List.length_cons,pow_succ']
      exact reflect_bound i _ ih.1 ih.2
  have ht : (amp n : ℤ)^a.length ≤ (scale n : ℤ) := by
    unfold scale
    rw [Nat.cast_pow]
    exact pow_le_pow_right₀ (by have : 0 < amp n := by unfold amp; positivity
                                exact_mod_cast this) ha
  exact ⟨(hs a).1.trans ht,(hs a).2.trans ht⟩

end
end EightCycle.Base
