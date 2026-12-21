import Conjectures.EightCycleAmplitude

namespace EightCycle.Base
open Finset
noncomputable section

open scoped Classical
open Function
variable {C K F X Y U V M : Type*} {b n m k l D R L p q r t : ℕ}
variable {Z : Type*} {x y z : Z} {i j h : C} {l₁ l₂ : List C}

theorem small_cast {a b : ℤ} (ha : |a| ≤ (scale n : ℤ)) (hb : |b| ≤ (scale n : ℤ))
    (he : (a : ZMod (modulus n)) = b) : a = b := by
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub a b _).mp he
  symm
  apply sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd ?_)
  rw [Int.natAbs_natCast]
  have ht : |b-a| < (modulus n : ℤ) := by
    apply lt_of_le_of_lt (abs_sub b a)
    unfold modulus
    push_cast
    omega
  rw [← Int.natCast_natAbs] at ht
  exact_mod_cast ht

instance mod_ne_zero (n : ℕ) : NeZero (modulus n) := ⟨by unfold modulus;omega⟩

abbrev Ground (n : ℕ) := Bool × State (ZMod (modulus n))

def slide (i : Fin n) (x : Ground n) : Ground n := (!x.1,move i.val x.2)

def reduceVec (n : ℕ) (v : ℤ × ℤ) : ZMod (modulus n) × ZMod (modulus n) := (v.1,v.2)

theorem read_ray (x : Ground n) (a : List (Fin n)) :
    (walk slide x a).2.val (0,1) = x.2.val (reduceVec n (ray a)) := by
  induction a generalizing x with
  | nil => simp [walk,reduceVec,ray]
  | cons i a ih =>
    rw [walk,ih,ray]
    change x.2.val (reflect i.val (reduceVec n (ray a))) = _
    simp [reduceVec,reflect]

theorem lift_ray (x : Ground n) {a b : List (Fin n)}
    (ha : a.length ≤ 8) (hb : b.length ≤ 8) (he : walk slide x a = walk slide x b) :
    ray a = ray b := by
  have ht : x.2.val (reduceVec n (ray a)) = x.2.val (reduceVec n (ray b)) := by
    rw [← read_ray,← read_ray,he]
  have hs := x.2.property.1 ht
  obtain ⟨h₁,h₂⟩ := short_bound a ha
  obtain ⟨h₃,h₄⟩ := short_bound b hb
  exact Prod.ext (small_cast h₁ h₃ (congrArg Prod.fst hs))
    (small_cast h₂ h₄ (congrArg Prod.snd hs))

def frame (n : ℕ) : Frame (Fin n) (Ground n) where
  step := slide
  turn _ _ := Prod.ext (Bool.not_not _) (undo _ _)
  tint := Prod.fst
  color _ _ := Bool.not_ne_self _
  unique x _ _ ha hb hg hh he := ray_inj hg hh (lift_ray x ha hb he)

theorem order (n : ℕ) : Fintype.card (Ground n) ≤ 2 * modulus n ^ 4 := by
  rw [Fintype.card_prod,Fintype.card_bool]
  apply Nat.mul_le_mul_left
  simpa only [ZMod.card] using (state_size (F:=ZMod (modulus n)))

end
end EightCycle.Base
