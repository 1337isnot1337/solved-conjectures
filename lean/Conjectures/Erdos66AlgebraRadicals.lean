module

-- Chengyi Fang, MathLab, MIT. See lean/LICENSE-MathLab.
-- https://github.com/F1Justin/MathLab/blob/ca827f257368c80c404b1eeae616ad51a79a193f/papers/editions/erdos-66-limit/lean/Erdos66/AlgebraRadicals.lean
-- Import paths adapted for the shared package.

public import Mathlib.Algebra.QuadraticAlgebra.Basic
public import Mathlib.Tactic.Ring

/-!
Section 2. Integral quadratic steps. A rational square in a quadratic extension
comes either from the base or from the new square class. The proof by norm and
coordinates works in integral orders, without passing to fraction fields.
-/

@[expose] public section

namespace Erdos66.Radicals

open QuadraticAlgebra

def NoSquare (R : Type*) [CommRing R] (n : ℕ) : Prop :=
  ∀ x y : R, y ≠ 0 → x ^ 2 ≠ (n : R) * y ^ 2

abbrev Adjoin (R : Type*) [CommRing R] (n : ℕ) := QuadraticAlgebra R (n : R) 0

variable {R : Type*} [CommRing R] {n m : ℕ}

theorem generator_sq (R : Type*) [CommRing R] (n : ℕ) :
    (QuadraticAlgebra.omega : Adjoin R n) ^ 2 = (n : Adjoin R n) := by
  rw [sq, omega_mul_omega_eq_algebraMap]
  simp

def qEval {F : Type*} [CommRing F] (φ : R →+* F) (r : F) (hr : r ^ 2 = (n : F)) :
    Adjoin R n →+* F where
  toFun x := φ x.re + r * φ x.im
  map_zero' := by simp
  map_one' := by simp
  map_add' x y := by simp only [re_add, im_add, map_add]; ring
  map_mul' x y := by
    simp only [re_mul, im_mul, map_mul, map_add, map_zero, map_natCast]
    rw [← hr]
    ring

variable [IsDomain R]

theorem norm_eq_zero (hn : NoSquare R n) (x : Adjoin R n) : x.norm = 0 ↔ x = 0 := by
  constructor
  · intro he
    simp only [norm_def, zero_mul, add_zero, sub_eq_zero, mul_assoc] at he
    have hi : x.im = 0 := by
      by_contra h
      exact hn x.re x.im h (by simpa only [sq] using he)
    rw [hi, zero_mul, mul_zero, mul_self_eq_zero] at he
    exact QuadraticAlgebra.ext he hi
  · rintro rfl
    exact norm_zero

theorem domain (hn : NoSquare R n) : IsDomain (Adjoin R n) := by
  let : NoZeroDivisors (Adjoin R n) := ⟨by
    intro x y h
    have hh := congrArg QuadraticAlgebra.norm h
    rwa [map_mul, norm_zero, mul_eq_zero, norm_eq_zero hn, norm_eq_zero hn] at hh⟩
  exact NoZeroDivisors.to_isDomain _

theorem descend [CharZero R] (hn : NoSquare R n) (hm : NoSquare R m)
    (hnm : NoSquare R (n * m)) : NoSquare (Adjoin R n) m := by
  intro x y hy he
  have ht : y.norm ≠ 0 := mt (norm_eq_zero hn y).mp hy
  let z := x * star y
  have hz : z ^ 2 = algebraMap R (Adjoin R n) ((m : R) * y.norm ^ 2) := by
    rw [map_mul, map_natCast, map_pow, algebraMap_norm_eq_mul_star,
      mul_pow, mul_pow, he, mul_assoc]
  have hr := congrArg QuadraticAlgebra.re hz
  have hi := congrArg QuadraticAlgebra.im hz
  simp only [sq, re_mul, algebraMap_re, mul_assoc] at hr
  simp only [sq, im_mul, algebraMap_im, zero_mul, add_zero] at hi
  have h2 : (2 : R) * (z.re * z.im) = 0 := by
    rw [mul_comm z.im] at hi
    exact (two_mul _).trans hi
  rcases mul_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left two_ne_zero) with h | h
  · apply hnm ((n : R) * z.im) y.norm ht
    rw [h, zero_mul, zero_add] at hr
    rw [Nat.cast_mul, sq, sq]
    calc
      _ = (n : R) * ((n : R) * (z.im * z.im)) := by ring
      _ = _ := by rw [hr, mul_assoc]
  · apply hm z.re y.norm ht
    simpa only [h, mul_zero, add_zero, sq] using hr

end Erdos66.Radicals
