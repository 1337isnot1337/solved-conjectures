import Conjectures.CostelloTransfer
import Mathlib.Data.Nat.Factorial.Basic

namespace Costello
open Finset
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {n m : ℕ} {a : I → ℤ}

def mass (a : I → ℤ) := ∑ i, (a i).natAbs

def scale (a : I → ℤ) := Nat.factorial (mass a + 1)

omit [DecidableEq I] in
theorem mass_le (a : I → ℤ) : mass a ≤ scale a :=
  (Nat.le_succ _).trans (Nat.self_le_factorial _)

omit [DecidableEq I] in
theorem scale_pos (a : I → ℤ) : 0 < scale a := Nat.factorial_pos _

omit [DecidableEq I] in
theorem coeff_le (a : I → ℤ) (i : I) : (a i).natAbs ≤ mass a := by
  exact single_le_sum (f:=fun i => (a i).natAbs) (fun i _ => Nat.zero_le _) (mem_univ i)

omit [DecidableEq I] in
theorem scale_ready (a : I → ℤ) : Ready a (scale a) := by
  intro n i hi
  have hd : (a i).natAbs ∣ scale a :=
    Nat.dvd_factorial (by omega) ((coeff_le a i).trans (Nat.le_succ _))
  have hd' : a i ∣ (scale a:ℤ) := by
    apply Int.natAbs_dvd_natAbs.mp
    simpa using hd
  obtain ⟨b,hb⟩ := hd'
  let q := modulus (scale a) n
  have he : (a i:ZMod q) * (-b * (n:ZMod q)) = 1 := by
    have hm : (scale a:ZMod q) * n + 1 = 0 := by
      rw [← Nat.cast_mul,← Nat.cast_one (R:=ZMod q),← Nat.cast_add]
      exact ZMod.natCast_self q
    have h : (scale a:ZMod q) = a i * (b:ZMod q) := by
      exact_mod_cast congrArg (fun t : ℤ => (t:ZMod q)) hb
    rw [h] at hm
    linear_combination -hm
  exact IsUnit.of_mul_eq_one _ he

omit [DecidableEq I] in
theorem interval_lt (a : I → ℤ) (n : ℕ) : n < modulus (scale a) n :=
  Nat.lt_succ_of_le (Nat.le_mul_of_pos_left n (scale_pos a))

end
end Costello
