import Conjectures.CagePrimeBasic

/-! Transfer polynomial vanishing from one squared target to another. -/

namespace MooreGap.Cage.Prime
open Polynomial
noncomputable section

def SameZeros (x y : ℝ) : Prop :=
  ∀ p : ℤ[X], aeval x p = 0 ↔ aeval y p = 0

theorem eval_cast (p : ℤ[X]) (x : ℝ) :
    ((aeval x p : ℝ) : ℂ) = aeval (x:ℂ) p := by
  simpa only [Polynomial.map_id,Complex.ofRealHom_eq_coe] using
    map_aeval_eq_aeval_map (φ := RingHom.id ℤ) (ψ := Complex.ofRealHom)
      (Subsingleton.elim _ _) p x

def shift (z k : ℕ) : ℤ[X] := (z:ℤ[X]) * (2 + X + X^k)

private theorem eval_power (z k : ℕ) (x : ℂ) :
    aeval x (shift z k) = (z:ℂ) * (2 + x + x^k) := by
  simp [shift,map_ofNat]

theorem eval_shift (z : ℕ) (i : Fin 256) :
    (((Real.sqrt z * Roots.alpha i)^2 : ℝ) : ℂ) = aeval (turn i) (shift z 256) := by
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg z),Complex.ofReal_mul,turn_sum,
    Complex.ofReal_natCast]
  exact (eval_power z 256 (turn i)).symm

theorem squared (z : ℕ) (i j : Fin 256) :
    SameZeros ((Real.sqrt z * Roots.alpha i)^2) ((Real.sqrt z * Roots.alpha j)^2) := by
  intro p
  have zero (r : Fin 256) :
      aeval ((Real.sqrt z * Roots.alpha r)^2) p = 0 ↔
        cyclotomic 257 ℤ ∣ p.comp (shift z 256) := by
    have hr := primitive r
    rw [← Complex.ofReal_eq_zero,eval_cast,eval_shift,← aeval_comp,
      minpoly.isIntegrallyClosed_dvd_iff (hr.isIntegral (by decide)),
      ← cyclotomic_eq_minpoly hr (by decide)]
  exact (zero i).trans (zero j).symm

end
end MooreGap.Cage.Prime
