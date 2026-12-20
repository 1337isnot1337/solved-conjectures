import Conjectures.UlamMomentUnits

namespace Ulam.Moment
open Finset Function Real Filter Ulam.Many
open scoped Classical
noncomputable section

variable {n m r k K : ℕ} {A : Link n} {R : Fin K → Fin n → Link n}

def density (A : Link n) (m : ℕ) := (A.card:ℝ) / (s m)^2

theorem Regime.density_low (h : Regime k m A R) (u : Units k n m r) :
    c/log n ≤ density A m := by
  rw [density,le_div_iff₀ (sq_pos_of_pos u.sp),div_mul_eq_mul_div]
  exact h.initial

theorem Regime.density_pos (h : Regime k m A R) (u : Units k n m r) :
    0 < density A m := (div_pos c_pos u.lp).trans_le (h.density_low u)

theorem Regime.density_inverse (h : Regime k m A R) (u : Units k n m r) :
    (density A m)⁻¹ ≤ 1000000*log n := by
  have z := one_div_le_one_div_of_le (div_pos c_pos u.lp) (h.density_low u)
  rw [one_div,one_div,inv_div,c] at z
  exact z.trans_eq (by ring)

theorem Regime.limits (h : Regime k m A R) (u : Units k n m r) :
    Limits A (A.card:ℝ)⁻¹ (3*log n * (density A m)⁻¹ / s m) := by
  have sp := u.sp
  have lp := u.lp
  have cp := c_pos
  have hp : 0 < (A.card:ℝ) :=
    (by positivity : 0 < c*(s m)^2/log n).trans_le h.initial
  have eq : 3*log n*(density A m)⁻¹/s m*A.card = 3*s m*log n := by
    rw [density,inv_div]
    field_simp
  exact ⟨card_pos.mp (Nat.cast_pos.mp hp),le_rfl,
    fun y => (h.link.1 y).trans_eq eq.symm,fun y => (h.link.2 y).trans_eq eq.symm⟩

theorem Regime.limit_small (h : Regime k m A R) (u : Units k n m r) (hK : K+1=k) :
    4*((K:ℝ)+1)*r^2*(3*log n * (density A m)⁻¹ / s m) ≤ 1 := by
  have sp := u.sp
  have lp := u.lp
  have dp := h.density_pos u
  have kk : (K:ℝ)+1 = k := by exact_mod_cast hK
  rw [kk,← mul_div_assoc,div_le_one sp]
  calc
    _ ≤ 4*(k:ℝ)*(20*log n)^2*(3*log n*(1000000*log n)) := by
      gcongr
      · exact u.order
      · exact h.density_inverse u
    _ = (4*(k:ℝ)*20^2*3*1000000)*(log n)^4 := by ring
    _ ≤ _ := u.source.trans u.root

end
end Ulam.Moment
