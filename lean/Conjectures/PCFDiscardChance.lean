import Conjectures.PCFDiscardCollision

/-! The expected proportion lost to late choices is at most ε/4,
with at most ε/20 more for all collisions. -/

namespace PCF
open Finset Real CliqueFreePacking.Sharp
open scoped Classical
noncomputable section

namespace Discard

variable {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
  {A L : V → Finset C} {B : V → Finset (Option C)} {S : Finset V}
  {Q R J n : ℕ} {ε : ℝ} {x y : V}

theorem Rates.narrow (h : Rates ε Q R J) : 1/(R:ℝ) ≤ ε^2/200 := by
  have bound : ε^2 ≤ 1/200 := by nlinarith only [h.pos,h.small]
  nlinarith only [h.steps,mul_le_mul_of_nonneg_right bound (sq_nonneg ε)]

theorem Rates.length (h : Rates ε Q R J) : 3 ≤ (R:ℝ) := by
  have hr : (0:ℝ) < R := by exact_mod_cast h.rounds_pos
  have inv : 1/(R:ℝ) ≤ 1/3 := by nlinarith only [h.pos,h.small,h.narrow]
  linarith only [(div_le_iff₀ hr).mp inv]

private theorem Rates.collisions (h : Rates ε Q R J) {a b : ℝ}
    (ha : a ≤ 2*Q/R) (hb : b ≤ 3*Q/R) :
    a*(2/(ε*Q)) + b*(2/(ε*Q)) ≤ ε/20 := by
  have := h.pos
  have := h.order_pos
  have := h.rounds_pos
  rw [← add_mul]
  apply (mul_le_mul_of_nonneg_right (add_le_add ha hb) (by positivity : 0 ≤ 2/(ε*Q))).trans
  have e : (2*Q/(R:ℝ)+3*Q/R)*(2/(ε*Q)) = 10*(1/R)/ε := by field_simp; ring
  rw [e,div_le_iff₀ h.pos]
  linarith only [h.narrow]

theorem Slot.chance (h : Slot ε n Q R J A L B S) (hx : x ∈ S) :
    prob (fun ω => Lost A L B J S ω x) ≤ 3*ε/10 := by
  have le : (S.card:ℝ) ≤ 3*Q/R := h.size.trans
    (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h.le) (by norm_num)) (Nat.cast_nonneg _))
  have collision := h.toRates.collisions (h.outside x hx) le
  unfold Lost
  exact (prob_or _ _).trans ((add_le_add (h.late hx)
    ((prob_or _ _).trans ((add_le_add (h.outer hx) (h.inner x)).trans collision))).trans
      (by linarith))

omit [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] in
theorem Slot.card (h : Slot ε n Q R J A L B S) : S.card ≤ n := by
  have hr : (0:ℝ) < R := by exact_mod_cast h.rounds_pos
  apply Nat.cast_le.mp (h.size.trans ((div_le_iff₀ hr).mpr ?_))
  nlinarith only [mul_le_mul_of_nonneg_right h.toRates.length (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

end Discard

end
end PCF
