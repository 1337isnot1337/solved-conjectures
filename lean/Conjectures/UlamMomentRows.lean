import Conjectures.UlamMomentUnits

namespace Ulam.Moment
open Finset Function Real Filter Ulam.Many
open scoped Classical
noncomputable section

variable {n m r k K : ℕ} {A : Link n} {R : Fin K → Fin n → Link n}

theorem row_total (Q : Fin n → Link n) :
    ∑ x, ((Q x).card:ℝ) = ∑ x ∈ rows Q, ((Q x).card:ℝ) := by
  symm
  refine sum_subset (subset_univ _) fun x hx h => ?_
  have emp : ¬(Q x).Nonempty := fun a => h (mem_filter.mpr ⟨hx,a⟩)
  rw [not_nonempty_iff_eq_empty.mp emp,card_empty,Nat.cast_zero]

theorem Regime.row_bound (h : Regime k m A R) (u : Units k n m r) (i : Fin K) :
    c/4 * (n:ℝ)^(1-b k) ≤ (rows (R i)).card := by
  have pn := u.np
  have pb := u.bp
  have q := h.sum i
  rw [row_total,← B_eq (Nat.cast_pos.mp pn) m] at q
  have l := q.trans (sum_le_sum fun x hx => (h.size i x hx).2)
  rw [sum_const,nsmul_eq_mul] at l
  rw [rpow_sub pn,rpow_one]
  field_simp
  apply le_of_mul_le_mul_left _ (show 0 < B n m ^ 2 by positivity)
  linarith only [l]

theorem Regime.active (h : Regime k m A R) (u : Units k n m r) (i : Fin K) :
    (rows (R i)).Nonempty := by
  have pn := u.np
  have pc := c_pos
  exact card_pos.mp (Nat.cast_pos.mp ((by positivity : 0 < c/4 * (n:ℝ)^(1-b k)).trans_le
    (h.row_bound u i)))

theorem Regime.rare_rows (h : Regime k m A R) (u : Units k n m r) :
    ∃ i, ∀ e, (((rows (R i)).filter fun x => e ∈ R i x).card:ℝ) ≤
      (n:ℝ)^(-(a k/5))*(rows (R i)).card := by
  obtain ⟨i,g⟩ := h.rare
  refine ⟨i,fun e => (g e).trans ?_⟩
  have pn := u.np
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (h.row_bound u i) (by positivity))
  calc
    _ = (c/4)*(n:ℝ)^(1-a k)*(4*1000000) := by unfold c; ring
    _ ≤ (c/4)*(n:ℝ)^(1-a k)*(n:ℝ)^(4*a k/5-b k) :=
      mul_le_mul_of_nonneg_left u.beta (by have := c_pos; positivity)
    _ = _ := by
      rw [mul_assoc,← rpow_add pn,show 1-a k+(4*a k/5-b k) = -(a k/5)+(1-b k) by ring,
        rpow_add pn]
      ring

end
end Ulam.Moment
