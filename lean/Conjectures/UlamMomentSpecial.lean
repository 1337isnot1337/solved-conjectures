import Conjectures.UlamMomentColumn

namespace Ulam.Moment
open Finset Function Real Filter Ulam.Many
open scoped Classical
noncomputable section

variable {n m r k K : ℕ} {A : Link n} {R : Fin K → Fin n → Link n}

theorem Regime.regular (h : Regime k m A R) (u : Units k n m r) :
    ∃ j : Fin K, ∀ i, ∀ x ∈ rows (R i),
      Limits (R i x) (1000000/(B n m)^2) (colCost k n m j i) := by
  obtain ⟨j,g⟩ := h.sparse
  have bp := u.bp
  have np := u.np
  refine ⟨j, fun i x hx => ?_⟩
  have size := (h.size i x hx).1
  have hp := lt_of_lt_of_le (mul_pos c_pos (sq_pos_of_pos bp)) size
  have inv : ((R i x).card:ℝ)⁻¹ ≤ 1000000/(B n m)^2 := by
    have z := one_div_le_one_div_of_le (mul_pos c_pos (sq_pos_of_pos bp)) size
    rw [one_div] at z
    refine z.trans_eq ?_
    unfold c
    field_simp
  have q : MaxRow (R i x) (B n m*(n:ℝ)^costExp k j i) := by
    unfold costExp
    split
    · next e => subst i; exact g x hx
    exact h.degree i x hx
  have bnd : B n m*(n:ℝ)^costExp k j i ≤ colCost k n m j i * (R i x).card := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left size (by unfold colCost; positivity))
    unfold colCost c
    exact le_of_eq (by field_simp)
  exact ⟨card_pos.mp (Nat.cast_pos.mp hp),inv,
    fun y => (q.1 y).trans bnd,fun y => (q.2 y).trans bnd⟩

theorem Regime.cross (h : Regime k m A R) (u : Units k n m r) (j : Fin K) :
    ∀ x ∈ rows (R j), ((R j x).card:ℝ) * (colCost k n m j j)^2 ≤
      ((n:ℝ)^(-(a k/2)))^3 := by
  intro x hx
  have np := u.np
  have bp := u.bp
  refine (mul_le_mul_of_nonneg_right (h.size j x hx).2 (sq_nonneg _)).trans ?_
  rw [colCost, costExp, ite_eq_left rfl]
  calc
    _ = 4*1000000^2*(n:ℝ)^(b k)*((n:ℝ)^(-a k))^2 := by field_simp
    _ ≤ (n:ℝ)^(a k/2-b k)*(n:ℝ)^(b k)*((n:ℝ)^(-a k))^2 := by
      gcongr
      exact u.gamma
    _ = _ := by
      rw [← rpow_add np,← rpow_mul_natCast np.le,← rpow_add np,← rpow_mul_natCast np.le]
      congr 1
      push_cast
      ring

end
end Ulam.Moment
