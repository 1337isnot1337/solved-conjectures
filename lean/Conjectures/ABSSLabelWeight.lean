import Conjectures.ABSSLabelTest
import Conjectures.ABSSDrawMatchingMean

/-! The two without-replacement tests for the labels assigned to a prescribed block. -/

namespace ABSS.Label
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V] {G : Board V} {S : State G}
  {g : V → V} {b C B d Q p K : ℝ} {e : V → V → ℝ}
  {π : V → (V → V) → ℝ}

theorem Budget.hoeffding (u : Budget B d Q p K b C) {y : ℝ} (by' : b ≤ y) :
    Real.exp (-(1/1000:ℝ)^2*y/(8*(K^2)^2)) ≤ risk b C K := by
  have kp : 0 < K := lt_of_lt_of_le zero_lt_one u.k1
  have cp : 0 < C := lt_of_lt_of_le zero_lt_one u.c1
  apply Real.exp_le_exp.mpr
  rw [neg_mul,neg_div,neg_le_neg_iff,div_le_div_iff₀ (by positivity) (by positivity)]
  have h : b ≤ y*C := by
    exact by'.trans (le_mul_of_one_le_right (u.pb.le.trans by') u.c1)
  have a := mul_le_mul_of_nonneg_right h (show 0 ≤ K^4 by positivity)
  linarith [mul_nonneg u.pb.le (show 0 ≤ K^4 by positivity)]

theorem low_bound (ready : Ready S B d Q p K e) (r : Rows S g b C e)
    (budget : Budget B d Q p K b C) (draw : Law S π) (z x : V) (hx : x ∈ Y S g z) :
    chance (π (G.g z)) (low S g z x) ≤ risk b C K := by
  have h1 : 1 ≤ K^2 := one_le_pow₀ budget.k1
  have cap (i) (hi : i ∈ S.part true (G.g z)) : 0 ≤ S.w (x,i) ∧ S.w (x,i) ≤ K^2 := by
    have bound := ready.same r hx hi
    exact ⟨bound.1,bound.2.trans (by nlinarith [budget.k1])⟩
  have mass := ready.row x (mem_fiber.mp hx).1
  have eq := (G.mem_pool.mp (r.sub z hx)).2
  rw [State.line,eq] at mass
  exact ((draw _).mean_lower (r.sub z) (fun i => S.w (x,i)) (ε:=1/1000)
    (by norm_num) (by linarith) cap mass).trans (budget.hoeffding (r.large z ⟨x,hx⟩))

theorem high_bound (ready : Ready S B d Q p K e) (r : Rows S g b C e)
    (budget : Budget B d Q p K b C) (draw : Law S π) (z i : V)
    (hi : i ∈ S.part true (G.g z)) :
    chance (π (G.g z)) (high S g e z i) ≤ risk b C K := by
  by_cases big : (Y S g z).Nonempty
  · have h1 : 1 ≤ K^2 := one_le_pow₀ budget.k1
    have mass := ready.excess i (G.mem_pool.mp hi).1
    rw [(G.mem_pool.mp hi).2] at mass
    exact ((draw _).mean_upper (r.sub z) (e i) (ε:=1/1000) (by norm_num)
      (by linarith) (fun _ hj => ready.error hi hj) mass).trans (budget.hoeffding (r.large z big))
  have empty := not_nonempty_iff_eq_empty.mp big
  simp only [chance_eq,high,empty,sum_empty,card_empty,Nat.cast_zero,mul_zero,lt_self_iff_false,
    ite_false,avg]
  simpa only [risk,mul_zero,sum_const_zero] using (Real.exp_pos (-(b/(10000000*C*K^4)))).le

end
end ABSS.Label
