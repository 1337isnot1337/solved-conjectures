import Conjectures.MooreDoubleScale

/-! Clearing the fixed denominators and z² makes the doubling error
integral. It tends to zero, hence must eventually vanish. -/

namespace MooreGap.Double
open Filter
open scoped Topology
noncomputable section

variable {u : Filter ℕ} {z : ℕ → ℕ} {x : ℝ} {a b : ℕ → ℤ} {D E : ℕ}

theorem clear (hd : 0 < D) (he : 0 < E) (a b : ℕ → ℤ) (n : ℕ) (hn : 0 < z n) :
    ∃ m : ℤ, (D:ℝ)^2*E * ((z n:ℝ)^2 *
      ((entry z D a n:ℝ)^2 - 2 - (entry z E b n:ℝ))) = (m:ℝ) := by
  refine ⟨(E:ℤ)*((a n)^2 - 2*(D:ℤ)^2*(z n:ℤ)^2) - (D:ℤ)^2*z n*b n,?_⟩
  rw [entry_cast,entry_cast]
  push_cast
  field_simp

theorem lock (grow : Tendsto z u atTop) (hd : 0 < D) (he : 0 < E)
    (h : Quality u z x (entry z D a)) (g : Quality u z (x^2-2) (entry z E b)) :
    ∀ᶠ n in u, entry z E b n = (entry z D a n)^2 - 2 := by
  have lim := (h.pair g grow).const_mul ((D:ℝ)^2*E)
  rw [mul_zero] at lim
  filter_upwards [grow.eventually_gt_atTop 0,
    (tendsto_order.mp lim).1 (-1) (by norm_num),
    (tendsto_order.mp lim).2 1 (by norm_num)] with n hn lo hi
  obtain ⟨m,eq⟩ := clear hd he a b n hn
  rw [eq] at lo hi
  have ml : -1 < m := by exact_mod_cast lo
  have mu : m < 1 := by exact_mod_cast hi
  rw [show m = 0 by omega,Int.cast_zero] at eq
  have step := (mul_eq_zero.mp eq).resolve_left (by positivity)
  have exactEq := sub_eq_zero.mp ((mul_eq_zero.mp step).resolve_left (by positivity))
  exact_mod_cast exactEq.symm

end
end MooreGap.Double
