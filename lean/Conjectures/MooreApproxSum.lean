import Conjectures.MooreApproxBasic

/-! The approximation property is stable under rational linear combinations. -/

namespace MooreGap.Approx
open Filter Topology
noncomputable section

variable {u : Filter ℕ} {z : ℕ → ℕ} {x y : ℝ}

theorem Good.add (hx : Good u z x) (hy : Good u z y) : Good u z (x+y) := by
  obtain ⟨D,hD,a,ha⟩ := hx
  obtain ⟨E,hE,b,hb⟩ := hy
  refine ⟨D*E,Nat.mul_pos hD hE,fun n => E*a n + D*b n,?_⟩
  have lim := (ha.const_mul (E:ℝ)).add (hb.const_mul (D:ℝ))
  rw [mul_zero,mul_zero,zero_add] at lim
  refine lim.congr' (Eventually.of_forall fun n => ?_)
  push_cast
  ring

theorem Good.scale (q : ℚ) (hx : Good u z x) : Good u z (q • x) := by
  obtain ⟨D,hD,a,ha⟩ := hx
  refine ⟨q.den*D,Nat.mul_pos q.den_pos hD,fun n => q.num * a n,?_⟩
  have lim := ha.const_mul (q.num:ℝ)
  rw [mul_zero] at lim
  refine lim.congr' (Eventually.of_forall fun n => ?_)
  push_cast
  have he : (q.den:ℝ) * (q:ℝ) = q.num := by
    rw [Rat.cast_def,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_ne_zero)]
  rw [Rat.smul_def,← he]
  ring

def space (u : Filter ℕ) (z : ℕ → ℕ) : Submodule ℚ ℝ where
  carrier := {x | Good u z x}
  zero_mem' := Good.zero u z
  add_mem' := Good.add
  smul_mem' _ _ h := Good.scale _ h

theorem Good.rat (u : Filter ℕ) (z : ℕ → ℕ) (q : ℚ) : Good u z (q:ℝ) := by
  simpa only [Rat.smul_def,mul_one] using (Good.one u z).scale q

theorem Good.mul (q : ℚ) (hx : Good u z x) : Good u z ((q:ℝ) * x) := by
  simpa only [Rat.smul_def] using hx.scale q

theorem Good.sub (hx : Good u z x) (hy : Good u z y) : Good u z (x-y) :=
  (space u z).sub_mem hx hy

end
end MooreGap.Approx
