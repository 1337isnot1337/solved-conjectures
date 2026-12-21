import Conjectures.MooreFactorTerms

/-! Trace approximations with a fixed common denominator. -/

namespace MooreGap.Factor
open Finset Filter Topology
noncomputable section

def Bounded (u : Filter ℕ) (f : ℕ → ℝ) : Prop :=
  ∃ d : ℤ, d ≠ 0 ∧ ∃ z : ℕ → ℤ, Tendsto (fun n => (z n:ℝ) - d * f n) u (𝓝 0)

namespace Bounded

variable {u : Filter ℕ} {f g : ℕ → ℝ}

theorem zero (u : Filter ℕ) : Bounded u (fun _ => 0) := by
  refine ⟨1,one_ne_zero,fun _ => 0,?_⟩
  simpa using (tendsto_const_nhds (x := (0:ℝ)) (f := u))

theorem add (hf : Bounded u f) (hg : Bounded u g) :
    Bounded u (fun n => f n + g n) := by
  obtain ⟨a,ha,z,hz⟩ := hf
  obtain ⟨b,hb,w,hw⟩ := hg
  refine ⟨a*b,mul_ne_zero ha hb,fun n => b*z n + a*w n,?_⟩
  have lim := (hz.const_mul (b:ℝ)).add (hw.const_mul (a:ℝ))
  rw [mul_zero,mul_zero,zero_add] at lim
  refine lim.congr' (Eventually.of_forall fun n => ?_)
  push_cast
  ring

theorem mul (q : ℚ) (z : ℕ → ℤ) (hz : Tendsto (fun n => (z n:ℝ) - f n) u (𝓝 0)) :
    Bounded u (fun n => (q:ℝ) * f n) := by
  have hd : (q.den:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_ne_zero
  have eq : (q.den:ℝ) * (q:ℝ) = q.num := by rw [Rat.cast_def,mul_div_cancel₀ _ hd]
  refine ⟨q.den,Int.natCast_ne_zero.mpr q.den_ne_zero,fun n => q.num * z n,?_⟩
  have lim := hz.const_mul (q.num:ℝ)
  rw [mul_zero] at lim
  refine lim.congr' (Eventually.of_forall fun n => ?_)
  push_cast
  rw [← mul_assoc,eq,mul_sub]

theorem rational_limit [u.NeBot] {r : ℝ} (h : Bounded u (fun _ => -r)) :
    ∃ q : ℚ, r = (q : ℝ) := by
  obtain ⟨d,hd,z,hz⟩ := h
  have lim : Tendsto (fun n => (z n:ℝ)) u (𝓝 ((d:ℝ) * -r)) := by
    simpa using hz.add_const ((d:ℝ) * -r)
  obtain ⟨a,ha⟩ := Real.isClosed_range_intCast.mem_of_tendsto lim
    (Eventually.of_forall fun n => ⟨z n,rfl⟩)
  refine ⟨-(a:ℚ)/d,?_⟩
  push_cast
  rw [eq_div_iff (Int.cast_ne_zero.mpr hd),ha]
  ring

end Bounded
end
end MooreGap.Factor
