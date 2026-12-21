import Conjectures.MooreFactorScale

namespace MooreGap.Lattice
open Finset Filter Topology
noncomputable section

def Good {k : ℕ} (u : Filter ℕ) (t : ℕ → ℝ) (g : ℕ → Fin k → ℝ)
    (v : Fin k → ℚ) : Prop :=
  ∃ (D : ℕ) (_ : 0 < D) (a : ℕ → ℤ),
    Tendsto (fun n => t n^2 * ((a n:ℝ) - (D:ℝ) * ∑ i, (v i:ℝ) * g n i)) u (𝓝 0)

variable {k : ℕ} {u : Filter ℕ} {t : ℕ → ℝ} {g : ℕ → Fin k → ℝ}
  {v w : Fin k → ℚ} {V : Set (Fin k → ℚ)}

theorem Good.zero (u : Filter ℕ) (t : ℕ → ℝ) (g : ℕ → Fin k → ℝ) :
    Good u t g 0 := by
  refine ⟨1,one_pos,fun _ => 0,?_⟩
  simpa using (tendsto_const_nhds (x := (0:ℝ)) (f := u))

theorem Good.add (hv : Good u t g v) (hw : Good u t g w) : Good u t g (v+w) := by
  obtain ⟨D,hD,a,ha⟩ := hv
  obtain ⟨E,hE,b,hb⟩ := hw
  refine ⟨D*E,Nat.mul_pos hD hE,fun n => E*a n + D*b n,?_⟩
  have lim := (ha.const_mul (E:ℝ)).add (hb.const_mul (D:ℝ))
  rw [mul_zero,mul_zero,zero_add] at lim
  refine lim.congr' (Eventually.of_forall fun n => ?_)
  simp only [Pi.add_apply,Rat.cast_add,add_mul,sum_add_distrib]
  push_cast
  ring

theorem Good.scale (hv : Good u t g v) (q : ℚ) : Good u t g (q • v) := by
  obtain ⟨D,hD,a,ha⟩ := hv
  refine ⟨q.den*D,Nat.mul_pos q.den_pos hD,fun n => q.num * a n,?_⟩
  have lim := ha.const_mul (q.num:ℝ)
  rw [mul_zero] at lim
  refine lim.congr' (Eventually.of_forall fun n => ?_)
  simp only [Pi.smul_apply,smul_eq_mul,Rat.cast_mul,mul_assoc,← mul_sum]
  push_cast
  have he : (q.den:ℝ) * (q:ℝ) = q.num := by
    rw [Rat.cast_def,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_ne_zero)]
  rw [← he]
  ring

theorem span (hg : ∀ v ∈ V, Good u t g v) (hv : v ∈ Submodule.span ℚ V) :
    Good u t g v := by
  induction hv using Submodule.closure_induction with
  | zero => exact Good.zero u t g
  | add _ _ _ _ hx hy => exact hx.add hy
  | smul_mem q x hx => exact (hg x hx).scale q

end
end MooreGap.Lattice
