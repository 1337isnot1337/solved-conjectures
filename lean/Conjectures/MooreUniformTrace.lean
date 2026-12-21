import Conjectures.MooreLimitWeights
import Conjectures.MooreLatticeBasic

/-! With a more precise approximation to the cluster centres, the
factor traces carry information down to order t⁻². -/

namespace MooreGap.Uniform
open Finset Filter Real Topology Roots Limit MooreGap.Lattice
open scoped Classical
noncomputable section

variable {k : ℕ} {u : Filter ℕ} {t δ : ℕ → ℝ} {g : ℕ → Fin k → ℝ}
  {S : ℕ → Finset ℝ} {b : ℕ → ℝ → Fin k}

theorem observe {v : Fin k → ℚ} (small : Tendsto δ u (𝓝 0))
    (ok : ∀ᶠ n in u, Factor.Valid (S n) ∧ vector (S n) (b n) = v ∧
      ∀ x ∈ S n, t n ^ 2 * |x - g n (b n x)| ≤ δ n) :
    Good u t g v := by
  obtain ⟨a,ha⟩ := Filter.skolem.mp (ok.mono fun _ h => h.1.trace)
  refine ⟨1,one_pos,a,tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have upper := small.const_mul (∑ i, (v i:ℝ))
  rw [mul_zero] at upper
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ upper
  filter_upwards [ok,ha] with n h trace
  have e : (fun i => (v i:ℝ)) = count (S n) (b n) := by
    rw [← h.2.1,cast_vector]
  simp only [sub_zero,Real.norm_eq_abs,← trace,congrFun e,total,Nat.cast_one,one_mul]
  rw [← sum_bins (S n) (b n) (g n),← sum_sub_distrib,abs_mul,abs_of_nonneg (sq_nonneg _)]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (sq_nonneg _)).trans ?_
  rw [mul_sum]
  simpa using sum_le_sum (s:=S n) h.2.2

end
end MooreGap.Uniform
