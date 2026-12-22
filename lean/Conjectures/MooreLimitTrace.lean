import Conjectures.MooreLimitChoice
import Conjectures.MooreFactorSmall

/-! For a constant count vector, summing the first-order approximation
of each root gives a linear form approaching integral values. -/

namespace MooreGap.Limit
open Finset Filter Real Topology
open scoped Classical
noncomputable section

variable {k : ℕ} {u : Filter ℕ} {S : ℕ → Finset ℝ} {bin : ℕ → ℝ → Fin k}
  {c α : Fin k → ℝ} {t err : ℕ → ℝ}

def observed (u : Filter ℕ) (t : ℕ → ℝ) (α c : Fin k → ℝ) : Set (Fin k → ℚ) :=
  {v | ∃ z : ℕ → ℤ, Tendsto (fun n => (z n:ℝ) -
    ∑ i, (v i:ℝ) * (t n * α i - c i)) u (𝓝 0)}

theorem sum_bins (A : Finset ℝ) (b : ℝ → Fin k) (f : Fin k → ℝ) :
    ∑ x ∈ A, f (b x) = ∑ i, count A b i * f i := by
  rw [← sum_fiberwise_of_maps_to' (g:=b) (t:=univ) (s:=A) (fun _ _ => mem_univ _) f]
  simp only [sum_const,nsmul_eq_mul,count]

theorem observe {v : Fin k → ℚ}
    (small : Tendsto err u (𝓝 0))
    (ok : ∀ᶠ n in u, Factor.Valid (S n) ∧ vector (S n) (bin n) = v ∧
      ∀ x ∈ S n, |x - (t n * α (bin n x) - c (bin n x))| ≤ err n) :
    v ∈ observed u t α c := by
  obtain ⟨z,hz⟩ := Filter.skolem.mp (ok.mono fun _ h => h.1.trace)
  refine ⟨z,tendsto_iff_norm_sub_tendsto_zero.mpr ?_⟩
  have upper := small.const_mul (∑ i, (v i:ℝ))
  rw [mul_zero] at upper
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _) ?_ upper
  filter_upwards [ok,hz] with n h trace
  have e : (fun i => (v i:ℝ)) = count (S n) (bin n) := by
    rw [← h.2.1,cast_vector]
  simp only [sub_zero,Real.norm_eq_abs,← trace,congrFun e,total]
  rw [← sum_bins (S n) (bin n) (fun i => t n * α i - c i),← sum_sub_distrib]
  exact (abs_sum_le_sum_abs _ _).trans (by
    simpa using sum_le_sum (s:=S n) h.2.2)

end
end MooreGap.Limit
