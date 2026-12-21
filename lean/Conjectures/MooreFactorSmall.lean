import Conjectures.MooreFactorScale

/-! The bounded-degree trace argument for any family of rational vectors
and any nontrivial limiting filter. -/

namespace MooreGap.Factor
open Finset Filter Topology
noncomputable section

variable {k : ℕ} {u : Filter ℕ} {t : ℕ → ℝ} {V : Set (Fin k → ℚ)} {c α : Fin k → ℝ}

theorem trace_span
    (hV : ∀ v ∈ V, ∃ z : ℕ → ℤ,
      Tendsto (fun n => (z n:ℝ) - ∑ i, (v i:ℝ) * (t n*α i - c i)) u (𝓝 0))
    (v : Fin k → ℚ) (hv : v ∈ Submodule.span ℚ V) :
    Bounded u (fun n => ∑ i, (v i:ℝ) * (t n*α i - c i)) := by
  induction hv using Submodule.closure_induction with
  | zero =>
    simpa using Bounded.zero u
  | add x y _ _ hx hy =>
    simpa only [Pi.add_apply,Rat.cast_add,add_mul,sum_add_distrib] using hx.add hy
  | smul_mem q x hx =>
    obtain ⟨z,hz⟩ := hV x hx
    simpa only [Pi.smul_apply,smul_eq_mul,Rat.cast_mul,mul_assoc,mul_sum] using
      Bounded.mul q z hz

theorem bounded_trace [u.NeBot] (hα : ∀ i, α i = -α i.rev)
    (hV : ∀ v ∈ V, ∃ z : ℕ → ℤ,
      Tendsto (fun n => (z n:ℝ) - ∑ i, (v i:ℝ) * (t n*α i - c i)) u (𝓝 0)) :
    ∀ v ∈ Submodule.span ℚ V, (∀ i, v i = v i.rev) →
      ∃ q : ℚ, ∑ i, (v i:ℝ) * c i = (q:ℝ) := by
  intro v hv symm
  have h := trace_span hV v hv
  simp_rw [constant_trace hα v symm] at h
  exact h.rational_limit

end
end MooreGap.Factor
