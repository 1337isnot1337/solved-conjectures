import Conjectures.MooreApproxSum

/-! A functional vanishing on good values annihilates the vector of
weights, by applying it to a dot product with its own image. -/

namespace MooreGap.Approx
open Finset Filter
noncomputable section

variable {k : ℕ} {u : Filter ℕ} {z : ℕ → ℕ} {V : Set (Fin k → ℚ)} {c : Fin k → ℝ}

theorem dot_span (hg : ∀ v ∈ V, Good u z (∑ i, (v i:ℝ) * c i)) :
    ∀ v ∈ Submodule.span ℚ V, Good u z (∑ i, (v i:ℝ) * c i) := by
  intro v hv
  induction hv using Submodule.closure_induction with
  | zero => simpa using Good.zero u z
  | add _ _ _ _ hx hy =>
    simpa only [Pi.add_apply,Rat.cast_add,add_mul,sum_add_distrib] using hx.add hy
  | smul_mem q x hx =>
    simpa only [Pi.smul_apply,smul_eq_mul,Rat.cast_mul,mul_assoc,mul_sum] using
      (hg x hx).mul q

theorem transfer
    (hc : c ∈ Submodule.span ℝ ((fun v : Fin k → ℚ => fun i => (v i:ℝ)) '' V))
    (hg : ∀ v ∈ V, Good u z (∑ i, (v i:ℝ) * c i)) : ∀ i, Good u z (c i) := by
  intro i
  change c i ∈ space u z
  by_contra h
  obtain ⟨L,ne,ker⟩ := Submodule.exists_le_ker_of_notMem h
  have live := dot_span hg _ (Factor.rational_image hc L)
  have vanish : L (∑ j, (L (c j):ℝ) * c j) = 0 := LinearMap.mem_ker.mp (ker live)
  have sqsum : ∑ j, L (c j) ^ 2 = 0 := calc
    _ = ∑ j, L ((L (c j) : ℝ) * c j) := by
      refine sum_congr rfl fun j _ => ?_
      rw [← Rat.smul_def,map_smul,smul_eq_mul,sq]
    _ = 0 := by rw [← map_sum,vanish]
  have zero := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (L (c j)))).mp sqsum i (mem_univ _)
  exact (sq_pos_of_ne_zero ne).ne' zero

end
end MooreGap.Approx
