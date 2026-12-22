import Conjectures.MooreFactorTransfer

/-! Rationality of the symmetric cluster weights. A rational linear
functional vanishing on 1 gives a test vector whose squared norm is zero. -/

namespace MooreGap.Factor
open Finset
noncomputable section

theorem rational {k : ℕ} {V : Set (Fin k → ℚ)} {c : Fin k → ℝ}
    (symm : ∀ i, c i = c i.rev)
    (hc : c ∈ Submodule.span ℝ ((fun v : Fin k → ℚ => fun i => (v i : ℝ)) '' V))
    (rat : ∀ v ∈ Submodule.span ℚ V, (∀ i, v i = v i.rev) →
      ∃ q : ℚ, ∑ i, (v i : ℝ) * c i = (q:ℝ)) :
    ∀ i, ∃ q : ℚ, c i = (q:ℝ) := by
  intro i
  have mem : c i ∈ Submodule.span ℚ ({1} : Set ℝ) := by
    by_contra h
    obtain ⟨L,ne,ker⟩ := Submodule.exists_le_ker_of_notMem h
    obtain ⟨q,eq⟩ := rat _ (rational_image hc L) (fun j => congrArg L (symm j))
    have vanish : L (q:ℝ) = 0 := by
      apply LinearMap.mem_ker.mp
      apply ker
      exact Submodule.mem_span_singleton.mpr ⟨q,by rw [Rat.smul_def,mul_one]⟩
    have sqsum : ∑ j, L (c j) ^ 2 = 0 := calc
      _ = ∑ j, L ((L (c j) : ℝ) * c j) := by
        refine sum_congr rfl fun j _ => ?_
        rw [← Rat.smul_def,map_smul,smul_eq_mul,sq]
      _ = 0 := by rw [← map_sum,eq,vanish]
    have zero := (sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (L (c j)))).mp sqsum i (mem_univ _)
    exact (sq_pos_of_ne_zero ne).ne' zero
  obtain ⟨q,hq⟩ := Submodule.mem_span_singleton.mp mem
  rw [Rat.smul_def,mul_one] at hq
  exact ⟨q,hq.symm⟩

end
end MooreGap.Factor
