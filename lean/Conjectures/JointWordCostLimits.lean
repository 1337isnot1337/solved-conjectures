import Conjectures.JointWordPositiveRanks
import Mathlib.Analysis.Normed.Group.Tannery

/-! The missing probability tends to zero without a lower bound
uniform over all the slots. For the shortfall probability only
positivity of the first k+1 slots is needed. -/

namespace FerayNonpower.Joint

open Finset Equiv Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {k n m : ℕ} {M : ℝ} {x : ℕ → ℝ}

theorem miss_limit (hx : GoodMass x) (i : ℕ) (hi : 0 < x i) :
    Tendsto (fun n : ℕ => (1 - x i)^n) atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr (part_bound hx.1 hx.2 _))
    (sub_lt_self _ hi)

theorem rare_limit (hx : GoodMass x) :
    Tendsto (fun L => rare L x) atTop (𝓝 0) := by
  let F := fun (n i : ℕ) => x i * (1 - x i)^n
  have ha (i : ℕ) : Tendsto (fun n => F n i) atTop (𝓝 0) := by
    rcases (hx.1 i).eq_or_lt with h | h
    · simp only [F,← h,zero_mul]
      exact tendsto_const_nhds
    simpa only [F,mul_zero] using (miss_limit hx i h).const_mul (x i)
  have hb : ∀ᶠ n : ℕ in atTop, ∀ i, ‖F n i‖ ≤ x i := by
    refine Eventually.of_forall fun n i => ?_
    unfold F
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hx.1 _)]
    exact mul_le_of_le_one_right (hx.1 _) (miss_abs hx i n)
  have h := tendsto_tsum_of_dominated_convergence (g := fun _ => 0) (f := F) hx.2.summable ha hb
  rw [tsum_zero] at h
  exact h

theorem few_limit (k : ℕ) (hx : GoodMass x) (hp : ∀ i, 0 < x i) (v : ℕ → ZMod m) :
    Tendsto (fun n => draw (fewTest k n) (x,v)) atTop (𝓝 0) := by
  have ht := tendsto_finsetSum (s := univ) (fun i (_ : i ∈ (univ : Finset (Fin (k+1)))) =>
    miss_limit hx i.val (hp _))
  rw [sum_const_zero] at ht
  exact squeeze_zero_norm (fun n => by rw [Real.norm_eq_abs]; exact few_prob k n hx v) ht

end
end FerayNonpower.Joint
