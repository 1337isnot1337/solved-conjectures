import Conjectures.CageMassCore
import Conjectures.CageMassSum

/-! The kernel test has a trace equal to the selected cluster mass
plus one term at the last available moment. -/

namespace MooreGap.Cage.Mass
open Finset Roots Real Filter Topology
noncomputable section

variable {V : Type} [Fintype V] {D t : ℝ} {m : ℕ} {x : V → ℝ}

def remainder (D t : ℝ) (m : ℕ) (i : Fin 256) :=
  w i * p (m-1) (alpha i) / (D+alpha i) * term t m

theorem trace (hd : 2 < D) (hm : 257 ∣ m+1)
    (tr : ∀ j ≤ m, ∑ v, p j (x v) = Fintype.card V * term t j) (i : Fin 256) :
    ∑ v, test D m i (x v) = Fintype.card V * (total t m i + remainder D t m i) := by
  simp only [split hd hm,sum_add_distrib,← mul_sum,tr m le_rfl]
  have e : ∑ v, K m (alpha i) (x v) = (Fintype.card V:ℝ) *
      ∑ j ∈ range m, p j (alpha i) * term t j := by
    unfold K
    rw [sum_comm,mul_sum]
    refine sum_congr rfl fun j hj => ?_
    rw [← mul_sum,tr j (mem_range.mp hj).le]
    ring
  rw [e,total,remainder]
  ring

theorem small (hd : 2 < D) (ht : 0 ≤ t) (le : t ≤ 3/4) (i : Fin 256)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop, 257 ∣ m+1 → |remainder D t m i| ≤ ε := by
  have a := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 3/4)
    (by norm_num)).const_mul (w i/(D+alpha i))
  rw [mul_zero] at a
  filter_upwards [a.eventually (gt_mem_nhds hε)] with n hn
  intro dv
  rw [remainder,abs_mul,abs_div,abs_mul,prev_abs dv,abs_of_pos (w_pos i),mul_one,
    abs_of_pos (denom hd i)]
  exact (mul_le_mul_of_nonneg_left (term_bound ht le n)
    (div_pos (w_pos i) (denom hd i)).le).trans (le_of_lt hn)

end
end MooreGap.Cage.Mass
