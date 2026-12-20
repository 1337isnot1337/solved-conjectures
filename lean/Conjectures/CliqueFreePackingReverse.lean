import Conjectures.CliqueFreePackingQualification

/-!
# Reverse qualification from relative entropy

Reversibility exchanges the sampled endpoint and its label.
On the exchanged row a failed qualification costs at least
√l in the logarithmic ratio. The density bound supplies a
common lower bound of -log l for the ratio's logarithm.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

namespace Dual

variable {V : Type} [Fintype V] {G : SimpleGraph V} {q : V → ℝ}
    {K : V → V → V → ℝ} {l : ℝ}

def Reversible (G : SimpleGraph V) (q : V → ℝ) (K : V → V → V → ℝ) :=
  ∀ i j z, arcMass G q i j * K i j z = arcMass G q i z * K i z j

def BoundedDensity (G : SimpleGraph V) (q : V → ℝ) (K : V → V → V → ℝ) (l : ℝ) :=
  ∀ i j, G.Adj i j → ∀ z, K i j z ≤ l*q z

def rowEntropy (q p : V → ℝ) := ∑ z, p z*log (q z / p z)

def totalEntropy (G : SimpleGraph V) (q : V → ℝ) (K : V → V → V → ℝ) :=
  ∑ i, ∑ j, arcMass G q i j * rowEntropy q (K i j)

theorem arcMass_nonneg (hq : ∀ v, 0 < q v) (G : SimpleGraph V) (i j : V) :
    0 ≤ arcMass G q i j := sum_nonneg fun _ _ => term_nonneg hq _ _ _ _

theorem arcMass_zero {i j : V} (ne : ¬G.Adj i j) (q : V → ℝ) : arcMass G q i j = 0 := by
  rw [arcMass,term_sum,ite_eq_right ne]

theorem reverse_failure (rev : Reversible G q K) (l : ℝ) :
    failure G q K l =
      ∑ i, ∑ j, arcMass G q i j * ∑ z, K i j z*reject (qualifies K q l) i z j := by
  simp only [failure,mul_sum,← mul_assoc]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [rev]

omit [Fintype V] in
theorem log_floor {v p : ℝ} (hv : 0 < v) (hp : 0 < p) (hl : 0 < l) (dens : p ≤ l*v) :
    0 ≤ log (v/p) + log l := by
  rw [← log_mul (by positivity) hl.ne']
  apply log_nonneg
  rw [div_mul_eq_mul_div,one_le_div hp,mul_comm]
  exact dens

private theorem row_failure (hq : ∀ v, 0 < q v) (rows : Stochastic K)
    (dens : BoundedDensity G q K l) (hl : 1 ≤ l) {i j : V} (adj : G.Adj i j) :
    √l*(∑ z, K i j z*reject (qualifies K q l) i z j) ≤ rowEntropy q (K i j) + log l := by
  rw [rowEntropy,← one_mul (log l),← rows.unit i j,sum_mul,← sum_add_distrib,mul_sum]
  refine sum_le_sum fun z _ => ?_
  rcases (rows.nonneg i j z).eq_or_lt with e|p
  · simp [← e]
  unfold reject
  split
  · rw [mul_zero,mul_zero,← mul_add]
    exact mul_nonneg p.le (log_floor (hq z) p (zero_lt_one.trans_le hl) (dens i j adj z))
  next fail =>
    have ratio : exp (√l) < q z / K i j z := (lt_div_iff₀ p).mpr (lt_of_not_ge fail)
    have large := log_lt_log (exp_pos _) ratio
    rw [log_exp] at large
    linarith only [mul_le_mul_of_nonneg_left large.le p.le,mul_nonneg p.le (log_nonneg hl)]

theorem failure_bound (hq : ∀ v, 0 < q v) (rows : Stochastic K)
    (rev : Reversible G q K) (dens : BoundedDensity G q K l) (hl : 1 ≤ l) :
    √l*failure G q K l ≤ totalEntropy G q K + log l * triangleTotal G q := by
  rw [reverse_failure rev,totalEntropy,triangleTotal,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  rw [mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  change _ ≤ _ + log l * arcMass G q i j
  by_cases e : G.Adj i j
  · have h := mul_le_mul_of_nonneg_left (row_failure hq rows dens hl e) (arcMass_nonneg hq G i j)
    linarith only [h]
  simp [arcMass_zero e q]

theorem entropy_floor (hq : ∀ v, 0 < q v) (rows : Stochastic K)
    (dens : BoundedDensity G q K l) (hl : 1 ≤ l) :
    0 ≤ totalEntropy G q K + log l * triangleTotal G q := by
  rw [totalEntropy,triangleTotal,mul_sum,← sum_add_distrib]
  refine sum_nonneg fun i _ => ?_
  rw [mul_sum,← sum_add_distrib]
  refine sum_nonneg fun j _ => ?_
  change 0 ≤ _ + log l*arcMass G q i j
  by_cases e : G.Adj i j
  · rw [mul_comm (log l),← mul_add]
    refine mul_nonneg (arcMass_nonneg hq G i j) ?_
    refine le_trans ?_ (row_failure hq rows dens hl e)
    apply mul_nonneg (sqrt_nonneg _)
    refine sum_nonneg fun z _ => mul_nonneg (rows.nonneg i j z) ?_
    unfold reject
    split <;> norm_num
  simp [arcMass_zero e q]

end Dual

end
end CliqueFreePacking.Drift
