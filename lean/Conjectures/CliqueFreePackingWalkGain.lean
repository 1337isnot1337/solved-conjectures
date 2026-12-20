import Conjectures.CliqueFreePackingEntropyGain

/-!
# Entropy gained during one lazy step

The stationary triangle weights make the constituent entropy
telescope. Comparing two rows to their shared mixture bounds
the L¹ distance at an ordered triangle corner.
-/

namespace CliqueFreePacking.Drift
open Finset Real Sampling
open scoped Classical
noncomputable section

namespace Dual

variable {V : Type} [Fintype V] {G : SimpleGraph V} {q : V → ℝ}
    {K P : V → V → V → ℝ} {l : ℝ}

def gain (P K : V → V → V → ℝ) (q : V → ℝ) (i j : V) :=
  rowEntropy q (chain (hold P) K i j) - ∑ z, hold P i j z * rowEntropy q (K i z)

theorem mean_gain (rows : Stochastic P) (K : V → V → V → ℝ) (q : V → ℝ) (i j : V) :
    (∑ z, P i j z * (deficit q (chain (hold P) K i j) (K i j) +
      deficit q (chain (hold P) K i j) (K i z))) = 2*gain P K q i j := by
  let g z := deficit q (chain (hold P) K i j) (K i z)
  have e : (∑ z, hold P i j z*g z) = gain P K q i j := deficit_mean rows.hold K q i j
  rw [mul_comm,← e,hold_expect,div_mul_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  simp only [mul_add,sum_add_distrib,← sum_mul,rows.unit,one_mul]
  rfl

theorem one_gain (hq : ∀ i, 0 < q i) (rows : Stochastic P) (other : Stochastic K)
    (hl : 0 ≤ l) (i j : V) :
    0 ≤ gain P K q i j ∧
    √l*(∑ z, P i j z * Coupling.distance (K i) j z) ≤ 2*l*gain P K q i j + 2 := by
  let a := chain (hold P) K i j
  let g z := deficit q a (K i j) + deficit q a (K i z)
  have e : ∑ z, P i j z*g z = 2*gain P K q i j := mean_gain rows K q i j
  have h (z : V) (p : 0 < P i j z) :=
    deficit_bounds hq other hl ((rows.hold.chain other).nonneg i j)
      (fun _ hz => chain_zero rows other p hz)
  have nn : 0 ≤ ∑ z, P i j z*g z := by
    refine sum_nonneg fun z _ => ?_
    rcases (rows.nonneg i j z).eq_or_lt with z0|pos
    · rw [← z0,zero_mul]
    exact mul_nonneg pos.le (h z pos).1
  refine ⟨by linarith only [e,nn],?_⟩
  have hsum : √l*(∑ z, P i j z * Coupling.distance (K i) j z) ≤
      l*(∑ z, P i j z*g z) + (∑ z, P i j z)*2 := by
    rw [mul_sum,mul_sum,sum_mul,← sum_add_distrib]
    refine sum_le_sum fun z _ => ?_
    rcases (rows.nonneg i j z).eq_or_lt with z0|pos
    · simp [← z0]
    have le : √l*Coupling.distance (K i) j z ≤ l*g z+2 := (h z pos).2
    linarith only [mul_le_mul_of_nonneg_left le pos.le]
  rw [e,rows.unit] at hsum
  linarith only [hsum]

theorem stationary (rows : Stochastic P) (rev : Reversible G q P) (i : V) (b : V → ℝ) :
    (∑ j, arcMass G q i j * ∑ z, P i j z*b z) = ∑ z, arcMass G q i z*b z := by
  simp only [mul_sum,← mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => ?_
  simp only [rev i _ z,← sum_mul,← mul_sum,rows.unit,mul_one]

theorem total_gain (rows : Stochastic P) (rev : Reversible G q P) (K : V → V → V → ℝ) :
    (∑ i, ∑ j, arcMass G q i j * gain P K q i j) =
      totalEntropy G q (chain (hold P) K) - totalEntropy G q K := by
  rw [totalEntropy,totalEntropy,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  simp only [gain,mul_sub,sum_sub_distrib]
  rw [stationary rows.hold (Reversible.hold rev) i (fun z => rowEntropy q (K i z))]

namespace Regular
variable (r : Regular G q l)
include r

theorem increases (n : ℕ) :
    totalEntropy G q (walk G q n) ≤ totalEntropy G q (walk G q (n+1)) := by
  rw [walk, lazyStep,← sub_nonneg,← total_gain r.rows r.reversible]
  exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (arcMass_nonneg r.weight G i j)
      (one_gain r.weight r.rows (r.walk_rows n) r.positive.le i j).1

theorem walk_gain (n : ℕ) :
    √l * variation G q (walk G q n) ≤
      2*l*(totalEntropy G q (walk G q (n+1)) - totalEntropy G q (walk G q n)) +
        2*triangleTotal G q := by
  let p := transition G q
  let k := walk G q n
  have pay (i j : V) :
      √l * (∑ z, term G q i j z * Coupling.distance (k i) j z) ≤
        2*l*(arcMass G q i j * gain p k q i j) + 2*arcMass G q i j := by
    have e : (∑ z, term G q i j z * Coupling.distance (k i) j z) =
        arcMass G q i j * ∑ z, p i j z * Coupling.distance (k i) j z := by
      simp only [p,mul_sum,← mul_assoc,r.flow]
    rw [e]
    have h := mul_le_mul_of_nonneg_left
      (one_gain r.weight r.rows (r.walk_rows n) r.positive.le i j).2 (arcMass_nonneg r.weight G i j)
    unfold p k
    linarith only [h]
  have h := sum_le_sum (s:=univ) fun i _ => sum_le_sum (s:=univ) fun j _ => pay i j
  simp only [sum_add_distrib,← mul_sum] at h
  rw [walk,lazyStep,← total_gain r.rows r.reversible]
  exact h

end Regular
end Dual

end
end CliqueFreePacking.Drift
