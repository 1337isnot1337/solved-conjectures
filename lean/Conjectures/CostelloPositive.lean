import Conjectures.CostelloDensities
import Conjectures.CostelloScatter

namespace Costello
open Finset
noncomputable section

open Filter
open scoped Topology
variable {I : Type} [Fintype I] [DecidableEq I] {n m : ℕ} {a : I → ℤ}

theorem density_lower {k D K : ℕ} {C : ℕ → ℕ} (hm : 0 < m)
    (hmul : m^k ≤ C (K*m)) :
    1 / (modulus D K:ℝ)^k ≤ density D k C (K*m) := by
  have hp (j : ℕ) : 0 < (modulus D j:ℝ)^k := pow_pos (Nat.cast_pos.mpr (NeZero.pos _)) _
  have hq : modulus D (K*m) ≤ m * modulus D K := by
    rw [modulus,modulus,mul_add,mul_one,← mul_assoc,mul_comm m (D*K)]
    exact Nat.add_le_add_left hm _
  rw [density,div_le_div_iff₀ (hp K) (hp (K*m)),one_mul]
  have h : (modulus D (K*m))^k ≤ C (K*m) * (modulus D K)^k := by
    refine (Nat.pow_le_pow_left hq k).trans ?_
    rw [mul_pow]
    exact Nat.mul_le_mul_right _ hmul
  exact_mod_cast h

theorem positive_limit (ha : Rich a) {x : I → Fin n} (hx : x ∈ solutions a n)
    {L : ℝ} (hL : Tendsto (normal a (total a)) atTop (𝓝 L)) : 0 < L := by
  let K := stretch a n
  have hk : 0 < K := by unfold K stretch;positivity
  have ht : Tendsto (fun m => K*m) atTop atTop :=
    tendsto_atTop_mono (f:=fun m : ℕ => m) (fun m => Nat.le_mul_of_pos_left m hk) tendsto_id
  have hp : 0 < (1:ℝ)/(ringSize a K:ℝ)^(Fintype.card I-1) :=
    one_div_pos.mpr (denom_pos _ _)
  refine hp.trans_le (ge_of_tendsto (hL.comp ht) ?_)
  filter_upwards [eventually_gt_atTop 0] with m hm
  exact density_lower hm (many ha hx hm)

end
end Costello
