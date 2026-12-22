import Conjectures.YanPengStableMargin
import Conjectures.YanPengCorePrune

namespace YanPengSparsePerfection.Turan
open Finset
open scoped Classical
noncomputable section

variable {V : Type} [DecidableEq V] {r t n q N : ℕ} {G H : Graph V} {U W Z : Finset V}
  {x : V} {F : Graph (Fin t)} {A b τ ζ d : ℝ}

theorem prune_many (hr : 3 ≤ r) (u : IsUniform r G) (onU : On G U)
    (hb : 0 < b) (hp : 0 < τ)
    (sz : (space r t:ℝ) ≤ (b*τ/4)*U.card)
    (mind : MinDegree G U ((r*A-b*τ/4)*(U.card:ℝ)^(r-1))) :
    (A-b*τ/2)*(U.card:ℝ)^r ≤ ((prune r t U G).card:ℝ) := by
  have hm := sum_le_sum mind
  rw [sum_const,nsmul_eq_mul,← Nat.cast_sum,sum_degree u onU,Nat.cast_mul] at hm
  have pow : (U.card:ℝ)*(U.card:ℝ)^(r-1) = (U.card:ℝ)^r := by
    rw [← pow_succ',Nat.sub_add_cancel (by omega)]
  rw [mul_left_comm, pow] at hm
  have rp : 1 ≤ (r:ℝ) := by exact_mod_cast (by omega : 1 ≤ r)
  have lo : (A-b*τ/4)*(U.card:ℝ)^r ≤ (G.card:ℝ) := by
    apply le_of_mul_le_mul_right _ (show 0 < (r:ℝ) by linarith)
    linarith only [hm,mul_nonneg (sub_nonneg.mpr rp)
      (show 0 ≤ b*τ*(U.card:ℝ)^r by positivity)]
  have h := (Nat.cast_le (α:=ℝ)).mpr (prune_bound hr t onU)
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_pow] at h
  have cost := mul_le_mul_of_nonneg_right sz (show 0 ≤ (U.card:ℝ)^(r-1) by positivity)
  rw [mul_assoc,pow] at cost
  linarith only [h,lo,cost]

end
end YanPengSparsePerfection.Turan
