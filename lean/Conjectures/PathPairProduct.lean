import Conjectures.PathPairProductLog

namespace PathPair
open Finset Function SimpleGraph
open scoped Classical
noncomputable section

variable {I V W : Type} {G H : SimpleGraph V} {x y a c : I → V}

open Filter Real
variable {n m Q d : ℕ} {P σ : ℝ}

/-- Realize a target product using factors close to the allowed maximum.
The upper bound on the number of factors is uniform over both networks. -/
theorem product {σ : ℝ} (pos : 0 < σ) (small : σ ≤ 1/100) :
    ∀ᶠ n : ℕ in atTop, ∀ (P : ℝ) (Q : ℕ), (n:ℝ)^(1/2:ℝ) ≤ P → P ≤ n →
      D n ^ (1-5*σ/4) ≤ Q → (Q:ℝ) ≤ σ/8*D n →
      ∃ (d m : ℕ) (q : Fin d → ℕ), 0 < d ∧ 0 < m ∧ (∀ k, m ≤ q k ∧ q k ≤ Q) ∧
        (1-σ)*Q ≤ (m:ℝ) ∧ (d:ℝ) ≤ (1+2*σ)*D n ∧ P ≤ Fintype.card (Word q) ∧
        (Fintype.card (Word q):ℝ) ≤ P*(1+σ) := by
  have power := (tendsto_rpow_atTop (show 0 < 1-5*σ/4 by linarith)).comp D_tendsto
  filter_upwards [scale_large,D_le_log,log_le_D (show 0 < σ/8 by positivity),
    D_tendsto.eventually (eventually_ge_atTop (8/σ)),
    D_tendsto.eventually (eventually_gt_atTop 1),
    power.eventually (eventually_ge_atTop (4/σ)),eventually_gt_atTop 1]
    with n hs su sl big large high pn
  intro P Q low top l h
  have p : 1 < P := lt_of_lt_of_le
    (one_lt_rpow (show 1 < (n:ℝ) by exact_mod_cast pn) (by norm_num)) low
  have qb : 4/σ ≤ (Q:ℝ) := le_trans high l
  have q : 1 < (Q:ℝ) := lt_of_lt_of_le ((lt_div_iff₀ pos).mpr (by linarith)) qb
  obtain ⟨d,hd,pd,dp,t,u⟩ := power_bracket p q
  have z := product_height pos small big large hs.2.1 su sl low top l h p q
  have cap : (Q:ℝ) ≤ σ/2*d := by
    linarith only [h,mul_le_mul_of_nonneg_left (z.1.trans t) pos.le,
      mul_pos pos hs.2.2]
  obtain ⟨m,w,hm,i,j,k⟩ := narrow_product pos small (by
    linarith only [(div_le_iff₀ pos).mp qb]) cap dp pd
  exact ⟨d,m,w,hd,hm,i,j,u.trans z.2,k⟩

end
end PathPair
