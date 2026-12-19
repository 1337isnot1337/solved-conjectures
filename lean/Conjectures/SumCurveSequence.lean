import Conjectures.SumCurveAttain

namespace SumCurve
open Finset
noncomputable section

open Postage Postage.Place
open Filter
open scoped Topology Classical

variable {n m k t s j i z d h b q r Q K N D P M x y u v : ℕ} {C L c a : ℝ}
  {w f g : ℕ → ℝ} {A B : Finset ℤ}
def distinctRatio (A : Finset ℤ) := ((sums A).card:ℝ) / (A.card:ℝ)^2

def sizes (U : ℕ → Finset ℤ) (n : ℕ) := (U n).card

structure QuasiSidon (U : ℕ → Finset ℤ) : Prop where
  contained : ∀ n, Inside n (U n)
  grows : Tendsto (fun n => ((U n).card:ℝ)) atTop atTop
  distinct : Tendsto (fun n => distinctRatio (U n)) atTop (𝓝 (1/2))

variable {k : ℕ → ℕ}

theorem freq_square (k : ℕ → ℕ) (n : ℕ) :
    (freq k n)^2 = (k n:ℝ)^2/n := by
  rw [freq,div_pow,Real.sq_sqrt (by positivity)]

theorem Density.normalized (hk : Density k threshold) (hd : Dirichlet) :
    Tendsto (fun n => (maximum n (k n):ℝ) / (k n:ℝ)^2) atTop (𝓝 (1/2)) := by
  have hh := (hk.sumset_limit hd).div (hk.tends.pow 2) (pow_ne_zero 2 threshold_pos.ne')
  rw [saturation,div_right_comm,div_self (pow_ne_zero 2 threshold_pos.ne')] at hh
  apply hh.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  change ratio n (k n) / (freq k n)^2 = _
  rw [freq_square,ratio,div_div_div_cancel_right₀ (by positivity : (n:ℝ) ≠ 0)]

theorem construct (hd : Dirichlet) :
    ∃ U, QuasiSidon U ∧ Density (sizes U) threshold := by
  let k := countAt threshold
  have hk : Density k threshold := countAt_density threshold_pos
  have hh : ∀ n, ∃ A, Inside n A ∧
      (k n ≤ n → A.card = k n ∧ (sums A).card = maximum n (k n)) := by
    intro n
    by_cases hn : k n ≤ n
    · obtain ⟨A,h,hc,hu⟩ := optimum hn
      exact ⟨_,h,fun _ => ⟨hc,hu⟩⟩
    exact ⟨∅,empty_subset _,fun h => (hn h).elim⟩
  choose U hu h using hh
  refine ⟨U,⟨hu,hk.grows.congr' ?_,(hk.normalized hd).congr' ?_⟩,
    threshold_pos,hk.tends.congr' ?_⟩
  · filter_upwards [hk.fits] with n hn using by rw [(h n hn).1]
  · filter_upwards [hk.fits] with n hn using by rw [distinctRatio,(h n hn).1,(h n hn).2]
  filter_upwards [hk.fits] with n hn using by rw [freq,freq,sizes,(h n hn).1]

end
end SumCurve
