import Conjectures.UlamOddExponent

/-! The lower guarantee and the upper examples use the same order threshold for every positive feasible edge count. The larger upper constant converts the sum estimate to the exact maximum. -/

namespace Ulam.Odd
open Finset Filter
open scoped Classical
noncomputable section

open Real
variable {d n m : ℕ}

def maxRate (d n m : ℕ) :=
  max 1 (max (scale d n m*log n/denom d n (scale d n m)) ((m:ℝ)^2/(n:ℝ)^(arity d)))

def Overlap (d : ℕ) : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, 0 < m → m ≤ n.choose (arity d) →
    (∀ H : Fin 2 → System (Fin n), Inputs d H m →
      ∃ F, Piece H F ∧ c*maxRate d n m ≤ F.card) ∧
    ∃ H : Fin 2 → System (Fin n), Inputs d H m ∧
      ∀ F, Piece H F → (F.card:ℝ) ≤ C*maxRate d n m

theorem compare_rate (hn : 0 < n) (hm : 0 < m) (hl : 1 ≤ log n) (d : ℕ) :
    maxRate d n m ≤ twoRate d n m ∧ twoRate d n m ≤ 3*maxRate d n m := by
  obtain ⟨a,b,c⟩ := Construction.rate_bounds hn hm hl d
  refine ⟨max_le a (max_le c b),?_⟩
  let x := scale d n m*log n/denom d n (scale d n m)
  let y := (m:ℝ)^2/(n:ℝ)^(arity d)
  change 1+y+x ≤ 3*max 1 (max x y)
  have hi := le_max_right (1:ℝ) (max x y)
  linarith only [le_max_left (1:ℝ) (max x y), (le_max_left x y).trans hi,
    (le_max_right x y).trans hi]

theorem simultaneous (_hd : 2 ≤ d) (lo : Lower d) (ex : Examples d) : Overlap d := by
  obtain ⟨c,pc,lower⟩ := lo
  obtain ⟨C,pC,upper⟩ := ex
  have logs : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  refine ⟨c,3*C,pc,by positivity,?_⟩
  filter_upwards [lower,upper,eventually_gt_atTop 0,logs.eventually (eventually_ge_atTop 1)]
    with n below above hn hl
  intro m hm fit
  obtain ⟨small,large⟩ := compare_rate hn hm hl d
  constructor
  · intro H input
    obtain ⟨F,f,l⟩ := below input hm
    exact ⟨F,f,(mul_le_mul_of_nonneg_left small pc.le).trans l⟩
  obtain ⟨H,input,all⟩ := above m hm fit
  exact ⟨H,input,fun F f => (all F f).trans
    ((mul_le_mul_of_nonneg_left large pC.le).trans_eq (by ring))⟩

end
end Ulam.Odd
