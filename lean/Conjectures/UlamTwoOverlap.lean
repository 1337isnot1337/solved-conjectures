import Conjectures.UlamTwoEnvelope
import Conjectures.UlamTwoSavings
import Conjectures.UlamTwoBound

/-! The common-piece lower bound for every positive feasible edge count. -/

namespace Ulam
open Finset Filter
open scoped Classical
noncomputable section


open Duo Real

theorem two_overlap (emb : EmbeddingLemma) (small : SmallPairs) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ} {H : Fin 2 → System (Fin n)},
    Inputs H m → 0 < m → ∃ F, Piece H F ∧ c*twoRate n (sqrt ((m:ℝ)/n)) ≤ F.card := by
  obtain ⟨b,pb,give⟩ := intermediate emb small
  let c := min b (1/1000)
  have pc : 0 < c := lt_min pb (by norm_num)
  have cb : c ≤ b := min_le_left _ _
  have cc : c ≤ 1/1000 := min_le_right _ _
  have one : c ≤ 1 := by linarith
  refine ⟨c/3,by positivity,?_⟩
  have lim : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [give,eventually_gt_atTop 1,lim.eventually (eventually_ge_atTop 1)]
    with n hn big hl
  intro m H h hm
  have pn : (1:ℝ) < n := by exact_mod_cast big
  have pn' : 0 < (n:ℝ) := by linarith
  let t := sqrt ((m:ℝ)/n)
  have pt : 0 < t := by unfold t; positivity
  have pl : 0 < log n := by linarith
  have pd : 0 < denom n t := by linarith [denom_one n t]
  obtain ⟨F,best⟩ := maximal H
  obtain ⟨ne,star,rand⟩ := elementary h hm (by omega) (show t = _ from rfl) best
  have logterm : c*(t*log n/denom n t) ≤ F.card := by
    have nn : 0 ≤ t*log n/denom n t := by positivity
    by_cases low : t ≤ (n:ℝ)^(1/3-1/1000:ℝ)
    · exact (mul_le_mul_of_nonneg_right cc nn).trans ((below pn hl pt low).trans star)
    by_cases high : n*log n ≤ t^3
    · refine (mul_le_mul_of_nonneg_right one nn).trans ?_
      rw [one_mul]
      exact (above pn' hl pt high).trans rand
    obtain ⟨G,g,large⟩ := hn h hm (show t = _ from rfl)
      ⟨le_of_not_ge low,le_of_not_ge high⟩
    refine (mul_le_mul_of_nonneg_right cb nn).trans ?_
    rw [← mul_div_assoc,← mul_assoc]
    exact large.trans (best.2 _ g)
  refine ⟨F,best.1,?_⟩
  change c/3*(1+t^4/n+t*log n/denom n t) ≤ F.card
  linarith only [ne,one,logterm,rand,mul_le_mul_of_nonneg_right one
    (show 0 ≤ t^4/n by positivity)]

end
end Ulam
