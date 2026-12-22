import Conjectures.UlamOddLog
import Conjectures.UlamOddRandom

/-! Combine the linear, middle interval and random relabelling estimates for all positive edge counts. -/

namespace Ulam.Odd
open Finset Filter
open scoped Classical
noncomputable section

open Real
variable {d : ℕ}

theorem lower (_hd : 2 ≤ d) (mid : Intermediate d)
    (lin : ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ {m : ℕ} {H : Fin 2 → System (Fin n)},
      Inputs d H m → 0 < m → ∃ F, Piece H F ∧ c*scale d n m ≤ F.card) :
    Lower d := by
  obtain ⟨a,pa,large⟩ := mid
  obtain ⟨b,pb,base⟩ := lin
  let c := min 1 (min a (b*(eps d*(arity d:ℝ))))
  have ep := eps_pos d
  have pr : 0 < (arity d:ℝ) := by unfold arity; positivity
  have pc : 0 < c := by unfold c; positivity
  have c1 : c ≤ 1 := min_le_left _ _
  have ca : c ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have cb : c ≤ b*(eps d*(arity d:ℝ)) := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨c/3,by positivity,?_⟩
  have tlog : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [large,base,tlog.eventually (eventually_ge_atTop 1),
    eventually_gt_atTop 1] with n center small hl pn
  intro m H inp hm
  have hn : 1 < (n:ℝ) := by exact_mod_cast pn
  have nn : 0 < n := by omega
  let t := scale d n m
  have pt : 0 < t := scale_pos nn hm d
  have pl : 0 < log n := by linarith
  have pd := lt_of_lt_of_le zero_lt_one (denom_one d n t)
  have pos : 0 ≤ t*log n/denom d n t := by positivity
  obtain ⟨F,hF,one,rand⟩ := random inp nn hm
  have num : c*((m:ℝ)^2/(n:ℝ)^(arity d)) ≤ F.card :=
    (mul_le_of_le_one_left (by positivity) c1).trans rand
  have add : ∃ G, Piece H G ∧ c*(t*log n/denom d n t) ≤ G.card := by
    rcases le_total t ((n:ℝ)^(1/(arity d:ℝ)-eps d)) with low | high
    · obtain ⟨G,hG,hit⟩ := small inp hm
      refine ⟨G,hG,(mul_le_mul_of_nonneg_right cb pos).trans ?_⟩
      rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left (small_log hn hl pt low) pb.le).trans hit
    rcases le_total (t^(arity d)) (n*log n) with low | upper
    · obtain ⟨G,hG,hit⟩ := center inp hm rfl ⟨high,low⟩
      exact ⟨G,hG,(mul_le_mul_of_nonneg_right ca pos).trans (by rwa [← mul_div_assoc,← mul_assoc])⟩
    exact ⟨F,hF,(mul_le_mul_of_nonneg_left (large_log nn hm upper) pc.le).trans num⟩
  obtain ⟨G,hG,term⟩ := add
  have unit : c ≤ (F.card:ℝ) := c1.trans (by exact_mod_cast one)
  change c*(scale d n m*log n/denom d n (scale d n m)) ≤ _ at term
  unfold twoRate
  rcases le_total (G.card:ℝ) F.card with left | right
  · exact ⟨F,hF,by linarith only [unit,num,term,left]⟩
  exact ⟨G,hG,by linarith only [unit,num,term,right]⟩

end
end Ulam.Odd
