import Conjectures.UlamOddLowExamples
import Conjectures.UlamOddHighExamples

namespace Ulam.Odd
open Construction Filter Real
noncomputable section

/-- Matching upper examples at every nonzero edge count, with one constant
and one order threshold for each fixed odd uniformity. -/
theorem two_examples {d : ℕ} (hd : 2 ≤ d) : Examples d := by
  let A := budget d (d+1)+2*factor d+2
  let B := budget d (arity d)+1+2
  let D : ℝ := 2*loss (arity d)
  have hp : 0 < A := by
    have h := budget_pos d (d+1)
    unfold A factor
    positivity
  refine ⟨max A (max B D),hp.trans_le (le_max_left _ _),?_⟩
  have t : Tendsto (fun n : ℕ => log n) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have big : ∀ᶠ n : ℕ in atTop, (2*factor d^2)^3 ≤ (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [eventually_ge_atTop (2*arity d),eventually_gt_atTop 0,
    t.eventually (eventually_ge_atTop 1),big,margin hd] with n size hn hl room cost
  intro m hm fit
  have p : 0 ≤ twoRate d n m := zero_le_one.trans (rate_bounds hn hm hl d).1
  have finish {C : ℝ} (c : C ≤ max A (max B D))
      (w : ∃ u, Witness d n m u ∧ (u:ℝ) ≤ C*twoRate d n m) :
      ∃ H : Fin 2 → System (Fin n), Inputs d H m ∧
        ∀ F, Piece H F → (F.card:ℝ) ≤ max A (max B D)*twoRate d n m := by
    obtain ⟨u,⟨H,a,b⟩,l⟩ := w
    exact ⟨H,a,fun F h => (Nat.cast_le.mpr (b F h)).trans
      (l.trans (mul_le_mul_of_nonneg_right c p))⟩
  rcases le_or_gt (2*m) ((n-d).choose (d+1)) with e|e
  · exact finish (le_max_left _ _) (low hd hn hm hl size room e)
  rcases le_or_gt (2*m) (n.choose (arity d)) with f|f
  · exact finish ((le_max_left B D).trans (le_max_right _ _)) (high hn hm hl size cost e f)
  exact finish ((le_max_right B D).trans (le_max_right _ _)) (dense hn hm hl size f fit)

end
end Ulam.Odd
