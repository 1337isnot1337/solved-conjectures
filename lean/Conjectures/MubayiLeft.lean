import Conjectures.MubayiAtSize
import Conjectures.MubayiFlex

/-! Passing to successive part counts gives every density sufficiently
close to 4/9 from below. Each individual witness is a finite graph. -/

namespace LiuMubayiNonjump.Canopy
noncomputable section

theorem near {δ x : ℝ} (hd : 0 < δ) (hf : Flexible δ) {b N : ℕ} (nb : Enough δ b)
    (big : 100000 ≤ N) (hN : 40000*(b+1) ≤ N)
    (lo : entry b N ≤ x) (hi : x < 2/27) : ¬ IsJump 3 (6*x) := by
  apply no_jump ((entry_bounds hN).1.trans lo)
  intro ε he
  by_contra! bad
  have h : Gap x ε := bad
  have chain : ∀ D ≥ N, entry b D ≤ x := by
    intro D hD
    induction hD with
    | refl => exact lo
    | step le ih => exact h.next he hd nb hf (big.trans le) (hN.trans le) ih
  obtain ⟨D,hD,gt⟩ := past hi N
  exact gt.not_ge ((le_add_of_nonneg_right (by unfold g; positivity)).trans (chain D hD))

theorem left_neighborhood :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x ∈ Set.Ico (4/9-ε) (4/9), ¬ IsJump 3 x := by
  obtain ⟨δ,hd,hf⟩ := flexibility
  obtain ⟨b,hb⟩ := many hd
  let N := 100000 + 40000*(b+1)
  have big : 100000 ≤ N := by unfold N; omega
  have hN : 40000*(b+1) ≤ N := by unfold N; omega
  refine ⟨4/9-6*entry b N,by linarith [(entry_bounds hN).2],?_⟩
  rintro x ⟨lo,hi⟩
  have a : entry b N ≤ x/6 := by linarith
  have e := near hd hf hb big hN a (by linarith)
  rwa [show 6*(x/6) = x by ring] at e

end
end LiuMubayiNonjump.Canopy
