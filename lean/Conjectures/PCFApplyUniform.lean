import Conjectures.PCFApplyCutoff
import Conjectures.PCFLowFinish

/-! A single degree threshold and proportion, simultaneously for all h. -/

namespace PCF

open Filter

variable {γ ξ K : ℝ} {Q₀ Δ h L : ℕ}

theorem uniform_cutoff (hg : 0 < γ) (hξ : 0 < ξ) (hK : 0 < K) (Q₀ : ℕ) :
    ∃ b : ℝ, 0 < b ∧ ∃ d : ℕ, Q₀ ≤ d ∧ ∀ Δ : ℕ, d ≤ Δ →
      ∀ h : ℕ, 1 ≤ h → (h:ℝ) ≤ b*Δ → ∃ L, Limits γ ξ K Q₀ Δ h L := by
  obtain ⟨b,hb,l⟩ := linear_scale hg hξ
  obtain ⟨s,hs⟩ := eventually_atTop.1
    ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually (log_scale hξ hK))
  refine ⟨b,hb,max Q₀ s,le_max_left _ _,fun Δ hd h hp bound => ?_⟩
  exact cutoff hg hξ hK ((le_max_left _ _).trans hd) hp
    (hs Δ ((le_max_right _ _).trans hd)) (l _ _ (by positivity) bound)

theorem Partial.bounded {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    {N : V → Finset V} {A : V → Finset C} (p : Partial γ ξ K Q₀) (hg : 0 < γ)
    (limits : Limits γ ξ K Q₀ Δ h L) (hp : 1 ≤ h) (sn : Simple N)
    (deg : ∀ x, (N x).card ≤ Δ) (lists : ∀ x, h*Δ < (A x).card) :
    ∃ c, PCFColor N A h c := by
  obtain ⟨c,hc,count⟩ := p.high hg sn deg hp limits lists (PCF.high N Δ)
  exact finish sn hp limits.room lists hc count

end PCF
