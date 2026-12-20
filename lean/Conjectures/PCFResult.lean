import Conjectures.PCFFinal
import Conjectures.PCFOrdinary
import Conjectures.PCFScaleParameters
import Conjectures.PCFPerTest

/-! Proper conflict-free coloring from lists and the ordinary palette bounds. -/

namespace PCF

theorem partial_lists :
    ∃ γ ξ K : ℝ, 0 < γ ∧ 0 < ξ ∧ 0 < K ∧ ∃ Q₀ : ℕ, Partial γ ξ K Q₀ := by
  obtain ⟨a,k,R,q,m,r,J,ε,s,hk⟩ := parameters
  obtain ⟨ξ,K,hξ,hK,Q₀,p⟩ := (per_test s).partial_lists s hk
  exact ⟨ε,ξ,K,s.pos,hξ,hK,Q₀,p⟩

/-- Both palette bounds with the same constants for lists and ordinary colors. -/
theorem sharp_lists :
    ∃ b γ K : ℝ, 0 < b ∧ 0 < γ ∧ 0 < K ∧ ∃ d : ℕ, AnyLists b γ K d ∧ Ordinary b γ K d := by
  obtain ⟨γ,ξ,K,hg,hξ,hK,Q₀,p⟩ := partial_lists
  obtain ⟨b,hb,d,h⟩ := p.lists hg hξ hK
  exact ⟨b,γ,K,hb,hg,hK,d,h.any,h.ordinary⟩

/-- For each fixed positive h the palette has size hΔ+1. -/
theorem conjecture7 (h : ℕ) (hp : 1 ≤ h) :
    ∃ d : ℕ, ∀ Δ : ℕ, d ≤ Δ →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (N : V → Finset V), Simple N →
      (∀ x, (N x).card ≤ Δ) → ∃ c : V → Fin (h*Δ+1),
        (∀ x y, y ∈ N x → c x ≠ c y) ∧
        ∀ v, min h (N v).card ≤ (witnesses c (N v)).card := by
  obtain ⟨γ,ξ,K,hg,hξ,hK,Q₀,p⟩ := partial_lists
  exact p.fixed_colors hg hξ hK h hp

/-- In the minimum-degree range the palette has size Δ+1. -/
theorem conjecture11 :
    ∃ k γ : ℝ, 0 < k ∧ 0 < γ ∧ ∀ Δ δ h : ℕ, k*Real.log Δ ≤ h → (h:ℝ) ≤ γ*δ →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (N : V → Finset V), Simple N →
      (∀ x, δ ≤ (N x).card) → (∀ x, (N x).card ≤ Δ) →
      ∃ c : V → Fin (Δ+1), (∀ x y, y ∈ N x → c x ≠ c y) ∧
        ∀ v, min h (N v).card ≤ (witnesses c (N v)).card := by
  obtain ⟨γ,ξ,K,hg,hξ,hK,Q₀,p⟩ := partial_lists
  obtain ⟨k,hk,ok⟩ := p.range_colors hg hξ hK
  exact ⟨k,γ,hk,hg,ok⟩

end PCF
