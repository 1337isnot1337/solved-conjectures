import Conjectures.PCFApplyUniform

/-! The arbitrary-degree list bound, including each fixed positive h. -/

namespace PCF

variable {γ ξ K : ℝ} {Q₀ : ℕ}

theorem Partial.arbitrary (p : Partial γ ξ K Q₀) (hg : 0 < γ) (hξ : 0 < ξ) (hK : 0 < K) :
    ∃ b : ℝ, 0 < b ∧ ∃ d : ℕ, ∀ Δ : ℕ, d ≤ Δ → ∀ h : ℕ, 1 ≤ h → (h:ℝ) ≤ b*Δ →
      ∀ {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
        (N : V → Finset V) (A : V → Finset C), Simple N →
        (∀ x, (N x).card ≤ Δ) → (∀ x, h*Δ < (A x).card) → ∃ c, PCFColor N A h c := by
  obtain ⟨b,hb,d,_,bound⟩ := uniform_cutoff hg hξ hK Q₀
  refine ⟨b,hb,d,?_⟩
  intro Δ hd h hp cap V C _ _ _ _ N A sn deg lists
  obtain ⟨L,hl⟩ := bound Δ hd h hp cap
  exact p.bounded hg hl hp sn deg lists

theorem Partial.fixed (p : Partial γ ξ K Q₀) (hg : 0 < γ) (hξ : 0 < ξ) (hK : 0 < K)
    (h : ℕ) (hp : 1 ≤ h) :
    ∃ d : ℕ, ∀ Δ : ℕ, d ≤ Δ →
      ∀ {V C : Type} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
        (N : V → Finset V) (A : V → Finset C), Simple N →
        (∀ x, (N x).card ≤ Δ) → (∀ x, h*Δ < (A x).card) → ∃ c, PCFColor N A h c := by
  obtain ⟨b,hb,d,bound⟩ := p.arbitrary hg hξ hK
  refine ⟨max d ⌈(h:ℝ)/b⌉₊,?_⟩
  intro Δ hd V C _ _ _ _ N A
  have le : (h:ℝ)/b ≤ Δ := (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hd))
  exact bound Δ ((le_max_left _ _).trans hd) h hp (by rw [mul_comm]; exact (div_le_iff₀ hb).mp le) N A

end PCF
