import Conjectures.PCFApplyArbitrary
import Conjectures.PCFApplyMinimum

/-! The two list applications under the partial coloring lemma. -/

namespace PCF

def Lists (b γ K : ℝ) (d : ℕ) : Prop :=
  ∀ Δ : ℕ, d ≤ Δ →
    ∀ {V : Type} [Fintype V] [DecidableEq V] (N : V → Finset V), Simple N →
      (∀ x, (N x).card ≤ Δ) →
    ∀ {C : Type} [Fintype C] [DecidableEq C] (A : V → Finset C),
      (∀ h : ℕ, 1 ≤ h → (h:ℝ) ≤ b*Δ → (∀ x, h*Δ < (A x).card) →
        ∃ c, PCFColor N A h c) ∧
      ((∀ x, Δ < (A x).card) → ∃ c, Coloring N A c ∧
        ∀ v, K * Real.log Δ ≤ ((N v).card:ℝ) → γ*(N v).card ≤ ((witnesses c (N v)).card:ℝ))

theorem Partial.lists {γ ξ K : ℝ} {Q₀ : ℕ}
    (p : Partial γ ξ K Q₀) (hg : 0 < γ) (hξ : 0 < ξ) (hK : 0 < K) :
    ∃ b : ℝ, 0 < b ∧ ∃ d : ℕ, Lists b γ K d := by
  obtain ⟨b,hb,d,large,bound⟩ := uniform_cutoff hg hξ hK Q₀
  refine ⟨b,hb,d,?_⟩
  intro Δ hd V _ _ N sn deg C _ _ A
  refine ⟨?_,p.large hξ sn deg (large.trans hd)⟩
  intro h pos cap sizes
  obtain ⟨L,hl⟩ := bound Δ hd h pos cap
  exact p.bounded hg hl pos sn deg sizes

end PCF
