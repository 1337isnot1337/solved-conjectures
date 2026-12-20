import Conjectures.PCFList

/-! Ordinary fixed-parameter and minimum-degree statements. -/

namespace PCF

open Finset

variable {γ ξ K : ℝ} {Q₀ : ℕ}

theorem Partial.fixed_colors (p : Partial γ ξ K Q₀) (hg : 0 < γ) (hξ : 0 < ξ)
    (hK : 0 < K) (h : ℕ) (hp : 1 ≤ h) :
    ∃ d : ℕ, ∀ Δ : ℕ, d ≤ Δ →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (N : V → Finset V), Simple N →
      (∀ x, (N x).card ≤ Δ) → ∃ c : V → Fin (h*Δ+1),
        (∀ x y, y ∈ N x → c x ≠ c y) ∧
        ∀ v, min h (N v).card ≤ (witnesses c (N v)).card := by
  obtain ⟨d,hd⟩ := p.fixed hg hξ hK h hp
  refine ⟨d,?_⟩
  intro Δ large V _ _ N sn deg
  obtain ⟨c,hc,count⟩ := hd Δ large N (fun _ => (univ : Finset (Fin (h*Δ+1)))) sn deg
    (fun _ => by simp)
  exact ⟨c,hc.2,count⟩

theorem Partial.range_colors (p : Partial γ ξ K Q₀) (hg : 0 < γ) (hξ : 0 < ξ)
    (hK : 0 < K) :
    ∃ k : ℝ, 0 < k ∧ ∀ Δ δ h : ℕ, k*Real.log Δ ≤ h → (h:ℝ) ≤ γ*δ →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (N : V → Finset V), Simple N →
      (∀ x, δ ≤ (N x).card) → (∀ x, (N x).card ≤ Δ) →
      ∃ c : V → Fin (Δ+1), (∀ x y, y ∈ N x → c x ≠ c y) ∧
        ∀ v, min h (N v).card ≤ (witnesses c (N v)).card := by
  obtain ⟨k,hk,range⟩ := p.range hg hξ hK
  refine ⟨k,hk,?_⟩
  intro Δ δ h lo hi V _ _ N sn lower upper
  obtain ⟨c,hc,count⟩ := range Δ h lo N (fun _ => (univ : Finset (Fin (Δ+1)))) sn upper
    (fun _ => by simp)
    (fun x => hi.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (lower x)) hg.le))
  exact ⟨c,hc.2,count⟩

end PCF
