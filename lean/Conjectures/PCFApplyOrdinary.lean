import Conjectures.PCFApplyResults

/-! Uniform lists give the ordinary bounds, with colors directly
indexed by a finite type of the asserted cardinality. -/

namespace PCF

open Finset

def Ordinary (b γ K : ℝ) (d : ℕ) : Prop :=
  ∀ Δ : ℕ, d ≤ Δ →
    ∀ {V : Type} [Fintype V] [DecidableEq V] (N : V → Finset V), Simple N →
      (∀ x, (N x).card ≤ Δ) →
      (∀ h : ℕ, 1 ≤ h → (h:ℝ) ≤ b*Δ → ∃ c : V → Fin (h*Δ+1),
        (∀ x y, y ∈ N x → c x ≠ c y) ∧
        ∀ v, min h (N v).card ≤ (witnesses c (N v)).card) ∧
      (∃ c : V → Fin (Δ+1), (∀ x y, y ∈ N x → c x ≠ c y) ∧
        ∀ v, K * Real.log Δ ≤ ((N v).card:ℝ) → γ*(N v).card ≤ ((witnesses c (N v)).card:ℝ))

theorem Lists.ordinary {b γ K : ℝ} {d : ℕ} (p : Lists b γ K d) :
    Ordinary b γ K d := by
  intro Δ hd V _ _ N sn deg
  have all (a : ℕ) : a < (univ : Finset (Fin (a+1))).card := by simp
  constructor
  · intro h pos cap
    obtain ⟨c,hc,count⟩ := (p Δ hd N sn deg (fun _ => univ)).1 h pos cap
      (fun _ => all (h*Δ))
    exact ⟨c,hc.2,count⟩
  obtain ⟨c,hc,count⟩ := (p Δ hd N sn deg (fun _ => univ)).2 (fun _ => all Δ)
  exact ⟨c,hc.2,count⟩

end PCF
