import Conjectures.TenCycleParameters
import Conjectures.TenCycleConclude

/-! A power loss below square-root degree for either rounding convention. -/

namespace DukeErdosRodlTenCycles
open Filter Real Sample

theorem negative (α : ℝ) (ha : 0 < α) (hb : α < 1/2) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop, ∀ m ≤ ⌈(n:ℝ)^(1+α)⌉₊,
      Obstruction n m ((n:ℝ)^(2*α-η)) := by
  obtain ⟨η,k,C,hη,hk,hC,h⟩ := parameters ha hb
  refine ⟨η,hη,?_⟩
  filter_upwards [h (cutoff C)] with n hn
  obtain ⟨r,g⟩ := hn
  obtain ⟨large,hr,lim,fit,edges,loss⟩ := g
  exact construct hk hr hC rfl large lim fit edges loss

theorem negative_threshold (β : ℝ) (hl : 1/2 < β) (hu : β < 1) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ m : ℕ,
      (m = ⌈(n:ℝ)^(2-β)⌉₊ ∨ m = ⌊(n:ℝ)^(2-β)⌋₊) →
      Obstruction n m ((n:ℝ)^(2-2*β-η)) := by
  obtain ⟨η,hη,h⟩ := negative (1-β) (by linarith) (by linarith)
  rw [eventually_atTop] at h
  obtain ⟨N,H⟩ := h
  refine ⟨η,hη,N,fun n hn m hm => ?_⟩
  have f := H n hn
  rw [show 1+(1-β) = 2-β by ring,show 2*(1-β)-η = 2-2*β-η by ring] at f
  exact f m (hm.elim (fun e => e.le) (fun e => e.le.trans (Nat.floor_le_ceil _)))

end DukeErdosRodlTenCycles
