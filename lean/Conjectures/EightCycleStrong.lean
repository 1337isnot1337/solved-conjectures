import Conjectures.EightCycleCounting
import Conjectures.EightCycleConstants

namespace EightCycle
open Finset
noncomputable section

open scoped Classical

variable {α β γ : Type*} {G H : SimpleGraph α}
  {a b c d e f g h i j p q r s t u v w x y z : α}
  {A B C P S T U V X Y Z : Finset α} {m n k l D L K N : ℕ}
variable {d₀ N₀ δ ℓ : ℝ}

variable [Fintype α]

/-- The finite incident-edge bound, with average edge density d₀ = m/n
(or any lower bound for it). All cycles are internal to the retained graph. -/
theorem strong (G : SimpleGraph α) (hn : 0 < Fintype.card α)
    (he : d₀ * Fintype.card α ≤ edges G)
    (hd : 32 * Real.sqrt (Fintype.card α) ≤ d₀) :
    ∃ H ≤ G, Bipartite H ∧ Ordinary H ∧ Incident H ∧
      d₀^5/(64*(d₀^3 + 2304*(Fintype.card α : ℝ)^2)) ≤ edges H := by
  have hn' : (1:ℝ) ≤ Fintype.card α := by exact_mod_cast hn
  obtain ⟨hp,hℓ,hδ,hs,hc,hm,h₄⟩ := constants hn' hd
  have hv : 2*(d₀/2) * Fintype.card α ≤ edges G := by rwa [show 2*(d₀/2) = d₀ by ring]
  obtain ⟨A,B,h⟩ := sides G hn hv
  obtain ⟨H,hh,hb,ho,hi,ht⟩ := extract_weight h hℓ hδ hs hc hm h₄
  exact ⟨H,hh,hb,ho,hi,numerical (by linarith only [hn']) hp ht⟩

theorem quadratic (G : SimpleGraph α) (hn : 0 < Fintype.card α)
    (he : d₀ * Fintype.card α ≤ edges G)
    (hd : 32 * Real.sqrt (Fintype.card α) ≤ d₀)
    (hc : (Fintype.card α : ℝ)^2 ≤ d₀^3) :
    ∃ H ≤ G, Bipartite H ∧ Ordinary H ∧ Incident H ∧ d₀^2/147520 ≤ edges H := by
  have hn' : (0:ℝ) < Fintype.card α := by exact_mod_cast hn
  have hp : 0 < d₀ := lt_of_lt_of_le (by positivity) hd
  obtain ⟨H,hh,hb,ho,hi,hw⟩ := strong G hn he hd
  refine ⟨H,hh,hb,ho,hi,le_trans ?_ hw⟩
  rw [div_le_div_iff₀ (by norm_num) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left hc (sq_nonneg d₀)]

end
end EightCycle
