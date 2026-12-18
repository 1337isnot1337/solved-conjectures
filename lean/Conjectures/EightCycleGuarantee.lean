import Conjectures.EightCycleExponent

namespace EightCycle
open Finset
noncomputable section

open scoped Classical

variable {α β γ : Type*} {G H : SimpleGraph α}
  {a b c d e f g h i j p q r s t u v w x y z : α}
  {A B C P S T U V X Y Z : Finset α} {m n k l D L K N : ℕ}

variable {β₀ : ℝ}

/-- The original quadratic guarantee, with an optional six-cycle condition
at incident pairs. The input edge count is rounded up to an integer. -/
def Guarantee (β₀ : ℝ) (incident : Bool) : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ N : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
    N ≤ Fintype.card V → G.edgeFinset.card = ⌈(Fintype.card V : ℝ)^(2-β₀)⌉₊ →
    ∃ H ≤ G, Ordinary H ∧ (incident = true → Incident H) ∧
      c * (Fintype.card V : ℝ)^(2-2*β₀) ≤ H.edgeFinset.card

theorem Guarantee.weaken {t : Bool} (h : Guarantee β₀ t) : Guarantee β₀ false := by
  obtain ⟨c,hc,N,h⟩ := h
  refine ⟨c,hc,N,?_⟩
  intro V _ G hn he
  obtain ⟨H,hh,ho,_,hm⟩ := h V G hn he
  exact ⟨H,hh,ho,by simp,hm⟩

theorem incident_positive (hb : β₀ ≤ 1/3) : Guarantee β₀ true := by
  refine ⟨1/147520,by norm_num,32^6,?_⟩
  intro V _ G hn he
  have hm : (Fintype.card V : ℝ)^(2-β₀) ≤ edges G := by
    rw [edges_eq,he]
    exact Nat.le_ceil _
  obtain ⟨H,hh,_,ho,hi,hw⟩ := positive G hn hb hm
  refine ⟨H,hh,ho,fun _ => hi,?_⟩
  rw [← edges_eq]
  exact le_trans (le_of_eq (by ring)) hw

theorem ordinary_positive (hb : β₀ ≤ 1/3) : Guarantee β₀ false :=
  (incident_positive hb).weaken

end
end EightCycle
