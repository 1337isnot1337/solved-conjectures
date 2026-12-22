import Conjectures.EightCycleSequence
import Conjectures.EightCycleTune
import Conjectures.EightCycleExact

/-! Bipartite examples for every sufficiently large order with the
prescribed ceiling and a power saving for every internally connected subgraph. -/

namespace EightCycle
open Finset Filter
open scoped Classical
noncomputable section

theorem power_saving {α : ℝ} (ha : 0 < α) (hb : α < 2/3) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
    ∃ (X : Type) (_ : Fintype X) (G : SimpleGraph X),
      Fintype.card X = n ∧ Bipartite G ∧ G.edgeFinset.card = ⌈(n:ℝ)^((1:ℝ)+α)⌉₊ ∧
      ∀ H ≤ G, Ordinary H → (H.edgeFinset.card:ℝ) ≤ (n:ℝ)^(2*α-η) := by
  obtain ⟨v,d,hd,ratio,s⟩ := Power.sequence α ha hb
  obtain ⟨η,hη,tune⟩ := Power.tune hd ha ratio
  obtain ⟨Y,hY⟩ := eventually_atTop.1 s
  refine ⟨η,hη,?_⟩
  filter_upwards [tune Y] with n hn
  obtain ⟨y,hy,size,pos,edges,gain⟩ := hn
  obtain ⟨X,fi,G,card,bip,num,upper⟩ := (hY y hy).exact size pos edges
  exact ⟨X,fi,G,card,bip,num,fun H le conn => le_trans
    (by exact_mod_cast upper H le conn) gain⟩

theorem converse {β : ℝ} (hb : 1/3 < β) (ht : β < 1) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n : ℕ in atTop,
    ∃ (X : Type) (_ : Fintype X) (G : SimpleGraph X),
      Fintype.card X = n ∧ Bipartite G ∧ G.edgeFinset.card = ⌈(n:ℝ)^(2-β)⌉₊ ∧
      ∀ H ≤ G, Ordinary H → (H.edgeFinset.card:ℝ) ≤ (n:ℝ)^(2-2*β-η) := by
  have h := power_saving (α := 1-β) (by linarith) (by linarith)
  rwa [show (1:ℝ)+(1-β) = 2-β by ring,show (2:ℝ)*(1-β) = 2-2*β by ring] at h

end
end EightCycle
