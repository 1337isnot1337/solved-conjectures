import Conjectures.EightCycleCore
import Conjectures.EightCycleCounting

namespace EightCycle
open Finset
open scoped Classical
noncomputable section

variable {X : Type} {G H : SimpleGraph X} {A B S T : Finset X}
  {u v w x y z a b c d e : X} {n m k : ℕ} {δ : ℝ}

def sparseRate (n m : ℕ) : ℝ :=
  let d := (m:ℝ)/n
  1 + min d (d^4/n)

def Forces (n m : ℕ) (s : ℝ) : Prop :=
  ∀ (X : Type) [Fintype X] (G : SimpleGraph X),
    Fintype.card X = n → G.edgeFinset.card = m →
      ∃ H ≤ G, Ordinary H ∧ s ≤ (H.edgeFinset.card:ℝ)

namespace Path

def Prize [Fintype X] (G : SimpleGraph X) (s : ℝ) : Prop :=
  ∃ H ≤ G, Ordinary H ∧ s ≤ (H.edgeFinset.card:ℝ)

theorem Prize.mono [Fintype X] {s t : ℝ} (p : Prize G s) (h : t ≤ s) : Prize G t := by
  obtain ⟨H,hl,o,b⟩ := p
  exact ⟨H,hl,o,h.trans b⟩

theorem Prize.host [Fintype X] {s : ℝ} (p : Prize H s) (h : H ≤ G) : Prize G s := by
  obtain ⟨J,hl,o,b⟩ := p
  exact ⟨J,hl.trans h,o,b⟩

end Path
end
end EightCycle
