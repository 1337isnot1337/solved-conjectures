import Mathlib

namespace Prove2MeCircularUpperHalfCirculants

def Colorable {V : Type*} (G : SimpleGraph V) (r : ℝ) : Prop :=
  1 ≤ r ∧ ∃ c : G.edgeSet → ℝ, (∀ e, c e ∈ Set.Ico 0 r) ∧
    ∀ e f : G.edgeSet, e ≠ f → (∃ v : V, v ∈ e.val ∧ v ∈ f.val) →
      1 ≤ |c e-c f| ∧ |c e-c f| ≤ r-1

noncomputable def circleIndex {V : Type*} (G : SimpleGraph V) : ℝ :=
  sInf {r | Colorable G r}

def Cayley (n : ℕ) (S : ℕ → Prop) : SimpleGraph (ZMod n) where
  Adj x y := x ≠ y ∧ ∃ s : ℕ, S s ∧ ((s : ZMod n)=x-y ∨ (s : ZMod n)=y-x)
  symm := ⟨by intro x y h; simpa only [ne_comm, or_comm] using h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

def Regular {V : Type*} (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ v, Set.ncard (G.neighborSet v)=d

def Resilient {V : Type*} (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ T : Finset V, T.card < d → (G.induce ((T : Set V)ᶜ)).Connected

end Prove2MeCircularUpperHalfCirculants
