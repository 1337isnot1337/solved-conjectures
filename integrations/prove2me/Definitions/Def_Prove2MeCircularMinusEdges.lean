import Mathlib

namespace Prove2MeCircularMinusEdges

def Colorable {V : Type*} (G : SimpleGraph V) (r : ℝ) : Prop :=
  1 ≤ r ∧ ∃ c : G.edgeSet → ℝ, (∀ e, c e ∈ Set.Ico 0 r) ∧
    ∀ e f : G.edgeSet, e ≠ f → (∃ v : V, v ∈ e.val ∧ v ∈ f.val) →
      1 ≤ |c e-c f| ∧ |c e-c f| ≤ r-1

noncomputable def circleIndex {V : Type*} (G : SimpleGraph V) : ℝ :=
  sInf {r | Colorable G r}

def deleted (n : ℕ) (F : Set (Sym2 (Fin n))) : SimpleGraph (Fin n) where
  Adj x y := x ≠ y ∧ s(x,y) ∉ F
  symm := ⟨by intro x y h; simpa only [ne_comm, Sym2.eq_swap] using h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

end Prove2MeCircularMinusEdges
