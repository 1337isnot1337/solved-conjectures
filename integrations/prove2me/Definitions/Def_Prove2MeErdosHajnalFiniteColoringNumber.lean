import Mathlib

namespace Prove2MeErdosHajnalFiniteColoringNumber

noncomputable def vertexCardinal : Cardinal.{0} :=
  Cardinal.aleph (Ordinal.omega0 + 1)

def AdmitsOrder {V : Type} (G : SimpleGraph V) (q : Cardinal.{0}) : Prop :=
  ∃ r : V → V → Prop, IsWellOrder V r ∧
    ∀ v : V, Cardinal.mk {u : V // r u v ∧ G.Adj u v} < q

def HasColoringNumber {V : Type} (G : SimpleGraph V) (n : ℕ) : Prop :=
  IsLeast {q : Cardinal.{0} | AdmitsOrder G q} (n : Cardinal.{0})

end Prove2MeErdosHajnalFiniteColoringNumber
