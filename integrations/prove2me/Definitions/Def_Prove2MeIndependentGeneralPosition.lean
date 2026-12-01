import Mathlib

namespace Prove2MeIndependentGeneralPosition

def Proper {n k : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → Fin k) : Prop :=
  ∀ ⦃x y⦄, G.Adj x y → f x ≠ f y

def GeneralPosition {n k : ℕ} (G : SimpleGraph (Fin n)) (f : Fin n → Fin k) : Prop :=
  ∀ x y z : Fin n, x ≠ y → y ≠ z → x ≠ z → f x = f y → f y = f z →
    G.Reachable x y → G.Reachable y z →
    G.dist x z ≠ G.dist x y + G.dist y z

noncomputable def ordinary {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {k : ℕ | ∃ f : Fin n → Fin k, Proper G f}

noncomputable def gamma {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  sInf {k : ℕ | ∃ f : Fin n → Fin k, Proper G f ∧ GeneralPosition G f}

end Prove2MeIndependentGeneralPosition
