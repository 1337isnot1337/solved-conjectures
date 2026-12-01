import Mathlib

namespace Prove2MeOrientedGPSpectrum

def Walk {V : Type*} (E : V → V → Prop) (u v : V) (n : ℕ) : Prop :=
  ∃ w : Fin (n+1) → V, w 0=u ∧ w (Fin.last n)=v ∧ ∀ i : Fin n, E (w i.castSucc) (w i.succ)

def Reach {V : Type*} (E : V → V → Prop) (u v : V) : Prop := ∃ n, Walk E u v n

def IsGP {V : Type*} (E : V → V → Prop) (S : Finset V) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, u≠v → u≠w → v≠w →
    ¬ ∃ m n, Walk E u v m ∧ Walk E v w n ∧ ∀ l, Walk E u w l → m+n ≤ l

noncomputable def gp {V : Type*} [Fintype V] (E : V → V → Prop) : ℕ :=
  sSup {n | ∃ S : Finset V, IsGP E S ∧ n=S.card}

def Orientation {V : Type*} (G : SimpleGraph V) (E : V → V → Prop) : Prop :=
  ∀ u v, (G.Adj u v ↔ E u v ∨ E v u) ∧ ¬ (E u v ∧ E v u)

end Prove2MeOrientedGPSpectrum
